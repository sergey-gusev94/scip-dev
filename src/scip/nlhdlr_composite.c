/* Apache-2.0. Whole scalar expression ranges, preserving native handlers. */
#include "scip/nlhdlr_composite.h"
#include "scip/nlhdlr.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr.h"
#include "scip/intervalarith.h"
#include "scip/expr_sum.h"
#include "scip/expr_product.h"
#include "scip/expr_pow.h"
#include "scip/expr_var.h"
#include "scip/expr_value.h"
#include "scip/pub_misc.h"
#include "scip/pub_nlhdlr.h"
#include "scip/scip_numerics.h"
#include "scip/scip_copy.h"
#include "scip/pub_lp.h"
#include "scip/scip_lp.h"
#include "scip/scip_cut.h"
#include "scip/composite_interval.h"
#include <stdint.h>
#include <string.h>
#include <time.h>

#define NAME "composite"
#define MAXN 512
#define MAXV 8
#define MAXCELLS 512
#define VISITS 200000
#define WORK 10000000

typedef struct { SCIP_EXPR* expr; int n; SCIP_VAR* vars[MAXV]; double a[MAXV]; double b; } AFF;
typedef struct { int op,n,edge; double p; CI a,b; } OP;
typedef struct { OP ops[MAXN]; int edges[MAXN*2]; double weights[MAXN*2]; int n,ne,nl; } TAPE;
typedef struct { AFF carrier; TAPE* tape; int* children; int nt; double lo,hi; CI range; SCIP_Bool cached; } GROUP;
struct SCIP_NlhdlrExprData { GROUP* groups; int ng; int nchildren; int* membership; SCIP_Bool sum; };
typedef struct TemplateCache { TAPE tape; double lo,hi; CI range; struct TemplateCache* next; } TEMPLATE;
struct SCIP_NlhdlrData { long visits,work; SCIP_Bool applicable,acted; double seconds,entered; TEMPLATE* templates; int ntemplates; };
static double ticks(void) { return (double)clock()/CLOCKS_PER_SEC; }
static int usable(double x) { return isfinite(x)&&fabs(x)<1e19; }

/* Direct stored affine leaves only: no rounded re-expansion or normalization. */
static int affine(SCIP_EXPR* e,AFF* a)
{
 int i,j,n;const char* s=SCIPexprhdlrGetName(SCIPexprGetHdlr(e));
 memset(a,0,sizeof(*a));a->expr=e;
 if(!strcmp(s,"var")){a->n=1;a->vars[0]=SCIPgetVarExprVar(e);a->a[0]=1;return 1;}
 if(!strcmp(s,"sum"))
 {
  n=SCIPexprGetNChildren(e);if(n>MAXV)return 0;a->b=SCIPgetConstantExprSum(e);if(!isfinite(a->b))return 0;
  for(i=0;i<n;i++)
  {
   SCIP_EXPR* c=SCIPexprGetChildren(e)[i];double v=SCIPgetCoefsExprSum(e)[i];
   if(strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(c)),"var"))return 0;
   if(!isfinite(v))return 0;
   if(v==0)continue;
   a->vars[a->n]=SCIPgetVarExprVar(c);a->a[a->n++]=v;
  }
  for(i=0;i<a->n;i++)for(j=i+1;j<a->n;j++)if(SCIPvarGetIndex(a->vars[j])<SCIPvarGetIndex(a->vars[i]))
  {SCIP_VAR* v=a->vars[i];double c=a->a[i];a->vars[i]=a->vars[j];a->a[i]=a->a[j];a->vars[j]=v;a->a[j]=c;}
  return a->n>0;
 }
 return 0;
}
/* Equality of products of binary64 numbers is tested with exact 106-bit mantissas. */
static int sameproduct(double a,double b,double c,double d)
{
#if defined(__SIZEOF_INT128__)
 int ea,eb,ec,ed;uint64_t ma,mb,mc,md;__uint128_t p,q;
 if((a==0||b==0)||(c==0||d==0))return (a==0||b==0)&&(c==0||d==0);
 if((signbit(a)!=signbit(b))!=(signbit(c)!=signbit(d)))return 0;
 ma=(uint64_t)ldexp(frexp(fabs(a),&ea),53);mb=(uint64_t)ldexp(frexp(fabs(b),&eb),53);
 mc=(uint64_t)ldexp(frexp(fabs(c),&ec),53);md=(uint64_t)ldexp(frexp(fabs(d),&ed),53);
 p=(__uint128_t)ma*mb;q=(__uint128_t)mc*md;ea+=eb;ec+=ed;
 while((p&1)==0){p>>=1;ea++;}while((q&1)==0){q>>=1;ec++;}
 return p==q&&ea==ec;
#else
 /* A portable exact sufficient test; undecided proportionalities refuse. */
 return (a==c&&b==d)||(a==d&&b==c)||((a==0||b==0)&&(c==0||d==0));
#endif
}
static int proportional(const AFF* a,const AFF* b)
{
 int i;if(a->n!=b->n||!a->n)return 0;
 for(i=0;i<a->n;i++)if(a->vars[i]!=b->vars[i]||!sameproduct(a->a[i],b->a[0],b->a[i],a->a[0]))return 0;
 return 1;
}
static int carrier(SCIP_EXPR* e,AFF* a,int* left)
{
 int i;if(--*left<0)return 0;
 if(affine(e,a))return 1;
 for(i=0;i<SCIPexprGetNChildren(e);i++)if(carrier(SCIPexprGetChildren(e)[i],a,left))return 1;
 return 0;
}
static int compile(SCIP_EXPR* e,const AFF* base,TAPE* t,int* left)
{
 OP o;AFF a;int i,idx,n=SCIPexprGetNChildren(e),kids[MAXN];const char* s;
 if(--*left<0||t->n>=MAXN-1||n>=MAXN)return -1;
 memset(&o,0,sizeof(o));
 if(affine(e,&a))
 {
  if(!proportional(&a,base))return -1;
  o.op=1;
  if(a.expr==base->expr){o.a=cp(1);o.b=cp(0);}
  else {o.a=cd(cp(a.a[0]),cp(base->a[0]));o.b=cs(cp(a.b),cm(o.a,cp(base->b)));}
 }
 else
 {
  s=SCIPexprhdlrGetName(SCIPexprGetHdlr(e));
  if(!strcmp(s,"val")){o.op=0;o.a=cp(SCIPgetValueExprValue(e));}
  else
  {
   if(!strcmp(s,"sum")){o.op=2;o.a=cp(SCIPgetConstantExprSum(e));}
   else if(!strcmp(s,"prod")){o.op=3;o.a=cp(SCIPgetCoefExprProduct(e));}
   else if(!strcmp(s,"pow")){o.op=4;o.p=SCIPgetExponentExprPow(e);if(!isfinite(o.p)||(o.p==floor(o.p)&&fabs(o.p)>64))return -1;t->nl++;}
   else if(!strcmp(s,"exp")){o.op=5;t->nl++;}
   else if(!strcmp(s,"log")){o.op=6;t->nl++;}
   else return -1;
   if(o.op==3&&n>=2)t->nl++;
   for(i=0;i<n;i++){kids[i]=compile(SCIPexprGetChildren(e)[i],base,t,left);if(kids[i]<0)return -1;}
   if(t->ne+n>MAXN*2)return -1;
   o.edge=t->ne;o.n=n;
   for(i=0;i<n;i++){double w=o.op==2?SCIPgetCoefsExprSum(e)[i]:1;if(!isfinite(w))return -1;t->edges[t->ne]=kids[i];t->weights[t->ne++]=w;}
  }
 }
 if(!isfinite(o.a.lo)||!isfinite(o.a.hi)||!isfinite(o.b.lo)||!isfinite(o.b.hi)||!isfinite(o.p))return -1;
 idx=t->n;t->ops[t->n++]=o;return idx;
}
static CI eval(const TAPE* t,CI x,SCIP_NLHDLRDATA* d,long* local)
{
 CI values[MAXN];int i,j;
 if(d->work+t->n>WORK||*local<t->n)return whole();
 d->work+=t->n;*local-=t->n;
 for(i=0;i<t->n;i++)
 {
  const OP* o=&t->ops[i];CI v=o->a;
  if(o->op==1)v=ca(cm(o->a,x),o->b);
  else if(o->op==2||o->op==3)for(j=0;j<o->n;j++)
  {CI c=values[t->edges[o->edge+j]];v=o->op==2?ca(v,cm(cp(t->weights[o->edge+j]),c)):cm(v,c);}
  else if(o->op==4)v=cw(values[t->edges[o->edge]],o->p);
  else if(o->op==5)v=ce(values[t->edges[o->edge]]);
  else if(o->op==6)v=cl(values[t->edges[o->edge]]);
  values[i]=v;
 }
 return values[t->n-1];
}
/* A complete cover is retained at every iteration. Point values only steer refinement. */
static CI range(SCIP* scip,GROUP* g,SCIP_NLHDLRDATA* d,SCIP_INTERVAL box,double slope)
{
 double ls[MAXCELLS],us[MAXCELLS],mn=INFINITY,mx=-INFINITY;CI vs[MAXCELLS],v;
 long left=(g->cached||slope!=0)?16384:100000;int n=1,i,k;double low,high,gap,best,a,b,m,tol;
 if(!usable(box.inf)||!usable(box.sup)||box.inf>box.sup)return whole();
 if(slope==0&&g->cached&&g->lo==box.inf&&g->hi==box.sup)return g->range;
 if(slope==0)
 {
  TEMPLATE* c;
  for(c=d->templates;c;c=c->next)if(c->lo<=box.inf&&box.sup<=c->hi&&memcmp(&c->tape,g->tape,sizeof(TAPE))==0)
  {g->cached=TRUE;g->lo=box.inf;g->hi=box.sup;g->range=c->range;return c->range;}
 }
 if(d->seconds+ticks()-d->entered>=10)return whole();
 ls[0]=box.inf;us[0]=box.sup;vs[0]=cs(eval(g->tape,ci(ls[0],us[0]),d,&left),cm(cp(slope),ci(ls[0],us[0])));
 v=cs(eval(g->tape,cp(ls[0]),d,&left),cm(cp(slope),cp(ls[0])));if(finiteci(v)){mn=fmin(mn,v.hi);mx=fmax(mx,v.lo);}
 v=cs(eval(g->tape,cp(us[0]),d,&left),cm(cp(slope),cp(us[0])));if(finiteci(v)){mn=fmin(mn,v.hi);mx=fmax(mx,v.lo);}
 while(n<MAXCELLS&&left>=3*g->tape->n&&d->work+3*g->tape->n<=WORK&&!SCIPisStopped(scip)&&d->seconds+ticks()-d->entered<10)
 {
  best=-1;k=0;low=INFINITY;high=-INFINITY;
  for(i=0;i<n;i++)
  {
   low=fmin(low,vs[i].lo);high=fmax(high,vs[i].hi);
   gap=fmax(mn-vs[i].lo,vs[i].hi-mx);if(gap>best){best=gap;k=i;}
  }
  tol=1e-3*fmax(1e-3,fmax(fabs(mn),fabs(mx)));
  if(isfinite(best)&&best<=tol)break;
  a=ls[k];b=us[k];m=a+(b-a)*.5;if(!(a<m&&m<b))break;
  v=cs(eval(g->tape,cp(m),d,&left),cm(cp(slope),cp(m)));if(finiteci(v)){mn=fmin(mn,v.hi);mx=fmax(mx,v.lo);}
  vs[n]=cs(eval(g->tape,ci(m,b),d,&left),cm(cp(slope),ci(m,b)));ls[n]=m;us[n]=b;
  vs[k]=cs(eval(g->tape,ci(a,m),d,&left),cm(cp(slope),ci(a,m)));us[k]=m;n++;
 }
 low=INFINITY;high=-INFINITY;for(i=0;i<n;i++){low=fmin(low,vs[i].lo);high=fmax(high,vs[i].hi);}
 v=ci(low,high);
 if(slope==0&&g->cached&&box.inf>=g->lo&&box.sup<=g->hi){v.lo=fmax(v.lo,g->range.lo);v.hi=fmin(v.hi,g->range.hi);}
 if(slope==0)
 {
  g->cached=TRUE;g->lo=box.inf;g->hi=box.sup;g->range=v;
  if(finiteci(v)&&d->ntemplates<128)
  {
   TEMPLATE* c=NULL;
   if(SCIPallocBlockMemory(scip,&c)==SCIP_OKAY)
   {memcpy(&c->tape,g->tape,sizeof(TAPE));c->lo=box.inf;c->hi=box.sup;c->range=v;c->next=d->templates;d->templates=c;d->ntemplates++;}
  }
 }
 return v;
}
static SCIP_INTERVAL convert(CI v)
{
 SCIP_INTERVAL r;r.inf=fmax(-SCIP_INTERVAL_INFINITY,v.lo);r.sup=fmin(SCIP_INTERVAL_INFINITY,v.hi);return r;
}
static CI native(SCIP_INTERVAL v){return ci(v.inf<=-SCIP_INTERVAL_INFINITY?-INFINITY:v.inf,v.sup>=SCIP_INTERVAL_INFINITY?INFINITY:v.sup);}

/* Cover both absolute and relative native bound feasibility allowances. If
 * |x-b| <= f max(1,|x|,|b|), then |x-b| <= f/(1-f) max(1,|b|). */
static CI variablebox(SCIP* scip,SCIP_VAR* v)
{
 double l=SCIPvarGetLbLocal(v),u=SCIPvarGetUbLocal(v),f=SCIPfeastol(scip);CI ratio;
 if(!usable(l)||!usable(u)||!(f>=0&&f<1))return whole();
 ratio=cd(cp(f),cs(cp(1),cp(f)));
 return ci(cs(cp(l),cm(ratio,cp(fmax(1,fabs(l))))).lo,ca(cp(u),cm(ratio,cp(fmax(1,fabs(u))))).hi);
}
static SCIP_INTERVAL carrierbox(SCIP* scip,const AFF* a)
{
 CI r=cp(a->b);int i;
 for(i=0;i<a->n;i++)r=ca(r,cm(cp(a->a[i]),variablebox(scip,a->vars[i])));
 return convert(r);
}

static SCIP_DECL_NLHDLRDETECT(detectComposite)
{
 SCIP_NLHDLRDATA* d=SCIPnlhdlrGetData(nlhdlr);SCIP_NLHDLREXPRDATA* data;int i,j,n,left,used,idx,nn;
 SCIP_EXPR** children;SCIP_Bool sum;double started;
 if(FLT_RADIX!=2||DBL_MANT_DIG!=53||DBL_MAX_EXP!=1024||DBL_MIN_EXP!=-1021||SCIPgetSubscipDepth(scip)>0||d->visits>=VISITS||d->seconds>=10)return SCIP_OKAY;
 if(SCIPgetStage(scip)==SCIP_STAGE_SOLVING&&SCIPgetDepth(scip)>0)return SCIP_OKAY;
 if(!d->applicable&&SCIPgetNRuns(scip)>1)return SCIP_OKAY;
#if defined(__FAST_MATH__)
 return SCIP_OKAY;
#endif
 started=ticks();d->entered=started;sum=SCIPisExprSum(scip,expr);n=sum?SCIPexprGetNChildren(expr):1;
 if(n>VISITS-d->visits){d->visits=VISITS;d->seconds+=ticks()-started;return SCIP_OKAY;}
 SCIP_CALL( SCIPallocBlockMemory(scip,&data) );memset(data,0,sizeof(*data));data->sum=sum;data->nchildren=n;
 SCIP_CALL( SCIPallocBlockMemoryArray(scip,&data->groups,n) );
 SCIP_CALL( SCIPallocBlockMemoryArray(scip,&data->membership,n) );for(i=0;i<n;i++)data->membership[i]=-1;
 children=sum?SCIPexprGetChildren(expr):&expr;
 for(i=0;i<n&&d->visits<VISITS;i++)
 {
  AFF a;TAPE probe;left=(int)fmin(256,VISITS-d->visits);used=left;
  if(!carrier(children[i],&a,&left)){d->visits+=used-left;continue;}
  d->visits+=used-left;memset(&probe,0,sizeof(probe));left=256;idx=compile(children[i],&a,&probe,&left);d->visits+=256-left;
  if(idx<0||probe.nl==0)continue;
  for(j=0;j<data->ng;j++)if(proportional(&a,&data->groups[j].carrier))break;
  if(j==data->ng){memset(&data->groups[j],0,sizeof(GROUP));data->groups[j].carrier=a;data->ng++;}
  data->membership[i]=j;
 }
 /* Compile each complete same-carrier group with its actual sum coefficients. */
 for(j=0;j<data->ng&&d->visits<VISITS;j++)
 {
  GROUP* g=&data->groups[j];TAPE* t;OP root;int kids[MAXN];double coefs[MAXN];
  SCIP_CALL( SCIPallocBlockMemory(scip,&t) );memset(t,0,sizeof(*t));nn=0;left=(int)fmin(256,VISITS-d->visits);used=left;
  SCIP_CALL( SCIPallocBlockMemoryArray(scip,&g->children,n) );
  for(i=0;i<n;i++)if(data->membership[i]==j)
  {
   idx=compile(children[i],&g->carrier,t,&left);if(idx<0||nn>=MAXN-1){left=-1;break;}
   kids[nn]=idx;coefs[nn]=sum?SCIPgetCoefsExprSum(expr)[i]:1;g->children[nn++]=i;
  }
  d->visits+=used-left;g->nt=nn;
  if(left<0||t->nl<2||t->n>=MAXN||t->ne+nn>MAXN*2)
  {SCIPfreeBlockMemory(scip,&t);continue;}
  memset(&root,0,sizeof(root));root.op=2;root.a=cp(0);root.n=nn;root.edge=t->ne;
  for(i=0;i<nn;i++){t->edges[t->ne]=kids[i];t->weights[t->ne++]=coefs[i];}t->ops[t->n++]=root;g->tape=t;
  SCIPcaptureExpr(g->carrier.expr);
  /* Activity usage only: default handlers supply any auxiliary columns. */
  SCIP_CALL( SCIPregisterExprUsageNonlinear(scip,g->carrier.expr,FALSE,TRUE,FALSE,FALSE) );
  d->applicable=TRUE;
 }
 nn=0;for(j=0;j<data->ng;j++)if(data->groups[j].tape)nn++;
 if(nn){*nlhdlrexprdata=data;*participating=SCIP_NLHDLR_METHOD_ACTIVITY|SCIP_NLHDLR_METHOD_SEPABOTH;}
 else
 {
  for(j=0;j<data->ng;j++)if(data->groups[j].children)SCIPfreeBlockMemoryArray(scip,&data->groups[j].children,n);
  SCIPfreeBlockMemoryArray(scip,&data->membership,n);SCIPfreeBlockMemoryArray(scip,&data->groups,n);SCIPfreeBlockMemory(scip,&data);
 }
 d->seconds+=ticks()-started;return SCIP_OKAY;
}
static SCIP_DECL_NLHDLRFREEEXPRDATA(freeCompositeExpr)
{
 SCIP_NLHDLREXPRDATA* x=*nlhdlrexprdata;int j;
 for(j=0;j<x->ng;j++)
 {
  GROUP* g=&x->groups[j];if(g->tape){SCIP_CALL( SCIPreleaseExpr(scip,&g->carrier.expr) );SCIPfreeBlockMemory(scip,&g->tape);}
  if(g->children)SCIPfreeBlockMemoryArray(scip,&g->children,x->nchildren);
 }
 SCIPfreeBlockMemoryArray(scip,&x->membership,x->nchildren);SCIPfreeBlockMemoryArray(scip,&x->groups,x->nchildren);SCIPfreeBlockMemory(scip,nlhdlrexprdata);return SCIP_OKAY;
}
static SCIP_DECL_NLHDLRINTEVAL(intevalComposite)
{
 SCIP_NLHDLRDATA* d=SCIPnlhdlrGetData(nlhdlr);SCIP_NLHDLREXPRDATA* x=nlhdlrexprdata;CI r=cp(x->sum?SCIPgetConstantExprSum(expr):0);int i,j;double started=ticks();d->entered=started;
 for(j=0;j<x->ng;j++)if(x->groups[j].tape)r=ca(r,range(scip,&x->groups[j],d,carrierbox(scip,&x->groups[j].carrier),0));
 for(i=0;i<x->nchildren;i++)if(x->membership[i]<0||!x->groups[x->membership[i]].tape)
  r=ca(r,cm(cp(x->sum?SCIPgetCoefsExprSum(expr)[i]:1),native(SCIPexprGetActivity(x->sum?SCIPexprGetChildren(expr)[i]:expr))));
 if(!isnan(r.lo)&&!isnan(r.hi))
 {SCIP_INTERVAL v=convert(r);if(v.inf>interval->inf||v.sup<interval->sup)d->acted=TRUE;*interval=v;}
 d->seconds+=ticks()-started;return SCIP_OKAY;
}
static SCIP_DECL_NLHDLRREVERSEPROP(reverseComposite)
{
 SCIP_NLHDLRDATA* d=SCIPnlhdlrGetData(nlhdlr);SCIP_NLHDLREXPRDATA* x=nlhdlrexprdata;int i,j,k;double started=ticks();d->entered=started;
 if(!x->sum)return SCIP_OKAY;
 for(i=0;i<x->nchildren&&!*infeasible;i++)if(x->membership[i]<0&&SCIPisExprVar(scip,SCIPexprGetChildren(expr)[i]))
 {
  CI r=cp(SCIPgetConstantExprSum(expr));double a=SCIPgetCoefsExprSum(expr)[i];int before=*nreductions;if(a==0)continue;
  for(j=0;j<x->ng;j++)if(x->groups[j].tape)r=ca(r,range(scip,&x->groups[j],d,carrierbox(scip,&x->groups[j].carrier),0));
  for(k=0;k<x->nchildren;k++)if(k!=i&&(x->membership[k]<0||!x->groups[x->membership[k]].tape))
   r=ca(r,cm(cp(SCIPgetCoefsExprSum(expr)[k]),native(SCIPgetExprBoundsNonlinear(scip,SCIPexprGetChildren(expr)[k]))));
  r=cd(cs(native(bounds),r),cp(a));
  if(r.lo<=r.hi){SCIP_CALL( SCIPtightenExprIntervalNonlinear(scip,SCIPexprGetChildren(expr)[i],convert(r),infeasible,nreductions) );}
  if(*nreductions>before||*infeasible)d->acted=TRUE;
 }
 d->seconds+=ticks()-started;return SCIP_OKAY;
}
/* Combine duplicate columns before export and pay for the actual stored coefficients.
 * This is needed even when each mathematical support was certified exactly. */
static void term(SCIP_VAR** vars,CI* coefs,int* n,SCIP_VAR* v,CI a)
{
 int k;for(k=0;k<*n;k++)if(vars[k]==v)break;
 if(k==*n){vars[k]=v;coefs[k]=cp(0);(*n)++;}coefs[k]=ca(coefs[k],a);
}
static SCIP_DECL_NLHDLRENFO(enfoComposite)
{
 SCIP_NLHDLRDATA* d=SCIPnlhdlrGetData(nlhdlr);SCIP_NLHDLREXPRDATA* x=nlhdlrexprdata;
 SCIP_VAR** vars;CI* coefs;double* stored;int j,i,k,n;double started=ticks();
 *result=SCIP_DIDNOTFIND;d->entered=started;
 if(branchcandonly||SCIPgetDepth(scip)!=0||SCIPisStopped(scip)||d->work>=WORK)return SCIP_OKAY;
 SCIP_CALL( SCIPallocBufferArray(scip,&vars,x->nchildren+MAXV) );
 SCIP_CALL( SCIPallocBufferArray(scip,&coefs,x->nchildren+MAXV) );
 SCIP_CALL( SCIPallocBufferArray(scip,&stored,x->nchildren+MAXV) );
 for(j=0;j<x->ng&&d->work<WORK;j++)if(x->groups[j].tape)
 {
  GROUP* g=&x->groups[j];SCIP_INTERVAL box=carrierbox(scip,&g->carrier);
  double t=g->carrier.b,h,a,b,slope,c,at=0;CI va,vb,r,constant,error=cp(0);long left=1024;SCIP_ROWPREP* row;SCIP_ROW* cut=NULL;SCIP_VAR* own=SCIPgetExprAuxVarNonlinear(expr);SCIP_Bool infeasible=FALSE;
  if(own==NULL||!SCIPvarIsActive(own))continue;
  if(!usable(box.inf)||!usable(box.sup)||box.inf>=box.sup)continue;
  for(i=0;i<g->carrier.n;i++)t+=g->carrier.a[i]*SCIPgetSolVal(scip,sol,g->carrier.vars[i]);
  h=(box.sup-box.inf)*1e-4;a=fmax(box.inf,t-h);b=fmin(box.sup,t+h);if(!(a<b))continue;
  va=eval(g->tape,cp(a),d,&left);vb=eval(g->tape,cp(b),d,&left);if(!finiteci(va)||!finiteci(vb))continue;
  slope=((vb.lo*.5+vb.hi*.5)-(va.lo*.5+va.hi*.5))/(b-a);if(!usable(slope)||slope==0)continue;
  r=range(scip,g,d,box,slope);if(!finiteci(r))continue;
  constant=ca(cp(overestimate?r.hi:r.lo),cm(cp(slope),cp(g->carrier.b)));
  if(x->sum)constant=ca(constant,cp(SCIPgetConstantExprSum(expr)));
  n=0;
  for(i=0;i<g->carrier.n;i++)term(vars,coefs,&n,g->carrier.vars[i],cm(cp(slope),cp(g->carrier.a[i])));
  for(i=0;i<x->nchildren;i++)if(x->membership[i]!=j)
  {
   SCIP_VAR* v=SCIPgetExprAuxVarNonlinear(SCIPexprGetChildren(expr)[i]);if(v==NULL)break;
   term(vars,coefs,&n,v,cp(SCIPgetCoefsExprSum(expr)[i]));
  }
  if(i<x->nchildren)continue;
  for(k=0;k<n;k++)
  {
   CI delta;stored[k]=coefs[k].lo*.5+coefs[k].hi*.5;
   if(vars[k]==own||!SCIPvarIsActive(vars[k])||!usable(stored[k])||!usable(SCIPvarGetLbLocal(vars[k]))||!usable(SCIPvarGetUbLocal(vars[k])))break;
   delta=cs(cp(stored[k]),coefs[k]);error=ca(error,cm(delta,variablebox(scip,vars[k])));
   at+=stored[k]*SCIPgetSolVal(scip,sol,vars[k]);
  }
  if(k<n)continue;
  constant=cs(constant,error);c=overestimate?constant.hi:constant.lo;if(!usable(c))continue;
  /* Only propose a support that still separates the parent at this solution. */
  if(overestimate? !SCIPisFeasLT(scip,at+c,SCIPgetSolVal(scip,sol,own)):!SCIPisFeasGT(scip,at+c,SCIPgetSolVal(scip,sol,own)))continue;
  SCIP_CALL( SCIPcreateRowprep(scip,&row,overestimate?SCIP_SIDETYPE_LEFT:SCIP_SIDETYPE_RIGHT,TRUE) );
  for(k=0;k<n;k++){SCIP_CALL( SCIPaddRowprepTerm(scip,row,vars[k],stored[k]) );}
  SCIP_CALL( SCIPaddRowprepTerm(scip,row,own,-1) );
  SCIProwprepAddConstant(row,c);
  (void)SCIPsnprintf(SCIProwprepGetName(row),SCIP_MAXSTRLEN,"composite_%s_%d",overestimate?"upper":"lower",j);
  SCIP_CALL( SCIPgetRowprepRowCons(scip,&cut,row,cons) );
  SCIPfreeRowprep(scip,&row);
  /* Certify the materialized SCIP_ROW, after column merging and side export.
   * There is no later rowprep cleanup or normalization. Unexpected columns or
   * aggregations refuse. The actual coefficient -q of the parent is retained. */
  {
   double q=0,side;CI proof;SCIP_Bool valid=TRUE;
   for(k=0;k<n;k++)stored[k]=0;
   for(i=0;i<SCIProwGetNNonz(cut);i++)
   {
    SCIP_VAR* v=SCIPcolGetVar(SCIProwGetCols(cut)[i]);double beta=SCIProwGetVals(cut)[i];
    if(v==own){q=-beta;continue;}
    for(k=0;k<n;k++)if(vars[k]==v)break;
    if(k==n||!usable(beta)){valid=FALSE;break;}stored[k]=beta;
   }
   if(!usable(q)||q<=0)valid=FALSE;
   if(valid)
   {
    error=cp(0);
    for(k=0;k<n;k++)error=ca(error,cm(cs(cp(stored[k]),cm(cp(q),coefs[k])),variablebox(scip,vars[k])));
    constant=ca(cp(overestimate?r.hi:r.lo),cm(cp(slope),cp(g->carrier.b)));
    if(x->sum)constant=ca(constant,cp(SCIPgetConstantExprSum(expr)));
    proof=ca(cs(error,cm(cp(q),constant)),cp(SCIProwGetConstant(cut)));
    side=overestimate?proof.lo:proof.hi;
    if(!usable(side))valid=FALSE;
    else if(overestimate)
    {
     SCIP_CALL( SCIPchgRowLhs(scip,cut,fmin(SCIProwGetLhs(cut),side)) );
     valid=SCIProwGetLhs(cut)<=side;
    }
    else
    {
     SCIP_CALL( SCIPchgRowRhs(scip,cut,fmax(SCIProwGetRhs(cut),side)) );
     valid=SCIProwGetRhs(cut)>=side;
    }
   }
   if(valid&&SCIPisCutEfficacious(scip,sol,cut))
   {
    SCIP_CALL( SCIPaddRow(scip,cut,FALSE,&infeasible) );d->acted=TRUE;
    *result=infeasible?SCIP_CUTOFF:SCIP_SEPARATED;
   }
  }
  SCIP_CALL( SCIPreleaseRow(scip,&cut) );if(infeasible)break;
 }
 SCIPfreeBufferArray(scip,&stored);SCIPfreeBufferArray(scip,&coefs);SCIPfreeBufferArray(scip,&vars);
 d->seconds+=ticks()-started;return SCIP_OKAY;
}

static SCIP_DECL_NLHDLREVALAUX(evalauxComposite)
{
 SCIP_NLHDLRDATA* d=SCIPnlhdlrGetData(nlhdlr);SCIP_NLHDLREXPRDATA* x=nlhdlrexprdata;
 SCIP_VAR* own=SCIPgetExprAuxVarNonlinear(expr);double started=ticks(),value=x->sum?SCIPgetConstantExprSum(expr):0;
 long left=16384;int j,i;d->entered=started;
 *auxvalue=own?SCIPgetSolVal(scip,sol,own):SCIP_INVALID;
 if(d->seconds>=10)return SCIP_OKAY;
 /* Evaluate scalar groups on the carrier, but the remainder on its native
  * columns. A midpoint is a separation proposal only, never a certificate. */
 for(j=0;j<x->ng;j++)if(x->groups[j].tape)
 {
  GROUP* g=&x->groups[j];double t=g->carrier.b;CI v;
  for(i=0;i<g->carrier.n;i++)t+=g->carrier.a[i]*SCIPgetSolVal(scip,sol,g->carrier.vars[i]);
  v=eval(g->tape,cp(t),d,&left);if(!finiteci(v))goto DONE;
  value+=v.lo*.5+v.hi*.5;
 }
 for(i=0;i<x->nchildren;i++)if(x->membership[i]<0||!x->groups[x->membership[i]].tape)
 {
  SCIP_VAR* var=SCIPgetExprAuxVarNonlinear(SCIPexprGetChildren(expr)[i]);if(!var)goto DONE;
  value+=SCIPgetCoefsExprSum(expr)[i]*SCIPgetSolVal(scip,sol,var);
 }
 if(isfinite(value))*auxvalue=value;
DONE:
 d->seconds+=ticks()-started;return SCIP_OKAY;
}
static SCIP_DECL_NLHDLREXIT(exitComposite)
{
 SCIP_NLHDLRDATA* d=SCIPnlhdlrGetData(nlhdlr);SCIP_Bool enabled;
 SCIP_CALL( SCIPgetBoolParam(scip,"nlhdlr/composite/enabled",&enabled) );if(!enabled||SCIPgetSubscipDepth(scip)>0)return SCIP_OKAY;
 while(d->templates){TEMPLATE* c=d->templates;d->templates=c->next;SCIPfreeBlockMemory(scip,&c);}d->ntemplates=0;
 SCIPinfoMessage(scip,NULL,"[feature] name=composite applicable=%d acted=%d seconds=%.9f\n",d->applicable,d->acted,d->seconds);
 return SCIP_OKAY;
}
static SCIP_DECL_NLHDLRINIT(initComposite)
{ SCIP_NLHDLRDATA* d=SCIPnlhdlrGetData(nlhdlr);SCIP_Bool enabled;SCIP_CALL( SCIPgetBoolParam(scip,"nlhdlr/composite/enabled",&enabled) );if(enabled)memset(d,0,sizeof(*d));return SCIP_OKAY; }
static SCIP_DECL_NLHDLRFREEHDLRDATA(freeComposite)
{
 SCIP_NLHDLRDATA* d=*nlhdlrdata;
 while(d->templates){TEMPLATE* c=d->templates;d->templates=c->next;SCIPfreeBlockMemory(scip,&c);}
 SCIPfreeBlockMemory(scip,nlhdlrdata);return SCIP_OKAY;
}
static SCIP_DECL_NLHDLRCOPYHDLR(copyComposite){return SCIPincludeNlhdlrComposite(targetscip);}
SCIP_RETCODE SCIPincludeNlhdlrComposite(SCIP* scip)
{
 SCIP_NLHDLR* h;SCIP_NLHDLRDATA* d;
 SCIP_CALL( SCIPallocBlockMemory(scip,&d) );memset(d,0,sizeof(*d));
 SCIP_CALL( SCIPincludeNlhdlrNonlinear(scip,&h,NAME,"certified whole scalar ranges",5,5,detectComposite,evalauxComposite,d) );
 SCIPnlhdlrSetCopyHdlr(h,copyComposite);SCIPnlhdlrSetFreeHdlrData(h,freeComposite);SCIPnlhdlrSetFreeExprData(h,freeCompositeExpr);
 SCIPnlhdlrSetInitExit(h,initComposite,exitComposite);SCIPnlhdlrSetProp(h,intevalComposite,reverseComposite);
 SCIPnlhdlrSetSepa(h,NULL,enfoComposite,NULL,NULL);
 /* The framework's enabled switch skips the callbacks entirely when off. */
 SCIP_CALL( SCIPsetBoolParam(scip,"nlhdlr/composite/enabled",FALSE) );
 return SCIP_OKAY;
}
