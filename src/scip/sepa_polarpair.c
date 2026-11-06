/* Additive polar-pair supports. Original expressions and NLP rows are untouched. */
#include "scip/sepa_polarpair.h"
#include "scip/cons_nonlinear.h"
#include "scip/cons_linear.h"
#include "scip/expr_var.h"
#include "scip/expr_sum.h"
#include "scip/expr_product.h"
#include "scip/expr_pow.h"
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define PP_MAX 32768
#define PP_WORK 2000000
#define PP_ANGLE 8
#define PP_GRID 65536

typedef struct { int n; SCIP_VAR* v[PP_ANGLE]; double a[PP_ANGLE]; double c; } ANGLE;
typedef struct { ANGLE a; int n; SCIP_VAR* f[3]; SCIP_VAR* y; int sine; int sign; int orient; SCIP_EXPR* arg; } TERM;
typedef struct { SCIP_VAR* x; SCIP_VAR* z; SCIP_VAR* u; } DIAG;
typedef struct { ANGLE a; double lo; double hi; } BAND;
struct SCIP_SepaData
{
   SCIP_Bool enabled, sharing, perspective, anglebounds;
   SCIP_Bool built;
   TERM* terms; int nt;
   DIAG* diag;
   BAND* bands; int nb;
   int work, rounds, cuts, applicable, tightenings;
};

static int anglecmp(const ANGLE* a, const ANGLE* b, int constant)
{
   int i;
   if( a->n != b->n ) return a->n < b->n ? -1 : 1;
   for( i=0; i<a->n; ++i )
   {
      int x=SCIPvarGetIndex(a->v[i]), y=SCIPvarGetIndex(b->v[i]);
      if(x!=y) return x<y?-1:1;
      if(a->a[i]!=b->a[i]) return a->a[i]<b->a[i]?-1:1;
   }
   if(constant && a->c!=b->c) return a->c<b->c?-1:1;
   return 0;
}
static int termcmp(const void* aa,const void* bb)
{
   const TERM* a=aa; const TERM* b=bb; int i,k;
   if(a->n!=b->n) return a->n<b->n?-1:1;
   for(i=0;i<a->n;++i) {k=SCIPvarGetIndex(a->f[i])-SCIPvarGetIndex(b->f[i]);if(k) return k<0?-1:1;}
   return anglecmp(&a->a,&b->a,TRUE);
}
static int bandcmp(const void* aa,const void* bb) {return anglecmp(&((const BAND*)aa)->a,&((const BAND*)bb)->a,FALSE);}
static int makeangle(SCIP* scip, SCIP_EXPR* e, ANGLE* a)
{
   int i,j,s;
   memset(a,0,sizeof(*a));
   if(SCIPisExprVar(scip,e)) {a->n=1;a->v[0]=SCIPgetVarExprVar(e);a->a[0]=1;}
   else if(SCIPisExprSum(scip,e))
   {
      a->n=SCIPexprGetNChildren(e); a->c=SCIPgetConstantExprSum(e);
      if(a->n<1 || a->n>PP_ANGLE || !isfinite(a->c)) return 0;
      for(i=0;i<a->n;++i)
      {
         if(!SCIPisExprVar(scip,SCIPexprGetChildren(e)[i])) return 0;
         a->v[i]=SCIPgetVarExprVar(SCIPexprGetChildren(e)[i]);a->a[i]=SCIPgetCoefsExprSum(e)[i];
         if(!isfinite(a->a[i]) || a->a[i]==0) return 0;
      }
   }
   else return 0;
   for(i=0;i<a->n;++i) for(j=i+1;j<a->n;++j)
      if(SCIPvarGetIndex(a->v[j])<SCIPvarGetIndex(a->v[i]))
      {SCIP_VAR* v=a->v[i];double d=a->a[i];a->v[i]=a->v[j];a->a[i]=a->a[j];a->v[j]=v;a->a[j]=d;}
   for(i=1;i<a->n;++i) if(a->v[i]==a->v[i-1]) return 0; /* never rounded collection */
   s=a->a[0]>0?1:-1;
   for(i=0;i<a->n;++i) a->a[i]*=s;
   a->c*=s; if(a->c==0) a->c=0;
   return s;
}
static unsigned dhash(SCIP_VAR* x,SCIP_VAR* z) {return ((unsigned)SCIPvarGetIndex(x)*2654435761u+(z?(unsigned)SCIPvarGetIndex(z)*2246822519u:0))%(2*PP_MAX);}
static SCIP_VAR* diagonal(SCIP_SEPADATA* d,SCIP_VAR* x,SCIP_VAR* z,SCIP_VAR* u)
{
   unsigned k=dhash(x,z);
   while(d->diag[k].x && (d->diag[k].x!=x || d->diag[k].z!=z)) {k=(k+1)%(2*PP_MAX);if(++d->work>PP_WORK)return NULL;}
   if(u && !d->diag[k].x) {d->diag[k].x=x;d->diag[k].z=z;d->diag[k].u=u;}
   return d->diag[k].u;
}
static SCIP_VAR* squarevar(SCIP* scip,SCIP_EXPR* e)
{
   if(SCIPisExprPower(scip,e) && SCIPgetExponentExprPow(e)==2 && SCIPisExprVar(scip,SCIPexprGetChildren(e)[0]))
      return SCIPgetVarExprVar(SCIPexprGetChildren(e)[0]);
   return NULL;
}
static SCIP_RETCODE collect(SCIP* scip,SCIP_SEPADATA* d,SCIP_Bool requireaux)
{
   SCIP_CONSHDLR* h=SCIPfindConshdlr(scip,"nonlinear"); SCIP_EXPRITER* it; int i,j;
   d->built=TRUE;
   SCIP_CALL(SCIPallocBlockMemoryArray(scip,&d->terms,PP_MAX));
   SCIP_CALL(SCIPallocBlockMemoryArray(scip,&d->diag,2*PP_MAX));memset(d->diag,0,2*PP_MAX*sizeof(*d->diag));
   SCIP_CALL(SCIPallocBlockMemoryArray(scip,&d->bands,PP_MAX));
   if(!h)return SCIP_OKAY;
   SCIP_CALL(SCIPcreateExpriter(scip,&it));SCIP_CALL(SCIPexpriterInit(it,NULL,SCIP_EXPRITER_DFS,FALSE));
   for(i=0;i<SCIPconshdlrGetNConss(h) && d->work<PP_WORK;++i)
   {
      SCIP_CONS* cons=SCIPconshdlrGetConss(h)[i]; SCIP_EXPR* e;
      if(SCIPconsIsLocal(cons))continue;
      for(e=SCIPexpriterRestartDFS(it,SCIPgetExprNonlinear(cons));!SCIPexpriterIsEnd(it);e=SCIPexpriterGetNext(it))
      {
         SCIP_VAR* y; SCIP_VAR* x; int n; SCIP_EXPR** ch;
         if(++d->work>PP_WORK)break;
         y=SCIPgetExprAuxVarNonlinear(e); if(requireaux && !y)continue;
         x=squarevar(scip,e); if(x) {diagonal(d,x,NULL,y);continue;}
         n=SCIPexprGetNChildren(e);ch=SCIPexprGetChildren(e);
         if(!SCIPisExprProduct(scip,e) || n<2 || n>4 || SCIPgetCoefExprProduct(e)!=1)continue;
         if(n==2)
         {
            for(j=0;j<2;++j)
               if(SCIPisExprVar(scip,ch[j]) && (x=squarevar(scip,ch[1-j]))!=NULL)
               {SCIP_VAR* z=SCIPgetVarExprVar(ch[j]);if(SCIPvarIsBinary(z))diagonal(d,x,z,y);}
         }
         if(d->nt<PP_MAX)
         {
            TERM t;SCIP_EXPR* tr=NULL;int ok=1;
            memset(&t,0,sizeof(t));t.y=y;
            for(j=0;j<n;++j)
            {
               const char* name=SCIPexprhdlrGetName(SCIPexprGetHdlr(ch[j]));
               if(SCIPisExprVar(scip,ch[j]) && t.n<3)t.f[t.n++]=SCIPgetVarExprVar(ch[j]);
               else if(!tr && (!strcmp(name,"cos") || !strcmp(name,"sin"))) {tr=ch[j];t.sine=!strcmp(name,"sin");}
               else ok=0;
            }
            if(!ok || !tr || t.n!=n-1)continue;
            t.arg=SCIPexprGetChildren(tr)[0];t.sign=makeangle(scip,t.arg,&t.a);if(!t.sign)continue;t.orient=t.sign;
            if(!t.sine)t.sign=1;
            for(j=0;j<t.n;++j) {int k;for(k=j+1;k<t.n;++k)if(SCIPvarGetIndex(t.f[k])<SCIPvarGetIndex(t.f[j])){SCIP_VAR* v=t.f[j];t.f[j]=t.f[k];t.f[k]=v;}}
            if((t.n>1 && t.f[0]==t.f[1]) || (t.n>2 && t.f[1]==t.f[2]))continue;
            d->terms[d->nt++]=t;
         }
         else d->work=PP_WORK+1;
      }
   }
   SCIPfreeExpriter(&it);
   if(d->work>PP_WORK) {d->nt=0;return SCIP_OKAY;}
   qsort(d->terms,(size_t)d->nt,sizeof(*d->terms),termcmp);
   /* Source rows are matched exactly to the argument's variable part. */
   if(d->anglebounds)
   for(i=0;i<SCIPgetNConss(scip) && d->work<PP_WORK && d->nb<PP_MAX;++i)
   {
      SCIP_CONS* cons=SCIPgetConss(scip)[i];BAND b;int n,sgn;
      if(SCIPconsIsLocal(cons) || strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)),"linear"))continue;
      n=SCIPgetNVarsLinear(scip,cons);if(n<1 || n>PP_ANGLE)continue;
      memset(&b,0,sizeof(b));b.a.n=n;
      for(j=0;j<n;++j){b.a.v[j]=SCIPgetVarsLinear(scip,cons)[j];b.a.a[j]=SCIPgetValsLinear(scip,cons)[j];}
      for(j=0;j<n;++j){int k;for(k=j+1;k<n;++k)if(SCIPvarGetIndex(b.a.v[k])<SCIPvarGetIndex(b.a.v[j])){SCIP_VAR* v=b.a.v[j];double a=b.a.a[j];b.a.v[j]=b.a.v[k];b.a.a[j]=b.a.a[k];b.a.v[k]=v;b.a.a[k]=a;}}
      sgn=b.a.a[0]>0?1:-1;for(j=0;j<n;++j)b.a.a[j]*=sgn;
      b.lo=sgn>0?SCIPgetLhsLinear(scip,cons):-SCIPgetRhsLinear(scip,cons);
      b.hi=sgn>0?SCIPgetRhsLinear(scip,cons):-SCIPgetLhsLinear(scip,cons);
      d->bands[d->nb++]=b;d->work+=n;
   }
   qsort(d->bands,(size_t)d->nb,sizeof(*d->bands),bandcmp);
   return SCIP_OKAY;
}

/* Native row conversion is part of certification, not a trusted cleanup step. */
static SCIP_RETCODE addrow(SCIP* scip,SCIP_SEPA* sepa,SCIP_VAR** vars,double* coefs,int n,double rhs,SCIP_RESULT* result)
{
   SCIP_ROW* row=NULL;SCIP_Bool infeasible=FALSE;int i,j;SCIP_Bool valid=TRUE;
   SCIP_SEPADATA* d=SCIPsepaGetData(sepa);
   if(d->cuts>=4096 || !isfinite(rhs))return SCIP_OKAY;
   for(i=0;i<n;++i)
   {
      if(!vars[i] || !SCIPvarIsActive(vars[i]) || !isfinite(coefs[i]))return SCIP_OKAY;
      if(coefs[i]!=0 && (SCIPisZero(scip,coefs[i]) || (SCIPisIntegral(scip,coefs[i]) && coefs[i]!=round(coefs[i]))))return SCIP_OKAY;
      for(j=0;j<i;++j)if(vars[i]==vars[j])return SCIP_OKAY;
   }
   SCIP_CALL(SCIPcreateEmptyRowSepa(scip,&row,sepa,"polarpair",-SCIPinfinity(scip),rhs,FALSE,FALSE,TRUE));
   /* No rowprep; each distinct active column is inserted once. */
   for(i=0;i<n;++i)if(coefs[i]!=0)SCIP_CALL(SCIPaddVarToRow(scip,row,vars[i],coefs[i]));
   SCIP_CALL(SCIPflushRowExtensions(scip,row));
   if(SCIProwGetConstant(row)!=0 || SCIProwGetRhs(row)!=rhs || !SCIPisInfinity(scip,-SCIProwGetLhs(row)))valid=FALSE;
   {
      int nz=0;
      for(i=0;i<n;++i)if(coefs[i]!=0)++nz;
      if(SCIProwGetNNonz(row)!=nz)valid=FALSE;
      for(i=0;i<SCIProwGetNNonz(row);++i)
      {
         SCIP_VAR* v=SCIPcolGetVar(SCIProwGetCols(row)[i]);
         for(j=0;j<n && vars[j]!=v;++j){}
         if(j==n || SCIProwGetVals(row)[i]!=coefs[j])valid=FALSE;
      }
   }
   if(valid && SCIPisCutEfficacious(scip,NULL,row))
   {
      SCIP_CALL(SCIPaddRow(scip,row,FALSE,&infeasible));
      /* sepastore does not clean rows. Recheck its actual stored payload too;
       * if an insertion hook changed it, discard the pending cuts and refuse. */
      valid=SCIProwGetConstant(row)==0 && SCIProwGetRhs(row)==rhs;
      for(i=0;i<SCIProwGetNNonz(row);++i)
      {
         SCIP_VAR* v=SCIPcolGetVar(SCIProwGetCols(row)[i]);
         for(j=0;j<n && vars[j]!=v;++j){}
         if(j==n || SCIProwGetVals(row)[i]!=coefs[j])valid=FALSE;
      }
      {int nz=0;for(i=0;i<n;++i)nz+=coefs[i]!=0;if(nz!=SCIProwGetNNonz(row))valid=FALSE;}
      if(!valid)
      {
         SCIP_CALL(SCIPclearCuts(scip));
         SCIP_CALL(SCIPreleaseRow(scip,&row));
         return SCIP_OKAY;
      }
      ++d->cuts;*result=infeasible?SCIP_CUTOFF:SCIP_SEPARATED;
   }
   SCIP_CALL(SCIPreleaseRow(scip,&row));return SCIP_OKAY;
}
static void direction(double* x,int n,double* a)
{
   double m=0,norm;int64_t sq=0;int i;int k[3]={0,0,0};
   for(i=0;i<n;++i){if(!isfinite(x[i])){memset(a,0,(size_t)n*sizeof(*a));return;}m=fmax(m,fabs(x[i]));}
   if(m==0){memset(a,0,(size_t)n*sizeof(*a));return;}
   norm=0;for(i=0;i<n;++i)norm+=(x[i]/m)*(x[i]/m);norm=sqrt(norm);
   for(i=0;i<n;++i){k[i]=(int)trunc((x[i]/m)/norm*PP_GRID);sq+=(int64_t)k[i]*k[i];}
   if(sq>(int64_t)PP_GRID*PP_GRID){memset(a,0,(size_t)n*sizeof(*a));return;}
   for(i=0;i<n;++i)a[i]=(double)k[i]/PP_GRID;
}
/* Dyadic chord planes; every multiplication below has at most 53 integer bits. */
static SCIP_RETCODE anglecuts(SCIP* scip,SCIP_SEPA* sepa,TERM* p,TERM* terms,int n,SCIP_RESULT* result)
{
   SCIP_SEPADATA* d=SCIPsepaGetData(sepa);BAND key,*b;int first,last,i,j,tight=0;double lo,hi,h;int64_t ih,ik;
   key.a=p->a;b=bsearch(&key,d->bands,(size_t)d->nb,sizeof(*d->bands),bandcmp);
   if(!b)return SCIP_OKAY;
   first=(int)(b-d->bands);last=first+1;
   while(first>0 && !bandcmp(&key,&d->bands[first-1]))--first;
   while(last<d->nb && !bandcmp(&key,&d->bands[last]))++last;
   lo=-SCIPinfinity(scip);hi=SCIPinfinity(scip);
   for(i=first;i<last;++i){lo=fmax(lo,d->bands[i].lo);hi=fmin(hi,d->bands[i].hi);}
   if(SCIPisInfinity(scip,-lo) || SCIPisInfinity(scip,hi))return SCIP_OKAY;
   /* Outward addition, including a possibly nonzero argument offset. */
   lo=nextafter(lo+p->a.c,-INFINITY);hi=nextafter(hi+p->a.c,INFINITY);
   for(i=0;i<n;++i)
   {
      SCIP_INTERVAL interval;SCIP_Bool cutoff=FALSE;
      interval.inf=terms[i].orient>0?lo:-hi;interval.sup=terms[i].orient>0?hi:-lo;
      SCIP_CALL(SCIPtightenExprIntervalNonlinear(scip,terms[i].arg,interval,&cutoff,&tight));
      if(cutoff){d->tightenings+=tight+1;*result=SCIP_CUTOFF;return SCIP_OKAY;}
   }
   d->tightenings+=tight;
   if(tight && *result!=SCIP_SEPARATED)*result=SCIP_REDUCEDDOM;
   h=fmax(fabs(lo),fabs(hi));if(!isfinite(h) || h>=1)return SCIP_OKAY;
   ih=(int64_t)ceil(h*1024);ik=(2*1024*1024-ih*ih)/(2*1024); /* k <= 1-h^2/2 */
   if(ik<=0)return SCIP_OKAY;
   if(p->n==1)
   {
      double sign=SCIPvarGetLbGlobal(p->f[0])>=0?1:(SCIPvarGetUbGlobal(p->f[0])<=0?-1:0);
      if(sign){SCIP_VAR* v[2]={p->y,p->f[0]};double a[2]={-sign,sign*(double)ik/1024};SCIP_CALL(addrow(scip,sepa,v,a,2,0,result));}
   }
   else if(p->n==2)
   {
      double sign[2];int64_t bound[2][2];int ok=1;
      for(i=0;i<2;++i)
      {
         double lb=SCIPvarGetLbGlobal(p->f[i]),ub=SCIPvarGetUbGlobal(p->f[i]);
         sign[i]=lb>=0?1:(ub<=0?-1:0);
         if(!sign[i] || SCIPisInfinity(scip,fmax(fabs(lb),fabs(ub))) || fmax(fabs(lb),fabs(ub))>16){ok=0;break;}
         bound[0][i]=(int64_t)floor((sign[i]>0?lb:-ub)*1024);
         bound[1][i]=(int64_t)ceil((sign[i]>0?ub:-lb)*1024);
      }
      if(ok)for(j=0;j<2 && *result!=SCIP_CUTOFF;++j)
      {
         int64_t l=bound[j][0],r=bound[j][1];SCIP_VAR* v[3]={p->y,p->f[0],p->f[1]};
         double a[3]={-sign[0]*sign[1],(double)(ik*r)/1048576*sign[0],(double)(ik*l)/1048576*sign[1]};
         double rhs=(double)(ik*l*r)/1073741824;
         SCIP_CALL(addrow(scip,sepa,v,a,3,rhs,result));
      }
   }
   return SCIP_OKAY;
}
static SCIP_RETCODE separate(SCIP* scip,SCIP_SEPA* sepa,SCIP_RESULT* result)
{
   SCIP_SEPADATA* d=SCIPsepaGetData(sepa);int start=0,roundcuts=d->cuts;
   while(start<d->nt && d->cuts-roundcuts<512 && *result!=SCIP_CUTOFF)
   {
      int end=start+1,i;TERM *p=NULL,*q=NULL;double ps=1,qs=1;
      while(end<d->nt && termcmp(&d->terms[start],&d->terms[end])==0)++end;
      for(i=start;i<end;++i){if(d->terms[i].sine){if(!q)q=&d->terms[i];}else if(!p)p=&d->terms[i];}
      if(!p || !q){start=end;continue;}
      ps=p->sign;qs=q->sign;++d->applicable;
      if(d->anglebounds)SCIP_CALL(anglecuts(scip,sepa,p,&d->terms[start],end-start,result));
      if(d->sharing)
      for(i=start;i<end && *result!=SCIP_CUTOFF;++i)
      {
         TERM* t=&d->terms[i];TERM* r=t->sine?q:p;
         if(t->y!=r->y)
         {SCIP_VAR* v[2]={t->y,r->y};double a[2]={1,-(double)(t->sign*r->sign)};SCIP_CALL(addrow(scip,sepa,v,a,2,0,result));a[0]=-a[0];a[1]=-a[1];SCIP_CALL(addrow(scip,sepa,v,a,2,0,result));}
      }
      if(d->enabled && *result!=SCIP_CUTOFF)
      {
         SCIP_VAR *u=NULL,*v=NULL;SCIP_VAR* z=NULL;SCIP_VAR* f[2];int nf=0;
         for(i=0;i<p->n;++i)if(p->n==3 && SCIPvarIsBinary(p->f[i])){if(z){nf=3;break;}z=p->f[i];}else if(nf<2)f[nf++]=p->f[i];else ++nf;
         if(p->n==1)
         {
            double sign=SCIPvarGetLbGlobal(p->f[0])>=0?1:(SCIPvarGetUbGlobal(p->f[0])<=0?-1:0);
            if(sign)
            {double x[2]={ps*SCIPgetSolVal(scip,NULL,p->y),qs*SCIPgetSolVal(scip,NULL,q->y)},a[2];SCIP_VAR* vv[3]={p->y,q->y,p->f[0]};double cc[3];direction(x,2,a);cc[0]=ps*a[0];cc[1]=qs*a[1];cc[2]=-sign;SCIP_CALL(addrow(scip,sepa,vv,cc,3,0,result));}
         }
         else if(nf==2 && (!z || d->perspective))
         {
            u=diagonal(d,f[0],z,NULL);v=diagonal(d,f[1],z,NULL);
            if(u && v && SCIPvarGetLbGlobal(u)>=0 && SCIPvarGetLbGlobal(v)>=0)
            {double x[3]={2*ps*SCIPgetSolVal(scip,NULL,p->y),2*qs*SCIPgetSolVal(scip,NULL,q->y),SCIPgetSolVal(scip,NULL,u)-SCIPgetSolVal(scip,NULL,v)},a[3];SCIP_VAR* vv[4]={p->y,q->y,u,v};double cc[4];direction(x,3,a);cc[0]=2*ps*a[0];cc[1]=2*qs*a[1];cc[2]=a[2]-1;cc[3]=-a[2]-1;SCIP_CALL(addrow(scip,sepa,vv,cc,4,0,result));}
         }
      }
      start=end;
   }
   return SCIP_OKAY;
}
static SCIP_DECL_SEPAEXECLP(execPolar)
{
   SCIP_SEPADATA* d=SCIPsepaGetData(sepa);
   *result=SCIP_DIDNOTRUN;
   if((!d->enabled && !d->sharing && !d->anglebounds) || depth!=0 || d->rounds>=8 || SCIPgetSubscipDepth(scip)>0)return SCIP_OKAY;
   if(!d->built)SCIP_CALL(collect(scip,d,TRUE));
   ++d->rounds;*result=SCIP_DIDNOTFIND;
   SCIP_CALL(separate(scip,sepa,result));return SCIP_OKAY;
}
static SCIP_DECL_SEPAEXITSOL(exitPolar)
{
   SCIP_SEPADATA* d=SCIPsepaGetData(sepa);
   if(d->built)SCIPinfoMessage(scip,NULL,"[feature] name=polarpair applicable=%d acted=%d seconds=%.6f\n",d->applicable>0,d->cuts>0 || d->tightenings>0,SCIPsepaGetTime(sepa));
   if(d->terms)SCIPfreeBlockMemoryArray(scip,&d->terms,PP_MAX);
   if(d->diag)SCIPfreeBlockMemoryArray(scip,&d->diag,2*PP_MAX);
   if(d->bands)SCIPfreeBlockMemoryArray(scip,&d->bands,PP_MAX);
   d->built=FALSE;d->nt=d->nb=d->work=d->rounds=d->cuts=d->applicable=d->tightenings=0;
   return SCIP_OKAY;
}
static SCIP_DECL_SEPAFREE(freePolar)
{SCIP_SEPADATA* d=SCIPsepaGetData(sepa);SCIPfreeBlockMemory(scip,&d);SCIPsepaSetData(sepa,NULL);return SCIP_OKAY;}
static SCIP_DECL_SEPACOPY(copyPolar) {SCIP_CALL(SCIPincludeSepaPolarpair(scip));return SCIP_OKAY;}
SCIP_RETCODE SCIPincludeSepaPolarpair(SCIP* scip)
{
   SCIP_SEPADATA* d;SCIP_SEPA* sepa;
   SCIP_CALL(SCIPallocBlockMemory(scip,&d));memset(d,0,sizeof(*d));
   SCIP_CALL(SCIPincludeSepaBasic(scip,&sepa,"polarpair","certified additive polar-pair supports",100,1,1,FALSE,FALSE,execPolar,NULL,d));
   SCIP_CALL(SCIPsetSepaCopy(scip,sepa,copyPolar));SCIP_CALL(SCIPsetSepaFree(scip,sepa,freePolar));SCIP_CALL(SCIPsetSepaExitsol(scip,sepa,exitPolar));
   SCIP_CALL(SCIPaddBoolParam(scip,"separating/polarpair/enabled","enable polar cone supports",&d->enabled,FALSE,FALSE,NULL,NULL));
   SCIP_CALL(SCIPaddBoolParam(scip,"separating/polarpair/sharing","link opposite-orientation pair auxiliaries",&d->sharing,FALSE,FALSE,NULL,NULL));
   SCIP_CALL(SCIPaddBoolParam(scip,"separating/polarpair/perspective","include switched pair cones",&d->perspective,FALSE,FALSE,NULL,NULL));
   SCIP_CALL(SCIPaddBoolParam(scip,"separating/polarpair/anglebounds","transfer matched linear angle bounds and add symmetric chords",&d->anglebounds,FALSE,FALSE,NULL,NULL));
   return SCIP_OKAY;
}
