/* Bounded direct-selector F1 recognition; all arithmetic uses stored dyadics.
 * See doc/nuclear-root-bounds.md for the source proof and refusal contract. */
#include "scip/presol_nuclear.h"
#include "scip/scip.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"
#include "scip/intervalarith.h"
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <float.h>
#include <fenv.h>
#if defined(__SSE2__)
#include <xmmintrin.h>
#endif

#define NV 1024
#define NR 1024
#define NP 64
#define HT 2048
#define TOTALWORK 2000000u
#define VISITS 20000
#define NAME "nuclear"
__extension__ typedef unsigned __int128 U;
typedef struct { U m; int e,s; } D;
typedef struct { int a,b; D c; } Term; /* -1,-1 constant; a,-1 linear */
typedef struct { int n; Term t[NP]; } Poly;
typedef struct { Poly p; D lo,hi; int li,ui; } Row;
typedef struct {
 SCIP* scip; double timelimit; unsigned work,visits; int ok; const char* reason;
 int nv,nr,target,nh,nt,ng; SCIP_VAR* vars[NV]; int ptr[HT], sig[HT];
 Row rows[NR]; int inc[NV],next[NR*NP],ir[NR*NP],ni;
 int burn[NV],flux[NV],incoming[NV],node[NV],time[NV],phnode[NV],phtime[NV];
 int ks[NV],ps[NV],ls[NV],selector[NV],group[NV],role[NV],typerole[NV],pred[NV];
 D alpha,K,V[NV],c[NV],G[NV]; int gi[NV],gj[NV],ne;
} Context;
struct SCIP_PresolData { SCIP_Bool enabled; SCIP_VAR* orig; SCIP_VAR* trans; double cap; };
static D zero(void){D z={0,0,0};return z;}
static D one(void){D z={1,0,1};return z;}
static int tick(Context* c,unsigned n){
 if(!c->ok)return 0;
 if(n>TOTALWORK-c->work){c->ok=0;c->reason="work";return 0;}
 c->work+=n;
 if(SCIPgetSolvingTime(c->scip)>=c->timelimit||SCIPisStopped(c->scip)){c->ok=0;c->reason="deadline";return 0;}
 return 1;
}
#define NEED(c,x,msg) do { if(!(x)){if((c)->ok){(c)->ok=0;(c)->reason=(msg);}return 0;} } while(0)
static int bits(U a){return a>>64 ? 128-__builtin_clzll((unsigned long long)(a>>64)) : a ? 64-__builtin_clzll((unsigned long long)a) : 0;}
static D norm(Context* c,U m,int e,int s){
 D z=zero();if(!tick(c,128))return z;
 if(!m)return z;
 while(!(m&1)){m>>=1;++e;}
 if(bits(m)>120||e< -4096||e>4096){c->ok=0;c->reason="dyadic storage";return z;}
 z.m=m;z.e=e;z.s=s;return z;
}
static D dec(Context* c,double x){
 uint64_t u,f;unsigned e;
 if(!tick(c,1))return zero();
 if(!isfinite(x)||fabs(x)>=SCIPinfinity(c->scip)){c->ok=0;c->reason="nonfinite";return zero();}
 memcpy(&u,&x,8);e=(unsigned)(u>>52)&2047;f=u&UINT64_C(0xfffffffffffff);
 if(e)f|=UINT64_C(0x10000000000000);
 return norm(c,f,e?(int)e-1075:-1074,u>>63?-1:1);
}
static D neg(D a){a.s=-a.s;return a;}
static D add(Context* c,D a,D b){
 int e,da,db;U x,y;if(!tick(c,1))return zero();if(!a.m)return b;if(!b.m)return a;
 e=a.e<b.e?a.e:b.e;da=a.e-e;db=b.e-e;
 if(da>120||db>120||bits(a.m)+da>120||bits(b.m)+db>120){c->ok=0;c->reason="dyadic alignment";return zero();}
 x=a.m<<da;y=b.m<<db;
 return a.s==b.s?norm(c,x+y,e,a.s):x>=y?norm(c,x-y,e,a.s):norm(c,y-x,e,b.s);
}
static D mul(Context* c,D a,D b){
 if(!tick(c,1))return zero();
 if(bits(a.m)+bits(b.m)>127){c->ok=0;c->reason="dyadic product";return zero();}
 return norm(c,a.m*b.m,a.e+b.e,a.s*b.s);
}
static int eq(Context* c,D a,D b){return tick(c,1)&&a.m==b.m&&a.e==b.e&&a.s==b.s;}
static int isint(Context* c,D a,int v){D d=v==0?zero():one();if(v<0)d=neg(d);return eq(c,a,d);}
static int key(Term a,Term b){return a.a!=b.a?(a.a>b.a?1:-1):a.b!=b.b?(a.b>b.b?1:-1):0;}
static int put(Context* c,Poly* p,int a,int b,D v){
 int i,j;Term t;if(!tick(c,1))return 0;if(!v.m)return 1;
 if(b>=0&&a>b){j=a;a=b;b=j;}t=(Term){a,b,v};
 for(i=0;i<p->n;i++){
  NEED(c,tick(c,1),"work");j=key(p->t[i],t);
  if(j==0){p->t[i].c=add(c,p->t[i].c,v);if(!p->t[i].c.m){for(j=i+1;j<p->n;j++){NEED(c,tick(c,1),"work");p->t[j-1]=p->t[j];}--p->n;}return c->ok;}
  if(j>0)break;
 }
 NEED(c,p->n<NP,"polynomial terms");for(j=p->n;j>i;j--){NEED(c,tick(c,1),"work");p->t[j]=p->t[j-1];}p->t[i]=t;++p->n;return c->ok;
}
static int padd(Context* c,Poly* a,const Poly* b,D scale){int i;for(i=0;i<b->n;i++){NEED(c,tick(c,1)&&put(c,a,b->t[i].a,b->t[i].b,mul(c,b->t[i].c,scale)),"polynomial add");}return c->ok;}
static int pmul(Context* c,Poly* out,const Poly* a,const Poly* b){
 int i,j,x[4],n,k;out->n=0;
 for(i=0;i<a->n;i++)for(j=0;j<b->n;j++){
  NEED(c,tick(c,5),"work");n=0;
  if(a->t[i].a>=0)x[n++]=a->t[i].a;
  if(a->t[i].b>=0)x[n++]=a->t[i].b;
  if(b->t[j].a>=0)x[n++]=b->t[j].a;
  if(b->t[j].b>=0)x[n++]=b->t[j].b;
  NEED(c,n<=2,"degree");k=n?x[0]:-1;
  NEED(c,put(c,out,k,n==2?x[1]:-1,mul(c,a->t[i].c,b->t[j].c)),"product terms");
 }return c->ok;
}
static unsigned slot(SCIP_VAR* v){return (unsigned)(((uintptr_t)v>>4)*UINT64_C(11400714819323198485))&(HT-1);}
static int vid(Context* c,SCIP_VAR* v){unsigned h=slot(v);while(c->ptr[h]){if(!tick(c,1))return -1;if(c->vars[c->ptr[h]-1]==v)return c->ptr[h]-1;h=(h+1)&(HT-1);}c->ok=0;c->reason="foreign variable";return -1;}
static int expand(Context* c,SCIP_EXPR* e,Poly* p,int depth){
 int n,i,j;Poly a,b;const char* h;SCIP_EXPR** ch;
 NEED(c,tick(c,1)&&++c->visits<=VISITS&&depth<=64,"expression visits/depth");
 n=SCIPexprGetNChildren(e);ch=SCIPexprGetChildren(e);h=SCIPexprhdlrGetName(SCIPexprGetHdlr(e));
 NEED(c,n>=0&&n<=1024,"expression arity");p->n=0;
 if(!strcmp(h,"var")){j=vid(c,SCIPgetVarExprVar(e));return j>=0&&n==0&&put(c,p,j,-1,one());}
 if(!strcmp(h,"val"))return n==0&&put(c,p,-1,-1,dec(c,SCIPgetValueExprValue(e)));
 if(!strcmp(h,"sum")){
  NEED(c,put(c,p,-1,-1,dec(c,SCIPgetConstantExprSum(e))),"sum constant");
  for(i=0;i<n;i++){NEED(c,tick(c,1)&&expand(c,ch[i],&a,depth+1)&&padd(c,p,&a,dec(c,SCIPgetCoefsExprSum(e)[i])),"sum");}return c->ok;
 }
 if(!strcmp(h,"prod")){
  NEED(c,put(c,p,-1,-1,dec(c,SCIPgetCoefExprProduct(e))),"product coefficient");
  for(i=0;i<n;i++){NEED(c,tick(c,1)&&expand(c,ch[i],&a,depth+1)&&pmul(c,&b,p,&a),"product");NEED(c,tick(c,(unsigned)((sizeof(Poly)+63)/64)),"polynomial copy");*p=b;}return c->ok;
 }
 if(!strcmp(h,"pow")){
  NEED(c,n==1&&SCIPgetExponentExprPow(e)==2.0,"power");NEED(c,expand(c,ch[0],&a,depth+1),"square");return pmul(c,p,&a,&a);
 }
 NEED(c,0,"unsupported expression");
}
static uint64_t hashD(D a){return (uint64_t)a.m^(uint64_t)(a.m>>64)^((uint64_t)(unsigned)a.e<<32)^(unsigned)a.s;}
static unsigned rhash(Context* c,const Row* r){
 uint64_t h=hashD(r->lo)+3*hashD(r->hi)+r->li+7*r->ui;int i;
 for(i=0;i<r->p.n;i++){if(!tick(c,1))return 0;h=(h^hashD(r->p.t[i].c)^((unsigned)r->p.t[i].a+1)^((uint64_t)((unsigned)r->p.t[i].b+1)<<32))*UINT64_C(1099511628211);}return (unsigned)h&(HT-1);
}
static int same(Context* c,const Row* a,const Row* b){int i;if(!tick(c,1)||a->p.n!=b->p.n||a->li!=b->li||a->ui!=b->ui||!eq(c,a->lo,b->lo)||!eq(c,a->hi,b->hi))return 0;for(i=0;i<a->p.n;i++)if(!tick(c,1)||key(a->p.t[i],b->p.t[i])||!eq(c,a->p.t[i].c,b->p.t[i].c))return 0;return c->ok;}
static int find(Context* c,const Row* r){unsigned h=rhash(c,r);while(c->sig[h]){if(!tick(c,1))return -1;if(same(c,r,&c->rows[c->sig[h]-1]))return c->sig[h]-1;h=(h+1)&(HT-1);}return -1;}
static int sides(Context* c,const Row* r,int v){return !r->li&&!r->ui&&isint(c,r->lo,v)&&isint(c,r->hi,v);}
static int acquire(Context* c){
 SCIP_VAR** vs=SCIPgetOrigVars(c->scip);SCIP_CONS** cs=SCIPgetOrigConss(c->scip);int i,j,k;unsigned h;double lo,hi;const char* hn;
 c->nv=SCIPgetNOrigVars(c->scip);c->nr=SCIPgetNOrigConss(c->scip);c->target=-1;
 NEED(c,SCIPgetNActivePricers(c->scip)==0,"active pricing");
 NEED(c,c->nv>0&&c->nv<=NV&&c->nr>0&&c->nr<=NR,"dimensions");
 NEED(c,SCIPgetObjsense(c->scip)==SCIP_OBJSENSE_MINIMIZE&&SCIPgetOrigObjoffset(c->scip)==0.0&&SCIPgetOrigObjscale(c->scip)==1.0,"objective");
 for(i=0;i<c->nv;i++){
  NEED(c,tick(c,1)&&SCIPvarIsOriginal(vs[i]),"variable authority");c->vars[i]=vs[i];
  NEED(c,isfinite(SCIPvarGetLbOriginal(vs[i]))&&isfinite(SCIPvarGetUbOriginal(vs[i]))&&SCIPvarGetLbOriginal(vs[i])<=SCIPvarGetUbOriginal(vs[i]),"variable domains");
  NEED(c,isfinite(SCIPvarGetObj(vs[i])),"objective finite");if(SCIPvarGetObj(vs[i])!=0.0){NEED(c,SCIPvarGetObj(vs[i])==-1.0&&c->target<0,"objective");c->target=i;}
  h=slot(vs[i]);while(c->ptr[h]){NEED(c,tick(c,1)&&c->vars[c->ptr[h]-1]!=vs[i],"duplicate variable");h=(h+1)&(HT-1);}c->ptr[h]=i+1;
  c->inc[i]=c->burn[i]=c->flux[i]=c->node[i]=c->time[i]=c->phnode[i]=c->phtime[i]=c->selector[i]=c->group[i]=-1;
 }
 NEED(c,c->target>=0,"objective missing");
 for(i=0;i<c->nr;i++){
  SCIP_CONS* cons=cs[i];Row* r=&c->rows[i];D ct=zero();
  NEED(c,tick(c,1)&&SCIPconsIsOriginal(cons)&&SCIPconsIsGlobal(cons)&&SCIPconsIsInProb(cons)&&SCIPconsIsEnforced(cons)&&SCIPconsIsChecked(cons)&&!SCIPconsIsModifiable(cons),"constraint authority");
  hn=SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
  if(!strcmp(hn,"linear")){
   k=SCIPgetNVarsLinear(c->scip,cons);NEED(c,k>=0&&k<=1024,"linear arity");
   for(j=0;j<k;j++){int id=vid(c,SCIPgetVarsLinear(c->scip,cons)[j]);NEED(c,id>=0&&put(c,&r->p,id,-1,dec(c,SCIPgetValsLinear(c->scip,cons)[j])),"linear row");}
   lo=SCIPgetLhsLinear(c->scip,cons);hi=SCIPgetRhsLinear(c->scip,cons);
  }else if(!strcmp(hn,"nonlinear")){
   NEED(c,expand(c,SCIPgetExprNonlinear(cons),&r->p,0),"nonlinear row");lo=SCIPgetLhsNonlinear(cons);hi=SCIPgetRhsNonlinear(cons);
  }else NEED(c,0,"unsupported constraint");
  NEED(c,isfinite(lo)&&isfinite(hi)&&lo<=hi&&!SCIPisInfinity(c->scip,lo)&&!SCIPisInfinity(c->scip,-hi),"row sides");
  if(r->p.n&&r->p.t[0].a<0){ct=r->p.t[0].c;for(j=1;j<r->p.n;j++){NEED(c,tick(c,1),"work");r->p.t[j-1]=r->p.t[j];}--r->p.n;}
  r->li=SCIPisInfinity(c->scip,-lo);r->ui=SCIPisInfinity(c->scip,hi);
  r->lo=r->li?zero():add(c,dec(c,lo),neg(ct));r->hi=r->ui?zero():add(c,dec(c,hi),neg(ct));
  h=rhash(c,r);while(c->sig[h]){NEED(c,tick(c,1),"work");h=(h+1)&(HT-1);}c->sig[h]=i+1;
  for(j=0;j<r->p.n;j++)if(r->p.t[j].b<0){k=r->p.t[j].a;NEED(c,tick(c,1)&&c->ni<NR*NP,"incidence");c->ir[c->ni]=i;c->next[c->ni]=c->inc[k];c->inc[k]=c->ni++;}
 }return c->ok;
}
static int binary(Context* c,int v){return v>=0&&v<c->nv&&tick(c,1)&&(SCIPvarGetType(c->vars[v])==SCIP_VARTYPE_BINARY||SCIPvarGetType(c->vars[v])==SCIP_VARTYPE_INTEGER)&&SCIPvarGetLbOriginal(c->vars[v])==0.0&&SCIPvarGetUbOriginal(c->vars[v])==1.0;}
static int physical(Context* c,int v){double lb=SCIPvarGetLbOriginal(c->vars[v]);return tick(c,1)&&isfinite(lb)&&lb>=0.0&&!SCIPisInfinity(c->scip,lb);}
static int power(Context* c,Term t){int a=t.a,b=t.b;if(!tick(c,1)||b<0)return -1;if(c->phnode[a]>=0&&c->node[b]==c->phnode[a]&&c->time[b]==c->phtime[a])return b;if(c->phnode[b]>=0&&c->node[a]==c->phnode[b]&&c->time[a]==c->phtime[b])return a;return -1;}
static int uniqueLinear(Context* c,int v){int e,found=-1;for(e=c->inc[v];e>=0;e=c->next[e]){Row* r=&c->rows[c->ir[e]];int j;NEED(c,tick(c,1),"work");if(!sides(c,r,0))continue;for(j=0;j<r->p.n;j++){Term t=r->p.t[j];NEED(c,tick(c,1),"work");if(t.a==v&&t.b<0&&isint(c,t.c,1)){NEED(c,found<0,"ambiguous defining row");found=c->ir[e];}}}return found;}
static int discover(Context* c){
 int r,j,a,b,k,t,i,q,heads[NV],lens[NV],nheads=0,nb=0,counts[NV]={0},norms[NV]={0},eigs[NV]={0};D al=zero();
 /* Burn rows determine every reactivity and all nonterminal fluxes. */
 for(r=0;r<c->nr;r++){
  Row* row=&c->rows[r];Term *z=row->p.t;int from=-1,to=-1;
  NEED(c,tick(c,1),"work");if(row->p.n!=3||!sides(c,row,0))continue;
  for(j=0;j<3;j++){NEED(c,tick(c,1),"work");if(z[j].b<0){if(isint(c,z[j].c,-1))from=z[j].a;if(isint(c,z[j].c,1))to=z[j].a;}}
  if(from<0||to<0)continue;
  for(j=0;j<3&&z[j].b<0;j++){NEED(c,tick(c,1),"work");}
  if(j==3||z[j].c.s<=0||(z[j].a!=from&&z[j].b!=from))continue;
  NEED(c,c->burn[from]<0,"ambiguous burn");c->burn[from]=to;c->flux[from]=z[j].a==from?z[j].b:z[j].a;++c->incoming[to];++nb;
  if(!al.m)al=z[j].c;
  NEED(c,eq(c,al,z[j].c),"burn coefficient invariant");
 }
 NEED(c,nb>0,"burn missing");c->alpha=al;
 for(k=0;k<c->nv;k++)if(c->burn[k]>=0&&!c->incoming[k]){NEED(c,tick(c,1)&&nheads<NV,"heads");heads[nheads++]=k;}
 NEED(c,nheads>1,"chains");c->nh=nheads;
 for(i=0;i<nheads;i++){
  k=heads[i];t=0;
  while(k>=0){NEED(c,tick(c,1)&&t<NV&&c->node[k]<0,"burn cycle/alias");c->node[k]=i;c->time[k]=t;++t;k=c->burn[k];}
  lens[i]=t;NEED(c,t>=2&&(i==0||t==lens[0]),"chain lengths");
 }
 c->nt=lens[0];NEED(c,c->nh*c->nt<=NV&&nb==c->nh*(c->nt-1),"uncovered burn");
 /* Repack by roles after dimensions known; no dependence on input order. */
 for(k=0;k<c->nv;k++)if(c->node[k]>=0){NEED(c,tick(c,1),"work");c->ks[c->node[k]*c->nt+c->time[k]]=k;}
 for(r=0;r<c->nr;r++){
  Row* row=&c->rows[r];Term z=row->p.t[0];NEED(c,tick(c,1),"work");
  if(row->p.n!=1||!row->li||row->ui||z.b<0||!isint(c,z.c,1))continue;
  if((c->node[z.a]>=0)==(c->node[z.b]>=0))continue;
  k=c->node[z.a]>=0?z.a:z.b;q=k==z.a?z.b:z.a;
  NEED(c,c->flux[k]<0||c->flux[k]==q,"flux mismatch");NEED(c,!counts[k]++&&row->hi.s>=0,"peaking ambiguity/sign");c->flux[k]=q;
  if(c->time[k]==c->nt-1)c->c[c->node[k]]=row->hi;
 }
 for(k=0;k<c->nv;k++)if(c->node[k]>=0){q=c->flux[k];NEED(c,tick(c,1)&&counts[k]&&q>=0&&c->node[q]<0&&c->phnode[q]<0&&physical(c,k)&&physical(c,q),"complete distinct physical flux");c->phnode[q]=c->node[k];c->phtime[q]=c->time[k];c->ps[c->node[k]*c->nt+c->time[k]]=q;}
 for(t=0;t<c->nt;t++)c->ls[t]=-1;
 /* Normalization and eigen witnesses, then compare time copies exactly. */
 for(r=0;r<c->nr;r++){
  Row* row=&c->rows[r];int other=-1,np=0,tm=-1,which=-1;
  NEED(c,tick(c,1),"work");if(row->p.n==0)continue;
  for(j=0;j<row->p.n;j++){Term z=row->p.t[j];NEED(c,tick(c,1),"work");if(z.b<0){other=-2;break;}k=power(c,z);if(k<0){if(other!=-1){other=-2;break;}other=j;}else{++np;tm=c->time[k];}}
  if(other==-2)continue;
  if(other==-1&&sides(c,row,1)){
   NEED(c,np==c->nh&&tm>=0&&!norms[tm]++,"normalization cardinality");
   for(j=0;j<row->p.n;j++){Term z=row->p.t[j];k=power(c,z);i=c->node[k];NEED(c,tick(c,1)&&c->time[k]==tm&&z.c.s>0,"normalization weights");if(tm==0)c->V[i]=z.c;}
   continue;
  }
  if(other<0||!sides(c,row,0))continue;
  {Term z=row->p.t[other];if((c->phnode[z.a]>=0)==(c->phnode[z.b]>=0))continue;q=c->phnode[z.a]>=0?z.a:z.b;a=q==z.a?z.b:z.a;if(c->node[a]>=0||c->phnode[a]>=0)continue;NEED(c,isint(c,z.c,-1),"eigen sign");i=c->phnode[q];tm=c->phtime[q];which=i*c->nt+tm;NEED(c,!eigs[which]++&&(c->ls[tm]<0||c->ls[tm]==a),"eigen ambiguity");c->ls[tm]=a;}
  for(j=0;j<row->p.n;j++)if(j!=other){Term z=row->p.t[j];k=power(c,z);NEED(c,tick(c,1)&&k>=0&&c->time[k]==tm&&z.c.s>0,"matrix sign/time");if(tm==0){NEED(c,c->ne<NV,"matrix storage");c->G[c->ne]=z.c;c->gi[c->ne]=i;c->gj[c->ne++]=c->node[k];}}
 }
 for(t=0;t<c->nt;t++){
  NEED(c,tick(c,1)&&norms[t]==1&&c->ls[t]>=0&&c->node[c->ls[t]]<0&&c->phnode[c->ls[t]]<0&&physical(c,c->ls[t]),"lambda/normalization complete");
  for(j=0;j<t;j++)NEED(c,tick(c,1)&&c->ls[j]!=c->ls[t],"lambda alias");
  {Row row;NEED(c,tick(c,(unsigned)((sizeof(row)+63)/64)),"row storage");memset(&row,0,sizeof(row));row.lo=row.hi=one();for(i=0;i<c->nh;i++)NEED(c,tick(c,1)&&put(c,&row.p,c->ks[i*c->nt+t],c->ps[i*c->nt+t],c->V[i]),"normalization reconstruction");NEED(c,find(c,&row)>=0,"normalization invariant");}
  for(i=0;i<c->nh;i++){
   Row row;NEED(c,tick(c,(unsigned)((sizeof(row)+63)/64)),"row storage");memset(&row,0,sizeof(row));NEED(c,eigs[i*c->nt+t]==1&&put(c,&row.p,c->ls[t],c->ps[i*c->nt+t],neg(one())),"eigen complete");
   for(j=0;j<c->ne;j++){NEED(c,tick(c,1),"work");if(c->gi[j]==i)NEED(c,put(c,&row.p,c->ks[c->gj[j]*c->nt+t],c->ps[c->gj[j]*c->nt+t],c->G[j]),"eigen reconstruction");}NEED(c,find(c,&row)>=0,"matrix invariant");
  }
 }
 NEED(c,c->target==c->ls[c->nt-1],"terminal objective");
 /* Direct-selector reloads and complete node equalities. */
 for(i=0;i<c->nh;i++){
  Row* row;Row node;int count=0;NEED(c,tick(c,(unsigned)((sizeof(node)+63)/64)),"row storage");memset(&node,0,sizeof(node));node.lo=node.hi=one();k=c->ks[i*c->nt];r=uniqueLinear(c,k);NEED(c,r>=0,"reload missing");row=&c->rows[r];
  for(j=0;j<row->p.n;j++){
   Term z=row->p.t[j];int y,ka;NEED(c,tick(c,1),"work");if(z.a==k&&z.b<0)continue;
   if(z.b<0){y=z.a;ka=-1;NEED(c,binary(c,y)&&z.c.s<0,"fresh selector");if(!c->K.m)c->K=neg(z.c);NEED(c,eq(c,c->K,neg(z.c)),"common K");}
   else {NEED(c,isint(c,z.c,-1)&&binary(c,z.a)!=binary(c,z.b),"reload product");y=binary(c,z.a)?z.a:z.b;ka=y==z.a?z.b:z.a;NEED(c,c->node[ka]<0&&c->phnode[ka]<0,"kappa alias");for(t=0;t<c->nt;t++)NEED(c,tick(c,1)&&ka!=c->ls[t],"kappa lambda alias");}
   NEED(c,c->selector[y]<0&&c->node[y]<0&&c->phnode[y]<0,"selector alias");for(t=0;t<c->nt;t++)NEED(c,tick(c,1)&&y!=c->ls[t],"selector lambda alias");c->selector[y]=i;c->role[y]=ka;NEED(c,put(c,&node.p,y,-1,one()),"node selector");++count;
  }
  NEED(c,count>1&&find(c,&node)>=0,"node selection");
 }
 NEED(c,c->K.s>0,"fresh K missing");
 /* Type rows partition selectors, including distinct fresh groups. */
 for(r=0;r<c->nr;r++){
  Row* row=&c->rows[r];int ka=-2,candidate=1;unsigned seen[NV];
  NEED(c,tick(c,1),"work");if(row->p.n!=c->nh||!sides(c,row,1))continue;
  NEED(c,tick(c,(unsigned)((sizeof(seen)+63)/64)),"type storage");memset(seen,0,sizeof(seen));
  for(j=0;j<row->p.n;j++){Term z=row->p.t[j];NEED(c,tick(c,1),"work");if(z.b>=0||c->selector[z.a]<0)break;}
  if(j!=row->p.n)continue;
  for(j=0;j<row->p.n;j++){Term z=row->p.t[j];i=c->selector[z.a];NEED(c,tick(c,1),"work");if(seen[i]++||(ka!=-2&&ka!=c->role[z.a]))candidate=0;ka=c->role[z.a];}
  if(!candidate)continue;
  for(j=0;j<row->p.n;j++){Term z=row->p.t[j];i=c->selector[z.a];NEED(c,tick(c,1)&&eq(c,z.c,c->V[i])&&c->group[z.a]<0,"type weights/alias");c->group[z.a]=c->ng;}
  c->typerole[c->ng]=ka;c->pred[c->ng]=-1;++c->ng;
 }
 NEED(c,c->ng>0,"types missing");
 for(k=0;k<c->nv;k++)if(c->selector[k]>=0)NEED(c,tick(c,1)&&c->group[k]>=0,"selector type missing");
 for(a=0;a<c->ng;a++)if(c->typerole[a]>=0){
  Row* row;unsigned seen[NV];int predecessor=-1,ka=c->typerole[a];
  NEED(c,tick(c,(unsigned)((sizeof(seen)+63)/64)),"average storage");memset(seen,0,sizeof(seen));
  for(b=0;b<a;b++)NEED(c,tick(c,1)&&c->typerole[b]!=ka,"shared kappa type");
  NEED(c,!binary(c,ka)&&c->selector[ka]<0,"kappa selector alias");r=uniqueLinear(c,ka);NEED(c,r>=0,"average missing");row=&c->rows[r];NEED(c,row->p.n==c->nh+1,"average cardinality");
  for(j=0;j<row->p.n;j++){
   Term z=row->p.t[j];int y;NEED(c,tick(c,1),"work");if(z.b<0){NEED(c,z.a==ka&&isint(c,z.c,1),"average linear");continue;}
   y=c->selector[z.a]>=0?z.a:z.b;k=y==z.a?z.b:z.a;i=c->node[k];
   NEED(c,c->selector[y]>=0&&i>=0&&c->time[k]==c->nt-1&&c->selector[y]==i&&!seen[i]++&&eq(c,z.c,neg(c->V[i])),"average source/weights");
   q=c->group[y];NEED(c,predecessor<0||predecessor==q,"average type");predecessor=q;
  }
  NEED(c,predecessor>=0,"predecessor missing");c->pred[a]=predecessor;
 }
 for(a=0;a<c->ng;a++){b=a;for(j=0;c->typerole[b]>=0;j++){NEED(c,tick(c,1)&&j<c->ng&&c->pred[b]>=0,"predecessor cycle");b=c->pred[b];}}
 return c->ok;
}
static int acceptable(Context* c,SCIP_INTERVAL v){return tick(c,1)&&isfinite(v.inf)&&isfinite(v.sup)&&v.inf<=v.sup&&v.inf> -SCIPinfinity(c->scip)&&v.sup<SCIPinfinity(c->scip)&&v.inf> -1e20&&v.sup<1e20;}
static int point(Context* c,D d,SCIP_INTERVAL* v){
 double x;NEED(c,bits(d.m)<=53&&(!d.m||(d.e>= -1074&&d.e+bits(d.m)<=1024)),"interval input width/exponent");x=ldexp((double)(uint64_t)d.m,d.e);if(d.s<0)x=-x;
 NEED(c,eq(c,dec(c,x),d),"interval exact input");v->inf=v->sup=x;return acceptable(c,*v);
}
static int price(Context* c,double* cap){
 SCIP_INTERVAL A[NV],V,K,G,z,y,w,beta,total;int i,j,saved=fegetround(),ok=0;
#if !defined(__SSE2__) || defined(__FAST_MATH__)
 (void)cap;return 0;
#else
 if(FLT_RADIX!=2||DBL_MANT_DIG!=53||DBL_MAX_EXP!=1024||sizeof(double)!=8||saved<0||!SCIPintervalHasRoundingControl()||(_mm_getcsr()&((1u<<15)|(1u<<6))))return 0;
 if(fesetround(FE_TONEAREST))goto finish;
 {volatile double tiny=DBL_MIN,half=0.5;volatile double sub=tiny*half;if(sub!=0x1p-1023)goto finish;}
 if(!point(c,c->K,&K))goto finish;
 for(i=0;i<c->nh;i++){if(!tick(c,1))goto finish;A[i].inf=A[i].sup=0.0;}
 for(j=0;j<c->ne;j++){
  if(!tick(c,1)||!point(c,c->V[c->gi[j]],&V)||!point(c,c->G[j],&G))goto finish;
  SCIPintervalMul(SCIPinfinity(c->scip),&z,V,K);if(!acceptable(c,z))goto finish;
  SCIPintervalMul(SCIPinfinity(c->scip),&y,z,G);if(!acceptable(c,y))goto finish;
  i=c->gj[j];SCIPintervalAdd(SCIPinfinity(c->scip),&z,A[i],y);if(!acceptable(c,z))goto finish;A[i]=z;
 }
 /* A fixed finite proposal is a policy, never the exported source scalar. */
 beta.inf=beta.sup=0x1.3333333333333p+0;total=beta;
 for(i=0;i<c->nh;i++){
  if(!tick(c,1)||!point(c,c->V[i],&V)||!point(c,c->c[i],&w))goto finish;
  SCIPintervalMul(SCIPinfinity(c->scip),&z,beta,V);if(!acceptable(c,z))goto finish;
  SCIPintervalSub(SCIPinfinity(c->scip),&y,A[i],z);if(!acceptable(c,y))goto finish;
  if(y.inf<0)y.inf=0;
  if(y.sup<0)y.sup=0;
  SCIPintervalMul(SCIPinfinity(c->scip),&z,w,y);if(!acceptable(c,z))goto finish;
  SCIPintervalAdd(SCIPinfinity(c->scip),&y,total,z);if(!acceptable(c,y))goto finish;total=y;
 }
 if(!tick(c,1))goto finish;
 *cap=total.sup;ok=1;
finish:
 if(fesetround(saved)||fegetround()!=saved)ok=0;
 return ok&&c->ok;
#endif
}
SCIP_RETCODE SCIPnuclearRecognize(SCIP* scip,SCIP_VAR** target,SCIP_Real* cap){
 Context* c;int ok;double memory,timelimit;*target=NULL;
 /* This function is only called after existing solve clocks start. */
 if(SCIPgetStage(scip)!=SCIP_STAGE_PROBLEM||sizeof(double)!=8)return SCIP_OKAY;
 if(SCIPgetRealParam(scip,"limits/memory",&memory)!=SCIP_OKAY||SCIPgetRealParam(scip,"limits/time",&timelimit)!=SCIP_OKAY||SCIPgetSolvingTime(scip)>=timelimit||SCIPisStopped(scip)||memory*1048576.0<(double)SCIPgetMemUsed(scip)+sizeof(*c)+600000.0)return SCIP_OKAY;
 c=(Context*)calloc(1,sizeof(*c));if(!c)return SCIP_OKAY;c->scip=scip;c->ok=1;c->reason="no match";
 c->timelimit=timelimit;
 /* All fixed storage initialization is prospectively charged in 64-byte units. */
 ok=tick(c,(unsigned)((sizeof(*c)+63)/64)+262144u)&&acquire(c)&&discover(c)&&price(c,cap);
 if(ok)*target=c->vars[c->target];
 SCIPverbMessage(scip,SCIP_VERBLEVEL_HIGH,NULL,"nuclear source %s: work=%u/%u visits=%u bytes=%zu nodes=%d times=%d matrix=%d reason=%s\n",ok?"MATCH":"REFUSE",c->work,TOTALWORK,c->visits,sizeof(*c),c->nh,c->nt,c->ne,ok?"complete F1":c->reason);
 free(c);return SCIP_OKAY;
}
static SCIP_RETCODE reset(SCIP* scip,SCIP_PRESOLDATA* d){
 if(d->trans){SCIP_CALL(SCIPreleaseVar(scip,&d->trans));}if(d->orig){SCIP_CALL(SCIPreleaseVar(scip,&d->orig));}return SCIP_OKAY;
}
SCIP_RETCODE SCIPnuclearArm(SCIP* scip,SCIP_VAR* orig,SCIP_Real cap){
 SCIP_PRESOL* p=SCIPfindPresol(scip,NAME);SCIP_PRESOLDATA* d;SCIP_VAR* trans=NULL;
 if(!p)return SCIP_OKAY;
 d=SCIPpresolGetData(p);SCIP_CALL(reset(scip,d));if(!orig)return SCIP_OKAY;
 SCIP_CALL(SCIPgetTransformedVar(scip,orig,&trans));if(!trans)return SCIP_OKAY;
 SCIP_CALL(SCIPcaptureVar(scip,orig));d->orig=orig;SCIP_CALL(SCIPcaptureVar(scip,trans));d->trans=trans;d->cap=cap;return SCIP_OKAY;
}
SCIP_Bool SCIPnuclearEnabled(SCIP* scip){SCIP_PRESOL* p=SCIPfindPresol(scip,NAME);return p&&SCIPpresolGetData(p)->enabled;}
static SCIP_DECL_PRESOLEXIT(exitNuclear){return reset(scip,SCIPpresolGetData(presol));}
static SCIP_DECL_PRESOLFREE(freeNuclear){SCIP_PRESOLDATA* d=SCIPpresolGetData(presol);SCIP_CALL(reset(scip,d));SCIPfreeBlockMemory(scip,&d);SCIPpresolSetData(presol,NULL);return SCIP_OKAY;}
static SCIP_DECL_PRESOLCOPY(copyNuclear){return SCIPincludePresolNuclear(scip);}
static SCIP_DECL_PRESOLEXEC(execNuclear){
 SCIP_PRESOLDATA* d=SCIPpresolGetData(presol);SCIP_VAR* back;SCIP_Real a=1.0,b=0.0,old;SCIP_Bool infeasible,tightened;SCIP_RETCODE rc=SCIP_OKAY;
 *result=SCIP_DIDNOTRUN;if(!d->trans)return SCIP_OKAY;
 if(!d->enabled||SCIPisStopped(scip)||SCIPgetStage(scip)!=SCIP_STAGE_PRESOLVING||!SCIPvarIsActive(d->trans)||!SCIPvarIsTransformedOrigvar(d->trans))return reset(scip,d);
 back=d->trans;rc=SCIPvarGetOrigvarSum(&back,&a,&b);if(rc!=SCIP_OKAY){SCIP_CALL(reset(scip,d));return rc;}
 if(back!=d->orig||a!=1.0||b!=0.0)return reset(scip,d);
 old=SCIPvarGetUbGlobal(d->trans);*result=SCIP_DIDNOTFIND;
 if(isfinite(old)&&isfinite(d->cap)&&!SCIPisInfinity(scip,d->cap)&&d->cap<old){
  rc=SCIPtightenVarUbGlobal(scip,d->trans,d->cap,FALSE,&infeasible,&tightened);
  if(rc==SCIP_OKAY){
   if(infeasible)*result=SCIP_CUTOFF;
   else if(tightened){++*nchgbds;*result=SCIP_SUCCESS;}
   SCIPverbMessage(scip,SCIP_VERBLEVEL_HIGH,NULL,"nuclear consumer: stage=%d old=%a cap=%a stored=%a tightened=%d infeasible=%d\n",SCIPgetStage(scip),old,d->cap,SCIPvarGetUbGlobal(d->trans),tightened,infeasible);
  }
 }
 SCIP_CALL(reset(scip,d));return rc;
}
SCIP_RETCODE SCIPincludePresolNuclear(SCIP* scip){
 SCIP_PRESOL* p;SCIP_PRESOLDATA* d;SCIP_RETCODE rc;
 /* Core stage assertions are compiled out in the ordinary Release build. */
 if(SCIPgetStage(scip)!=SCIP_STAGE_INIT&&SCIPgetStage(scip)!=SCIP_STAGE_PROBLEM)return SCIP_INVALIDCALL;
 SCIP_CALL(SCIPallocBlockMemory(scip,&d));d->enabled=FALSE;d->orig=d->trans=NULL;d->cap=0.0;
 rc=SCIPincludePresolBasic(scip,&p,NAME,"bounded direct-selector F1 eigenvalue cap",10000000,-1,SCIP_PRESOLTIMING_FAST,execNuclear,d);
 /* No presolver owns d until inclusion succeeds. Basic inclusion has no free callback. */
 if(rc!=SCIP_OKAY){SCIPfreeBlockMemory(scip,&d);return rc;}
 SCIP_CALL(SCIPsetPresolFree(scip,p,freeNuclear));SCIP_CALL(SCIPsetPresolCopy(scip,p,copyNuclear));SCIP_CALL(SCIPsetPresolExit(scip,p,exitNuclear));
 SCIP_CALL(SCIPaddBoolParam(scip,"presolving/nuclear/enabled","enable bounded original direct-selector F1 recognition",&d->enabled,FALSE,FALSE,NULL,NULL));return SCIP_OKAY;
}
