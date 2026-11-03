/* Standalone native regression runner. Build/link as documented in doc/nuclear-root-bounds.md.
 * Tests use the original NL model supplied as argv[1]; no production role proposal is accepted. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#define SCIPincludePresolNuclear testIncludeNuclear
#define SCIPnuclearRecognize testRecognizeNuclear
#define SCIPnuclearArm testArmNuclear
#define SCIPnuclearEnabled testEnabledNuclear
#include "../../src/scip/presol_nuclear.c"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include <fenv.h>
#include <math.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#define CALL(x) do{SCIP_RETCODE r_=(x);if(r_!=SCIP_OKAY){SCIPprintError(r_);exit(2);}}while(0)
#define CHECK(x) do{if(!(x)){fprintf(stderr,"FAIL line %d: %s\n",__LINE__,#x);exit(3);}}while(0)
static SCIP* load(const char* path){SCIP* s=NULL;CALL(SCIPcreate(&s));CALL(SCIPincludeDefaultPlugins(s));CALL(SCIPsetIntParam(s,"display/verblevel",0));CALL(SCIPsetIntParam(s,"lp/threads",1));CALL(SCIPsetIntParam(s,"parallel/maxnthreads",1));CALL(SCIPsetRealParam(s,"limits/time",10000));CALL(SCIPreadProb(s,path,NULL));return s;}
static SCIP_VAR* target(SCIP* s){int i;for(i=0;i<SCIPgetNOrigVars(s);i++)if(SCIPvarGetObj(SCIPgetOrigVars(s)[i])==-1.0)return SCIPgetOrigVars(s)[i];return NULL;}
static int didaggregate;
static SCIP_DECL_PRESOLEXEC(aggregateFirst){
 SCIP_VAR *v=NULL,*aux=NULL;SCIP_Bool infeas,redundant,aggregated;int i;
 *result=SCIP_DIDNOTFIND;if(didaggregate)return SCIP_OKAY;
 CALL(SCIPgetTransformedVar(scip,target(scip),&v));
 for(i=0;i<SCIPgetNVars(scip);i++)if(!strcmp(SCIPvarGetName(SCIPgetVars(scip)[i]),"t_aggaux"))aux=SCIPgetVars(scip)[i];
 CHECK(v&&aux);CALL(SCIPaggregateVars(scip,v,aux,1,-1,0,&infeas,&redundant,&aggregated));CHECK(aggregated&&!infeas&&!SCIPvarIsActive(v));didaggregate=1;*result=SCIP_SUCCESS;++*naggrvars;return SCIP_OKAY;
}
static void match(SCIP* s,int expected){SCIP_VAR* v=NULL;double cap=0;int mode=fegetround();CALL(SCIPnuclearRecognize(s,&v,&cap));CHECK(fegetround()==mode);CHECK((v!=NULL)==expected);if(v){CHECK(isfinite(cap)&&cap>0&&!SCIPisInfinity(s,cap));printf("MATCH cap=%a\n",cap);}}
int main(int argc,char** argv){
 SCIP* s;SCIP_VAR *v,*tr;int i,j,modes[4]={FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};CHECK(argc==2||argc==3);
 if(argc==3){s=load(argv[1]);match(s,atoi(argv[2]));CALL(SCIPfree(&s));return 0;}
 /* Failed plugin inclusion has no registered owner for its private data. */
 s=load(argv[1]);
 {SCIP_Longint used=SCIPgetMemUsed(s);SCIP_PRESOL* owner=SCIPfindPresol(s,NAME);
  CHECK(SCIPincludePresolNuclear(s)==SCIP_INVALIDDATA);
  CHECK(SCIPgetMemUsed(s)==used&&SCIPfindPresol(s,NAME)==owner);
 }
 CALL(SCIPtransformProb(s));
 {SCIP_Longint used=SCIPgetMemUsed(s);
  CHECK(SCIPincludePresolNuclear(s)==SCIP_INVALIDCALL);CHECK(SCIPgetMemUsed(s)==used);
 }
 CALL(SCIPfree(&s));
 for(i=0;i<4;i++){
  s=load(argv[1]);CHECK(SCIPnuclearEnabled(s));CHECK(!fesetround(modes[i]));match(s,1);
  CALL(SCIPchgVarObj(s,target(s),-0.5));match(s,0);CHECK(!fesetround(FE_TONEAREST));CALL(SCIPfree(&s));
 }
 /* Delete each actual original row. Harmless extra rows may still admit; record outcomes,
  * and require at least one refusal in each native linear/nonlinear class. */
 {int refused[2]={0,0},accepted=0,n;
  s=load(argv[1]);n=SCIPgetNOrigConss(s);CALL(SCIPfree(&s));
  for(i=0;i<n;i++){
   SCIP_VAR* out=NULL;double cap=0;SCIP_CONS* row;int linear;
   s=load(argv[1]);row=SCIPgetOrigConss(s)[i];linear=!strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(row)),"linear");CALL(SCIPdelCons(s,row));CALL(SCIPnuclearRecognize(s,&out,&cap));if(out)++accepted;else ++refused[linear];CALL(SCIPfree(&s));
  }
  printf("DELETE rows=%d refused_linear=%d refused_nonlinear=%d accepted_extras=%d\n",n,refused[1],refused[0],accepted);CHECK(n==317&&refused[0]==267&&refused[1]==26&&accepted==24);
 }
 /* Literal selector authority must not come from implied-integrality metadata. */
 for(i=0;i<3;i++){
  SCIP_Bool infeasible;int k;
  s=load(argv[1]);
  for(k=0;k<SCIPgetNOrigVars(s);k++){
   SCIP_VAR* y=SCIPgetOrigVars(s)[k];
   if(SCIPvarGetType(y)==SCIP_VARTYPE_BINARY||SCIPvarGetType(y)==SCIP_VARTYPE_INTEGER){
    CALL(SCIPchgVarType(s,y,SCIP_VARTYPE_CONTINUOUS,&infeasible));CHECK(!infeasible);
    CALL(SCIPchgVarImplType(s,y,(SCIP_IMPLINTTYPE)i,&infeasible));CHECK(!infeasible);
   }
  }
  match(s,0);CALL(SCIPfree(&s));
 }
 /* A harmless, supported original row can exhaust total copy work and must refuse. */
 {SCIP_EXPR *leaf=NULL,*prod[15],*sum=NULL,*children[1000];double coefficients[15];SCIP_CONS* cons=NULL;int k;
  s=load(argv[1]);CALL(SCIPcreateExprVar(s,&leaf,SCIPgetOrigVars(s)[0],NULL,NULL));for(i=0;i<1000;i++)children[i]=leaf;
  for(k=0;k<15;k++){CALL(SCIPcreateExprProduct(s,&prod[k],1000,children,0.0,NULL,NULL));coefficients[k]=1.0;}
  CALL(SCIPcreateExprSum(s,&sum,15,prod,coefficients,0.0,NULL,NULL));CALL(SCIPcreateConsBasicNonlinear(s,&cons,"copy-heavy-zero",sum,0,0));CALL(SCIPaddCons(s,cons));CALL(SCIPreleaseCons(s,&cons));CALL(SCIPreleaseExpr(s,&sum));for(k=0;k<15;k++)CALL(SCIPreleaseExpr(s,&prod[k]));CALL(SCIPreleaseExpr(s,&leaf));match(s,0);CALL(SCIPfree(&s));
 }
 /* Original authority is checked independently of row names. */
 for(i=0;i<4;i++){
  s=load(argv[1]);SCIP_CONS* row=SCIPgetOrigConss(s)[0];if(i==0)CALL(SCIPsetConsChecked(s,row,FALSE));if(i==1)CALL(SCIPsetConsEnforced(s,row,FALSE));if(i==2)CALL(SCIPsetConsModifiable(s,row,TRUE));if(i==3)CALL(SCIPsetConsLocal(s,row,TRUE));match(s,0);CALL(SCIPfree(&s));
 }
 s=load(argv[1]);CALL(SCIPsetObjsense(s,SCIP_OBJSENSE_MAXIMIZE));match(s,0);CALL(SCIPfree(&s));
 s=load(argv[1]);CALL(SCIPaddOrigObjoffset(s,1));match(s,0);CALL(SCIPfree(&s));
 s=load(argv[1]);v=target(s);CALL(SCIPchgVarObj(s,SCIPgetOrigVars(s)[0],0.25));match(s,0);CALL(SCIPfree(&s));
 s=load(argv[1]);CALL(SCIPsetRealParam(s,"limits/time",0));match(s,0);CALL(SCIPfree(&s));
 s=load(argv[1]);CALL(SCIPsetRealParam(s,"limits/memory",0));match(s,0);CALL(SCIPfree(&s));
 /* Ordinary route, repeat transforms and source edits. */
 s=load(argv[1]);v=target(s);CALL(SCIPcaptureVar(s,v));CALL(SCIPsetBoolParam(s,"presolving/nuclear/enabled",TRUE));
 for(j=0;j<2;j++){
  CALL(SCIPpresolve(s));CALL(SCIPgetTransformedVar(s,v,&tr));CHECK(SCIPvarGetUbGlobal(tr)>=1.2&&SCIPvarGetUbGlobal(tr)<1.21);CALL(SCIPfreeTransform(s));CHECK(SCIPisInfinity(s,SCIPvarGetUbOriginal(v)));
 }
 CALL(SCIPchgVarObj(s,v,-0.5));CALL(SCIPpresolve(s));CALL(SCIPgetTransformedVar(s,v,&tr));CHECK(SCIPisInfinity(s,SCIPvarGetUbGlobal(tr)));CALL(SCIPfreeTransform(s));CALL(SCIPreleaseVar(s,&v));CALL(SCIPfree(&s));
 /* Manual transformed entry cannot acquire a source certificate. */
 s=load(argv[1]);v=target(s);CALL(SCIPtransformProb(s));CALL(SCIPsetBoolParam(s,"presolving/nuclear/enabled",TRUE));CALL(SCIPpresolve(s));CALL(SCIPgetTransformedVar(s,v,&tr));CHECK(SCIPisInfinity(s,SCIPvarGetUbGlobal(tr)));CALL(SCIPfree(&s));
 /* Disabling a manually armed consumer releases both captures without tightening. */
 s=load(argv[1]);CALL(SCIPsetBoolParam(s,"presolving/nuclear/enabled",FALSE));v=target(s);CALL(SCIPtransformProb(s));CALL(SCIPnuclearArm(s,v,1.21));CALL(SCIPpresolve(s));CALL(SCIPgetTransformedVar(s,v,&tr));CHECK(SCIPisInfinity(s,SCIPvarGetUbGlobal(tr)));CHECK(SCIPpresolGetData(SCIPfindPresol(s,NAME))->trans==NULL);CALL(SCIPfree(&s));
 /* With presolving disabled, transform exit still releases an unconsumed certificate. */
 s=load(argv[1]);CALL(SCIPsetIntParam(s,"presolving/maxrounds",0));CALL(SCIPsetBoolParam(s,"presolving/nuclear/enabled",TRUE));CALL(SCIPpresolve(s));CALL(SCIPfreeTransform(s));CHECK(SCIPpresolGetData(SCIPfindPresol(s,NAME))->orig==NULL&&SCIPpresolGetData(SCIPfindPresol(s,NAME))->trans==NULL);CALL(SCIPfree(&s));
 /* A proved cap below a valid original lower bound is native infeasibility. */
 s=load(argv[1]);v=target(s);CALL(SCIPchgVarLb(s,v,2.0));CALL(SCIPsetBoolParam(s,"presolving/nuclear/enabled",TRUE));CALL(SCIPpresolve(s));CHECK(SCIPgetStatus(s)==SCIP_STATUS_INFEASIBLE);CALL(SCIPfree(&s));
 /* A stronger original bound is never weakened. */
 s=load(argv[1]);v=target(s);CALL(SCIPchgVarUb(s,v,1.19));CALL(SCIPsetBoolParam(s,"presolving/nuclear/enabled",TRUE));CALL(SCIPpresolve(s));CALL(SCIPgetTransformedVar(s,v,&tr));CHECK(SCIPvarGetUbGlobal(tr)<=1.19);CALL(SCIPfree(&s));
 /* Arithmetic, expression, signature/probe, total work and storage boundaries. */
 s=load(argv[1]);
 {Context* c=calloc(1,sizeof(*c));Poly p;SCIP_EXPR *e=NULL,*x=NULL;D z;
  c->scip=s;c->timelimit=10000;c->ok=1;
  z=norm(c,((U)1<<119)+1,0,1);CHECK(c->ok);(void)mul(c,z,z);CHECK(!c->ok);
  c->ok=1;c->work=0;(void)add(c,one(),norm(c,1,-121,1));CHECK(!c->ok);
  c->ok=1;c->work=0;(void)norm(c,1,4097,1);CHECK(!c->ok);
  c->ok=1;c->work=0;(void)dec(c,INFINITY);CHECK(!c->ok);
  c->ok=1;c->work=0;(void)dec(c,SCIPinfinity(s));CHECK(!c->ok);
  c->ok=1;c->work=TOTALWORK;CHECK(!tick(c,1));
  CHECK(!dec(c,1.0).m&&!strcmp(c->reason,"work"));
  /* Full Poly copies in zero products must consume the shared budget. */
  {SCIP_EXPR* leaf=NULL;SCIP_EXPR* children[1024];SCIP_EXPR* prod=NULL;SCIP_VAR* actual=SCIPgetOrigVars(s)[0];
   c->ok=1;c->work=TOTALWORK-20000;c->visits=0;c->vars[0]=actual;c->ptr[slot(actual)]=1;
   CALL(SCIPcreateExprVar(s,&leaf,actual,NULL,NULL));for(i=0;i<1024;i++)children[i]=leaf;
   CALL(SCIPcreateExprProduct(s,&prod,1024,children,0.0,NULL,NULL));CHECK(!expand(c,prod,&p,0));CHECK(!strcmp(c->reason,"work"));CALL(SCIPreleaseExpr(s,&prod));CALL(SCIPreleaseExpr(s,&leaf));
  }
  /* Probe loops share that same budget, even under deliberate table corruption. */
  c->ok=1;c->work=TOTALWORK-32;for(i=0;i<HT;i++)c->ptr[i]=1;c->vars[0]=SCIPgetOrigVars(s)[0];CHECK(vid(c,SCIPgetOrigVars(s)[1])<0);CHECK(!strcmp(c->reason,"work"));
  c->ok=1;c->work=TOTALWORK-32;for(i=0;i<HT;i++)c->sig[i]=1;
  {Row query;memset(&query,0,sizeof(query));query.p.n=1;query.p.t[0]=(Term){0,-1,one()};CHECK(find(c,&query)<0);CHECK(!strcmp(c->reason,"work"));}

  c->ok=1;c->work=0;p.n=0;for(i=0;i<NP;i++)CHECK(put(c,&p,i,-1,one()));CHECK(!put(c,&p,NP,-1,one()));
  c->ok=1;c->work=0;CALL(SCIPcreateExprValue(s,&e,1,NULL,NULL));CHECK(!expand(c,e,&p,65));CALL(SCIPreleaseExpr(s,&e));
  c->ok=1;c->work=0;CALL(SCIPcreateExprValue(s,&e,1,NULL,NULL));c->visits=VISITS;CHECK(!expand(c,e,&p,0));CALL(SCIPreleaseExpr(s,&e));
  c->ok=1;c->work=0;c->visits=0;CALL(SCIPcreateExprValue(s,&x,1,NULL,NULL));CALL(SCIPcreateExprExp(s,&e,x,NULL,NULL));CHECK(!expand(c,e,&p,0));CALL(SCIPreleaseExpr(s,&e));CALL(SCIPreleaseExpr(s,&x));free(c);
 }
 CALL(SCIPfree(&s));
 /* Interval failures restore every incoming mode, including deadline/width exits. */
 s=load(argv[1]);
 for(i=0;i<4;i++){
  Context* c=calloc(1,sizeof(*c));double cap;unsigned csr;
  c->scip=s;c->timelimit=10000;c->ok=1;c->nh=1;c->K=one();c->V[0]=one();c->c[0]=one();
  CHECK(!fesetround(modes[i]));CHECK(price(c,&cap));CHECK(fegetround()==modes[i]);
  c->K=norm(c,((U)1<<54)+1,0,1);CHECK(!price(c,&cap));CHECK(fegetround()==modes[i]);
  c->ok=1;c->K=one();c->timelimit=0;CHECK(!price(c,&cap));CHECK(fegetround()==modes[i]);
  c->ok=1;c->timelimit=10000;csr=_mm_getcsr();_mm_setcsr(csr|(1u<<15)|(1u<<6));CHECK(!price(c,&cap));CHECK(fegetround()==modes[i]);_mm_setcsr(csr);free(c);
 }
 CHECK(!fesetround(FE_TONEAREST));CALL(SCIPfree(&s));
 /* An earlier valid aggregation makes the consumer refuse its original certificate. */
 {SCIP_VAR* aux;SCIP_CONS* eq;SCIP_VAR* pair[2];double coef[2]={1,-1};SCIP_PRESOL* p;
  s=load(argv[1]);v=target(s);CALL(SCIPcreateVarBasic(s,&aux,"aggaux",0,10,0,SCIP_VARTYPE_INTEGER));CALL(SCIPaddVar(s,aux));pair[0]=v;pair[1]=aux;
  CALL(SCIPcreateConsBasicLinear(s,&eq,"aggregation equality",2,pair,coef,0,0));CALL(SCIPaddCons(s,eq));CALL(SCIPreleaseCons(s,&eq));CALL(SCIPreleaseVar(s,&aux));
  CALL(SCIPincludePresolBasic(s,&p,"aggregatefirst","test valid aggregation",20000000,1,SCIP_PRESOLTIMING_FAST,aggregateFirst,NULL));CALL(SCIPsetBoolParam(s,"presolving/nuclear/enabled",TRUE));CALL(SCIPpresolve(s));CHECK(didaggregate);
  CHECK(SCIPpresolGetData(SCIPfindPresol(s,NAME))->trans==NULL);CALL(SCIPfree(&s));
 }
 /* Copying an armed instance cannot copy owned pointers/certificates. */
 {SCIP* copy=NULL;SCIP_Bool valid;SCIP_PRESOLDATA* data;
  s=load(argv[1]);v=target(s);CALL(SCIPtransformProb(s));CALL(SCIPnuclearArm(s,v,1.21));CALL(SCIPcreate(&copy));CALL(SCIPcopy(s,copy,NULL,NULL,"copy",TRUE,FALSE,FALSE,FALSE,&valid));CHECK(valid);
  data=SCIPpresolGetData(SCIPfindPresol(copy,NAME));CHECK(data&&data->orig==NULL&&data->trans==NULL);CALL(SCIPfree(&copy));CALL(SCIPfree(&s));
 }
 puts("NATIVE TESTS PASS");return 0;
}
