/* Apache-2.0. Standalone tests: no optional test framework required. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/composite_interval.h"
#include <stdio.h>
#include <stdlib.h>
#define CHECK(x) do { if(!(x)){fprintf(stderr,"check failed at %s:%d: %s\n",__FILE__,__LINE__,#x);exit(1);} } while(0)
#define CALL(x) CHECK((x)==SCIP_OKAY)
static void arithmetic(void)
{
 int i;CI v;double x;
 for(i=-2400;i<=2400;i++)
 {
  x=i/8.0;v=cexppt(x);CHECK((long double)v.lo<=expl((long double)x));CHECK(expl((long double)x)<=(long double)v.hi);
  x=ldexp(1.0+(i+2400)/4801.0,i/3);v=clogpt(x);
  CHECK((long double)v.lo<=logl((long double)x));CHECK(logl((long double)x)<=(long double)v.hi);
  v=csqrtpt(x);CHECK((long double)v.lo<=sqrtl((long double)x));CHECK(sqrtl((long double)x)<=(long double)v.hi);
 }
 v=cw(ci(-2,-1),100);CHECK(!finiteci(v));
 v=cw(ci(-2,3),2);CHECK(v.lo<=0&&v.hi>=9);
 v=cl(ci(-1,2));CHECK(isinf(v.lo)&&v.lo<0&&v.hi>=log(2.0));
 v=cw(ci(0,4),.5);CHECK(v.lo<=0&&v.hi>=2);
}
static void propagation(void)
{
 SCIP* s=NULL;SCIP_VAR *x,*z,*w,*y;SCIP_CONS* c=NULL;SCIP_Bool ok,stored;SCIP_VAR* ty;SCIP_VAR* tw;SCIP_SOL* initial=NULL;
 CALL(SCIPcreate(&s));CALL(SCIPincludeDefaultPlugins(s));CALL(SCIPcreateProbBasic(s,"two-groups"));
 CALL(SCIPsetBoolParam(s,"nlhdlr/composite/enabled",TRUE));CALL(SCIPsetIntParam(s,"display/verblevel",0));
 CALL(SCIPsetIntParam(s,"presolving/maxrounds",2));CALL(SCIPsetIntParam(s,"presolving/maxrestarts",0));
 CALL(SCIPcreateVarBasic(s,&x,"x",0,12,0,SCIP_VARTYPE_CONTINUOUS));CALL(SCIPaddVar(s,x));
 CALL(SCIPcreateVarBasic(s,&z,"z",0,12,0,SCIP_VARTYPE_CONTINUOUS));CALL(SCIPaddVar(s,z));
 CALL(SCIPcreateVarBasic(s,&w,"w",-100,100,0,SCIP_VARTYPE_CONTINUOUS));CALL(SCIPaddVar(s,w));
 CALL(SCIPcreateVarBasic(s,&y,"y",-100,100,-1,SCIP_VARTYPE_CONTINUOUS));CALL(SCIPaddVar(s,y));
 CALL(SCIPmarkDoNotAggrVar(s,w));CALL(SCIPmarkDoNotMultaggrVar(s,w));
 CALL(SCIPmarkDoNotAggrVar(s,y));CALL(SCIPmarkDoNotMultaggrVar(s,y));
 CALL(SCIPparseCons(s,&c,"[nonlinear] <profile>: <x>*exp(-<x>) + <z>*exp(-<z>) - <w> == 0",TRUE,TRUE,TRUE,TRUE,TRUE,FALSE,FALSE,FALSE,FALSE,FALSE,&ok));
 CHECK(ok);CALL(SCIPaddCons(s,c));CALL(SCIPreleaseCons(s,&c));
 CALL(SCIPparseCons(s,&c,"[linear] <link>: <w> - <y> == 0",TRUE,TRUE,TRUE,TRUE,TRUE,FALSE,FALSE,FALSE,FALSE,FALSE,&ok));
 CHECK(ok);CALL(SCIPaddCons(s,c));CALL(SCIPreleaseCons(s,&c));
 CALL(SCIPcreateSol(s,&initial,NULL));CALL(SCIPsetSolVal(s,initial,x,1));CALL(SCIPsetSolVal(s,initial,z,1));
 CALL(SCIPsetSolVal(s,initial,w,2/exp(1.0)));CALL(SCIPsetSolVal(s,initial,y,2/exp(1.0)));
 CALL(SCIPaddSolFree(s,&initial,&stored));CHECK(stored);
 CALL(SCIPpresolve(s));CALL(SCIPgetTransformedVar(s,y,&ty));CALL(SCIPgetTransformedVar(s,w,&tw));CHECK(ty!=tw);CHECK(SCIPvarIsActive(ty)&&SCIPvarIsActive(tw));
 CHECK(SCIPvarGetUbGlobal(ty)<.75);CHECK(SCIPvarGetUbGlobal(ty)>=2/exp(1.0)-1e-6);
 CALL(SCIPsetRealParam(s,"limits/time",5));CALL(SCIPsetLongintParam(s,"limits/nodes",50));
 CALL(SCIPsolve(s));
 CHECK(SCIPgetDualbound(s)<=-2/exp(1.0)+1e-5);
 CHECK(SCIPgetPrimalbound(s)>=-2/exp(1.0)-1e-5);CHECK(SCIPgetPrimalbound(s)<-.73);
 CALL(SCIPreleaseVar(s,&y));CALL(SCIPreleaseVar(s,&w));CALL(SCIPreleaseVar(s,&z));CALL(SCIPreleaseVar(s,&x));CALL(SCIPfree(&s));
}
static void refusal_identity(void)
{
 SCIP_Longint nodes[2],iterations[2];double bounds[2];int status[2],arm;
 for(arm=0;arm<2;arm++)
 {
  SCIP* s=NULL;SCIP_VAR *x,*y;SCIP_CONS* c=NULL;SCIP_Bool ok;
  CALL(SCIPcreate(&s));CALL(SCIPincludeDefaultPlugins(s));CALL(SCIPcreateProbBasic(s,"unbounded-carrier"));
  CALL(SCIPsetBoolParam(s,"nlhdlr/composite/enabled",arm));CALL(SCIPsetIntParam(s,"display/verblevel",0));
  CALL(SCIPsetHeuristics(s,SCIP_PARAMSETTING_OFF,TRUE));CALL(SCIPsetLongintParam(s,"limits/nodes",1));CALL(SCIPsetRealParam(s,"limits/time",20));
  CALL(SCIPcreateVarBasic(s,&x,"x",-SCIPinfinity(s),SCIPinfinity(s),0,SCIP_VARTYPE_CONTINUOUS));CALL(SCIPaddVar(s,x));
  CALL(SCIPcreateVarBasic(s,&y,"y",0,1,1,SCIP_VARTYPE_CONTINUOUS));CALL(SCIPaddVar(s,y));
  CALL(SCIPparseCons(s,&c,"[nonlinear] <profile>: exp(-<x>^2)-<y> <= 0",TRUE,TRUE,TRUE,TRUE,TRUE,FALSE,FALSE,FALSE,FALSE,FALSE,&ok));CHECK(ok);
  CALL(SCIPaddCons(s,c));CALL(SCIPreleaseCons(s,&c));CALL(SCIPsolve(s));
  nodes[arm]=SCIPgetNNodes(s);iterations[arm]=SCIPgetNLPIterations(s);bounds[arm]=SCIPgetDualbound(s);status[arm]=SCIPgetStatus(s);
  CALL(SCIPreleaseVar(s,&x));CALL(SCIPreleaseVar(s,&y));CALL(SCIPfree(&s));
 }
 CHECK(nodes[0]==nodes[1]);CHECK(iterations[0]==iterations[1]);CHECK(bounds[0]==bounds[1]);CHECK(status[0]==status[1]);
}

int main(void){arithmetic();propagation();refusal_identity();puts("composite interval and internal-column propagation tests passed");return 0;}
