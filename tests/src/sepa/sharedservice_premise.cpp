/* Live-premise and stored-cut regression. SPDX-License-Identifier: Apache-2.0 */
#include "scip/sepa_sharedservice.cpp"
#include "scip/scipdefplugins.h"
#include <cstdlib>
namespace {
bool audited=false;
void checked(bool ok,int line) {if(!ok) {std::fprintf(stderr,"live premise regression failed at line %d\n",line);std::abort();}}
#define check(ok) checked((ok),__LINE__)
SCIP_VAR* transformed(SCIP* scip,const char* name) {
   SCIP_VAR* var=SCIPfindVar(scip,name);check(var!=nullptr);
   SCIP_VAR* result=nullptr;check(SCIPgetTransformedVar(scip,var,&result)==SCIP_OKAY);return result;
}
static SCIP_DECL_PRESOLEXEC(aggregatePackingColumn) {
   *result=SCIP_DIDNOTFIND;
   auto before=discover(scip,true);check(!before.empty());
   auto x=transformed(scip,"x"),u=transformed(scip,"u"),v=transformed(scip,"v");
   SCIP_VAR* vars[]={u,v};SCIP_Real values[]={1,-1};
   SCIP_CONS* bounds=nullptr;
   SCIP_CALL(SCIPcreateConsBasicLinear(scip,&bounds,"mapped-x-bounds",2,vars,values,0,1));
   SCIP_CALL(SCIPaddCons(scip,bounds));SCIP_CALL(SCIPreleaseCons(scip,&bounds));
   SCIP_Bool infeasible=FALSE,aggregated=FALSE;
   SCIP_CALL(SCIPmultiaggregateVar(scip,x,2,vars,values,0,&infeasible,&aggregated));
   check(aggregated && !infeasible);
   // This is also the predicate used before replaying every cached row.
   Parser work;bool unchanged=false;
   try {unchanged=premisesUnchanged(scip,before.front(),work);} catch(const Decline&) {}
   check(!unchanged);
   *result=SCIP_SUCCESS;return SCIP_OKAY;
}
static void checkAcceptedPoint(SCIP* scip) {
   SCIP_SOL* sol=nullptr;SCIP_CALL_ABORT(SCIPcreateSol(scip,&sol,nullptr));
   for(int i=0;i<SCIPgetNVars(scip);++i) SCIP_CALL_ABORT(SCIPsetSolVal(scip,sol,SCIPgetVars(scip)[i],0));
   SCIP_CALL_ABORT(SCIPsetSolVal(scip,sol,transformed(scip,"s"),1));
   for(const char* name:{"t0","t1"}) SCIP_CALL_ABORT(SCIPsetSolVal(scip,sol,transformed(scip,name),.5));
   for(const char* name:{"y0","y1"}) SCIP_CALL_ABORT(SCIPsetSolVal(scip,sol,transformed(scip,name),1));
   for(const char* name:{"u","v"}) SCIP_CALL_ABORT(SCIPsetSolVal(scip,sol,transformed(scip,name),std::ldexp(1.,60)));
   SCIP_Bool feasible=FALSE;
   SCIP_CALL_ABORT(SCIPcheckSol(scip,sol,FALSE,TRUE,TRUE,TRUE,TRUE,&feasible));
   check(feasible); // The original-space row would reject this point.
   SCIP_CALL_ABORT(SCIPfreeSol(scip,&sol));
}
static SCIP_DECL_SEPAEXECLP(auditStoredCuts) {
   *result=SCIP_DIDNOTRUN;
   for(int i=0;i<SCIPgetNCuts(scip);++i)
      check(std::strcmp(SCIProwGetName(SCIPgetCuts(scip)[i]),"sharedservice")!=0);
   check(discover(scip,true).empty());
   audited=true;return SCIP_OKAY;
}
}
int main(int argc,char** argv) {
   check(argc==2);SCIP* scip=nullptr;SCIP_CALL_ABORT(SCIPcreate(&scip));SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
   SCIP_CALL_ABORT(SCIPreadProb(scip,argv[1],nullptr));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip,"presolving/maxrounds",1));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip,"misc/allowstrongdualreds",FALSE));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip,"misc/allowweakdualreds",FALSE));
   SCIP_CALL_ABORT(SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE));
   for(int i=0;i<SCIPgetNOrigVars(scip);++i) {
      auto var=SCIPgetOrigVars(scip)[i];
      if(std::strcmp(SCIPvarGetName(var),"x")) {SCIPmarkDoNotAggrVar(scip,var);SCIPmarkDoNotMultaggrVar(scip,var);}
   }
   SCIP_PRESOL* presol=nullptr;SCIP_SEPA* sepa=nullptr;
   SCIP_CALL_ABORT(SCIPincludePresolBasic(scip,&presol,"testaggregation","packing-column substitution",9999999,1,SCIP_PRESOLTIMING_FAST,aggregatePackingColumn,nullptr));
   SCIP_CALL_ABORT(SCIPincludeSepaBasic(scip,&sepa,"testaudit","inspect actual stored cuts",99999,0,1,FALSE,FALSE,auditStoredCuts,nullptr,nullptr));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip,"separating/sharedservice/enabled",TRUE));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip,"separating/sharedservice/conditionalonly",TRUE));
   SCIP_CALL_ABORT(SCIPsetLongintParam(scip,"limits/nodes",1));SCIP_CALL_ABORT(SCIPsetRealParam(scip,"limits/time",10));
   SCIP_CALL_ABORT(SCIPpresolve(scip));checkAcceptedPoint(scip);
   SCIP_CALL_ABORT(SCIPsolve(scip));check(audited);SCIP_CALL_ABORT(SCIPfree(&scip));
}
