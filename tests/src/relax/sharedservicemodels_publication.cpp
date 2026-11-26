/* Native publication fault regressions; no hooks enter the solver library. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/relax_sharedservicemodels.h"
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
namespace {
std::string fault;
bool inserted=false;
int originalChecks=0,storedObjectives=0;
double forcedObjective=0;
SCIP_RETCODE checkedOriginal(SCIP* scip,SCIP_SOL* sol,SCIP_Bool* feasible,SCIP_Bool printreason,SCIP_Bool completely) {
   SCIP_RETCODE result=SCIPcheckSolOrig(scip,sol,feasible,printreason,completely);
   ++originalChecks;
   if((fault=="native-witness" && originalChecks==1) || (fault=="stored-native-witness" && originalChecks==2)) *feasible=FALSE;
   return result;
}
SCIP_Real nativeObjective(SCIP* scip,SCIP_SOL* sol) {
   double value=SCIPgetSolTransObj(scip,sol);
   if(fault=="rounded-objective") return SCIPtransformObj(scip,forcedObjective);
   if(fault=="native-objective" && !inserted) return value+5e-9;
   if(fault=="stored-objective" && inserted && storedObjectives++==0) return value+5e-9;
   return value;
}
SCIP_Real originalObjective(SCIP* scip,SCIP_SOL* sol) {
   double value=SCIPgetSolOrigObj(scip,sol);
   if(inserted && fault=="original-objective") return value+5e-9;
   // Only the pre-existing second-mode point has the conflicting original
   // objective. The prospective first-mode witness keeps its real objective.
   if(fault=="original-incumbent" && SCIPgetSolVal(scip,sol,SCIPfindVar(scip,"y1"))>.5)
      return value-5e-8;
   return value;
}
SCIP_Real transportedObjective(SCIP* scip,SCIP_Real value) {
   double result=SCIPretransformObj(scip,value);
   return inserted && fault=="native-retransport"?result+5e-9:result;
}
SCIP_Real storedValue(SCIP* scip,SCIP_SOL* sol,SCIP_VAR* var) {
   double value=SCIPgetSolVal(scip,sol,var);
   return fault=="stored-witness-representation" && inserted?value+.5:value;
}
SCIP_Real cutoff(SCIP* scip) {
   if(fault=="final-witness-comparison") return SCIPgetSolTransObj(scip,SCIPgetBestSol(scip))-.25;
   if(fault=="final-cutoff-comparison") return SCIPgetSolTransObj(scip,SCIPgetBestSol(scip))+1.;
   return SCIPgetCutoffbound(scip);
}
SCIP_Bool closes(SCIP* scip,SCIP_Real left,SCIP_Real right) {
   if(fault=="first-comparison" && !inserted) return FALSE;
   if(fault=="final-witness-comparison" && inserted && right!=cutoff(scip)) return FALSE;
   return SCIPisGE(scip,left,right);
}
void competitor(SCIP* scip,double saving) {
   SCIP_SOL* better=nullptr;SCIP_CALL_ABORT(SCIPcreateOrigSol(scip,&better,nullptr));
   for(auto entry:{std::make_pair("s",1./3.-saving),std::make_pair("t1",.25),std::make_pair("y1",1.),std::make_pair("z",1.)})
      SCIP_CALL_ABORT(SCIPsetSolVal(scip,better,SCIPfindVar(scip,entry.first),entry.second));
   SCIP_Bool kept=FALSE;SCIP_CALL_ABORT(SCIPtrySolFree(scip,&better,FALSE,TRUE,TRUE,TRUE,TRUE,&kept));
   if(!kept) std::abort();
}
SCIP_RETCODE insertWitness(SCIP* scip,SCIP_SOL** sol,SCIP_Bool printreason,SCIP_Bool completely,
   SCIP_Bool bounds,SCIP_Bool integral,SCIP_Bool lprows,SCIP_Bool* stored) {
   if(fault=="best-within-epsilon") competitor(scip,4e-10);
   SCIP_RETCODE result=SCIPtrySolFree(scip,sol,printreason,completely,bounds,integral,lprows,stored);
   inserted=*stored;
   if(inserted && fault=="post-incumbent") competitor(scip,2e-8);
   return result;
}
}
#define SCIPcheckSolOrig checkedOriginal
#define SCIPgetSolTransObj nativeObjective
#define SCIPgetSolOrigObj originalObjective
#define SCIPretransformObj transportedObjective
#define SCIPgetSolVal storedValue
#define SCIPgetCutoffbound cutoff
#define SCIPisGE closes
#define SCIPtrySolFree insertWitness
#include "scip/relax_sharedservicemodels.cpp"
#undef SCIPcheckSolOrig
#undef SCIPgetSolTransObj
#undef SCIPgetSolOrigObj
#undef SCIPretransformObj
#undef SCIPgetSolVal
#undef SCIPgetCutoffbound
#undef SCIPisGE
#undef SCIPtrySolFree
int main(int argc,char** argv) {
   if(argc!=3) return 2;fault=argv[1];
   SCIP* scip=nullptr;SCIP_CALL_ABORT(SCIPcreate(&scip));SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
   SCIP_CALL_ABORT(SCIPreadProb(scip,argv[2],nullptr));
   // The work budget is the default since the SCIP decision on it.
   SCIP_Bool workbudget=FALSE;SCIP_CALL_ABORT(SCIPgetBoolParam(scip,"presolving/sharedservicemodels/workbudget",&workbudget));
   if(!workbudget) std::abort();
   SCIP_CALL_ABORT(SCIPsetIntParam(scip,"presolving/maxrounds",0));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip,"propagating/maxroundsroot",0));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip,"propagating/maxrounds",0));
   SCIP_CALL_ABORT(SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE));
   SCIP_CALL_ABORT(SCIPsetLongintParam(scip,"limits/nodes",1));SCIP_CALL_ABORT(SCIPsetRealParam(scip,"limits/time",10));
   SCIP_CALL_ABORT(SCIPsetRealParam(scip,"numerics/epsilon",1e-6));
   if(fault=="rounded-objective") forcedObjective=asDouble(Q(1LL<<30)/10+Q(-double(1LL<<30)/10+1));
   if(fault=="corrupt-row" || fault=="corrupt-bound" || fault=="corrupt-objective") {
      auto source=capture(scip,false);Work work{std::chrono::steady_clock::now()+std::chrono::seconds(2)};
      auto proof=solve(source->model,[](const std::vector<Pattern>&){return std::vector<double>{0.};},work);
      if(fault=="corrupt-row") proof.winner[0].items.clear();
      if(fault=="corrupt-bound") source->model.stations[0].lo=2;
      if(fault=="corrupt-objective") proof.optimum+=1;
      try {witness(scip,*source,proof,work);std::abort();} catch(const Refuse& error) {
         const char* expected=fault=="corrupt-row"?"witness-row":fault=="corrupt-bound"?"witness-bound":"witness-objective";
         if(std::strcmp(error.what(),expected)) std::abort();
         std::printf("CORRUPT_CERTIFICATE_REFUSED=%s\n",expected);
      }
   } else {
      if(fault=="original-incumbent") {
         SCIP_SOL* earlier=nullptr;
         SCIP_CALL_ABORT(SCIPcreateOrigSol(scip,&earlier,nullptr));
         for(auto entry:{std::make_pair("s",1./3.+4e-10),std::make_pair("t1",.25),
                         std::make_pair("y1",1.),std::make_pair("z",1.)})
            SCIP_CALL_ABORT(SCIPsetSolVal(scip,earlier,SCIPfindVar(scip,entry.first),entry.second));
         SCIP_Bool kept=FALSE;SCIP_CALL_ABORT(SCIPaddSolFree(scip,&earlier,&kept));
         if(!kept) std::abort();
      }
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip,"presolving/sharedservicemodels/enabled",TRUE));
      SCIP_CALL_ABORT(SCIPsolve(scip));
      // The all-incumbent check must refuse before creating/checking a witness.
      if(fault=="original-incumbent" && (inserted || originalChecks!=0)) std::abort();
   }
   SCIP_CALL_ABORT(SCIPfree(&scip));
}
