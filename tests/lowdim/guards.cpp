/* Isolate overlapping guards without adding a runtime fault switch. Each fake
 * changes one native observation; all other calls use the real SCIP library. */
#include "scip/lowdim/lowdim.cpp"
#include "scip/presol_lowdim.h"
#include "scip/booleanlowreach_publication.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_expr.h"
#include "scip/scipdefplugins.h"
#include <cstring>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>

static std::string fault;
static int bests;
static SCIP_Real observedOriginal(SCIP* s, SCIP_SOL* p, const char* stage) {
   double v = SCIPgetSolOrigObj(s,p);
   if ((fault == "pre-original" && !std::strcmp(stage,"native")) ||
       (fault == "post-original" && !std::strcmp(stage,"closure"))) return v+1;
   if (fault == "incumbent-source" && !std::strcmp(stage,"witness")) return v-1e-7;
   if (fault == "exact-gap") return 0;
   return v;
}
static SCIP_Real observedTransformed(SCIP* s, SCIP_SOL* p, const char* stage) {
   double v = SCIPgetSolTransObj(s,p);
   if ((fault == "pre-transformed" && !std::strcmp(stage,"native")) ||
       (fault == "post-transformed" && !std::strcmp(stage,"closure"))) return v+1;
   if (fault == "incumbent-native" && !std::strcmp(stage,"witness")) return v-1e-7;
   if (fault == "exact-gap") return 0;
   return v;
}
static SCIP_SOL* observedBest(SCIP* s) {
   ++bests;
   return fault == "stored" && bests == 2 ? nullptr : SCIPgetBestSol(s);
}
static SCIP_RETCODE observedCheck(SCIP* s, SCIP_SOL* p, SCIP_Bool* feasible, SCIP_Bool print, SCIP_Bool complete) {
   auto rc = SCIPcheckSolOrig(s,p,feasible,print,complete);
   if (fault == "feasible") *feasible = FALSE;
   return rc;
}
static SCIP_RETCODE observedTry(SCIP* s, SCIP_SOL** p, SCIP_Bool a, SCIP_Bool b, SCIP_Bool c,
                               SCIP_Bool d, SCIP_Bool e, SCIP_Bool* stored) {
   auto rc = SCIPtrySolFree(s,p,a,b,c,d,e,stored);
   if (fault == "stored") *stored = FALSE;
   return rc;
}
static SCIP_Real observedCutoff(SCIP* s) {
   if (fault == "cutoff") return 1;
   if (fault == "exact-gap") return -1;
   return SCIPgetCutoffbound(s);
}
static SCIP_Bool observedPublication(SCIP* s, SCIP_Real m, SCIP_SOL* p, SCIP_Bool stored) {
   // Isolate the earlier redundant gap/storage checks; all other tests use the
   // actual shared publication check, including its best-object identity guard.
   if (fault == "exact-gap" || fault == "stored") return TRUE;
   return SCIPbooleanPublicationAllowed(s,m,p,stored);
}
static int observedMinimize(const LDInput* in, LDOutput* out) {
   if (fault == "rounding" || fault == "exact-gap") {
      out->point[0] = 0;
      out->status = LD_GAP;
      out->lower = fault == "rounding" ? 1 : 0;
      out->upper = fault == "rounding" ? 1 : 1e-6;
      return LD_GAP;
   }
   return ld_minimize(in,out);
}
#define SCIPgetSolOrigObj(s,p) observedOriginal(s,p,stage)
#define SCIPgetSolTransObj(s,p) observedTransformed(s,p,stage)
#define SCIPgetBestSol observedBest
#define SCIPcheckSolOrig observedCheck
#define SCIPtrySolFree observedTry
#define SCIPgetCutoffbound observedCutoff
#define SCIPbooleanPublicationAllowed observedPublication
#define ld_minimize observedMinimize
#define SCIPincludePresolLowdim lowdimTestIncludePresol
#define SCIPprobeLowdim lowdimTestProbe
#include "scip/presol_lowdim.cpp"
#undef SCIPgetSolOrigObj
#undef SCIPgetSolTransObj
#undef SCIPgetBestSol
#undef SCIPcheckSolOrig
#undef SCIPtrySolFree
#undef SCIPgetCutoffbound
#undef SCIPbooleanPublicationAllowed
#undef ld_minimize
#undef SCIPincludePresolLowdim
#undef SCIPprobeLowdim

static void require(bool value, const char* message) {
   if (!value) throw std::runtime_error(message);
}
static void okay(SCIP_RETCODE code) { require(code == SCIP_OKAY, "SCIP call failed"); }
int main(int argc, char** argv) {
 try {
   require(argc == 2, "supply a scratch directory");
   const std::string path = std::string(argv[1])+"/guard.cip";
   for (const char* test : {"rounding", "pre-original", "pre-transformed", "post-original",
         "post-transformed", "cutoff", "exact-gap", "stored", "feasible", "incumbent-source",
         "incumbent-native", "strong-duality"}) {
      fault=test;
      std::ofstream model(path);
      model << "STATISTICS\n Problem name : guard\nOBJECTIVE\n Sense : minimize\nVARIABLES\n"
            << " [continuous] <x>: obj=0, original bounds=[-1,1]\n"
            << " [continuous] <z>: obj=" << (fault=="rounding" ? 3 : 1)
            << ", original bounds=[-inf,+inf]\nCONSTRAINTS\n [nonlinear] <carrier>: "
            << (fault=="rounding" ? "1+3*<x>^2-3*<z>" : "<x>^2-<z>") << " <= 0;\nEND\n";
      model.close();
      SCIP* s=nullptr;
      okay(SCIPcreate(&s));
      okay(SCIPincludeDefaultPlugins(s));
      okay(SCIPsetIntParam(s,"display/verblevel",0));
      okay(SCIPreadProb(s,path.c_str(),nullptr));
      if (fault=="strong-duality") okay(SCIPsetBoolParam(s,"misc/allowstrongdualreds",FALSE));
      okay(SCIPtransformProb(s));
      if (fault=="incumbent-source" || fault=="incumbent-native") {
         SCIP_SOL* seed=nullptr;
         okay(SCIPcreateOrigSol(s,&seed,nullptr));
         SCIP_Bool stored=FALSE;
         okay(SCIPaddSolFree(s,&seed,&stored));
         require(stored,"seed not stored");
      }
      bests=0;
      SCIP_RESULT result=SCIP_DIDNOTFIND;
      okay(attempt(s,&result));
      if (fault=="rounding") {
         require(result==SCIP_CUTOFF,"outward witness did not close");
         auto best=SCIPgetBestSol(s);
         require(best!=nullptr,"missing witness");
         const auto z=SCIPfindVar(s,"z");
         require(Q(3)*Q(SCIPgetSolVal(s,best,z))>=Q(1),"witness is inward of exact row");
      } else require(result!=SCIP_CUTOFF, test);
      if (SCIPgetBestSol(s))
         require(!SCIPbooleanPublicationAllowed(s,0,SCIPgetBestSol(s),FALSE),"shared storage guard");
      okay(SCIPfree(&s));
      std::cout << "isolated guard passed: " << test << '\n';
   }
   // Calling round zero again models a restart. Only a new transformed solve
   // (PRESOLINIT) may reset the attempt budget. Use a metadata-refused problem
   // so this tests the guard rather than a cutoff stopping the next call.
   fault.clear();
   SCIP* s=nullptr;
   okay(SCIPcreate(&s));
   okay(SCIPincludeDefaultPlugins(s));
   okay(SCIPsetIntParam(s,"display/verblevel",0));
   okay(SCIPcreateProbBasic(s,"attempt-budget"));
   okay(SCIPtransformProb(s));
   auto presol=SCIPfindPresol(s,"lowdim");
   require(presol!=nullptr,"missing presolver");
   int changed=0;
   auto execute=[&]() {
      SCIP_RESULT result=SCIP_DIDNOTRUN;
      okay(execLowdim(s,presol,0,SCIP_PRESOLTIMING_FAST,
         0,0,0,0,0,0,0,0,0,0,
         &changed,&changed,&changed,&changed,&changed,
         &changed,&changed,&changed,&changed,&changed,&result));
      return result;
   };
   okay(SCIPsetBoolParam(s,"presolving/lowdim/enabled",FALSE));
   require(execute()==SCIP_DIDNOTRUN,"disabled presolver attempted proof");
   okay(SCIPsetBoolParam(s,"presolving/lowdim/enabled",TRUE));
   okay(initLowdim(s,presol));
   require(execute()==SCIP_DIDNOTFIND,"first attempt did not run");
   require(execute()==SCIP_DIDNOTRUN,"restart repeated the attempt");
   okay(initLowdim(s,presol));
   require(execute()==SCIP_DIDNOTFIND,"new solve did not reset attempt budget");
   okay(SCIPfree(&s));
   std::cout << "per-solve attempt budget passed\n";
 } catch(const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
 return 0;
}
