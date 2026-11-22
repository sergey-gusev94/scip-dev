/* Exercise transformed solutions with omitted auxiliary columns. */
#include <fenv.h>
#include <math.h>
#if defined(__x86_64__)
#include <xmmintrin.h>
#endif
#include <stdio.h>
#include <string.h>
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/pub_presol.h"
#include "scip/cons_linear.h"
#include "scip/pub_cons.h"
#include "scip/solution_adoption.h"

#define CALL(x) do { if( (x) != SCIP_OKAY ) return 1; } while(0)
#define CHECK(x) do { if( !(x) ) { fprintf(stderr, "failed: %s at line %d\n", #x, __LINE__); return 2; } } while(0)
static double physicalValue(SCIP_VAR* var, const char* mode)
{
   const char* name = SCIPvarGetName(var);
   if( mode == NULL || strcmp(mode, "repeated") == 0 || strcmp(mode, "unchecked") == 0 || strcmp(mode, "modifiable") == 0 ) return 2.0;
   if( strcmp(mode, "adoption") == 0 ) return strcmp(name, "z") == 0 ? 0.0 : 2.0;
   if( strcmp(mode, "linear") == 0 ) return strcmp(name, "t") == 0 ? 1000000.5 : 1.0;
   return strcmp(name, "x") == 0 ? 1.5e-6 : strcmp(name, "y") == 0 ? 2e-6 : 1.0;
}

/* Exercise a transformed bound and a fixed auxiliary after logspace runs. */
static SCIP_DECL_PRESOLEXEC(fixAux)
{
   SCIP_VAR* z;
   SCIP_VAR* logvar = SCIPfindVar(scip, "logspace_u_0_0");
   SCIP_Bool infeasible;
   SCIP_Bool fixed;
   if( logvar == NULL )
      return SCIP_ERROR;
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "z"), &z) );
   SCIP_CALL( SCIPchgVarLb(scip, z, 0.0) );
   SCIP_CALL( SCIPdelCons(scip, SCIPfindCons(scip, "source-singleton")) );
   SCIP_CALL( SCIPfixVar(scip, logvar, log(2.0) - 1e-8, &infeasible, &fixed) );
   if( infeasible || !fixed )
      return SCIP_ERROR;
   ++*nfixedvars;
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

static SCIP_VAR* findFeatureBit(SCIP* scip)
{
   for( int i = 0; i < SCIPgetNVars(scip); ++i )
   {
      SCIP_VAR* var = SCIPgetVars(scip)[i];
      if( strncmp(SCIPvarGetName(var), "logspace_bit_", 13) == 0 )
         return var;
   }
   return NULL;
}

static SCIP_DECL_PRESOLEXEC(aggregateOntoBit)
{
   SCIP_VAR* q;
   SCIP_VAR* bit = findFeatureBit(scip);
   SCIP_Bool infeasible;
   SCIP_Bool redundant;
   SCIP_Bool aggregated;

   if( bit == NULL )
      return SCIP_ERROR;
   if( strcmp(SCIPpresolGetName(presol), "aggregateSourceBit") == 0 )
   {
      SCIP_VAR* b;
      SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "b"), &b) );
      SCIP_CALL( SCIPaggregateVars(scip, b, bit, 1.0, -1.0, 0.0, &infeasible, &redundant, &aggregated) );
      if( infeasible || !aggregated || SCIPvarGetStatus(b) != SCIP_VARSTATUS_AGGREGATED )
         return SCIP_ERROR;
      ++*naggrvars;
   }
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "q"), &q) );
   SCIP_CALL( SCIPaggregateVars(scip, q, bit, 1.0, -1.0, 0.0, &infeasible, &redundant, &aggregated) );
   if( infeasible || !aggregated || SCIPvarGetStatus(q) != SCIP_VARSTATUS_AGGREGATED )
      return SCIP_ERROR;
   ++*naggrvars;
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

static SCIP_DECL_EVENTINITSOL(pauseFirstRun)
{
   if( SCIPgetNRuns(scip) == 1 )
      return SCIPsetLongintParam(scip, "limits/nodes", 0);
   return SCIP_OKAY;
}

static SCIP_DECL_EVENTEXEC(noEvent)
{
   return SCIP_OKAY;
}

int main(int argc, char** argv)
{
   SCIP* scip = NULL;
   SCIP_SOL* sol = NULL;
   SCIP_Bool feasible = FALSE;
   SCIP_Bool unsupported = FALSE;
   int i;
   CHECK(argc == 2 || argc == 3);
   CALL( SCIPcreate(&scip) );
   CALL( SCIPincludeDefaultPlugins(scip) );
   CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   CALL( SCIPsetBoolParam(scip, "presolving/logspace/enabled", TRUE) );
   for( i = 0; i < SCIPgetNPresols(scip); ++i )
   {
      SCIP_PRESOL* presol = SCIPgetPresols(scip)[i];
      char name[256];
      (void)snprintf(name, sizeof(name), "presolving/%s/maxrounds", SCIPpresolGetName(presol));
      CALL( SCIPsetIntParam(scip, name, 0) );
   }
   CALL( SCIPsetIntParam(scip, "presolving/logspace/maxrounds", -1) );
   CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   CALL( SCIPsetIntParam(scip, "misc/usesymmetry", 0) );
   CALL( SCIPreadProb(scip, argv[1], NULL) );
   if( argc == 3 && strcmp(argv[2], "reoptimization") == 0 )
   {
      CALL( SCIPenableReoptimization(scip, TRUE) );
      CALL( SCIPpresolve(scip) );
      CHECK(SCIPgetNAdoptionChecks(scip) == 0);
      CHECK(SCIPpresolGetNAddConss(SCIPfindPresol(scip, "logspace")) == 0);
      CALL( SCIPfree(&scip) );
      return 0;
   }
   if( argc == 3 && strcmp(argv[2], "restart") == 0 )
   {
      SCIP_EVENTHDLR* handler = NULL;
      CALL( SCIPincludeEventhdlrBasic(scip, &handler, "pauseFirstRun", "pause before the first node",
         noEvent, NULL) );
      CALL( SCIPsetEventhdlrInitsol(scip, handler, pauseFirstRun) );
      CALL( SCIPsolve(scip) );
      CHECK(SCIPgetStage(scip) == SCIP_STAGE_SOLVING);
      CHECK(SCIPgetNRuns(scip) == 1);
      CHECK(SCIPgetNAdoptionChecks(scip) == 1);
      CHECK(SCIPfindCons(scip, "logspace_row_0") != NULL);
      CALL( SCIPrestartSolve(scip) );
      CALL( SCIPsetLongintParam(scip, "limits/nodes", -1) );
      CALL( SCIPsolve(scip) );
      CHECK(SCIPgetNRuns(scip) == 2);
      CHECK(SCIPgetNAdoptionChecks(scip) == 1);
      CHECK(SCIPfindCons(scip, "logspace_row_0") != NULL);
      CALL( SCIPfree(&scip) );
      return 0;
   }
   if( argc == 3 && (strcmp(argv[2], "aggregation") == 0 || strcmp(argv[2], "objective-aggregation") == 0) )
   {
      SCIP_Bool aggregatesourcebit = strcmp(argv[2], "aggregation") == 0;
      SCIP_PRESOL* presol = NULL;
      SCIP_VAR* bit;
      SCIP_VAR* logvar;
      SCIP_VAR* b = SCIPfindVar(scip, "b");
      SCIP_VAR* measured = aggregatesourcebit ? b : SCIPfindVar(scip, "q");
      SCIP_Real physical;
      SCIP_Real objective;
      SCIP_Real completedphysical;
      SCIP_Real completedobjective;
      CALL( SCIPsetBoolParam(scip, "presolving/donotaggr", FALSE) );
      CALL( SCIPincludePresolBasic(scip, &presol,
         aggregatesourcebit ? "aggregateSourceBit" : "aggregateObjectiveColumn", "exercise reverse aggregation",
         9999999, 1, SCIP_PRESOLTIMING_FAST, aggregateOntoBit, NULL) );
      CALL( SCIPpresolve(scip) );
      bit = findFeatureBit(scip);
      CHECK(bit != NULL);
      logvar = SCIPfindVar(scip, "logspace_u_2_0");
      CHECK(logvar != NULL);
      CALL( SCIPcreateSol(scip, &sol, NULL) );
      CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "n"), 2.0) );
      CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "v"), 1.0) );
      CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "t"), 3.0) );
      if( !aggregatesourcebit )
         CALL( SCIPsetSolVal(scip, sol, b, 1.0) );
      CALL( SCIPsetSolVal(scip, sol, bit, 1.0 - SCIPfeastol(scip) / 2.0) );
      physical = SCIPgetSolVal(scip, sol, measured);
      objective = SCIPgetSolOrigObj(scip, sol);
      CHECK(physical == 1.0 - SCIPfeastol(scip) / 2.0);
      CALL( SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible) );
      completedphysical = SCIPgetSolVal(scip, sol, measured);
      completedobjective = SCIPgetSolOrigObj(scip, sol);
      if( completedphysical != physical || completedobjective != objective )
         fprintf(stderr, "completion changed physical value %.17g to %.17g and objective %.17g to %.17g\n",
            physical, completedphysical, objective, completedobjective);
      CHECK(completedphysical == physical && completedobjective == objective);
      CHECK(SCIPisFeasEQ(scip, SCIPgetSolVal(scip, sol, logvar), log(2.0)));
      CALL( SCIPfreeSol(scip, &sol) );
      CALL( SCIPfree(&scip) );
      return 0;
   }
   if( argc == 3 && strcmp(argv[2], "adoption") == 0 )
   {
      SCIP_PRESOL* presol = NULL;
      CALL( SCIPincludePresolBasic(scip, &presol, "fixAux", "exercise auxiliary fixing",
         9999999, 1, SCIP_PRESOLTIMING_FAST, fixAux, NULL) );
   }
   if( argc == 3 && (strcmp(argv[2], "unchecked") == 0 || strcmp(argv[2], "modifiable") == 0) )
   {
      SCIP_CONS* cons = NULL;
      SCIP_VAR* vars[2] = {SCIPgetOrigVars(scip)[0], SCIPgetOrigVars(scip)[1]};
      SCIP_Real coefs[2] = {1.0, -1.0};
      SCIP_Bool modifiable = strcmp(argv[2], "modifiable") == 0;
      /* The physical point (2,2) violates this row, which the original-space
       * checker skips. It cannot be a premise for checking added log rows. */
      CALL( SCIPcreateConsLinear(scip, &cons, "unsupported-premise", 2, vars, coefs,
         -SCIPinfinity(scip), -1.0, modifiable, modifiable, modifiable, modifiable,
         modifiable, FALSE, modifiable, FALSE, FALSE, FALSE) );
      CALL( SCIPaddCons(scip, cons) );
      CALL( SCIPreleaseCons(scip, &cons) );
      unsupported = TRUE;
   }
   if( argc == 3 && strcmp(argv[2], "repeated") == 0 )
   {
      SCIP_CONS* cons = NULL;
      SCIP_VAR* var = SCIPgetOrigVars(scip)[0];
      SCIP_VAR* vars[3] = {var, var, var};
      SCIP_Real coefs[3] = {1.0, 1.0, 1.0};
      CALL( SCIPcreateConsBasicLinear(scip, &cons, "repeated-columns", 3, vars, coefs, -SCIPinfinity(scip), 6.0) );
      CHECK(SCIPgetNVarsLinear(scip, cons) == 3);
      CALL( SCIPaddCons(scip, cons) );
      CALL( SCIPreleaseCons(scip, &cons) );
      CALL( SCIPpresolve(scip) );
      CHECK(SCIPpresolGetNAddConss(SCIPfindPresol(scip, "logspace")) == 0);
      CALL( SCIPfree(&scip) );
      return 0;
   }
   if( argc == 3 && (strcmp(argv[2], "downward") == 0 || strcmp(argv[2], "sse-downward") == 0) )
   {
      /* The certified exp/log enclosures assume nearest rounding, also in the
       * SSE control register that fegetround() may not report. */
      int sse = strcmp(argv[2], "sse-downward") == 0;
#if defined(__x86_64__)
      unsigned int csr = _mm_getcsr();
      if( sse )
         _mm_setcsr((csr & ~0x6000u) | 0x2000u);
#else
      if( sse )
         return 0;
#endif
      if( !sse )
         CHECK(fesetround(FE_DOWNWARD) == 0);
      CALL( SCIPpresolve(scip) );
#if defined(__x86_64__)
      _mm_setcsr(csr);
#endif
      CHECK(fesetround(FE_TONEAREST) == 0);
      CHECK(SCIPpresolGetNAddConss(SCIPfindPresol(scip, "logspace")) == 0);
      CALL( SCIPfree(&scip) );
      return 0;
   }
   CALL( SCIPtransformProb(scip) );
   CALL( SCIPcreateOrigSol(scip, &sol, NULL) );
   for( i = 0; i < SCIPgetNOrigVars(scip); ++i )
   {
      SCIP_VAR* v = SCIPgetOrigVars(scip)[i];
      double value = physicalValue(v, argc == 2 ? NULL : argv[2]);
      CALL( SCIPsetSolVal(scip, sol, v, value) );
   }
   CALL( SCIPcheckSolOrig(scip, sol, &feasible, TRUE, TRUE) );
   CHECK(feasible);
   CALL( SCIPfreeSol(scip, &sol) );
   CALL( SCIPpresolve(scip) );
   if( unsupported )
   {
      CHECK(SCIPpresolGetNAddConss(SCIPfindPresol(scip, "logspace")) == 0);
      CALL( SCIPfree(&scip) );
      return 0;
   }
   CHECK(SCIPpresolGetNAddConss(SCIPfindPresol(scip, "logspace")) > 0);
   for( i = 0; i < SCIPgetNConss(scip); ++i )
   {
      SCIP_CONS* cons = SCIPgetConss(scip)[i];
      if( strncmp(SCIPconsGetName(cons), "logspace_", 9) == 0 )
         CHECK(!SCIPconsIsModifiable(cons));
   }
   CALL( SCIPcreateSol(scip, &sol, NULL) );
   for( i = 0; i < SCIPgetNOrigVars(scip); ++i )
   {
      SCIP_VAR* v = SCIPgetOrigVars(scip)[i];
      double value = physicalValue(v, argc == 2 ? NULL : argv[2]);
      CALL( SCIPsetSolVal(scip, sol, v, value) );
   }
   CALL( SCIPcheckSol(scip, sol, TRUE, TRUE, TRUE, TRUE, TRUE, &feasible) );
   CHECK(feasible);
   if( argc == 3 && strcmp(argv[2], "adoption") == 0 )
   {
      SCIP_VAR* z = SCIPfindVar(scip, "z");
      SCIP_Bool stored = FALSE;
      CALL( SCIPsetSolVal(scip, sol, z, -5e-7) );
      CALL( SCIPcheckSol(scip, sol, TRUE, TRUE, TRUE, TRUE, TRUE, &feasible) );
      CHECK(feasible);
      CALL( SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE) );
      CHECK(!feasible); /* The original singleton tests 10*z, the live bound tests z. */
      CALL( SCIPaddSol(scip, sol, &stored) );
      CHECK(!stored);
      CALL( SCIPsetSolVal(scip, sol, z, 0.0) );
      CALL( SCIPaddSol(scip, sol, &stored) );
      CHECK(stored);
      CHECK(SCIPgetNAdoptionChecks(scip) == 1);
   }
   CALL( SCIPfreeSol(scip, &sol) );
   CALL( SCIPfreeTransform(scip) );
   CHECK(SCIPgetNAdoptionChecks(scip) == 0);
   CALL( SCIPpresolve(scip) );
   CHECK(SCIPpresolGetNAddConss(SCIPfindPresol(scip, "logspace")) > 0);
   CALL( SCIPfree(&scip) );
   return 0;
}
