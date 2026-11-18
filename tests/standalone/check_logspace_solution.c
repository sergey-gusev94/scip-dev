/* Exercise transformed solutions with omitted auxiliary columns. */
#include <fenv.h>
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

#define CALL(x) do { if( (x) != SCIP_OKAY ) return 1; } while(0)
#define CHECK(x) do { if( !(x) ) { fprintf(stderr, "failed: %s at line %d\n", #x, __LINE__); return 2; } } while(0)
static double physicalValue(SCIP_VAR* var, const char* mode)
{
   const char* name = SCIPvarGetName(var);
   if( mode == NULL || strcmp(mode, "repeated") == 0 || strcmp(mode, "unchecked") == 0 || strcmp(mode, "modifiable") == 0 ) return 2.0;
   if( strcmp(mode, "linear") == 0 ) return strcmp(name, "t") == 0 ? 1000000.5 : 1.0;
   return strcmp(name, "x") == 0 ? 1.5e-6 : strcmp(name, "y") == 0 ? 2e-6 : 1.0;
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
   CALL( SCIPfreeSol(scip, &sol) );
   CALL( SCIPfreeTransform(scip) );
   CALL( SCIPpresolve(scip) );
   CHECK(SCIPpresolGetNAddConss(SCIPfindPresol(scip, "logspace")) > 0);
   CALL( SCIPfree(&scip) );
   return 0;
}
