/* Exercise transformed solutions with omitted auxiliary columns. */
#include <stdio.h>
#include <string.h>
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/pub_presol.h"

#define CALL(x) do { if( (x) != SCIP_OKAY ) return 1; } while(0)
#define CHECK(x) do { if( !(x) ) { fprintf(stderr, "failed: %s at line %d\n", #x, __LINE__); return 2; } } while(0)
static double physicalValue(SCIP_VAR* var, const char* mode)
{
   const char* name = SCIPvarGetName(var);
   if( mode == NULL ) return 2.0;
   if( strcmp(mode, "linear") == 0 ) return strcmp(name, "t") == 0 ? 1000000.5 : 1.0;
   return strcmp(name, "x") == 0 ? 1.5e-6 : strcmp(name, "y") == 0 ? 2e-6 : 1.0;
}
int main(int argc, char** argv)
{
   SCIP* scip = NULL;
   SCIP_SOL* sol = NULL;
   SCIP_Bool feasible = FALSE;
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
   CHECK(SCIPpresolGetNAddConss(SCIPfindPresol(scip, "logspace")) > 0);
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
