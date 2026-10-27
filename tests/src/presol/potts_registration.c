/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

/** Exercise default registration with the optional PaPILO route disabled.
 * Other native tests cover mathematical recognition and actual optimization.
 */
#include "scip/scip.h"

/* config.h has already been included. Build this default-plugin registry with
 * the PaPILO macro absent, even when the surrounding library enables PaPILO.
 */
#undef SCIP_WITH_PAPILO
/* CONOPT registration is private to libscip. This test only checks presolver
 * registration; use its ordinary no-CONOPT stub in the embedded registry. */
#define SCIPincludeNlpSolverConopt SCIPincludeNlpSolverConoptForRegistrationTest
#include "scip/nlpi_conopt_dummy.c"
#define SCIPincludeDefaultPlugins SCIPincludeDefaultPluginsWithoutPapilo
#include "scip/scipdefplugins.c"
#undef SCIPincludeDefaultPlugins
#undef SCIPincludeNlpSolverConopt

#include "include/scip_test.h"

Test(potts_registration, without_papilo)
{
   SCIP* scip = NULL;
   SCIP_Bool enabled = TRUE;
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPluginsWithoutPapilo(scip) );
   cr_assert_null(SCIPfindPresol(scip, "milp"), "the test must exercise the PaPILO-disabled registry");
   cr_assert_not_null(SCIPfindPresol(scip, "pottselimination"));
   SCIP_CALL( SCIPgetBoolParam(scip, "presolving/pottselimination/enabled", &enabled) );
   cr_assert_not(enabled);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/pottselimination/enabled", TRUE) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0, "SCIP resources must be released");
}

/** A disabled live row remains addressable through the current model. It must
 * not authorize a new carrier floor even when a point satisfies its syntax.
 */
static
void checkLiveRows(int scenario)
{
   SCIP* scip = NULL;
   SCIP_VAR* vars[5] = { NULL, NULL, NULL, NULL, NULL };
   SCIP_VAR* carrier = NULL;
   SCIP_CONS* objective = NULL;
   SCIP_CONS* transformed = NULL;
   SCIP_CONS* cons = NULL;
   SCIP_CONS* extra = NULL;
   SCIP_Bool success = FALSE;
   int i;
   const char* names[] = { "x0", "x1", "x2", "x3", "z" };
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPluginsWithoutPapilo(scip) );
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/pottselimination/maxrounds", 1) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/pottselimination/enabled", TRUE) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "disabled-carrier") );
   for( i = 0; i < 5; ++i )
   {
      SCIP_CALL( SCIPcreateVarBasic(scip, &vars[i], names[i], i < 4 ? 0.0 : -100.0,
         i < 4 ? 1.0 : 100.0, i < 4 ? 0.0 : 1.0,
         i < 4 ? SCIP_VARTYPE_BINARY : SCIP_VARTYPE_CONTINUOUS) );
      SCIP_CALL( SCIPaddVar(scip, vars[i]) );
   }
   SCIP_CALL( SCIPparseCons(scip, &objective,
      "[nonlinear] <objective>: <x0>*<x2> + <x1>*<x3> + <x0> + 1 - <z> == 0;",
      TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip, objective) );
   SCIP_CALL( SCIPparseCons(scip, &cons, "[linear] <group0>: <x0> + <x1> == 1;",
      TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPparseCons(scip, &cons, "[linear] <group1>: <x2> + <x3> == 1;",
      TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   if( scenario == 2 )
   {
      SCIP_CALL( SCIPparseCons(scip, &extra, "[linear] <extra>: <x0> == 1;",
         TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
      cr_assert(success);
      SCIP_CALL( SCIPaddCons(scip, extra) );
   }
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip, objective, &transformed) );
   SCIP_CALL( SCIPgetTransformedVar(scip, vars[4], &carrier) );
   if( scenario == 1 )
   {
      SCIP_CALL( SCIPdisableCons(scip, transformed) );
      cr_assert_not(SCIPconsIsEnabled(transformed));
   }
   else if( scenario == 2 )
   {
      SCIP_CALL( SCIPgetTransformedCons(scip, extra, &transformed) );
      SCIP_CALL( SCIPdelCons(scip, transformed) );
   }
   cr_assert_eq(SCIPgetNConss(scip), 3);
   SCIP_CALL( SCIPpresolve(scip) );
   if( scenario == 0 )
      cr_assert_eq(SCIPvarGetLbGlobal(carrier), 1.0, "positive control must execute exact Potts publication");
   else
      cr_assert_eq(SCIPvarGetLbGlobal(carrier), -100.0,
         "inactive syntax or an original-infeasible point must not authorize publication");
   if( extra != NULL ) SCIP_CALL( SCIPreleaseCons(scip, &extra) );
   SCIP_CALL( SCIPreleaseCons(scip, &objective) );
   for( i = 0; i < 5; ++i ) SCIP_CALL( SCIPreleaseVar(scip, &vars[i]) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

Test(potts_registration, disabled_carrier_row)
{
   checkLiveRows(1);
}

Test(potts_registration, original_row_point_validation)
{
   checkLiveRows(2);
}

Test(potts_registration, live_rows_positive_control)
{
   checkLiveRows(0);
}
