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
