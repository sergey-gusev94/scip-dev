/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */

/**@file optimum_publication.c
 * @brief the shared exact-optimum publication guard compares exact objectives, not only SCIP's sums
 */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/optimum_publication.h"
#include <math.h>
#include "include/scip_test.h"

static SCIP* scip;

static void setup(void)
{
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "optimum-publication") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
}

static void teardown(void)
{
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

TestSuite(optimumpublication, .init = setup, .fini = teardown);

/* Objective 2^40 a + c - 2^40 b at a = b = 1, c = -3e-9: exactly -3e-9, below 0 minus epsilon.
 * Summed in variable order, binary64 rounds 2^40 - 3e-9 to 2^40 and reports 0. */
Test(optimumpublication, rounded_incumbent_objective_is_not_trusted)
{
   const char* names[] = {"a", "c", "b"};
   const SCIP_Real objectives[] = {ldexp(1.0, 40), 1.0, -ldexp(1.0, 40)};
   const SCIP_Real values[] = {1.0, -3e-9, 1.0};
   SCIP_VAR* vars[3];
   SCIP_SOL* sol;
   SCIP_Bool stored;
   int i;
   for( i = 0; i < 3; ++i )
   {
      SCIP_CALL( SCIPcreateVarBasic(scip, &vars[i], names[i], -1.0, 1.0, objectives[i], SCIP_VARTYPE_CONTINUOUS) );
      SCIP_CALL( SCIPaddVar(scip, vars[i]) );
   }
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPcreateOrigSol(scip, &sol, NULL) );
   for( i = 0; i < 3; ++i )
      SCIP_CALL( SCIPsetSolVal(scip, sol, vars[i], values[i]) );
   SCIP_CALL( SCIPaddSolFree(scip, &sol, &stored) );
   cr_assert(stored);
   cr_assert_eq(SCIPgetSolOrigObj(scip, SCIPgetBestSol(scip)), 0.0);
   cr_assert_not(SCIPoptimumIncumbentsCompatible(scip, 0.0));
   cr_assert(SCIPoptimumIncumbentsCompatible(scip, -1e-8));
   for( i = 0; i < 3; ++i )
      SCIP_CALL( SCIPreleaseVar(scip, &vars[i]) );
}

/* A stored witness at the optimum 0 of min t. With the objective limit -5e-7 SCIP reports the limit as its
 * primal bound, which no stored point attains, so the guard refuses; without a limit it accepts. */
static SCIP_Bool witnessPublishable(SCIP_Real limit)
{
   SCIP_VAR* t;
   SCIP_SOL* sol;
   SCIP_Bool stored;
   SCIP_Bool allowed;
   SCIP_CALL( SCIPcreateVarBasic(scip, &t, "t", -1.0, 1.0, 1.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, t) );
   if( limit != SCIP_INVALID )
      SCIP_CALL( SCIPsetObjlimit(scip, limit) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPcreateSol(scip, &sol, NULL) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, t, 0.0) );
   SCIP_CALL( SCIPaddSolFree(scip, &sol, &stored) );
   cr_assert(stored);
   cr_assert_eq(SCIPgetSolOrigObj(scip, SCIPgetBestSol(scip)), 0.0);
   allowed = SCIPoptimumPublicationAllowed(scip, 0.0, SCIPgetBestSol(scip), TRUE);
   SCIP_CALL( SCIPreleaseVar(scip, &t) );
   return allowed;
}

Test(optimumpublication, stricter_objective_limit_refuses)
{
   cr_assert_not(witnessPublishable(-5e-7));
}

Test(optimumpublication, witness_upper_bound_accepts)
{
   cr_assert(witnessPublishable(SCIP_INVALID));
}
