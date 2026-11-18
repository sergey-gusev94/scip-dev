/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */

/**@file pottselimination_publication.c
 * @brief exact-optimum publication guard of the Potts elimination presolver
 *
 * Two groups of two labels; z = 2^24 (a0 + a1 + b0 + b1) - a0 b0 - a1 b1. The exact optimum 2^25 - 1 takes
 * equal labels. SCIP accepts a0 = b0 = 1 - 2^-21, whose assignment rows are violated by 2^-21 < feastol,
 * with z near 2^25 - 17: a point below the exact optimum that tightening the carrier would cut off.
 */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <math.h>
#include "include/scip_test.h"

static SCIP* scip;

static void setup(void)
{
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "potts-publication") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/pottselimination/enabled", TRUE) );
   /* Keep the other exact presolvers out, so that only Potts elimination is tested. */
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/gridcounts/enabled", FALSE) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/booleanlowreach/enabled", FALSE) );
}

static void teardown(void)
{
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

TestSuite(pottspublication, .init = setup, .fini = teardown);

static void constraint(const char* text)
{
   SCIP_CONS* cons;
   SCIP_Bool success;
   SCIP_CALL( SCIPparseCons(scip, &cons, text, TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE,
      &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
}

/* Builds the model, optionally supplies a point with a0 = b0 = label, and returns the presolver's bound changes. */
static int tighteningsWithIncumbent(SCIP_Bool incumbent, SCIP_Real label)
{
   const char* names[] = {"a0", "a1", "b0", "b1"};
   SCIP_VAR* var;
   int i;
   for( i = 0; i < 4; ++i )
   {
      SCIP_CALL( SCIPcreateVarBasic(scip, &var, names[i], 0.0, 1.0, 0.0, SCIP_VARTYPE_BINARY) );
      SCIP_CALL( SCIPaddVar(scip, var) );
      SCIP_CALL( SCIPreleaseVar(scip, &var) );
   }
   SCIP_CALL( SCIPcreateVarBasic(scip, &var, "z", -1e9, 1e9, 1.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, var) );
   SCIP_CALL( SCIPreleaseVar(scip, &var) );
   constraint("[linear] <ga>: <a0> + <a1> == 1;");
   constraint("[linear] <gb>: <b0> + <b1> == 1;");
   constraint("[nonlinear] <obj>: 16777216*<a0> + 16777216*<a1> + 16777216*<b0> + 16777216*<b1>"
      " - <a0>*<b0> - <a1>*<b1> - <z> == 0;");
   if( incumbent )
   {
      SCIP_SOL* sol;
      SCIP_Bool stored;
      SCIP_CALL( SCIPcreateSol(scip, &sol, NULL) );
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "a0"), label) );
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "b0"), label) );
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "z"), 16777216.0 * 2 * label - label * label) );
      SCIP_CALL( SCIPaddSolFree(scip, &sol, &stored) );
      cr_assert(stored);
   }
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_gt(SCIPpresolGetNCalls(SCIPfindPresol(scip, "pottselimination")), 0);
   return SCIPpresolGetNChgBds(SCIPfindPresol(scip, "pottselimination"));
}

Test(pottspublication, incumbent_below_optimum_refuses)
{
   cr_assert_eq(tighteningsWithIncumbent(TRUE, 1.0 - ldexp(1.0, -21)), 0);
   cr_assert_lt(SCIPgetSolOrigObj(scip, SCIPgetBestSol(scip)), 33554431.0 - 15);
}

/* An optimal point stored before presolve does not block the tightening. */
Test(pottspublication, incumbent_at_optimum_tightens)
{
   cr_assert_eq(tighteningsWithIncumbent(TRUE, 1.0), 1);
}

Test(pottspublication, without_incumbent_tightens)
{
   cr_assert_eq(tighteningsWithIncumbent(FALSE, 0), 1);
}
