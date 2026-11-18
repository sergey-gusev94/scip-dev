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

/* Builds the model with an original objective offset, optionally supplies a point with a0 = b0 = label and
 * z lowered by zshift, and returns the presolver's bound changes. */
static int tighteningsWithShiftedIncumbent(SCIP_Bool incumbent, SCIP_Real label, SCIP_Real zshift, SCIP_Real offset)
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
   SCIP_CALL( SCIPaddOrigObjoffset(scip, offset) );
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
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "z"), 16777216.0 * 2 * label - label * label - zshift) );
      SCIP_CALL( SCIPaddSolFree(scip, &sol, &stored) );
      cr_assert(stored);
   }
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_gt(SCIPpresolGetNCalls(SCIPfindPresol(scip, "pottselimination")), 0);
   return SCIPpresolGetNChgBds(SCIPfindPresol(scip, "pottselimination"));
}

static int tighteningsWithIncumbent(SCIP_Bool incumbent, SCIP_Real label)
{
   return tighteningsWithShiftedIncumbent(incumbent, label, 0.0, 0.0);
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
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
}

Test(pottspublication, without_incumbent_tightens)
{
   cr_assert_eq(tighteningsWithIncumbent(FALSE, 0), 1);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), 33554431.0);
}

/* With offset 2^32 the reported objective rounds to a multiple of 2^-20 and hides an incumbent at the optimal
 * labels with z lowered by 2^-22, which SCIP accepts. Its exact objective is below the optimum by 2.4e-7. */
Test(pottspublication, incumbent_hidden_by_objective_rounding_refuses)
{
   cr_assert_eq(tighteningsWithShiftedIncumbent(TRUE, 1.0, ldexp(1.0, -22), ldexp(1.0, 32)), 0);
   cr_assert_eq(SCIPgetSolOrigObj(scip, SCIPgetBestSol(scip)), ldexp(1.0, 32) + 33554431.0);
}

/* The original row a0 + a1 <= 1 admits a0 = a1 = 0, of objective 2^24 (b0 + b1) - 0 = 2^24, far below the live
 * optimum 2^25 - 1 after an edit makes the live row an equality. The certificate must match the original. */
static SCIP_DECL_PRESOLINITPRE(strengthenRow)
{
   SCIP_CONS* transformed;
   SCIP_CALL( SCIPgetTransformedCons(scip, SCIPfindOrigCons(scip, "ga"), &transformed) );
   SCIP_CALL( SCIPchgLhsLinear(scip, transformed, 1.0) );
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(noExec)
{
   *result = SCIP_DIDNOTRUN;
   return SCIP_OKAY;
}

Test(pottspublication, live_row_stronger_than_original_refuses)
{
   const char* names[] = {"a0", "a1", "b0", "b1"};
   SCIP_PRESOL* presol;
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
   constraint("[linear] <ga>: <a0> + <a1> <= 1;");
   constraint("[linear] <gb>: <b0> + <b1> == 1;");
   constraint("[nonlinear] <obj>: 16777216*<a0> + 16777216*<a1> + 16777216*<b0> + 16777216*<b1>"
      " - <a0>*<b0> - <a1>*<b1> - <z> == 0;");
   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, "strengthen", "edits a live row", 200000000, 1,
      SCIP_PRESOLTIMING_FAST, noExec, NULL) );
   SCIP_CALL( SCIPsetPresolInitpre(scip, presol, strengthenRow) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_gt(SCIPpresolGetNCalls(SCIPfindPresol(scip, "pottselimination")), 0);
   cr_assert_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "pottselimination")), 0);
}

/* min z, a0 + a1 = b0 + b1 = 1, z = a0^2 + a1^2 with continuous a labels has the optimum 1/2. A presolver makes
 * only the transformed a labels binary, where the live optimum is 1. The original types must match. */
static SCIP_DECL_PRESOLEXEC(makeLabelsBinary)
{
   const char* names[] = {"a0", "a1"};
   int i;
   *result = SCIP_DIDNOTFIND;
   for( i = 0; i < 2; ++i )
   {
      SCIP_VAR* transformed;
      SCIP_Bool infeasible;
      SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, names[i]), &transformed) );
      if( SCIPvarGetType(transformed) == SCIP_VARTYPE_BINARY )
         continue;
      SCIP_CALL( SCIPchgVarType(scip, transformed, SCIP_VARTYPE_BINARY, &infeasible) );
      ++*nchgvartypes;
      *result = SCIP_SUCCESS;
   }
   return SCIP_OKAY;
}

Test(pottspublication, live_type_stronger_than_original_refuses)
{
   const char* names[] = {"a0", "a1", "b0", "b1"};
   SCIP_PRESOL* presol;
   SCIP_VAR* var;
   int i;
   for( i = 0; i < 4; ++i )
   {
      SCIP_CALL( SCIPcreateVarBasic(scip, &var, names[i], 0.0, 1.0, 0.0, i < 2 ? SCIP_VARTYPE_CONTINUOUS : SCIP_VARTYPE_BINARY) );
      SCIP_CALL( SCIPaddVar(scip, var) );
      SCIP_CALL( SCIPreleaseVar(scip, &var) );
   }
   SCIP_CALL( SCIPcreateVarBasic(scip, &var, "z", -1e9, 1e9, 1.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, var) );
   SCIP_CALL( SCIPreleaseVar(scip, &var) );
   constraint("[linear] <ga>: <a0> + <a1> == 1;");
   constraint("[linear] <gb>: <b0> + <b1> == 1;");
   constraint("[nonlinear] <obj>: <a0>^2 + <a1>^2 - <z> == 0;");
   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, "binarize", "changes live types", 200000000, 1,
      SCIP_PRESOLTIMING_FAST, makeLabelsBinary, NULL) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_gt(SCIPpresolGetNCalls(SCIPfindPresol(scip, "pottselimination")), 0);
   cr_assert_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "pottselimination")), 0);
}

/* After the publication a root callback offers the optimal labels with z lowered by 5e-7, which SCIP accepts.
 * The solve must end on the stored witness, so no node is processed and the point is never offered. */
static SCIP_Bool lateroffered;
static SCIP_DECL_EVENTINITSOL(catchFocus)
{
   SCIP_CALL( SCIPcatchEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, NULL, NULL) );
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXITSOL(dropFocus)
{
   SCIP_CALL( SCIPdropEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, NULL, -1) );
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXEC(offerLaterPoint)
{
   SCIP_SOL* sol;
   SCIP_Bool stored;
   lateroffered = TRUE;
   SCIP_CALL( SCIPcreateSol(scip, &sol, NULL) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "a0"), 1.0) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "b0"), 1.0) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "z"), 33554431.0 - 5e-7) );
   SCIP_CALL( SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored) );
   return SCIP_OKAY;
}

Test(pottspublication, solve_ends_on_witness)
{
   SCIP_EVENTHDLR* hdlr;
   lateroffered = FALSE;
   SCIP_CALL( SCIPincludeEventhdlrBasic(scip, &hdlr, "later", "offers a later root point", offerLaterPoint, NULL) );
   SCIP_CALL( SCIPsetEventhdlrInitsol(scip, hdlr, catchFocus) );
   SCIP_CALL( SCIPsetEventhdlrExitsol(scip, hdlr, dropFocus) );
   SCIP_CALL( SCIPsetLongintParam(scip, "limits/nodes", 1) );
   cr_assert_eq(tighteningsWithIncumbent(FALSE, 0), 1);
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_not(lateroffered);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), 33554431.0);
}
