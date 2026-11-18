/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_sum.h"
#include "scip/expr_product.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include <math.h>
#include "include/scip_test.h"

static SCIP* scip;
static int hiddenChecks;

static SCIP_DECL_PRICERREDCOST(noColumns)
{
   *result = SCIP_DIDNOTRUN;
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(promoteFiber)
{
   SCIP_VAR* transformed;
   SCIP_Bool infeasible;
   *result = SCIP_DIDNOTRUN;
   if( nrounds != 0 ) return SCIP_OKAY;
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "y"), &transformed) );
   if( SCIPvarGetType(transformed) == SCIP_VARTYPE_INTEGER ) return SCIP_OKAY;
   SCIP_CALL( SCIPchgVarType(scip, transformed, SCIP_VARTYPE_INTEGER, &infeasible) );
   if( infeasible ) *result = SCIP_CUTOFF;
   else { ++*nchgvartypes; *result = SCIP_SUCCESS; }
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(addFixedOwner)
{
   SCIP_VAR* extra;
   SCIP_Bool infeasible;
   SCIP_Bool fixed;
   *result = SCIP_DIDNOTRUN;
   if( nrounds != 0 ) return SCIP_OKAY;
   SCIP_CALL( SCIPcreateVarBasic(scip, &extra, "later-fixed-owner", 0, 2, 0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, extra) );
   SCIP_CALL( SCIPfixVar(scip, extra, 1, &infeasible, &fixed) );
   cr_assert(!infeasible && fixed);
   cr_assert_eq(SCIPvarGetStatus(extra), SCIP_VARSTATUS_FIXED);
   SCIP_CALL( SCIPreleaseVar(scip, &extra) );
   ++*nfixedvars;
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSCHECK(checkHidden)
{
   ++hiddenChecks;
   *result = SCIPgetSolVal(scip, sol, SCIPfindVar(scip, "x"))
      + SCIPgetSolVal(scip, sol, SCIPfindVar(scip, "y")) > 1.5 ? SCIP_INFEASIBLE : SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSENFOLP(enforceHiddenLp)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSENFOPS(enforceHiddenPs)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSLOCK(lockHidden)
{
   return SCIP_OKAY;
}

static void setup(void)
{
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "finite-fiber-test") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/finitefibers/enabled", TRUE) );
   /* the exact presolvers that are on by default run first and can decide the same small models,
    * so these tests switch them off and test this presolver alone */
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/binaryaliases/enabled", FALSE) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/pottselimination/enabled", FALSE) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/booleanlowreach/enabled", FALSE) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/reflectionrescue/enabled", FALSE) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/gridcounts/enabled", FALSE) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/nuclear/enabled", FALSE) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/integerquadratic/enabled", FALSE) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/integerenergy/enabled", FALSE) );
}

static void teardown(void)
{
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

static void variable(const char* name, double lo, double hi, double objective, SCIP_VARTYPE type)
{
   SCIP_VAR* var;
   SCIP_CALL( SCIPcreateVarBasic(scip, &var, name, lo, hi, objective, type) );
   SCIP_CALL( SCIPaddVar(scip, var) );
   SCIP_CALL( SCIPreleaseVar(scip, &var) );
}

static void constraint(const char* text)
{
   SCIP_CONS* cons;
   SCIP_Bool success;
   SCIP_CALL( SCIPparseCons(scip, &cons, text, TRUE, TRUE, TRUE, TRUE, TRUE,
      FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success, "constraint parse failed: %s", text);
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
}

static int fixings(void)
{
   return SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "finitefibers"));
}

TestSuite(finitefibers, .init = setup, .fini = teardown);

Test(finitefibers, triangular_continuous_fiber)
{
   variable("x", 0, 10, 0, SCIP_VARTYPE_INTEGER);
   variable("z", 0, 10, 0, SCIP_VARTYPE_INTEGER);
   variable("y", -SCIPinfinity(scip), SCIPinfinity(scip), 0, SCIP_VARTYPE_CONTINUOUS);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[linear] <definition>: <y> -2<x> -<z> == 0;");
   constraint("[nonlinear] <objective>: (<x>-3)^2+(<y>-7)^2-<t> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 0, 1e-8);
   cr_assert_eq(fixings(), 2);
}

Test(finitefibers, rational_fiber_not_rounded_to_a_fixing)
{
   variable("x", 0, 3, 0, SCIP_VARTYPE_INTEGER);
   variable("y", -SCIPinfinity(scip), SCIPinfinity(scip), 0, SCIP_VARTYPE_CONTINUOUS);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[linear] <definition>: 3<y> -<x> == 0;");
   constraint("[nonlinear] <objective>: (<y>-0.5)^2-<t> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 1.0/36.0, 1e-6);
   cr_assert_eq(fixings(), 1);
}

Test(finitefibers, one_sided_fiber_bound_is_checked)
{
   variable("x", 0, 4, 0, SCIP_VARTYPE_INTEGER);
   variable("y", 5, SCIPinfinity(scip), 0, SCIP_VARTYPE_CONTINUOUS);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[linear] <definition>: <y> -2<x> == 0;");
   constraint("[nonlinear] <objective>: <x>^2-<t> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 9, 1e-8);
   cr_assert_eq(fixings(), 1);
}

Test(finitefibers, infeasible_integer_model_uses_native_solve)
{
   variable("x", 0, 1, 0, SCIP_VARTYPE_INTEGER);
   constraint("[nonlinear] <empty>: (<x>-0.5)^2 <= 0.01;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_INFEASIBLE);
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, maximization_carrier)
{
   SCIP_CALL( SCIPsetObjsense(scip, SCIP_OBJSENSE_MAXIMIZE) );
   variable("x", 0, 5, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: -(<x>-2)^2-<t> >= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 0, 1e-8);
   cr_assert_eq(fixings(), 1);
}

Test(finitefibers, monomial_ratio_image)
{
   variable("a", 1, 4, 0, SCIP_VARTYPE_INTEGER);
   variable("b", 1, 4, 0, SCIP_VARTYPE_INTEGER);
   variable("c", 1, 4, 0, SCIP_VARTYPE_INTEGER);
   variable("d", 1, 4, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: ((<a>*<b>)*(<c>*<d>)^(-1)-0.5)^2-<t> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 0, 1e-8);
   cr_assert_eq(fixings(), 4);
}

Test(finitefibers, unsupported_transcendental_falls_back)
{
   variable("x", 1, 3, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: log(<x>)-<t> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, isolated_binary_decoding)
{
   variable("a0", 0, 1, 0, SCIP_VARTYPE_BINARY);
   variable("a1", 0, 1, 0, SCIP_VARTYPE_BINARY);
   variable("b0", 0, 1, 0, SCIP_VARTYPE_BINARY);
   variable("b1", 0, 1, 0, SCIP_VARTYPE_BINARY);
   variable("a", 1, 3, 0, SCIP_VARTYPE_CONTINUOUS);
   variable("b", 1, 3, 0, SCIP_VARTYPE_CONTINUOUS);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[linear] <decode_a>: <a> -<a0> -2<a1> == 0;");
   constraint("[linear] <decode_b>: <b> -<b0> -2<b1> == 0;");
   constraint("[nonlinear] <objective>: (<a>*<b>-4)^2-<t> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 0, 1e-8);
   cr_assert_eq(fixings(), 4);
}

Test(finitefibers, strong_dual_reductions_can_be_disabled)
{
   SCIP_CALL( SCIPsetBoolParam(scip, "misc/allowstrongdualreds", FALSE) );
   variable("x", 0, 5, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: (<x>-2)^2-<t> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, unresolved_continuous_degree_of_freedom_falls_back)
{
   variable("x", 0, 3, 0, SCIP_VARTYPE_INTEGER);
   variable("y", -1, 1, 0, SCIP_VARTYPE_CONTINUOUS);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: (<x>-2)^2+<y>^2-<t> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, added_transformed_constraint_prevents_source_fixing)
{
   SCIP_VAR* transformed;
   SCIP_CONS* cons;
   SCIP_Real coefficient = 1;
   variable("x", 0, 2, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: <x>^2-<t> <= 0;");
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "x"), &transformed) );
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "later-row", 1, &transformed,
      &coefficient, 1, SCIPinfinity(scip)) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 1, 1e-8);
   cr_assert_eq(fixings(), 0);
}

static int objectiveChanges;
static SCIP_DECL_PRESOLEXEC(changeLiveObjective)
{
   SCIP_VAR* transformed;
   *result = SCIP_DIDNOTRUN;
   if( nrounds != 0 || objectiveChanges != 0 ) return SCIP_OKAY;
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "x"), &transformed) );
   SCIP_CALL( SCIPchgVarObj(scip, transformed, -10) );
   ++objectiveChanges;
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

Test(finitefibers, changed_transformed_objective_prevents_source_fixing)
{
   SCIP_VAR* transformed;
   SCIP_PRESOL* changer;
   variable("x", 0, 2, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: <x>^2-<t> <= 0;");
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   objectiveChanges = 0;
   /* Change the live objective at a legal stage, before finitefibers (priority 9000000). */
   SCIP_CALL( SCIPincludePresolBasic(scip, &changer, "test-live-objective", "change only the live objective",
      10000000, 1, SCIP_PRESOLTIMING_FAST, changeLiveObjective, NULL) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(objectiveChanges, 1);
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "x"), &transformed) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetSolVal(scip, SCIPgetBestSol(scip), transformed), 2, 1e-8);
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, relaxed_transformed_row_prevents_source_fixing)
{
   SCIP_CONS* original;
   SCIP_CONS* transformed;
   variable("x", 0, 2, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[linear] <source-row>: <x> >= 1;");
   constraint("[nonlinear] <objective>: <x>^2-<t> <= 0;");
   original = SCIPfindCons(scip, "source-row");
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip, original, &transformed) );
   SCIP_CALL( SCIPchgLhsLinear(scip, transformed, 0) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 0, 1e-8);
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, deleted_infeasibility_source_is_not_published)
{
   SCIP_CONS* original;
   SCIP_CONS* transformed;
   variable("x", 0, 1, 0, SCIP_VARTYPE_INTEGER);
   constraint("[nonlinear] <source-row>: <x>^2 <= -1;");
   original = SCIPfindCons(scip, "source-row");
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip, original, &transformed) );
   SCIP_CALL( SCIPdelCons(scip, transformed) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, randomized_small_polynomial_rows_match_exhaustive_search)
{
   unsigned int seed = 0x5a271;
   for( int trial = 0; trial < 100; ++trial )
   {
      int coefficients[6];
      for( int k = 0; k < 6; ++k )
      {
         seed = seed * 1664525u + 1013904223u;
         coefficients[k] = (int)((seed >> 16) % 7) - 3;
      }
      int best = trial % 2 ? -1000000 : 1000000;
      SCIP_Bool exists = FALSE;
      char row[SCIP_MAXSTRLEN];
      variable("x", -3, 3, 0, SCIP_VARTYPE_INTEGER);
      variable("y", -3, 3, 0, SCIP_VARTYPE_INTEGER);
      variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
      SCIP_CALL( SCIPsetObjsense(scip, trial % 2 ? SCIP_OBJSENSE_MAXIMIZE : SCIP_OBJSENSE_MINIMIZE) );
      (void)SCIPsnprintf(row, SCIP_MAXSTRLEN,
         "[nonlinear] <row>: (%d)*<x>^2+(%d)*<x>*<y>+(%d)*<y>^2+(%d)*<x>+(%d)*<y> <= %d;",
         coefficients[0], coefficients[1], coefficients[2], coefficients[3], coefficients[4], coefficients[5]);
      constraint(row);
      constraint(trial % 2
         ? "[nonlinear] <objective>: (<x>-1)^2+(<y>+1)^2-<t> >= 0;"
         : "[nonlinear] <objective>: (<x>-1)^2+(<y>+1)^2-<t> <= 0;");
      for( int x = -3; x <= 3; ++x ) for( int y = -3; y <= 3; ++y )
      {
         int lhs = coefficients[0]*x*x + coefficients[1]*x*y + coefficients[2]*y*y
            + coefficients[3]*x + coefficients[4]*y;
         if( lhs <= coefficients[5] )
         {
            int value = (x-1)*(x-1) + (y+1)*(y+1);
            if( !exists || (trial % 2 ? value > best : value < best) ) best = value;
            exists = TRUE;
         }
      }
      SCIP_CALL( SCIPsolve(scip) );
      cr_assert_eq(SCIPgetStatus(scip), exists ? SCIP_STATUS_OPTIMAL : SCIP_STATUS_INFEASIBLE, "trial %d", trial);
      if( exists ) cr_assert_float_eq(SCIPgetPrimalbound(scip), best, 1e-6, "trial %d", trial);
      teardown(); setup();
   }
}

Test(finitefibers, cancelled_denominator_domain_is_not_lost_by_alias_compression)
{
   variable("z", -3, 3, 0, SCIP_VARTYPE_INTEGER);
   variable("y", -3, 3, 0, SCIP_VARTYPE_CONTINUOUS);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[linear] <alias>: <y> -<z> == 0;");
   constraint("[nonlinear] <objective>: <y>^2+0*(<z>^(-1))-<t> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, active_pricing_refuses_finite_source_optimality)
{
   SCIP_PRICER* pricer;
   variable("x", 0, 3, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: (<x>-2)^2-<t> <= 0;");
   SCIP_CALL( SCIPincludePricerBasic(scip, &pricer, "test-pricer", "test active pricing guard", 0,
      TRUE, noColumns, NULL, NULL) );
   SCIP_CALL( SCIPactivatePricer(scip, pricer) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, nested_laurent_exponents_respect_degree_cap)
{
   variable("x", 1, 2, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: ((<x>^(-8))^(-8))-<t> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, native_clique_restriction_prevents_source_fixing)
{
   SCIP_VAR* transformed[2];
   SCIP_Bool infeasible;
   variable("x", 0, 1, 0, SCIP_VARTYPE_BINARY);
   variable("y", 0, 1, 0, SCIP_VARTYPE_BINARY);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: -6*<x>-6*<y>+<x>*<y>-<t> <= 0;");
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "x"), &transformed[0]) );
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "y"), &transformed[1]) );
   SCIP_CALL( SCIPaddClique(scip, transformed, NULL, 2, FALSE, &infeasible, NULL) );
   cr_assert(!infeasible);
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), -6, 1e-8);
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, disabled_transformed_source_row_prevents_fixing)
{
   SCIP_CONS* original;
   SCIP_CONS* transformed;
   variable("x", 0, 2, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[linear] <source-row>: <x> >= 1;");
   constraint("[nonlinear] <objective>: <x>^2-<t> <= 0;");
   original = SCIPfindCons(scip, "source-row");
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip, original, &transformed) );
   SCIP_CALL( SCIPdisableCons(scip, transformed) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, strengthened_continuous_fiber_integrality_prevents_fixing)
{
   SCIP_PRESOL* presol;
   variable("x", 0, 3, 0, SCIP_VARTYPE_INTEGER);
   variable("y", -SCIPinfinity(scip), SCIPinfinity(scip), 0, SCIP_VARTYPE_CONTINUOUS);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[linear] <definition>: 3<y> -<x> == 0;");
   constraint("[nonlinear] <objective>: (<y>-0.5)^2-<t> <= 0;");
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, "test-promote-fiber", "strengthen live integrality",
      10000000, 1, SCIP_PRESOLTIMING_FAST, promoteFiber, NULL) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 0.25, 1e-8);
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, generic_live_expression_edit_prevents_original_infeasibility)
{
   SCIP_CONS* original;
   SCIP_CONS* transformed;
   SCIP_EXPR* expression;
   variable("x", 0, 1, 0, SCIP_VARTYPE_INTEGER);
   constraint("[nonlinear] <source-row>: <x>^2-<x> <= -0.25;");
   original = SCIPfindCons(scip, "source-row");
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip, original, &transformed) );
   expression = SCIPgetExprNonlinear(transformed);
   cr_assert(SCIPisExprSum(scip, expression));
   SCIPsetConstantExprSum(expression, -1);
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, implicit_integer_continuous_source_refuses)
{
   SCIP_Bool infeasible;
   variable("x", 0, 3, 0, SCIP_VARTYPE_INTEGER);
   variable("y", 0, 1, 0, SCIP_VARTYPE_CONTINUOUS);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[linear] <definition>: 3<y> -<x> == 0;");
   constraint("[nonlinear] <objective>: (<y>-0.5)^2-<t> <= 0;");
   SCIP_CALL( SCIPchgVarImplType(scip, SCIPfindVar(scip, "y"), SCIP_IMPLINTTYPE_STRONG, &infeasible) );
   cr_assert(!infeasible);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, unknown_handler_without_constraint_objects_refuses)
{
   SCIP_CONSHDLR* handler;
   SCIP_SOL* sol;
   SCIP_Bool feasible;
   variable("x", 0, 1, 0, SCIP_VARTYPE_BINARY);
   variable("y", 0, 1, 0, SCIP_VARTYPE_BINARY);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: -6*<x>-6*<y>+<x>*<y>-<t> <= 0;");
   SCIP_CALL( SCIPincludeConshdlrBasic(scip, &handler, "hidden-test-feasibility", "test hidden checker",
      1000000, 1000000, 1, FALSE, enforceHiddenLp, enforceHiddenPs, checkHidden, lockHidden, NULL) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPcreateSol(scip, &sol, NULL) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "x"), 1) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "y"), 1) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "t"), -11) );
   hiddenChecks = 0;
   SCIP_CALL( SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible) );
   cr_assert(!feasible);
   cr_assert_gt(hiddenChecks, 0);
   SCIP_CALL( SCIPfreeSol(scip, &sol) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_gt(SCIPpresolGetNCalls(SCIPfindPresol(scip, "finitefibers")), 0);
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, active_countsols_mode_refuses)
{
   variable("x", 0, 3, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: (<x>-2)^2-<t> <= 0;");
   SCIP_CALL( SCIPsetBoolParam(scip, "constraints/countsols/active", TRUE) );
   cr_assert(SCIPallowStrongDualReds(scip));
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, added_fixed_variable_owner_refuses)
{
   SCIP_PRESOL* presol;
   variable("x", 0, 4, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: (<x>-2)^2-<t> <= 0;");
   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, "test-fixed-owner", "add a fixed transformed variable",
      10000000, 1, SCIP_PRESOLTIMING_FAST, addFixedOwner, NULL) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_gt(SCIPpresolGetNCalls(SCIPfindPresol(scip, "finitefibers")), 0);
   cr_assert_eq(fixings(), 0);
}

/* Expression parsing/simplification may remove this zero term too early. */
static SCIP_RETCODE wrapNumericalZero(SCIP* owner, SCIP_CONS* cons, SCIP_Bool invalid)
{
   SCIP_EXPR* variable;
   SCIP_EXPR* affine;
   SCIP_EXPR* wrapper;
   SCIP_EXPR* children[2];
   SCIP_Real coefficients[2] = {1, 0};
   SCIP_Real factor = invalid ? 5e307 : ldexp(1.0, 299);

   /* Keep all stored scalars finite. At x=2 the invalid child overflows only
    * during evaluation, while the control child equals 2^300. */
   SCIP_CALL( SCIPcreateExprVar(owner, &variable, SCIPfindVar(owner, "x"), NULL, NULL) );
   SCIP_CALL( SCIPcreateExprSum(owner, &affine, 1, &variable, &factor, invalid ? 1e308 : 0.0, NULL, NULL) );
   children[0] = SCIPgetExprNonlinear(cons);
   children[1] = affine;
   SCIP_CALL( SCIPcreateExprSum(owner, &wrapper, 2, children, coefficients, 0, NULL, NULL) );
   SCIP_CALL( SCIPchgExprNonlinear(owner, cons, wrapper) );
   SCIP_CALL( SCIPreleaseExpr(owner, &wrapper) );
   SCIP_CALL( SCIPreleaseExpr(owner, &affine) );
   SCIP_CALL( SCIPreleaseExpr(owner, &variable) );
   return SCIP_OKAY;
}

static void isolateNumericalWitness(void)
{
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetSeparating(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/finitefibers/maxrounds", 1) );
   SCIP_CALL( SCIPsetLongintParam(scip, "limits/nodes", 0) );
}

static void numericalWitness(SCIP_Bool expectedfeasible)
{
   SCIP_CONS* original;
   SCIP_SOL* point;
   SCIP_Bool isfeasible;
   variable("x", 0, 4, 1, SCIP_VARTYPE_INTEGER);
   constraint("[nonlinear] <raw-source>: (<x>-2)^2 <= 0;");
   original = SCIPfindCons(scip, "raw-source");
   SCIP_CALL( wrapNumericalZero(scip, original, !expectedfeasible) );
   isolateNumericalWitness();
   SCIP_CALL( SCIPpresolve(scip) );

   SCIP_CALL( SCIPcreateOrigSol(scip, &point, NULL) );
   SCIP_CALL( SCIPsetSolVal(scip, point, SCIPfindVar(scip, "x"), 2) );
   SCIP_CALL( SCIPevalExpr(scip, SCIPgetExprNonlinear(original), point, 0) );
   cr_assert_eq(SCIPexprGetEvalValue(SCIPgetExprNonlinear(original)) != SCIP_INVALID, expectedfeasible);
   SCIP_CALL( SCIPcheckSolOrig(scip, point, &isfeasible, FALSE, TRUE) );
   cr_assert_eq(isfeasible, expectedfeasible);
   SCIP_CALL( SCIPfreeSol(scip, &point) );
   cr_assert_gt(SCIPpresolGetNCalls(SCIPfindPresol(scip, "finitefibers")), 0);
   cr_assert_eq(fixings(), expectedfeasible ? 1 : 0);
}

Test(finitefibers, cancelled_invalid_original_witness_refuses)
{
   numericalWitness(FALSE);
}

Test(finitefibers, cancelled_finite_original_witness_still_activates)
{
   numericalWitness(TRUE);
}

static void assertCoreValue(const char* name, SCIP_Real value)
{
   SCIP_VAR* transformed;
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, name), &transformed) );
   cr_assert_float_eq(SCIPvarGetLbGlobal(transformed), value, 0);
   cr_assert_float_eq(SCIPvarGetUbGlobal(transformed), value, 0);
}

Test(finitefibers, wide_quadratic_coordinate_avoids_outer_cap_refusal)
{
   variable("x", 0, 2, 0, SCIP_VARTYPE_INTEGER);
   variable("y", 0, 10000, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: (<x>-1)^2+(<y>-5000)^2-<t> <= 0;");
   isolateNumericalWitness();
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(fixings(), 2);
   assertCoreValue("x", 1);
   assertCoreValue("y", 5000);
}

Test(finitefibers, wide_quadratic_maximization_keeps_exact_integer_vertex)
{
   SCIP_CALL( SCIPsetObjsense(scip, SCIP_OBJSENSE_MAXIMIZE) );
   variable("x", 0, 2, 0, SCIP_VARTYPE_INTEGER);
   variable("y", -5000, 5000, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: -(<x>-1)^2-(<y>+123.25)^2-<t> >= 0;");
   isolateNumericalWitness();
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(fixings(), 2);
   assertCoreValue("x", 1);
   assertCoreValue("y", -123);
}

Test(finitefibers, tighter_live_domain_refuses_unattainable_source_optimum)
{
   SCIP_VAR* transformed;
   variable("x", 0, 4, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: (<x>-2)^2-<t> <= 0;");
   isolateNumericalWitness();
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "x"), &transformed) );
   SCIP_CALL( SCIPchgVarLbGlobal(scip, transformed, 3) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_gt(SCIPpresolGetNCalls(SCIPfindPresol(scip, "finitefibers")), 0);
   cr_assert_eq(fixings(), 0);
}

static SCIP_DECL_PRESOLEXEC(scaleLiveObjective)
{
   SCIP_VAR* transformed;
   *result = SCIP_DIDNOTRUN;
   if( nrounds != 0 ) return SCIP_OKAY;
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "t"), &transformed) );
   SCIP_CALL( SCIPchgVarObj(scip, transformed, 3) );
   SCIP_CALL( SCIPaddObjoffset(scip, 7) );
   cr_assert_eq(SCIPvarGetObj(transformed), 3);
   cr_assert_eq(SCIPgetTransObjoffset(scip), 7);
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

Test(finitefibers, inconsistent_objective_transport_prevents_completion)
{
   SCIP_PRESOL* scaler;
   variable("x", 0, 4, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: (<x>-2)^2+5-<t> <= 0;");
   isolateNumericalWitness();
   SCIP_CALL( SCIPincludePresolBasic(scip, &scaler, "test-scale-objective", "scale and offset live objective",
      10000000, 1, SCIP_PRESOLTIMING_FAST, scaleLiveObjective, NULL) );
   SCIP_CALL( SCIPpresolve(scip) );
   /* The arbitrary live change preserves the minimizer, but no longer maps
    * the original certificate value to SCIP's reported objective units. */
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, native_copy_registers_plugin_and_refuses_positive_depth)
{
   SCIP* copy;
   SCIP_Bool valid;
   SCIP_Bool enabled;
   variable("x", 0, 4, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <objective>: (<x>-2)^2-<t> <= 0;");
   isolateNumericalWitness();
   SCIP_CALL( SCIPcreate(&copy) );
   SCIP_CALL( SCIPcopy(scip, copy, NULL, NULL, "copy", TRUE, FALSE, FALSE, FALSE, &valid) );
   cr_assert(valid);
   cr_assert_eq(SCIPgetSubscipDepth(copy), 1);
   cr_assert_not_null(SCIPfindPresol(copy, "finitefibers"));
   SCIP_CALL( SCIPgetBoolParam(copy, "presolving/finitefibers/enabled", &enabled) );
   cr_assert(enabled);
   SCIP_CALL( SCIPpresolve(copy) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(copy, "finitefibers")), 0);
   SCIP_CALL( SCIPfree(&copy) );
}

/* Stored decimal data: 0.1*3 exceeds 0.3 by 2.8e-17, so an exact test would exclude
 * x = 3, which SCIP accepts. Such a point inside SCIP's tolerance makes the presolver
 * refuse, and the ordinary solve gives SCIP's answer. */
static void decimalModel(const char* row, const char* objective)
{
   variable("x", 0, 5, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint(row);
   constraint(objective);
}

Test(finitefibers, decimal_row_inside_the_tolerance_refuses)
{
   decimalModel("[linear] <row>: 0.1<x> <= 0.3;", "[nonlinear] <objective>: (<x>-2.625)^2-<t> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 0.140625, 1e-8);
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, decimal_equality_inside_the_tolerance_is_not_infeasible)
{
   decimalModel("[linear] <row>: 0.1<x> == 0.3;", "[nonlinear] <objective>: <x>^2-<t> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 9, 1e-8);
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, rows_clearly_violated_still_decide)
{
   /* x = 3 misses 0.25x <= 0.5 by 0.25, far beyond the tolerance. */
   decimalModel("[linear] <row>: 0.25<x> <= 0.5;", "[nonlinear] <objective>: (<x>-2.625)^2-<t> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 0.390625, 1e-8);
   cr_assert_eq(fixings(), 1);
}

Test(finitefibers, relative_maximum_row_checks_refuse)
{
   SCIP_CALL( SCIPsetBoolParam(scip, "constraints/linear/checkrelmaxabs", TRUE) );
   decimalModel("[linear] <row>: 0.25<x> <= 0.5;", "[nonlinear] <objective>: (<x>-2.625)^2-<t> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(fixings(), 0);
}

/* y1 == 0.1x+0.2x-0.3x is 2.8e-17 at x = 1, which two equalities amplify to 2.8e-3 in y3. */
static void chainedModel(double lower, const char* objective)
{
   variable("x", 0, 1, 0, SCIP_VARTYPE_INTEGER);
   variable("y1", lower, 1, 0, SCIP_VARTYPE_CONTINUOUS);
   variable("y2", lower, 1, 0, SCIP_VARTYPE_CONTINUOUS);
   variable("y3", lower, 1, 0, SCIP_VARTYPE_CONTINUOUS);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[linear] <first>: <y1> -0.1<x> -0.2<x> +0.3<x> == 0;");
   constraint("[linear] <second>: <y2> -1e7<y1> == 0;");
   constraint("[linear] <third>: <y3> -1e7<y2> == 0;");
   constraint(objective);
}

Test(finitefibers, noise_amplified_through_completed_columns_refuses)
{
   chainedModel(-1, "[nonlinear] <objective>: (<x>-5)^2-<t> <= 0;");
   constraint("[linear] <read>: <y3> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 16, 1e-6);
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, rounding_that_can_change_the_winner_refuses)
{
   chainedModel(0, "[nonlinear] <objective>: (<x>-5)^2+1e4*<y3>-<t> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 16, 1e-3);
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, completed_column_with_a_clear_lead_still_acts)
{
   variable("x", 0, 3, 0, SCIP_VARTYPE_INTEGER);
   variable("y", 0, 4, 0, SCIP_VARTYPE_CONTINUOUS);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   /* y = x^2 is exact; x = 3 gives y = 9, clearly outside y <= 4. */
   constraint("[nonlinear] <definition>: <y>-<x>^2 == 0;");
   constraint("[nonlinear] <objective>: <y>-2*<x>-<t> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), -1, 1e-8);
   cr_assert_eq(fixings(), 1);
}

Test(finitefibers, rounding_that_can_close_the_lead_refuses)
{
   /* The winner x = 0 has no reach, so only the lead test can refuse: at x = 1 rounding
    * in y3 can move 1e4*x*y3 by far more than the lead of 43.8 over 25. */
   chainedModel(0, "[nonlinear] <objective>: (<x>-5)^2+1e4*<x>*<y3>-<t> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 16, 1e-3);
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, coefficient_vanishing_at_an_integer_keeps_its_column)
{
   /* At x = 0 the row reads 0 == 0.5, but SCIP accepts x = 5e-7 with y = 1e6. */
   variable("x", 0, 1, 0, SCIP_VARTYPE_INTEGER);
   variable("y", 0, 1e6, 0, SCIP_VARTYPE_CONTINUOUS);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <product>: <x>*<y> == 0.5;");
   constraint("[nonlinear] <objective>: <x>^2-<t> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, decoded_bound_just_below_an_integer_refuses)
{
   /* y <= 2.9999999999 excludes y = 3 from the exact image, but SCIP accepts it. */
   variable("x", 0, 5, 0, SCIP_VARTYPE_INTEGER);
   variable("y", 0, 2.9999999999, 0, SCIP_VARTYPE_CONTINUOUS);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[linear] <alias>: <y> -<x> == 0;");
   constraint("[nonlinear] <objective>: (<y>-3.4)^2-<t> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 0.16, 1e-6);
   cr_assert_eq(fixings(), 0);
}

/* Retain the raw operation graph: flattening the cancelling terms hides the bug. */
static SCIP_EXPR* cancellationProduct(SCIP_EXPR* a, SCIP_EXPR* b)
{
   SCIP_EXPR* children[2] = {a, b};
   SCIP_EXPR* expr;
   SCIP_CALL( SCIPcreateExprProduct(scip, &expr, 2, children, 1, NULL, NULL) );
   return expr;
}

Test(finitefibers, stored_native_cancellation_incumbent_prevents_fixing)
{
   SCIP_EXPR* x[5];
   SCIP_EXPR* terms[7];
   SCIP_EXPR* ma;
   SCIP_EXPR* root;
   SCIP_CONS* cons;
   SCIP_SOL* sol;
   SCIP_Bool feasible;
   SCIP_Bool stored;
   SCIP_Real large = 2503188426256800.;
   SCIP_Real coefficients[7] = {1, 1, -1, 2, 2, 1, -1};
   SCIP_Real values[5] = {.9999996760208679, 0, .9999998259428278, 0, .50001};
   const char* names[5] = {"a", "b", "c", "d", "z"};
   values[1] = 1 - values[0];
   values[3] = 1 - values[2];
   for( int i = 0; i < 5; ++i )
   {
      variable(names[i], i == 4 ? -SCIPinfinity(scip) : 0, i == 4 ? SCIPinfinity(scip) : 1,
         i == 4 ? 1 : 0, i == 4 ? SCIP_VARTYPE_CONTINUOUS : SCIP_VARTYPE_BINARY);
      SCIP_CALL( SCIPcreateExprVar(scip, &x[i], SCIPfindVar(scip, names[i]), NULL, NULL) );
   }
   constraint("[linear] <ab>: <a>+<b> == 1;");
   constraint("[linear] <cd>: <c>+<d> == 1;");
   constraint("[linear] <ac>: <a>+<c> <= 2;");
   constraint("[linear] <bd>: <b>+<d> <= 2;");
   SCIP_CALL( SCIPcreateExprSum(scip, &ma, 1, &x[0], &large, 0, NULL, NULL) );
   terms[0] = cancellationProduct(ma, x[2]);
   terms[1] = cancellationProduct(x[0], x[2]);
   SCIP_CALL( SCIPcreateExprSum(scip, &terms[2], 1, &terms[1], &large, 0, NULL, NULL) );
   terms[3] = cancellationProduct(x[0], x[3]);
   terms[4] = cancellationProduct(x[1], x[2]);
   terms[5] = cancellationProduct(x[1], x[3]);
   terms[6] = x[4];
   SCIP_CALL( SCIPcreateExprSum(scip, &root, 7, terms, coefficients, 0, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, "cost", root, -SCIPinfinity(scip), 0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPreleaseExpr(scip, &root) );
   for( int i = 0; i < 6; ++i )
      SCIP_CALL( SCIPreleaseExpr(scip, &terms[i]) );
   SCIP_CALL( SCIPreleaseExpr(scip, &ma) );
   for( int i = 0; i < 5; ++i ) SCIP_CALL( SCIPreleaseExpr(scip, &x[i]) );

   SCIP_CALL( SCIPcreateOrigSol(scip, &sol, NULL) );
   for( int i = 0; i < 5; ++i )
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, names[i]), values[i]) );
   SCIP_CALL( SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE) );
   cr_assert(feasible);
   SCIP_CALL( SCIPaddSolFree(scip, &sol, &stored) );
   cr_assert(stored);
   /* A strictly better native-accepted point is checked, but never stored. */
   SCIP_CALL( SCIPcreateOrigSol(scip, &sol, NULL) );
   for( int i = 0; i < 5; ++i )
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, names[i]), i == 4 ? .500001 : values[i]) );
   SCIP_CALL( SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE) );
   cr_assert(feasible);
   SCIP_CALL( SCIPsetLongintParam(scip, "limits/nodes", 0) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_gt(SCIPpresolGetNCalls(SCIPfindPresol(scip, "finitefibers")), 0);
   cr_assert_eq(fixings(), 0);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_NODELIMIT);
   SCIP_CALL( SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE) );
   cr_assert(feasible);
   SCIP_CALL( SCIPfreeSol(scip, &sol) );
}

static void incumbentUlp(SCIP_Bool maximize)
{
   SCIP_SOL* sol;
   SCIP_Bool feasible;
   SCIP_Bool stored;
   SCIP_CALL( SCIPsetObjsense(scip, maximize ? SCIP_OBJSENSE_MAXIMIZE : SCIP_OBJSENSE_MINIMIZE) );
   SCIP_CALL( SCIPaddOrigObjoffset(scip, 7.5) );
   variable("x", 0, 1, 0, SCIP_VARTYPE_BINARY);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), maximize ? -1 : 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <cost>: 100000000+0.0000005*<x>^2-<t> <= 0;");
   isolateNumericalWitness();
   SCIP_CALL( SCIPcreateOrigSol(scip, &sol, NULL) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "x"), 1) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "t"), nextafter(1e8, -INFINITY)) );
   SCIP_CALL( SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE) );
   cr_assert(feasible);
   /* This incumbent is above m - feastol but strictly below m - epsilon. */
   cr_assert_gt(1e8 - nextafter(1e8, -INFINITY), SCIPepsilon(scip));
   cr_assert_lt(1e8 - nextafter(1e8, -INFINITY), SCIPfeastol(scip));
   SCIP_CALL( SCIPaddSolFree(scip, &sol, &stored) );
   cr_assert(stored);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_gt(SCIPpresolGetNCalls(SCIPfindPresol(scip, "finitefibers")), 0);
   cr_assert_eq(fixings(), 0);
}

Test(finitefibers, incumbent_guard_has_no_ulp_allowance)
{
   incumbentUlp(FALSE);
}

Test(finitefibers, maximization_incumbent_guard_with_original_offset)
{
   incumbentUlp(TRUE);
}

/* With epsilon 1e-12, min t s.t. 5y = 1, y + 5e-7 x^2 <= t has the optimum m = 1/5 at x = 0. Its binary64
 * witness t = 0.2 lies above m. SCIP accepts x = 1, y = 0.2, t = 0.199999999999 (row violation about 5e-7),
 * which is within epsilon below m, so the incumbent guard passes it, and more than epsilon below the
 * witness, so SCIP keeps it as best. Fixing x = 0 would cut off SCIP's best solution. */
static int fixingsWithBandIncumbent(SCIP_Bool incumbent)
{
   SCIP_SOL* sol;
   SCIP_Bool stored;
   SCIP_CALL( SCIPsetRealParam(scip, "numerics/epsilon", 1e-12) );
   variable("x", 0, 1, 0, SCIP_VARTYPE_BINARY);
   variable("y", -SCIPinfinity(scip), SCIPinfinity(scip), 0, SCIP_VARTYPE_CONTINUOUS);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[linear] <lift>: 5<y> == 1;");
   constraint("[nonlinear] <cost>: <y>+0.0000005*<x>^2-<t> <= 0;");
   isolateNumericalWitness();
   if( incumbent )
   {
      SCIP_CALL( SCIPcreateOrigSol(scip, &sol, NULL) );
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "x"), 1) );
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "y"), 0.2) );
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "t"), 0.199999999999) );
      SCIP_CALL( SCIPaddSolFree(scip, &sol, &stored) );
      cr_assert(stored);
   }
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_gt(SCIPpresolGetNCalls(SCIPfindPresol(scip, "finitefibers")), 0);
   if( incumbent )
      cr_assert_eq(SCIPgetSolVal(scip, SCIPgetBestSol(scip), SCIPfindVar(scip, "x")), 1.0);
   return fixings();
}

Test(finitefibers, witness_behind_band_incumbent_refuses)
{
   cr_assert_eq(fixingsWithBandIncumbent(TRUE), 0);
}

Test(finitefibers, witness_without_band_incumbent_completes)
{
   cr_assert_eq(fixingsWithBandIncumbent(FALSE), 1);
}

/* Storing during presolve retransforms the witness copy and adds 0.1, 0.3 and 0.35 to the offset 3e7 one at a
 * time: the stored objective exceeds the exact optimum by 3.7e-9, more than epsilon. */
Test(finitefibers, stored_witness_objective_rounding_refuses)
{
   SCIP_CALL( SCIPaddOrigObjoffset(scip, 30000000) );
   variable("x", 0, 1, 0.1, SCIP_VARTYPE_BINARY);
   variable("y", 0, 1, 0.3, SCIP_VARTYPE_BINARY);
   variable("z", 0, 1, 0.35, SCIP_VARTYPE_BINARY);
   constraint("[linear] <cx>: <x> >= 1;");
   constraint("[linear] <cy>: <y> >= 1;");
   constraint("[nonlinear] <cz>: <z>^2 >= 1;");
   SCIP_CALL( SCIPsetBoolParam(scip, "misc/scaleobj", FALSE) );
   isolateNumericalWitness();
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_gt(SCIPpresolGetNCalls(SCIPfindPresol(scip, "finitefibers")), 0);
   cr_assert_eq(fixings(), 0);
}

/* After the publication, a root callback offers x = 0, t = -5e-7, which SCIP accepts (row violated by
 * 5e-7). The solve must end on the stored witness, so no node is processed and the point is never offered. */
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
   SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "t"), -5e-7) );
   SCIP_CALL( SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored) );
   return SCIP_OKAY;
}
static void solveWithLaterPoint(void)
{
   SCIP_EVENTHDLR* hdlr;
   lateroffered = FALSE;
   SCIP_CALL( SCIPincludeEventhdlrBasic(scip, &hdlr, "later", "offers a later root point", offerLaterPoint, NULL) );
   SCIP_CALL( SCIPsetEventhdlrInitsol(scip, hdlr, catchFocus) );
   SCIP_CALL( SCIPsetEventhdlrExitsol(scip, hdlr, dropFocus) );
   SCIP_CALL( SCIPsetLongintParam(scip, "limits/nodes", 1) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_not(lateroffered);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), 0.0);
}
Test(finitefibers, solve_ends_on_witness)
{
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/integerquadratic/enabled", FALSE) );
   variable("x", 0, 2, 0, SCIP_VARTYPE_INTEGER);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <cost>: <x>^2-<t> <= 0;");
   solveWithLaterPoint();
   cr_assert_eq(fixings(), 1);
}

Test(finitefibers, permissive_absolute_gap_does_not_enlarge_witness_epsilon)
{
   SCIP_SOL* witness;
   SCIP_Bool feasible;
   variable("x", 0, 1, 0, SCIP_VARTYPE_BINARY);
   variable("y", -SCIPinfinity(scip), SCIPinfinity(scip), 0, SCIP_VARTYPE_CONTINUOUS);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[linear] <lift>: 3<y> == 2;");
   constraint("[nonlinear] <cost>: 100000000+<y>+<x>^2-<t> <= 0;");
   /* The native witness rounds 1e8 + 2/3 upward by more than epsilon. */
   SCIP_CALL( SCIPcreateOrigSol(scip, &witness, NULL) );
   SCIP_CALL( SCIPsetSolVal(scip, witness, SCIPfindVar(scip, "x"), 0) );
   SCIP_CALL( SCIPsetSolVal(scip, witness, SCIPfindVar(scip, "y"), 2.0/3.0) );
   SCIP_CALL( SCIPsetSolVal(scip, witness, SCIPfindVar(scip, "t"), 1e8 + 2.0/3.0) );
   SCIP_CALL( SCIPcheckSolOrig(scip, witness, &feasible, FALSE, TRUE) );
   cr_assert(feasible);
   cr_assert_gt((SCIPgetSolOrigObj(scip, witness) - 1e8) - 2.0/3.0, SCIPepsilon(scip));
   SCIP_CALL( SCIPfreeSol(scip, &witness) );
   isolateNumericalWitness();
   SCIP_CALL( SCIPsetRealParam(scip, "limits/absgap", 1) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_gt(SCIPpresolGetNCalls(SCIPfindPresol(scip, "finitefibers")), 0);
   cr_assert_eq(fixings(), 0);
}

static void completeWithOriginalOffset(SCIP_Bool maximize)
{
   const SCIP_Real expected = 7.5 + (maximize ? -1e8 : 1e8);
   SCIP_CALL( SCIPsetObjsense(scip, maximize ? SCIP_OBJSENSE_MAXIMIZE : SCIP_OBJSENSE_MINIMIZE) );
   SCIP_CALL( SCIPaddOrigObjoffset(scip, 7.5) );
   variable("x", 0, 1, 0, SCIP_VARTYPE_BINARY);
   variable("t", -SCIPinfinity(scip), SCIPinfinity(scip), maximize ? -1 : 1, SCIP_VARTYPE_CONTINUOUS);
   constraint("[nonlinear] <cost>: 100000000+0.0000005*<x>^2-<t> <= 0;");
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(fixings(), 1);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), expected);
   cr_assert_eq(SCIPgetDualbound(scip), expected);
}

Test(finitefibers, minimization_completes_with_original_offset)
{
   completeWithOriginalOffset(FALSE);
}

Test(finitefibers, maximization_completes_with_original_offset)
{
   completeWithOriginalOffset(TRUE);
}

Test(finitefibers, native_accepted_but_exactly_infeasible)
{
   SCIP_EXPR* x[5];
   SCIP_EXPR* terms[7];
   SCIP_EXPR* ma;
   SCIP_EXPR* root;
   SCIP_CONS* cons;
   SCIP_SOL* sol;
   SCIP_Bool feasible;
   SCIP_Real large = 2503188426256800.;
   SCIP_Real coefficients[7] = {1, 1, -1, 2, 2, 1, -1};
   SCIP_Real values[5] = {.9999996760208679, 0, .9999998259428278, 0, .75};
   const char* names[5] = {"a", "b", "c", "d", "z"};
   values[1] = 1 - values[0];
   values[3] = 1 - values[2];
   for( int i = 0; i < 5; ++i )
   {
      variable(names[i], i == 4 ? .75 : 0, i == 4 ? .75 : 1,
         i == 0 ? 1 : 0, i == 4 ? SCIP_VARTYPE_CONTINUOUS : SCIP_VARTYPE_BINARY);
      SCIP_CALL( SCIPcreateExprVar(scip, &x[i], SCIPfindVar(scip, names[i]), NULL, NULL) );
   }
   constraint("[linear] <ab>: <a>+<b> == 1;");
   constraint("[linear] <cd>: <c>+<d> == 1;");
   constraint("[linear] <ac>: <a>+<c> <= 2;");
   constraint("[linear] <bd>: <b>+<d> <= 2;");
   SCIP_CALL( SCIPcreateExprSum(scip, &ma, 1, &x[0], &large, 0, NULL, NULL) );
   terms[0] = cancellationProduct(ma, x[2]);
   terms[1] = cancellationProduct(x[0], x[2]);
   SCIP_CALL( SCIPcreateExprSum(scip, &terms[2], 1, &terms[1], &large, 0, NULL, NULL) );
   terms[3] = cancellationProduct(x[0], x[3]);
   terms[4] = cancellationProduct(x[1], x[2]);
   terms[5] = cancellationProduct(x[1], x[3]);
   terms[6] = x[4];
   SCIP_CALL( SCIPcreateExprSum(scip, &root, 7, terms, coefficients, 0, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, "cost", root, -SCIPinfinity(scip), 0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPreleaseExpr(scip, &root) );
   for( int i = 0; i < 6; ++i )
      SCIP_CALL( SCIPreleaseExpr(scip, &terms[i]) );
   SCIP_CALL( SCIPreleaseExpr(scip, &ma) );
   for( int i = 0; i < 5; ++i ) SCIP_CALL( SCIPreleaseExpr(scip, &x[i]) );

   SCIP_CALL( SCIPcreateOrigSol(scip, &sol, NULL) );
   for( int i = 0; i < 5; ++i )
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, names[i]), values[i]) );
   SCIP_CALL( SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE) );
   cr_assert(feasible);
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible) );
   cr_assert(feasible);
   isolateNumericalWitness();
   SCIP_CALL( SCIPsetLongintParam(scip, "limits/nodes", 0) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPsolve(scip) );
   SCIP_CALL( SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE) );
   cr_assert(feasible);
   SCIP_CALL( SCIPfreeSol(scip, &sol) );
   cr_assert_gt(SCIPpresolGetNCalls(SCIPfindPresol(scip, "finitefibers")), 0);
   cr_assert_eq(fixings(), 0);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_NODELIMIT);
}
