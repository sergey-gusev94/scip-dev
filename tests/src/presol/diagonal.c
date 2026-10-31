/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0.
 */

#include "scip/presol_diagonal.c"
#include "include/scip_test.h"

static SCIP* scip;

static void setup(void)
{
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "diagonal-test") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
}

static void teardown(void)
{
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

TestSuite(diagonal, .init = setup, .fini = teardown);

/** builds a free objective carrier and three independent integer coordinates */
static void model(const char* expression, SCIP_Real lower, SCIP_Real upper)
{
   SCIP_VAR* variable;
   SCIP_EXPR* root;
   SCIP_CONS* constraint;
   int j;

   for( j = 0; j < 3; ++j )
   {
      char name[16];
      (void)SCIPsnprintf(name, sizeof(name), "x%d", j);
      SCIP_CALL( SCIPcreateVarBasic(scip, &variable, name, lower, upper, 0.0, SCIP_VARTYPE_INTEGER) );
      SCIP_CALL( SCIPaddVar(scip, variable) );
      SCIP_CALL( SCIPreleaseVar(scip, &variable) );
   }
   SCIP_CALL( SCIPcreateVarBasic(scip, &variable, "t", -SCIPinfinity(scip), SCIPinfinity(scip), 1.0,
      SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, variable) );
   SCIP_CALL( SCIPreleaseVar(scip, &variable) );
   SCIP_CALL( SCIPparseExpr(scip, &root, expression, NULL, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &constraint, "objective", root, -SCIPinfinity(scip), 0.0) );
   SCIP_CALL( SCIPaddCons(scip, constraint) );
   SCIP_CALL( SCIPreleaseCons(scip, &constraint) );
   SCIP_CALL( SCIPreleaseExpr(scip, &root) );
}

static const char* quadratic =
   "(<x0>-2)^2+(<x1>-2)^2+(<x2>-2)^2-(<x0>*<x1>*<x2>)^0.2-<t>";

Test(diagonal, certified_unique_integer_vector)
{
   DIAGONAL_PLAN plan;
   SCIP_Real winner;
   model(quadratic, 1.0, 3.0);
   cr_assert(recognize(scip, &plan));
   cr_assert(uniqueWinner(scip, &plan, &winner));
   cr_assert_eq(winner, 2.0);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/diagonal/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "diagonal")), 3);
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), -pow(8.0, 0.2), 1e-7);
}

Test(diagonal, positive_bounded_common_integer_domain_required)
{
   DIAGONAL_PLAN plan;
   SCIP_Real winner;
   model(quadratic, 1.0, 3.0);
   SCIP_CALL( SCIPchgVarLb(scip, SCIPfindVar(scip, "x0"), 0.0) );
   cr_assert_not(recognize(scip, &plan));
   SCIP_CALL( SCIPchgVarLb(scip, SCIPfindVar(scip, "x0"), 1.25) );
   cr_assert_not(recognize(scip, &plan));
   SCIP_CALL( SCIPchgVarLb(scip, SCIPfindVar(scip, "x1"), 1.25) );
   SCIP_CALL( SCIPchgVarLb(scip, SCIPfindVar(scip, "x2"), 1.25) );
   cr_assert(recognize(scip, &plan));
   cr_assert(uniqueWinner(scip, &plan, &winner));
   cr_assert_eq(winner, 2.0);
}

Test(diagonal, mismatched_coordinate_template_refused)
{
   DIAGONAL_PLAN plan;
   model("(<x0>-2)^2+(<x1>-2)^2+2*(<x2>-2)^2-(<x0>*<x1>*<x2>)^0.2-<t>", 1.0, 3.0);
   cr_assert_not(recognize(scip, &plan));
}

Test(diagonal, positive_aggregate_coefficient_refused)
{
   DIAGONAL_PLAN plan;
   model("(<x0>-2)^2+(<x1>-2)^2+(<x2>-2)^2+(<x0>*<x1>*<x2>)^0.2-<t>", 1.0, 3.0);
   cr_assert_not(recognize(scip, &plan));
}

Test(diagonal, repeated_and_missing_product_factor_refused)
{
   DIAGONAL_PLAN plan;
   model("(<x0>-2)^2+(<x1>-2)^2+(<x2>-2)^2-(<x0>*<x0>*<x1>*<x2>)^0.2-<t>", 1.0, 3.0);
   cr_assert_not(recognize(scip, &plan));
}

Test(diagonal, undefined_univariate_candidate_refused)
{
   DIAGONAL_PLAN plan;
   SCIP_Real winner;
   model("log(<x0>-1)+log(<x1>-1)+log(<x2>-1)-(<x0>*<x1>*<x2>)^0.2-<t>", 1.0, 3.0);
   cr_assert(recognize(scip, &plan));
   cr_assert_not(uniqueWinner(scip, &plan, &winner));
}

Test(diagonal, zero_weight_does_not_erase_an_undefined_domain)
{
   DIAGONAL_PLAN plan;
   SCIP_Real winner;
   model("0*log(<x0>-1)+0*log(<x1>-1)+0*log(<x2>-1)-(<x0>*<x1>*<x2>)^0.2-<t>", 1.0, 3.0);
   cr_assert(!recognize(scip, &plan) || !uniqueWinner(scip, &plan, &winner));
}

Test(diagonal, positive_product_scale_and_negative_source_exponent)
{
   DIAGONAL_PLAN plan;
   SCIP_Real winner;
   model("(<x0>-2)^2+(<x1>-2)^2+(<x2>-2)^2-(2*<x0>*<x1>*<x2>)^(-0.2)-<t>", 1.0, 3.0);
   cr_assert(recognize(scip, &plan));
   cr_assert(uniqueWinner(scip, &plan, &winner));
   cr_assert_eq(winner, 2.0);
}

Test(diagonal, tied_diagonal_does_not_fix_a_vector)
{
   DIAGONAL_PLAN plan;
   SCIP_Real winner;
   model("-(<x0>*<x1>*<x2>)^0-<t>", 1.0, 3.0);
   cr_assert(recognize(scip, &plan));
   cr_assert_not(uniqueWinner(scip, &plan, &winner));
}

Test(diagonal, additional_constraint_and_maximization_refused)
{
   DIAGONAL_PLAN plan;
   SCIP_CONS* constraint;
   model(quadratic, 1.0, 3.0);
   SCIP_CALL( SCIPsetObjsense(scip, SCIP_OBJSENSE_MAXIMIZE) );
   cr_assert_not(recognize(scip, &plan));
   SCIP_CALL( SCIPsetObjsense(scip, SCIP_OBJSENSE_MINIMIZE) );
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &constraint, "extra", 0, NULL, NULL, -1.0, 1.0) );
   SCIP_CALL( SCIPaddCons(scip, constraint) );
   SCIP_CALL( SCIPreleaseCons(scip, &constraint) );
   cr_assert_not(recognize(scip, &plan));
}

static SCIP_Bool mutated;

static SCIP_DECL_PRESOLEXEC(mutateSource)
{
   DIAGONAL_PLAN plan;
   SCIP_CONS* constraint;
   SCIP_VAR* variable;
   SCIP_Real coefficient = 1.0;

   *result = SCIP_DIDNOTRUN;
   if( mutated )
      return SCIP_OKAY;
   cr_assert_eq(SCIPgetStage(scip), SCIP_STAGE_PRESOLVING);
   cr_assert(recognize(scip, &plan));
   variable = plan.vars[0];
   SCIP_CALL( SCIPchgVarObj(scip, variable, 1.0) );
   cr_assert_not(recognize(scip, &plan));
   SCIP_CALL( SCIPchgVarObj(scip, variable, 0.0) );
   cr_assert(recognize(scip, &plan));
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &constraint, "transformed-extra", 1, &plan.vars[0], &coefficient,
      3.0, SCIPinfinity(scip)) );
   SCIP_CALL( SCIPaddCons(scip, constraint) );
   SCIP_CALL( SCIPreleaseCons(scip, &constraint) );
   cr_assert_eq(SCIPgetNOrigConss(scip), 1);
   cr_assert_not(recognize(scip, &plan));
   ++(*naddconss);
   *result = SCIP_SUCCESS;
   mutated = TRUE;
   return SCIP_OKAY;
}

Test(diagonal, transformed_source_edits_are_not_ignored)
{
   SCIP_PRESOL* presolver;
   model(quadratic, 1.0, 3.0);
   mutated = FALSE;
   SCIP_CALL( SCIPincludePresolBasic(scip, &presolver, "mutate-source", "edit the live source before diagonal fixing",
      11000000, 1, SCIP_PRESOLTIMING_FAST, mutateSource, NULL) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/diagonal/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert(mutated);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "diagonal")), 0);
}

Test(diagonal, implied_integrality_is_not_a_declared_integer_domain)
{
   DIAGONAL_PLAN plan;
   SCIP_Bool infeasible;
   SCIP_VAR* variable;
   model(quadratic, 1.0, 3.0);
   variable = SCIPfindVar(scip, "x0");
   SCIP_CALL( SCIPchgVarType(scip, variable, SCIP_VARTYPE_CONTINUOUS, &infeasible) );
   cr_assert_not(infeasible);
   SCIP_CALL( SCIPchgVarImplType(scip, variable, SCIP_IMPLINTTYPE_WEAK, &infeasible) );
   cr_assert_not(infeasible);
   cr_assert_not(recognize(scip, &plan));
}

/** finds a univariate shifted argument in the synthetic source */
static SCIP_EXPR* shiftedArgument(DIAGONAL_PLAN* plan, SCIP_EXPR* expression)
{
   SCIP_EXPR* found;
   uint64_t mask = 0;
   int j;
   if( strcmp(kind(expression), "sum") == 0 && support(plan, expression, 0, &mask)
      && mask != 0 && (mask & (mask-1)) == 0 )
      return expression;
   for( j = 0; j < SCIPexprGetNChildren(expression); ++j )
   {
      found = shiftedArgument(plan, SCIPexprGetChildren(expression)[j]);
      if( found != NULL )
         return found;
   }
   return NULL;
}

Test(diagonal, public_transformed_expression_mutation_is_not_cached)
{
   DIAGONAL_PLAN plan;
   SCIP_EXPR* argument;
   model(quadratic, 1.0, 3.0);
   SCIP_CALL( SCIPtransformProb(scip) );
   cr_assert(recognize(scip, &plan));
   argument = shiftedArgument(&plan, SCIPgetExprNonlinear(SCIPgetConss(scip)[0]));
   cr_assert_not_null(argument);
   /* This generic public setter has no SCIP-stage argument. It changes only
    * one current univariate template, so an original-source snapshot is stale.
    */
   SCIPsetConstantExprSum(argument, SCIPgetConstantExprSum(argument)-2.0);
   cr_assert_not(recognize(scip, &plan));
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/diagonal/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "diagonal")), 0);
}

static int hiddenChecks;

/** a feasibility condition deliberately owned without any constraint objects */
static SCIP_DECL_CONSCHECK(checkHidden)
{
   ++hiddenChecks;
   *result = SCIPgetSolVal(scip, sol, SCIPfindVar(scip, "x0")) < 3.0 ? SCIP_INFEASIBLE : SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_RETCODE enforceHidden(SCIP* solver, SCIP_RESULT* result)
{
   SCIP_VAR* variable;
   SCIP_Bool infeasible;
   SCIP_Bool tightened;
   SCIP_CALL( SCIPgetTransformedVar(solver, SCIPfindVar(solver, "x0"), &variable) );
   SCIP_CALL( SCIPtightenVarLb(solver, variable, 3.0, TRUE, &infeasible, &tightened) );
   *result = infeasible ? SCIP_CUTOFF : (tightened ? SCIP_REDUCEDDOM : SCIP_FEASIBLE);
   return SCIP_OKAY;
}

static SCIP_DECL_CONSENFOLP(enforceHiddenLp)
{
   return enforceHidden(scip, result);
}

static SCIP_DECL_CONSENFOPS(enforceHiddenPs)
{
   return enforceHidden(scip, result);
}

static SCIP_DECL_CONSLOCK(lockHidden)
{
   return SCIP_OKAY;
}

Test(diagonal, unknown_handler_can_reject_the_visible_source_winner_without_rows)
{
   DIAGONAL_PLAN plan;
   SCIP_CONSHDLR* handler;
   SCIP_SOL* solution;
   SCIP_Bool feasible;
   model(quadratic, 1.0, 3.0);
   SCIP_CALL( SCIPincludeConshdlrBasic(scip, &handler, "diagonal-hidden-owner", "hidden coordinate restriction",
      1000000, 1000000, 1, FALSE, enforceHiddenLp, enforceHiddenPs, checkHidden, lockHidden, NULL) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPcreateSol(scip, &solution, NULL) );
   SCIP_CALL( SCIPsetSolVal(scip, solution, SCIPfindVar(scip, "x0"), 2.0) );
   SCIP_CALL( SCIPsetSolVal(scip, solution, SCIPfindVar(scip, "x1"), 2.0) );
   SCIP_CALL( SCIPsetSolVal(scip, solution, SCIPfindVar(scip, "x2"), 2.0) );
   SCIP_CALL( SCIPsetSolVal(scip, solution, SCIPfindVar(scip, "t"), 0.0) );
   hiddenChecks = 0;
   SCIP_CALL( SCIPcheckSol(scip, solution, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible) );
   cr_assert_not(feasible);
   cr_assert_gt(hiddenChecks, 0);
   SCIP_CALL( SCIPsetSolVal(scip, solution, SCIPfindVar(scip, "x0"), 3.0) );
   SCIP_CALL( SCIPcheckSol(scip, solution, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible) );
   cr_assert(feasible);
   SCIP_CALL( SCIPfreeSol(scip, &solution) );
   cr_assert_eq(SCIPgetNConss(scip), 1);
   cr_assert_not(recognize(scip, &plan));
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/diagonal/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "diagonal")), 0);
}

Test(diagonal, active_solution_counting_refuses_even_with_dual_reductions_enabled)
{
   DIAGONAL_PLAN plan;
   model(quadratic, 1.0, 3.0);
   SCIP_CALL( SCIPsetBoolParam(scip, "constraints/countsols/active", TRUE) );
   cr_assert(SCIPallowStrongDualReds(scip));
   cr_assert_not(recognize(scip, &plan));
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/diagonal/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "diagonal")), 0);
}

Test(diagonal, public_clique_metadata_prevents_diagonal_fixing)
{
   DIAGONAL_PLAN plan;
   SCIP_VAR* binaries[2];
   SCIP_Bool infeasible;
   int j;
   model(quadratic, 1.0, 3.0);
   for( j = 0; j < 2; ++j )
   {
      char name[8];
      (void)SCIPsnprintf(name, sizeof(name), "b%d", j);
      SCIP_CALL( SCIPcreateVarBasic(scip, &binaries[j], name, 0.0, 1.0, 0.0, SCIP_VARTYPE_BINARY) );
      SCIP_CALL( SCIPaddVar(scip, binaries[j]) );
      SCIP_CALL( SCIPreleaseVar(scip, &binaries[j]) );
   }
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "b0"), &binaries[0]) );
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "b1"), &binaries[1]) );
   SCIP_CALL( SCIPaddClique(scip, binaries, NULL, 2, FALSE, &infeasible, NULL) );
   cr_assert_not(infeasible);
   cr_assert_gt(SCIPgetNCliques(scip), 0);
   cr_assert_not(recognize(scip, &plan));
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/diagonal/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "diagonal")), 0);
}

Test(diagonal, admitted_binary_domain_is_singleton_and_conflicting_clique_is_infeasible)
{
   DIAGONAL_PLAN plan;
   SCIP_Bool infeasible;
   int j;
   model(quadratic, 1.0, 1.0);
   for( j = 0; j < 3; ++j )
   {
      char name[8];
      (void)SCIPsnprintf(name, sizeof(name), "x%d", j);
      SCIP_CALL( SCIPchgVarType(scip, SCIPfindVar(scip, name), SCIP_VARTYPE_BINARY, &infeasible) );
      cr_assert_not(infeasible);
   }
   SCIP_CALL( SCIPtransformProb(scip) );
   cr_assert(recognize(scip, &plan));
   cr_assert_eq(plan.lower, 1);
   cr_assert_eq(plan.upper, 1);
   /* Every admitted binary is already one. The clique excludes the entire
    * box, so its public API reports infeasibility to its caller immediately.
    */
   SCIP_CALL( SCIPaddClique(scip, plan.vars, NULL, 2, FALSE, &infeasible, NULL) );
   cr_assert(infeasible);
}

static SCIP_Bool addedVbound;

static SCIP_DECL_PRESOLEXEC(addVbound)
{
   DIAGONAL_PLAN plan;
   SCIP_Bool infeasible;
   int changes = 0;
   *result = SCIP_DIDNOTRUN;
   if( addedVbound )
      return SCIP_OKAY;
   cr_assert(recognize(scip, &plan));
   SCIP_CALL( SCIPaddVarVlb(scip, plan.vars[0], plan.vars[1], 2.0, -1.0, &infeasible, &changes) );
   cr_assert_not(infeasible);
   cr_assert_gt(SCIPvarGetNVlbs(plan.vars[0]), 0);
   cr_assert_not(recognize(scip, &plan));
   *nchgbds += changes;
   *result = SCIP_SUCCESS;
   addedVbound = TRUE;
   return SCIP_OKAY;
}

Test(diagonal, public_variable_bound_metadata_prevents_diagonal_fixing)
{
   SCIP_PRESOL* presolver;
   model(quadratic, 1.0, 3.0);
   addedVbound = FALSE;
   SCIP_CALL( SCIPincludePresolBasic(scip, &presolver, "add-variable-bound", "test implicit current restriction",
      11000000, 1, SCIP_PRESOLTIMING_FAST, addVbound, NULL) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/diagonal/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert(addedVbound);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "diagonal")), 0);
}

static SCIP_VAR* extraVariable;
static SCIP_CONS* extraLink;
static SCIP_Bool aggregateExtra;
static SCIP_Bool processedExtra;

/** eliminates a legitimate source equality before the diagonal presolver runs */
static SCIP_DECL_PRESOLEXEC(eliminateExtra)
{
   SCIP_VAR* target;
   SCIP_Bool infeasible;
   DIAGONAL_PLAN plan;
   *result = SCIP_DIDNOTRUN;
   if( processedExtra )
      return SCIP_OKAY;
   SCIP_CALL( SCIPgetTransformedVar(scip, extraVariable, &target) );
   if( aggregateExtra )
   {
      SCIP_VAR* coordinates[2];
      SCIP_Real coefficients[2] = {0.25, 0.25};
      SCIP_CONS* row;
      SCIP_Bool aggregated;
      SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "x0"), &coordinates[0]) );
      SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "x1"), &coordinates[1]) );
      SCIP_CALL( SCIPmultiaggregateVar(scip, target, 2, coordinates, coefficients, 0.0, &infeasible, &aggregated) );
      cr_assert_not(infeasible);
      cr_assert(aggregated);
      SCIP_CALL( SCIPgetTransformedCons(scip, extraLink, &row) );
      SCIP_CALL( SCIPdelCons(scip, row) );
      ++(*naggrvars);
      ++(*ndelconss);
      cr_assert_eq(SCIPvarGetStatus(target), SCIP_VARSTATUS_MULTAGGR);
      cr_assert_eq(SCIPgetNVars(scip), 4);
      cr_assert_eq(SCIPgetNConss(scip), 1);
      cr_assert_eq(SCIPgetNCliques(scip), 0);
      cr_assert_eq(SCIPvarGetNVlbs(coordinates[0])+SCIPvarGetNVubs(coordinates[0]), 0);
      cr_assert_eq(SCIPvarGetNVlbs(coordinates[1])+SCIPvarGetNVubs(coordinates[1]), 0);
      cr_assert_eq(SCIPvarGetLbGlobal(coordinates[0]), 1.0);
      cr_assert_eq(SCIPvarGetUbGlobal(coordinates[0]), 2.0);
      cr_assert_eq(SCIPvarGetLbGlobal(coordinates[1]), 1.0);
      cr_assert_eq(SCIPvarGetUbGlobal(coordinates[1]), 2.0);
      cr_assert_gt(0.25*2.0+0.25*2.0, SCIPvarGetUbGlobal(target));
      cr_assert_not(recognize(scip, &plan));
   }
   else
   {
      SCIP_Bool fixed;
      SCIP_Real winner;
      SCIP_CALL( SCIPfixVar(scip, target, 2.0, &infeasible, &fixed) );
      cr_assert_not(infeasible);
      cr_assert(fixed);
      ++(*nfixedvars);
      cr_assert(recognize(scip, &plan));
      cr_assert(uniqueWinner(scip, &plan, &winner));
      cr_assert_eq(winner, 2.0);
   }
   processedExtra = TRUE;
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

static void installExtra(SCIP_Bool aggregate)
{
   SCIP_PRESOL* presolver;
   SCIP_CONS* row;
   SCIP_VAR* rowvars[3];
   SCIP_Real coefficients[3] = {1.0, -0.25, -0.25};
   model(quadratic, 1.0, 2.0);
   SCIP_CALL( SCIPcreateVarBasic(scip, &extraVariable, "extra", aggregate ? 0.5 : 2.0,
      aggregate ? 0.75 : 3.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, extraVariable) );
   if( aggregate )
   {
      rowvars[0] = extraVariable;
      rowvars[1] = SCIPfindVar(scip, "x0");
      rowvars[2] = SCIPfindVar(scip, "x1");
      SCIP_CALL( SCIPcreateConsBasicLinear(scip, &row, "extra-link", 3, rowvars, coefficients, 0.0, 0.0) );
      SCIP_CALL( SCIPaddCons(scip, row) );
      extraLink = row;
      SCIP_CALL( SCIPreleaseCons(scip, &row) );
   }
   aggregateExtra = aggregate;
   processedExtra = FALSE;
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPincludePresolBasic(scip, &presolver, "eliminate-extra", "test removed-variable domain ownership",
      11000000, 1, SCIP_PRESOLTIMING_FAST, eliminateExtra, NULL) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/diagonal/enabled", TRUE) );
}

Test(diagonal, bounded_multiaggregate_extra_is_not_an_independent_active_box)
{
   installExtra(TRUE);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert(processedExtra);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "diagonal")), 0);
   SCIP_CALL( SCIPreleaseVar(scip, &extraVariable) );
}

Test(diagonal, harmless_constant_fixed_extra_preserves_diagonal_activation)
{
   installExtra(FALSE);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert(processedExtra);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "diagonal")), 3);
   SCIP_CALL( SCIPreleaseVar(scip, &extraVariable) );
}

Test(diagonal, objective_carrier_must_not_have_implied_integrality)
{
   DIAGONAL_PLAN plan;
   SCIP_Bool infeasible;
   /* This integer-valued objective genuinely has an integral optimizing
    * epigraph carrier, but implied-carrier semantics are outside this scope.
    */
   model("(<x0>-2)^2+(<x1>-2)^2+(<x2>-2)^2-(<x0>*<x1>*<x2>)^2-<t>", 1.0, 2.0);
   SCIP_CALL( SCIPchgVarImplType(scip, SCIPfindVar(scip, "t"), SCIP_IMPLINTTYPE_WEAK, &infeasible) );
   cr_assert_not(infeasible);
   cr_assert_not(recognize(scip, &plan));
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/diagonal/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "diagonal")), 0);
}

static SCIP_DECL_PRICERREDCOST(redcost)
{
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

Test(diagonal, active_pricing_and_disabled_dual_reductions_refused)
{
   DIAGONAL_PLAN plan;
   SCIP_PRICER* pricer;
   model(quadratic, 1.0, 3.0);
   SCIP_CALL( SCIPsetBoolParam(scip, "misc/allowstrongdualreds", FALSE) );
   cr_assert_not(recognize(scip, &plan));
   SCIP_CALL( SCIPsetBoolParam(scip, "misc/allowstrongdualreds", TRUE) );
   SCIP_CALL( SCIPincludePricerBasic(scip, &pricer, "diagonal-test-pricer", "test hidden columns", 0, FALSE,
      redcost, NULL, NULL) );
   SCIP_CALL( SCIPactivatePricer(scip, pricer) );
   cr_assert_not(recognize(scip, &plan));
}

Test(diagonal, arithmetic_encloses_reference_values_and_refuses_saturation)
{
   SCIP_INTERVAL third;
   SCIP_INTERVAL logtwo;
   SCIP_INTERVAL result;
   SCIPintervalSet(&third, 1.0);
   SCIPintervalDivScalar(INTERVAL_INFINITY, &third, third, 3.0);
   cr_assert(logSeries(third, &logtwo));
   cr_assert(logtwo.inf <= 0.6931471805599453);
   cr_assert(logtwo.sup >= 0.6931471805599453);
   cr_assert(logPoint(1.0, logtwo, &result));
   cr_assert_eq(result.inf, 0.0);
   cr_assert_eq(result.sup, 0.0);
   cr_assert(logPoint(8.0, logtwo, &result));
   cr_assert(result.inf <= 2.0794415416798357);
   cr_assert(result.sup >= 2.0794415416798357);
   cr_assert(expPoint(1.0, &result));
   cr_assert(result.inf <= 2.718281828459045);
   cr_assert(result.sup >= 2.718281828459045);
   cr_assert(expPoint(-1.0, &result));
   cr_assert(result.inf <= 0.36787944117144233);
   cr_assert(result.sup >= 0.36787944117144233);
   cr_assert_not(logPoint(0.0, logtwo, &result));
   cr_assert_not(expPoint(201.0, &result));
}

/** A copied solver owns fresh plugin data and may use the same theorem at positive copy depth. */
Test(diagonal, native_copy_inherits_option_and_keeps_independent_owners)
{
   SCIP* child;
   SCIP_Bool valid;
   SCIP_Bool enabled;
   DIAGONAL_PLAN plan;
   model(quadratic, 1.0, 3.0);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/diagonal/enabled", TRUE) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPcreate(&child) );
   SCIP_CALL( SCIPcopy(scip, child, NULL, NULL, "diagonal-copy", TRUE, FALSE, FALSE, FALSE, &valid) );
   cr_assert(valid);
   cr_assert_eq(SCIPgetSubscipDepth(child), 1);
   SCIP_CALL( SCIPgetBoolParam(child, "presolving/diagonal/enabled", &enabled) );
   cr_assert(enabled);
   cr_assert_neq(SCIPpresolGetData(SCIPfindPresol(child, "diagonal")),
      SCIPpresolGetData(SCIPfindPresol(scip, "diagonal")));
   cr_assert(recognize(child, &plan));
   SCIP_CALL( SCIPpresolve(child) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(child, "diagonal")), 3);
   SCIP_CALL( SCIPsolve(child) );
   cr_assert_eq(SCIPgetStatus(child), SCIP_STATUS_OPTIMAL);
   SCIP_CALL( SCIPfree(&child) );
   cr_assert(recognize(scip, &plan));
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "diagonal")), 0);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "diagonal")), 3);
}

/** Original and current variables, carrier, row and objective offset retain their ordinary maps. */
Test(diagonal, published_original_point_preserves_carrier_row_and_offset)
{
   SCIP_SOL* solution;
   SCIP_Bool feasible;
   SCIP_EXPR* expression;
   SCIP_Real objective = -pow(8.0, 0.2);
   int j;
   model(quadratic, 1.0, 3.0);
   expression = SCIPgetExprNonlinear(SCIPgetOrigConss(scip)[0]);
   SCIP_CALL( SCIPaddOrigObjoffset(scip, 7.0) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/diagonal/enabled", TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   solution = SCIPgetBestSol(scip);
   cr_assert_not_null(solution);
   cr_assert_eq(SCIPgetNOrigVars(scip), 4);
   cr_assert_eq(SCIPgetNOrigConss(scip), 1);
   for( j = 0; j < 3; ++j )
   {
      SCIP_VAR* original;
      SCIP_VAR* current;
      char name[16];
      (void)SCIPsnprintf(name, sizeof(name), "x%d", j);
      original = SCIPfindVar(scip, name);
      SCIP_CALL( SCIPgetTransformedVar(scip, original, &current) );
      cr_assert_eq(SCIPvarGetType(original), SCIP_VARTYPE_INTEGER);
      cr_assert_eq(SCIPvarGetLbOriginal(original), 1.0);
      cr_assert_eq(SCIPvarGetUbOriginal(original), 3.0);
      cr_assert_eq(SCIPvarGetObj(original), 0.0);
      cr_assert_eq(SCIPgetSolVal(scip, solution, original), 2.0);
      cr_assert_eq(SCIPgetSolVal(scip, solution, current), 2.0);
   }
   cr_assert_float_eq(SCIPgetSolVal(scip, solution, SCIPfindVar(scip, "t")), objective, 1e-7);
   cr_assert_float_eq(SCIPgetSolOrigObj(scip, solution), 7.0+objective, 1e-7);
   SCIP_CALL( SCIPevalExpr(scip, expression, solution, 0) );
   cr_assert_float_eq(SCIPexprGetEvalValue(expression), 0.0, 1e-7);
   SCIP_CALL( SCIPcheckSolOrig(scip, solution, &feasible, FALSE, TRUE) );
   cr_assert(feasible);
}

Test(diagonal, interrupted_evaluation_does_not_return_a_winner)
{
   DIAGONAL_PLAN plan;
   SCIP_Real winner = -1.0;
   model(quadratic, 1.0, 3.0);
   SCIP_CALL( SCIPtransformProb(scip) );
   cr_assert(recognize(scip, &plan));
   SCIP_CALL( SCIPinterruptSolve(scip) );
   cr_assert(SCIPisStopped(scip));
   cr_assert_not(uniqueWinner(scip, &plan, &winner));
   cr_assert_eq(winner, -1.0);
   cr_assert_eq(SCIPvarGetLbGlobal(plan.vars[0]), 1.0);
   cr_assert_eq(SCIPvarGetUbGlobal(plan.vars[0]), 3.0);
}

/** Native simplification must retain the domain even when the numerical term cancels. */
static void cancelledDomain(int style)
{
   DIAGONAL_PLAN plan;
   SCIP_Real winner;
   SCIP_EXPR* partial;
   SCIP_EXPR* simplified;
   SCIP_EXPR* combined;
   SCIP_EXPR* children[2];
   SCIP_Bool changed;
   SCIP_Bool infeasible;
   SCIP_CONS* row;
   int j;
   char source[128];
   model(quadratic, 1.0, 3.0);
   row = SCIPgetOrigConss(scip)[0];
   for( j = 0; j < 3; ++j )
   {
      SCIP_SOL* point;
      (void)SCIPsnprintf(source, sizeof(source), style == 0
         ? "log(<x%d>-1)-log(<x%d>-1)" : "log(<x%d>-1)^0", j, j);
      SCIP_CALL( SCIPparseExpr(scip, &partial, source, NULL, NULL, NULL) );
      SCIP_CALL( SCIPsimplifyExpr(scip, partial, &simplified, &changed, &infeasible, NULL, NULL) );
      cr_assert_not(infeasible);
      SCIP_CALL( SCIPcreateSol(scip, &point, NULL) );
      SCIP_CALL( SCIPsetSolVal(scip, point, SCIPgetOrigVars(scip)[j], 1.0) );
      SCIP_CALL( SCIPevalExpr(scip, simplified, point, 0) );
      cr_assert_eq(SCIPexprGetEvalValue(simplified), SCIP_INVALID);
      SCIP_CALL( SCIPfreeSol(scip, &point) );
      children[0] = SCIPgetExprNonlinear(row);
      children[1] = simplified;
      SCIP_CALL( SCIPcreateExprSum(scip, &combined, 2, children, NULL, 0.0, NULL, NULL) );
      SCIP_CALL( SCIPchgExprNonlinear(scip, row, combined) );
      SCIP_CALL( SCIPreleaseExpr(scip, &combined) );
      SCIP_CALL( SCIPreleaseExpr(scip, &simplified) );
      SCIP_CALL( SCIPreleaseExpr(scip, &partial) );
   }
   cr_assert(recognize(scip, &plan));
   cr_assert_not(uniqueWinner(scip, &plan, &winner));
}

Test(diagonal, cancelled_log_keeps_undefined_source_domain) { cancelledDomain(0); }
Test(diagonal, zero_power_keeps_undefined_source_domain) { cancelledDomain(1); }

Test(diagonal, duplicate_inclusion_releases_unregistered_data)
{
   SCIP_Longint used = BMSgetBlockMemoryUsed(SCIPblkmem(scip));
   SCIP_PRESOL* original = SCIPfindPresol(scip, "diagonal");
   SCIP_PRESOLDATA* data = SCIPpresolGetData(original);
   cr_assert_eq(SCIPincludePresolDiagonal(scip), SCIP_INVALIDDATA);
   cr_assert_eq(SCIPfindPresol(scip, "diagonal"), original);
   cr_assert_eq(SCIPpresolGetData(original), data);
   cr_assert_eq(BMSgetBlockMemoryUsed(SCIPblkmem(scip)), used);
}

Test(diagonal, excessive_native_expression_depth_refuses_without_fixing)
{
   DIAGONAL_PLAN plan;
   SCIP_EXPR* deep;
   SCIP_EXPR* parent;
   SCIP_EXPR* combined;
   SCIP_EXPR* children[2];
   SCIP_CONS* row;
   int j;
   model(quadratic, 1.0, 3.0);
   row = SCIPgetOrigConss(scip)[0];
   SCIP_CALL( SCIPcreateExprVar(scip, &deep, SCIPfindVar(scip, "x0"), NULL, NULL) );
   for( j = 0; j < 130; ++j )
   {
      SCIP_CALL( SCIPcreateExprPow(scip, &parent, deep, 1.0, NULL, NULL) );
      SCIP_CALL( SCIPreleaseExpr(scip, &deep) );
      deep = parent;
   }
   children[0] = SCIPgetExprNonlinear(row);
   children[1] = deep;
   SCIP_CALL( SCIPcreateExprSum(scip, &combined, 2, children, NULL, 0.0, NULL, NULL) );
   SCIP_CALL( SCIPchgExprNonlinear(scip, row, combined) );
   cr_assert_not(recognize(scip, &plan));
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "diagonal")), 0);
   SCIP_CALL( SCIPreleaseExpr(scip, &combined) );
   SCIP_CALL( SCIPreleaseExpr(scip, &deep) );
}
