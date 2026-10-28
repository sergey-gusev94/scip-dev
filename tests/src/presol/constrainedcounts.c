/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */

/**@file constrainedcounts.c
 * @brief exact count proofs, full-source admission and publication regressions
 */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_var.h"
#include "scip/expr_value.h"
#include "scip/expr_log.h"
#include "scip/expr_sum.h"
#include "scip/presol_constrainedcounts.c"
#include "include/scip_test.h"

static SCIP* scip;

static void setup(void)
{
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   if( SCIPfindPresol(scip, CC_NAME) == NULL )
      SCIP_CALL( SCIPincludePresolConstrainedcounts(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "bounded-counts") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
}

static void teardown(void)
{
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

TestSuite(constrainedcounts, .init = setup, .fini = teardown);

/* Variable and row order deliberately differ from the cost's item ordering. */
static int position(int item)
{
   return (2*item+1)%5;
}

static int unary(int item, int group, int nonmonge, int uniform)
{
   if( uniform ) return 3*group;
   return 7*group-group*position(item) + ((nonmonge && position(item) == 2 && group == 1) ? 100 : 0);
}

static int paircost(int first, int second, int group, int signedprofile)
{
   int d = abs(position(first)-position(second));
   return signedprofile ? d-9-group : (group+1)*d*d+1;
}

static void createModelCoefficients(int quota, int signedprofile, int nonmonge, int uniform, int badpair,
   SCIP_Bool nativeunary)
{
   SCIP_VAR* vars[15];
   SCIP_VAR* epi;
   SCIP_CONS* cons;
   SCIP_EXPR* expr;
   char expression[10000];
   size_t length = 0;
   int i;
   int j;
   int g;
   for( i = 0; i < 15; ++i )
   {
      char name[20];
      (void)SCIPsnprintf(name, sizeof(name), "v%d", i);
      SCIP_CALL( SCIPcreateVarBasic(scip, &vars[i], name, 0, 1,
         nativeunary ? unary(i/3, i%3, nonmonge, uniform) : 0, SCIP_VARTYPE_BINARY) );
      SCIP_CALL( SCIPaddVar(scip, vars[i]) );
   }
   SCIP_CALL( SCIPcreateVarBasic(scip, &epi, "epi", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, epi) );
   for( i = 0; i < 5; ++i )
   {
      SCIP_Real coefficients[] = {1, 1, 1};
      SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "choose", 3, &vars[3*i], coefficients, 1, 1) );
      SCIP_CALL( SCIPaddCons(scip, cons) );
      SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   }
   if( quota != 0 )
   {
      SCIP_Real coefficients[15];
      for( i = 0; i < 15; ++i )
         coefficients[i] = quota == 1 ? (i%3 == 0) : (i%3 == 0 ? 2 : (i%3 == 1 ? 1 : 0));
      if( quota == 3 )
         for( i = 0; i < 15; ++i ) coefficients[i] += i/3+1;
      SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "quota", 15, vars, coefficients,
         quota == 1 ? 1 : -SCIPinfinity(scip), quota == 1 ? 2 : (quota == 3 ? 18 : 3)) );
      SCIP_CALL( SCIPaddCons(scip, cons) );
      SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   }
   length += (size_t)SCIPsnprintf(expression+length, sizeof(expression)-length, "-11-<epi>");
   for( i = 0; i < 5; ++i )
      for( g = 0; g < 3; ++g )
      {
         if( !nativeunary )
            length += (size_t)SCIPsnprintf(expression+length, sizeof(expression)-length,
               "+(%d)*<v%d>", unary(i, g, nonmonge, uniform), 3*i+g);
         for( j = i+1; j < 5; ++j )
            length += (size_t)SCIPsnprintf(expression+length, sizeof(expression)-length,
               "+(%d)*<v%d>*<v%d>", paircost(i, j, g, signedprofile) + ((g == 0 && i == 0 && j == 1) ? badpair : 0),
               3*i+g, 3*j+g);
      }
   cr_assert_lt(length, sizeof(expression));
   SCIP_CALL( SCIPparseExpr(scip, &expr, expression, NULL, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, "objective", expr, -SCIPinfinity(scip), 0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   for( i = 0; i < 15; ++i ) SCIP_CALL( SCIPreleaseVar(scip, &vars[i]) );
   SCIP_CALL( SCIPreleaseVar(scip, &epi) );
}

static void createModel(int quota, int signedprofile, int nonmonge, int uniform, int badpair)
{
   createModelCoefficients(quota, signedprofile, nonmonge, uniform, badpair, FALSE);
}

static SCIP_Bool certificate(int64_t* optimum)
{
   COUNTMODEL* model = calloc(1, sizeof(*model));
   SCIP_Bool accepted;
   cr_assert_not_null(model);
   model->scip = scip;
   model->vars = SCIPgetOrigVars(scip);
   model->ncols = SCIPgetNOrigVars(scip);
   accepted = recognize(model) && solveCounts(model);
   if( accepted ) *optimum = model->best;
   free(model);
   return accepted;
}

/* This oracle enumerates original assignments, not count vectors or blocks. */
static int exhaustiveRestricted(int quota, int signedprofile, int forbiddenfirst, int forbiddensecond)
{
   int answer = 1000000;
   int code;
   for( code = 0; code < 243; ++code )
   {
      int assignment[5];
      int counts[3] = {0};
      int state = code;
      int cost = -11;
      int i;
      int j;
      for( i = 0; i < 5; ++i )
      {
         assignment[i] = state%3;
         state /= 3;
         ++counts[assignment[i]];
         cost += unary(i, assignment[i], 0, 0);
      }
      if( quota == 1 && (counts[0] < 1 || counts[0] > 2) ) continue;
      if( quota >= 2 && 2*counts[0]+counts[1] > 3 ) continue;
      for( i = 0; i < 5; ++i )
         for( j = i+1; j < 5; ++j )
            if( assignment[i] == assignment[j] ) cost += paircost(i, j, assignment[i], signedprofile);
      if( forbiddenfirst >= 0 && assignment[forbiddenfirst/3] == forbiddenfirst%3
         && assignment[forbiddensecond/3] == forbiddensecond%3 ) continue;
      if( cost < answer ) answer = cost;
   }
   return answer;
}

static int exhaustive(int quota, int signedprofile)
{
   return exhaustiveRestricted(quota, signedprofile, -1, -1);
}

Test(constrainedcounts, bounded_dynamic_program_matches_original_oracle)
{
   int64_t optimum;
   createModel(1, 0, 0, 0, 0);
   cr_assert(certificate(&optimum));
   cr_assert_eq(optimum, exhaustive(1, 0));
}

Test(constrainedcounts, coupled_signed_count_search_matches_original_oracle)
{
   int64_t optimum;
   createModel(2, 1, 0, 0, 0);
   cr_assert(certificate(&optimum));
   cr_assert_eq(optimum, exhaustive(2, 1));
}

Test(constrainedcounts, item_potentials_are_removed_exactly_from_count_rows)
{
   int64_t optimum;
   createModel(3, 0, 0, 0, 0);
   cr_assert(certificate(&optimum));
   cr_assert_eq(optimum, exhaustive(2, 0));
}

Test(constrainedcounts, nonuniform_monge_unary_without_quota)
{
   int64_t optimum;
   createModel(0, 0, 0, 0, 0);
   cr_assert(certificate(&optimum));
   cr_assert_eq(optimum, exhaustive(0, 0));
}

Test(constrainedcounts, rejects_nonmonge_costs)
{
   int64_t optimum;
   createModel(1, 0, 1, 0, 0);
   cr_assert_not(certificate(&optimum));
}

Test(constrainedcounts, rejects_non_toeplitz_pairs)
{
   int64_t optimum;
   createModel(1, 0, 0, 0, 1);
   cr_assert_not(certificate(&optimum));
}

Test(constrainedcounts, leaves_uniform_unconstrained_grid_case_to_existing_method)
{
   int64_t optimum;
   createModel(0, 0, 0, 1, 0);
   cr_assert_not(certificate(&optimum));
}

Test(constrainedcounts, tautological_count_row_does_not_authorize_uniform_grid_extension)
{
   SCIP_CONS* cons;
   SCIP_VAR* vars[5];
   SCIP_Real coefficients[] = {1, 1, 1, 1, 1};
   int64_t optimum;
   int i;
   createModel(0, 0, 0, 1, 0);
   for( i = 0; i < 5; ++i ) vars[i] = SCIPgetOrigVars(scip)[3*i];
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "loose-count", 5, vars, coefficients, 0, 5) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   cr_assert_not(certificate(&optimum));
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
}

Test(constrainedcounts, rejects_item_specific_coupling)
{
   SCIP_CONS* cons;
   SCIP_VAR* vars[2];
   SCIP_Real a[] = {1, 1};
   int64_t optimum;
   createModel(1, 0, 0, 0, 0);
   vars[0] = SCIPgetOrigVars(scip)[0];
   vars[1] = SCIPgetOrigVars(scip)[4];
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "cross-item", 2, vars, a, -SCIPinfinity(scip), 1) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   cr_assert_not(certificate(&optimum));
}

Test(constrainedcounts, enabled_solves_and_disabled_never_fixes)
{
   createModel(1, 0, 0, 0, 0);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), exhaustive(1, 0));
   cr_assert_gt(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
}

Test(constrainedcounts, native_linear_objective_and_epigraph_have_distinct_attainment)
{
   int64_t optimum;
   createModelCoefficients(1, 0, 0, 0, 0, TRUE);
   cr_assert(certificate(&optimum));
   cr_assert_eq(optimum, exhaustive(1, 0));
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), exhaustive(1, 0));
   cr_assert_gt(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
}

Test(constrainedcounts, original_objective_offset_is_preserved)
{
   createModelCoefficients(1, 0, 0, 0, 0, TRUE);
   SCIP_CALL( SCIPaddOrigObjoffset(scip, 17) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), exhaustive(1, 0)+17);
   cr_assert_eq(SCIPgetDualbound(scip), exhaustive(1, 0)+17);
   cr_assert_gt(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
}

Test(constrainedcounts, off_switch_preserves_ordinary_solver)
{
   createModel(1, 0, 0, 0, 0);
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), exhaustive(1, 0));
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
}

Test(constrainedcounts, changed_transformed_model_cannot_be_fixed_to_original_optimum)
{
   SCIP_VAR* target;
   SCIP_CONS* cons;
   SCIP_Real a = 1;
   int64_t optimum;
   createModel(1, 0, 0, 0, 0);
   cr_assert(certificate(&optimum));
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[0], &target) );
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "added-live-row", 1, &target, &a, 1, 1) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
}

Test(constrainedcounts, weakened_live_rows_cannot_reuse_original_lower_proof)
{
   SCIP_CONS** conss;
   int i;
   createModel(0, 0, 0, 0, 0);
   SCIP_CALL( SCIPtransformProb(scip) );
   conss = SCIPgetOrigConss(scip);
   for( i = 0; i < 5; ++i )
   {
      SCIP_CONS* live;
      SCIP_CALL( SCIPgetTransformedCons(scip, conss[i], &live) );
      SCIP_CALL( SCIPchgLhsLinear(scip, live, 0) );
   }
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), -11);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
}

Test(constrainedcounts, disabled_redundant_live_row_refuses_closed_source_proof)
{
   SCIP_CONS* duplicate;
   SCIP_CONS* live;
   SCIP_VAR* vars[3];
   SCIP_VAR* transformed[CC_COLS];
   SCIP_Real coefficients[] = {1, 1, 1};
   COUNTMODEL* model;
   SCIP_Bool unchanged;
   int64_t optimum;
   int i;
   createModel(1, 0, 0, 0, 0);
   vars[0] = SCIPgetOrigVars(scip)[0];
   vars[1] = SCIPgetOrigVars(scip)[1];
   vars[2] = SCIPgetOrigVars(scip)[2];
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &duplicate, "redundant-assignment", 3, vars, coefficients, 1, 1) );
   SCIP_CALL( SCIPaddCons(scip, duplicate) );
   cr_assert(certificate(&optimum));
   model = calloc(1, sizeof(*model));
   cr_assert_not_null(model);
   model->scip = scip;
   model->vars = SCIPgetOrigVars(scip);
   model->ncols = SCIPgetNOrigVars(scip);
   cr_assert(recognize(model) && solveCounts(model));
   SCIP_CALL( SCIPtransformProb(scip) );
   for( i = 0; i < model->ncols; ++i )
      SCIP_CALL( SCIPgetTransformedVar(scip, model->vars[i], &transformed[i]) );
   SCIP_CALL( sourceUnchanged(model, transformed, &unchanged) );
   cr_assert(unchanged);
   SCIP_CALL( SCIPgetTransformedCons(scip, duplicate, &live) );
   /* Disabling this duplicate honors disableCons's redundancy precondition.
    * The optional producer nevertheless requires every source row enabled. */
   SCIP_CALL( SCIPdisableCons(scip, live) );
   SCIP_CALL( sourceUnchanged(model, transformed, &unchanged) );
   cr_assert_not(unchanged);
   free(model);
   SCIP_CALL( SCIPreleaseCons(scip, &duplicate) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
}

static SCIP_Bool objectiveChangedInPresolve;

static SCIP_DECL_PRESOLEXEC(changeLiveObjective)
{
   SCIP_VAR* target;
   *result = SCIP_DIDNOTRUN;
   if( objectiveChangedInPresolve ) return SCIP_OKAY;
   cr_assert_eq(SCIPgetStage(scip), SCIP_STAGE_PRESOLVING);
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[0], &target) );
   SCIP_CALL( SCIPchgVarObj(scip, target, -100) );
   objectiveChangedInPresolve = TRUE;
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

Test(constrainedcounts, changed_live_objective_refuses_original_optimizer)
{
   SCIP_PRESOL* changer;
   createModel(1, 0, 0, 0, 0);
   objectiveChangedInPresolve = FALSE;
   /* SCIPchgVarObj is legal during presolving, but not at TRANSFORMED. */
   SCIP_CALL( SCIPincludePresolBasic(scip, &changer, "test-live-objective", "change only the live objective",
      200000000, 1, SCIP_PRESOLTIMING_FAST, changeLiveObjective, NULL) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert(objectiveChangedInPresolve);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
}

Test(constrainedcounts, generic_live_expression_mutation_cannot_reuse_original_cost)
{
   SCIP_CONS* live;
   SCIP_EXPR* expression;
   createModel(1, 0, 0, 0, 0);
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip, SCIPgetOrigConss(scip)[SCIPgetNOrigConss(scip)-1], &live) );
   expression = SCIPgetExprNonlinear(live);
   cr_assert_str_eq(SCIPexprhdlrGetName(SCIPexprGetHdlr(expression)), "sum");
   /* Generic expression setters can mutate attached transformed expressions. */
   SCIPsetConstantExprSum(expression, SCIPgetConstantExprSum(expression)-100);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), exhaustive(1, 0)-100);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
}

static SCIP_DECL_PRESOLEXEC(relaxToWeakContinuous)
{
   SCIP_VAR* var;
   SCIP_Bool infeasible;
   *result = SCIP_DIDNOTRUN;
   if( nrounds != 0 ) return SCIP_OKAY;
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[0], &var) );
   SCIP_CALL( SCIPchgVarType(scip, var, SCIP_VARTYPE_CONTINUOUS, &infeasible) );
   cr_assert_not(infeasible);
   SCIP_CALL( SCIPchgVarImplType(scip, var, SCIP_IMPLINTTYPE_WEAK, &infeasible) );
   cr_assert_not(infeasible);
   cr_assert_eq(SCIPvarGetType(var), SCIP_VARTYPE_CONTINUOUS);
   cr_assert(SCIPvarIsIntegral(var)); /* This weaker predicate must not grant authority. */
   ++(*nchgvartypes);
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

Test(constrainedcounts, weak_implied_continuous_column_is_not_a_binary_proof_domain)
{
   SCIP_PRESOL* presol;
   createModel(1, 0, 0, 0, 0);
   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, "test-domain-relaxation", "test", 200000000,
      1, SCIP_PRESOLTIMING_FAST, relaxToWeakContinuous, NULL) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
}

static SCIP_DECL_PRICERREDCOST(emptyPricing)
{
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

Test(constrainedcounts, refuses_active_column_pricing)
{
   SCIP_PRICER* pricer;
   createModel(1, 0, 0, 0, 0);
   SCIP_CALL( SCIPincludePricerBasic(scip, &pricer, "dynamic-columns", "test", 0, FALSE, emptyPricing, NULL, NULL) );
   SCIP_CALL( SCIPactivatePricer(scip, pricer) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
}

Test(constrainedcounts, native_clique_conflicting_with_attainer_preserves_hidden_model)
{
   COUNTMODEL* model = calloc(1, sizeof(*model));
   SCIP_VAR* clique[2];
   SCIP_Bool infeasible;
   int selected[2];
   int chosen = 0;
   int i;
   createModel(1, 0, 0, 0, 0);
   cr_assert_not_null(model);
   model->scip = scip;
   model->vars = SCIPgetOrigVars(scip);
   model->ncols = SCIPgetNOrigVars(scip);
   cr_assert(recognize(model) && solveCounts(model));
   for( i = 0; i < model->ncols && chosen < 2; ++i )
      if( model->point[i] && model->group[i] == 0 ) selected[chosen++] = i;
   cr_assert_eq(chosen, 2);
   SCIP_CALL( SCIPtransformProb(scip) );
   for( i = 0; i < 2; ++i )
      SCIP_CALL( SCIPgetTransformedVar(scip, model->vars[selected[i]], &clique[i]) );
   SCIP_CALL( SCIPaddClique(scip, clique, NULL, 2, FALSE, &infeasible, NULL) );
   cr_assert_not(infeasible);
   cr_assert_gt(SCIPgetNCliques(scip), 0);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), exhaustiveRestricted(1, 0, selected[0], selected[1]));
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
   free(model);
}

Test(constrainedcounts, native_epigraph_implication_refuses_source_fixing)
{
   COUNTMODEL* model = calloc(1, sizeof(*model));
   SCIP_VAR* antecedent;
   SCIP_VAR* epigraph;
   SCIP_Bool infeasible;
   int selected = -1;
   int threshold;
   int i;
   createModel(1, 0, 0, 0, 0);
   cr_assert_not_null(model);
   model->scip = scip;
   model->vars = SCIPgetOrigVars(scip);
   model->ncols = SCIPgetNOrigVars(scip);
   cr_assert(recognize(model) && solveCounts(model));
   for( i = 0; i < model->ncols && selected < 0; ++i )
      if( model->point[i] ) selected = i;
   cr_assert_geq(selected, 0);
   threshold = (int)model->best+100;
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, model->vars[selected], &antecedent) );
   SCIP_CALL( SCIPgetTransformedVar(scip, model->vars[model->epi], &epigraph) );
   SCIP_CALL( SCIPaddVarImplication(scip, antecedent, TRUE, epigraph,
      SCIP_BOUNDTYPE_LOWER, threshold, &infeasible, NULL) );
   cr_assert_not(infeasible);
   cr_assert_gt(SCIPvarGetNImpls(antecedent, TRUE), 0);
   cr_assert(SCIPisInfinity(scip, -SCIPvarGetLbGlobal(epigraph)));
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
   free(model);
}

Test(constrainedcounts, refuses_active_benders_semantics)
{
   SCIP_BENDERS* benders;
   SCIP_RESULT result;
   int changes = 0;
   createModel(1, 0, 0, 0, 0);
   benders = SCIPfindBenders(scip, "default");
   cr_assert_not_null(benders);
   SCIP_CALL( SCIPactivateBenders(scip, benders, 0) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   /* A zero-subproblem test plugin cannot itself be initialized as a real
    * decomposition. Exercise the early callback refusal before that lifecycle. */
   SCIP_CALL( presolExecConstrainedcounts(scip, SCIPfindPresol(scip, CC_NAME), 0, SCIP_PRESOLTIMING_FAST,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      &changes, &changes, &changes, &changes, &changes, &changes, &changes, &changes, &changes, &changes, &result) );
   cr_assert_eq(result, SCIP_DIDNOTRUN);
   cr_assert_eq(changes, 0);
   SCIP_CALL( SCIPdeactivateBenders(scip, benders) );
}

Test(constrainedcounts, unfinished_count_enumeration_has_no_optimum_authority)
{
   COUNTMODEL* model = calloc(1, sizeof(*model));
   int g;
   cr_assert_not_null(model);
   model->scip = scip;
   model->nitems = 32;
   model->ngroups = 8;
   model->coupled = TRUE;
   for( g = 0; g < 8; ++g )
   {
      model->grouporder[g] = g;
      model->upper[g] = 32;
   }
   cr_assert_not(enumerateCounts(model, 0, 0, model->constant));
   cr_assert(model->found); /* Some complete covers were seen, but not all. */
   cr_assert_gt(model->vectors, CC_VECTORS);
   for( g = 0; g < CC_COLS; ++g ) cr_assert_eq(model->point[g], 0);
   free(model);
}

Test(constrainedcounts, rejects_domain_operand_even_when_zero_scaled)
{
   SCIP_CONS* cons;
   SCIP_EXPR* var;
   SCIP_EXPR* logexpr;
   SCIP_EXPR* sum;
   SCIP_EXPR* children[2];
   SCIP_Real coefs[] = {1, 0};
   int64_t optimum;
   createModel(1, 0, 0, 0, 0);
   cons = SCIPgetOrigConss(scip)[SCIPgetNOrigConss(scip)-1];
   SCIP_CALL( SCIPcreateExprVar(scip, &var, SCIPgetOrigVars(scip)[0], NULL, NULL) );
   SCIP_CALL( SCIPcreateExprLog(scip, &logexpr, var, NULL, NULL) );
   children[0] = SCIPgetExprNonlinear(cons);
   children[1] = logexpr;
   SCIP_CALL( SCIPcreateExprSum(scip, &sum, 2, children, coefs, 0, NULL, NULL) );
   SCIP_CALL( SCIPchgExprNonlinear(scip, cons, sum) );
   SCIP_CALL( SCIPreleaseExpr(scip, &sum) );
   SCIP_CALL( SCIPreleaseExpr(scip, &logexpr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &var) );
   cr_assert_not(certificate(&optimum));
}

/* R204: independent fixtures and oracles for the bounded interval frontier. */
typedef struct
{
   int weights[8];
   int lower;
   int upper;
   int closes;
} R204ROW;

typedef struct
{
   int items;
   int groups;
   int mode; /* 0: intervals; 1: weighted noninterval; 2: three saved starts */
   SCIP_Bool potentials;
   SCIP_Bool nativeunary;
} R204CASE;

static int r204Rows(const R204CASE* data, R204ROW* rows)
{
   int ends[5][2];
   int nrows;
   int r;
   int g;
   memset(rows, 0, 8*sizeof(*rows));
   if( data->mode == 2 )
   {
      nrows = 3;
      for( r = 0; r < nrows; ++r ) { ends[r][0] = r+1; ends[r][1] = r+4; }
   }
   else if( data->groups == 4 )
   {
      nrows = 2;
      ends[0][0] = 0; ends[0][1] = 1;
      ends[1][0] = 1; ends[1][1] = 2;
   }
   else if( data->groups == 6 )
   {
      nrows = 3;
      ends[0][0] = 0; ends[0][1] = 2;
      ends[1][0] = 1; ends[1][1] = 3;
      ends[2][0] = 3; ends[2][1] = 5;
   }
   else
   {
      nrows = 5;
      ends[0][0] = 0; ends[0][1] = 2;
      ends[1][0] = 1; ends[1][1] = 3;
      ends[2][0] = 3; ends[2][1] = 5;
      ends[3][0] = 4; ends[3][1] = 6;
      ends[4][0] = 6; ends[4][1] = 7;
   }
   for( r = 0; r < nrows; ++r )
   {
      int center = (ends[r][1]-ends[r][0]+1)*data->items/data->groups;
      for( g = ends[r][0]; g <= ends[r][1]; ++g ) rows[r].weights[g] = 1;
      rows[r].lower = center > 0 ? center-1 : 0;
      rows[r].upper = center+1;
      rows[r].closes = ends[r][1];
   }
   if( data->mode == 1 )
   {
      for( g = 0; g < data->groups; ++g ) rows[nrows].weights[g] = g;
      rows[nrows].upper = data->items*(data->groups-1)/2;
      rows[nrows].closes = data->groups-1;
      ++nrows;
   }
   return nrows;
}

static int r204Unary(const R204CASE* data, int item, int group)
{
   return 5*group-2*group*item+(data->potentials ? item%3-1 : 0);
}

static int r204Pair(const R204CASE* data, int distance, int group)
{
   return distance-data->items-data->groups-3-group;
}

static void r204Bounds(const R204CASE* data, int* lower, int* upper)
{
   *lower = data->items == 40 ? 3 : 0;
   *upper = data->items == 40 ? 7 : (data->items == 30 ? 10 : data->items);
}

static void r204Create(const R204CASE* data)
{
   SCIP_VAR** vars = malloc((size_t)(data->items*data->groups)*sizeof(*vars));
   SCIP_VAR* epi;
   SCIP_EXPR* expr;
   SCIP_CONS* cons;
   R204ROW rows[8];
   char* text = malloc(2000000);
   int nrows = r204Rows(data, rows);
   int lower;
   int upper;
   size_t used = 0;
   int j;
   int i;
   int g;
   int r;
   cr_assert_not_null(vars);
   cr_assert_not_null(text);
   r204Bounds(data, &lower, &upper);
   /* Seven is coprime to each fixture size. Reverse the group declarations. */
   for( j = 0; j < data->items; ++j )
      for( g = data->groups-1; g >= 0; --g )
      {
         char name[24];
         i = (7*j+3)%data->items;
         (void)SCIPsnprintf(name, sizeof(name), "r204_%d_%d", i, g);
         SCIP_CALL( SCIPcreateVarBasic(scip, &vars[i*data->groups+g], name, 0, 1,
            data->nativeunary ? r204Unary(data, i, g) : 0, SCIP_VARTYPE_BINARY) );
         SCIP_CALL( SCIPaddVar(scip, vars[i*data->groups+g]) );
      }
   SCIP_CALL( SCIPcreateVarBasic(scip, &epi, "r204_epi", -SCIPinfinity(scip), SCIPinfinity(scip), 1,
      SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, epi) );
   for( i = 0; i < data->items; ++i )
   {
      SCIP_Real ones[8];
      for( g = 0; g < data->groups; ++g ) ones[g] = 1;
      SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "r204-choose", data->groups,
         &vars[i*data->groups], ones, 1, 1) );
      SCIP_CALL( SCIPaddCons(scip, cons) );
      SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   }
   if( lower > 0 || upper < data->items )
      for( g = 0; g < data->groups; ++g )
      {
         SCIP_VAR* column[64];
         SCIP_Real ones[64];
         for( i = 0; i < data->items; ++i ) { column[i] = vars[i*data->groups+g]; ones[i] = 1; }
         SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "r204-group-bound", data->items, column,
            ones, lower, upper) );
         SCIP_CALL( SCIPaddCons(scip, cons) );
         SCIP_CALL( SCIPreleaseCons(scip, &cons) );
      }
   for( r = 0; r < nrows; ++r )
   {
      SCIP_Real coefficients[512];
      int factor = r%2 == 0 ? 1 : -2;
      int potentialsum = 0;
      int lo = rows[r].lower;
      int hi = rows[r].upper;
      SCIP_Bool complement = data->mode != 1 && r%3 == 2;
      if( complement ) { lo = data->items-rows[r].upper; hi = data->items-rows[r].lower; }
      for( i = 0; i < data->items; ++i )
      {
         int potential = data->potentials ? (i+r)%3-1 : 0;
         potentialsum += potential;
         for( g = 0; g < data->groups; ++g )
            coefficients[i*data->groups+g] = potential + factor*(complement ? 1-rows[r].weights[g] : rows[r].weights[g]);
      }
      SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "r204-interval", data->items*data->groups,
         vars, coefficients, potentialsum+factor*(factor > 0 ? lo : hi),
         potentialsum+factor*(factor > 0 ? hi : lo)) );
      SCIP_CALL( SCIPaddCons(scip, cons) );
      SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   }
   used += (size_t)SCIPsnprintf(text+used, 2000000-used, "-17-<r204_epi>");
   for( i = 0; i < data->items; ++i )
      for( g = 0; g < data->groups; ++g )
      {
         if( !data->nativeunary )
            used += (size_t)SCIPsnprintf(text+used, 2000000-used, "+(%d)*<r204_%d_%d>", r204Unary(data, i, g), i, g);
         for( j = i+1; j < data->items; ++j )
            used += (size_t)SCIPsnprintf(text+used, 2000000-used, "+(%d)*<r204_%d_%d>*<r204_%d_%d>",
               r204Pair(data, j-i, g), i, g, j, g);
      }
   cr_assert_lt(used, 2000000);
   SCIP_CALL( SCIPparseExpr(scip, &expr, text, NULL, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, "r204-objective", expr, -SCIPinfinity(scip), 0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   for( i = 0; i < data->items*data->groups; ++i ) SCIP_CALL( SCIPreleaseVar(scip, &vars[i]) );
   SCIP_CALL( SCIPreleaseVar(scip, &epi) );
   free(text);
   free(vars);
}

/* Exhaustive original assignments establish the source-to-block theorem on a
 * tiny model, separately from the larger bounded-count recurrence below. */
static int64_t r204AssignmentOracle(const R204CASE* data)
{
   R204ROW rows[8];
   int nrows = r204Rows(data, rows);
   int64_t best = INT64_MAX;
   int total = 1;
   int code;
   int i;
   for( i = 0; i < data->items; ++i ) total *= data->groups;
   for( code = 0; code < total; ++code )
   {
      int labels[8];
      int counts[8] = {0};
      int cursor = code;
      int64_t cost = -17;
      SCIP_Bool feasible = TRUE;
      int r;
      for( i = 0; i < data->items; ++i )
      {
         labels[i] = cursor%data->groups;
         cursor /= data->groups;
         ++counts[labels[i]];
         cost += r204Unary(data, i, labels[i]);
      }
      for( r = 0; r < nrows; ++r )
      {
         int value = 0;
         int g;
         for( g = 0; g < data->groups; ++g ) value += rows[r].weights[g]*counts[g];
         if( value < rows[r].lower || value > rows[r].upper ) feasible = FALSE;
      }
      if( !feasible ) continue;
      for( i = 0; i < data->items; ++i )
      {
         int j;
         for( j = i+1; j < data->items; ++j )
            if( labels[i] == labels[j] ) cost += r204Pair(data, j-i, labels[i]);
      }
      if( cost < best ) best = cost;
   }
   return best;
}

typedef struct
{
   const R204CASE* data;
   R204ROW rows[8];
   int nrows;
   int counts[8];
   int lower;
   int upper;
   int64_t cost[8][65][65];
   int64_t best;
} R204ORACLE;

static void r204Enumerate(R204ORACLE* oracle, int group, int used, int64_t cost)
{
   int k;
   if( group == oracle->data->groups )
   {
      if( used == oracle->data->items && cost < oracle->best ) oracle->best = cost;
      return;
   }
   for( k = oracle->lower; k <= oracle->upper && used+k <= oracle->data->items; ++k )
   {
      SCIP_Bool feasible = TRUE;
      int r;
      oracle->counts[group] = k;
      for( r = 0; r < oracle->nrows; ++r )
         if( oracle->rows[r].closes == group )
         {
            int value = 0;
            int g;
            for( g = 0; g <= group; ++g ) value += oracle->rows[r].weights[g]*oracle->counts[g];
            if( value < oracle->rows[r].lower || value > oracle->rows[r].upper ) feasible = FALSE;
         }
      if( feasible ) r204Enumerate(oracle, group+1, used+k, cost+oracle->cost[group][used][k]);
   }
}

static int64_t r204CountOracle(const R204CASE* data)
{
   R204ORACLE* oracle = calloc(1, sizeof(*oracle));
   int g;
   int start;
   int count;
   int64_t optimum;
   cr_assert_not_null(oracle);
   oracle->data = data;
   oracle->nrows = r204Rows(data, oracle->rows);
   r204Bounds(data, &oracle->lower, &oracle->upper);
   oracle->best = INT64_MAX;
   for( g = 0; g < data->groups; ++g )
      for( start = 0; start <= data->items; ++start )
         for( count = 0; start+count <= data->items; ++count )
         {
            int i;
            int64_t cost = 0;
            for( i = start; i < start+count; ++i )
            {
               int j;
               cost += r204Unary(data, i, g);
               for( j = start; j < i; ++j ) cost += r204Pair(data, i-j, g);
            }
            oracle->cost[g][start][count] = cost;
         }
   r204Enumerate(oracle, 0, 0, -17);
   optimum = oracle->best;
   free(oracle);
   return optimum;
}

static COUNTMODEL* r204Recognized(const R204CASE* data)
{
   COUNTMODEL* model = calloc(1, sizeof(*model));
   cr_assert_not_null(model);
   r204Create(data);
   model->scip = scip;
   model->vars = SCIPgetOrigVars(scip);
   model->ncols = SCIPgetNOrigVars(scip);
   cr_assert(recognize(model));
   cr_assert(model->coupled);
   return model;
}

Test(constrainedcounts, r204_tiny_intervals_match_original_assignments)
{
   R204CASE data = {5, 4, 0, TRUE, FALSE};
   COUNTMODEL* model = r204Recognized(&data);
   int64_t expected = r204AssignmentOracle(&data);
   cr_assert_eq(r204CountOracle(&data), expected);
   cr_assert(solveCounts(model));
   cr_assert(model->intervaldp);
   cr_assert_eq(model->best, expected);
   free(model);
}

static void r204SourceSolve(int items, int groups, SCIP_Bool nativeunary)
{
   R204CASE data = {items, groups, 0, TRUE, nativeunary};
   COUNTMODEL* model = r204Recognized(&data);
   int64_t expected = r204CountOracle(&data);
   cr_assert(solveCounts(model));
   cr_assert(model->intervaldp);
   cr_assert_eq(model->best, expected);
   cr_assert_gt(model->intervalstates, 0);
   cr_assert_leq(model->intervalwork, CC_INTERVAL_WORK);
   free(model);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), (SCIP_Real)expected);
   cr_assert_eq(SCIPgetDualbound(scip), (SCIP_Real)expected);
   cr_assert_gt(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
}

Test(constrainedcounts, r204_source_12_by_4) { r204SourceSolve(12, 4, FALSE); }
Test(constrainedcounts, r204_source_24_by_4) { r204SourceSolve(24, 4, TRUE); }
Test(constrainedcounts, r204_source_40_by_8) { r204SourceSolve(40, 8, FALSE); }
Test(constrainedcounts, r204_source_30_by_6) { r204SourceSolve(30, 6, TRUE); }

Test(constrainedcounts, r204_large_interval_proof_exceeds_old_complete_enumeration)
{
   R204CASE data = {40, 8, 0, TRUE, FALSE};
   COUNTMODEL* model = r204Recognized(&data);
   cr_assert_not(enumerateCounts(model, 0, 0, model->constant));
   cr_assert_gt(model->vectors, CC_VECTORS);
   model->work = 0;
   model->vectors = 0;
   model->found = FALSE;
   memset(model->winner, 0, sizeof(model->winner));
   cr_assert(solveCounts(model));
   cr_assert(model->intervaldp);
   cr_assert_eq(model->best, r204CountOracle(&data));
   free(model);
}

Test(constrainedcounts, r204_noninterval_weighted_row_uses_complete_fallback)
{
   R204CASE data = {5, 4, 1, TRUE, FALSE};
   COUNTMODEL* model = r204Recognized(&data);
   SCIP_Bool applicable;
   cr_assert_not(intervalCounts(model, &applicable));
   cr_assert_not(applicable);
   cr_assert(solveCounts(model));
   cr_assert_not(model->intervaldp);
   cr_assert_gt(model->vectors, 0);
   cr_assert_eq(model->best, r204AssignmentOracle(&data));
   free(model);
}

Test(constrainedcounts, r204_three_open_starts_use_complete_fallback)
{
   R204CASE data = {5, 8, 2, FALSE, TRUE};
   COUNTMODEL* model = r204Recognized(&data);
   SCIP_Bool applicable;
   cr_assert_not(intervalCounts(model, &applicable));
   cr_assert_not(applicable);
   cr_assert(solveCounts(model));
   cr_assert_not(model->intervaldp);
   cr_assert_gt(model->vectors, 0);
   cr_assert_eq(model->best, r204CountOracle(&data));
   free(model);
}

Test(constrainedcounts, r204_partial_frontier_has_no_optimum_authority)
{
   R204CASE data = {12, 4, 0, FALSE, FALSE};
   COUNTMODEL* model = r204Recognized(&data);
   model->intervalwork = CC_INTERVAL_WORK-100;
   cr_assert_not(solveCounts(model));
   cr_assert_gt(model->intervalwork, CC_INTERVAL_WORK);
   cr_assert_gt(model->intervalstates, 0);
   cr_assert_not(model->found);
   cr_assert_not(model->intervaldp);
   cr_assert_eq(model->vectors, 0);
   free(model);
}

Test(constrainedcounts, r204_split_two_sided_rows_keep_full_source_parity)
{
   R204CASE data = {40, 8, 0, TRUE, TRUE};
   COUNTMODEL* model;
   SCIP_CONS** originalrows;
   int nrows;
   int r;
   r204Create(&data);
   nrows = SCIPgetNOrigConss(scip);
   originalrows = malloc((size_t)nrows*sizeof(*originalrows));
   cr_assert_not_null(originalrows);
   memcpy(originalrows, SCIPgetOrigConss(scip), (size_t)nrows*sizeof(*originalrows));
   for( r = 0; r < nrows; ++r )
   {
      SCIP_CONS* cons = originalrows[r];
      SCIP_CONS* duplicate;
      SCIP_Real lhs;
      SCIP_Real rhs;
      if( strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)), "linear") != 0 ) continue;
      lhs = SCIPgetLhsLinear(scip, cons);
      rhs = SCIPgetRhsLinear(scip, cons);
      if( SCIPisInfinity(scip, -lhs) || SCIPisInfinity(scip, rhs) || lhs >= rhs ) continue;
      SCIP_CALL( SCIPcreateConsBasicLinear(scip, &duplicate, "r204-split-upper", SCIPgetNVarsLinear(scip, cons),
         SCIPgetVarsLinear(scip, cons), SCIPgetValsLinear(scip, cons), -SCIPinfinity(scip), rhs) );
      SCIP_CALL( SCIPchgRhsLinear(scip, cons, SCIPinfinity(scip)) );
      SCIP_CALL( SCIPaddCons(scip, duplicate) );
      SCIP_CALL( SCIPreleaseCons(scip, &duplicate) );
   }
   free(originalrows);
   model = calloc(1, sizeof(*model));
   cr_assert_not_null(model);
   model->scip = scip;
   model->vars = SCIPgetOrigVars(scip);
   model->ncols = SCIPgetNOrigVars(scip);
   cr_assert(recognize(model));
   cr_assert_eq(model->nquotas, 26);
   cr_assert(solveCounts(model));
   cr_assert(model->intervaldp);
   cr_assert_eq(model->best, r204CountOracle(&data));
   free(model);
}

/* A row-free checker can change public live rows while returning FEASIBLE.
 * Optional optimum fixing must not call it between its proof and mutation. */
static int r204OwnerCheckCalls;
static SCIP_Bool r204OwnerMutated;
static SCIP_Bool r204OwnerProbeRan;

static SCIP_DECL_CONSENFOLP(r204OwnerEnfolp)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSENFOPS(r204OwnerEnfops)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSLOCK(r204OwnerLock)
{
   return SCIP_OKAY;
}

static SCIP_DECL_CONSCHECK(r204OwnerCheck)
{
   ++r204OwnerCheckCalls;
   if( !r204OwnerMutated && SCIPgetStage(scip) == SCIP_STAGE_PRESOLVING )
   {
      int r;
      for( r = 0; r < SCIPgetNOrigConss(scip); ++r )
      {
         SCIP_CONS* original = SCIPgetOrigConss(scip)[r];
         if( strcmp(SCIPconsGetName(original), "choose") == 0 )
         {
            SCIP_CONS* live;
            SCIP_CALL( SCIPgetTransformedCons(scip, original, &live) );
            SCIP_CALL( SCIPchgLhsLinear(scip, live, 0) );
         }
      }
      r204OwnerMutated = TRUE;
   }
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(r204ProbeProducerOwnerBoundary)
{
   COUNTMODEL* model;
   SCIP_VAR* transformed[CC_COLS];
   SCIP_RESULT producerresult;
   SCIP_Bool unchanged;
   int changes = 0;
   int before;
   int i;
   *result = SCIP_DIDNOTRUN;
   if( nrounds != 0 || r204OwnerProbeRan ) return SCIP_OKAY;
   r204OwnerProbeRan = TRUE;
   cr_assert_eq(SCIPgetStage(scip), SCIP_STAGE_PRESOLVING);
   cr_assert(SCIPallowStrongDualReds(scip));
   model = calloc(1, sizeof(*model));
   cr_assert_not_null(model);
   model->scip = scip;
   model->vars = SCIPgetOrigVars(scip);
   model->ncols = SCIPgetNOrigVars(scip);
   cr_assert(recognize(model) && solveCounts(model));
   for( i = 0; i < model->ncols; ++i )
      SCIP_CALL( SCIPgetTransformedVar(scip, model->vars[i], &transformed[i]) );
   SCIP_CALL( sourceUnchanged(model, transformed, &unchanged) );
   cr_assert(unchanged);
   before = r204OwnerCheckCalls;
   SCIP_CALL( presolExecConstrainedcounts(scip, SCIPfindPresol(scip, CC_NAME), 0, SCIP_PRESOLTIMING_FAST,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      &changes, &changes, &changes, &changes, &changes, &changes, &changes, &changes, &changes, &changes,
      &producerresult) );
   cr_assert_eq(r204OwnerCheckCalls, before);
   cr_assert_eq(changes, 0);
   cr_assert(producerresult == SCIP_DIDNOTRUN || producerresult == SCIP_DIDNOTFIND);
   SCIP_CALL( sourceUnchanged(model, transformed, &unchanged) );
   cr_assert(unchanged);
   free(model);
   return SCIP_OKAY;
}

Test(constrainedcounts, r204_unknown_checker_cannot_mutate_during_optimum_publication)
{
   SCIP_CONSHDLR* handler;
   SCIP_PRESOL* probe;
   int64_t optimum;
   r204OwnerCheckCalls = 0;
   r204OwnerMutated = FALSE;
   r204OwnerProbeRan = FALSE;
   createModel(1, 0, 0, 0, 0);
   cr_assert(certificate(&optimum));
   SCIP_CALL( SCIPincludeConshdlrBasic(scip, &handler, "r204-uninspected-owner", "checker mutates live assignment sides",
      0, 0, 0, FALSE, r204OwnerEnfolp, r204OwnerEnfops, r204OwnerCheck, r204OwnerLock, NULL) );
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/constrainedcounts/maxrounds", 1) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPincludePresolBasic(scip, &probe, "r204-test-owner-boundary", "probe exact callback publication boundary",
      200000000, 1, SCIP_PRESOLTIMING_FAST, r204ProbeProducerOwnerBoundary, NULL) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert(r204OwnerProbeRan);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
}

Test(constrainedcounts, r204_active_countsols_with_strong_dual_enabled_refuses)
{
   int64_t optimum;
   createModel(1, 0, 0, 0, 0);
   cr_assert(certificate(&optimum));
   SCIP_CALL( SCIPsetBoolParam(scip, "constraints/countsols/active", TRUE) );
   cr_assert(SCIPallowStrongDualReds(scip));
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert(SCIPallowStrongDualReds(scip));
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
}

static SCIP_Bool r204ZeroScaleProbeRan;

static SCIP_DECL_PRESOLEXEC(r204ProbeZeroScaledArithmetic)
{
   COUNTMODEL* model;
   SCIP_VAR* transformed[CC_COLS];
   SCIP_RESULT producerresult;
   SCIP_Bool unchanged;
   int changes = 0;
   int i;
#ifndef R204_OLD_WITHOUT_WITNESS_EVAL
   int64_t value;
#endif
   *result = SCIP_DIDNOTRUN;
   if( nrounds != 0 || r204ZeroScaleProbeRan ) return SCIP_OKAY;
   r204ZeroScaleProbeRan = TRUE;
   cr_assert_eq(SCIPgetStage(scip), SCIP_STAGE_PRESOLVING);
   model = calloc(1, sizeof(*model));
   cr_assert_not_null(model);
   model->scip = scip;
   model->vars = SCIPgetOrigVars(scip);
   model->ncols = SCIPgetNOrigVars(scip);
   cr_assert(recognize(model) && solveCounts(model));
   cr_assert_eq(model->best, exhaustive(1, 0));
   for( i = 0; i < model->ncols; ++i )
      SCIP_CALL( SCIPgetTransformedVar(scip, model->vars[i], &transformed[i]) );
   SCIP_CALL( sourceUnchanged(model, transformed, &unchanged) );
   cr_assert(unchanged);
#ifndef R204_OLD_WITHOUT_WITNESS_EVAL
   cr_assert_not(evaluateWitness(model, model->vars,
      SCIPgetExprNonlinear(SCIPgetOrigConss(scip)[SCIPgetNOrigConss(scip)-1]), 0, &value));
#endif
   SCIP_CALL( presolExecConstrainedcounts(scip, SCIPfindPresol(scip, CC_NAME), 0, SCIP_PRESOLTIMING_FAST,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      &changes, &changes, &changes, &changes, &changes, &changes, &changes, &changes, &changes, &changes,
      &producerresult) );
   cr_assert_eq(changes, 0);
   cr_assert(producerresult == SCIP_DIDNOTRUN || producerresult == SCIP_DIDNOTFIND);
   free(model);
   return SCIP_OKAY;
}

Test(constrainedcounts, r204_zero_scaled_overflow_is_not_a_raw_tree_attainer)
{
   SCIP_PRESOL* probe;
   SCIP_CONS* cost;
   SCIP_EXPR* tower;
   SCIP_EXPR* root;
   SCIP_EXPR* children[2];
   SCIP_VAR* selected = NULL;
   SCIP_SOL* point;
   COUNTMODEL* witness;
   SCIP_Real coefficients[2] = {1, 0};
   SCIP_Real scale = (SCIP_Real)CC_LIMIT;
   int64_t optimum;
   int i;
   r204ZeroScaleProbeRan = FALSE;
   createModel(1, 0, 0, 0, 0);
   witness = calloc(1, sizeof(*witness));
   cr_assert_not_null(witness);
   witness->scip = scip;
   witness->vars = SCIPgetOrigVars(scip);
   witness->ncols = SCIPgetNOrigVars(scip);
   cr_assert(recognize(witness) && solveCounts(witness));
   for( i = 0; i < witness->ncols; ++i )
      if( i != witness->epi && witness->point[i] == 1 )
      {
         selected = witness->vars[i];
         break;
      }
   cr_assert_not_null(selected);
   free(witness);
   cost = SCIPgetOrigConss(scip)[SCIPgetNOrigConss(scip)-1];
   /* A variable equal to one at the selected witness keeps every constructor
    * scalar finite and prevents constant-only folding before the probe. */
   SCIP_CALL( SCIPcreateExprVar(scip, &tower, selected, NULL, NULL) );
   for( i = 0; i < 30; ++i )
   {
      SCIP_EXPR* next;
      SCIP_CALL( SCIPcreateExprSum(scip, &next, 1, &tower, &scale, 0, NULL, NULL) );
      SCIP_CALL( SCIPreleaseExpr(scip, &tower) );
      tower = next;
   }
   SCIP_CALL( SCIPcreateOrigSol(scip, &point, NULL) );
   SCIP_CALL( SCIPsetSolVal(scip, point, selected, 1.0) );
   SCIP_CALL( SCIPevalExpr(scip, tower, point, 0) );
   cr_assert_eq(SCIPexprGetEvalValue(tower), SCIP_INVALID);
   SCIP_CALL( SCIPsetSolVal(scip, point, selected, 0.0) );
   SCIP_CALL( SCIPevalExpr(scip, tower, point, 0) );
   cr_assert_eq(SCIPexprGetEvalValue(tower), 0.0);
   SCIP_CALL( SCIPfreeSol(scip, &point) );
   children[0] = SCIPgetExprNonlinear(cost);
   children[1] = tower;
   SCIP_CALL( SCIPcreateExprSum(scip, &root, 2, children, coefficients, 0, NULL, NULL) );
   SCIP_CALL( SCIPchgExprNonlinear(scip, cost, root) );
   SCIP_CALL( SCIPreleaseExpr(scip, &root) );
   SCIP_CALL( SCIPreleaseExpr(scip, &tower) );
   /* The abstract polynomial still has a valid exact optimizer. This does not
    * establish a native raw-tree attainer when a hidden child overflows. */
   cr_assert(certificate(&optimum));
   cr_assert_eq(optimum, exhaustive(1, 0));
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/constrainedcounts/maxrounds", 1) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPincludePresolBasic(scip, &probe, "r204-test-raw-arithmetic", "probe zero-scaled raw evaluation",
      200000000, 1, SCIP_PRESOLTIMING_FAST, r204ProbeZeroScaledArithmetic, NULL) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert(r204ZeroScaleProbeRan);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, CC_NAME)), 0);
}
