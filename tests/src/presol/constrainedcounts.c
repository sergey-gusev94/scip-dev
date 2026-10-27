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

Test(constrainedcounts, changed_live_objective_refuses_original_optimizer)
{
   SCIP_VAR* target;
   createModel(1, 0, 0, 0, 0);
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[0], &target) );
   SCIP_CALL( SCIPchgVarObj(scip, target, -100) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/constrainedcounts/enabled", TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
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
   cr_assert_not(solveCounts(model));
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
