/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */

/**@file resourceband.c
 * @brief original-mask oracles and closed-source tests for the resource band
 */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_sum.h"
#include "scip/expr_var.h"
#include "scip/expr_value.h"
#include "scip/expr_log.h"
#include "scip/presol_resourceband.c"
#include "include/scip_test.h"

#include <stdint.h>
#include <limits.h>

static SCIP* scip;
static SCIP_VAR* bits[32];
static SCIP_VAR* carrier;
static SCIP_CONS* capacityrow;
static SCIP_CONS* costrow;

typedef struct
{
   int n;
   int weights[32];
   int fees[32];
   int capacity;
   int center;
   int constant;
} FIXTURE;

static void setup(void)
{
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   if( SCIPfindPresol(scip, "resourceband") == NULL )
      SCIP_CALL( SCIPincludePresolResourceband(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "resource-source") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
}

static void teardown(void)
{
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

TestSuite(resourceband, .init = setup, .fini = teardown);

static FIXTURE powerFixture(void)
{
   FIXTURE fixture = {0};
   int i;
   fixture.n = 10;
   fixture.capacity = 512;
   fixture.center = 200;
   for( i = 0; i < fixture.n; ++i ) fixture.weights[i] = 1 << i;
   fixture.fees[9] = 1000000000;
   return fixture;
}

/* This oracle evaluates the original binary objective, without count grouping,
 * carry bounds or any producer routine. Optional forbidden positions give a
 * separately constrained original model for native-store counterexamples. */
static int64_t originalOracle(const FIXTURE* fixture, int forbiddenfirst, int forbiddensecond)
{
   int64_t best = INT64_MAX;
   uint64_t mask;
   for( mask = 0; mask < (UINT64_C(1) << fixture->n); ++mask )
   {
      int64_t resource = 0;
      int64_t fee = 0;
      int64_t value;
      int i;
      if( forbiddenfirst >= 0 && (mask & (UINT64_C(1) << forbiddenfirst))
         && (forbiddensecond < 0 || (mask & (UINT64_C(1) << forbiddensecond))) )
         continue;
      for( i = 0; i < fixture->n; ++i )
         if( mask & (UINT64_C(1) << i) )
         {
            resource += fixture->weights[i];
            fee += fixture->fees[i];
         }
      if( resource > fixture->capacity ) continue;
      value = resource*resource-2*fixture->center*resource+fee+fixture->constant;
      if( value < best ) best = value;
   }
   return best;
}

static void makeModel(const FIXTURE* fixture, SCIP_Bool nativeunary, SCIP_Bool reverse, int scale, int badpair)
{
   SCIP_Real weights[32];
   SCIP_EXPR* expression;
   char text[30000];
   size_t used;
   int i;
   int j;
   for( j = 0; j < fixture->n; ++j )
   {
      char name[20];
      i = reverse ? fixture->n-1-j : j;
      (void)SCIPsnprintf(name, sizeof(name), "bit%d", i);
      SCIP_CALL( SCIPcreateVarBasic(scip, &bits[i], name, 0, 1,
         nativeunary ? fixture->weights[i]*fixture->weights[i]-2*fixture->center*fixture->weights[i]+fixture->fees[i] : 0,
         SCIP_VARTYPE_BINARY) );
      SCIP_CALL( SCIPaddVar(scip, bits[i]) );
   }
   SCIP_CALL( SCIPcreateVarBasic(scip, &carrier, "carrier", -SCIPinfinity(scip), SCIPinfinity(scip),
      1, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, carrier) );
   for( i = 0; i < fixture->n; ++i ) weights[i] = scale*fixture->weights[i];
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &capacityrow, "capacity", fixture->n, bits, weights,
      -SCIPinfinity(scip), scale*fixture->capacity) );
   SCIP_CALL( SCIPaddCons(scip, capacityrow) );
   used = (size_t)SCIPsnprintf(text, sizeof(text), "%d-<carrier>", fixture->constant);
   for( i = 0; i < fixture->n; ++i )
   {
      if( !nativeunary )
         used += (size_t)SCIPsnprintf(text+used, sizeof(text)-used, "+(%d)*<bit%d>",
            fixture->weights[i]*fixture->weights[i]-2*fixture->center*fixture->weights[i]+fixture->fees[i], i);
      for( j = i+1; j < fixture->n; ++j )
         used += (size_t)SCIPsnprintf(text+used, sizeof(text)-used, "+(%d)*<bit%d>*<bit%d>",
            2*fixture->weights[i]*fixture->weights[j] + ((i == 0 && j == 1) ? badpair : 0), i, j);
   }
   cr_assert_lt(used, sizeof(text));
   SCIP_CALL( SCIPparseExpr(scip, &expression, text, NULL, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &costrow, "cost-carrier", expression,
      -SCIPinfinity(scip), 0) );
   SCIP_CALL( SCIPaddCons(scip, costrow) );
   SCIP_CALL( SCIPreleaseExpr(scip, &expression) );
   /* Keep borrowed pointers to problem-owned objects after releasing captures. */
   for( i = 0; i < fixture->n; ++i ) SCIP_CALL( SCIPreleaseVar(scip, &bits[i]) );
   SCIP_CALL( SCIPreleaseVar(scip, &carrier) );
   for( i = 0; i < fixture->n; ++i )
   {
      char name[20];
      (void)SCIPsnprintf(name, sizeof(name), "bit%d", i);
      bits[i] = SCIPfindVar(scip, name);
   }
   carrier = SCIPfindVar(scip, "carrier");
   SCIP_CALL( SCIPreleaseCons(scip, &capacityrow) );
   SCIP_CALL( SCIPreleaseCons(scip, &costrow) );
   capacityrow = SCIPfindCons(scip, "capacity");
   costrow = SCIPfindCons(scip, "cost-carrier");
}

static int featureFixes(void)
{
   return SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "resourceband"));
}

static void enabledSolve(int64_t expected)
{
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/resourceband/enabled", TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), (SCIP_Real)expected);
   cr_assert_eq(SCIPgetDualbound(scip), (SCIP_Real)expected);
}

static void refuses(void)
{
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/resourceband/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(featureFixes(), 0);
}

Test(resourceband, local_contraction_solves_original_model)
{
   FIXTURE fixture = powerFixture();
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   cr_assert_eq(originalOracle(&fixture, -1, -1), -40000);
   enabledSolve(-40000);
   cr_assert_gt(featureFixes(), 0);
}

Test(resourceband, native_unary_and_offset_reconstruct_distinct_carrier)
{
   FIXTURE fixture = powerFixture();
   fixture.constant = -19;
   makeModel(&fixture, TRUE, FALSE, 1, 0);
   SCIP_CALL( SCIPaddOrigObjoffset(scip, 37) );
   enabledSolve(originalOracle(&fixture, -1, -1)+37);
   cr_assert_gt(featureFixes(), 0);
}

Test(resourceband, grouped_ties_and_permuted_columns)
{
   FIXTURE fixture = {0};
   int i;
   fixture.n = 10;
   fixture.capacity = 300;
   fixture.center = 120;
   fixture.constant = 13;
   for( i = 0; i < fixture.n; ++i )
      fixture.weights[i] = i < 2 ? 1 : 3*fixture.weights[i-2];
   makeModel(&fixture, FALSE, TRUE, 1, 0);
   enabledSolve(originalOracle(&fixture, -1, -1));
   cr_assert_gt(featureFixes(), 0);
}

Test(resourceband, zero_weight_fee_is_independent)
{
   FIXTURE fixture = powerFixture();
   fixture.n = 11;
   fixture.weights[10] = 0;
   fixture.fees[10] = -7;
   makeModel(&fixture, FALSE, TRUE, 1, 0);
   enabledSolve(originalOracle(&fixture, -1, -1));
   cr_assert_gt(featureFixes(), 0);
}

Test(resourceband, positive_scaled_capacity_is_exactly_normalized)
{
   FIXTURE fixture = powerFixture();
   makeModel(&fixture, FALSE, FALSE, 3, 0);
   enabledSolve(originalOracle(&fixture, -1, -1));
   cr_assert_gt(featureFixes(), 0);
}

Test(resourceband, default_off_does_not_fix)
{
   FIXTURE fixture = powerFixture();
   SCIP_Bool enabled;
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   SCIP_CALL( SCIPgetBoolParam(scip, "presolving/resourceband/enabled", &enabled) );
   cr_assert_not(enabled);
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), (SCIP_Real)originalOracle(&fixture, -1, -1));
   cr_assert_eq(featureFixes(), 0);
}

Test(resourceband, nonradix_capacity_refuses)
{
   FIXTURE fixture = powerFixture();
   fixture.weights[4] += 1;
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   refuses();
}

Test(resourceband, residual_pair_coefficient_refuses)
{
   FIXTURE fixture = powerFixture();
   makeModel(&fixture, FALSE, FALSE, 1, 1);
   refuses();
}

Test(resourceband, extra_original_row_excluding_relaxed_winner_refuses)
{
   FIXTURE fixture = powerFixture();
   SCIP_CONS* excluded;
   SCIP_Real one = 1;
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &excluded, "exclude-resource-200", 1, &bits[3], &one,
      -SCIPinfinity(scip), 0) );
   SCIP_CALL( SCIPaddCons(scip, excluded) );
   SCIP_CALL( SCIPreleaseCons(scip, &excluded) );
   refuses();
}

Test(resourceband, ignored_original_owner_refuses)
{
   FIXTURE fixture = powerFixture();
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   SCIP_CALL( SCIPsetConsChecked(scip, capacityrow, FALSE) );
   SCIP_CALL( SCIPsetConsEnforced(scip, capacityrow, FALSE) );
   refuses();
}

Test(resourceband, weakened_live_capacity_refuses_original_certificate)
{
   FIXTURE fixture = powerFixture();
   SCIP_CONS* live;
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip, capacityrow, &live) );
   SCIP_CALL( SCIPchgRhsLinear(scip, live, 700) );
   refuses();
}

Test(resourceband, generic_live_polynomial_mutation_refuses)
{
   FIXTURE fixture = powerFixture();
   SCIP_CONS* live;
   SCIP_EXPR* expression;
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip, costrow, &live) );
   expression = SCIPgetExprNonlinear(live);
   cr_assert_str_eq(SCIPexprhdlrGetName(SCIPexprGetHdlr(expression)), "sum");
   SCIPsetConstantExprSum(expression, SCIPgetConstantExprSum(expression)-123);
   refuses();
}

Test(resourceband, disabled_redundant_live_owner_refuses)
{
   FIXTURE fixture = powerFixture();
   SCIP_CONS* duplicate;
   SCIP_CONS* live;
   SCIP_Real weights[32];
   int i;
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   for( i = 0; i < fixture.n; ++i ) weights[i] = fixture.weights[i];
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &duplicate, "duplicate-capacity", fixture.n, bits, weights,
      -SCIPinfinity(scip), fixture.capacity) );
   SCIP_CALL( SCIPaddCons(scip, duplicate) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip, duplicate, &live) );
   SCIP_CALL( SCIPdisableCons(scip, live) );
   SCIP_CALL( SCIPreleaseCons(scip, &duplicate) );
   refuses();
}

Test(resourceband, hidden_clique_refuses_and_preserves_constrained_optimum)
{
   FIXTURE fixture = powerFixture();
   SCIP_VAR* clique[2];
   SCIP_Bool infeasible;
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, bits[3], &clique[0]) );
   SCIP_CALL( SCIPgetTransformedVar(scip, bits[6], &clique[1]) );
   SCIP_CALL( SCIPaddClique(scip, clique, NULL, 2, FALSE, &infeasible, NULL) );
   cr_assert_not(infeasible);
   cr_assert_gt(SCIPgetNCliques(scip), 0);
   enabledSolve(originalOracle(&fixture, 3, 6));
   cr_assert_eq(featureFixes(), 0);
}

Test(resourceband, native_carrier_implication_refuses)
{
   FIXTURE fixture = powerFixture();
   SCIP_VAR* antecedent;
   SCIP_VAR* target;
   SCIP_Bool infeasible;
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, bits[3], &antecedent) );
   SCIP_CALL( SCIPgetTransformedVar(scip, carrier, &target) );
   SCIP_CALL( SCIPaddVarImplication(scip, antecedent, TRUE, target, SCIP_BOUNDTYPE_LOWER,
      -39000, &infeasible, NULL) );
   cr_assert_not(infeasible);
   cr_assert_gt(SCIPvarGetNImpls(antecedent, TRUE), 0);
   refuses();
}


Test(resourceband, inclusive_global_window_is_contracted_once)
{
   FIXTURE fixture = powerFixture();
   RB_MODEL model = {0};
   RB_SOURCE* source = calloc(1, sizeof(*source));
   cr_assert_not_null(source);
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   model.scip = scip;
   model.vars = SCIPgetOrigVars(scip);
   model.ncols = SCIPgetNOrigVars(scip);
   cr_assert(rbCapture(&model, source, SCIPgetOrigConss(scip), SCIPgetNOrigConss(scip), FALSE));
   cr_assert(rbCapacity(&model, source, 0));
   cr_assert_eq(model.firstlo, 0);
   cr_assert_eq(model.firsthi, 200);
   cr_assert(model.localused);
   cr_assert_eq(model.lo, 200);
   cr_assert_eq(model.hi, 200);
   cr_assert_eq(model.best, originalOracle(&fixture, -1, -1));
   cr_assert(rbAttains(&model, source));
   free(source);
}

Test(resourceband, small_dense_models_match_original_mask_oracles)
{
   unsigned state = 20261027U;
   int accepted = 0;
   int t;
   for( t = 0; t < 60; ++t )
   {
      FIXTURE fixture = {0};
      RB_MODEL model = {0};
      RB_SOURCE* source = calloc(1, sizeof(*source));
      int i;
      int accumulatedfee = 0;
      cr_assert_not_null(source);
      if( t != 0 )
      {
         SCIP_CALL( SCIPfreeProb(scip) );
         SCIP_CALL( SCIPcreateProbBasic(scip, "random-resource") );
      }
      state = state*1664525U+1013904223U;
      fixture.n = 9+(int)(state%3);
      fixture.capacity = 257+(int)((state>>8)%200);
      fixture.center = (int)((state>>16)%((1U << (fixture.n-1))-1));
      fixture.constant = (int)(state%51)-25;
      for( i = 0; i < fixture.n; ++i )
      {
         state = state*1664525U+1013904223U;
         fixture.weights[i] = 1 << i;
         /* The carry residual is in [-1,1]. This positive panel is
          * deliberately guaranteed a constant-size local window. */
         fixture.fees[i] = accumulatedfee+(int)(state%3)-1;
         accumulatedfee += fixture.fees[i];
      }
      /* Keep every declared weight within the selected capacity, as required
       * by this deliberately bounded source recognizer. */
      if( fixture.weights[fixture.n-1] > fixture.capacity )
         fixture.capacity = fixture.weights[fixture.n-1];
      fixture.fees[fixture.n-1] += 10000000;
      makeModel(&fixture, (t%2) != 0, (t%3) == 0, 1, 0);
      model.scip = scip;
      model.vars = SCIPgetOrigVars(scip);
      model.ncols = SCIPgetNOrigVars(scip);
      cr_assert(rbCapture(&model, source, SCIPgetOrigConss(scip), SCIPgetNOrigConss(scip), FALSE));
      if( rbCapacity(&model, source, 0) )
      {
         ++accepted;
         cr_assert_eq(model.best, originalOracle(&fixture, -1, -1), "fixture %d", t);
         cr_assert(rbAttains(&model, source));
      }
      free(source);
   }
   cr_assert_eq(accepted, 60);
}

static SCIP_DECL_CONSENFOLP(testGlobalEnfolp)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSENFOPS(testGlobalEnfops)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSCHECK(testGlobalCheck)
{
   /* The nominal resource winner 200 uses both bits3 and6 and violates
    * this row-free feasibility rule. */
   *result = sol != NULL && SCIPgetSolVal(scip, sol, bits[3]) + SCIPgetSolVal(scip, sol, bits[6]) > 1.5
      ? SCIP_INFEASIBLE : SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSLOCK(testGlobalLock)
{
   return SCIP_OKAY;
}

Test(resourceband, unknown_row_free_checker_refuses)
{
   FIXTURE fixture = powerFixture();
   SCIP_CONSHDLR* handler;
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   SCIP_CALL( SCIPincludeConshdlrBasic(scip, &handler, "test-global-owner", "unmodeled global checker",
      0, 0, 0, FALSE, testGlobalEnfolp, testGlobalEnfops, testGlobalCheck, testGlobalLock, NULL) );
   refuses();
}

Test(resourceband, countsols_mode_refuses_optimum_fixing)
{
   FIXTURE fixture = powerFixture();
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   SCIP_CALL( SCIPsetBoolParam(scip, "constraints/countsols/active", TRUE) );
   refuses();
}

/* Add and eliminate a nonoriginal bounded coordinate before the producer.
 * Its retained bound restricts the active cube even though the final active
 * variable and explicit-row arrays again have the original sizes. */
static SCIP_DECL_PRESOLEXEC(addBoundedInactiveOwner)
{
   SCIP_VAR* extra;
   SCIP_VAR* selected[2];
   SCIP_VAR* linkvars[3];
   SCIP_CONS* link;
   SCIP_Real linkcoefficients[3] = {1, -1, -1};
   SCIP_Real coefficients[2] = {1, 1};
   SCIP_Bool infeasible;
   SCIP_Bool aggregated;
   *result = SCIP_DIDNOTRUN;
   if( nrounds != 0 ) return SCIP_OKAY;
   SCIP_CALL( SCIPgetTransformedVar(scip, bits[3], &selected[0]) );
   SCIP_CALL( SCIPgetTransformedVar(scip, bits[6], &selected[1]) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &extra, "hidden-bounded-owner", 0, 1, 0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, extra) );
   linkvars[0] = extra;
   linkvars[1] = selected[0];
   linkvars[2] = selected[1];
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &link, "hidden-extra-link", 3, linkvars, linkcoefficients, 0, 0) );
   SCIP_CALL( SCIPaddCons(scip, link) );
   SCIP_CALL( SCIPmultiaggregateVar(scip, extra, 2, selected, coefficients, 0, &infeasible, &aggregated) );
   cr_assert_not(infeasible);
   cr_assert(aggregated);
   SCIP_CALL( SCIPdelCons(scip, link) );
   SCIP_CALL( SCIPreleaseCons(scip, &link) );
   SCIP_CALL( SCIPreleaseVar(scip, &extra) );
   cr_assert_gt(SCIPgetNFixedVars(scip), 0);
   cr_assert_eq(SCIPgetNVars(scip), SCIPgetNOrigVars(scip));
   ++*naggrvars;
   ++*ndelconss;
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

Test(resourceband, bounded_inactive_extra_owner_refuses)
{
   FIXTURE fixture = powerFixture();
   SCIP_PRESOL* presolver;
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   SCIP_CALL( SCIPincludePresolBasic(scip, &presolver, "test-hidden-extra", "install bounded inactive owner",
      200000000, 1, SCIP_PRESOLTIMING_FAST, addBoundedInactiveOwner, NULL) );
   refuses();
}

Test(resourceband, four_distinct_minimum_resources_decline_three_candidate_gate)
{
   FIXTURE fixture = powerFixture();
   RB_MODEL model = {0};
   RB_SOURCE* source = calloc(1, sizeof(*source));
   int i;
   cr_assert_not_null(source);
   fixture.center = 0;
   fixture.fees[0] = -1;
   fixture.fees[1] = -4;
   fixture.fees[2] = -16;
   for( i = 3; i < fixture.n; ++i ) fixture.fees[i] = 100000000;
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   model.scip = scip;
   model.vars = SCIPgetOrigVars(scip);
   model.ncols = SCIPgetNOrigVars(scip);
   cr_assert(rbCapture(&model, source, SCIPgetOrigConss(scip), SCIPgetNOrigConss(scip), FALSE));
   cr_assert_eq(originalOracle(&fixture, -1, -1), 0);
   cr_assert_not(rbCapacity(&model, source, 0));
   cr_assert_gt(model.hi-model.lo, 2);
   free(source);
   refuses();
}

Test(resourceband, shared_work_exhaustion_cannot_capture_proof)
{
   FIXTURE fixture = powerFixture();
   RB_MODEL model = {0};
   RB_SOURCE* source = calloc(1, sizeof(*source));
   cr_assert_not_null(source);
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   model.scip = scip;
   model.vars = SCIPgetOrigVars(scip);
   model.ncols = SCIPgetNOrigVars(scip);
   model.work = RB_WORK-2;
   cr_assert_not(rbCapture(&model, source, SCIPgetOrigConss(scip), SCIPgetNOrigConss(scip), FALSE));
   cr_assert_gt(model.work, RB_WORK);
   free(source);
}

Test(resourceband, equality_capacity_requires_and_attains_both_sides)
{
   FIXTURE fixture = powerFixture();
   fixture.center = 512;
   fixture.fees[9] = 0;
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   SCIP_CALL( SCIPchgLhsLinear(scip, capacityrow, fixture.capacity) );
   enabledSolve(-262144);
   cr_assert_gt(featureFixes(), 0);
}

Test(resourceband, fractional_source_coefficient_refuses)
{
   FIXTURE fixture = powerFixture();
   SCIP_EXPR* expression;
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   expression = SCIPgetExprNonlinear(costrow);
   cr_assert_str_eq(SCIPexprhdlrGetName(SCIPexprGetHdlr(expression)), "sum");
   SCIPsetConstantExprSum(expression, 0.5);
   refuses();
}

Test(resourceband, nonintegral_positive_curvature_is_outside_kernel_scope)
{
   FIXTURE fixture = powerFixture();
   RB_MODEL model = {0};
   RB_SOURCE* source = calloc(1, sizeof(*source));
   int i;
   int j;
   cr_assert_not_null(source);
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   model.scip = scip;
   model.vars = SCIPgetOrigVars(scip);
   model.ncols = SCIPgetNOrigVars(scip);
   cr_assert(rbCapture(&model, source, SCIPgetOrigConss(scip), SCIPgetNOrigConss(scip), FALSE));
   /* Every encoded pair remains integral. Together they describe A=1/2,
    * which is a valid rank-one quadratic but outside this integer kernel. */
   for( i = 0; i < model.ncols; ++i )
      for( j = 0; j < model.ncols; ++j ) source->pair[i][j] /= 2;
   cr_assert_not(rbCapacity(&model, source, 0));
   free(source);
}

Test(resourceband, exact_arithmetic_bound_declines_without_fixing)
{
   FIXTURE fixture = powerFixture();
   SCIP_EXPR* expression;
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   expression = SCIPgetExprNonlinear(costrow);
   cr_assert_str_eq(SCIPexprhdlrGetName(SCIPexprGetHdlr(expression)), "sum");
   SCIPsetConstantExprSum(expression, -(SCIP_Real)RB_LIMIT);
   refuses();
}

Test(resourceband, strong_dual_reductions_disabled_refuses_fixing)
{
   FIXTURE fixture = powerFixture();
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   SCIP_CALL( SCIPsetBoolParam(scip, "misc/allowstrongdualreds", FALSE) );
   refuses();
}

static SCIP_DECL_PRESOLEXEC(relaxOriginalBit)
{
   SCIP_VAR* variable;
   SCIP_Bool infeasible;
   *result = SCIP_DIDNOTRUN;
   if( nrounds != 0 ) return SCIP_OKAY;
   SCIP_CALL( SCIPgetTransformedVar(scip, bits[0], &variable) );
   SCIP_CALL( SCIPchgVarType(scip, variable, SCIP_VARTYPE_CONTINUOUS, &infeasible) );
   cr_assert_not(infeasible);
   SCIP_CALL( SCIPchgVarImplType(scip, variable, SCIP_IMPLINTTYPE_WEAK, &infeasible) );
   cr_assert_not(infeasible);
   ++*nchgvartypes;
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

Test(resourceband, weakly_implied_continuous_bit_refuses_integer_proof)
{
   FIXTURE fixture = powerFixture();
   SCIP_PRESOL* presolver;
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   SCIP_CALL( SCIPincludePresolBasic(scip, &presolver, "test-relax-bit", "relax original binary source",
      200000000, 1, SCIP_PRESOLTIMING_FAST, relaxOriginalBit, NULL) );
   refuses();
}


Test(resourceband, zero_scaled_domain_operand_is_still_inspected)
{
   FIXTURE fixture = powerFixture();
   SCIP_EXPR* variable;
   SCIP_EXPR* logarithm;
   SCIP_EXPR* sum;
   SCIP_EXPR* children[2];
   SCIP_Real coefficients[2] = {1, 0};
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   SCIP_CALL( SCIPcreateExprVar(scip, &variable, bits[0], NULL, NULL) );
   SCIP_CALL( SCIPcreateExprLog(scip, &logarithm, variable, NULL, NULL) );
   children[0] = SCIPgetExprNonlinear(costrow);
   children[1] = logarithm;
   SCIP_CALL( SCIPcreateExprSum(scip, &sum, 2, children, coefficients, 0, NULL, NULL) );
   SCIP_CALL( SCIPchgExprNonlinear(scip, costrow, sum) );
   SCIP_CALL( SCIPreleaseExpr(scip, &sum) );
   SCIP_CALL( SCIPreleaseExpr(scip, &logarithm) );
   SCIP_CALL( SCIPreleaseExpr(scip, &variable) );
   /* The parser must decline before simplification can drop the zero term. */
   {
      RB_MODEL model = {0};
      RB_SOURCE* source = calloc(1, sizeof(*source));
      cr_assert_not_null(source);
      model.scip = scip;
      model.vars = SCIPgetOrigVars(scip);
      model.ncols = SCIPgetNOrigVars(scip);
      cr_assert_not(rbCapture(&model, source, SCIPgetOrigConss(scip), SCIPgetNOrigConss(scip), FALSE));
      free(source);
   }
}

/* A zero coefficient does not bound the native evaluation of its child. */
static SCIP_EXPR* overflowingSumChain(SCIP_VAR* variable)
{
   SCIP_EXPR* child;
   SCIP_Real coefficient = (SCIP_Real)RB_LIMIT;
   int i;
   /* Keep a variable in the chain so simplification never has to create
    * an infinity-valued literal before the witness guard runs. */
   SCIP_CALL( SCIPcreateExprVar(scip, &child, variable, NULL, NULL) );
   for( i = 0; i < 30; ++i )
   {
      SCIP_EXPR* parent;
      SCIP_CALL( SCIPcreateExprSum(scip, &parent, 1, &child, &coefficient, 0, NULL, NULL) );
      SCIP_CALL( SCIPreleaseExpr(scip, &child) );
      child = parent;
   }
   return child;
}

static int rawWitnessFixes;
static SCIP_RESULT rawWitnessResult;

static SCIP_DECL_PRESOLEXEC(checkRawWitnessPublication)
{
   RB_MODEL model = {0};
   RB_SOURCE* source;
   SCIP_EXPR* expression;
   int64_t value;
   int fixes = 0;
   int other = 0;
   *result = SCIP_DIDNOTRUN;
   if( nrounds != 0 ) return SCIP_OKAY;
   model.scip = scip;
   model.vars = SCIPgetOrigVars(scip);
   model.ncols = SCIPgetNOrigVars(scip);
   source = calloc(1, sizeof(*source));
   cr_assert_not_null(source);
   /* The finite polynomial certificate is valid; only the raw expression's
    * numerical scope is unsupported. It must not reach publication. */
   cr_assert(rbCapture(&model, source, SCIPgetOrigConss(scip), SCIPgetNOrigConss(scip), FALSE));
   cr_assert(rbCapacity(&model, source, 0));
   cr_assert(rbAttains(&model, source));
   cr_assert_eq(model.best, -40000);
   expression = SCIPgetExprNonlinear(costrow);
   cr_assert_not(rbEvaluateWitness(&model, model.vars,
      source->epi, expression, 0, &value));
   free(source);
   SCIP_CALL( rbExec(scip, SCIPfindPresol(scip, RB_NAME), 0, SCIP_PRESOLTIMING_FAST,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      &fixes, &other, &other, &other, &other, &other, &other, &other, &other, &other, &rawWitnessResult) );
   rawWitnessFixes = fixes;
   cr_assert_eq(fixes, 0);
   cr_assert_eq(rawWitnessResult, SCIP_DIDNOTFIND);
   return SCIP_OKAY;
}

static void rawWitnessRefusal(void)
{
   FIXTURE fixture = powerFixture();
   SCIP_PRESOL* presolver;
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   rawWitnessFixes = -1;
   rawWitnessResult = SCIP_DIDNOTRUN;
   {
      SCIP_EXPR* hidden = overflowingSumChain(bits[3]);
      SCIP_SOL* point;
      SCIP_EXPR* wrapped;
      SCIP_EXPR* children[2] = {SCIPgetExprNonlinear(costrow), hidden};
      SCIP_Real coefficients[2] = {1, 0};
      SCIP_CALL( SCIPcreateOrigSol(scip, &point, NULL) );
      SCIP_CALL( SCIPsetSolVal(scip, point, bits[3], 1.0) );
      SCIP_CALL( SCIPevalExpr(scip, hidden, point, 0) );
      SCIP_CALL( SCIPfreeSol(scip, &point) );
      cr_assert_eq(SCIPexprGetEvalValue(hidden), SCIP_INVALID);
      SCIP_CALL( SCIPcreateExprSum(scip, &wrapped, 2, children, coefficients, 0, NULL, NULL) );
      SCIP_CALL( SCIPchgExprNonlinear(scip, costrow, wrapped) );
      SCIP_CALL( SCIPreleaseExpr(scip, &wrapped) );
      SCIP_CALL( SCIPreleaseExpr(scip, &hidden) );
   }
   SCIP_CALL( SCIPincludePresolBasic(scip, &presolver, "test-raw-witness",
      "exercise raw source evaluation before resource fixing", 200000000, 1,
      SCIP_PRESOLTIMING_FAST, checkRawWitnessPublication, NULL) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/resourceband/enabled", TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(rawWitnessFixes, 0);
   cr_assert_eq(featureFixes(), 0);
}

Test(resourceband, zero_scaled_original_overflow_cannot_publish) { rawWitnessRefusal(); }

Test(resourceband, transformed_witness_checks_all_raw_children)
{
   FIXTURE fixture = powerFixture();
   RB_MODEL model = {0};
   RB_SOURCE* source = calloc(1, sizeof(*source));
   SCIP_VAR* transformed[RB_COLS];
   SCIP_CONS* row;
   SCIP_EXPR* hidden;
   SCIP_EXPR* wrapped;
   SCIP_EXPR* children[2];
   SCIP_Real coefficients[2] = {1, 0};
   int64_t value;
   int i;
   cr_assert_not_null(source);
   makeModel(&fixture, FALSE, FALSE, 1, 0);
   model.scip = scip;
   model.vars = SCIPgetOrigVars(scip);
   model.ncols = SCIPgetNOrigVars(scip);
   cr_assert(rbCapture(&model, source, SCIPgetOrigConss(scip), SCIPgetNOrigConss(scip), FALSE));
   cr_assert(rbCapacity(&model, source, 0));
   SCIP_CALL( SCIPtransformProb(scip) );
   for( i = 0; i < model.ncols; ++i )
      SCIP_CALL( SCIPgetTransformedVar(scip, model.vars[i], &transformed[i]) );
   SCIP_CALL( SCIPgetTransformedCons(scip, costrow, &row) );
   cr_assert(rbEvaluateWitness(&model, transformed, source->epi, SCIPgetExprNonlinear(row), 0, &value));
   cr_assert_eq(value, 0);
   /* A detached expression avoids changing nonlinear owner's initialized
    * child bookkeeping. It exercises the transformed-variable witness map. */
   hidden = overflowingSumChain(transformed[rbColumn(&model, bits[3])]);
   children[0] = SCIPgetExprNonlinear(row);
   children[1] = hidden;
   SCIP_CALL( SCIPcreateExprSum(scip, &wrapped, 2, children, coefficients, 0, NULL, NULL) );
   cr_assert_not(rbEvaluateWitness(&model, transformed, source->epi, wrapped, 0, &value));
   SCIP_CALL( SCIPreleaseExpr(scip, &wrapped) );
   SCIP_CALL( SCIPreleaseExpr(scip, &hidden) );
   free(source);
}
