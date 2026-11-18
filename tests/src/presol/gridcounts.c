/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */

/**@file gridcounts.c
 * @brief correctness and refusal contracts for the grid-count presolver
 */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/expr_log.h"
#include "scip/expr_product.h"
#include "scip/expr_sum.h"
#include "scip/expr_var.h"
#include <stdint.h>
#include "scip/struct_scip.h"
#include "scip/struct_primal.h"

/* Deterministic refusal at the feature's scratch allocation boundary. The
 * normal path still uses the actual corrected SCIP buffer owner. */
static int pairallocations;
static int failpairallocation;

static SCIP_RETCODE allocatePairs(SCIP* owner, int64_t** pairs, int count)
{
   if( ++pairallocations == failpairallocation )
   {
      *pairs = NULL;
      return SCIP_NOMEMORY;
   }
   return SCIPallocClearBufferArray(owner, pairs, count);
}

static SCIP_Bool failcreatesol;

static SCIP_RETCODE createProbeSol(SCIP* owner, SCIP_SOL** sol, SCIP_HEUR* heur)
{
   if( failcreatesol )
   {
      /* An unusable non-NULL output models the constructor's partial-output
       * failure contract. The feature must not pass this to SCIPfreeSol. */
      *sol = (SCIP_SOL*)owner;
      return SCIP_NOMEMORY;
   }
   return SCIPcreateSol(owner, sol, heur);
}

#pragma push_macro("SCIPcreateSol")
#undef SCIPcreateSol
#define SCIPcreateSol(owner, sol, heur) createProbeSol(owner, sol, heur)
#pragma push_macro("SCIPallocClearBufferArray")
#undef SCIPallocClearBufferArray
#define SCIPallocClearBufferArray(owner, pairs, count) allocatePairs(owner, pairs, count)
#include "scip/presol_gridcounts.c"
#pragma pop_macro("SCIPallocClearBufferArray")
#pragma pop_macro("SCIPcreateSol")
#include "include/scip_test.h"

static SCIP_DECL_PRICERREDCOST(emptyPricing)
{
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

static SCIP_Bool objectivechanged;

static SCIP_DECL_PRESOLEXEC(changeObjective)
{
   SCIP_VAR* var;
   *result = SCIP_DIDNOTFIND;
   if( objectivechanged )
      return SCIP_OKAY;
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[0], &var) );
   SCIP_CALL( SCIPchgVarObj(scip, var, -100.0) );
   objectivechanged = TRUE;
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

static SCIP* scip;

static void setup(void)
{
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   if( SCIPfindPresol(scip, "gridcounts") == NULL )
      SCIP_CALL( SCIPincludePresolGridcounts(scip) );
   /* Potts elimination also solves these assignment models; keep it out so that gridcounts is tested alone. */
   if( SCIPfindPresol(scip, "pottselimination") != NULL )
      SCIP_CALL( SCIPsetBoolParam(scip, "presolving/pottselimination/enabled", FALSE) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "gridcounts-test") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
}

static void teardown(void)
{
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

TestSuite(gridcounts, .init = setup, .fini = teardown);

/* A deliberately permuted common grid: row order in the model supplies no
 * information about the recognized position order. */
static void createModel(SCIP* owner, int nrows, int ngroups, const int* a, const int* b, const int* c, int badpair)
{
   SCIP_VAR* vars[40];
   SCIP_VAR* epi;
   SCIP_EXPR* exprs[600];
   SCIP_EXPR* expression;
   SCIP_Real coefs[600];
   SCIP_CONS* cons;
   int nterms = 0;
   int i;
   int j;
   int g;
   cr_assert_leq(nrows * ngroups, 40);

   for( i = 0; i < nrows * ngroups; ++i )
   {
      char name[32];
      (void)SCIPsnprintf(name, sizeof(name), "x%d", i);
      SCIP_CALL( SCIPcreateVarBasic(owner, &vars[i], name, 0.0, 1.0, 0.0, SCIP_VARTYPE_BINARY) );
      SCIP_CALL( SCIPaddVar(owner, vars[i]) );
   }
   SCIP_CALL( SCIPcreateVarBasic(owner, &epi, "epigraph", -SCIPinfinity(owner), SCIPinfinity(owner),
      1.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(owner, epi) );
   for( i = 0; i < nrows; ++i )
   {
      SCIP_Real rowcoefs[16];
      for( g = 0; g < ngroups; ++g )
         rowcoefs[g] = 1.0;
      SCIP_CALL( SCIPcreateConsBasicLinear(owner, &cons, "assignment", ngroups,
         &vars[i * ngroups], rowcoefs, 1.0, 1.0) );
      SCIP_CALL( SCIPaddCons(owner, cons) );
      SCIP_CALL( SCIPreleaseCons(owner, &cons) );
   }
   for( g = 0; g < ngroups; ++g )
   {
      for( i = 0; i < nrows; ++i )
      {
         if( c[g] != 0 )
         {
            SCIP_CALL( SCIPcreateExprVar(owner, &exprs[nterms], vars[i * ngroups + g], NULL, NULL) );
            coefs[nterms++] = c[g];
         }
         for( j = i + 1; j < nrows; ++j )
         {
            SCIP_EXPR* children[2];
            int positioni = (i + 1) % nrows;
            int positionj = (j + 1) % nrows;
            int weight = a[g] * abs(positioni - positionj) + b[g];
            if( g == 0 && i == 0 && j == 1 )
               weight += badpair;
            SCIP_CALL( SCIPcreateExprVar(owner, &children[0], vars[i * ngroups + g], NULL, NULL) );
            SCIP_CALL( SCIPcreateExprVar(owner, &children[1], vars[j * ngroups + g], NULL, NULL) );
            SCIP_CALL( SCIPcreateExprProduct(owner, &exprs[nterms], 2, children, 1.0, NULL, NULL) );
            coefs[nterms++] = weight;
            SCIP_CALL( SCIPreleaseExpr(owner, &children[0]) );
            SCIP_CALL( SCIPreleaseExpr(owner, &children[1]) );
         }
      }
   }
   SCIP_CALL( SCIPcreateExprVar(owner, &exprs[nterms], epi, NULL, NULL) );
   coefs[nterms++] = -1.0;
   SCIP_CALL( SCIPcreateExprSum(owner, &expression, nterms, exprs, coefs, -7.0, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(owner, &cons, "epigraph", expression, -SCIPinfinity(owner), 0.0) );
   SCIP_CALL( SCIPaddCons(owner, cons) );
   SCIP_CALL( SCIPreleaseCons(owner, &cons) );
   SCIP_CALL( SCIPreleaseExpr(owner, &expression) );
   for( i = 0; i < nterms; ++i )
      SCIP_CALL( SCIPreleaseExpr(owner, &exprs[i]) );
   for( i = 0; i < nrows * ngroups; ++i )
      SCIP_CALL( SCIPreleaseVar(owner, &vars[i]) );
   SCIP_CALL( SCIPreleaseVar(owner, &epi) );
}

static SCIP_Bool certificate(SCIP* owner, int64_t* value)
{
   GRID grid;
   SCIP_Bool accepted;
   memset(&grid, 0, sizeof(grid));
   grid.vars = SCIPgetOrigVars(owner);
   grid.nvars = SCIPgetNOrigVars(owner);
   SCIP_CALL( SCIPallocClearBufferArray(owner, &grid.pairs, grid.nvars * grid.nvars) );
   accepted = recognize(owner, &grid) && construct(&grid, value);
   SCIPfreeBufferArray(owner, &grid.pairs);
   return accepted;
}

Test(gridcounts, matches_exhaustive_assignments)
{
   const int a[] = {2, 1, 0};
   const int b[] = {1, 3, 4};
   const int c[] = {-3, 4, -1};
   int64_t value;
   int64_t best = EXACTLIMIT;
   int assignment;
   createModel(scip, 5, 3, a, b, c, 0);
   cr_assert(certificate(scip, &value));
   for( assignment = 0; assignment < 243; ++assignment )
   {
      int groups[5];
      int state = assignment;
      int64_t cost = -7;
      int i;
      int j;
      for( i = 0; i < 5; ++i )
      {
         groups[i] = state % 3;
         state /= 3;
         cost += c[groups[i]];
      }
      for( i = 0; i < 5; ++i )
         for( j = i + 1; j < 5; ++j )
            if( groups[i] == groups[j] )
               cost += a[groups[i]] * abs((i + 1) % 5 - (j + 1) % 5) + b[groups[i]];
      if( cost < best )
         best = cost;
   }
   cr_assert_eq(value, best);
}

Test(gridcounts, constant_cliques_and_two_positions)
{
   const int a[] = {0, 0};
   const int b[] = {3, 2};
   const int c[] = {-5, 1};
   int64_t value;
   createModel(scip, 2, 2, a, b, c, 0);
   cr_assert(certificate(scip, &value));
   cr_assert_eq(value, -14);
}

Test(gridcounts, rejects_non_grid_weights)
{
   const int a[] = {1, 2};
   const int b[] = {1, 1};
   const int c[] = {0, 0};
   int64_t value;
   createModel(scip, 5, 2, a, b, c, 1);
   cr_assert_not(certificate(scip, &value));
}

Test(gridcounts, rejects_additional_constraint)
{
   const int a[] = {1, 2};
   const int b[] = {1, 1};
   const int c[] = {0, 0};
   SCIP_CONS* cons;
   SCIP_VAR* var;
   SCIP_Real coef = 1.0;
   int64_t value;
   createModel(scip, 4, 2, a, b, c, 0);
   var = SCIPgetOrigVars(scip)[0];
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "extra", 1, &var, &coef, 0.0, 0.0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   cr_assert_not(certificate(scip, &value));
}

Test(gridcounts, rejects_domain_restriction_under_zero)
{
   const int a[] = {1, 2};
   const int b[] = {1, 1};
   const int c[] = {0, 0};
   SCIP_EXPR* var;
   SCIP_EXPR* logarithm;
   SCIP_EXPR* product;
   SCIP_EXPR* sum;
   SCIP_CONS* cons;
   int64_t value;
   createModel(scip, 4, 2, a, b, c, 0);
   cons = SCIPgetOrigConss(scip)[4];
   sum = SCIPgetExprNonlinear(cons);
   SCIP_CALL( SCIPcreateExprVar(scip, &var, SCIPgetOrigVars(scip)[0], NULL, NULL) );
   SCIP_CALL( SCIPcreateExprLog(scip, &logarithm, var, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprProduct(scip, &product, 1, &logarithm, 0.0, NULL, NULL) );
   SCIP_CALL( SCIPappendExprSumExpr(scip, sum, product, 1.0) );
   cr_assert_not(certificate(scip, &value));
   SCIP_CALL( SCIPreleaseExpr(scip, &product) );
   SCIP_CALL( SCIPreleaseExpr(scip, &logarithm) );
   SCIP_CALL( SCIPreleaseExpr(scip, &var) );
}

Test(gridcounts, refuses_exact_arithmetic_overflow)
{
   int64_t value;
   cr_assert_not(exactAdd(EXACTLIMIT, 1, &value));
   cr_assert_not(exactAdd(-EXACTLIMIT, -1, &value));
   cr_assert_not(exactMul(EXACTLIMIT, 2, &value));
   cr_assert(exactMul(EXACTLIMIT, 0, &value));
   cr_assert_eq(value, 0);
}

Test(gridcounts, integration_and_default_on)
{
   const int a[] = {1, 2};
   const int b[] = {1, 1};
   const int c[] = {0, 0};
   SCIP_Bool enabled;
   createModel(scip, 5, 2, a, b, c, 0);
   SCIP_CALL( SCIPgetBoolParam(scip, "presolving/gridcounts/enabled", &enabled) );
   cr_assert(enabled);
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), 3.0);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "gridcounts")), 11);
}

/* Solve the model in a separate instance and return its optimal point, epigraph last. */
static void optimalPoint(int nrows, int ngroups, const int* a, const int* b, const int* c, SCIP_Real* values)
{
   SCIP* other;
   int i;
   SCIP_CALL( SCIPcreate(&other) );
   SCIP_CALL( SCIPincludeDefaultPlugins(other) );
   SCIP_CALL( SCIPcreateProbBasic(other, "gridcounts-reference") );
   SCIP_CALL( SCIPsetIntParam(other, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetBoolParam(other, "presolving/gridcounts/enabled", FALSE) );
   createModel(other, nrows, ngroups, a, b, c, 0);
   SCIP_CALL( SCIPsolve(other) );
   cr_assert_eq(SCIPgetStatus(other), SCIP_STATUS_OPTIMAL);
   for( i = 0; i < SCIPgetNOrigVars(other); ++i )
      values[i] = SCIPgetSolVal(other, SCIPgetBestSol(other), SCIPgetOrigVars(other)[i]);
   SCIP_CALL( SCIPfree(&other) );
}

/* Supply the optimal assignment with the epigraph at m + delta. SCIP accepts delta = -5e-7, since the
 * epigraph row is violated by less than the feasibility tolerance. */
static SCIP_Bool fixesWithIncumbent(SCIP_Real delta)
{
   const int a[] = {1, 2};
   const int b[] = {1, 1};
   const int c[] = {0, 0};
   SCIP_Real values[11];
   SCIP_SOL* sol;
   SCIP_Bool stored;
   int i;
   optimalPoint(5, 2, a, b, c, values);
   cr_assert_eq(values[10], 3.0);
   values[10] += delta;
   createModel(scip, 5, 2, a, b, c, 0);
   SCIP_CALL( SCIPcreateSol(scip, &sol, NULL) );
   for( i = 0; i < 11; ++i )
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPgetOrigVars(scip)[i], values[i]) );
   SCIP_CALL( SCIPaddSolFree(scip, &sol, &stored) );
   cr_assert(stored);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPgetSolOrigObj(scip, SCIPgetBestSol(scip)), delta < 0 ? 3.0 + delta : 3.0);
   return SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "gridcounts")) > 0;
}

Test(gridcounts, refuses_supplied_incumbent_below_optimum)
{
   cr_assert_not(fixesWithIncumbent(-5e-7));
}

/* An incumbent above the optimum does not block publication: the stored witness becomes the best solution. */
Test(gridcounts, incumbent_above_optimum_still_fixes)
{
   cr_assert(fixesWithIncumbent(0.5));
}

/* SCIP keeps the supplied copy of the optimum and does not store the equal witness; it is still the witness. */
Test(gridcounts, incumbent_at_optimum_still_fixes)
{
   cr_assert(fixesWithIncumbent(0.0));
}

Test(gridcounts, refuses_incomplete_column_set)
{
   const int a[] = {1, 2};
   const int b[] = {1, 1};
   const int c[] = {0, 0};
   SCIP_PRICER* pricer;
   createModel(scip, 5, 2, a, b, c, 0);
   SCIP_CALL( SCIPincludePricerBasic(scip, &pricer, "test-pricing", "incomplete column set",
      0, FALSE, emptyPricing, NULL, NULL) );
   SCIP_CALL( SCIPactivatePricer(scip, pricer) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/gridcounts/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPgetNActivePricers(scip), 1);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "gridcounts")), 0);
}

Test(gridcounts, refuses_disabled_source_constraint)
{
   const int a[] = {1, 2};
   const int b[] = {1, 1};
   const int c[] = {0, 0};
   SCIP_CONS* transformedcons;
   createModel(scip, 5, 2, a, b, c, 0);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/gridcounts/enabled", TRUE) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip, SCIPgetOrigConss(scip)[0], &transformedcons) );
   SCIP_CALL( SCIPdisableCons(scip, transformedcons) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "gridcounts")), 0);
}

Test(gridcounts, refuses_weakened_live_assignment)
{
   const int a[] = {1, 2};
   const int b[] = {1, 1};
   const int c[] = {0, 0};
   SCIP_CONS* transformedcons;
   int i;
   createModel(scip, 5, 2, a, b, c, 0);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/gridcounts/enabled", TRUE) );
   SCIP_CALL( SCIPtransformProb(scip) );
   for( i = 0; i < 5; ++i )
   {
      SCIP_CALL( SCIPgetTransformedCons(scip, SCIPgetOrigConss(scip)[i], &transformedcons) );
      SCIP_CALL( SCIPchgLhsLinear(scip, transformedcons, 0.0) );
      SCIP_CALL( SCIPchgRhsLinear(scip, transformedcons, 2.0) );
   }
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "gridcounts")), 0);
}

Test(gridcounts, refuses_changed_live_objective)
{
   const int a[] = {1, 2};
   const int b[] = {1, 1};
   const int c[] = {0, 0};
   createModel(scip, 5, 2, a, b, c, 0);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/gridcounts/enabled", TRUE) );
   objectivechanged = FALSE;
   SCIP_CALL( SCIPincludePresolBasic(scip, NULL, "change-objective", "exercise legal live objective changes",
      101000000, 1, SCIP_PRESOLTIMING_FAST, changeObjective, NULL) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert(objectivechanged);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "gridcounts")), 0);
}

Test(gridcounts, refuses_hidden_clique_conflicting_with_attainer)
{
   const int a[] = {1, 2};
   const int b[] = {1, 1};
   const int c[] = {0, 0};
   SCIP_VAR* clique[2];
   SCIP_Bool infeasible;
   createModel(scip, 5, 2, a, b, c, 0);
   SCIP_CALL( SCIPtransformProb(scip) );
   /* The ordinary count attainer selects these two group-zero variables.
    * Reversing the block order remains feasible and has the same optimum3. */
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[2], &clique[0]) );
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[4], &clique[1]) );
   SCIP_CALL( SCIPaddClique(scip, clique, NULL, 2, FALSE, &infeasible, NULL) );
   cr_assert_not(infeasible);
   cr_assert_gt(SCIPgetNCliques(scip), 0);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/gridcounts/enabled", TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), 3.0);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "gridcounts")), 0);
}

Test(gridcounts, refuses_hidden_implication_on_epigraph)
{
   const int a[] = {1, 2};
   const int b[] = {1, 1};
   const int c[] = {0, 0};
   SCIP_VAR* antecedent;
   SCIP_VAR* epigraph;
   SCIP_Bool infeasible;
   createModel(scip, 5, 2, a, b, c, 0);
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[4], &antecedent) );
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[10], &epigraph) );
   SCIP_CALL( SCIPaddVarImplication(scip, antecedent, TRUE, epigraph, SCIP_BOUNDTYPE_LOWER,
      100.0, &infeasible, NULL) );
   cr_assert_not(infeasible);
   cr_assert_gt(SCIPvarGetNImpls(antecedent, TRUE), 0);
   cr_assert(SCIPisInfinity(scip, -SCIPvarGetLbGlobal(epigraph)));
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/gridcounts/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "gridcounts")), 0);
}

Test(gridcounts, copied_eligible_models_are_refused_with_switch_enabled)
{
   const int a[] = {1, 2};
   const int b[] = {1, 1};
   const int c[] = {0, 0};
   SCIP* copies[3] = {NULL, NULL, NULL};
   SCIP_Bool valid;
   SCIP_Bool enabled;
   int64_t value;
   int i;

   createModel(scip, 5, 2, a, b, c, 0);
   SCIP_CALL( SCIPsetIntParam(scip, "lp/threads", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "parallel/maxnthreads", 1) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/gridcounts/maxrounds", 1) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/gridcounts/enabled", TRUE) );
   SCIP_CALL( SCIPsetLongintParam(scip, "limits/nodes", 0) );
   cr_assert_eq(SCIPgetSubscipDepth(scip), 0);

   /* Ordinary copies carry both the plugin-copy marker and positive depth. */
   SCIP_CALL( SCIPcreate(&copies[0]) );
   SCIP_CALL( SCIPcopyOrig(scip, copies[0], NULL, NULL, "original-copy", FALSE, FALSE, FALSE, &valid) );
   cr_assert(valid);
   cr_assert_eq(SCIPgetSubscipDepth(copies[0]), 1);

   /* Plugin/parameter copying followed by fresh problem creation has depth0.
    * Copying enabled=TRUE must not clear the private plugin-copy marker. */
   SCIP_CALL( SCIPcreate(&copies[1]) );
   SCIP_CALL( SCIPcopyPlugins(scip, copies[1], FALSE, FALSE, TRUE, FALSE, TRUE, FALSE,
      FALSE, FALSE, TRUE, FALSE, TRUE, TRUE, FALSE, FALSE, TRUE, FALSE, FALSE, TRUE, TRUE, TRUE, &valid) );
   cr_assert(valid);
   SCIP_CALL( SCIPcopyParamSettings(scip, copies[1]) );
   SCIP_CALL( SCIPcreateProbBasic(copies[1], "fresh-problem-after-plugin-copy") );
   createModel(copies[1], 5, 2, a, b, c, 0);
   cr_assert_eq(SCIPgetSubscipDepth(copies[1]), 0);

   /* Separately loaded plugins have no copy marker; copied problem data sets
    * the public depth, which must independently prevent feature work. */
   SCIP_CALL( SCIPcreate(&copies[2]) );
   SCIP_CALL( SCIPincludeDefaultPlugins(copies[2]) );
   if( SCIPfindPresol(copies[2], "gridcounts") == NULL )
      SCIP_CALL( SCIPincludePresolGridcounts(copies[2]) );
   SCIP_CALL( SCIPcopyParamSettings(scip, copies[2]) );
   {
      SCIP_HASHMAP* varmap;
      SCIP_HASHMAP* consmap;
      SCIP_CALL( SCIPhashmapCreate(&varmap, SCIPblkmem(copies[2]), 11) );
      SCIP_CALL( SCIPhashmapCreate(&consmap, SCIPblkmem(copies[2]), 6) );
      SCIP_CALL( SCIPcopyOrigProb(scip, copies[2], varmap, consmap, "independent-plugins") );
      SCIP_CALL( SCIPcopyOrigVars(scip, copies[2], varmap, consmap, NULL, NULL, 0) );
      SCIP_CALL( SCIPcopyOrigConss(scip, copies[2], varmap, consmap, FALSE, &valid) );
      cr_assert(valid);
      SCIPhashmapFree(&consmap);
      SCIPhashmapFree(&varmap);
   }
   cr_assert_eq(SCIPgetSubscipDepth(copies[2]), 1);

   for( i = 0; i < 3; ++i )
   {
      SCIP_CALL( SCIPgetBoolParam(copies[i], "presolving/gridcounts/enabled", &enabled) );
      cr_assert(enabled, "copy route %d", i);
      cr_assert_eq(SCIPgetNOrigVars(copies[i]), 11);
      cr_assert_eq(SCIPgetNOrigConss(copies[i]), 6);
      /* The mathematical source is otherwise admitted and has optimum3. */
      cr_assert(certificate(copies[i], &value), "copy route %d", i);
      cr_assert_eq(value, 3);
      SCIP_CALL( SCIPsolve(copies[i]) );
      cr_expect_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(copies[i], "gridcounts")), 0, "copy route %d", i);
      cr_expect_eq(SCIPgetNVars(copies[i]), 11, "copy route %d", i);
      cr_expect_eq(SCIPgetNSols(copies[i]), 0, "copy route %d", i);
      SCIP_CALL( SCIPfree(&copies[i]) );
   }
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_DEFAULT, TRUE) );
   SCIP_CALL( SCIPsetLongintParam(scip, "limits/nodes", 1) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_expect_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "gridcounts")), 11);
   cr_expect_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_expect_eq(SCIPgetPrimalbound(scip), 3.0);
   cr_expect_eq(SCIPgetNNodes(scip), 0);
}

/* Invoke the owning callback in its legal presolve stage and catch deliberate
 * refusal errors here, so SCIP can still release the native problem normally. */
static int checkaction;
static int targetcheck;
static int checkcalls;
static SCIP_Bool probing;
static SCIP_Bool probed;
static SCIP_RETCODE probecode;
static SCIP_RESULT proberesult;

static SCIP_DECL_CONSENFOLP(probeEnfolp)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSENFOPS(probeEnfops)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSLOCK(probeLock)
{
   return SCIP_OKAY;
}

static SCIP_DECL_CONSCHECK(probeCheck)
{
   *result = SCIP_FEASIBLE;
   if( probing && ++checkcalls == targetcheck )
   {
      if( checkaction == 1 )
         SCIP_CALL( SCIPinterruptSolve(scip) );
      else if( checkaction == 2 )
         return SCIP_ERROR;
      else if( checkaction == 3 )
         *result = SCIP_INFEASIBLE;
   }
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(probeGrid)
{
   size_t used;
   int oldfixed;
   int oldsolutions;
   SCIP_VAR* var;
   int i;
   *result = SCIP_DIDNOTRUN;
   if( probed )
      return SCIP_OKAY;
   probed = TRUE;
   if( checkaction == 4 )
      SCIP_CALL( SCIPinterruptSolve(scip) );
   oldfixed = *nfixedvars;
   oldsolutions = scip->primal->nexistingsols;
   used = BMSgetNUsedBufferMemory(SCIPbuffer(scip));
   probing = TRUE;
   probecode = presolExecGridcounts(scip, SCIPfindPresol(scip, "gridcounts"), nrounds, presoltiming,
      nnewfixedvars, nnewaggrvars, nnewchgvartypes, nnewchgbds, nnewholes,
      nnewdelconss, nnewaddconss, nnewupgdconss, nnewchgcoefs, nnewchgsides,
      nfixedvars, naggrvars, nchgvartypes, nchgbds, naddholes,
      ndelconss, naddconss, nupgdconss, nchgcoefs, nchgsides, &proberesult);
   probing = FALSE;
   cr_expect_eq(BMSgetNUsedBufferMemory(SCIPbuffer(scip)), used);
   cr_expect_eq(*nfixedvars, oldfixed);
   cr_expect_eq(scip->primal->nexistingsols, oldsolutions);
   cr_expect_eq(SCIPgetNVars(scip), SCIPgetNOrigVars(scip));
   for( i = 0; i < SCIPgetNOrigVars(scip); ++i )
   {
      SCIP_CALL( SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[i], &var) );
      cr_expect_eq(SCIPvarGetStatus(var), SCIP_VARSTATUS_LOOSE);
   }
   /* Stop the test after observing the direct callback, before other plugins
    * can change this intentionally unmodified problem. */
   SCIP_CALL( SCIPinterruptSolve(scip) );
   return SCIP_OKAY;
}

static void runProbe(int action, int check)
{
   const int a[] = {1, 2};
   const int b[] = {1, 1};
   const int c[] = {0, 0};
   createModel(scip, 5, 2, a, b, c, 0);
   checkaction = action;
   targetcheck = check;
   checkcalls = 0;
   probing = FALSE;
   probed = FALSE;
   pairallocations = 0;
   failpairallocation = action == 5 ? 2 : 0;
   failcreatesol = action == 6;
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/gridcounts/enabled", TRUE) );
   SCIP_CALL( SCIPincludeConshdlrBasic(scip, NULL, "grid-probe", "exercise complete point checks",
      0, 100000000, 1, FALSE, probeEnfolp, probeEnfops, probeCheck, probeLock, NULL) );
   SCIP_CALL( SCIPincludePresolBasic(scip, NULL, "grid-probe", "observe feature refusal and cleanup",
      101000000, 1, SCIP_PRESOLTIMING_FAST, probeGrid, NULL) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert(probed);
   cr_expect_eq(SCIPgetNSols(scip), 0);
   if( action == 2 )
      cr_expect_eq(probecode, SCIP_ERROR);
   else if( action == 5 || action == 6 )
      cr_expect_eq(probecode, SCIP_NOMEMORY);
   else
      cr_expect_eq(probecode, SCIP_OKAY);
   cr_expect_eq(proberesult, action == 4 ? SCIP_DIDNOTRUN : SCIP_DIDNOTFIND);
   cr_expect_eq(checkcalls, check);
}

Test(gridcounts, stops_before_publication_after_original_check)
{
   runProbe(1, 1);
}

Test(gridcounts, stops_before_publication_after_current_check)
{
   runProbe(1, 2);
}

Test(gridcounts, stopped_entry_does_not_inspect_source)
{
   runProbe(4, 0);
   cr_expect_eq(pairallocations, 0);
}

Test(gridcounts, original_check_error_releases_owned_state)
{
   runProbe(2, 1);
}

Test(gridcounts, current_check_error_releases_owned_state)
{
   runProbe(2, 2);
}

Test(gridcounts, live_allocation_refusal_releases_source_buffer)
{
   runProbe(5, 0);
   cr_expect_eq(pairallocations, 2);
}

Test(gridcounts, original_check_refusal_prevents_fixing)
{
   runProbe(3, 1);
}

Test(gridcounts, current_check_refusal_prevents_fixing)
{
   runProbe(3, 2);
}

Test(gridcounts, refuses_without_strong_dual_permission)
{
   const int a[] = {1, 2};
   const int b[] = {1, 1};
   const int c[] = {0, 0};
   createModel(scip, 5, 2, a, b, c, 0);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/gridcounts/enabled", TRUE) );
   SCIP_CALL( SCIPsetBoolParam(scip, "misc/allowstrongdualreds", FALSE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_expect_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_expect_eq(SCIPgetPrimalbound(scip), 3.0);
   cr_expect_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "gridcounts")), 0);
}

Test(gridcounts, failed_constructor_output_is_not_owned)
{
   runProbe(6, 0);
}
