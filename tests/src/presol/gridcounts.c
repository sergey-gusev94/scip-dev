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
#include "scip/presol_gridcounts.c"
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
static void createModel(int nrows, int ngroups, const int* a, const int* b, const int* c, int badpair)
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
      SCIP_CALL( SCIPcreateVarBasic(scip, &vars[i], name, 0.0, 1.0, 0.0, SCIP_VARTYPE_BINARY) );
      SCIP_CALL( SCIPaddVar(scip, vars[i]) );
   }
   SCIP_CALL( SCIPcreateVarBasic(scip, &epi, "epigraph", -SCIPinfinity(scip), SCIPinfinity(scip),
      1.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, epi) );
   for( i = 0; i < nrows; ++i )
   {
      SCIP_Real rowcoefs[16];
      for( g = 0; g < ngroups; ++g )
         rowcoefs[g] = 1.0;
      SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "assignment", ngroups,
         &vars[i * ngroups], rowcoefs, 1.0, 1.0) );
      SCIP_CALL( SCIPaddCons(scip, cons) );
      SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   }
   for( g = 0; g < ngroups; ++g )
   {
      for( i = 0; i < nrows; ++i )
      {
         if( c[g] != 0 )
         {
            SCIP_CALL( SCIPcreateExprVar(scip, &exprs[nterms], vars[i * ngroups + g], NULL, NULL) );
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
            SCIP_CALL( SCIPcreateExprVar(scip, &children[0], vars[i * ngroups + g], NULL, NULL) );
            SCIP_CALL( SCIPcreateExprVar(scip, &children[1], vars[j * ngroups + g], NULL, NULL) );
            SCIP_CALL( SCIPcreateExprProduct(scip, &exprs[nterms], 2, children, 1.0, NULL, NULL) );
            coefs[nterms++] = weight;
            SCIP_CALL( SCIPreleaseExpr(scip, &children[0]) );
            SCIP_CALL( SCIPreleaseExpr(scip, &children[1]) );
         }
      }
   }
   SCIP_CALL( SCIPcreateExprVar(scip, &exprs[nterms], epi, NULL, NULL) );
   coefs[nterms++] = -1.0;
   SCIP_CALL( SCIPcreateExprSum(scip, &expression, nterms, exprs, coefs, -7.0, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, "epigraph", expression, -SCIPinfinity(scip), 0.0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPreleaseExpr(scip, &expression) );
   for( i = 0; i < nterms; ++i )
      SCIP_CALL( SCIPreleaseExpr(scip, &exprs[i]) );
   for( i = 0; i < nrows * ngroups; ++i )
      SCIP_CALL( SCIPreleaseVar(scip, &vars[i]) );
   SCIP_CALL( SCIPreleaseVar(scip, &epi) );
}

static SCIP_Bool certificate(int64_t* value)
{
   GRID grid;
   SCIP_Bool accepted;
   memset(&grid, 0, sizeof(grid));
   grid.vars = SCIPgetOrigVars(scip);
   grid.nvars = SCIPgetNOrigVars(scip);
   SCIP_CALL( SCIPallocClearBufferArray(scip, &grid.pairs, grid.nvars * grid.nvars) );
   accepted = recognize(scip, &grid) && construct(&grid, value);
   SCIPfreeBufferArray(scip, &grid.pairs);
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
   createModel(5, 3, a, b, c, 0);
   cr_assert(certificate(&value));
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
   createModel(2, 2, a, b, c, 0);
   cr_assert(certificate(&value));
   cr_assert_eq(value, -14);
}

Test(gridcounts, rejects_non_grid_weights)
{
   const int a[] = {1, 2};
   const int b[] = {1, 1};
   const int c[] = {0, 0};
   int64_t value;
   createModel(5, 2, a, b, c, 1);
   cr_assert_not(certificate(&value));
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
   createModel(4, 2, a, b, c, 0);
   var = SCIPgetOrigVars(scip)[0];
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "extra", 1, &var, &coef, 0.0, 0.0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   cr_assert_not(certificate(&value));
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
   createModel(4, 2, a, b, c, 0);
   cons = SCIPgetOrigConss(scip)[4];
   sum = SCIPgetExprNonlinear(cons);
   SCIP_CALL( SCIPcreateExprVar(scip, &var, SCIPgetOrigVars(scip)[0], NULL, NULL) );
   SCIP_CALL( SCIPcreateExprLog(scip, &logarithm, var, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprProduct(scip, &product, 1, &logarithm, 0.0, NULL, NULL) );
   SCIP_CALL( SCIPappendExprSumExpr(scip, sum, product, 1.0) );
   cr_assert_not(certificate(&value));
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

Test(gridcounts, integration_and_default_off)
{
   const int a[] = {1, 2};
   const int b[] = {1, 1};
   const int c[] = {0, 0};
   SCIP_Bool enabled;
   createModel(5, 2, a, b, c, 0);
   SCIP_CALL( SCIPgetBoolParam(scip, "presolving/gridcounts/enabled", &enabled) );
   cr_assert_not(enabled);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/gridcounts/enabled", TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), 3.0);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "gridcounts")), 11);
}

Test(gridcounts, refuses_incomplete_column_set)
{
   const int a[] = {1, 2};
   const int b[] = {1, 1};
   const int c[] = {0, 0};
   SCIP_PRICER* pricer;
   createModel(5, 2, a, b, c, 0);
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
   createModel(5, 2, a, b, c, 0);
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
   createModel(5, 2, a, b, c, 0);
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
   createModel(5, 2, a, b, c, 0);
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
   createModel(5, 2, a, b, c, 0);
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
   createModel(5, 2, a, b, c, 0);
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
