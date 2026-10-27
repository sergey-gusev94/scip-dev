/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/expr_log.h"
#include "scip/expr_product.h"
#include "scip/expr_sum.h"
#include "scip/expr_var.h"
#include "scip/presol_assignmentflow.c"
#include "include/scip_test.h"

static SCIP_DECL_PRICERREDCOST(emptyPricing)
{
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(changeLiveObjective)
{
   SCIP_VAR* var;
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[0], &var) );
   SCIP_CALL( SCIPchgVarObj(scip, var, -1000.0) );
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

static SCIP_Bool callbackchanged;

static SCIP_DECL_CONSCHECK(changeDuringCheck)
{
   *result = SCIP_FEASIBLE;
   if( SCIPgetStage(scip) == SCIP_STAGE_PRESOLVING && !callbackchanged )
   {
      SCIP_VAR* var;
      SCIP_CALL( SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[0], &var) );
      SCIP_CALL( SCIPchgVarObj(scip, var, -1000.0) );
      callbackchanged = TRUE;
   }
   return SCIP_OKAY;
}

static SCIP_DECL_CONSENFOLP(emptyEnfolp)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSENFOPS(emptyEnfops)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSLOCK(emptyLocks)
{
   return SCIP_OKAY;
}

static SCIP* scip;

static void setup(void)
{
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   if( SCIPfindPresol(scip, "assignmentflow") == NULL )
      SCIP_CALL( SCIPincludePresolAssignmentflow(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "assignment-flow-test") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
}

static void teardown(void)
{
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

TestSuite(assignmentflow, .init = setup, .fini = teardown);

/* Costs are optionally native linear objective columns, as produced by the NL
 * reader. Missing choices create varying assignment-row sizes. */
static void createAssignment(int n, int ngroups, const int* mask, const int* cost, const int* b,
   SCIP_Bool nativecosts)
{
   SCIP_VAR* vars[24];
   SCIP_VAR* epi;
   SCIP_EXPR* terms[200];
   SCIP_Real coefficients[200];
   SCIP_EXPR* expr;
   SCIP_CONS* cons;
   int columnmap[24];
   int nvars = 0;
   int nterms = 0;
   int r;
   int s;
   int g;
   int i;
   cr_assert_leq(n * ngroups, 24);
   for( r = 0; r < n; ++r )
      for( g = 0; g < ngroups; ++g )
      {
         int pos = r * ngroups + g;
         char name[32];
         columnmap[pos] = -1;
         if( !mask[pos] )
            continue;
         (void)SCIPsnprintf(name, sizeof(name), "x_%d_%d", r, g);
         columnmap[pos] = nvars;
         SCIP_CALL( SCIPcreateVarBasic(scip, &vars[nvars], name, 0.0, 1.0,
            nativecosts ? cost[pos] : 0.0, SCIP_VARTYPE_BINARY) );
         SCIP_CALL( SCIPaddVar(scip, vars[nvars]) );
         ++nvars;
      }
   SCIP_CALL( SCIPcreateVarBasic(scip, &epi, "epigraph", -SCIPinfinity(scip), SCIPinfinity(scip),
      1.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, epi) );
   for( r = 0; r < n; ++r )
   {
      SCIP_VAR* row[4];
      SCIP_Real coefs[4];
      int size = 0;
      for( g = 0; g < ngroups; ++g )
         if( mask[r * ngroups + g] )
         {
            row[size] = vars[columnmap[r * ngroups + g]];
            coefs[size++] = 1.0;
         }
      SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "assignment", size, row, coefs, 1.0, 1.0) );
      SCIP_CALL( SCIPaddCons(scip, cons) );
      SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   }
   for( r = 0; r < n; ++r )
      for( g = 0; g < ngroups; ++g )
      {
         int v = columnmap[r * ngroups + g];
         if( v < 0 )
            continue;
         if( !nativecosts && cost[r * ngroups + g] )
         {
            SCIP_CALL( SCIPcreateExprVar(scip, &terms[nterms], vars[v], NULL, NULL) );
            coefficients[nterms++] = cost[r * ngroups + g];
         }
         for( s = r + 1; s < n; ++s )
            if( mask[s * ngroups + g] && b[g] )
            {
               SCIP_EXPR* factors[2];
               SCIP_CALL( SCIPcreateExprVar(scip, &factors[0], vars[v], NULL, NULL) );
               SCIP_CALL( SCIPcreateExprVar(scip, &factors[1], vars[columnmap[s * ngroups + g]], NULL, NULL) );
               SCIP_CALL( SCIPcreateExprProduct(scip, &terms[nterms], 2, factors, 1.0, NULL, NULL) );
               coefficients[nterms++] = b[g];
               SCIP_CALL( SCIPreleaseExpr(scip, &factors[0]) );
               SCIP_CALL( SCIPreleaseExpr(scip, &factors[1]) );
            }
      }
   SCIP_CALL( SCIPcreateExprVar(scip, &terms[nterms], epi, NULL, NULL) );
   coefficients[nterms++] = -1.0;
   SCIP_CALL( SCIPcreateExprSum(scip, &expr, nterms, terms, coefficients, 7.0, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, "objective-epigraph", expr, -SCIPinfinity(scip), 0.0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   for( i = 0; i < nterms; ++i )
      SCIP_CALL( SCIPreleaseExpr(scip, &terms[i]) );
   for( i = 0; i < nvars; ++i )
      SCIP_CALL( SCIPreleaseVar(scip, &vars[i]) );
   SCIP_CALL( SCIPreleaseVar(scip, &epi) );
}

static SCIP_Bool certify(int64_t* value)
{
   ASSIGNMENT problem;
   SCIP_Bool accepted;
   int64_t epigraph;
   memset(&problem, 0, sizeof(problem));
   problem.vars = SCIPgetOrigVars(scip);
   problem.nvars = SCIPgetNOrigVars(scip);
   SCIP_CALL( SCIPallocClearBufferArray(scip, &problem.pair, problem.nvars * problem.nvars) );
   accepted = recognizeAssignment(scip, &problem) && solveAssignment(&problem, value)
      && verifyOriginalValue(&problem, *value, &epigraph);
   SCIPfreeBufferArray(scip, &problem.pair);
   return accepted;
}

static int64_t brute(int n, int ngroups, const int* mask, const int* cost, const int* b)
{
   int nassignments = 1;
   int64_t best = EXACTLIMIT;
   int assignment;
   int i;
   for( i = 0; i < n; ++i )
      nassignments *= ngroups;
   for( assignment = 0; assignment < nassignments; ++assignment )
   {
      int state = assignment;
      int count[4] = {0};
      int64_t value = 7;
      SCIP_Bool feasible = TRUE;
      for( i = 0; i < n; ++i )
      {
         int group = state % ngroups;
         state /= ngroups;
         feasible = feasible && mask[i * ngroups + group];
         value += cost[i * ngroups + group] + b[group] * count[group]++;
      }
      if( feasible && value < best )
         best = value;
   }
   return best;
}

Test(assignmentflow, arbitrary_unary_missing_choices_matches_exhaustive)
{
   const int mask[] = {1,1,0, 1,0,1, 1,1,1, 0,1,1, 1,1,0};
   const int costs[] = {2,-5,0, -3,0,7, 4,1,-2, 0,-3,-4, 1,-2,0};
   const int b[] = {2,3,0};
   int64_t value;
   createAssignment(5, 3, mask, costs, b, FALSE);
   cr_assert(certify(&value));
   cr_assert_eq(value, brute(5, 3, mask, costs, b));
}

Test(assignmentflow, native_unary_columns_publish_correct_epigraph)
{
   const int mask[] = {1,1,0, 1,0,1, 1,1,1, 0,1,1, 1,1,0};
   const int costs[] = {2,-5,0, -3,0,7, 4,1,-2, 0,-3,-4, 1,-2,0};
   const int b[] = {2,3,0};
   SCIP_Bool enabled;
   createAssignment(5, 3, mask, costs, b, TRUE);
   SCIP_CALL( SCIPgetBoolParam(scip, "presolving/assignmentflow/enabled", &enabled) );
   cr_assert_not(enabled);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/assignmentflow/enabled", TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), (SCIP_Real)brute(5, 3, mask, costs, b));
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "assignmentflow")), 12);
}

Test(assignmentflow, randomized_finite_models)
{
   int trial;
   unsigned seed = 357;
   for( trial = 0; trial < 48; ++trial )
   {
      int mask[18];
      int costs[18];
      int b[3];
      int64_t value;
      int n = 3 + trial % 4;
      int i;
      for( i = 0; i < 18; ++i )
      {
         seed = seed * 1664525u + 1013904223u;
         mask[i] = i % 3 == 0 || seed % 4 != 0;
         costs[i] = (int)(seed % 19) - 9;
      }
      b[0] = 1 + trial % 4;
      b[1] = trial % 3;
      b[2] = (trial + 1) % 5;
      createAssignment(n, 3, mask, costs, b, trial % 2);
      cr_assert(certify(&value));
      cr_assert_eq(value, brute(n, 3, mask, costs, b), "trial %d", trial);
      SCIP_CALL( SCIPfreeProb(scip) );
      SCIP_CALL( SCIPcreateProbBasic(scip, "next-trial") );
   }
}

Test(assignmentflow, price_checker_rejects_wrong_certificate)
{
   const int mask[] = {1,1, 1,1, 1,1};
   const int costs[] = {0,0, 0,0, 0,0};
   const int b[] = {2,3};
   ASSIGNMENT problem;
   int64_t prices[MAXGROUPS] = {0};
   int64_t value;
   createAssignment(3, 2, mask, costs, b, FALSE);
   memset(&problem, 0, sizeof(problem));
   problem.vars = SCIPgetOrigVars(scip);
   problem.nvars = SCIPgetNOrigVars(scip);
   SCIP_CALL( SCIPallocClearBufferArray(scip, &problem.pair, problem.nvars * problem.nvars) );
   cr_assert(recognizeAssignment(scip, &problem));
   problem.selected[0] = 0;
   problem.selected[1] = 2;
   problem.selected[2] = 4;
   cr_assert_not(verifyPrices(&problem, prices, &value));
   SCIPfreeBufferArray(scip, &problem.pair);
}

Test(assignmentflow, rejects_nonuniform_clique_and_hidden_domain)
{
   const int mask[] = {1,1, 1,1, 1,1};
   const int costs[] = {0,0, 0,0, 0,0};
   const int b[] = {2,3};
   SCIP_EXPR* sum;
   SCIP_EXPR* var;
   SCIP_EXPR* logarithm;
   SCIP_EXPR* zero;
   int64_t value;
   createAssignment(3, 2, mask, costs, b, FALSE);
   sum = SCIPgetExprNonlinear(SCIPgetOrigConss(scip)[3]);
   SCIPgetCoefsExprSum(sum)[0] += 1.0;
   cr_assert_not(certify(&value));
   SCIPgetCoefsExprSum(sum)[0] -= 1.0;
   SCIP_CALL( SCIPcreateExprVar(scip, &var, SCIPgetOrigVars(scip)[0], NULL, NULL) );
   SCIP_CALL( SCIPcreateExprLog(scip, &logarithm, var, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprProduct(scip, &zero, 1, &logarithm, 0.0, NULL, NULL) );
   SCIP_CALL( SCIPappendExprSumExpr(scip, sum, zero, 1.0) );
   cr_assert_not(certify(&value));
   SCIP_CALL( SCIPreleaseExpr(scip, &zero) );
   SCIP_CALL( SCIPreleaseExpr(scip, &logarithm) );
   SCIP_CALL( SCIPreleaseExpr(scip, &var) );
}

Test(assignmentflow, refuses_hidden_clique)
{
   const int mask[] = {1,1, 1,1, 1,1};
   const int costs[] = {-10,0, -10,0, -10,0};
   const int b[] = {1,2};
   SCIP_VAR* clique[2];
   SCIP_Bool infeasible;
   createAssignment(3, 2, mask, costs, b, TRUE);
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[0], &clique[0]) );
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[2], &clique[1]) );
   SCIP_CALL( SCIPaddClique(scip, clique, NULL, 2, FALSE, &infeasible, NULL) );
   cr_assert_not(infeasible);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/assignmentflow/enabled", TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "assignmentflow")), 0);
}

Test(assignmentflow, refuses_conditional_epigraph_bound)
{
   const int mask[] = {1,1, 1,1, 1,1};
   const int costs[] = {-10,0, -10,0, -10,0};
   const int b[] = {1,2};
   SCIP_VAR* var;
   SCIP_VAR* epi;
   SCIP_Bool infeasible;
   createAssignment(3, 2, mask, costs, b, TRUE);
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[0], &var) );
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[6], &epi) );
   SCIP_CALL( SCIPaddVarImplication(scip, var, TRUE, epi, SCIP_BOUNDTYPE_LOWER, 100.0, &infeasible, NULL) );
   cr_assert_not(infeasible);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/assignmentflow/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "assignmentflow")), 0);
}

Test(assignmentflow, refuses_live_row_weakening_and_changed_objective)
{
   const int mask[] = {1,1, 1,1, 1,1};
   const int costs[] = {1,0, 2,0, 3,0};
   const int b[] = {1,2};
   SCIP_CONS* cons;
   createAssignment(3, 2, mask, costs, b, TRUE);
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip, SCIPgetOrigConss(scip)[0], &cons) );
   SCIP_CALL( SCIPchgLhsLinear(scip, cons, 0.0) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/assignmentflow/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "assignmentflow")), 0);
   SCIP_CALL( SCIPfreeProb(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "changed-objective") );
   createAssignment(3, 2, mask, costs, b, TRUE);
   SCIP_CALL( SCIPincludePresolBasic(scip, NULL, "change-objective", "legal current objective change",
      101000000, 1, SCIP_PRESOLTIMING_FAST, changeLiveObjective, NULL) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "assignmentflow")), 0);
}

Test(assignmentflow, refuses_active_pricer)
{
   const int mask[] = {1,1, 1,1, 1,1};
   const int costs[] = {0,0, 0,0, 0,0};
   const int b[] = {1,2};
   SCIP_PRICER* pricer;
   createAssignment(3, 2, mask, costs, b, FALSE);
   SCIP_CALL( SCIPincludePricerBasic(scip, &pricer, "external-columns", "incomplete source",
      0, FALSE, emptyPricing, NULL, NULL) );
   SCIP_CALL( SCIPactivatePricer(scip, pricer) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/assignmentflow/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "assignmentflow")), 0);
}

Test(assignmentflow, refuses_generic_live_expression_mutation)
{
   const int mask[] = {1,1, 1,1, 1,1};
   const int costs[] = {0,0, 0,0, 0,0};
   const int b[] = {2,3};
   SCIP_CONS* current;
   SCIP_EXPR* sourceexpr;
   SCIP_EXPR* currentexpr;
   createAssignment(3, 2, mask, costs, b, FALSE);
   sourceexpr = SCIPgetExprNonlinear(SCIPgetOrigConss(scip)[3]);
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip, SCIPgetOrigConss(scip)[3], &current) );
   currentexpr = SCIPgetExprNonlinear(current);
   cr_assert_neq(sourceexpr, currentexpr);
   SCIPsetConstantExprSum(currentexpr, 6.0);
   cr_assert_eq(SCIPgetConstantExprSum(sourceexpr), 7.0);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/assignmentflow/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "assignmentflow")), 0);
}

Test(assignmentflow, rechecks_model_after_solution_callback)
{
   const int mask[] = {1,1, 1,1, 1,1};
   const int costs[] = {0,0, 0,0, 0,0};
   const int b[] = {2,3};
   SCIP_CONSHDLR* owner;
   createAssignment(3, 2, mask, costs, b, FALSE);
   SCIP_CALL( SCIPincludeConshdlrBasic(scip, &owner, "changing-checker", "legal update during primal checking",
      300000000, 300000000, -1, FALSE, emptyEnfolp, emptyEnfops, changeDuringCheck, emptyLocks, NULL) );
   callbackchanged = FALSE;
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/assignmentflow/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert(callbackchanged);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "assignmentflow")), 0);
}

Test(assignmentflow, resource_and_arithmetic_refusal)
{
   NETWORK network;
   int64_t distance[MAXNODES];
   int predecessor[MAXNODES];
   int64_t value;
   memset(&network, 0, sizeof(network));
   network.nnode = 2;
   cr_assert(appendArc(&network, 0, 1, -1));
   network.work = MAXWORK;
   cr_assert_not(shortestPaths(&network, 0, distance, predecessor));
   cr_assert_not(addExact(EXACTLIMIT, 1, &value));
   cr_assert_not(multiplyExact(EXACTLIMIT, 2, &value));
}
