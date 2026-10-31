/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_sum.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"
#include "include/scip_test.h"
#include <math.h>
#include <stdio.h>

static double sourceValue(int mask, int n, int k, double scale)
{
   double value = 5.0;
   int i, j;
   for( i = 0; i < n; ++i ) if( (mask >> i) & 1 )
   {
      value -= (k - 1) * i;
      for( j = 0; j < i; ++j ) if( (mask >> j) & 1 ) value += i + j;
   }
   if( (mask & 1) && ((mask >> 4) & 1) ) value -= 3.0;
   if( ((mask >> 2) & 1) && ((mask >> 5) & 1) ) value += 4.0;
   return scale * value;
}

/** 0 ordinary, 1 bounded carrier, 2 extra original row, 3 extra transformed row,
 * 4 coefficient refusal, 5 unsupported operator, 6 edited current expression. */
static void solveCase(int n, int k, SCIP_Bool enabled, SCIP_OBJSENSE sense, double scale, int variant)
{
   SCIP* scip = NULL;
   SCIP_VAR* vars[17];
   SCIP_CONS* cardinality = NULL;
   SCIP_CONS* epigraph = NULL;
   SCIP_CONS* extra = NULL;
   SCIP_EXPR* expr = NULL;
   SCIP_Real coefficients[16];
   char expression[32000];
   int pos = 0, i, j, mask;
   double optimum = sense == SCIP_OBJSENSE_MINIMIZE ? 1e20 : -1e20;
   for( mask = 0; mask < (1 << n); ++mask )
   {
      int selected = 0;
      for( i = 0; i < n; ++i ) selected += (mask >> i) & 1;
      if( selected == k && (variant != 3 || !(mask & 1)) )
      {
         double value = sourceValue(mask, n, k, scale);
         if( variant == 5 && (mask & 1) ) value += log(2.0);
         if( sense == SCIP_OBJSENSE_MINIMIZE ? value < optimum : value > optimum ) optimum = value;
      }
   }
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "cardinalitycore") );
   SCIP_CALL( SCIPsetObjsense(scip, sense) );
   SCIP_CALL( SCIPaddOrigObjoffset(scip, 7.0) );
   for( i = 0; i < n; ++i )
   {
      char name[16];
      snprintf(name, sizeof(name), "x%d", i);
      SCIP_CALL( SCIPcreateVarBasic(scip, &vars[i], name, 0, 1, 0, SCIP_VARTYPE_BINARY) );
      SCIP_CALL( SCIPaddVar(scip, vars[i]) );
      coefficients[i] = 0.25;
   }
   SCIP_CALL( SCIPcreateVarBasic(scip, &vars[n], "z", variant == 1 ? optimum + 0.25 : -1e20,
      1e20, 1, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, vars[n]) );
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cardinality, "cardinality", n, vars, coefficients,
      0.25 * k, 0.25 * k) );
   SCIP_CALL( SCIPaddCons(scip, cardinality) );
   pos += snprintf(expression + pos, sizeof(expression) - pos, "%.17g", 5 * scale);
   for( i = 0; i < n; ++i )
   {
      pos += snprintf(expression + pos, sizeof(expression) - pos, "%+.17g*<x%d>", -(k - 1) * i * scale, i);
      for( j = 0; j < i; ++j )
         pos += snprintf(expression + pos, sizeof(expression) - pos, "%+.17g*<x%d>*<x%d>", (i + j) * scale, i, j);
   }
   pos += snprintf(expression + pos, sizeof(expression) - pos, "%+.17g*<x0>*<x4>%+.17g*<x2>*<x5>", -3 * scale, 4 * scale);
   snprintf(expression + pos, sizeof(expression) - pos, "%s-<z>", variant == 5 ? "+log(1+<x0>)" : "");
   SCIP_CALL( SCIPparseExpr(scip, &expr, expression, NULL, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &epigraph, "objective", expr,
      sense == SCIP_OBJSENSE_MINIMIZE ? -1e20 : 0, sense == SCIP_OBJSENSE_MINIMIZE ? 0 : 1e20) );
   SCIP_CALL( SCIPaddCons(scip, epigraph) );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   if( variant == 2 )
   {
      SCIP_CALL( SCIPcreateConsBasicLinear(scip, &extra, "extra", 0, NULL, NULL, -1, 1) );
      SCIP_CALL( SCIPaddCons(scip, extra) );
      SCIP_CALL( SCIPreleaseCons(scip, &extra) );
   }
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/cardinalitycore/enabled", enabled) );
   SCIP_CALL( SCIPsetIntParam(scip, "lp/threads", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "parallel/maxnthreads", 1) );
   if( variant == 3 )
   {
      SCIP_VAR* transformed = NULL;
      SCIP_Real coefficient = 1.0;
      SCIP_CALL( SCIPtransformProb(scip) );
      SCIP_CALL( SCIPgetTransformedVar(scip, vars[0], &transformed) );
      SCIP_CALL( SCIPcreateConsBasicLinear(scip, &extra, "live-extra", 1, &transformed,
         &coefficient, 0.0, 0.0) );
      SCIP_CALL( SCIPaddCons(scip, extra) );
      SCIP_CALL( SCIPreleaseCons(scip, &extra) );
   }
   if( variant == 6 )
   {
      SCIP_CONS* transformed = NULL;
      SCIP_EXPR* liveexpr;
      SCIP_CALL( SCIPtransformProb(scip) );
      SCIP_CALL( SCIPgetTransformedCons(scip, epigraph, &transformed) );
      liveexpr = SCIPgetExprNonlinear(transformed);
      cr_assert_eq(SCIPgetConstantExprSum(liveexpr), 5 * scale);
      SCIPsetConstantExprSum(liveexpr, 5 * scale + 5.0);
      cr_assert_eq(SCIPgetConstantExprSum(SCIPgetExprNonlinear(epigraph)), 5 * scale);
      optimum += 5.0;
   }
   if( variant == 7 )
   {
      SCIP* copy = NULL;
      SCIP_Bool valid = FALSE, copyenabled = FALSE;
      SCIP_CALL( SCIPcreate(&copy) );
      SCIP_CALL( SCIPcopy(scip, copy, NULL, NULL, "copy-", TRUE, TRUE, FALSE, FALSE, &valid) );
      cr_assert(valid);
      SCIP_CALL( SCIPgetBoolParam(copy, "presolving/cardinalitycore/enabled", &copyenabled) );
      cr_assert(copyenabled);
      SCIP_CALL( SCIPsolve(copy) );
      cr_expect_eq(SCIPgetStatus(copy), SCIP_STATUS_OPTIMAL);
      cr_expect_float_eq(SCIPgetPrimalbound(copy), optimum + 7.0, 1e-7);
      cr_expect_float_eq(SCIPgetDualbound(copy), optimum + 7.0, 1e-7);
      cr_expect_gt(SCIPpresolGetNChgBds(SCIPfindPresol(copy, "cardinalitycore")), 0);
      SCIP_CALL( SCIPfree(&copy) );
   }
   if( variant == 1 ) optimum += 0.25;
   SCIP_CALL( SCIPsolve(scip) );
   cr_expect_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), optimum + 7.0, 1e-7);
   cr_expect_float_eq(SCIPgetDualbound(scip), optimum + 7.0, 1e-7);
   if( enabled && (variant == 0 || variant == 7) ) cr_expect_gt(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "cardinalitycore")), 0);
   else cr_expect_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "cardinalitycore")), 0);
   SCIP_CALL( SCIPreleaseCons(scip, &epigraph) );
   SCIP_CALL( SCIPreleaseCons(scip, &cardinality) );
   for( i = 0; i <= n; ++i ) SCIP_CALL( SCIPreleaseVar(scip, &vars[i]) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}

Test(cardinalitycore, activation_both_senses_and_exact_dyadic_coefficients)
{
   solveCase(8, 3, TRUE, SCIP_OBJSENSE_MINIMIZE, 1, 0);
   solveCase(8, 3, TRUE, SCIP_OBJSENSE_MAXIMIZE, 0.5, 0);
}

Test(cardinalitycore, disabled_and_refused_scopes)
{
   solveCase(8, 3, FALSE, SCIP_OBJSENSE_MINIMIZE, 1, 0);
   solveCase(8, 3, TRUE, SCIP_OBJSENSE_MINIMIZE, 1, 1);
   solveCase(8, 3, TRUE, SCIP_OBJSENSE_MINIMIZE, 1, 2);
   solveCase(8, 3, TRUE, SCIP_OBJSENSE_MINIMIZE, 1, 3);
   solveCase(8, 3, TRUE, SCIP_OBJSENSE_MINIMIZE, 0.1, 4);
   solveCase(8, 3, TRUE, SCIP_OBJSENSE_MINIMIZE, 1, 5);
   solveCase(8, 3, TRUE, SCIP_OBJSENSE_MINIMIZE, 1, 6);
}

static SCIP_CONS* guardedcard = NULL;
static SCIP_VAR* guardedvars[5];
static SCIP_VAR* guardedowner;
static int guardedvariant;
static int guardedcalls;

static SCIP_DECL_PRESOLEXEC(changeAuthority)
{
   SCIP_CONS* current = NULL;
   SCIP_VAR* vars[5];
   int i;
   *result = SCIP_DIDNOTFIND;
   SCIP_CALL( SCIPgetTransformedCons(scip, guardedcard, &current) );
   for( i = 0; i < 5; ++i ) SCIP_CALL( SCIPgetTransformedVar(scip, guardedvars[i], &vars[i]) );
   if( guardedvariant == 0 )
   {
      SCIP_CALL( SCIPdisableCons(scip, current) );
      cr_assert(SCIPconsIsActive(current));
      cr_assert(!SCIPconsIsEnabled(current));
   }
   else if( guardedvariant == 3 ) SCIP_CALL( SCIPsetConsEnforced(scip, current, FALSE) );
   else if( guardedvariant == 4 )
   {
      SCIP_Bool infeasible = FALSE;
      int changes = 0;
      SCIP_CALL( SCIPaddClique(scip, vars, NULL, 2, FALSE, &infeasible, &changes) );
      cr_assert(!infeasible);
      cr_assert_gt(SCIPgetNCliques(scip), 0);
   }
   else if( guardedvariant == 5 )
   {
      SCIP_Bool infeasible = FALSE;
      int changes = 0;
      SCIP_CALL( SCIPaddVarImplication(scip, vars[0], TRUE, vars[4], SCIP_BOUNDTYPE_LOWER,
         0.0, &infeasible, &changes) );
      cr_assert(!infeasible);
      cr_assert_gt(SCIPvarGetNImpls(vars[0], TRUE), 0);
   }
   else if( guardedvariant == 6 ) SCIP_CALL( SCIPinterruptSolve(scip) );
   else if( guardedvariant == 7 )
   {
      SCIP_Real coefficients[2] = {1, 1};
      SCIP_Bool infeasible = FALSE, aggregated = FALSE;
      SCIP_CALL( SCIPcreateVarBasic(scip, &guardedowner, "bounded-live-owner", 0, 1, 0,
         SCIP_VARTYPE_CONTINUOUS) );
      SCIP_CALL( SCIPaddVar(scip, guardedowner) );
      SCIP_CALL( SCIPmultiaggregateVar(scip, guardedowner, 2, vars, coefficients, 0,
         &infeasible, &aggregated) );
      cr_assert(!infeasible);
      cr_assert(aggregated);
      cr_assert_eq(SCIPgetNVars(scip), SCIPgetNOrigVars(scip));
      cr_assert_eq(SCIPgetNConss(scip), SCIPgetNOrigConss(scip));
      cr_assert_gt(SCIPgetNFixedVars(scip), 0);
      ++*naggrvars;
      *result = SCIP_SUCCESS;
   }
   ++guardedcalls;
   return SCIP_OKAY;
}

Test(cardinalitycore, changed_row_authority_hidden_restrictions_and_stop_are_refused)
{
   int variant;
   for( variant = 0; variant < 8; ++variant )
   {
      SCIP* scip = NULL;
      SCIP_CONS* epigraph = NULL;
      SCIP_EXPR* expr = NULL;
      SCIP_PRESOL* hook = NULL;
      SCIP_Real coefficients[4] = {1, 1, 1, 1};
      int i;
      guardedvariant = variant;
      guardedcalls = 0;
      guardedowner = NULL;
      SCIP_CALL( SCIPcreate(&scip) );
      SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
      SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
      SCIP_CALL( SCIPcreateProbBasic(scip, "authority-guards") );
      for( i = 0; i < 5; ++i )
      {
         char name[16];
         snprintf(name, sizeof(name), i == 4 ? "z" : "x%d", i);
         SCIP_CALL( SCIPcreateVarBasic(scip, &guardedvars[i], name,
            i == 4 ? (variant == 7 ? -SCIPinfinity(scip) : -1) : 0,
            i == 4 ? (variant == 7 ? SCIPinfinity(scip) : 0) : 1,
            i == 4 ? 1 : 0, i == 4 ? SCIP_VARTYPE_CONTINUOUS : SCIP_VARTYPE_BINARY) );
         SCIP_CALL( SCIPaddVar(scip, guardedvars[i]) );
      }
      SCIP_CALL( SCIPcreateConsBasicLinear(scip, &guardedcard, "redundant-count", 4,
         guardedvars, coefficients, 2, 2) );
      if( variant == 1 ) SCIP_CALL( SCIPsetConsChecked(scip, guardedcard, FALSE) );
      if( variant == 2 ) SCIP_CALL( SCIPsetConsEnforced(scip, guardedcard, FALSE) );
      SCIP_CALL( SCIPaddCons(scip, guardedcard) );
      /* In variants 0--6 the carrier box and this row alone imply sum(x)=2
       * and z=0, so disabling the separate count row is legal. Variant 7 uses
       * an unrestricted carrier: its source winner selects x0=x1=1, while the
       * retained auxiliary bound excludes that point and raises the optimum
       * from -11 to -6.
       */
      SCIP_CALL( SCIPparseExpr(scip, &expr, variant == 7
         ? "-6*<x0>-6*<x1>+<x0>*<x1>-<z>"
         : "(<x0>+<x1>+<x2>+<x3>-2)^2-<z>", NULL, NULL, NULL) );
      SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &epigraph, "carrier", expr, -1e20, 0) );
      SCIP_CALL( SCIPaddCons(scip, epigraph) );
      SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
      SCIP_CALL( SCIPincludePresolBasic(scip, &hook, "change-authority", "test source admission",
         100000001, 1, SCIP_PRESOLTIMING_FAST, changeAuthority, NULL) );
      SCIP_CALL( SCIPsetBoolParam(scip, "presolving/cardinalitycore/enabled", TRUE) );
      SCIP_CALL( SCIPsetIntParam(scip, "lp/threads", 1) );
      SCIP_CALL( SCIPsetIntParam(scip, "parallel/maxnthreads", 1) );
      /* A bounded auxiliary that is already aggregated can retain a domain
       * restriction without appearing in the active variable count. Isolate
       * its admission check before unrelated presolvers rewrite this model.
       */
      if( variant == 7 )
      {
         SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
         SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
         SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
         SCIP_CALL( SCIPsetIntParam(scip, "presolving/cardinalitycore/maxrounds", 1) );
         SCIP_CALL( SCIPsetIntParam(scip, "presolving/change-authority/maxrounds", 1) );
         SCIP_CALL( SCIPpresolve(scip) );
      }
      else SCIP_CALL( SCIPsolve(scip) );
      cr_expect_eq(guardedcalls, 1);
      cr_expect_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "cardinalitycore")), 0);
      if( variant == 7 ) cr_expect_null(SCIPgetBestSol(scip));
      if( variant == 6 ) cr_expect_eq(SCIPgetStatus(scip), SCIP_STATUS_USERINTERRUPT);
      else if( variant != 7 )
      {
         cr_expect_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
         cr_expect_float_eq(SCIPgetPrimalbound(scip), 0, 1e-8);
         cr_expect_float_eq(SCIPgetDualbound(scip), 0, 1e-8);
      }
      SCIP_CALL( SCIPreleaseCons(scip, &epigraph) );
      SCIP_CALL( SCIPreleaseCons(scip, &guardedcard) );
      if( guardedowner != NULL ) SCIP_CALL( SCIPreleaseVar(scip, &guardedowner) );
      for( i = 0; i < 5; ++i ) SCIP_CALL( SCIPreleaseVar(scip, &guardedvars[i]) );
      SCIP_CALL( SCIPfree(&scip) );
      cr_expect_eq(BMSgetMemoryUsed(), 0);
   }
}

Test(cardinalitycore, copied_model_preserves_parameter_source_maps_and_offset)
{
   solveCase(8, 3, TRUE, SCIP_OBJSENSE_MAXIMIZE, 0.5, 7);
}
