/* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * */
/*                                                                           */
/*                  This file is part of the program and library             */
/*         SCIP --- Solving Constraint Integer Programs                      */
/*                                                                           */
/*  Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)                      */
/*                                                                           */
/*  Licensed under the Apache License, Version 2.0 (the "License");          */
/*  you may not use this file except in compliance with the License.         */
/*  You may obtain a copy of the License at                                  */
/*                                                                           */
/*      http://www.apache.org/licenses/LICENSE-2.0                           */
/*                                                                           */
/*  Unless required by applicable law or agreed to in writing, software      */
/*  distributed under the License is distributed on an "AS IS" BASIS,        */
/*  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. */
/*  See the License for the specific language governing permissions and      */
/*  limitations under the License.                                           */
/*                                                                           */
/*  You should have received a copy of the Apache-2.0 license                */
/*  along with SCIP; see the file LICENSE. If not visit scipopt.org.         */
/*                                                                           */
/* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * */

/**@file integerenergy.c
 * @brief regression tests for exact integer graph-square infeasibility
 */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_pow.h"
#include "scip/expr_product.h"
#include "scip/expr_sum.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "include/scip_test.h"

static SCIP_DECL_PRESOLEXEC(disableRowEnforcement)
{
   SCIP_CONS* cons = SCIPfindCons(scip, "energy");
   cr_assert_not_null(cons);
   SCIP_CALL( SCIPsetConsEnforced(scip, cons, FALSE) );
   *result = SCIP_DIDNOTFIND;
   return SCIP_OKAY;
}

/* Change the current owner during presolving, after nonlinear event data is
 * initialized. The checked original row remains available for the feature's
 * original/current authority comparison. */
static SCIP_DECL_PRESOLEXEC(replaceUncheckedRow)
{
   SCIP_CONS* cons = SCIPfindCons(scip, "energy");
   SCIP_CONS* original = SCIPfindOrigCons(scip, "energy");
   SCIP_CONS* replacement = NULL;
   cr_assert_not_null(cons);
   cr_assert_not_null(original);
   cr_assert(SCIPconsIsChecked(original));
   SCIP_CALL( SCIPcreateConsNonlinear(scip, &replacement, "unchecked-energy",
      SCIPgetExprNonlinear(cons), SCIPgetLhsNonlinear(cons), SCIPgetRhsNonlinear(cons),
      SCIPconsIsInitial(cons), SCIPconsIsSeparated(cons), SCIPconsIsEnforced(cons), FALSE,
      SCIPconsIsPropagated(cons), SCIPconsIsLocal(cons), SCIPconsIsModifiable(cons),
      SCIPconsIsDynamic(cons), SCIPconsIsRemovable(cons)) );
   cr_assert_not(SCIPconsIsOriginal(replacement));
   cr_assert_not(SCIPconsIsChecked(replacement));
   SCIP_CALL( SCIPdelCons(scip, cons) );
   SCIP_CALL( SCIPaddCons(scip, replacement) );
   SCIP_CALL( SCIPreleaseCons(scip, &replacement) );
   ++(*naddconss);
   ++(*ndelconss);
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

/* Both public mutations require PRESOLVING, not TRANSFORMED. */
static SCIP_DECL_PRESOLEXEC(relaxLiveType)
{
   SCIP_Bool infeasible;
   SCIP_VAR* var = SCIPfindVar(scip, "x");
   cr_assert_not_null(var);
   SCIP_CALL( SCIPchgVarType(scip, var, SCIP_VARTYPE_CONTINUOUS, &infeasible) );
   cr_assert_not(infeasible);
   ++(*nchgvartypes);
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(makeLiveRowModifiable)
{
   SCIP_CONS* cons = SCIPfindCons(scip, "energy");
   cr_assert_not_null(cons);
   SCIP_CALL( SCIPsetConsModifiable(scip, cons, TRUE) );
   *result = SCIP_DIDNOTFIND;
   return SCIP_OKAY;
}

/** No other presolver or nonlinear presolve may provide the tested result. */
static SCIP_STATUS solveRowState(
   SCIP_Bool enabled,
   SCIP_VARTYPE type,
   SCIP_Real diagonal,
   SCIP_Real linear,
   SCIP_Real cross,
   SCIP_Real lhs,
   SCIP_Real rhs,
   int rowstate)
{
   SCIP* scip = NULL;
   SCIP_VAR* vars[2];
   SCIP_EXPR* varexprs[2];
   SCIP_EXPR* squares[2];
   SCIP_EXPR* terms[5];
   SCIP_EXPR* expression = NULL;
   SCIP_Real coefficients[5] = {diagonal, diagonal, linear, linear, cross};
   int t;
   SCIP_CONS* cons = NULL;
   SCIP_STATUS status;

   SCIP_CALL_ABORT( SCIPcreate(&scip) );
   SCIP_CALL_ABORT( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL_ABORT( SCIPcreateProbBasic(scip, "integerenergy-regression") );
   SCIP_CALL_ABORT( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL_ABORT( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL_ABORT( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL_ABORT( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL_ABORT( SCIPsetIntParam(scip, "presolving/integerenergy/maxrounds", 1) );
   SCIP_CALL_ABORT( SCIPsetBoolParam(scip, "presolving/integerenergy/enabled", enabled) );
   SCIP_CALL_ABORT( SCIPsetLongintParam(scip, "limits/nodes", 0) );
   /* rowstate 9: upper bounds infinite, as on the ball_mk4 models */
   SCIP_CALL_ABORT( SCIPcreateVarBasic(scip, &vars[0], "x", rowstate == 9 ? -100.0 : -10.0,
      rowstate == 9 ? SCIPinfinity(scip) : 10.0, 0.0, type) );
   SCIP_CALL_ABORT( SCIPcreateVarBasic(scip, &vars[1], "y", rowstate == 9 ? -100.0 : -10.0,
      rowstate == 9 ? SCIPinfinity(scip) : 10.0, 0.0, type) );
   SCIP_CALL_ABORT( SCIPaddVar(scip, vars[0]) );
   SCIP_CALL_ABORT( SCIPaddVar(scip, vars[1]) );
   SCIP_CALL_ABORT( SCIPcreateExprVar(scip, &varexprs[0], vars[0], NULL, NULL) );
   SCIP_CALL_ABORT( SCIPcreateExprVar(scip, &varexprs[1], vars[1], NULL, NULL) );
   SCIP_CALL_ABORT( SCIPcreateExprPow(scip, &squares[0], varexprs[0], 2.0, NULL, NULL) );
   SCIP_CALL_ABORT( SCIPcreateExprPow(scip, &squares[1], varexprs[1], 2.0, NULL, NULL) );
   /* Keep explicit number nodes, as the NL reader does before simplification. */
   for( t = 0; t < 5; ++t )
   {
      SCIP_EXPR* number = NULL;
      SCIP_EXPR* factors[3];
      SCIP_CALL_ABORT( SCIPcreateExprValue(scip, &number, coefficients[t], NULL, NULL) );
      factors[0] = number;
      factors[1] = t < 2 ? squares[t] : varexprs[t == 3 ? 1 : 0];
      factors[2] = varexprs[1];
      SCIP_CALL_ABORT( SCIPcreateExprProduct(scip, &terms[t], t == 4 ? 3 : 2, factors, 1.0, NULL, NULL) );
      SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &number) );
   }
   SCIP_CALL_ABORT( SCIPcreateExprSum(scip, &expression, 5, terms, NULL, 0.0, NULL, NULL) );
   SCIP_CALL_ABORT( SCIPcreateConsBasicNonlinear(scip, &cons, "energy", expression, lhs, rhs) );
   SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &expression) );
   for( t = 0; t < 5; ++t )
      SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &terms[t]) );
   for( t = 0; t < 2; ++t )
   {
      SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &squares[t]) );
      SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &varexprs[t]) );
   }
   SCIP_CALL_ABORT( SCIPaddCons(scip, cons) );
   if( rowstate == 2 )
   {
      SCIP_PRESOL* presol = NULL;
      SCIP_CALL_ABORT( SCIPincludePresolBasic(scip, &presol, "replace-unchecked-owner",
         "test an unchecked current owner", 11000000, 1, SCIP_PRESOLTIMING_FAST,
         replaceUncheckedRow, NULL) );
   }
   if( rowstate == 3 )
   {
      SCIP_PRESOL* presol = NULL;
      SCIP_CALL_ABORT( SCIPincludePresolBasic(scip, &presol, "disable-enforcement",
         "test a live enforcement change", 11000000, 1, SCIP_PRESOLTIMING_FAST,
         disableRowEnforcement, NULL) );
   }
   if( rowstate == 6 || rowstate == 7 )
   {
      SCIP_PRESOL* presol = NULL;
      SCIP_CALL_ABORT( SCIPincludePresolBasic(scip, &presol, "relax-live-contract",
         "test a live type or row permission change", 11000000, 1, SCIP_PRESOLTIMING_FAST,
         rowstate == 6 ? relaxLiveType : makeLiveRowModifiable, NULL) );
   }
   if( rowstate != 0 )
   {
      SCIP_CONS* transformed = NULL;
      SCIP_CALL_ABORT( SCIPtransformProb(scip) );
      SCIP_CALL_ABORT( SCIPgetTransformedCons(scip, cons, &transformed) );
      if( rowstate == 1 )
         SCIP_CALL_ABORT( SCIPdisableCons(scip, transformed) );
      else if( rowstate == 4 )
      {
         SCIP_EXPR* liveexpr = SCIPgetExprNonlinear(transformed);
         cr_assert_str_eq(SCIPexprhdlrGetName(SCIPexprGetHdlr(liveexpr)), "sum");
         SCIPsetConstantExprSum(liveexpr, -1.0);
      }
   }
   if( rowstate == 8 )
   {
      /* A stored solution, here added unchecked at x = y = 0, makes any
       * infeasibility report refuse. */
      SCIP_SOL* sol = NULL;
      SCIP_Bool stored = FALSE;
      SCIP_CALL_ABORT( SCIPcreateOrigSol(scip, &sol, NULL) );
      SCIP_CALL_ABORT( SCIPaddSolFree(scip, &sol, &stored) );
      cr_assert(stored);
   }
   SCIP_CALL_ABORT( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL_ABORT( SCIPreleaseVar(scip, &vars[0]) );
   SCIP_CALL_ABORT( SCIPreleaseVar(scip, &vars[1]) );
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   status = SCIPgetStatus(scip);
   SCIP_CALL_ABORT( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
   return status;
}

static SCIP_STATUS solveRow(SCIP_Bool enabled, SCIP_VARTYPE type,
   SCIP_Real diagonal, SCIP_Real linear, SCIP_Real cross, SCIP_Real lhs, SCIP_Real rhs)
{
   return solveRowState(enabled, type, diagonal, linear, cross, lhs, rhs, FALSE);
}

Test(integerenergy, dyadic_integer_gap)
{
   /* The decimal source coefficient is its exact binary64 value, not a
    * small-denominator approximation. q = a[x(x-1)+y(y-1)] >= 0. */
   SCIP_Real weight = 0.116545517321418;
   cr_assert_eq(solveRow(TRUE, SCIP_VARTYPE_INTEGER, weight, -weight, 0.0, -1e20, -1e-4),
      SCIP_STATUS_INFEASIBLE);
   cr_assert_neq(solveRow(FALSE, SCIP_VARTYPE_INTEGER, weight, -weight, 0.0, -1e20, -1e-4),
      SCIP_STATUS_INFEASIBLE);
}

Test(integerenergy, signed_graph_edges)
{
   /* 98[x(x-1)+y(y-1)] + 2(x +/- y)^2 >= 0. */
   cr_assert_eq(solveRow(TRUE, SCIP_VARTYPE_INTEGER, 100.0, -98.0, -4.0, -1e20, -1.0),
      SCIP_STATUS_INFEASIBLE);
   cr_assert_eq(solveRow(TRUE, SCIP_VARTYPE_INTEGER, 100.0, -98.0, 4.0, -1e20, -1.0),
      SCIP_STATUS_INFEASIBLE);
}

Test(integerenergy, lower_side)
{
   cr_assert_eq(solveRow(TRUE, SCIP_VARTYPE_INTEGER, -1.0, 1.0, 0.0, 0.25, 1e20),
      SCIP_STATUS_INFEASIBLE);
}

Test(integerenergy, continuous_and_feasible_controls)
{
   cr_assert_neq(solveRow(TRUE, SCIP_VARTYPE_CONTINUOUS, 1.0, -1.0, 0.0, -1e20, -0.25),
      SCIP_STATUS_INFEASIBLE);
   cr_assert_neq(solveRow(TRUE, SCIP_VARTYPE_INTEGER, 1.0, -1.0, 0.0, -1e20, 0.0),
      SCIP_STATUS_INFEASIBLE);
   /* The graph-square residual is indefinite; no lower certificate exists. */
   cr_assert_neq(solveRow(TRUE, SCIP_VARTYPE_INTEGER, 1.0, 0.0, -3.0, -1e20, -1.0),
      SCIP_STATUS_INFEASIBLE);
}

Test(integerenergy, tolerance_and_large_arithmetic_controls)
{
   cr_assert_neq(solveRow(TRUE, SCIP_VARTYPE_INTEGER, 1.0, -1.0, 0.0, -1e20, -1e-12),
      SCIP_STATUS_INFEASIBLE);
   /* Widely separated dyadic coefficients exceed the exact capture cap.
    * This row is feasible at x=y=0, so declining must preserve the solve. */
   cr_assert_neq(solveRow(TRUE, SCIP_VARTYPE_INTEGER, 1e12, -1e-100, 0.0, -1e20, 0.0),
      SCIP_STATUS_INFEASIBLE);
}

Test(integerenergy, nonhalf_centers_and_disabled_row)
{
   /* The continuous centers +/-2/3 are not integer minimizers. */
   cr_assert_eq(solveRow(TRUE, SCIP_VARTYPE_INTEGER, 3.0, -4.0, 0.0, -1e20, -2.25),
      SCIP_STATUS_INFEASIBLE);
   cr_assert_eq(solveRow(TRUE, SCIP_VARTYPE_INTEGER, 3.0, 4.0, 0.0, -1e20, -2.25),
      SCIP_STATUS_INFEASIBLE);
   cr_assert_neq(solveRowState(TRUE, SCIP_VARTYPE_INTEGER, 1.0, -1.0, 0.0, -1e20, -0.25, TRUE),
      SCIP_STATUS_INFEASIBLE);
   cr_assert_neq(solveRowState(TRUE, SCIP_VARTYPE_INTEGER, 1.0, -1.0, 0.0, -1e20, -0.25, 2),
      SCIP_STATUS_INFEASIBLE);
   cr_assert_neq(solveRowState(TRUE, SCIP_VARTYPE_INTEGER, 1.0, -1.0, 0.0, -1e20, -0.25, 3),
      SCIP_STATUS_INFEASIBLE);
}

Test(integerenergy, changed_live_expression)
{
   /* Original x(x-1)+y(y-1)<=-1/4 is impossible. The public expression
    * setter relaxes its transformed body by1, so cutting it is invalid. */
   cr_assert_neq(solveRowState(TRUE, SCIP_VARTYPE_INTEGER, 1.0, -1.0, 0.0, -1e20, -0.25, 4),
      SCIP_STATUS_INFEASIBLE);
}

Test(integerenergy, relaxed_live_contracts)
{
   /* A retained impossible source row cannot authorize a cutoff after the
    * current variable type is relaxed, or the row is modifiable. */
   for( int state = 6; state <= 7; ++state )
      cr_assert_neq(solveRowState(TRUE, SCIP_VARTYPE_INTEGER, 1.0, -1.0, 0.0, -1e20, -0.25, state),
         SCIP_STATUS_INFEASIBLE);
}

Test(integerenergy, integrality_allowance)
{
   /* 1000[x(x-1)+y(y-1)] <= -2e-6 is exactly infeasible over the integers,
    * with gap 2e-6 > feastol. SCIP accepts x = 5e-7, y = 0 (within 1e-6 of
    * an integer, row value about -5e-4), so infeasibility must not be
    * reported: the integrality allowance is about 2e-3. */
   cr_assert_neq(solveRow(TRUE, SCIP_VARTYPE_INTEGER, 1000.0, -1000.0, 0.0, -1e20, -2e-6),
      SCIP_STATUS_INFEASIBLE);
   /* 2^27[x(x-1)+y(y-1)] <= -1: x = 2^-21 is accepted and satisfies the row
    * by about 63, although the exact integer gap is 1. */
   cr_assert_neq(solveRow(TRUE, SCIP_VARTYPE_INTEGER, 134217728.0, -134217728.0, 0.0, -1e20, -1.0),
      SCIP_STATUS_INFEASIBLE);
   /* The same row with a gap well above its allowance (about 268) still
    * acts, as on the ball_mk models. */
   cr_assert_eq(solveRow(TRUE, SCIP_VARTYPE_INTEGER, 134217728.0, -134217728.0, 0.0, -1e20, -1000.0),
      SCIP_STATUS_INFEASIBLE);
}

Test(integerenergy, stored_solution_refusal)
{
   /* A cutoff with a stored solution would end as "optimal" on it; the
    * refusal leaves the node-limited search running instead. */
   SCIP_Real weight = 0.116545517321418;
   SCIP_STATUS status = solveRowState(TRUE, SCIP_VARTYPE_INTEGER, weight, -weight, 0.0, -1e20, -1e-4, 8);
   cr_assert_neq(status, SCIP_STATUS_INFEASIBLE);
   cr_assert_neq(status, SCIP_STATUS_OPTIMAL);
}

Test(integerenergy, row_implied_box)
{
   /* With infinite upper bounds the evaluation error is bounded over the box
    * the row itself implies: 98[x(x-1)+y(y-1)] + 2(x-y)^2 <= -1 still acts,
    * and the 2^27 counterexample still refuses. */
   cr_assert_eq(solveRowState(TRUE, SCIP_VARTYPE_INTEGER, 100.0, -98.0, -4.0, -1e20, -1.0, 9),
      SCIP_STATUS_INFEASIBLE);
   cr_assert_neq(solveRowState(TRUE, SCIP_VARTYPE_INTEGER, 134217728.0, -134217728.0, 0.0, -1e20, -1.0, 9),
      SCIP_STATUS_INFEASIBLE);
}

Test(integerenergy, product_error_bound)
{
   /* A (b + 2^-50 x^2) <= 2^37 + 2^11 with A = 2^40 (1 + 2^-27) and
    * b = 2^-3 (1 + 2^-27): at x = 0 SCIP rounds A b = 2^37 + 2^11 + 2^-17 to
    * the side and accepts the point, so the exact gap 2^-17 is no proof. The
    * product's error bound must read both input magnitudes before updating. */
   SCIP* scip = NULL;
   SCIP_VAR* x = NULL;
   SCIP_EXPR* var = NULL;
   SCIP_EXPR* square = NULL;
   SCIP_EXPR* sum = NULL;
   SCIP_EXPR* product = NULL;
   SCIP_CONS* cons = NULL;
   SCIP_Real coefficient = ldexp(1.0, -50);
   SCIP_CALL_ABORT( SCIPcreate(&scip) );
   SCIP_CALL_ABORT( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL_ABORT( SCIPcreateProbBasic(scip, "integerenergy-product") );
   SCIP_CALL_ABORT( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL_ABORT( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL_ABORT( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL_ABORT( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL_ABORT( SCIPsetIntParam(scip, "presolving/integerenergy/maxrounds", 1) );
   SCIP_CALL_ABORT( SCIPsetLongintParam(scip, "limits/nodes", 0) );
   SCIP_CALL_ABORT( SCIPcreateVarBasic(scip, &x, "x", -1.0, 1.0, 0.0, SCIP_VARTYPE_INTEGER) );
   SCIP_CALL_ABORT( SCIPaddVar(scip, x) );
   SCIP_CALL_ABORT( SCIPcreateExprVar(scip, &var, x, NULL, NULL) );
   SCIP_CALL_ABORT( SCIPcreateExprPow(scip, &square, var, 2.0, NULL, NULL) );
   SCIP_CALL_ABORT( SCIPcreateExprSum(scip, &sum, 1, &square, &coefficient, ldexp(1.0 + ldexp(1.0, -27), -3), NULL, NULL) );
   SCIP_CALL_ABORT( SCIPcreateExprProduct(scip, &product, 1, &sum, ldexp(1.0 + ldexp(1.0, -27), 40), NULL, NULL) );
   SCIP_CALL_ABORT( SCIPcreateConsBasicNonlinear(scip, &cons, "energy", product, -SCIPinfinity(scip),
      ldexp(1.0, 37) + ldexp(1.0, 11)) );
   SCIP_CALL_ABORT( SCIPaddCons(scip, cons) );
   SCIP_CALL_ABORT( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &product) );
   SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &sum) );
   SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &square) );
   SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &var) );
   SCIP_CALL_ABORT( SCIPreleaseVar(scip, &x) );
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_neq(SCIPgetStatus(scip), SCIP_STATUS_INFEASIBLE);
   SCIP_CALL_ABORT( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}
