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

/**@file   power_domains.c
 * @brief  tests that power simplification preserves values and implicit domains
 */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/expr_pow.h"
#include "scip/expr_product.h"
#include "scip/expr_var.h"
#include "scip/expr_value.h"
#include "include/scip_test.h"

static SCIP* scip;
static SCIP_SOL* sol;
static SCIP_VAR* x;
static SCIP_VAR* nonnegative;
static SCIP_VAR* positive;
static SCIP_VAR* negative;

static
void setup(void)
{
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "power_domains") );
   SCIP_CALL( SCIPcreateVarBasic(scip, &x, "x", -2.0, 2.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &nonnegative, "n", 0.0, 2.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &positive, "p", 1.0, 2.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &negative, "m", -2.0, -1.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, x) );
   SCIP_CALL( SCIPaddVar(scip, nonnegative) );
   SCIP_CALL( SCIPaddVar(scip, positive) );
   SCIP_CALL( SCIPaddVar(scip, negative) );
   SCIP_CALL( SCIPcreateSol(scip, &sol, NULL) );
}

static
void teardown(void)
{
   SCIP_CALL( SCIPfreeSol(scip, &sol) );
   SCIP_CALL( SCIPreleaseVar(scip, &negative) );
   SCIP_CALL( SCIPreleaseVar(scip, &positive) );
   SCIP_CALL( SCIPreleaseVar(scip, &nonnegative) );
   SCIP_CALL( SCIPreleaseVar(scip, &x) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

TestSuite(power_domains, .init = setup, .fini = teardown);

/** Checks the original and simplified expressions at valid and invalid points, and checks idempotence. */
static
void checkExprDomain(
   SCIP_EXPR*            expr,
   const char*           input,
   SCIP_VAR*             var,
   const SCIP_Real*      points,
   int                   npoints
   )
{
   SCIP_EXPR* simplified;
   SCIP_EXPR* repeated;
   SCIP_Bool changed;
   SCIP_Bool infeasible;
   SCIP_Real* originalvals;
   SCIP_EXPRITER* it;
   SCIP_EXPR* node;
   int i;

   /* Simplification can replace descendants in expr, so retain the original evaluations first. */
   SCIP_CALL( SCIPallocBufferArray(scip, &originalvals, npoints) );
   for( i = 0; i < npoints; ++i )
   {
      SCIP_CALL( SCIPsetSolVal(scip, sol, var, points[i]) );
      SCIP_CALL( SCIPevalExpr(scip, expr, sol, 0) );
      originalvals[i] = SCIPexprGetEvalValue(expr);
   }
   SCIP_CALL( SCIPsimplifyExpr(scip, expr, &simplified, &changed, &infeasible, NULL, NULL) );
   cr_assert_not(infeasible);
   SCIP_CALL( SCIPcreateExpriter(scip, &it) );
   SCIP_CALL( SCIPexpriterInit(it, simplified, SCIP_EXPRITER_DFS, FALSE) );
   for( node = SCIPexpriterGetCurrent(it); !SCIPexpriterIsEnd(it); node = SCIPexpriterGetNext(it) )
   {
      if( SCIPisExprPower(scip, node) || SCIPisExprSignpower(scip, node) )
         cr_expect(SCIPisFinite(SCIPgetExponentExprPow(node)), "finite inputs created a nonfinite exponent: %s", input);
   }
   SCIPfreeExpriter(&it);
   for( i = 0; i < npoints; ++i )
   {
      SCIP_Real originalval = originalvals[i];
      SCIP_Real simplifiedval;

      SCIP_CALL( SCIPsetSolVal(scip, sol, var, points[i]) );
      SCIP_CALL( SCIPevalExpr(scip, simplified, sol, 0) );
      simplifiedval = SCIPexprGetEvalValue(simplified);
      cr_expect_eq(originalval == SCIP_INVALID, simplifiedval == SCIP_INVALID,
         "%s at %g changed domain: %g -> %g", input, points[i], originalval, simplifiedval);
      if( originalval != SCIP_INVALID && simplifiedval != SCIP_INVALID )
      {
         cr_expect_float_eq(originalval, simplifiedval, 1e-12 * MAX(1.0, REALABS(originalval)),
            "%s at %g changed value", input, points[i]);
      }
   }
   SCIP_CALL( SCIPsimplifyExpr(scip, simplified, &repeated, &changed, &infeasible, NULL, NULL) );
   cr_expect_not(infeasible);
   cr_expect_not(changed, "%s is not simplified to a stable representation", input);
   cr_expect_eq(SCIPcompareExpr(scip, simplified, repeated), 0);
   SCIP_CALL( SCIPreleaseExpr(scip, &repeated) );
   SCIP_CALL( SCIPreleaseExpr(scip, &simplified) );
   SCIPfreeBufferArray(scip, &originalvals);
}

static
void checkDomain(
   const char*           input,
   SCIP_VAR*             var,
   const SCIP_Real*      points,
   int                   npoints
   )
{
   SCIP_EXPR* expr;

   SCIP_CALL( SCIPparseExpr(scip, &expr, input, NULL, NULL, NULL) );
   checkExprDomain(expr, input, var, points, npoints);
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
}

Test(power_domains, fractional_products)
{
   SCIP_Real points[] = {-2.0, -1.0, 0.0, 1.0, 2.0};

   checkDomain("<x>^0.5 * <x>^0.5", x, points, 5);
   checkDomain("<x>^0.2 * <x>^0.8", x, points, 5);
   checkDomain("<x>^(-0.5) * <x>^(-0.5)", x, points, 5);
   checkDomain("<x>^(-0.5) * <x>", x, points, 5);
   checkDomain("(<x>^0.2)^1.25*(<x>^0.2)^1.25*(<x>^0.2)^1.25*(<x>^0.2)^1.25", x, points, 5);
}

Test(power_domains, product_and_nested_poles)
{
   SCIP_Real points[] = {-2.0, -1.0, 0.0, 1.0, 2.0};

   checkDomain("<x> * <x>^(-1)", x, points, 5);
   checkDomain("<x>^(-1) * <x>^2", x, points, 5);
   checkDomain("(<x>^(-1))^(-1)", x, points, 5);
   checkDomain("(<x>^(-2))^(-0.5)", x, points, 5);
   checkDomain("(<x>^(-0.5))^(-0.5)", x, points, 5);
   checkDomain("<x>^0.5 * (<x>^2)^(-0.5)", x, points, 5);
}

Test(power_domains, signed_power_values_and_domains)
{
   SCIP_Real points[] = {-2.0, -1.0, 0.0, 1.0, 2.0};

   checkDomain("<x>^2 * signpower(<x>,2.5)", x, points, 5);
   checkDomain("signpower(<x>,2.5) * <x>^2", x, points, 5);
   checkDomain("signpower(<x>^2,2)", x, points, 5);
   checkDomain("signpower(<x>^0.5,2)", x, points, 5);
   checkDomain("signpower(<x>^(-1),2)", x, points, 5);
   checkDomain("signpower(<x>,2.5) * <x>^(-2)", x, points, 5);
   checkDomain("signpower(<x>,2) * <x>^(-0.5)", x, points, 5);
}

Test(power_domains, nested_negative_odd_powers)
{
   SCIP_Real points[] = {-2.0, -1.0, 0.0, 1.0, 2.0};

   checkDomain("(<x>^2)^(-0.5)", x, points, 5);
   checkDomain("(<x>^4)^(-0.75)", x, points, 5);
   checkDomain("(<x>^(-2))^0.5", x, points, 5);
   checkDomain("(<x>^2)^(-1)", x, points, 5);
}

Test(power_domains, large_integer_parities)
{
   SCIP_Real points[] = {-1.0, 0.0, 1.0};
   SCIP_Real negativepoint[] = {-1.0};

   checkDomain("signpower(<x>,2) * <x>^2147483649", x, points, 3);
   checkDomain("signpower(<x>,1.5) * signpower(<x>,2147483647.5)", x, points, 3);
   checkDomain("abs(<x>)^2147483649", x, points, 3);
   checkDomain("signpower(<m>,2147483650) * <m>^(-2147483649)", negative, negativepoint, 1);
   checkDomain("signpower(<x>,2) * <x>^2147483650", x, points, 3);
   checkDomain("signpower(<x>,2147483649)", x, points, 3);
   checkDomain("signpower(<x>^3,2147483649)", x, points, 3);
}

Test(power_domains, inexact_exponent_combinations)
{
   SCIP_Real points[] = {-1.0, 0.0, 1.0};
   SCIP_EXPR* base;
   SCIP_EXPR* inner;
   SCIP_EXPR* expr;
   SCIP_EXPR* children[2];

   checkDomain("<x> * <x>^9007199254740992", x, points, 3);
   checkDomain("(<x>^9007199254740991)^3", x, points, 3);
   checkDomain("(<x>^1e-200)^1e-200", x, points, 3);
   checkDomain("signpower(<x>^9007199254740991,1e19)", x, points, 3);
   checkDomain("<x> * <x>^9007199254740991", x, points, 3);

   /* Construct finite exponents above the textual parser's solver-infinity limit through the public API. */
   SCIP_CALL( SCIPcreateExprVar(scip, &base, x, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprPow(scip, &inner, base, 1e200, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprPow(scip, &expr, inner, 1e200, NULL, NULL) );
   checkExprDomain(expr, "nested finite exponent overflow", x, points, 3);
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &inner) );

   SCIP_CALL( SCIPcreateExprPow(scip, &inner, base, 1e308, NULL, NULL) );
   children[0] = children[1] = inner;
   SCIP_CALL( SCIPcreateExprProduct(scip, &expr, 2, children, 1.0, NULL, NULL) );
   checkExprDomain(expr, "identical factors with a finite exponent overflow", x, points, 3);
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &inner) );
   SCIP_CALL( SCIPreleaseExpr(scip, &base) );
}

Test(power_domains, globally_valid_merges)
{
   SCIP_EXPR* expr;
   SCIP_EXPR* simplified;
   SCIP_Bool changed;
   SCIP_Bool infeasible;
   SCIP_Real nonnegativepoints[] = {0.0, 1.0, 2.0};
   SCIP_Real positivepoints[] = {1.0, 1.5, 2.0};
   SCIP_Real negativepoints[] = {-2.0, -1.5, -1.0};

   checkDomain("<n>^0.5 * <n>^0.5", nonnegative, nonnegativepoints, 3);
   checkDomain("<p> * <p>^(-1)", positive, positivepoints, 3);
   checkDomain("<m> * <m>^(-1)", negative, negativepoints, 3);
   checkDomain("(<p>^(-1))^(-1)", positive, positivepoints, 3);
   SCIP_CALL( SCIPparseExpr(scip, &expr, "<n>^0.5 * <n>^0.5", NULL, NULL, NULL) );
   SCIP_CALL( SCIPsimplifyExpr(scip, expr, &simplified, &changed, &infeasible, NULL, NULL) );
   cr_assert(SCIPisExprVar(scip, simplified));
   cr_expect_eq(SCIPgetVarExprVar(simplified), nonnegative);
   SCIP_CALL( SCIPreleaseExpr(scip, &simplified) );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   SCIP_CALL( SCIPparseExpr(scip, &expr, "<p> * <p>^(-1)", NULL, NULL, NULL) );
   SCIP_CALL( SCIPsimplifyExpr(scip, expr, &simplified, &changed, &infeasible, NULL, NULL) );
   cr_assert(SCIPisExprValue(scip, simplified));
   cr_expect_eq(SCIPgetValueExprValue(simplified), 1.0);
   SCIP_CALL( SCIPreleaseExpr(scip, &simplified) );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
}
