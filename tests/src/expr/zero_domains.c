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

/**@file   zero_domains.c
 * @brief  zero-valued expressions retain the domains of their descendants
 */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/expr_product.h"
#include "scip/expr_sum.h"
#include "scip/expr_entropy.h"
#include "scip/expr_log.h"
#include "include/scip_test.h"

static SCIP* scip;
static SCIP_VAR* x;
static SCIP_SOL* sol;

static void setup(void)
{
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "zero_domains") );
   SCIP_CALL( SCIPcreateVarBasic(scip, &x, "x", -2.0, 2.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, x) );
   SCIP_CALL( SCIPcreateSol(scip, &sol, NULL) );
}

static void teardown(void)
{
   SCIP_CALL( SCIPfreeSol(scip, &sol) );
   SCIP_CALL( SCIPreleaseVar(scip, &x) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

TestSuite(zero_domains, .init = setup, .fini = teardown);

static void checkDomain(SCIP_EXPR* expr)
{
   SCIP_EXPR* simplified;
   SCIP_EXPR* repeated;
   SCIP_Bool changed;
   SCIP_Bool infeasible;
   SCIP_Real points[] = {-1.0, 0.0, 1.0};
   SCIP_Real originalvals[3];
   SCIP_EXPRITER* it;
   SCIP_EXPR* node;
   int i;

   /* Simplification may replace descendants in the input DAG, so record the original values first. */
   for( i = 0; i < 3; ++i )
   {
      SCIP_CALL( SCIPsetSolVal(scip, sol, x, points[i]) );
      SCIP_CALL( SCIPevalExpr(scip, expr, sol, 0) );
      originalvals[i] = SCIPexprGetEvalValue(expr);
   }
   SCIP_CALL( SCIPsimplifyExpr(scip, expr, &simplified, &changed, &infeasible, NULL, NULL) );
   cr_assert_not(infeasible);
   SCIP_CALL( SCIPcreateExpriter(scip, &it) );
   SCIP_CALL( SCIPexpriterInit(it, simplified, SCIP_EXPRITER_DFS, FALSE) );
   for( node = SCIPexpriterGetCurrent(it); !SCIPexpriterIsEnd(it); node = SCIPexpriterGetNext(it) )
   {
      int c;
      if( !SCIPisExprProduct(scip, node) || SCIPgetCoefExprProduct(node) != 0.0 )
         continue;
      for( c = 0; c < SCIPexprGetNChildren(node); ++c )
         cr_expect_not(SCIPisExprValue(scip, SCIPexprGetChildren(node)[c]),
            "zero products must not request auxiliary variables for literal factors");
   }
   SCIPfreeExpriter(&it);
   for( i = 0; i < 3; ++i )
   {
      SCIP_Real originalval = originalvals[i];
      SCIP_Real simplifiedval;
      SCIP_CALL( SCIPsetSolVal(scip, sol, x, points[i]) );
      SCIP_CALL( SCIPevalExpr(scip, simplified, sol, 0) );
      simplifiedval = SCIPexprGetEvalValue(simplified);
      cr_expect_eq(originalval == SCIP_INVALID, simplifiedval == SCIP_INVALID,
         "domain changed at x=%g: %g -> %g", points[i], originalval, simplifiedval);
      if( originalval != SCIP_INVALID && simplifiedval != SCIP_INVALID )
         cr_expect_float_eq(originalval, simplifiedval, 1e-12);
   }
   SCIP_CALL( SCIPsimplifyExpr(scip, simplified, &repeated, &changed, &infeasible, NULL, NULL) );
   cr_expect_not(infeasible);
   cr_expect_not(changed);
   cr_expect_eq(SCIPcompareExpr(scip, simplified, repeated), 0);
   SCIP_CALL( SCIPreleaseExpr(scip, &repeated) );
   SCIP_CALL( SCIPreleaseExpr(scip, &simplified) );
}

/* z*log(z) becomes -entropy(z), which is bounded near zero, also when z can be zero; the zero product 0*log(z) next
 * to it keeps z = 0 outside the domain, as in the product
 */
Test(zero_domains, entropy_rewrite_keeps_domain)
{
   const char* inputs[] = {"(<x>+1) * log(<x>+1)", "<x> * log(<x>)"};
   int i;
   for( i = 0; i < 2; ++i )
   {
      SCIP_EXPR* expr;
      SCIP_EXPR* simplified;
      SCIP_EXPR* entropy = NULL;
      SCIP_EXPR* marker = NULL;
      SCIP_Bool changed;
      SCIP_Bool infeasible;
      int c;

      SCIP_CALL( SCIPparseExpr(scip, &expr, inputs[i], NULL, NULL, NULL) );
      SCIP_CALL( SCIPsimplifyExpr(scip, expr, &simplified, &changed, &infeasible, NULL, NULL) );
      cr_assert_not(infeasible);
      cr_assert(SCIPisExprSum(scip, simplified), "%s: no sum after simplification", inputs[i]);
      cr_assert_eq(SCIPexprGetNChildren(simplified), 2, "%s: %d terms", inputs[i], SCIPexprGetNChildren(simplified));
      for( c = 0; c < 2; ++c )
      {
         SCIP_EXPR* child = SCIPexprGetChildren(simplified)[c];
         if( SCIPisExprEntropy(scip, child) )
         {
            entropy = child;
            cr_expect_eq(SCIPgetCoefsExprSum(simplified)[c], -1.0);
         }
         else if( SCIPisExprProduct(scip, child) && SCIPgetCoefExprProduct(child) == 0.0 )
            marker = child;
      }
      cr_assert_not_null(entropy, "%s: no entropy term", inputs[i]);
      cr_assert_not_null(marker, "%s: no zero product", inputs[i]);
      cr_assert_eq(SCIPexprGetNChildren(marker), 1);
      cr_assert(SCIPisExprLog(scip, SCIPexprGetChildren(marker)[0]));
      cr_expect_eq(SCIPcompareExpr(scip, SCIPexprGetChildren(SCIPexprGetChildren(marker)[0])[0],
         SCIPexprGetChildren(entropy)[0]), 0);
      SCIP_CALL( SCIPreleaseExpr(scip, &simplified) );

      /* same values, and z = 0 (x = -1, or x = 0) stays outside the domain */
      checkDomain(expr);
      SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   }
}

Test(zero_domains, zero_powers_and_products)
{
   const char* inputs[] = {"(<x>^(-1))^0", "0 * <x>^(-1)", "0 * log(<x>)",
      "0 * (<x>^0.5)", "<x> * log(<x>)", "(<x>^2)^0", "2 * (0 * log(<x>))"};
   int i;
   for( i = 0; i < 7; ++i )
   {
      SCIP_EXPR* expr;
      SCIP_CALL( SCIPparseExpr(scip, &expr, inputs[i], NULL, NULL, NULL) );
      checkDomain(expr);
      SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   }
}

Test(zero_domains, cancellations)
{
   const char* inputs[] = {"log(<x>)-log(<x>)", "1/<x>-1/<x>",
      "1+log(<x>)-log(<x>)", "<x>+log(<x>)-log(<x>)",
      "log(<x>)-log(<x>)+(<x>^0.5)-(<x>^0.5)"};
   int i;
   for( i = 0; i < 5; ++i )
   {
      SCIP_EXPR* expr;
      SCIP_CALL( SCIPparseExpr(scip, &expr, inputs[i], NULL, NULL, NULL) );
      checkDomain(expr);
      SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   }
}

Test(zero_domains, expanded_cancellations)
{
   const char* inputs[] = {"<x> * (1 + <x>^0.5 - <x>^0.5)",
      "(2 + <x>) * (1 + <x>^0.5 - <x>^0.5)",
      "-2 * (1 + <x>^(-1) - <x>^(-1)) * <x>",
      "exp(<x>) * cos(<x>) * (1 + <x>^0.5 - <x>^0.5)"};
   int i;
   for( i = 0; i < 4; ++i )
   {
      SCIP_EXPR* expr;
      if( i == 3 )
      {
         SCIP_CALL( SCIPsetBoolParam(scip, "expr/prod/expandalways", TRUE) );
      }
      SCIP_CALL( SCIPparseExpr(scip, &expr, inputs[i], NULL, NULL, NULL) );
      checkDomain(expr);
      SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   }
}

Test(zero_domains, explicit_zero_coefficients)
{
   SCIP_EXPR* child;
   SCIP_EXPR* expr;
   SCIP_Real zero = 0.0;
   SCIP_CALL( SCIPparseExpr(scip, &child, "<x>^(-1)", NULL, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprProduct(scip, &expr, 1, &child, 0.0, NULL, NULL) );
   checkDomain(expr);
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   SCIP_CALL( SCIPcreateExprSum(scip, &expr, 1, &child, &zero, 2.0, NULL, NULL) );
   checkDomain(expr);
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &child) );
}

Test(zero_domains, literal_factors_in_zero_products)
{
   SCIP_EXPR* partial;
   SCIP_EXPR* value;
   SCIP_EXPR* expr;
   SCIP_EXPR* children[3];

   SCIP_CALL( SCIPparseExpr(scip, &partial, "<x>^(-1)", NULL, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprValue(scip, &value, 0.0, NULL, NULL) );
   children[0] = value;
   children[1] = partial;
   SCIP_CALL( SCIPcreateExprProduct(scip, &expr, 2, children, 1.0, NULL, NULL) );
   checkDomain(expr);
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &value) );

   SCIP_CALL( SCIPcreateExprValue(scip, &value, 2.0, NULL, NULL) );
   children[0] = value;
   SCIP_CALL( SCIPcreateExprProduct(scip, &expr, 2, children, 0.0, NULL, NULL) );
   checkDomain(expr);
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &value) );

   /* Folding two literal coefficients can create zero while a partial factor must be retained. */
   SCIP_CALL( SCIPcreateExprValue(scip, &value, 1e-200, NULL, NULL) );
   children[0] = children[1] = value;
   children[2] = partial;
   SCIP_CALL( SCIPcreateExprProduct(scip, &expr, 3, children, 1.0, NULL, NULL) );
   checkDomain(expr);
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &value) );

   SCIP_CALL( SCIPcreateExprValue(scip, &value, 2.0, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprProduct(scip, &expr, 1, &value, 0.0, NULL, NULL) );
   checkDomain(expr);
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &value) );
   SCIP_CALL( SCIPreleaseExpr(scip, &partial) );
}

Test(zero_domains, invalid_constant_powers)
{
   const char* inputs[] = {"(-1)^0.5", "(-1e-15)^0.5", "0 * ((-1)^0.5)", "(((-1)^0.5))^0"};
   int i;
   for( i = 0; i < 4; ++i )
   {
      SCIP_EXPR* expr;
      SCIP_CALL( SCIPparseExpr(scip, &expr, inputs[i], NULL, NULL, NULL) );
      checkDomain(expr);
      SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   }
}

Test(zero_domains, entropy_domains)
{
   const char* inputs[] = {"entropy(-1)", "0 * entropy(-1)", "entropy(<x>)-entropy(<x>)",
      "0 * entropy(<x>)", "(entropy(<x>))^0", "0 * entropy(0)"};
   int i;
   for( i = 0; i < 6; ++i )
   {
      SCIP_EXPR* expr;
      SCIP_CALL( SCIPparseExpr(scip, &expr, inputs[i], NULL, NULL, NULL) );
      checkDomain(expr);
      SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   }
}

Test(zero_domains, zero_product_callbacks)
{
   SCIP_EXPR* child;
   SCIP_EXPR* children[11];
   SCIP_EXPR* expr;
   SCIP_INTERVAL bounds[11];
   SCIP_INTERVAL outputbounds;
   SCIP_Real coefs[11];
   SCIP_Real refs[11];
   SCIP_Real constant;
   SCIP_Bool branchcand[11];
   SCIP_Bool infeasible;
   SCIP_Bool success;
   SCIP_Bool islocal;
   int i;

   SCIP_CALL( SCIPparseExpr(scip, &child, "log(<x>)", NULL, NULL, NULL) );
   for( i = 0; i < 11; ++i )
   {
      children[i] = child;
      SCIPintervalSetBounds(&bounds[i], -2.0, 2.0);
      refs[i] = 0.0;
      branchcand[i] = TRUE;
   }
   SCIP_CALL( SCIPcreateExprProduct(scip, &expr, 11, children, 0.0, NULL, NULL) );
   SCIP_CALL( SCIPcallExprEstimate(scip, expr, bounds, bounds, refs, TRUE, 1.0,
      coefs, &constant, &islocal, &success, branchcand) );
   cr_expect(success);
   cr_expect_not(islocal);
   cr_expect_eq(constant, 0.0);
   for( i = 0; i < 11; ++i )
   {
      cr_expect_eq(coefs[i], 0.0);
      cr_expect_not(branchcand[i]);
   }
   SCIPintervalSetBounds(&outputbounds, 1.0, 2.0);
   SCIP_CALL( SCIPcallExprReverseprop(scip, expr, outputbounds, bounds, &infeasible) );
   cr_expect(infeasible);
   SCIPintervalSetBounds(&outputbounds, -1.0, 1.0);
   SCIP_CALL( SCIPcallExprReverseprop(scip, expr, outputbounds, bounds, &infeasible) );
   cr_expect_not(infeasible);
   SCIPintervalSetEmpty(&bounds[10]);
   SCIP_CALL( SCIPcallExprReverseprop(scip, expr, outputbounds, bounds, &infeasible) );
   cr_expect(infeasible);
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &child) );
}

Test(zero_domains, feasibility_margin_boundary)
{
   SCIP_EXPR* expr;
   SCIP_Bool unproven;

   SCIP_CALL( SCIPchgVarLb(scip, x, SCIPfeastol(scip)) );
   /* Subtraction in the bound check rounds this violation to exactly feastol, which is accepted. */
   cr_expect_not(SCIPisFeasLT(scip, -1e-23, SCIPvarGetLbGlobal(x)));
   SCIP_CALL( SCIPparseExpr(scip, &expr, "<x>^0.5", NULL, NULL, NULL) );
   SCIP_CALL( SCIPexprHasUnprovenDomain(scip, expr, &unproven) );
   cr_expect(unproven);
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   SCIP_CALL( SCIPparseExpr(scip, &expr, "entropy(<x>)", NULL, NULL, NULL) );
   SCIP_CALL( SCIPexprHasUnprovenDomain(scip, expr, &unproven) );
   cr_expect(unproven);
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   SCIP_CALL( SCIPparseExpr(scip, &expr, "0^0.5", NULL, NULL, NULL) );
   SCIP_CALL( SCIPexprHasUnprovenDomain(scip, expr, &unproven) );
   cr_expect_not(unproven); /* the literal zero has no variable-bound tolerance */
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
}

Test(zero_domains, powered_zero_products)
{
   const char* inputs[] = {"((<x>^0.5)-(<x>^0.5))^2", "((<x>^0.5)-(<x>^0.5))^(-1)",
      "((<x>^(-1))^0-1)^2", "(0 * (<x>^0.5))^2", "(0 * log(<x>+1))^2",
      "(0 * entropy(<x>+1))^2", "(0 * (<x>^0.5))^(-1)",
      "(2 * (0 * (<x>^0.5)))^2", "((<x>^0.5)-(<x>^0.5))^0.5",
      "((<x>^0.5)-(<x>^0.5))^(-0.5)"};
   int i;
   for( i = 0; i < 10; ++i )
   {
      SCIP_EXPR* expr;
      SCIP_CALL( SCIPparseExpr(scip, &expr, inputs[i], NULL, NULL, NULL) );
      checkDomain(expr);
      SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   }
   SCIP_CALL( SCIPsetBoolParam(scip, "expr/pow/distribfracexponent", TRUE) );
   for( i = 8; i < 10; ++i )
   {
      SCIP_EXPR* expr;
      SCIP_CALL( SCIPparseExpr(scip, &expr, inputs[i], NULL, NULL, NULL) );
      checkDomain(expr);
      SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   }
}
