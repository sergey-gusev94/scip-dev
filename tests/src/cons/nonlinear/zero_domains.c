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
 * @brief  domains survive zero simplification and redundant nonlinear constraints
 */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_nonlinear.c"
#include "include/scip_test.h"

static void checkSolve(const char* expression, SCIP_Bool fixzero, SCIP_Real expected, SCIP_Bool infeasible)
{
   SCIP* scip;
   SCIP_VAR* x;
   SCIP_VAR* y;
   SCIP_CONS* cons;
   SCIP_Bool success;
   char row[SCIP_MAXSTRLEN];

   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "retained-domains") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &x, "x", -2.0, 2.0, 1.0, SCIP_VARTYPE_INTEGER) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &y, "y", -2.0, 2.0, 1.0, SCIP_VARTYPE_INTEGER) );
   SCIP_CALL( SCIPaddVar(scip, x) );
   SCIP_CALL( SCIPaddVar(scip, y) );
   if( fixzero )
   {
      SCIP_CALL( SCIPparseCons(scip, &cons, "[linear] <fix>: <x> + <y> == 0",
         TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
      cr_assert(success);
      SCIP_CALL( SCIPaddCons(scip, cons) );
      SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   }
   (void)SCIPsnprintf(row, SCIP_MAXSTRLEN, "[nonlinear] <domain>: %s", expression);
   SCIP_CALL( SCIPparseCons(scip, &cons, row,
      TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_expect_eq(SCIPgetStatus(scip), infeasible ? SCIP_STATUS_INFEASIBLE : SCIP_STATUS_OPTIMAL);
   if( !infeasible )
   {
      SCIP_SOL* sol = SCIPgetBestSol(scip);
      cr_assert_not_null(sol);
      cr_expect_float_eq(SCIPgetSolOrigObj(scip, sol), expected, 1e-6);
      cr_expect_float_eq(SCIPgetDualbound(scip), expected, 1e-6);
   }
   SCIP_CALL( SCIPreleaseVar(scip, &y) );
   SCIP_CALL( SCIPreleaseVar(scip, &x) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}

/** Exercise domain-only zero products through default nonlinear detection and an actual LP solve. */
static
void checkLiteralZeroProductLP(
   SCIP_Bool             underflow
   )
{
   SCIP* scip;
   SCIP_VAR* x;
   SCIP_VAR* z;
   SCIP_EXPR* scalar;
   SCIP_EXPR* reciprocal;
   SCIP_EXPR* curve;
   SCIP_EXPR* zexpr;
   SCIP_EXPR* marker;
   SCIP_EXPR* root;
   SCIP_EXPR* children[3];
   SCIP_Real coefs[3] = {1.0, 1.0, -1.0};
   SCIP_CONS* cons;
   SCIP_SOL* sol;

   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "literal-zero-product-lp") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &x, "x", 0.0, 1.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &z, "z", -1.0, 5.0, 1.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, x) );
   SCIP_CALL( SCIPaddVar(scip, z) );
   SCIP_CALL( SCIPparseExpr(scip, &reciprocal, "1/(0.001+0.999*<x>)", NULL, NULL, NULL) );
   SCIP_CALL( SCIPparseExpr(scip, &curve, "(<x>-0.7)^2", NULL, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprVar(scip, &zexpr, z, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprValue(scip, &scalar, underflow ? 1e-200 : 0.0, NULL, NULL) );
   children[0] = scalar;
   children[1] = underflow ? scalar : reciprocal;
   children[2] = reciprocal;
   /* In the second path, folding two nonzero literal factors produces a zero coefficient. */
   SCIP_CALL( SCIPcreateExprProduct(scip, &marker, underflow ? 3 : 2, children,
      underflow ? 1.0 : 0.0, NULL, NULL) );
   children[0] = curve;
   children[1] = marker;
   children[2] = zexpr;
   SCIP_CALL( SCIPcreateExprSum(scip, &root, 3, children, coefs, 0.0, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, "epigraph", root, -SCIPinfinity(scip), 0.0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_expect_gt(SCIPgetNLPs(scip), 0);
   cr_expect_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   sol = SCIPgetBestSol(scip);
   cr_assert_not_null(sol);
   cr_expect_float_eq(SCIPgetSolOrigObj(scip, sol), 0.0, 1e-6);
   cr_expect_float_eq(SCIPgetDualbound(scip), 0.0, 1e-6);

   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPreleaseExpr(scip, &root) );
   SCIP_CALL( SCIPreleaseExpr(scip, &marker) );
   SCIP_CALL( SCIPreleaseExpr(scip, &scalar) );
   SCIP_CALL( SCIPreleaseExpr(scip, &zexpr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &curve) );
   SCIP_CALL( SCIPreleaseExpr(scip, &reciprocal) );
   SCIP_CALL( SCIPreleaseVar(scip, &z) );
   SCIP_CALL( SCIPreleaseVar(scip, &x) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}

Test(nonlinear_zero_domains, literal_factors_in_zero_product, .timeout = 30)
{
   checkLiteralZeroProductLP(FALSE);
}

Test(nonlinear_zero_domains, underflowed_factors_in_zero_product, .timeout = 30)
{
   checkLiteralZeroProductLP(TRUE);
}

Test(nonlinear_zero_domains, canceled_partial_terms, .timeout = 30)
{
   checkSolve("log(<x>+<y>)-log(<x>+<y>) == 0", TRUE, 0.0, TRUE);
   checkSolve("1/(<x>+<y>)-1/(<x>+<y>) == 0", TRUE, 0.0, TRUE);
}

Test(nonlinear_zero_domains, zero_powers_and_coefficients, .timeout = 30)
{
   checkSolve("((<x>+<y>)^(-1))^0 == 1", TRUE, 0.0, TRUE);
   checkSolve("0 * log(<x>+<y>) == 0", TRUE, 0.0, TRUE);
   checkSolve("0 * ((<x>+<y>)^(-1)) * <x> == 0", TRUE, 0.0, TRUE);
}

Test(nonlinear_zero_domains, strict_log_product, .timeout = 30)
{
   checkSolve("(<x>+<y>) * log(<x>+<y>) == 0", TRUE, 0.0, TRUE);
}

Test(nonlinear_zero_domains, invalid_entropy_constants, .timeout = 30)
{
   checkSolve("0 * entropy(-1) == 0", FALSE, 0.0, TRUE);
   checkSolve("0 * entropy(<x>+<y>-1) == 0", TRUE, 0.0, TRUE);
}

Test(nonlinear_zero_domains, powered_domain_zero, .timeout = 30)
{
   /* The left side is zero wherever the square-root child is defined, so it cannot equal one. */
   checkSolve("(((<x>+<y>)^0.5)-((<x>+<y>)^0.5))^2 == 1", FALSE, 0.0, TRUE);
}

Test(nonlinear_zero_domains, redundant_domain_rows, .timeout = 30)
{
   checkSolve("log(<x>+<y>) >= -100", FALSE, 1.0, FALSE);
   checkSolve("(<x>+<y>)^0.5 <= 10", FALSE, 0.0, FALSE);
}

Test(nonlinear_zero_domains, valid_zero_endpoints, .timeout = 30)
{
   checkSolve("0 * ((<x>+<y>)^0.5) == 0", FALSE, 0.0, FALSE);
   checkSolve("((<x>+<y>)^2)^0 == 1", TRUE, 0.0, FALSE);
}

Test(nonlinear_zero_domains, marker_detection_visits_shared_dag_once)
{
   SCIP* scip;
   SCIP_EXPR* leaf;
   SCIP_EXPR* root;
   SCIP_EXPR* next;
   SCIP_EXPR* children[2];
   SCIP_EXPRITER* it;
   int nvisited;
   int i;

   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "marker-dag") );
   SCIP_CALL( SCIPcreateExprValue(scip, &leaf, 1.0, NULL, NULL) );
   root = leaf;
   SCIPcaptureExpr(root);
   for( i = 0; i < 100; ++i )
   {
      children[0] = root;
      children[1] = root;
      SCIP_CALL( SCIPcreateExprSum(scip, &next, 2, children, NULL, 0.0, NULL, NULL) );
      SCIP_CALL( SCIPreleaseExpr(scip, &root) );
      root = next;
   }
   SCIP_CALL( SCIPcreateExpriter(scip, &it) );
   SCIP_CALL( SCIPexpriterInit(it, NULL, SCIP_EXPRITER_DFS, FALSE) );
   SCIPexpriterSetStagesDFS(it, SCIP_EXPRITER_LEAVEEXPR);
   nvisited = markDomainZeroExprs(scip, it, root);
   cr_expect_eq(nvisited, 101);
   cr_expect_eq(SCIPexpriterGetExprUserData(it, root).intval, FALSE);
   cr_expect_eq(markDomainZeroExprs(scip, it, root), 0);
   SCIPfreeExpriter(&it);
   SCIP_CALL( SCIPreleaseExpr(scip, &root) );
   SCIP_CALL( SCIPcreateExprProduct(scip, &root, 1, &leaf, 0.0, NULL, NULL) );
   for( i = 0; i < 100; ++i )
   {
      children[0] = root;
      children[1] = root;
      SCIP_CALL( SCIPcreateExprSum(scip, &next, 2, children, NULL, 0.0, NULL, NULL) );
      SCIP_CALL( SCIPreleaseExpr(scip, &root) );
      root = next;
   }
   SCIP_CALL( SCIPcreateExpriter(scip, &it) );
   SCIP_CALL( SCIPexpriterInit(it, NULL, SCIP_EXPRITER_DFS, FALSE) );
   SCIPexpriterSetStagesDFS(it, SCIP_EXPRITER_LEAVEEXPR);
   cr_expect_eq(markDomainZeroExprs(scip, it, root), 102);
   cr_expect_eq(SCIPexpriterGetExprUserData(it, root).intval, TRUE);
   SCIPfreeExpriter(&it);
   SCIP_CALL( SCIPreleaseExpr(scip, &root) );
   SCIP_CALL( SCIPreleaseExpr(scip, &leaf) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}

Test(nonlinear_zero_domains, zero_product_is_not_bilinear)
{
   SCIP* scip;
   SCIP_VAR* x;
   SCIP_VAR* y;
   SCIP_EXPR* xexpr;
   SCIP_EXPR* yexpr;
   SCIP_EXPR* logexpr;
   SCIP_EXPR* product;
   SCIP_EXPR* children[2];
   SCIP_CONS* cons;
   SCIP_CONS* transformed;
   SCIP_EXPR* root;
   SCIP_CONSHDLR* conshdlr;
   SCIP_VAR* xaux;
   SCIP_VAR* yaux;
   SCIP_VAR* waux;
   SCIP_Bool cutoff;

   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "zero-product-bilinear-registry") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &x, "x", 1.0, 2.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &y, "y", 0.0, 2.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, x) );
   SCIP_CALL( SCIPaddVar(scip, y) );
   SCIP_CALL( SCIPcreateExprVar(scip, &xexpr, x, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprVar(scip, &yexpr, y, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprLog(scip, &logexpr, yexpr, NULL, NULL) );
   children[0] = xexpr;
   children[1] = logexpr;
   SCIP_CALL( SCIPcreateExprProduct(scip, &product, 2, children, 0.0, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, "domain-marker", product, -SCIPinfinity(scip), 1.0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( TESTscipSetStage(scip, SCIP_STAGE_SOLVING, FALSE) );
   SCIP_CALL( SCIPgetTransformedCons(scip, cons, &transformed) );
   cr_assert_not_null(transformed);
   root = SCIPgetExprNonlinear(transformed);
   cr_assert(SCIPisExprProduct(scip, root));
   cr_assert_eq(SCIPgetCoefExprProduct(root), 0.0);
   SCIP_CALL( SCIPconstructLP(scip, &cutoff) );
   cr_assert_not(cutoff);
   xaux = SCIPgetExprAuxVarNonlinear(SCIPexprGetChildren(root)[0]);
   yaux = SCIPgetExprAuxVarNonlinear(SCIPexprGetChildren(root)[1]);
   waux = SCIPgetExprAuxVarNonlinear(root);
   cr_assert_not_null(xaux);
   cr_assert_not_null(yaux);
   cr_assert_not_null(waux);
   cr_expect_eq(SCIPvarGetLbLocal(waux), 0.0);
   cr_expect_eq(SCIPvarGetUbLocal(waux), 0.0);
   conshdlr = SCIPfindConshdlr(scip, "nonlinear");
   /* w is zero, whereas x*log(y) is nonzero at x=1,y=2. No bilinear identity relates them. */
   cr_expect_null(SCIPgetBilinTermNonlinear(conshdlr, xaux, yaux));
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPreleaseExpr(scip, &product) );
   SCIP_CALL( SCIPreleaseExpr(scip, &logexpr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &yexpr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &xexpr) );
   SCIP_CALL( SCIPreleaseVar(scip, &y) );
   SCIP_CALL( SCIPreleaseVar(scip, &x) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}
