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

/**@file   nlhdlr_convex.c
 * @brief  tests convex nonlinear handler
 */

/*---+----1----+----2----+----3----+----4----+----5----+----6----+----7----+----8----+----9----+----0----+----1----+----2*/

#include <string.h>

#include "include/scip_test.h"
#include "scip/scipdefplugins.h"
#include "scip/nlhdlr.c"
#include "scip/cons_nonlinear.c"
#include "scip/nlpi_ipopt.h" /* to check whether LAPACK is around */

#define NLHDLR_CONVEX_UNITTEST
#include "scip/nlhdlr_convex.c"


/*
 * TEST
 */

static SCIP* scip;
static SCIP_VAR* x_1;
static SCIP_VAR* x_2;
static SCIP_VAR* x_3;

static SCIP_CONSHDLR* conshdlr;
static SCIP_NLHDLR* nlhdlr = NULL;

/* creates scip, problem, includes nonlinear constraint handler, creates and adds variables */
static
void setup(void)
{
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );

   conshdlr = SCIPfindConshdlr(scip, "nonlinear");
   cr_assert_not_null(conshdlr);

   /* get nlhdlr */
   nlhdlr = SCIPfindNlhdlrNonlinear(conshdlr, CONVEX_NLHDLR_NAME);
   cr_assert_not_null(nlhdlr);

   /* create problem */
   SCIP_CALL( SCIPcreateProbBasic(scip, "test_problem") );

   SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE);
   SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE);

   /* go to SOLVING stage */
   SCIP_CALL( TESTscipSetStage(scip, SCIP_STAGE_SOLVING, TRUE) );

   SCIP_CALL( SCIPcreateVarBasic(scip, &x_1, "x1", 0.0, 4.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &x_2, "x2", 0.0, 4.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &x_3, "x3", 1.0, 4.0, 0.0, SCIP_VARTYPE_INTEGER) );
   SCIP_CALL( SCIPaddVar(scip, x_1) );
   SCIP_CALL( SCIPaddVar(scip, x_2) );
   SCIP_CALL( SCIPaddVar(scip, x_3) );
}

/* releases variables, frees scip */
static
void teardown(void)
{
   nlhdlrExitConvex(scip, nlhdlr);

   SCIP_CALL( SCIPclearCuts(scip) );

   SCIP_CALL( SCIPreleaseVar(scip, &x_1) );
   SCIP_CALL( SCIPreleaseVar(scip, &x_2) );
   SCIP_CALL( SCIPreleaseVar(scip, &x_3) );
   SCIP_CALL( SCIPfree(&scip) );

   BMSdisplayMemory();
   cr_assert_eq(BMSgetMemoryUsed(), 0, "Memory is leaking!!");
}

/** given a string for f(x) and its curvature, run nlhdlr_convex detect on f(x) = 0 and see whether that gives correct flags */
static
SCIP_RETCODE detect(
   const char*           exprstr,
   SCIP_EXPRCURV         exprrootcurv,
   SCIP_Bool             simplify
)
{
   SCIP_NLHDLREXPRDATA* nlhdlrexprdata = NULL;
   SCIP_EXPR* oexpr;
   SCIP_EXPR* expr;
   SCIP_Bool changed;
   SCIP_Bool infeas;
   SCIP_NLHDLR_METHOD enforcing;
   SCIP_NLHDLR_METHOD participating;
   SCIP_CONS* cons;

   /* create expression and constraint */
   SCIP_CALL( SCIPparseExpr(scip, &oexpr, (char*)exprstr, NULL, NULL, NULL) );
   if( simplify )
   {
      SCIP_CALL( SCIPsimplifyExpr(scip, oexpr, &expr, &changed, &infeas, NULL, NULL) );
      cr_expect(!infeas);
      SCIP_CALL( SCIPreleaseExpr(scip, &oexpr) );
   }
   else
      expr = oexpr;
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, (char*)"nlin", expr, 0.0, 0.0)  );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   expr = SCIPgetExprNonlinear(cons);

   SCIPprintCons(scip, cons, NULL);
   SCIPinfoMessage(scip, NULL, " and %s\n", SCIPexprcurvGetName(exprrootcurv));

   /* detect */
   enforcing = SCIP_NLHDLR_METHOD_NONE;
   participating = SCIP_NLHDLR_METHOD_NONE;
   SCIP_CALL( nlhdlrDetectConvex(scip, conshdlr, nlhdlr, expr, cons, &enforcing, &participating, &nlhdlrexprdata) );

   cr_expect_eq(enforcing, participating);
   if( (exprrootcurv & SCIP_EXPRCURV_CONVEX) != 0 )
   {
      cr_expect(enforcing & SCIP_NLHDLR_METHOD_SEPABELOW);
   }

   if( (exprrootcurv & SCIP_EXPRCURV_CONCAVE) != 0 )
   {
      cr_expect(enforcing & SCIP_NLHDLR_METHOD_SEPAABOVE);
   }

   if( participating != SCIP_NLHDLR_METHOD_NONE )
   {
      cr_assert_not_null(nlhdlrexprdata);
      SCIP_CALL( nlhdlrfreeExprDataConvexConcave(scip, nlhdlr, expr, &nlhdlrexprdata) );
   }

   SCIP_CALL( SCIPreleaseCons(scip, &cons) );

   return SCIP_OKAY;
}

/** solves the root of min z s.t. z - 4t + x*f(x) >= 0 and, if wanted, f(x) <= t, where f is a log or a power, adding
 * the constraints in the given order, and returns whether the convex or concave handler enforces x*f(x);
 * also checks that the curvature query finds x*f(x) concave
 */
static
SCIP_Bool solveTakesProduct(
   const char*           fstr,               /**< the function f(x), increasing and concave, such as log(4-<x>) */
   SCIP_Real             xlb,                /**< lower bound of x */
   SCIP_Real             xub,                /**< upper bound of x, where the argument of f is zero */
   SCIP_Bool             withfcons,          /**< whether to add the constraint f(x) <= t that shares f */
   SCIP_Bool             productfirst        /**< whether to add the constraint with the product first */
   )
{
   char prodcons[SCIP_MAXSTRLEN];
   char fcons[SCIP_MAXSTRLEN];
   const char* consstr[2];
   SCIP* solvescip;
   SCIP_CONSHDLR* nlconshdlr;
   SCIP_EXPRITER* it;
   SCIP_VAR* vars[3];
   SCIP_EXPR* prodf = NULL;
   SCIP_Bool takesproduct = FALSE;
   int nproducts = 0;
   int nconss = 0;
   int i;

   (void) SCIPsnprintf(prodcons, SCIP_MAXSTRLEN, "[nonlinear] <prodcons>: <z> - 4*<t> + <x>*%s >= 0", fstr);
   (void) SCIPsnprintf(fcons, SCIP_MAXSTRLEN, "[nonlinear] <fcons>: %s - <t> <= 0", fstr);
   if( withfcons && !productfirst )
      consstr[nconss++] = fcons;
   consstr[nconss++] = prodcons;
   if( withfcons && productfirst )
      consstr[nconss++] = fcons;

   SCIP_CALL( SCIPcreate(&solvescip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(solvescip) );
   SCIP_CALL( SCIPcreateProbBasic(solvescip, "sharedproduct") );
   SCIP_CALL( SCIPsetIntParam(solvescip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetLongintParam(solvescip, "limits/nodes", 1LL) );
   SCIP_CALL( SCIPcreateVarBasic(solvescip, &vars[0], "x", xlb, xub, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPcreateVarBasic(solvescip, &vars[1], "t", -50.0, 10.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPcreateVarBasic(solvescip, &vars[2], "z", -5000.0, 5000.0, 1.0, SCIP_VARTYPE_CONTINUOUS) );
   for( i = 0; i < 3; ++i )
   {
      SCIP_CALL( SCIPaddVar(solvescip, vars[i]) );
   }
   for( i = 0; i < nconss; ++i )
   {
      SCIP_CONS* cons;
      SCIP_Bool success;

      SCIP_CALL( SCIPparseCons(solvescip, &cons, consstr[i], TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE,
         FALSE, &success) );
      cr_assert(success);
      SCIP_CALL( SCIPaddCons(solvescip, cons) );
      SCIP_CALL( SCIPreleaseCons(solvescip, &cons) );
   }

   SCIP_CALL( SCIPsolve(solvescip) );
   cr_assert(SCIPgetStage(solvescip) == SCIP_STAGE_SOLVING || SCIPgetStage(solvescip) == SCIP_STAGE_SOLVED);

   /* look up the handlers that enforce the product x*f(x) */
   nlconshdlr = SCIPfindConshdlr(solvescip, "nonlinear");
   SCIP_CALL( SCIPcreateExpriter(solvescip, &it) );
   SCIP_CALL( SCIPexpriterInit(it, NULL, SCIP_EXPRITER_DFS, FALSE) );
   for( i = 0; i < SCIPconshdlrGetNConss(nlconshdlr); ++i )
   {
      SCIP_EXPR* expr;
      SCIP_Bool concave;

      for( expr = SCIPexpriterRestartDFS(it, SCIPgetExprNonlinear(SCIPconshdlrGetConss(nlconshdlr)[i]));
         !SCIPexpriterIsEnd(it); expr = SCIPexpriterGetNext(it) )
      {
         int e;

         if( !SCIPisExprProduct(solvescip, expr) || SCIPexprGetNChildren(expr) != 2
            || SCIPisExprVar(solvescip, SCIPexprGetChildren(expr)[0]) == SCIPisExprVar(solvescip, SCIPexprGetChildren(expr)[1]) )
            continue;

         ++nproducts;
         prodf = SCIPexprGetChildren(expr)[SCIPisExprVar(solvescip, SCIPexprGetChildren(expr)[0]) ? 1 : 0];

         /* the curvature query does not care whether f is shared */
         SCIP_CALL( SCIPhasExprCurvature(solvescip, expr, SCIP_EXPRCURV_CONCAVE, &concave, NULL) );
         cr_expect(concave);

         for( e = 0; e < SCIPgetExprNEnfosNonlinear(expr); ++e )
         {
            SCIP_NLHDLR* enfonlhdlr;

            SCIPgetExprEnfoDataNonlinear(expr, e, &enfonlhdlr, NULL, NULL, NULL, NULL, NULL);
            if( strcmp(SCIPnlhdlrGetName(enfonlhdlr), CONVEX_NLHDLR_NAME) == 0
               || strcmp(SCIPnlhdlrGetName(enfonlhdlr), CONCAVE_NLHDLR_NAME) == 0 )
               takesproduct = TRUE;
         }
      }
   }
   cr_assert_eq(nproducts, 1);

   /* with the shared use, both constraints contain the product's expression of f itself */
   if( withfcons )
   {
      int nconsswithf = 0;

      /* each constraint is searched on its own, so expressions are revisited */
      SCIP_CALL( SCIPexpriterInit(it, NULL, SCIP_EXPRITER_DFS, TRUE) );
      for( i = 0; i < SCIPconshdlrGetNConss(nlconshdlr); ++i )
      {
         SCIP_EXPR* expr;

         for( expr = SCIPexpriterRestartDFS(it, SCIPgetExprNonlinear(SCIPconshdlrGetConss(nlconshdlr)[i]));
            !SCIPexpriterIsEnd(it); expr = SCIPexpriterGetNext(it) )
         {
            if( expr == prodf )
            {
               ++nconsswithf;
               break;
            }
         }
      }
      cr_expect_eq(nconsswithf, 2, "f is not shared by both constraints");
   }
   SCIPfreeExpriter(&it);

   for( i = 0; i < 3; ++i )
   {
      SCIP_CALL( SCIPreleaseVar(solvescip, &vars[i]) );
   }
   SCIP_CALL( SCIPfree(&solvescip) );

   return takesproduct;
}

/* x*log(4-x) is concave on [3,4]. If log(4-x) is also used elsewhere, then the product is left to the handlers that
 * relax it in terms of the log's auxiliary variable, whatever the order of the constraints
 */
Test(nlhdlrconvex, sharedlog)
{
   cr_expect(solveTakesProduct("log(4-<x>)", 3.0, 4.0, FALSE, TRUE), "unshared log: product not detected as concave");
   cr_expect(!solveTakesProduct("log(4-<x>)", 3.0, 4.0, TRUE, FALSE), "shared log, log constraint first: product taken alone");
   cr_expect(!solveTakesProduct("log(4-<x>)", 3.0, 4.0, TRUE, TRUE), "shared log, product constraint first: product taken alone");
   cr_expect_eq(BMSgetMemoryUsed(), 0, "Memory is leaking!!");
}

/* the same for x*(2.31-x)^0.5 on [1.31,2.31], where the activity of 2.31-x reaches slightly below zero because the
 * bound 2.31 is relaxed
 */
Test(nlhdlrconvex, sharedpow)
{
   cr_expect(solveTakesProduct("(2.31-<x>)^0.5", 1.31, 2.31, FALSE, TRUE), "unshared power: product not detected as concave");
   cr_expect(!solveTakesProduct("(2.31-<x>)^0.5", 1.31, 2.31, TRUE, FALSE), "shared power, power constraint first: product taken alone");
   cr_expect(!solveTakesProduct("(2.31-<x>)^0.5", 1.31, 2.31, TRUE, TRUE), "shared power, product constraint first: product taken alone");
   cr_expect_eq(BMSgetMemoryUsed(), 0, "Memory is leaking!!");
}

/* y^2*(y^2-1.31)^1.5 with y in [-2,2] is defined only where y^2 >= 1.31, which is not a convex set, so it is not convex
 * in y; the handler may still take it as convex in an auxiliary variable for y^2
 */
Test(nlhdlrconvex, splitdomain, .init = setup, .fini = teardown)
{
   SCIP_NLHDLREXPRDATA* nlhdlrexprdata = NULL;
   SCIP_NLHDLR_METHOD enforcing = SCIP_NLHDLR_METHOD_NONE;
   SCIP_NLHDLR_METHOD participating = SCIP_NLHDLR_METHOD_NONE;
   SCIP_EXPR* children[2];
   SCIP_EXPR* yexpr;
   SCIP_EXPR* sqr;
   SCIP_EXPR* base;
   SCIP_EXPR* expr;
   SCIP_CONS* cons;
   SCIP_VAR* y;
   SCIP_Real one = 1.0;
   SCIP_Bool convex;

   SCIP_CALL( SCIPsetBoolParam(scip, "nlhdlr/convex/extendedform", FALSE) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &y, "y", -2.0, 2.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, y) );

   /* both factors share y^2, as after the identification of common subexpressions */
   SCIP_CALL( SCIPcreateExprVar(scip, &yexpr, y, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprPow(scip, &sqr, yexpr, 2.0, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprSum(scip, &base, 1, &sqr, &one, -1.31, NULL, NULL) );
   children[0] = sqr;
   SCIP_CALL( SCIPcreateExprPow(scip, &children[1], base, 1.5, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprProduct(scip, &expr, 2, children, 1.0, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, (char*)"nlin", expr, -SCIPinfinity(scip), 1.0) );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &children[1]) );
   SCIP_CALL( SCIPreleaseExpr(scip, &base) );
   SCIP_CALL( SCIPreleaseExpr(scip, &sqr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &yexpr) );
   expr = SCIPgetExprNonlinear(cons);

   SCIP_CALL( SCIPhasExprCurvature(scip, expr, SCIP_EXPRCURV_CONVEX, &convex, NULL) );
   cr_expect(!convex, "y^2*(y^2-1.31)^1.5 classified as convex in y");

   SCIP_CALL( nlhdlrDetectConvex(scip, conshdlr, nlhdlr, expr, cons, &enforcing, &participating, &nlhdlrexprdata) );
   cr_expect(enforcing & SCIP_NLHDLR_METHOD_SEPABELOW, "product not detected as convex in y^2");
   if( nlhdlrexprdata != NULL )
   {
      SCIP_EXPRITER* it;
      SCIP_EXPR* e;

      /* the leaves of the handler's expression get auxiliary variables; none may be y itself */
      SCIP_CALL( SCIPcreateExpriter(scip, &it) );
      SCIP_CALL( SCIPexpriterInit(it, nlhdlrexprdata->nlexpr, SCIP_EXPRITER_DFS, FALSE) );
      for( e = SCIPexpriterGetCurrent(it); !SCIPexpriterIsEnd(it); e = SCIPexpriterGetNext(it) )
         cr_expect(SCIPexprGetNChildren(e) > 0 || !SCIPisExprVar(scip, e), "handler takes the product as convex in y");
      SCIPfreeExpriter(&it);
      SCIP_CALL( nlhdlrfreeExprDataConvexConcave(scip, nlhdlr, expr, &nlhdlrexprdata) );
   }

   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPreleaseVar(scip, &y) );
}

/* tests detection of convex/concave subexpressions */
Test(nlhdlrconvex, detect, .init = setup, .fini = teardown)
{
   SCIP_CALL( SCIPsetBoolParam(scip, "nlhdlr/convex/extendedform", FALSE) );

   detect("exp(exp(<x1>))", SCIP_EXPRCURV_CONVEX, FALSE);
   detect("exp(exp(log(<x1>)))", SCIP_EXPRCURV_CONVEX, FALSE);

   /* use signomial rule */
   detect("<x1>^0.5*<x2>^0.5)", SCIP_EXPRCURV_CONCAVE, FALSE);
   detect("<x1>^0.5*(exp(<x2>))^0.5", SCIP_EXPRCURV_CONCAVE, FALSE);  /* here an auxvar will be introduced for exp() */
   detect("<x1>^0.5*(log(<x2>))^0.5", SCIP_EXPRCURV_CONCAVE, FALSE);  /* here no auxvar will be introduced for exp() */
   detect("<x1>^(-0.5)*<x2>^(-0.5))", SCIP_EXPRCURV_CONVEX, FALSE);
   detect("<x1>^3*<x2>^(-1)*<x3>^(-1)", SCIP_EXPRCURV_CONVEX, FALSE);
   detect("<x1>^3*<x2>^(-1)*log(<x3>)^(-1)", SCIP_EXPRCURV_CONVEX, FALSE);

   /* product-composition */
   detect("<x1>*exp(<x1>)", SCIP_EXPRCURV_CONVEX, FALSE);
   detect("<x1>*exp(<x1>+1.0)", SCIP_EXPRCURV_CONVEX, TRUE);
   detect("<x1>*exp(2*<x1>)", SCIP_EXPRCURV_CONVEX, TRUE);
   detect("(<x1>+<x2>)*exp(<x1>+<x2>)", SCIP_EXPRCURV_CONVEX, FALSE);
   detect("exp(<x1>)*<x1>", SCIP_EXPRCURV_CONVEX, FALSE);
   detect("exp(<x1>^2)*<x1>^2", SCIP_EXPRCURV_CONVEX, FALSE);
   detect("exp(2*<x1>^2)*<x1>^2", SCIP_EXPRCURV_CONVEX, TRUE);
   detect("log(4-<x1>)*<x1>", SCIP_EXPRCURV_CONCAVE, TRUE);   /* similar to arki0017 */
   detect("<x1>*(2.31-<x1>)^0.5", SCIP_EXPRCURV_CONCAVE, TRUE);   /* the base can be negative for x1 in [0,4] */
   detect("<x1>*(<x1>-1.31)^1.5", SCIP_EXPRCURV_CONVEX, TRUE);    /* the same with a convex power */

   /* quadratic */
   detect("exp(<x1>^2+<x2>^2)", SCIP_EXPRCURV_CONVEX, FALSE);
   if( SCIPisIpoptAvailableIpopt() )
      detect("<x1>^2+2*<x1>*<x2>+<x2>^2", SCIP_EXPRCURV_CONVEX, TRUE);

   /* assumeconvex */
   SCIP_CALL( SCIPsetBoolParam(scip, "constraints/nonlinear/assumeconvex", TRUE) );
   detect("<x1>*<x2>-<x3>^2", SCIP_EXPRCURV_CONVEX, FALSE);
   SCIP_CALL( SCIPsetBoolParam(scip, "nlhdlr/convex/handletrivial", TRUE) );
   detect("<x1>*<x2>", SCIP_EXPRCURV_CONVEX, FALSE);
}

/** test detection for block-decomposable quadratic */
Test(nlhdlrconvex, detectquad, .init = setup, .fini = teardown)
{
   SCIP_NLHDLREXPRDATA* nlhdlrexprdata = NULL;
   SCIP_EXPR* oexpr;
   SCIP_EXPR* expr;
   SCIP_Bool changed;
   SCIP_Bool infeas;
   SCIP_NLHDLR_METHOD enforcing;
   SCIP_NLHDLR_METHOD participating;
   SCIP_CONS* cons;
   SCIP_Bool isquadratic;
   int nquadexprs;
   int i;

   /* need Lapack for convexity check to succeed at the moment */
   if( !SCIPisIpoptAvailableIpopt() )
      return;

   /* create expression and constraint */
   SCIP_CALL( SCIPparseExpr(scip, &oexpr, "<x1>^2+2*<x1>*<x2>+<x2>^2+5*<x3>^2", NULL, NULL, NULL) );
   SCIP_CALL( SCIPsimplifyExpr(scip, oexpr, &expr, &changed, &infeas, NULL, NULL) );
   cr_expect(!infeas);
   SCIP_CALL( SCIPreleaseExpr(scip, &oexpr) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, (char*)"nlin", expr, 0.0, 0.0)  );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   expr = SCIPgetExprNonlinear(cons);

   SCIPprintCons(scip, cons, NULL);
   SCIPinfoMessage(scip, NULL, "\n");

   /* detect */
   enforcing = SCIP_NLHDLR_METHOD_NONE;
   participating = SCIP_NLHDLR_METHOD_NONE;
   SCIP_CALL( nlhdlrDetectConvex(scip, conshdlr, nlhdlr, expr, cons, &enforcing, &participating, &nlhdlrexprdata) );

   cr_expect_eq(enforcing, participating);
   cr_expect(enforcing == SCIP_NLHDLR_METHOD_SEPABELOW);
   cr_assert_not_null(nlhdlrexprdata);

   SCIP_CALL( SCIPcheckExprQuadratic(scip, expr, &isquadratic) );
   cr_expect(isquadratic);
   SCIPexprGetQuadraticData(expr, NULL, NULL, NULL, NULL, &nquadexprs, NULL, NULL, NULL);
   cr_expect(nquadexprs == 3);

   for( i = 0; i < nquadexprs; ++i )
   {
      SCIP_EXPR* varexpr;
      SCIP_EXPR* sqrexpr;
      SCIP_VAR* var;

      SCIPexprGetQuadraticQuadTerm(expr, i, &varexpr, NULL, NULL, NULL, NULL, &sqrexpr);
      cr_assert(SCIPisExprVar(scip, varexpr));
      cr_assert_not_null(sqrexpr);

      var = SCIPgetVarExprVar(varexpr);
      cr_expect(var != x_3 || SCIPgetExprNAuxvarUsesNonlinear(sqrexpr) == 1);
      cr_expect(var == x_3 || SCIPgetExprNAuxvarUsesNonlinear(sqrexpr) == 0);
   }

   SCIP_CALL( nlhdlrfreeExprDataConvexConcave(scip, nlhdlr, expr, &nlhdlrexprdata) );

   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
}

/** given a string for f(x) and its curvature, run nlhdlr_convex detect on f(x) = 0 and estimate on the enforced side and check whether the estimator is as expected */
static
SCIP_RETCODE estimate(
   const char*           exprstr,
   SCIP_Bool             simplify,
   SCIP_SOL*             sol,
   SCIP_Real             x1coef_expected,
   SCIP_Real             x2coef_expected,
   SCIP_Real             x3coef_expected,
   SCIP_Real             constant_expected
)
{
   SCIP_NLHDLREXPRDATA* nlhdlrexprdata = NULL;
   SCIP_EXPR* oexpr;
   SCIP_EXPR* expr;
   SCIP_Real auxvalue;
   SCIP_Real targetvalue;
   SCIP_ROWPREP* rowprep;
   SCIP_Bool changed;
   SCIP_Bool infeas;
   SCIP_NLHDLR_METHOD enforcing;
   SCIP_NLHDLR_METHOD participating;
   SCIP_Bool enforceabove;
   SCIP_Bool success;
   SCIP_Bool addedbranchscores;
   SCIP_CONS* cons;
   SCIP_Real x1coef = 0.0;
   SCIP_Real x2coef = 0.0;
   SCIP_Real x3coef = 0.0;
   SCIP_Real constant;
   int i;
   SCIP_PTRARRAY* rowpreps;

   /* create expression and constraint */
   SCIP_CALL( SCIPparseExpr(scip, &oexpr, (char*)exprstr, NULL, NULL, NULL) );
   if( simplify )
   {
      SCIP_CALL( SCIPsimplifyExpr(scip, oexpr, &expr, &changed, &infeas, NULL, NULL) );
      cr_expect(!infeas);
      SCIP_CALL( SCIPreleaseExpr(scip, &oexpr) );
   }
   else
      expr = oexpr;
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, (char*)"nlin", expr, 0.0, 0.0)  );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   expr = SCIPgetExprNonlinear(cons);

   SCIPprintCons(scip, cons, NULL);
   SCIPinfoMessage(scip, NULL, " at x1=%g x2=%g x3=%g\n",
      SCIPgetSolVal(scip, sol, x_1), SCIPgetSolVal(scip, sol, x_2), SCIPgetSolVal(scip, sol, x_3));

   /* detect */
   SCIP_CALL( SCIPregisterExprUsageNonlinear(scip, expr, TRUE, FALSE, FALSE, FALSE) );

   enforcing = SCIP_NLHDLR_METHOD_NONE;
   participating = SCIP_NLHDLR_METHOD_NONE;
   SCIP_CALL( nlhdlrDetectConvex(scip, conshdlr, nlhdlr, expr, cons, &enforcing, &participating, &nlhdlrexprdata) );
   cr_expect_eq(enforcing, participating);
   cr_expect((participating & SCIP_NLHDLR_METHOD_SEPABOTH) != 0);
   enforceabove = (participating & SCIP_NLHDLR_METHOD_SEPAABOVE) != 0;

   SCIP_CALL( initSepa(scip, conshdlr, &cons, 1, &infeas) );
   SCIP_CALL( nlhdlrInitSepaConvex(scip, conshdlr, cons, nlhdlr, expr, nlhdlrexprdata, TRUE, TRUE, &infeas) );

   /* estimate on enforced side */
   targetvalue = enforceabove ? SCIPinfinity(scip) : -SCIPinfinity(scip);
   SCIP_CALL( SCIPcreatePtrarray(scip, &rowpreps) );
   SCIP_CALL( nlhdlrEvalAuxConvexConcave(scip, nlhdlr, expr, nlhdlrexprdata, &auxvalue, sol) );
   SCIP_CALL( nlhdlrEstimateConvex(scip, conshdlr, nlhdlr, expr, nlhdlrexprdata, sol, auxvalue, enforceabove,
         targetvalue, FALSE, rowpreps, &success, &addedbranchscores) );

   cr_assert(success);
   cr_expect(SCIPgetPtrarrayMinIdx(scip, rowpreps) == 0);
   cr_expect(SCIPgetPtrarrayMaxIdx(scip, rowpreps) == 0);
   rowprep = (SCIP_ROWPREP*) SCIPgetPtrarrayVal(scip, rowpreps, 0);
   cr_assert(!SCIProwprepIsLocal(rowprep));  /* nlhdlr should have set rowprep->local to FALSE */

   SCIPmergeRowprepTerms(scip, rowprep);
   constant = -SCIProwprepGetSide(rowprep);
   for( i = 0; i < SCIProwprepGetNVars(rowprep); ++i )
   {
      if( SCIProwprepGetVars(rowprep)[i] == x_1 )
         x1coef = SCIProwprepGetCoefs(rowprep)[i];
      else if( SCIProwprepGetVars(rowprep)[i] == x_2 )
         x2coef = SCIProwprepGetCoefs(rowprep)[i];
      else if( SCIProwprepGetVars(rowprep)[i] == x_3 )
         x3coef = SCIProwprepGetCoefs(rowprep)[i];
      else
      {
         SCIPerrorMessage("unexpected variable in rowprep");
         cr_assert(0);
      }
   }

   cr_expect_float_eq(x1coef, x1coef_expected, 1e-9, "x1 coef wrong. Expected %g, but got %g", x1coef_expected, x1coef);
   cr_expect_float_eq(x2coef, x2coef_expected, 1e-9, "x2 coef wrong. Expected %g, but got %g", x2coef_expected, x2coef);
   cr_expect_float_eq(x3coef, x3coef_expected, 1e-9, "x3 coef wrong. Expected %g, but got %g", x3coef_expected, x3coef);
   cr_expect_float_eq(constant, constant_expected, 1e-9, "Constant wrong. Expected %g, but got %g", constant_expected, constant);

   SCIPfreeRowprep(scip, &rowprep);

   SCIP_CALL( SCIPfreePtrarray(scip, &rowpreps) );
   cr_assert_not_null(nlhdlrexprdata);
   SCIP_CALL( nlhdlrfreeExprDataConvexConcave(scip, nlhdlr, expr, &nlhdlrexprdata) );

   SCIP_CALL( SCIPreleaseCons(scip, &cons) );

   return SCIP_OKAY;
}

static
void gradest_univariate(
   SCIP_Real x,
   SCIP_Real fx,
   SCIP_Real fp,
   SCIP_Real* xcoef,
   SCIP_Real* constant
   )
{
   *xcoef = fp;
   *constant = fx - fp * x;
}

static
void gradest_bivariate(
   SCIP_Real x,
   SCIP_Real y,
   SCIP_Real fxy,
   SCIP_Real fpx,
   SCIP_Real fpy,
   SCIP_Real* xcoef,
   SCIP_Real* ycoef,
   SCIP_Real* constant
   )
{
   *xcoef = fpx;
   *ycoef = fpy;
   *constant = fxy - fpx * x - fpy * y;
}

static
void secantest(
   SCIP_Real left,
   SCIP_Real fleft,
   SCIP_Real right,
   SCIP_Real fright,
   SCIP_Real* xcoef,
   SCIP_Real* constant
   )
{
   *xcoef = (fright - fleft) / (right - left);
   *constant = fleft - *xcoef * left;
}

/* tests detection of convex/concave subexpressions */
Test(nlhdlrconvex, estimate, .init = setup, .fini = teardown)
{
   SCIP_Real x1coef = 0.0;
   SCIP_Real x2coef = 0.0;
   SCIP_Real x3coef = 0.0;
   SCIP_Real constant = 0.0;
   SCIP_SOL* sol;

   SCIP_CALL( SCIPsetBoolParam(scip, "nlhdlr/convex/extendedform", FALSE) );

   SCIPcreateSol(scip, &sol, NULL);

   /* convex exp(exp(x)) at x=2 */
   SCIPsetSolVal(scip, sol, x_1, 2.0);
   gradest_univariate(2.0, exp(exp(2.0)), exp(2.0)*exp(exp(2.0)), &x1coef, &constant);
   estimate("exp(exp(<x1>))", FALSE, sol, x1coef, 0.0, 0.0, constant);

   /* concave sqrt(x1*x2) at x1=1, x2=4 */
   SCIPsetSolVal(scip, sol, x_1, 1.0);
   SCIPsetSolVal(scip, sol, x_2, 4.0);
   gradest_bivariate(1.0, 4.0, 1.0*2.0, 0.5*2.0/1.0, 0.5*1.0/2.0, &x1coef, &x2coef, &constant);
   estimate("<x1>^0.5*<x2>^0.5)", FALSE, sol, x1coef, x2coef, 0.0, constant);

   /* concave sqrt(x1*x2) at x1=4, x2=9: x2 is outside its bounds [0,4], so the tangent is taken at (4,4) */
   SCIPsetSolVal(scip, sol, x_1, 4.0);
   SCIPsetSolVal(scip, sol, x_2, 9.0);
   gradest_bivariate(4.0, 4.0, 4.0, 0.5, 0.5, &x1coef, &x2coef, &constant);
   estimate("<x1>^0.5*<x2>^0.5)", FALSE, sol, x1coef, x2coef, 0.0, constant);

   /* convex x3*exp(x3) with x3 being integer */
   SCIPsetSolVal(scip, sol, x_3, 2.5);
   secantest(2.0, 2.0*exp(2.0), 3.0, 3.0*exp(3.0), &x3coef, &constant);
   estimate("<x3>*exp(<x3>)", FALSE, sol, 0.0, 0.0, x3coef, constant);

   SCIPfreeSol(scip, &sol);
}

/* tests that the secant for an integer variable uses only integer points within the variable's bounds
 *
 * The functions below are convex on the bounds [1,4] of x3 and have a pole just outside them. A reference
 * value slightly outside the bounds, within the feasibility tolerance, must not lead to a secant through
 * an integer point beyond the pole, which would cut off feasible integer points.
 */
Test(nlhdlrconvex, secantwithinbounds, .init = setup, .fini = teardown)
{
   SCIP_Real x3coef = 0.0;
   SCIP_Real constant = 0.0;
   SCIP_SOL* sol;

   SCIP_CALL( SCIPsetBoolParam(scip, "nlhdlr/convex/extendedform", FALSE) );

   SCIPcreateSol(scip, &sol, NULL);

   /* pole at 0.9, x3 slightly below its lower bound 1: secant through 1 and 2, not through 0 and 1 */
   SCIPsetSolVal(scip, sol, x_3, 1.0 - 1.1e-8);
   secantest(1.0, pow(1.0 - 0.9, -2.0), 2.0, pow(2.0 - 0.9, -2.0), &x3coef, &constant);
   estimate("(<x3> - 0.9)^(-2)", FALSE, sol, 0.0, 0.0, x3coef, constant);

   /* pole at 4.1, x3 slightly above its upper bound 4: secant through 3 and 4, not through 4 and 5 */
   SCIPsetSolVal(scip, sol, x_3, 4.0 + 1.1e-8);
   secantest(3.0, pow(4.1 - 3.0, -2.0), 4.0, pow(4.1 - 4.0, -2.0), &x3coef, &constant);
   estimate("(4.1 - <x3>)^(-2)", FALSE, sol, 0.0, 0.0, x3coef, constant);

   SCIPfreeSol(scip, &sol);
}

/* tests that a globally fixed integer variable gets the constant estimator f(lb), without a second point */
Test(nlhdlrconvex, secantfixed, .init = setup, .fini = teardown)
{
   SCIP_SOL* sol;

   SCIP_CALL( SCIPsetBoolParam(scip, "nlhdlr/convex/extendedform", FALSE) );

   SCIP_CALL( SCIPchgVarLbGlobal(scip, x_3, 2.0) );
   SCIP_CALL( SCIPchgVarUbGlobal(scip, x_3, 2.0) );

   SCIPcreateSol(scip, &sol, NULL);

   /* convex x3*exp(x3) with x3 fixed at 2, at a reference value slightly above 2 */
   SCIPsetSolVal(scip, sol, x_3, 2.0 + 1e-7);
   estimate("<x3>*exp(<x3>)", FALSE, sol, 0.0, 0.0, 0.0, 2.0*exp(2.0));

   SCIPfreeSol(scip, &sol);
}

/** checks that a row is valid at all points (x, f(x)) for the integers x in [klo,khi]
 *
 * The row is given by its coefficients for x and for the auxiliary variable of f, a constant, and its sides.
 */
static
void checkRowAtIntegers(
   SCIP_EXPR*            expr,
   SCIP_SOL*             evalsol,
   SCIP_VAR*             x,
   int                   klo,
   int                   khi,
   SCIP_Real             xcoef,
   SCIP_Real             auxcoef,
   SCIP_Real             constant,
   SCIP_Real             lhs,
   SCIP_Real             rhs
)
{
   int k;

   for( k = klo; k <= khi; ++k )
   {
      SCIP_Real fk;
      SCIP_Real activity;
      SCIP_Real tol;

      SCIP_CALL( SCIPsetSolVal(scip, evalsol, x, (SCIP_Real)k) );
      SCIP_CALL( SCIPevalExpr(scip, expr, evalsol, 0L) );
      fk = SCIPexprGetEvalValue(expr);
      cr_assert(fk != SCIP_INVALID);

      activity = xcoef * k + auxcoef * fk + constant;
      tol = 1e-6 * MAX3(1.0, REALABS(fk), REALABS(xcoef * k));

      cr_expect(activity <= rhs + tol, "row violated at x=%d: activity %g > rhs %g (f=%g)", k, activity, rhs, fk);
      cr_expect(activity >= lhs - tol, "row violated at x=%d: activity %g < lhs %g (f=%g)", k, activity, lhs, fk);
   }
}

/** restarts the random number generator of nlhdlr_convex, so that a perturbation of the reference point draws the
 * same numbers in every call
 */
static
void restartPerturbation(void)
{
   SCIP_NLHDLRDATA* nlhdlrdata;

   nlhdlrdata = SCIPnlhdlrGetData(nlhdlr);
   if( nlhdlrdata->randnumgen != NULL )
      SCIPfreeRandom(scip, &nlhdlrdata->randnumgen);
}

/** given a string for f(x), runs the estimator and the solution linearization of nlhdlr_convex at a reference value
 * of x and checks that the estimator and every new cut in the cut pool are valid at the integer points in [klo,khi]
 *
 * The auxiliary variable of f is created while x has its initial bounds. If fixval is not SCIP_INVALID, x is then
 * fixed globally to fixval, before nlhdlr_convex detects the curvature, so the bounds of the auxiliary variable are
 * those for the initial bounds of x. If expectrows is TRUE, then the estimator and a new pool cut must be found.
 */
static
void checkEstimatorsAtIntegers(
   const char*           exprstr,
   SCIP_VAR*             x,
   SCIP_Real             fixval,
   SCIP_Real             refval,
   int                   klo,
   int                   khi,
   SCIP_Bool             expectrows
)
{
   SCIP_NLHDLREXPRDATA* nlhdlrexprdata = NULL;
   SCIP_NLHDLR_METHOD enforcing;
   SCIP_NLHDLR_METHOD participating;
   SCIP_PTRARRAY* rowpreps;
   SCIP_EXPR* oexpr;
   SCIP_EXPR* expr;
   SCIP_CONS* cons;
   SCIP_SOL* sol;
   SCIP_SOL* evalsol;
   SCIP_CUT** cuts;
   SCIP_Real auxvalue;
   SCIP_Bool success;
   SCIP_Bool addedbranchscores;
   SCIP_Bool changed;
   SCIP_Bool infeas;
   int ncutsbefore;
   int ncuts;
   int i;

   SCIP_CALL( SCIPparseExpr(scip, &oexpr, (char*)exprstr, NULL, NULL, NULL) );
   SCIP_CALL( SCIPsimplifyExpr(scip, oexpr, &expr, &changed, &infeas, NULL, NULL) );
   cr_assert(!infeas);
   SCIP_CALL( SCIPreleaseExpr(scip, &oexpr) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, (char*)"nlin", expr, -SCIPinfinity(scip), 10.0) );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   expr = SCIPgetExprNonlinear(cons);

   /* create the auxiliary variable, with bounds from the initial bounds of x */
   SCIP_CALL( SCIPregisterExprUsageNonlinear(scip, expr, TRUE, FALSE, FALSE, FALSE) );
   SCIP_CALL( initSepa(scip, conshdlr, &cons, 1, &infeas) );
   cr_assert_not_null(SCIPgetExprAuxVarNonlinear(expr));

   if( fixval != SCIP_INVALID )  /*lint !e777*/
   {
      if( fixval > SCIPvarGetLbGlobal(x) )
      {
         SCIP_CALL( SCIPchgVarLbGlobal(scip, x, fixval) );
      }
      if( fixval < SCIPvarGetUbGlobal(x) )
      {
         SCIP_CALL( SCIPchgVarUbGlobal(scip, x, fixval) );
      }

      /* the constraint is not in the problem, so mark the activities as outdated, as the bound events of the
       * nonlinear constraint handler do; the bounds of the auxiliary variable stay those for the initial bounds of x
       */
      ++SCIPconshdlrGetData(conshdlr)->curboundstag;
   }

   enforcing = SCIP_NLHDLR_METHOD_NONE;
   participating = SCIP_NLHDLR_METHOD_NONE;
   SCIP_CALL( nlhdlrDetectConvex(scip, conshdlr, nlhdlr, expr, cons, &enforcing, &participating, &nlhdlrexprdata) );
   cr_assert((participating & SCIP_NLHDLR_METHOD_SEPABELOW) != 0, "expected %s to be detected as convex", exprstr);

   SCIP_CALL( nlhdlrInitSepaConvex(scip, conshdlr, cons, nlhdlr, expr, nlhdlrexprdata, FALSE, TRUE, &infeas) );
   /* the expression is univariate in x */
   cr_assert_eq(nlhdlrexprdata->nleafs, 1);

   SCIP_CALL( SCIPcreateSol(scip, &sol, NULL) );
   SCIP_CALL( SCIPcreateSol(scip, &evalsol, NULL) );

   if( fixval != SCIP_INVALID )  /*lint !e777*/
   {
      /* the lower bound of the auxiliary variable has not caught up with the fixing */
      SCIP_CALL( SCIPsetSolVal(scip, evalsol, x, fixval) );
      SCIP_CALL( SCIPevalExpr(scip, expr, evalsol, 0L) );
      cr_assert(SCIPvarGetLbGlobal(SCIPgetExprAuxVarNonlinear(expr)) < SCIPexprGetEvalValue(expr) - 1e-6);
   }
   SCIP_CALL( SCIPsetSolVal(scip, sol, x, refval) );

   /* estimator */
   SCIP_CALL( SCIPcreatePtrarray(scip, &rowpreps) );
   SCIP_CALL( nlhdlrEvalAuxConvexConcave(scip, nlhdlr, expr, nlhdlrexprdata, &auxvalue, sol) );
   restartPerturbation();
   SCIP_CALL( nlhdlrEstimateConvex(scip, conshdlr, nlhdlr, expr, nlhdlrexprdata, sol, auxvalue, FALSE,
         -SCIPinfinity(scip), FALSE, rowpreps, &success, &addedbranchscores) );
   cr_assert(success || !expectrows, "no estimator for %s", exprstr);

   if( success )
   {
      SCIP_ROWPREP* rowprep;
      SCIP_Real xcoef = 0.0;

      rowprep = (SCIP_ROWPREP*) SCIPgetPtrarrayVal(scip, rowpreps, 0);
      cr_assert(!SCIProwprepIsLocal(rowprep));
      SCIPmergeRowprepTerms(scip, rowprep);
      for( i = 0; i < SCIProwprepGetNVars(rowprep); ++i )
      {
         cr_assert(SCIProwprepGetVars(rowprep)[i] == x);
         xcoef = SCIProwprepGetCoefs(rowprep)[i];
      }
      /* estimator xcoef * x - side <= f(x) */
      checkRowAtIntegers(expr, evalsol, x, klo, khi, xcoef, -1.0, -SCIProwprepGetSide(rowprep), -SCIPinfinity(scip), 0.0);
      SCIPfreeRowprep(scip, &rowprep);
   }
   SCIP_CALL( SCIPfreePtrarray(scip, &rowpreps) );

   /* solution linearization, which adds global cuts to the cut pool */
   ncutsbefore = SCIPgetNPoolCuts(scip);
   restartPerturbation();
   SCIP_CALL( nlhdlrSollinearizeConvex(scip, conshdlr, cons, nlhdlr, expr, nlhdlrexprdata, sol, TRUE, FALSE, TRUE) );

   cuts = SCIPgetPoolCuts(scip);
   ncuts = SCIPgetNPoolCuts(scip);
   cr_assert(ncuts > ncutsbefore || !expectrows, "solution linearization added no cut for %s", exprstr);
   for( i = ncutsbefore; i < ncuts; ++i )
   {
      SCIP_ROW* row;
      SCIP_Real xcoef = 0.0;
      SCIP_Real auxcoef = 0.0;
      int j;

      row = SCIPcutGetRow(cuts[i]);
      for( j = 0; j < SCIProwGetNNonz(row); ++j )
      {
         SCIP_VAR* var = SCIPcolGetVar(SCIProwGetCols(row)[j]);

         if( var == x )
            xcoef = SCIProwGetVals(row)[j];
         else
         {
            cr_assert(var == SCIPgetExprAuxVarNonlinear(expr));
            auxcoef = SCIProwGetVals(row)[j];
         }
      }
      checkRowAtIntegers(expr, evalsol, x, klo, khi, xcoef, auxcoef, SCIProwGetConstant(row), SCIProwGetLhs(row),
         SCIProwGetRhs(row));
   }

   SCIP_CALL( SCIPfreeSol(scip, &evalsol) );
   SCIP_CALL( SCIPfreeSol(scip, &sol) );
   SCIP_CALL( nlhdlrfreeExprDataConvexConcave(scip, nlhdlr, expr, &nlhdlrexprdata) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
}

/* tests that the gradient estimator, used when the secant fails, is built at a point within the bounds
 *
 * f(x3) = (10000*x3 - 9999.9999)^(-2) + exp(30*(1-x3)) is convex on the bounds [1,4] of x3 and has a pole just below
 * the lower bound. At x3 = 1 - 9e-7, the secant through 1 and 2 is too steep and the estimator falls back to the
 * gradient. At the reference value, which lies beyond the pole, the tangent would cut off the integer points 2, 3, 4.
 */
Test(nlhdlrconvex, gradientwithinbounds, .init = setup, .fini = teardown)
{
   SCIP_CALL( SCIPsetBoolParam(scip, "nlhdlr/convex/extendedform", FALSE) );
   SCIP_CALL( SCIPsetBoolParam(scip, "nlhdlr/convex/detectsum", TRUE) );

   checkEstimatorsAtIntegers("(10000*<x3> - 9999.9999)^(-2) + exp(30*(1 - <x3>))", x_3, SCIP_INVALID, 1.0 - 9e-7,
      1, 4, TRUE);
}

/* tests that estimators for a globally fixed variable use only its fixed value
 *
 * f(x) = (1e10*x - 1)^(-2) - sqrt(x) is convex on [0,0] and has a pole at 1e-10, just above it. Its gradient at 0 is
 * undefined because of sqrt. The expression and its auxiliary variable are created with x in [0,4], and x is fixed
 * to 0 afterwards. For an integer x, the estimator must be the constant f(0) = 1. For a continuous x, no gradient
 * exists within the bounds and no estimator must be computed. Sampling a perturbed point between lb + eps and
 * ub - eps, which are reversed for a fixed variable, gives about 1.206e-10 with the restarted random numbers. This
 * point lies beyond the pole, and the tangent there has the value 298.3 at 0.
 */
Test(nlhdlrconvex, fixedwithinbounds, .init = setup, .fini = teardown)
{
   SCIP_VAR* xint;

   SCIP_CALL( SCIPsetBoolParam(scip, "nlhdlr/convex/extendedform", FALSE) );
   SCIP_CALL( SCIPsetBoolParam(scip, "nlhdlr/convex/detectsum", TRUE) );

   SCIP_CALL( SCIPcreateVarBasic(scip, &xint, "xint", 0.0, 4.0, 0.0, SCIP_VARTYPE_INTEGER) );
   SCIP_CALL( SCIPaddVar(scip, xint) );

   checkEstimatorsAtIntegers("(1e10*<xint> - 1)^(-2) - <xint>^0.5", xint, 0.0, 0.0, 0, 0, TRUE);

   /* x1 is continuous with bounds [0,4] */
   checkEstimatorsAtIntegers("(1e10*<x1> - 1)^(-2) - <x1>^0.5", x_1, 0.0, 0.0, 0, 0, FALSE);

   SCIP_CALL( SCIPreleaseVar(scip, &xint) );
}
