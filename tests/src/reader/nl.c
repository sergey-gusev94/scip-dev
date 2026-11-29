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

/**@file   nl.c
 * @brief  Unittest for nl reader
 * @author Stefan Vigerske
 */

/*--+----1----+----2----+----3----+----4----+----5----+----6----+----7----+----8----+----9----+----0----+----1----+----2*/

#include <assert.h>

#include "scip/scipdefplugins.h"
#include "scip/reader_nl.h"
#include "scip/expr_trig.h"
#include "scip/expr_sum.h"
#include "scip/expr_var.h"
#include "scip/expr_log.h"
#include "scip/expr_product.h"

#include "include/scip_test.h"

static SCIP* scip;

static
void setup(void)
{
   /* create SCIP instance */
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
}

static
void teardown(void)
{
   /* free SCIP */
   SCIP_CALL( SCIPfree(&scip) );
}

/* TEST SUITE */
TestSuite(readernl, .init = setup, .fini = teardown);

/* read .nl file, print as .cip, compare with .cip file on stock */
static
void compareNlToCip(
   const char*           filestub            /**< stub of nl file to read */
   )
{
   char filename[SCIP_MAXSTRLEN];
   FILE* reffile;

   /* skip test if nl reader not available (SCIP compiled with AMPL=false) */
   if( SCIPfindReader(scip, "nlreader") == NULL )
      return;

   /* get file to read: <filestub>.nl that lives in the same directory as this file */
   TESTsetTestfilename(filename, __FILE__, filestub);
   strcat(filename, ".nl");

   /* read nl file */
   SCIP_CALL( SCIPreadProb(scip, filename, NULL) );

   /* write cip file to stdout, but capture stdout output */
   cr_redirect_stdout();
   SCIP_CALL( SCIPwriteOrigProblem(scip, NULL, "cip", FALSE) );
   fflush(stdout);

   /* open reference file with cip */
   TESTsetTestfilename(filename, __FILE__, filestub);
   strcat(filename, ".cip");
   reffile = fopen(filename, "r");
   cr_assert_not_null(reffile);

   /* check that problem is as expected */
   cr_assert_stdout_eq(reffile, "Problem from reading %s.nl not as expected (%s.cip)", filename, filename);
   fclose(reffile);

   /* the comparison consumed the redirected stdout; plugins that report when SCIP is freed must not write to it */
   SCIPsetMessagehdlrQuiet(scip, TRUE);
}

/* the following two tests need to be two separate tests, because the redirect_stdout in compareNlToCip()
 * makes stdout unusable for a second run
 */
/* check that we can read a .nl file with common exprs and get the problem as expected */
Test(readernl, read1, .description = "check reading .nl file with common expression")
{
   compareNlToCip("commonexpr1");
}

/* check that we can read a .nl file with common exprs and get the problem as expected */
Test(readernl, read2, .description = "check reading .nl file with common expression")
{
   compareNlToCip("commonexpr2");
}

/* read a .nl file with suffixes and check that they arrive as expected; also solve and check optimal value */
Test(readernl, read3, .description = "check reading .nl file with suffixes")
{
   char filename[SCIP_MAXSTRLEN];
   SCIP_VAR* x;
   SCIP_VAR* y;
   SCIP_VAR* z;
   SCIP_CONS* e1;
   SCIP_CONS* e2;
   SCIP_CONS* sos;

   /* skip test if nl reader not available (SCIP compiled with AMPL=false) */
   if( SCIPfindReader(scip, "nlreader") == NULL )
      return;

   /* get file to read: suffix1.nl that lives in the same directory as this file */
   TESTsetTestfilename(filename, __FILE__, "suffix1.nl");

   /* read nl file */
   SCIP_CALL( SCIPreadProb(scip, filename, NULL) );

   cr_assert_eq(SCIPgetNVars(scip), 3);
   cr_assert_eq(SCIPgetNConss(scip), 3);

   x = SCIPgetVars(scip)[0];
   y = SCIPgetVars(scip)[1];
   z = SCIPgetVars(scip)[2];

   e1 = SCIPgetConss(scip)[0];
   e2 = SCIPgetConss(scip)[1];
   sos = SCIPgetConss(scip)[2];

   /* read .nl file without names from accompanying col/row files */
   cr_expect_str_eq(SCIPvarGetName(x), "x0");
   cr_expect_str_eq(SCIPvarGetName(y), "x1");
   cr_expect_str_eq(SCIPvarGetName(z), "x2");
   cr_expect_str_eq(SCIPconsGetName(e1), "lc0");
   cr_expect_str_eq(SCIPconsGetName(e2), "lc1");
   cr_expect_str_eq(SCIPconsGetName(sos), "sos1_1");

   cr_expect_not(SCIPvarIsInitial(x));
   cr_expect(SCIPvarIsRemovable(x));

   cr_expect(SCIPvarIsInitial(y));
   cr_expect_not(SCIPvarIsRemovable(y));

   cr_expect(SCIPconsIsInitial(e1));
   cr_expect(SCIPconsIsSeparated(e1));
   cr_expect(SCIPconsIsEnforced(e1));
   cr_expect(SCIPconsIsChecked(e1));
   cr_expect(SCIPconsIsPropagated(e1));
   cr_expect_not(SCIPconsIsDynamic(e1));
   cr_expect_not(SCIPconsIsRemovable(e1));

   cr_expect_not(SCIPconsIsInitial(e2));
   cr_expect_not(SCIPconsIsSeparated(e2));
   cr_expect_not(SCIPconsIsEnforced(e2));
   cr_expect_not(SCIPconsIsChecked(e2));
   cr_expect_not(SCIPconsIsPropagated(e2));
   cr_expect(SCIPconsIsDynamic(e2));
   cr_expect(SCIPconsIsRemovable(e2));

   SCIP_CALL( SCIPsolve(scip) );
   cr_expect_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 110.0, SCIPfeastol(scip));
}

/* check whether running shell with -AMPL flag works */
Test(readernl, run, .description = "check running SCIP with -AMPL")
{
   const char* args[3];
   char solfile[SCIP_MAXSTRLEN];
   FILE* sol;
   char scipstatus[100];

   /* skip test if nl reader not available (SCIP compiled with AMPL=false) */
   if( SCIPfindReader(scip, "nlreader") == NULL )
      return;

   args[0] = "dummy";

   /* get file to read: suffix1.nl that lives in the same directory as this file */
   args[1] = (const char*)malloc(SCIP_MAXSTRLEN);
   TESTsetTestfilename((char*)args[1], __FILE__, "suffix1");

   args[2] = "-AMPL";

   /* get name of file where sol will be written: .nl-file with .nl replaced by .sol */
   TESTsetTestfilename(solfile, __FILE__, "suffix1.sol");

   /* make sure no solfile is there at the moment */
   remove(solfile);

   /* specify some SCIP options via scip_options environment variable (like AMPL scripts would do) */
   setenv("scip_options", "limits/time 0", 1);

   /* run SCIP as if called by AMPL
    * this should writes a sol file (into tests/src/reader, unfortunately)
    */
   SCIP_CALL( SCIPrunShell(3, (char**)args, NULL) );

   /* check that a solfile that can be opened exists now */
   sol = fopen(solfile, "r");
   cr_expect_not_null(sol);

   /* check that first line of solfile is the SCIP status, which should be that the timelimit has been reached */
   cr_expect_not_null(fgets(scipstatus, sizeof(scipstatus), sol));
   cr_expect_str_eq(scipstatus, "time limit reached\n");

   /* cleanup */
   fclose(sol);
   remove(solfile);

   free((char*)args[1]);
}

/* check whether solving a LP without presolve gives a dual solution in the AMPL solution file */
Test(readernl, dualsol, .description = "check whether solving a LP without presolve gives a dual solution")
{
   char* args[3];
   char solfilename[SCIP_MAXSTRLEN];
   char refsolfilename[SCIP_MAXSTRLEN];
   FILE* solfile;
   FILE* refsolfile;
   FILE* setfile;

   /* skip test if nl reader not available (SCIP compiled with AMPL=false) */
   if( SCIPfindReader(scip, "nlreader") == NULL )
      return;

   args[0] = (char*)"dummy";

   /* get file to read: lp1.nl that lives in the same directory as this file */
   args[1] = (char*)malloc(SCIP_MAXSTRLEN);
   TESTsetTestfilename(args[1], __FILE__, "lp1");

   args[2] = (char*)"-AMPL";

   /* get name of file where sol will be written: .nl-file with .nl replaced by .sol */
   TESTsetTestfilename(solfilename, __FILE__, "lp1.sol");

   /* make sure no solfile is there at the moment */
   remove(solfilename);

   setfile = fopen("nopresolve.set", "w");
   cr_assert_not_null(setfile);
   fprintf(setfile, "emphasis:presolving:off\n");
   fprintf(setfile, "emphasis:heuristics:off\n");
   fclose(setfile);

   /* run SCIP as if called by AMPL */
   SCIP_CALL( SCIPrunShell(3, (char**)args, "nopresolve.set") );

   /* check that a solfile that can be opened exists now */
   solfile = fopen(solfilename, "r");
   cr_assert_not_null(solfile);

   /* dual solution is not unique; the one we compare with seems to be the one given by CPLEX and SoPlex at the moment (2021) */
   if( strncmp(SCIPlpiGetSolverName(), "CPLEX", 5) == 0 || strncmp(SCIPlpiGetSolverName(), "SoPlex", 6) == 0 )
   {
      /* get name of reference solution file to compare solfile with */
      TESTsetTestfilename(refsolfilename, __FILE__, "lp1.refsol");

      /* open reference solfile */
      refsolfile = fopen(refsolfilename, "r");
      cr_assert_not_null(refsolfile);
      cr_expect_file_contents_eq(solfile, refsolfile);
   }

   /* cleanup */
   fclose(solfile);
   remove(solfilename);
   remove("nopresolve.set");

   free(args[1]);
}

/* check whether initial value of introduced nlobjvar is set */
Test(readernl, nlobjvar, .description = "check whether initial value of introduced nlobjvar is set")
{
   char filename[SCIP_MAXSTRLEN];

   /* skip test if nl reader not available (SCIP compiled with AMPL=false) */
   if( SCIPfindReader(scip, "nlreader") == NULL )
      return;

   /* get file to read: suffix1.nl that lives in the same directory as this file */
   TESTsetTestfilename(filename, __FILE__, "nlobj.nl");

   /* read nl file */
   SCIP_CALL( SCIPreadProb(scip, filename, NULL) );

   /* we should have an initial solution as well */
   cr_expect(SCIPgetNSols(scip) == 1);

   /* only if the solution is feasible, it will be available in the transformed problem, too */
   SCIP_CALL( SCIPtransformProb(scip) );
   cr_expect(SCIPgetNSols(scip) == 1);
}

/* A variable exponent must reach the exp(y*log(x)) rewrite without asserting that y is constant. */
Test(readernl, variablepower, .timeout = 30,
   .description = "read and solve a positive variable-base, variable-exponent power")
{
   char filename[SCIP_MAXSTRLEN];

   if( SCIPfindReader(scip, "nlreader") == NULL )
      return;

   TESTsetTestfilename(filename, __FILE__, "variablepower.nl");
   SCIP_CALL( SCIPreadProb(scip, filename, NULL) );

   /* x,y in [2,3] imply x^y >= 4, attained at x=y=2. */
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_expect_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 4.0, 1e-6);
   cr_expect_float_eq(SCIPgetDualbound(scip), 4.0, 1e-6);
}

/* check writing of nl file with negative variable in expression */
Test(readernl, writenegvar, .description = "check writing of nl file with negated variable")
{
   SCIP_CONS* cons;
   SCIP_VAR* x;
   SCIP_VAR* xneg;
   SCIP_EXPR* expr1;
   SCIP_EXPR* expr2;
   SCIP_Bool changed;
   SCIP_Bool infeasible;

   /* skip test if nl reader not available (SCIP compiled with AMPL=false) */
   if( SCIPfindReader(scip, "nlreader") == NULL )
      return;

   SCIP_CALL( SCIPcreateProbBasic(scip, "testnegvar") );
   SCIP_CALL( SCIPcreateVarBasic(scip, &x, "x", 0.0, 1.0, 1.0, SCIP_VARTYPE_BINARY) );
   SCIP_CALL( SCIPaddVar(scip, x) );
   SCIP_CALL( SCIPgetNegatedVar(scip, x, &xneg) );
   SCIP_CALL( SCIPaddVar(scip, xneg) );

   /* we add a constraint sin(~x) == 1 */
   SCIP_CALL( SCIPcreateExprVar(scip, &expr1, xneg, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprSin(scip, &expr2, expr1, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, "test", expr2, 1.0, 1.0) );

   SCIP_CALL( SCIPreleaseExpr(scip, &expr2) );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr1) );

   SCIP_CALL( SCIPaddCons(scip, cons) );

   /* SCIP_CALL( SCIPprintOrigProblem(scip, NULL, NULL, FALSE) ); */

   SCIP_CALL( SCIPwriteOrigProblem(scip, "readernl_writenegvartest.nl", "nl", FALSE) );

   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPreleaseVar(scip, &x) );

   SCIP_CALL( SCIPreadProb(scip, "readernl_writenegvartest.nl", NULL) );
   /* SCIP_CALL( SCIPprintOrigProblem(scip, NULL, NULL, FALSE) ); */

   /* we expect to see a constraint sin(1-x) == 1 */
   cr_expect(SCIPgetNVars(scip) == 1);
   cr_expect(SCIPgetNConss(scip) == 1);
   cons = SCIPgetConss(scip)[0];
   cr_expect(strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)), "nonlinear") == 0);

   /* bring into standard form sum(1, -1*x) for checks */
   SCIP_CALL( SCIPsimplifyExpr(scip, SCIPgetExprNonlinear(cons), &expr1, &changed, &infeasible, NULL, NULL) );

   cr_expect(SCIPisExprSin(scip, expr1));
   expr2 = SCIPexprGetChildren(expr1)[0];
   cr_expect(SCIPisExprSum(scip, expr2));
   cr_expect(SCIPexprGetNChildren(expr2) == 1);
   cr_expect(SCIPgetConstantExprSum(expr2) == 1.0);
   cr_expect(SCIPgetCoefsExprSum(expr2)[0] == -1.0);
   cr_expect(SCIPisExprVar(scip, SCIPexprGetChildren(expr2)[0]));
   cr_expect(SCIPgetVarExprVar(SCIPexprGetChildren(expr2)[0]) == SCIPgetVars(scip)[0]);

   SCIP_CALL( SCIPreleaseExpr(scip, &expr1) );

   remove("readernl_writenegvartest.nl");
   remove("readernl_writenegvartest.col");
   remove("readernl_writenegvartest.row");
}

/** A product's numerical coefficient and its child domains must survive NL export and import. */
static void checkProductRoundtrip(int nchildren, SCIP_Real coefficient)
{
   SCIP_VAR* x;
   SCIP_EXPR* var;
   SCIP_EXPR* logexpr;
   SCIP_EXPR* children[3];
   SCIP_EXPR* product;
   SCIP_CONS* cons;
   SCIP_SOL* sol;
   SCIP_Real originalvals[2];
   SCIP_Real points[] = {0.0, 2.0};
   int i;

   SCIP_CALL( SCIPcreateProbBasic(scip, "product-coefficient-roundtrip") );
   SCIP_CALL( SCIPcreateVarBasic(scip, &x, "x", -1.0, 2.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, x) );
   SCIP_CALL( SCIPcreateExprVar(scip, &var, x, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprLog(scip, &logexpr, var, NULL, NULL) );
   children[0] = logexpr;
   children[1] = var;
   children[2] = var;
   SCIP_CALL( SCIPcreateExprProduct(scip, &product, nchildren, children, coefficient, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, "product", product, -10.0, 10.0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPcreateSol(scip, &sol, NULL) );
   for( i = 0; i < 2; ++i )
   {
      SCIP_CALL( SCIPsetSolVal(scip, sol, x, points[i]) );
      SCIP_CALL( SCIPevalExpr(scip, product, sol, 0) );
      originalvals[i] = SCIPexprGetEvalValue(product);
   }
   cr_assert_eq(originalvals[0], SCIP_INVALID);
   SCIP_CALL( SCIPfreeSol(scip, &sol) );
   SCIP_CALL( SCIPwriteOrigProblem(scip, "readernl_productcoefficient.nl", "nl", FALSE) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPreleaseExpr(scip, &product) );
   SCIP_CALL( SCIPreleaseExpr(scip, &logexpr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &var) );
   SCIP_CALL( SCIPreleaseVar(scip, &x) );

   SCIP_CALL( SCIPreadProb(scip, "readernl_productcoefficient.nl", NULL) );
   cr_assert_eq(SCIPgetNVars(scip), 1);
   cr_assert_eq(SCIPgetNConss(scip), 1);
   x = SCIPgetVars(scip)[0];
   product = SCIPgetExprNonlinear(SCIPgetConss(scip)[0]);
   SCIP_CALL( SCIPcreateSol(scip, &sol, NULL) );
   for( i = 0; i < 2; ++i )
   {
      SCIP_Real value;
      SCIP_CALL( SCIPsetSolVal(scip, sol, x, points[i]) );
      SCIP_CALL( SCIPevalExpr(scip, product, sol, 0) );
      value = SCIPexprGetEvalValue(product);
      cr_expect_eq(originalvals[i] == SCIP_INVALID, value == SCIP_INVALID);
      if( originalvals[i] != SCIP_INVALID && value != SCIP_INVALID )
         cr_expect_float_eq(originalvals[i], value, 1e-12);
   }
   SCIP_CALL( SCIPfreeSol(scip, &sol) );
   SCIP_CALL( SCIPfreeProb(scip) );
   remove("readernl_productcoefficient.nl");
   remove("readernl_productcoefficient.col");
   remove("readernl_productcoefficient.row");
}

Test(readernl, productcoefficient_roundtrip)
{
   if( SCIPfindReader(scip, "nlreader") == NULL )
      return;
   checkProductRoundtrip(1, 0.0);
   checkProductRoundtrip(2, 0.0);
   checkProductRoundtrip(3, 0.0);
   checkProductRoundtrip(2, 2.0);
}

/** Presolve turns (x+y)*log(x+y) into -entropy(x+y) + 0*log(x+y). The transformed problem must still be writable as
 * .nl, with the domain x+y > 0 of the original product.
 */
Test(readernl, transformedentropy)
{
   SCIP_VAR* vars[2];
   SCIP_CONS* cons;
   SCIP_EXPRITER* it;
   SCIP_EXPR* expr;
   SCIP_SOL* sol;
   SCIP_Bool success;
   SCIP_Real points[] = {0.0, 0.25, 1.0};
   int nentropy = 0;
   int i;

   if( SCIPfindReader(scip, "nlreader") == NULL )
      return;

   SCIP_CALL( SCIPcreateProbBasic(scip, "transformed-entropy") );
   SCIP_CALL( SCIPcreateVarBasic(scip, &vars[0], "x", 0.0, 2.0, 1.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &vars[1], "y", 0.0, 2.0, 1.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, vars[0]) );
   SCIP_CALL( SCIPaddVar(scip, vars[1]) );
   SCIP_CALL( SCIPparseCons(scip, &cons, "[nonlinear] <c>: (<x>+<y>)*log(<x>+<y>) <= 1", TRUE, TRUE, TRUE, TRUE, TRUE,
      FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPreleaseVar(scip, &vars[0]) );
   SCIP_CALL( SCIPreleaseVar(scip, &vars[1]) );

   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetIntParam(scip, "misc/usesymmetry", 0) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPgetNConss(scip), 1);

   /* the transformed constraint holds the entropy */
   SCIP_CALL( SCIPcreateExpriter(scip, &it) );
   SCIP_CALL( SCIPexpriterInit(it, SCIPgetExprNonlinear(SCIPgetConss(scip)[0]), SCIP_EXPRITER_DFS, FALSE) );
   for( expr = SCIPexpriterGetCurrent(it); !SCIPexpriterIsEnd(it); expr = SCIPexpriterGetNext(it) )
      if( strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(expr)), "entropy") == 0 )
         ++nentropy;
   SCIPfreeExpriter(&it);
   cr_assert_eq(nentropy, 1);

   cr_assert_eq(SCIPwriteTransProblem(scip, "readernl_transformedentropy.nl", "nl", FALSE), SCIP_OKAY);

   /* the expression read back is (x+y)*log(x+y); both variables get the same value, so their order does not matter */
   SCIP_CALL( SCIPreadProb(scip, "readernl_transformedentropy.nl", NULL) );
   cr_assert_eq(SCIPgetNVars(scip), 2);
   cr_assert_eq(SCIPgetNConss(scip), 1);
   expr = SCIPgetExprNonlinear(SCIPgetConss(scip)[0]);
   SCIP_CALL( SCIPcreateSol(scip, &sol, NULL) );
   for( i = 0; i < 3; ++i )
   {
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPgetVars(scip)[0], points[i]) );
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPgetVars(scip)[1], points[i]) );
      SCIP_CALL( SCIPevalExpr(scip, expr, sol, 0) );
      if( points[i] == 0.0 )
         cr_expect_eq(SCIPexprGetEvalValue(expr), SCIP_INVALID, "x+y = 0 must stay outside the domain");
      else
         cr_expect_float_eq(SCIPexprGetEvalValue(expr), 2.0*points[i]*log(2.0*points[i]), 1e-12);
   }
   SCIP_CALL( SCIPfreeSol(scip, &sol) );

   remove("readernl_transformedentropy.nl");
   remove("readernl_transformedentropy.col");
   remove("readernl_transformedentropy.row");
}

/** Presolve turns w*log(w) with w = 1+z*log(z) and z = 1+x*log(x) into three entropies, each inside the argument of
 * the next. All must be written, and the expression read back must be w*log(w) with w, z and x positive.
 */
Test(readernl, transformednestedentropy)
{
   SCIP_VAR* var;
   SCIP_CONS* cons;
   SCIP_EXPRITER* it;
   SCIP_EXPR* expr;
   SCIP_SOL* sol;
   SCIP_Bool success;
   SCIP_Real z;
   SCIP_Real w;
   int nentropy = 0;

   if( SCIPfindReader(scip, "nlreader") == NULL )
      return;

   SCIP_CALL( SCIPcreateProbBasic(scip, "transformed-nested-entropy") );
   SCIP_CALL( SCIPcreateVarBasic(scip, &var, "x", 0.0, 2.0, 1.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, var) );
   SCIP_CALL( SCIPparseCons(scip, &cons, "[nonlinear] <c>: (1+(1+<x>*log(<x>))*log(1+<x>*log(<x>)))"
      "*log(1+(1+<x>*log(<x>))*log(1+<x>*log(<x>))) <= 0.1", TRUE, TRUE,
      TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPreleaseVar(scip, &var) );

   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetIntParam(scip, "misc/usesymmetry", 0) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPgetNConss(scip), 1);

   /* the transformed constraint holds three nested entropies (counted once per distinct expression) */
   SCIP_CALL( SCIPcreateExpriter(scip, &it) );
   SCIP_CALL( SCIPexpriterInit(it, SCIPgetExprNonlinear(SCIPgetConss(scip)[0]), SCIP_EXPRITER_DFS, FALSE) );
   for( expr = SCIPexpriterGetCurrent(it); !SCIPexpriterIsEnd(it); expr = SCIPexpriterGetNext(it) )
      if( strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(expr)), "entropy") == 0 )
         ++nentropy;
   SCIPfreeExpriter(&it);
   cr_assert_eq(nentropy, 3);

   cr_assert_eq(SCIPwriteTransProblem(scip, "readernl_transformednestedentropy.nl", "nl", FALSE), SCIP_OKAY);

   SCIP_CALL( SCIPreadProb(scip, "readernl_transformednestedentropy.nl", NULL) );
   cr_assert_eq(SCIPgetNVars(scip), 1);
   cr_assert_eq(SCIPgetNConss(scip), 1);
   expr = SCIPgetExprNonlinear(SCIPgetConss(scip)[0]);
   SCIP_CALL( SCIPcreateSol(scip, &sol, NULL) );

   SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPgetVars(scip)[0], 0.5) );
   SCIP_CALL( SCIPevalExpr(scip, expr, sol, 0) );
   z = 1.0 + 0.5*log(0.5);
   w = 1.0 + z*log(z);
   cr_expect_float_eq(SCIPexprGetEvalValue(expr), w*log(w), 1e-12);

   SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPgetVars(scip)[0], 0.0) );
   SCIP_CALL( SCIPevalExpr(scip, expr, sol, 0) );
   cr_expect_eq(SCIPexprGetEvalValue(expr), SCIP_INVALID, "x = 0 must stay outside the domain");
   SCIP_CALL( SCIPfreeSol(scip, &sol) );

   remove("readernl_transformednestedentropy.nl");
   remove("readernl_transformednestedentropy.col");
   remove("readernl_transformednestedentropy.row");
}
