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

/**@file   powdomain.c
 * @brief  regressions for rounding across restricted power domains
 */

#include <math.h>

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "include/scip_test.h"

static
void checkDomain(
   SCIP_Real             exponent,
   SCIP_Real             lb,
   SCIP_Real             ub,
   SCIP_Bool             maximize,
   SCIP_Real             expected
   )
{
   SCIP* scip;
   SCIP_VAR* x;
   SCIP_VAR* y;
   SCIP_VAR* z;
   SCIP_CONS* cons;
   SCIP_SOL* sol;
   SCIP_Bool success;
   SCIP_Real argument;
   char row[SCIP_MAXSTRLEN];

   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "power-domain-dualfix") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   if( maximize )
   {
      SCIP_CALL( SCIPsetObjsense(scip, SCIP_OBJSENSE_MAXIMIZE) );
   }
   SCIP_CALL( SCIPcreateVarBasic(scip, &x, "x", lb, ub, 0.0, SCIP_VARTYPE_INTEGER) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &y, "y", lb, ub, 0.0, SCIP_VARTYPE_INTEGER) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &z, "z", -200.0, 200.0, 1.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, x) );
   SCIP_CALL( SCIPaddVar(scip, y) );
   SCIP_CALL( SCIPaddVar(scip, z) );
   (void)SCIPsnprintf(row, SCIP_MAXSTRLEN, "[nonlinear] <objective>: <z> - (<x> + <y>)^(%.17g) %s 0",
      exponent, maximize ? "<=" : ">=");
   SCIP_CALL( SCIPparseCons(scip, &cons, row,
      TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );

   SCIP_CALL( SCIPsolve(scip) );
   cr_expect_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   sol = SCIPgetBestSol(scip);
   cr_assert_not_null(sol);
   cr_expect_float_eq(SCIPgetSolOrigObj(scip, sol), expected, 1e-6);
   cr_expect_float_eq(SCIPgetDualbound(scip), expected, 1e-6);
   argument = SCIPgetSolVal(scip, sol, x) + SCIPgetSolVal(scip, sol, y);
   if( exponent < 0.0 )
      cr_expect_geq(fabs(argument), 1.0 - 1e-6); /* the integer argument must not be zero */
   else
      cr_expect_geq(argument, -1e-6);

   SCIP_CALL( SCIPreleaseVar(scip, &z) );
   SCIP_CALL( SCIPreleaseVar(scip, &y) );
   SCIP_CALL( SCIPreleaseVar(scip, &x) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}

Test(nonlinear_powdomain, square_root, .timeout = 30)
{
   /* sqrt(x+y) is nonnegative, and x=y=0 attains the minimum zero. */
   checkDomain(0.5, -2.0, 2.0, FALSE, 0.0);
}

Test(nonlinear_powdomain, positive_reciprocal, .timeout = 30)
{
   /* Positive integer x+y is at least one; 1/(x+y) has maximum one. */
   checkDomain(-1.0, 0.0, 2.0, TRUE, 1.0);
}

Test(nonlinear_powdomain, negative_reciprocal, .timeout = 30)
{
   /* Negative integer x+y is at most minus one; 1/(x+y) has minimum minus one. */
   checkDomain(-1.0, -2.0, 0.0, FALSE, -1.0);
}

Test(nonlinear_powdomain, squared_reciprocal, .timeout = 30)
{
   /* The positive integer argument is at least one, so its reciprocal square is at most one. */
   checkDomain(-2.0, 0.0, 2.0, TRUE, 1.0);
}

Test(nonlinear_powdomain, fractional_reciprocal, .timeout = 30)
{
   /* The positive integer argument is at least one, so its reciprocal square root is at most one. */
   checkDomain(-0.5, 0.0, 2.0, TRUE, 1.0);
}
