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

/**@file integerenergy_arithmetic.cpp
 * @brief boundary tests for exact dyadic arithmetic and source-work limits
 */

#include "scip/presol_integerenergy.cpp"
#include "scip/scipdefplugins.h"
#include "scip/expr_pow.h"
#include "scip/expr_sum.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "blockmemshell/memory.h"

#ifdef __GNUC__
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wshadow"
#pragma GCC diagnostic ignored "-Wredundant-decls"
#endif
#include <criterion/criterion.h>
#ifdef __GNUC__
#pragma GCC diagnostic pop
#endif

Test(integerenergy_arithmetic, exponent_bounds)
{
   Dyadic result;
   cr_assert_not(Dyadic(2, MAXEXPONENT).valid);
   cr_assert_not(multiply(Dyadic(1, MAXEXPONENT), Dyadic(1, 1), result));
   cr_assert_not(multiply(Dyadic(1, -MAXEXPONENT), Dyadic(1, -1), result));
   cr_assert_not(add(Dyadic(1, MAXEXPONENT), Dyadic(1, MAXEXPONENT), result));

   Dyadic power(2);
   int squares = 0;
   while( multiply(power, power, result) )
   {
      power = result;
      ++squares;
      cr_assert_leq(squares, 12);
   }
   cr_assert_eq(squares, 12);
}

Test(integerenergy_arithmetic, nested_constant_squares)
{
   SCIP* scip = NULL;
   SCIP_EXPR* expression = NULL;
   SCIP_CALL_ABORT( SCIPcreate(&scip) );
   SCIP_CALL_ABORT( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL_ABORT( SCIPcreateProbBasic(scip, "nested-energy-constant") );
   SCIP_CALL_ABORT( SCIPcreateExprValue(scip, &expression, 2.0, NULL, NULL) );
   /* This source DAG is shallow enough for the parser, but its constant
    * exponent would overflow a signed int without arithmetic refusal. */
   for( int i = 0; i < 40; ++i )
   {
      SCIP_EXPR* squared = NULL;
      SCIP_CALL_ABORT( SCIPcreateExprPow(scip, &squared, expression, 2.0, NULL, NULL) );
      SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &expression) );
      expression = squared;
   }
   Capture capture;
   Polynomial polynomial;
   cr_assert_not(capture.read(expression, polynomial));
   cr_assert_leq(capture.work, MAXWORK);
   cr_assert(polynomial.empty());
   SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &expression) );
   SCIP_CALL_ABORT( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

Test(integerenergy_arithmetic, shared_source_dag)
{
   SCIP* scip = NULL;
   SCIP_VAR* var = NULL;
   SCIP_EXPR* variable = NULL;
   SCIP_EXPR* expression = NULL;
   SCIP_CALL_ABORT( SCIPcreate(&scip) );
   SCIP_CALL_ABORT( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL_ABORT( SCIPcreateProbBasic(scip, "shared-energy-source") );
   SCIP_CALL_ABORT( SCIPcreateVarBasic(scip, &var, "x", -10.0, 10.0, 0.0, SCIP_VARTYPE_INTEGER) );
   SCIP_CALL_ABORT( SCIPaddVar(scip, var) );
   SCIP_CALL_ABORT( SCIPcreateExprVar(scip, &variable, var, NULL, NULL) );
   SCIP_CALL_ABORT( SCIPcreateExprSum(scip, &expression, 1, &variable, NULL, 1.0, NULL, NULL) );
   for( int i = 0; i < 20; ++i )
   {
      SCIP_EXPR* children[2] = {expression, expression};
      SCIP_EXPR* doubled = NULL;
      SCIP_CALL_ABORT( SCIPcreateExprSum(scip, &doubled, 2, children, NULL, 0.0, NULL, NULL) );
      SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &expression) );
      expression = doubled;
   }
   Capture capture;
   Polynomial polynomial;
   cr_assert(capture.read(expression, polynomial));
   cr_assert_eq(polynomial.size(), 2);
   cr_assert_eq(compare(polynomial.at(Monomial(-1, -1)), Dyadic(1, 20)), 0);
   cr_assert_eq(compare(polynomial.at(Monomial(-1, 0)), Dyadic(1, 20)), 0);
   cr_assert_leq(capture.work, MAXWORK);
   SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &expression) );
   SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &variable) );
   SCIP_CALL_ABORT( SCIPreleaseVar(scip, &var) );
   SCIP_CALL_ABORT( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

Test(integerenergy_arithmetic, coefficient_work_budget)
{
   SCIP* scip = NULL;
   SCIP_EXPR* number = NULL;
   SCIP_EXPR* expression = NULL;
   SCIP_CALL_ABORT( SCIPcreate(&scip) );
   SCIP_CALL_ABORT( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL_ABORT( SCIPcreateProbBasic(scip, "energy-work-budget") );
   SCIP_CALL_ABORT( SCIPcreateExprValue(scip, &number, 1.0, NULL, NULL) );
   std::vector<SCIP_EXPR*> children(18000, number);
   SCIP_CALL_ABORT( SCIPcreateExprSum(scip, &expression, int(children.size()), children.data(), NULL, 0.0, NULL, NULL) );
   Capture capture;
   Polynomial polynomial;
   /* Counting only source visits would admit this sum. Copying, scaling and
    * merging its coefficient payload must consume the same work allowance. */
   cr_assert_not(capture.read(expression, polynomial));
   cr_assert_leq(capture.work, MAXWORK);
   cr_assert(polynomial.empty());
   SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &expression) );
   SCIP_CALL_ABORT( SCIPreleaseExpr(scip, &number) );
   SCIP_CALL_ABORT( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}
