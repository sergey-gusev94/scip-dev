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

/**@file   estimation.c
 * @brief  tests estimation of log()
 */

/*---+----1----+----2----+----3----+----4----+----5----+----6----+----7----+----8----+----9----+----0----+----1----+----2*/

#include "scip/expr_log.c"
#include "../estimation.h"

Test(separation, logarithmic, .init = setup, .fini = teardown,
   .description = "test estimation for a logarithmic expression"
   )
{
   SCIP_EXPR* expr;
   SCIP_Real coef;
   SCIP_Real constant;
   SCIP_Bool islocal;
   SCIP_Bool branchcand;
   SCIP_Bool success;
   SCIP_Real refpoint;
   SCIP_INTERVAL localbounds;
   SCIP_INTERVAL globalbounds;

   SCIP_CALL( SCIPcreateExprLog(scip, &expr, zexpr, NULL, NULL) );

   SCIPintervalSetBounds(&localbounds, SCIPvarGetLbLocal(z), SCIPvarGetUbLocal(z));
   SCIPintervalSetBounds(&globalbounds, SCIPvarGetLbGlobal(z), SCIPvarGetUbGlobal(z));

   /* compute an overestimation (linearization) */
   refpoint = 2.0;

   branchcand = TRUE;
   SCIP_CALL( estimateLog(scip, expr, &localbounds, &globalbounds, &refpoint, TRUE, SCIPinfinity(scip), &coef,
         &constant, &islocal, &success, &branchcand) );

   cr_assert(success);
   cr_assert_float_eq(constant, -1.0 + log(2.0), SCIPepsilon(scip));
   cr_assert_float_eq(coef, 0.5, SCIPepsilon(scip));
   cr_assert(!islocal);
   cr_assert(!branchcand);

   /* compute an underestimation (secant) */
   refpoint = 2.0;

   branchcand = TRUE;
   SCIP_CALL( estimateLog(scip, expr, &localbounds, &globalbounds, &refpoint, FALSE, -SCIPinfinity(scip), &coef,
         &constant, &islocal, &success, &branchcand) );

   cr_assert(success);
   cr_assert_float_eq(constant, -log(3.0)/2.0, SCIPepsilon(scip));
   cr_assert_float_eq(coef, log(3.0)/2.0, SCIPepsilon(scip));
   cr_assert(islocal);
   cr_assert(branchcand);

   /* release expression */
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
}

/** A discrete secant must be valid on every positive integer, including when
 * the reference point is outside the discrete log domain. */
Test(separation, logarithmic_integral_reference_points, .init = setup, .fini = teardown)
{
   SCIP_Real refs[] = {0.1, 0.5, 0.99, 1.0, 1.25, 2.4, 10.2, 32.5};
   int r;
   for( r = 0; r < (int)(sizeof(refs)/sizeof(refs[0])); ++r )
   {
      SCIP_Real coef = 0.0;
      SCIP_Real constant = 0.0;
      SCIP_Bool success = TRUE;
      int point;
      addLogLinearization(scip, refs[r], TRUE, &coef, &constant, &success);
      cr_assert(success);
      cr_assert(isfinite(coef));
      cr_assert(isfinite(constant));
      for( point = 1; point <= 128; ++point )
         cr_expect_geq(coef * point + constant + 1e-12, log((SCIP_Real)point));
      if( refs[r] < 1.0 )
      {
         cr_expect_float_eq(coef, log(2.0), SCIPepsilon(scip));
         cr_expect_float_eq(constant, -log(2.0), SCIPepsilon(scip));
      }
   }
}

/** Direct nonpositive/infinite reference inputs still refuse, while continuous
 * logarithms keep their ordinary tangent below one. */
Test(separation, logarithmic_reference_boundaries, .init = setup, .fini = teardown)
{
   SCIP_Real invalidrefs[4];
   SCIP_Real coef;
   SCIP_Real constant;
   SCIP_Bool success;
   int r;
   invalidrefs[0] = -1.0;
   invalidrefs[1] = 0.0;
   invalidrefs[2] = -SCIPinfinity(scip);
   invalidrefs[3] = SCIPinfinity(scip);
   for( r = 0; r < 4; ++r )
   {
      coef = 17.0;
      constant = 19.0;
      success = TRUE;
      addLogLinearization(scip, invalidrefs[r], TRUE, &coef, &constant, &success);
      cr_expect(!success);
      cr_expect_eq(coef, 17.0);
      cr_expect_eq(constant, 19.0);
   }
   coef = 0.0;
   constant = 0.0;
   success = TRUE;
   addLogLinearization(scip, 0.5, FALSE, &coef, &constant, &success);
   cr_assert(success);
   cr_expect_float_eq(coef, 2.0, SCIPepsilon(scip));
   cr_expect_float_eq(constant, log(0.5) - 1.0, SCIPepsilon(scip));
}

/** The public estimate callback may replace nonpositive LP points by 0.1. */
Test(separation, logarithmic_integral_nonpositive_estimate, .init = setup, .fini = teardown)
{
   SCIP_EXPR* expr;
   SCIP_INTERVAL bounds;
   SCIP_Real refs[] = {-1.0, 0.0, 0.5};
   int r;
   SCIPexprSetIntegrality(zexpr, SCIP_IMPLINTTYPE_STRONG);
   SCIP_CALL( SCIPcreateExprLog(scip, &expr, zexpr, NULL, NULL) );
   SCIPintervalSetBounds(&bounds, 0.0, 4.0);
   for( r = 0; r < 3; ++r )
   {
      SCIP_Real refpoint = refs[r];
      SCIP_Real coef;
      SCIP_Real constant;
      SCIP_Bool islocal;
      SCIP_Bool branchcand = TRUE;
      SCIP_Bool success;
      SCIP_CALL( estimateLog(scip, expr, &bounds, &bounds, &refpoint, TRUE, SCIPinfinity(scip),
         &coef, &constant, &islocal, &success, &branchcand) );
      cr_assert(success);
      cr_expect_float_eq(coef, log(2.0), SCIPepsilon(scip));
      cr_expect_float_eq(constant, -log(2.0), SCIPepsilon(scip));
      cr_expect(!islocal);
      cr_expect(!branchcand);
   }
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
}

/** Initial separation uses the positive LP-domain endpoint 0.1 for a discrete
 * argument whose box crosses zero. */
Test(separation, logarithmic_integral_initial_estimates, .init = setup, .fini = teardown)
{
   SCIP_EXPR* expr;
   SCIP_INTERVAL bounds;
   SCIP_Real storage[SCIP_EXPR_MAXINITESTIMATES];
   SCIP_Real* coefs[SCIP_EXPR_MAXINITESTIMATES];
   SCIP_Real constants[SCIP_EXPR_MAXINITESTIMATES];
   int nreturned;
   int i;
   SCIPexprSetIntegrality(zexpr, SCIP_IMPLINTTYPE_STRONG);
   SCIP_CALL( SCIPcreateExprLog(scip, &expr, zexpr, NULL, NULL) );
   SCIPintervalSetBounds(&bounds, 0.0, 4.0);
   for( i = 0; i < SCIP_EXPR_MAXINITESTIMATES; ++i ) coefs[i] = &storage[i];
   SCIP_CALL( initestimatesLog(scip, expr, &bounds, TRUE, coefs, constants, &nreturned) );
   cr_assert_eq(nreturned, 3);
   cr_expect_float_eq(storage[0], log(2.0), SCIPepsilon(scip));
   cr_expect_float_eq(constants[0], -log(2.0), SCIPepsilon(scip));
   for( i = 0; i < nreturned; ++i )
   {
      int point;
      cr_assert(isfinite(storage[i]));
      cr_assert(isfinite(constants[i]));
      for( point = 1; point <= 128; ++point )
         cr_expect_geq(storage[i] * point + constants[i] + 1e-12, log((SCIP_Real)point));
   }
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
}

/** The native initialization path previously aborted in a debug build, and
 * produced nonfinite estimators in an optimized build, on this original model. */
Test(separation, logarithmic_integral_domain_model)
{
   SCIP* model;
   SCIP_VAR* vars[3];
   SCIP_CONS* cons;
   SCIP_Bool success;
   int i;
   SCIP_CALL( SCIPcreate(&model) );
   SCIP_CALL( SCIPincludeDefaultPlugins(model) );
   SCIP_CALL( SCIPsetIntParam(model, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetIntParam(model, "lp/threads", 1) );
   SCIP_CALL( SCIPsetIntParam(model, "parallel/maxnthreads", 1) );
   SCIP_CALL( SCIPcreateProbBasic(model, "integer_log_secant") );
   SCIP_CALL( SCIPcreateVarBasic(model, &vars[0], "x", -2, 2, 0, SCIP_VARTYPE_INTEGER) );
   SCIP_CALL( SCIPcreateVarBasic(model, &vars[1], "y", -2, 2, 0, SCIP_VARTYPE_INTEGER) );
   SCIP_CALL( SCIPcreateVarBasic(model, &vars[2], "z", 0, 2, 1, SCIP_VARTYPE_CONTINUOUS) );
   for( i = 0; i < 3; ++i ) SCIP_CALL( SCIPaddVar(model, vars[i]) );
   SCIP_CALL( SCIPparseCons(model, &cons, "[linear] <domain>: <x> + <y> >= 1;",
      TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(model, cons) );
   SCIP_CALL( SCIPreleaseCons(model, &cons) );
   SCIP_CALL( SCIPparseCons(model, &cons, "[nonlinear] <graph>: <z> - log(<x>+<y>) == 0;",
      TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(model, cons) );
   SCIP_CALL( SCIPreleaseCons(model, &cons) );
   SCIP_CALL( SCIPsolve(model) );
   cr_assert_eq(SCIPgetStatus(model), SCIP_STATUS_OPTIMAL);
   cr_expect_float_eq(SCIPgetPrimalbound(model), 0.0, 1e-6);
   cr_expect_float_eq(SCIPgetDualbound(model), 0.0, 1e-6);
   for( i = 0; i < 3; ++i ) SCIP_CALL( SCIPreleaseVar(model, &vars[i]) );
   SCIP_CALL( SCIPfree(&model) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}
