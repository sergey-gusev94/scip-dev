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
 * @brief  tests estimation of entropy()
 */

/*---+----1----+----2----+----3----+----4----+----5----+----6----+----7----+----8----+----9----+----0----+----1----+----2*/

#include "scip/expr_entropy.c"
#include "../estimation.h"

Test(separation, entropy, .init = setup, .fini = teardown,
   .description = "test separation for an entropy expression"
   )
{
   SCIP_EXPR* expr;
   SCIP_Real coef;
   SCIP_Real constant;
   SCIP_Bool success;
   SCIP_Bool local;
   SCIP_Bool branchcand;
   SCIP_INTERVAL localbounds;
   SCIP_INTERVAL globalbounds;
   SCIP_Real refpoint;

   SCIP_CALL( SCIPincludeExprhdlrEntropy(scip) );

   SCIP_CALL( SCIPcreateExprEntropy(scip, &expr, zexpr, NULL, NULL) );

   SCIPintervalSetBounds(&localbounds, SCIPvarGetLbLocal(z), SCIPvarGetUbLocal(z));
   SCIPintervalSetBounds(&globalbounds, SCIPvarGetLbGlobal(z), SCIPvarGetUbGlobal(z));

   /* compute an overestimation (linearization) */
   refpoint = 2.0;
   branchcand = TRUE;
   SCIP_CALL( estimateEntropy(scip, expr, &localbounds, &globalbounds, &refpoint, TRUE, -SCIPinfinity(scip), &coef,
         &constant, &local, &success, &branchcand) );

   cr_assert(success);
   cr_assert_float_eq(constant, 2.0, SCIPepsilon(scip));
   cr_assert_float_eq(coef, -log(2.0) - 1.0, SCIPepsilon(scip));
   cr_assert(!local);
   cr_assert(!branchcand);

   /* compute an underestimation (secant) */
   refpoint = 2.0;
   branchcand = TRUE;
   SCIP_CALL( estimateEntropy(scip, expr, &localbounds, &globalbounds, &refpoint, FALSE, SCIPinfinity(scip), &coef,
         &constant, &local, &success, &branchcand) );

   cr_assert(success);
   cr_assert_float_eq(constant, 1.5 * log(3.0) - 1.5 * log(1.0), SCIPepsilon(scip));
   cr_assert_float_eq(coef, 0.5 * (-3.0 * log(3.0) + log(1.0)), SCIPepsilon(scip));
   cr_assert(local);
   cr_assert(branchcand);

   /* release expression */
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
}

Test(separation, entropy_initial_zero, .init = setup, .fini = teardown,
   .description = "initial entropy secants retain the valid zero endpoint")
{
   SCIP_EXPR* expr;
   SCIP_INTERVAL bounds;
   SCIP_Real storage[SCIP_EXPR_MAXINITESTIMATES];
   SCIP_Real* coefs[SCIP_EXPR_MAXINITESTIMATES];
   SCIP_Real constants[SCIP_EXPR_MAXINITESTIMATES];
   SCIP_Real lower[] = {0.0, -0.125, 0.0};
   SCIP_Real upper[] = {0.25, 0.25, 4.0};
   int nreturned;
   int i;
   int k;

   SCIP_CALL( SCIPcreateExprEntropy(scip, &expr, zexpr, NULL, NULL) );
   for( i = 0; i < SCIP_EXPR_MAXINITESTIMATES; ++i )
      coefs[i] = &storage[i];
   for( k = 0; k < 3; ++k )
   {
      SCIPintervalSetBounds(&bounds, lower[k], upper[k]);
      nreturned = -1;
      SCIP_CALL( initestimatesEntropy(scip, expr, &bounds, FALSE, coefs, constants, &nreturned) );
      cr_assert_eq(nreturned, 1);
      cr_assert(isfinite(storage[0]));
      cr_assert(isfinite(constants[0]));
      cr_expect_float_eq(constants[0], 0.0, 1e-12);
      cr_expect_float_eq(storage[0] * upper[k] + constants[0], -upper[k] * log(upper[k]), 1e-12);
      for( i = 1; i <= 16; ++i )
      {
         SCIP_Real point = upper[k] * i / 16.0;
         cr_expect_leq(storage[0] * point + constants[0], -point * log(point) + 1e-12);
      }
   }
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
}

Test(separation, entropy_initial_refusals, .init = setup, .fini = teardown,
   .description = "initial entropy secants refuse empty, fixed, and unbounded domains")
{
   SCIP_EXPR* expr;
   SCIP_INTERVAL bounds;
   SCIP_Real storage[SCIP_EXPR_MAXINITESTIMATES];
   SCIP_Real* coefs[SCIP_EXPR_MAXINITESTIMATES];
   SCIP_Real constants[SCIP_EXPR_MAXINITESTIMATES];
   SCIP_Real lower[] = {-1.0, 0.0, 1.0, 0.0, -1.0};
   SCIP_Real upper[] = {-0.5, 0.0, 1.0, SCIPinfinity(scip), 0.0};
   int nreturned;
   int i;

   SCIP_CALL( SCIPcreateExprEntropy(scip, &expr, zexpr, NULL, NULL) );
   for( i = 0; i < SCIP_EXPR_MAXINITESTIMATES; ++i )
      coefs[i] = &storage[i];
   for( i = 0; i < 5; ++i )
   {
      SCIPintervalSetBounds(&bounds, lower[i], upper[i]);
      nreturned = -1;
      SCIP_CALL( initestimatesEntropy(scip, expr, &bounds, FALSE, coefs, constants, &nreturned) );
      cr_expect_eq(nreturned, 0);
   }
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
}
