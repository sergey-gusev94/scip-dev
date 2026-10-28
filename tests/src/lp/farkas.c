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

/**@file   farkas.c
 * @brief  Farkas validation retains small coefficients with material bound contributions
 */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/struct_scip.h"
#include "include/scip_test.h"
#include "lpi/lpi.h"

/** Supply the claimed certificate at the LPI boundary; all checker arithmetic uses production code. */
static
SCIP_RETCODE suppliedDualfarkas(
   SCIP_LPI*             lpi,
   SCIP_Real*            dualfarkas
   )
{
   assert(lpi != NULL);
   dualfarkas[0] = 1.0;
   return SCIP_OKAY;
}

#define SCIPlpiGetDualfarkas suppliedDualfarkas
#include "scip/lp.c"
#undef SCIPlpiGetDualfarkas

enum CertificateSequence
{
   CHECK_ONCE,
   CHECK_TWICE,
   FETCH_THEN_CHECK
};

/** Check the supplied ray for a one-row LP, independently of an LP solver's numerical behavior. */
static
void checkCertificate(
   SCIP_Real             lb,
   SCIP_Real             ub,
   SCIP_Real             coef,
   SCIP_Bool             expectedvalid,
   enum CertificateSequence sequence
   )
{
   SCIP* scip;
   SCIP_VAR* origvar;
   SCIP_VAR* var;
   SCIP_COL* col;
   SCIP_ROW* row;
   SCIP_LP checker = {0};
   SCIP_Bool valid;

   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "small_farkas_coefficient") );
   SCIP_CALL( SCIPsetBoolParam(scip, "lp/checkfarkas", TRUE) );
   SCIP_CALL( SCIPsetRealParam(scip, "numerics/dualfeastol", 1e-7) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &origvar, "x", lb, ub, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, origvar) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, origvar, &var) );
   SCIP_CALL( SCIPvarColumn(var, SCIPblkmem(scip), scip->set, scip->stat, scip->transprob, scip->lp) );
   col = SCIPvarGetCol(var);
   SCIP_CALL( SCIProwCreate(&row, SCIPblkmem(scip), scip->set, scip->stat, "small_row", 1, &col, &coef,
      0.5, SCIPinfinity(scip), SCIP_ROWORIGINTYPE_UNSPEC, NULL, FALSE, FALSE, FALSE) );

   /* The coefficient survives row creation, but the old checker treats it as dual-feasibly zero. */
   cr_assert_not(SCIPisZero(scip, coef));
   cr_assert(SCIPisDualfeasZero(scip, coef));
   cr_assert_eq(row->vals[0], coef);

   checker.lpi = scip->lp->lpi;
   checker.lpicols = &col;
   checker.lpirows = &row;
   checker.nlpicols = 1;
   checker.nlpirows = 1;
   checker.flushed = TRUE;
   checker.solved = TRUE;
   checker.lpsolstat = SCIP_LPSOLSTAT_INFEASIBLE;
   checker.validfarkaslp = -1;
   col->lppos = 0;
   col->lpdepth = 0;

   if( sequence == FETCH_THEN_CHECK )
   {
      SCIP_CALL( SCIPlpGetDualfarkas(&checker, scip->set, scip->stat, FALSE, NULL) );
   }
   SCIP_CALL( SCIPlpGetDualfarkas(&checker, scip->set, scip->stat, FALSE, &valid) );
   cr_expect_eq(valid, expectedvalid, "coefficient %g and bounds [%g,%g] give the wrong certificate result", coef, lb, ub);

   if( sequence == CHECK_TWICE )
   {
      SCIP_CALL( SCIPlpGetDualfarkas(&checker, scip->set, scip->stat, FALSE, &valid) );
      cr_expect_eq(valid, expectedvalid, "the cached certificate changed validity for bounds [%g,%g]", lb, ub);
   }

   col->lppos = -1;
   col->lpdepth = -1;
   SCIP_CALL( SCIProwRelease(&row, SCIPblkmem(scip), scip->set, scip->lp) );
   SCIP_CALL( SCIPreleaseVar(scip, &origvar) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

Test(farkas, small_coefficients)
{
   /* The first three LPs are feasible: their claimed ray cannot prove infeasibility. */
   checkCertificate(0.0, 1e8, 1e-8, FALSE, CHECK_ONCE);
   checkCertificate(-1e8, 0.0, -1e-8, FALSE, CHECK_ONCE);
   checkCertificate(0.0, 1e20, 1e-8, FALSE, CHECK_ONCE);

   /* This row really is infeasible: even the full bound contribution is only 0.01 < 0.5. */
   checkCertificate(0.0, 1e6, 1e-8, TRUE, CHECK_ONCE);
}

Test(farkas, repeated_validation)
{
   /* Cached multipliers must not turn a rejected proof into an accepted proof. */
   checkCertificate(0.0, 1e8, 1e-8, FALSE, CHECK_TWICE);
   checkCertificate(0.0, 1e6, 1e-8, TRUE, CHECK_TWICE);
}

Test(farkas, validation_after_fetch)
{
   /* Fetching multipliers without a validity request must not suppress a later check. */
   checkCertificate(0.0, 1e8, 1e-8, FALSE, FETCH_THEN_CHECK);
}
