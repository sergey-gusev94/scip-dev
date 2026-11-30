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
 * @brief  LP certificates retain material contributions and requested validation
 */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/struct_scip.h"
#include "include/scip_test.h"
#include "lpi/lpi.h"

static int farkasRows = 1;

/** Supply the claimed certificate at the LPI boundary; all checker arithmetic uses production code. */
static
SCIP_RETCODE suppliedDualfarkas(
   SCIP_LPI*             lpi,
   SCIP_Real*            dualfarkas
   )
{
   int r;

   assert(lpi != NULL);
   for( r = 0; r < farkasRows; ++r )
      dualfarkas[r] = 1.0;
   return SCIP_OKAY;
}

static SCIP_Real solutionValue;
static SCIP_Real solutionRedcost;
static SCIP_Real solutionObjective;

/** Supply solver values; primal and dual validation remain entirely in production code. */
static
SCIP_RETCODE suppliedSol(
   SCIP_LPI*             lpi,
   SCIP_Real*            objval,
   SCIP_Real*            primsol,
   SCIP_Real*            dualsol,
   SCIP_Real*            activity,
   SCIP_Real*            redcost
   )
{
   assert(lpi != NULL);
   if( objval != NULL )
      *objval = solutionObjective;
   if( primsol != NULL )
      primsol[0] = solutionValue;
   if( dualsol != NULL )
      dualsol[0] = 0.0;
   if( activity != NULL )
      activity[0] = solutionValue;
   if( redcost != NULL )
      redcost[0] = solutionRedcost;
   return SCIP_OKAY;
}

#define SCIPlpiGetDualfarkas suppliedDualfarkas
#define SCIPlpiGetSol suppliedSol
#include "scip/lp.c"
#undef SCIPlpiGetSol
#undef SCIPlpiGetDualfarkas

struct CheckerFixture
{
   SCIP*                 scip;
   SCIP_VAR*             origvar;
   SCIP_COL*             col;
   SCIP_ROW*             row;
   SCIP_LP               lp;
};

/** Construct one real SCIP column and row, with LP result metadata supplied by the test. */
static
void createFixture(
   struct CheckerFixture* fixture,
   SCIP_Real             lb,
   SCIP_Real             ub,
   SCIP_Real             obj,
   SCIP_Real             coef,
   SCIP_Real             lhs
   )
{
   SCIP* scip;
   SCIP_VAR* var;

   BMSclearMemory(fixture);
   SCIP_CALL( SCIPcreate(&fixture->scip) );
   scip = fixture->scip;
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "lp_certificate") );
   SCIP_CALL( SCIPsetBoolParam(scip, "lp/checkfarkas", TRUE) );
   SCIP_CALL( SCIPsetRealParam(scip, "numerics/dualfeastol", 1e-7) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &fixture->origvar, "x", lb, ub, obj, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, fixture->origvar) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, fixture->origvar, &var) );
   SCIP_CALL( SCIPvarColumn(var, SCIPblkmem(scip), scip->set, scip->stat, scip->transprob, scip->lp) );
   fixture->col = SCIPvarGetCol(var);
   SCIP_CALL( SCIProwCreate(&fixture->row, SCIPblkmem(scip), scip->set, scip->stat, "row", 1,
      &fixture->col, &coef, lhs, SCIPinfinity(scip), SCIP_ROWORIGINTYPE_UNSPEC, NULL, FALSE, FALSE, FALSE) );

   fixture->lp.lpi = scip->lp->lpi;
   fixture->lp.lpicols = &fixture->col;
   fixture->lp.lpirows = &fixture->row;
   fixture->lp.nlpicols = 1;
   fixture->lp.nlpirows = 1;
   fixture->lp.flushed = TRUE;
   fixture->lp.solved = TRUE;
   fixture->lp.validfarkaslp = -1;
   fixture->lp.validsollp = -1;
   fixture->lp.feastol = SCIPfeastol(scip);
   fixture->col->lppos = 0;
   fixture->col->lpdepth = 0;
}

static
void freeFixture(
   struct CheckerFixture* fixture
   )
{
   SCIP* scip = fixture->scip;

   fixture->col->lppos = -1;
   fixture->col->lpdepth = -1;
   SCIP_CALL( SCIProwRelease(&fixture->row, SCIPblkmem(scip), scip->set, scip->lp) );
   SCIP_CALL( SCIPreleaseVar(scip, &fixture->origvar) );
   SCIP_CALL( SCIPfree(&fixture->scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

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
   struct CheckerFixture fixture;
   SCIP* scip;
   SCIP_Bool valid;

   createFixture(&fixture, lb, ub, 0.0, coef, 0.5);
   scip = fixture.scip;
   fixture.lp.lpsolstat = SCIP_LPSOLSTAT_INFEASIBLE;

   /* The coefficient survives row creation, but the old checker treats it as dual-feasibly zero. */
   cr_assert_not(SCIPisZero(scip, coef));
   cr_assert(SCIPisDualfeasZero(scip, coef));
   cr_assert_eq(fixture.row->vals[0], coef);

   if( sequence == FETCH_THEN_CHECK )
   {
      SCIP_CALL( SCIPlpGetDualfarkas(&fixture.lp, scip->set, scip->stat, FALSE, NULL) );
   }
   SCIP_CALL( SCIPlpGetDualfarkas(&fixture.lp, scip->set, scip->stat, FALSE, &valid) );
   cr_expect_eq(valid, expectedvalid, "coefficient %g and bounds [%g,%g] give the wrong certificate result", coef, lb, ub);

   if( sequence == CHECK_TWICE )
   {
      SCIP_CALL( SCIPlpGetDualfarkas(&fixture.lp, scip->set, scip->stat, FALSE, &valid) );
      cr_expect_eq(valid, expectedvalid, "the cached certificate changed validity for bounds [%g,%g]", lb, ub);
   }

   freeFixture(&fixture);
}

Test(farkas, small_coefficients)
{
   /* These LPs are feasible: their claimed ray cannot prove infeasibility. */
   checkCertificate(0.0, 1e8, 1e-8, FALSE, CHECK_ONCE);
   checkCertificate(-1e8, 0.0, -1e-8, FALSE, CHECK_ONCE);

   /* Against an infinite bound, a coefficient within the dual feasibility tolerance counts as zero, as in upstream
    * SCIP, so this ray is accepted although the LP is feasible. Rejecting it would also reject every proof whose
    * rows leave a rounding residue on an unbounded column (see roundoff_residue).
    */
   checkCertificate(0.0, 1e20, 1e-8, TRUE, CHECK_ONCE);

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

Test(farkas, roundoff_residue)
{
   SCIP* scip;
   SCIP_VAR* origvar;
   SCIP_VAR* var;
   SCIP_COL* col;
   SCIP_ROW* rows[3];
   SCIP_Real coefs[3] = { 0.1, 0.2, -0.3 };
   SCIP_Real lhss[3] = { 1.0, 1.0, -1.0 };
   SCIP_LP checker = {0};
   SCIP_Bool valid;
   int r;

   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "farkas_roundoff_residue") );
   SCIP_CALL( SCIPsetBoolParam(scip, "lp/checkfarkas", TRUE) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &origvar, "x", 0.0, SCIPinfinity(scip), 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, origvar) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, origvar, &var) );
   SCIP_CALL( SCIPvarColumn(var, SCIPblkmem(scip), scip->set, scip->stat, scip->transprob, scip->lp) );
   col = SCIPvarGetCol(var);

   /* x >= 10, x >= 5 and x <= 10/3 are infeasible, and the sum of the rows, 0 x >= 1, proves it. In binary64 the
    * summed coefficient of x is a rounding residue of about 5.6e-17 on a column without an upper bound.
    */
   for( r = 0; r < 3; ++r )
   {
      SCIP_CALL( SCIProwCreate(&rows[r], SCIPblkmem(scip), scip->set, scip->stat, "row", 1, &col, &coefs[r],
         lhss[r], SCIPinfinity(scip), SCIP_ROWORIGINTYPE_UNSPEC, NULL, FALSE, FALSE, FALSE) );
   }
   cr_assert_neq(coefs[0] + coefs[1] + coefs[2], 0.0);

   checker.lpi = scip->lp->lpi;
   checker.lpicols = &col;
   checker.lpirows = rows;
   checker.nlpicols = 1;
   checker.nlpirows = 3;
   checker.flushed = TRUE;
   checker.solved = TRUE;
   checker.lpsolstat = SCIP_LPSOLSTAT_INFEASIBLE;
   checker.validfarkaslp = -1;
   col->lppos = 0;
   col->lpdepth = 0;

   farkasRows = 3;
   SCIP_CALL( SCIPlpGetDualfarkas(&checker, scip->set, scip->stat, FALSE, &valid) );
   farkasRows = 1;
   cr_expect(valid, "a rounding residue on an unbounded column rejected a valid Farkas proof");

   col->lppos = -1;
   col->lpdepth = -1;
   for( r = 0; r < 3; ++r )
   {
      SCIP_CALL( SCIProwRelease(&rows[r], SCIPblkmem(scip), scip->set, scip->lp) );
   }
   SCIP_CALL( SCIPreleaseVar(scip, &origvar) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

/** Validate a reported solution for min x, 0 <= x <= 1, x >= 0. */
static
void checkSolution(
   SCIP_Real             primsol,
   SCIP_Real             redcost,
   SCIP_Real             objval,
   SCIP_Bool             expectedprimal,
   SCIP_Bool             expecteddual,
   enum CertificateSequence sequence,
   SCIP_Bool             checkprimal,
   SCIP_Bool             checkdual
   )
{
   struct CheckerFixture fixture;
   SCIP* scip;
   SCIP_Bool primalfeasible;
   SCIP_Bool dualfeasible;
   int checks;
   int i;

   createFixture(&fixture, 0.0, 1.0, 1.0, 1.0, 0.0);
   scip = fixture.scip;
   fixture.lp.lpsolstat = SCIP_LPSOLSTAT_OPTIMAL;
   fixture.lp.lpobjval = objval;
   fixture.lp.lastlpalgo = SCIP_LPALGO_DUALSIMPLEX;
   fixture.lp.solisbasic = FALSE;
   solutionValue = primsol;
   solutionRedcost = redcost;
   solutionObjective = objval;

   if( sequence == FETCH_THEN_CHECK )
   {
      SCIP_CALL( SCIPlpGetSol(&fixture.lp, scip->set, scip->stat, NULL, NULL) );
   }
   checks = sequence == CHECK_TWICE ? 2 : 1;
   for( i = 0; i < checks; ++i )
   {
      SCIP_CALL( SCIPlpGetSol(&fixture.lp, scip->set, scip->stat,
         checkprimal ? &primalfeasible : NULL, checkdual ? &dualfeasible : NULL) );
      if( checkprimal )
         cr_expect_eq(primalfeasible, expectedprimal, "primal validation changed for reported x=%g on check %d", primsol, i);
      if( checkdual )
         cr_expect_eq(dualfeasible, expecteddual, "dual validation changed for reported x=%g on check %d", primsol, i);
   }
   freeFixture(&fixture);
}

Test(farkas, solution_repeated_validation)
{
   /* Feasible primal x=0.5, but its claimed objective 0.5 is unsupported by the dual bound zero. */
   checkSolution(0.5, 0.0, 0.5, TRUE, FALSE, CHECK_TWICE, TRUE, TRUE);
   checkSolution(2.0, 0.0, 0.5, FALSE, FALSE, CHECK_TWICE, TRUE, TRUE);
   checkSolution(0.0, 1.0, 0.0, TRUE, TRUE, CHECK_TWICE, TRUE, TRUE);
}

Test(farkas, solution_validation_after_fetch)
{
   checkSolution(0.5, 0.0, 0.5, TRUE, FALSE, FETCH_THEN_CHECK, FALSE, TRUE);
   checkSolution(2.0, 0.0, 0.5, FALSE, FALSE, FETCH_THEN_CHECK, TRUE, FALSE);
   checkSolution(0.0, 1.0, 0.0, TRUE, TRUE, FETCH_THEN_CHECK, TRUE, TRUE);
}
