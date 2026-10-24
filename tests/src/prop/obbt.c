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

/**@file   obbt.c
 * @brief  unit test for prop_obbt methods
 */

/*---+----1----+----2----+----3----+----4----+----5----+----6----+----7----+----8----+----9----+----0----+----1----+----2*/

#include "scip/scip.h"
#include "scip/struct_lp.h"

/* fraction by which solveProbingLPPerturbed() moves the solution of the auxiliary LP of solveBilinearLP() from
 * (x*,y*) towards (perturbxs,perturbys); this emulates an LP solution that is optimal only within tolerances
 */
static SCIP_Real perturbation = 0.0;
static SCIP_VAR* perturbx;
static SCIP_VAR* perturby;
static SCIP_Real perturbxs;
static SCIP_Real perturbys;

/* solves the probing LP and, if it contains the auxiliary row of solveBilinearLP(), perturbs the primal solution of
 * perturbx and perturby; the dual solution is not changed
 */
static
SCIP_RETCODE solveProbingLPPerturbed(
   SCIP*                 _scip,
   int                   itlim,
   SCIP_Bool*            lperror,
   SCIP_Bool*            cutoff
   )
{
   int nrows;

   SCIP_CALL( SCIPsolveProbingLP(_scip, itlim, lperror, cutoff) );

   nrows = SCIPgetNLPRows(_scip);
   if( perturbation != 0.0 && !(*lperror) && SCIPgetLPSolstat(_scip) == SCIP_LPSOLSTAT_OPTIMAL && nrows > 0
      && strcmp(SCIProwGetName(SCIPgetLPRows(_scip)[nrows - 1]), "bilinrow") == 0 )
   {
      SCIP_COL* colx = SCIPvarGetCol(perturbx);
      SCIP_COL* coly = SCIPvarGetCol(perturby);

      colx->primsol += perturbation * (perturbxs - colx->primsol);
      coly->primsol += perturbation * (perturbys - coly->primsol);
   }

   return SCIP_OKAY;
}

#define SCIPsolveProbingLP solveProbingLPPerturbed
#include "scip/prop_obbt.c"
#undef SCIPsolveProbingLP

#include "include/scip_test.h"

static SCIP* scip;
static SCIP_VAR* x;
static SCIP_VAR* y;
static SCIP_VAR* z;
static SCIP_VAR* origx;
static SCIP_VAR* origy;
static SCIP_VAR* origz;

/* creates scip and a problem with variables x, y, and z */
static
void createProblem(
   SCIP_Real             lbx,
   SCIP_Real             ubx,
   SCIP_Real             lby,
   SCIP_Real             uby,
   SCIP_Real             lbz,
   SCIP_Real             ubz
   )
{
   perturbation = 0.0;

   SCIP_CALL( SCIPcreate(&scip) );

   /* create a problem */
   SCIP_CALL( SCIPcreateProbBasic(scip, "problem") );

   SCIP_CALL( SCIPcreateVarBasic(scip, &origx, "x", lbx, ubx, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &origy, "y", lby, uby, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &origz, "z", lbz, ubz, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, origx) );
   SCIP_CALL( SCIPaddVar(scip, origy) );
   SCIP_CALL( SCIPaddVar(scip, origz) );

   TESTscipSetStage(scip, SCIP_STAGE_SOLVING, TRUE);
   x = SCIPvarGetTransVar(origx);
   y = SCIPvarGetTransVar(origy);
   z = SCIPvarGetTransVar(origz);
}

/* creates the problem used by most tests */
static
void setup(void)
{
   createProblem(-10.0, 10.0, -5.0, 5.0, 1.0, 3.0);
}

/* frees scip */
static
void teardown(void)
{
   /* free variables */
   SCIP_CALL( SCIPreleaseVar(scip, &origz) );
   SCIP_CALL( SCIPreleaseVar(scip, &origy) );
   SCIP_CALL( SCIPreleaseVar(scip, &origx) );

   /* free SCIP */
   SCIP_CALL( SCIPfree(&scip) );

   /* check for memory leaks */
   cr_assert_eq(BMSgetMemoryUsed(), 0, "There is are memory leak!!");
}

/* helper function to add a row containing two variables via SCIPaddRowProbing() */
static
SCIP_RETCODE addRowProbing(SCIP* _scip, SCIP_VAR* _x, SCIP_VAR* _y, SCIP_Real coefx, SCIP_Real coefy, SCIP_Real lhs, SCIP_Real rhs)
{
   SCIP_ROW* row;

   SCIP_CALL( SCIPcreateEmptyRowUnspec(_scip, &row, "row", lhs, rhs, FALSE, FALSE, TRUE) );
   SCIP_CALL( SCIPaddVarToRow(_scip, row, _x, coefx) );
   SCIP_CALL( SCIPaddVarToRow(_scip, row, _y, coefy) );
   SCIP_CALL( SCIPaddRowProbing(_scip, row) );
   SCIP_CALL( SCIPreleaseRow(_scip, &row) );

   return SCIP_OKAY;
}

/* returns max_v xcoef * v_x - ycoef * v_y - constant over the vertices v of {(x,y) : a_i x + b_i y <= c_i, i < nsides},
 * where sides[i] = (a_i, b_i, c_i) must include the bounds of x and y
 */
static
SCIP_Real maxViolation(
   SCIP_Real             xcoef,
   SCIP_Real             ycoef,
   SCIP_Real             constant,
   SCIP_Real             sides[][3],
   int                   nsides
   )
{
   SCIP_Real maxviol = -SCIP_DEFAULT_INFINITY;
   int i;
   int j;
   int k;

   for( i = 0; i < nsides; ++i )
   {
      for( j = i + 1; j < nsides; ++j )
      {
         SCIP_Real det = sides[i][0] * sides[j][1] - sides[j][0] * sides[i][1];
         SCIP_Real vx;
         SCIP_Real vy;

         if( REALABS(det) < 1e-12 )
            continue;

         vx = (sides[i][2] * sides[j][1] - sides[j][2] * sides[i][1]) / det;
         vy = (sides[i][0] * sides[j][2] - sides[j][0] * sides[i][2]) / det;

         for( k = 0; k < nsides; ++k )
         {
            if( sides[k][0] * vx + sides[k][1] * vy > sides[k][2] + 1e-9 * MAX(1.0, REALABS(sides[k][2])) )
               break;
         }

         if( k == nsides )
            maxviol = MAX(maxviol, xcoef * vx - ycoef * vy - constant);
      }
   }

   return maxviol;
}

/* calls solveBilinearLP() for all corners with the given perturbation and checks that the found inequalities are valid
 * for the projection of the LP onto (x,y), given by sides, and touch it if the LP solution is not perturbed; returns
 * the number of found inequalities
 */
static
int checkCorners(
   SCIP_Real             pert,
   SCIP_Real             sides[][3],
   int                   nsides
   )
{
   SCIP_Real lbx = SCIPvarGetLbGlobal(x);
   SCIP_Real ubx = SCIPvarGetUbGlobal(x);
   SCIP_Real lby = SCIPvarGetLbGlobal(y);
   SCIP_Real uby = SCIPvarGetUbGlobal(y);
   SCIP_Real corners[4][4] = {{ubx, lby, lbx, uby}, {ubx, uby, lbx, lby}, {lbx, uby, ubx, lby}, {lbx, lby, ubx, uby}};
   int nfound = 0;
   int k;

   for( k = 0; k < 4; ++k )
   {
      SCIP_Real xcoef;
      SCIP_Real ycoef;
      SCIP_Real constant;

      perturbation = pert;
      perturbx = x;
      perturby = y;
      perturbxs = corners[k][0];
      perturbys = corners[k][1];

      SCIP_CALL( solveBilinearLP(scip, x, y, corners[k][0], corners[k][1], corners[k][2], corners[k][3], &xcoef, &ycoef,
            &constant, -1, NULL) );
      perturbation = 0.0;

      if( xcoef == SCIP_INVALID ) /*lint !e777*/
         continue;

      ++nfound;
      cr_expect(maxViolation(xcoef, ycoef, constant, sides, nsides) <= 1e-9, "corner %d: invalid inequality %g x <= %g y + %g",
         k, xcoef, ycoef, constant);
      if( pert == 0.0 )
         cr_expect(maxViolation(xcoef, ycoef, constant, sides, nsides) >= -1e-9, "corner %d: weak inequality", k);
   }

   return nfound;
}

Test(projection, onerow, .init = setup, .fini=teardown,
   .description = "single row example"
   )
{
   SCIP_Bool infeasible;
   SCIP_Real xcoef;
   SCIP_Real ycoef;
   SCIP_Real constant;
   SCIP_Bool lperror;
   int nnonzduals;

   /* construct LP */
   SCIP_CALL( SCIPconstructLP(scip, &infeasible) );
   assert(!infeasible);

   SCIP_CALL( SCIPstartProbing(scip) );

   /* x <= 0.4 y + 10 */
   SCIP_CALL( addRowProbing(scip, x, y, 1.0, -0.4, -SCIPinfinity(scip), 10.0) );

   /* necessary to solve to probing LP before creating new probing nodes in solveBilinearLP() */
   SCIP_CALL( SCIPsolveProbingLP(scip, -1, &lperror, NULL) );
   assert(!lperror);

   SCIP_CALL( solveBilinearLP(scip, x, y, -10, 5, 10, -5, &xcoef, &ycoef, &constant, -1, &nnonzduals) );
   cr_expect(nnonzduals == 1);
   cr_expect(SCIPisEQ(scip, xcoef, 1.0));
   cr_expect(SCIPisEQ(scip, ycoef, 0.4));
   cr_expect(SCIPisEQ(scip, constant, 10.0));

   SCIP_CALL( SCIPendProbing(scip) );
}

Test(projection, tworows, .init = setup, .fini=teardown,
   .description = "two row example"
   )
{
   SCIP_Bool infeasible;
   SCIP_Real xcoef;
   SCIP_Real ycoef;
   SCIP_Real constant;
   SCIP_Bool lperror;
   int nnonzduals;

   /* construct LP */
   SCIP_CALL( SCIPconstructLP(scip, &infeasible) );
   assert(!infeasible);

   SCIP_CALL( SCIPstartProbing(scip) );

   /* x <= 0.4 y + 10 */
   SCIP_CALL( addRowProbing(scip, x, y, 1.0, -0.4, -SCIPinfinity(scip), 10.0) );

   /* x <= 0.7 y + 5 */
   SCIP_CALL( addRowProbing(scip, x, y, 1.0, -0.7, -SCIPinfinity(scip), 5.0) );

   /* necessary to solve to probing LP before creating new probing nodes in solveBilinearLP() */
   SCIP_CALL( SCIPsolveProbingLP(scip, -1, &lperror, NULL) );
   assert(!lperror);

   SCIP_CALL( solveBilinearLP(scip, x, y, -10, 5, 10, -5, &xcoef, &ycoef, &constant, -1, &nnonzduals) );
   cr_expect(nnonzduals == 1);
   cr_expect(SCIPisEQ(scip, xcoef, 1.0));
   cr_expect(SCIPisEQ(scip, ycoef, 0.7));
   cr_expect(SCIPisEQ(scip, constant, 5.0));

   SCIP_CALL( SCIPendProbing(scip) );
}

Test(projection, transitivity, .init = setup, .fini=teardown,
   .description = "example involving two rows that need to be combined together"
   )
{
   SCIP_Bool infeasible;
   SCIP_Real xcoef;
   SCIP_Real zcoef;
   SCIP_Real constant;
   SCIP_Bool lperror;
   int nnonzduals;

   /* construct LP */
   SCIP_CALL( SCIPconstructLP(scip, &infeasible) );
   assert(!infeasible);

   SCIP_CALL( SCIPstartProbing(scip) );

   /* x <= y */
   SCIP_CALL( addRowProbing(scip, x, y, 1.0, -1.0, -SCIPinfinity(scip), 0.0) );

   /* y <= z */
   SCIP_CALL( addRowProbing(scip, y, z, 1.0, -1.0, -SCIPinfinity(scip), 0.0) );

   /* necessary to solve to probing LP before creating new probing nodes in solveBilinearLP() */
   SCIP_CALL( SCIPsolveProbingLP(scip, -1, &lperror, NULL) );
   assert(!lperror);

   SCIP_CALL( solveBilinearLP(scip, x, z, 0.0, 2.0, 10, 1.0, &xcoef, &zcoef, &constant, -1, &nnonzduals) );
   cr_expect(nnonzduals == 2);
   cr_expect(SCIPisEQ(scip, xcoef, 1.0));
   cr_expect(SCIPisEQ(scip, zcoef, 1.0));
   cr_expect(SCIPisEQ(scip, constant, 0.0));

   SCIP_CALL( SCIPendProbing(scip) );
}

Test(projection, threevars, .init = setup, .fini=teardown,
   .description = "three variable example"
   )
{
   SCIP_Bool infeasible;
   SCIP_Real xcoef;
   SCIP_Real ycoef;
   SCIP_Real zcoef;
   SCIP_Real constant;
   SCIP_Bool lperror;
   int nnonzduals;

   /* construct LP */
   SCIP_CALL( SCIPconstructLP(scip, &infeasible) );
   assert(!infeasible);

   SCIP_CALL( SCIPsetIntParam(scip, "lp/scaling", 0) );
   SCIP_CALL( SCIPstartProbing(scip) );

   /* 2.2x <= 1.2 z + 1 */
   SCIP_CALL( addRowProbing(scip, x, z, 2.2, -1.2, -SCIPinfinity(scip), 1.0) );

   /* -0.4z >= -0.8 y + 2  <=> 2 <= 0.8y - 0.4z */
   SCIP_CALL( addRowProbing(scip, z, y, -0.4, 0.8, 2.0, SCIPinfinity(scip)) );

   /* necessary to solve to probing LP before creating new probing nodes in solveBilinearLP() */
   SCIP_CALL( SCIPsolveProbingLP(scip, -1, &lperror, NULL) );
   assert(!lperror);

   SCIP_CALL( solveBilinearLP(scip, x, z, -10, 3, 10, 1, &xcoef, &zcoef, &constant, -1, &nnonzduals) );
   cr_expect(nnonzduals == 1);
   cr_expect(SCIPisEQ(scip, xcoef, 1.0));
   cr_expect(SCIPisEQ(scip, zcoef, 1.2/2.2));
   cr_expect(SCIPisEQ(scip, constant, 1.0/2.2));

   SCIP_CALL( solveBilinearLP(scip, z, y, 1, 5, 3, -5, &zcoef, &ycoef, &constant, -1, &nnonzduals) );
   cr_expect(nnonzduals == 1);
   cr_expect(SCIPisEQ(scip, zcoef, 1.0));
   cr_expect(SCIPisEQ(scip, ycoef, 2.0));
   cr_expect(SCIPisEQ(scip, constant, -5.0));

   /* the resulting inequality y >= 3 results in no useful inequality */
   SCIP_CALL( solveBilinearLP(scip, x, y, -10, 5, 10, -5, &xcoef, &ycoef, &constant, -1, &nnonzduals) );
   cr_expect(nnonzduals == 0);
   cr_expect(xcoef == SCIP_INVALID);
   cr_expect(ycoef == SCIP_INVALID);
   cr_expect(constant == SCIP_INVALID);

   SCIP_CALL( SCIPendProbing(scip) );
}

Test(projection, fourrows, .init = setup, .fini=teardown,
   .description = "four rows example"
   )
{
   SCIP_Bool infeasible;
   SCIP_Real xcoef;
   SCIP_Real ycoef;
   SCIP_Real constant;
   SCIP_Bool lperror;
   int nnonzduals;

   /* construct LP */
   SCIP_CALL( SCIPconstructLP(scip, &infeasible) );
   assert(!infeasible);

   SCIP_CALL( SCIPsetIntParam(scip, "lp/scaling", 0) );
   SCIP_CALL( SCIPstartProbing(scip) );

   /* TR: 3 x <= -5 y + 30  <=> -3x >= 5y - 30 */
   SCIP_CALL( addRowProbing(scip, x, y, -3.0, -5.0, -30.0, SCIPinfinity(scip)) );

   /* TL: -10 x <= -5 y + 100 */
   SCIP_CALL( addRowProbing(scip, x, y, -10.0, 5.0, -SCIPinfinity(scip), 100.0) );

   /* BR: x <= y + 8 */
   SCIP_CALL( addRowProbing(scip, x, y, 1.0, -1.0, -SCIPinfinity(scip), 8.0) );

   /* BL: -3 x <= 5 y + 40  <=> 3x >= -5y - 40 */
   SCIP_CALL( addRowProbing(scip, x, y, 3.0, 5.0, -40.0, SCIPinfinity(scip)) );

   /* necessary to solve to probing LP before creating new probing nodes in solveBilinearLP() */
   SCIP_CALL( SCIPsolveProbingLP(scip, -1, &lperror, NULL) );
   assert(!lperror);

   /* TR */
   SCIP_CALL( solveBilinearLP(scip, x, y, -10, -5, 10, 5, &xcoef, &ycoef, &constant, -1, &nnonzduals) );
   cr_expect(nnonzduals == 1);
   cr_expect(SCIPisEQ(scip, xcoef, 1.0));
   cr_expect(SCIPisEQ(scip, ycoef, -5.0/3.0));
   cr_expect(SCIPisEQ(scip, constant, 10.0));

   /* TL */
   SCIP_CALL( solveBilinearLP(scip, x, y, 10, -5, -10, 5, &xcoef, &ycoef, &constant, -1, &nnonzduals) );
   cr_expect(nnonzduals == 1);
   cr_expect(SCIPisEQ(scip, xcoef, -1.0));
   cr_expect(SCIPisEQ(scip, ycoef, -0.5));
   cr_expect(SCIPisEQ(scip, constant, 10.0));

   /* BR */
   SCIP_CALL( solveBilinearLP(scip, x, y, -10, 5, 10, -5, &xcoef, &ycoef, &constant, -1, &nnonzduals) );
   cr_expect(nnonzduals == 1);
   cr_expect(SCIPisEQ(scip, xcoef, 1.0));
   cr_expect(SCIPisEQ(scip, ycoef, 1.0));
   cr_expect(SCIPisEQ(scip, constant, 8.0));

   /* BL */
   SCIP_CALL( solveBilinearLP(scip, x, y, 10, 5, -10, -5, &xcoef, &ycoef, &constant, -1, &nnonzduals) );
   cr_expect(nnonzduals == 1);
   cr_expect(SCIPisEQ(scip, xcoef, -1.0));
   cr_expect(SCIPisEQ(scip, ycoef, 5.0/3.0));
   cr_expect(SCIPisEQ(scip, constant, 40.0/3.0));

   SCIP_CALL( SCIPendProbing(scip) );
}

Test(projection, perturbednormalization, .fini = teardown,
   .description = "inequality stays valid after normalization if the LP solution is optimal only within tolerances"
   )
{
   SCIP_Real sides[5][3] = {{-1.0, 0.0, 0.0}, {1.0, 0.0, 1.0}, {0.0, -1.0, 0.0}, {0.0, 1.0, 499999.0}, {-1.0, 1.0, 0.0}};
   SCIP_Bool infeasible;
   SCIP_Real xcoef;
   SCIP_Real ycoef;
   SCIP_Real constant;
   SCIP_Bool lperror;

   createProblem(0.0, 1.0, 0.0, 499999.0, 1.0, 3.0);

   SCIP_CALL( SCIPconstructLP(scip, &infeasible) );
   assert(!infeasible);

   SCIP_CALL( SCIPstartProbing(scip) );

   /* x >= y */
   SCIP_CALL( addRowProbing(scip, x, y, 1.0, -1.0, 0.0, SCIPinfinity(scip)) );

   SCIP_CALL( SCIPsolveProbingLP(scip, -1, &lperror, NULL) );
   assert(!lperror);

   /* the optimum of the auxiliary LP is (0.999998,0.999998); moving it back towards (1,0) by 2.5e-4 makes the objective
    * worse by only 5e-10, but the right-hand side computed from this point is too small by 5e-10 before and by 2.5e-4
    * after normalization
    */
   perturbation = 2.5e-4;
   perturbx = x;
   perturby = y;
   perturbxs = 1.0;
   perturbys = 0.0;

   SCIP_CALL( solveBilinearLP(scip, x, y, 1.0, 0.0, 0.0, 499999.0, &xcoef, &ycoef, &constant, -1, NULL) );
   cr_expect(SCIPisEQ(scip, xcoef, -1.0));
   cr_expect(SCIPisEQ(scip, ycoef, -1.0));

   /* -x <= -y + constant must hold at (0,0) */
   cr_expect(constant >= 0.0, "constant %g cuts off (0,0)", constant);
   cr_expect(SCIPisZero(scip, constant));
   cr_expect(maxViolation(xcoef, ycoef, constant, sides, 5) <= 1e-9);

   SCIP_CALL( SCIPendProbing(scip) );
}

Test(projection, perturbedcorners, .init = setup, .fini = teardown,
   .description = "inequalities for all corners are valid if the LP solution is optimal only within tolerances"
   )
{
   /* the four rows of the test fourrows and the bounds of x and y */
   SCIP_Real sides[8][3] = {{3.0, 5.0, 30.0}, {-10.0, 5.0, 100.0}, {1.0, -1.0, 8.0}, {-3.0, -5.0, 40.0},
      {-1.0, 0.0, 10.0}, {1.0, 0.0, 10.0}, {0.0, -1.0, 5.0}, {0.0, 1.0, 5.0}};
   SCIP_Bool infeasible;
   SCIP_Bool lperror;

   SCIP_CALL( SCIPconstructLP(scip, &infeasible) );
   assert(!infeasible);

   SCIP_CALL( SCIPsetIntParam(scip, "lp/scaling", 0) );
   SCIP_CALL( SCIPstartProbing(scip) );

   SCIP_CALL( addRowProbing(scip, x, y, -3.0, -5.0, -30.0, SCIPinfinity(scip)) );
   SCIP_CALL( addRowProbing(scip, x, y, -10.0, 5.0, -SCIPinfinity(scip), 100.0) );
   SCIP_CALL( addRowProbing(scip, x, y, 1.0, -1.0, -SCIPinfinity(scip), 8.0) );
   SCIP_CALL( addRowProbing(scip, x, y, 3.0, 5.0, -40.0, SCIPinfinity(scip)) );

   SCIP_CALL( SCIPsolveProbingLP(scip, -1, &lperror, NULL) );
   assert(!lperror);

   cr_expect(checkCorners(0.0, sides, 8) == 4);
   cr_expect(checkCorners(1e-3, sides, 8) == 4);
   cr_expect(checkCorners(1e-1, sides, 8) == 4);

   SCIP_CALL( SCIPendProbing(scip) );
}

Test(projection, rangedandequality, .init = setup, .fini = teardown,
   .description = "two-sided and equality rows, with and without perturbation of the LP solution"
   )
{
   /* -2 <= x - y <= 3 and x + y = z with z in [1,3], and the bounds of x and y */
   SCIP_Real sides[8][3] = {{-1.0, 1.0, 2.0}, {1.0, -1.0, 3.0}, {-1.0, -1.0, -1.0}, {1.0, 1.0, 3.0},
      {-1.0, 0.0, 10.0}, {1.0, 0.0, 10.0}, {0.0, -1.0, 5.0}, {0.0, 1.0, 5.0}};
   SCIP_Bool infeasible;
   SCIP_Bool lperror;
   SCIP_ROW* row;

   SCIP_CALL( SCIPconstructLP(scip, &infeasible) );
   assert(!infeasible);

   SCIP_CALL( SCIPstartProbing(scip) );

   SCIP_CALL( addRowProbing(scip, x, y, 1.0, -1.0, -2.0, 3.0) );

   SCIP_CALL( SCIPcreateEmptyRowUnspec(scip, &row, "row", 0.0, 0.0, FALSE, FALSE, TRUE) );
   SCIP_CALL( SCIPaddVarToRow(scip, row, x, 1.0) );
   SCIP_CALL( SCIPaddVarToRow(scip, row, y, 1.0) );
   SCIP_CALL( SCIPaddVarToRow(scip, row, z, -1.0) );
   SCIP_CALL( SCIPaddRowProbing(scip, row) );
   SCIP_CALL( SCIPreleaseRow(scip, &row) );

   SCIP_CALL( SCIPsolveProbingLP(scip, -1, &lperror, NULL) );
   assert(!lperror);

   cr_expect(checkCorners(0.0, sides, 8) == 4);
   cr_expect(checkCorners(1e-3, sides, 8) == 4);
   cr_expect(checkCorners(1e-1, sides, 8) == 4);

   SCIP_CALL( SCIPendProbing(scip) );
}

Test(projection, freecolumn, .fini = teardown,
   .description = "a column with infinite bounds whose reduced cost is zero does not prevent the inequality"
   )
{
   SCIP_Bool infeasible;
   SCIP_Real xcoef;
   SCIP_Real ycoef;
   SCIP_Real constant;
   SCIP_Bool lperror;

   createProblem(-10.0, 10.0, -5.0, 5.0, -SCIP_DEFAULT_INFINITY, SCIP_DEFAULT_INFINITY);

   SCIP_CALL( SCIPconstructLP(scip, &infeasible) );
   assert(!infeasible);

   SCIP_CALL( SCIPstartProbing(scip) );

   /* x <= z <= y */
   SCIP_CALL( addRowProbing(scip, x, z, 1.0, -1.0, -SCIPinfinity(scip), 0.0) );
   SCIP_CALL( addRowProbing(scip, z, y, 1.0, -1.0, -SCIPinfinity(scip), 0.0) );

   SCIP_CALL( SCIPsolveProbingLP(scip, -1, &lperror, NULL) );
   assert(!lperror);

   SCIP_CALL( solveBilinearLP(scip, x, y, -10, 5, 10, -5, &xcoef, &ycoef, &constant, -1, NULL) );
   cr_expect(SCIPisEQ(scip, xcoef, 1.0));
   cr_expect(SCIPisEQ(scip, ycoef, 1.0));
   cr_expect(SCIPisEQ(scip, constant, 0.0));

   SCIP_CALL( SCIPendProbing(scip) );
}

Test(projection, zerobound, .fini = teardown,
   .description = "a column with a zero lower bound and an infinite upper bound"
   )
{
   SCIP_Bool infeasible;
   SCIP_Real xcoef;
   SCIP_Real ycoef;
   SCIP_Real constant;
   SCIP_Bool lperror;
   SCIP_ROW* row;

   createProblem(-10.0, 10.0, -5.0, 5.0, 0.0, SCIP_DEFAULT_INFINITY);

   SCIP_CALL( SCIPconstructLP(scip, &infeasible) );
   assert(!infeasible);

   SCIP_CALL( SCIPstartProbing(scip) );

   /* x - y + z <= 1 */
   SCIP_CALL( SCIPcreateEmptyRowUnspec(scip, &row, "row", -SCIPinfinity(scip), 1.0, FALSE, FALSE, TRUE) );
   SCIP_CALL( SCIPaddVarToRow(scip, row, x, 1.0) );
   SCIP_CALL( SCIPaddVarToRow(scip, row, y, -1.0) );
   SCIP_CALL( SCIPaddVarToRow(scip, row, z, 1.0) );
   SCIP_CALL( SCIPaddRowProbing(scip, row) );
   SCIP_CALL( SCIPreleaseRow(scip, &row) );

   SCIP_CALL( SCIPsolveProbingLP(scip, -1, &lperror, NULL) );
   assert(!lperror);

   SCIP_CALL( solveBilinearLP(scip, x, y, -10, 5, 10, -5, &xcoef, &ycoef, &constant, -1, NULL) );
   cr_expect(SCIPisEQ(scip, xcoef, 1.0));
   cr_expect(SCIPisEQ(scip, ycoef, 1.0));
   cr_expect(SCIPisEQ(scip, constant, 1.0));

   SCIP_CALL( SCIPendProbing(scip) );
}

Test(projection, nonoptimal, .init = setup, .fini = teardown,
   .description = "no inequality if the auxiliary LP is infeasible or not solved to optimality"
   )
{
   SCIP_Bool infeasible;
   SCIP_Real xcoef;
   SCIP_Real ycoef;
   SCIP_Real constant;
   SCIP_Bool lperror;

   SCIP_CALL( SCIPconstructLP(scip, &infeasible) );
   assert(!infeasible);

   SCIP_CALL( SCIPstartProbing(scip) );

   /* x - y >= 6 does not intersect the line through (-10,-5) and (10,5) within the bounds */
   SCIP_CALL( addRowProbing(scip, x, y, 1.0, -1.0, 6.0, SCIPinfinity(scip)) );

   SCIP_CALL( SCIPsolveProbingLP(scip, -1, &lperror, NULL) );
   assert(!lperror);

   SCIP_CALL( solveBilinearLP(scip, x, y, -10, -5, 10, 5, &xcoef, &ycoef, &constant, -1, NULL) );
   cr_expect(xcoef == SCIP_INVALID);
   cr_expect(ycoef == SCIP_INVALID);
   cr_expect(constant == SCIP_INVALID);

   /* iteration limit of zero; the line through (-10,5) and (10,-5) intersects the LP */
   SCIP_CALL( solveBilinearLP(scip, x, y, 10, -5, -10, 5, &xcoef, &ycoef, &constant, 0, NULL) );
   cr_expect(xcoef == SCIP_INVALID);
   cr_expect(ycoef == SCIP_INVALID);
   cr_expect(constant == SCIP_INVALID);

   SCIP_CALL( SCIPendProbing(scip) );
}
