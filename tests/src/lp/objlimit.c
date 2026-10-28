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

/**@file objlimit.c
 * @brief objective-limit reports must be supported by a checked dual bound
 */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/struct_scip.h"
#include "include/scip_test.h"
#include "lpi/lpi.h"

static SCIP_Bool inject;
static SCIP_Bool genuine;
static int nchecks;

/* Keep the actual LPI algorithms and matrix, but supply a claimed objective-limit result. */
static SCIP_Bool suppliedOptimal(SCIP_LPI* lpi)
{
   return inject ? FALSE : SCIPlpiIsOptimal(lpi);
}

static SCIP_Bool suppliedObjlimit(SCIP_LPI* lpi)
{
   return inject ? TRUE : SCIPlpiIsObjlimExc(lpi);
}

static SCIP_RETCODE suppliedObjval(SCIP_LPI* lpi, SCIP_Real* objval)
{
   if( !inject )
      return SCIPlpiGetObjval(lpi, objval);
   *objval = genuine ? 1.0 - 1e-8 : 1.0;
   return SCIP_OKAY;
}

static SCIP_RETCODE suppliedSolution(SCIP_LPI* lpi, SCIP_Real* objval, SCIP_Real* primsol,
   SCIP_Real* dualsol, SCIP_Real* activity, SCIP_Real* redcost)
{
   SCIP_Real objs[2];
   int ncols;
   int i;
   if( !inject )
      return SCIPlpiGetSol(lpi, objval, primsol, dualsol, activity, redcost);
   SCIP_CALL( SCIPlpiGetNCols(lpi, &ncols) );
   assert(ncols == 2);
   SCIP_CALL( SCIPlpiGetObj(lpi, 0, ncols - 1, objs) );
   if( objval != NULL )
      *objval = genuine ? 1.0 - 1e-8 : 1.0;
   for( i = 0; i < ncols; ++i )
   {
      if( primsol != NULL )
         primsol[i] = objs[i] == 1.0 ? (genuine ? 1.0 - 1e-8 : 1.0) : (genuine ? 1.0 : 0.0);
      if( redcost != NULL )
         redcost[i] = objs[i] == 1.0 ? 0.0 : -1e-8;
   }
   if( dualsol != NULL )
      dualsol[0] = 1.0;
   if( activity != NULL )
      activity[0] = 1.0;
   ++nchecks;
   return SCIP_OKAY;
}

#define SCIPlpiIsOptimal suppliedOptimal
#define SCIPlpiIsObjlimExc suppliedObjlimit
#define SCIPlpiGetObjval suppliedObjval
#define SCIPlpiGetSol suppliedSolution
#include "scip/lp.c"
#undef SCIPlpiGetSol
#undef SCIPlpiGetObjval
#undef SCIPlpiIsObjlimExc
#undef SCIPlpiIsOptimal

static void checkCutoff(SCIP_Bool valid)
{
   SCIP* scip;
   SCIP_VAR* vars[2];
   SCIP_CONS* cons;
   SCIP_Real coefs[2] = {1e-8, 1.0};
   SCIP_RETCODE retcode;

   inject = FALSE;
   genuine = valid;
   nchecks = 0;
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "objlimit_validation") );
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetSeparating(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetIntParam(scip, "propagating/maxrounds", 0) );
   SCIP_CALL( SCIPsetIntParam(scip, "propagating/maxroundsroot", 0) );
   SCIP_CALL( SCIPsetIntParam(scip, "lp/threads", 1) );
   SCIP_CALL( SCIPsetRealParam(scip, "limits/time", 2.0) );
   SCIP_CALL( SCIPsetObjlimit(scip, 0.5) );
   /* min z, 1e-8*x + z >= 1 has optimum zero for x <= 1e8, or 1-1e-8 for x <= 1.
    * The supplied dual multiplier is one, with reduced costs (-1e-8,0).
    * Its full bound therefore supports the cutoff only in the second case.
    */
   SCIP_CALL( SCIPcreateVarBasic(scip, &vars[0], "x", 0.0, valid ? 1.0 : 1e8, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &vars[1], "z", 0.0, 2.0, 1.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, vars[0]) );
   SCIP_CALL( SCIPaddVar(scip, vars[1]) );
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "row", 2, vars, coefs, 1.0, SCIPinfinity(scip)) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   inject = TRUE;
   retcode = SCIPsolve(scip);
   inject = FALSE;
   if( !valid )
      cr_expect_gt(nchecks, 0, "the LP objective-limit report was never checked");
   if( valid )
   {
      cr_expect_eq(retcode, SCIP_OKAY);
      cr_expect_eq(SCIPgetStatus(scip), SCIP_STATUS_INFEASIBLE);
   }
   else
   {
      /* A backend that keeps returning the unsupported claim must cause a numerical failure,
       * rather than a proof that no solution exists below the objective limit.
       */
      cr_expect_eq(retcode, SCIP_LPERROR);
      cr_expect_neq(SCIPgetStatus(scip), SCIP_STATUS_INFEASIBLE,
         "an unsupported objective-limit report discarded a feasible objective below the cutoff");
   }
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPreleaseVar(scip, &vars[1]) );
   SCIP_CALL( SCIPreleaseVar(scip, &vars[0]) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

Test(objlimit, unsupported_cutoff)
{
   checkCutoff(FALSE);
}

Test(objlimit, genuine_cutoff)
{
   checkCutoff(TRUE);
}
