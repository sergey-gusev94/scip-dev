/* Licensed under the Apache License, Version 2.0. */
/** @file farkasretry.c
 *  @brief Recovery after a rejected pair of opposing Farkas multipliers.
 */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/struct_scip.h"
#include "include/scip_test.h"
#include "lpi/lpi.h"

static int nproofs;

/* Report infeasibility on warm solves of the real LP. A cold solve gets the real status. */
static SCIP_Bool warm(SCIP_LPI* lpi)
{
   int cold;
   SCIP_CALL( SCIPlpiGetIntpar(lpi, SCIP_LPPAR_FROMSCRATCH, &cold) );
   return !cold;
}

static SCIP_RETCODE suppliedRay(SCIP_LPI* lpi, SCIP_Real* ray)
{
   if( !warm(lpi) )
      return SCIPlpiGetDualfarkas(lpi, ray);

   ++nproofs;
   ray[0] = 1.0;
   ray[1] = -1.0;
   return SCIP_OKAY;
}

#define SCIPlpiIsOptimal(lpi) (!warm(lpi) && SCIPlpiIsOptimal(lpi))
#define SCIPlpiIsPrimalInfeasible(lpi) (warm(lpi) || SCIPlpiIsPrimalInfeasible(lpi))
#define SCIPlpiHasDualRay(lpi) (warm(lpi) || SCIPlpiHasDualRay(lpi))
#define SCIPlpiGetDualfarkas suppliedRay
#include "scip/lp.c"
#undef SCIPlpiGetDualfarkas
#undef SCIPlpiHasDualRay
#undef SCIPlpiIsPrimalInfeasible
#undef SCIPlpiIsOptimal

/* min x, -1 <= x <= 1, x >= lhs, x <= 0. The ray proves exactly 0 >= lhs. */
static void checkRetry(SCIP_Real lhs, SCIP_Bool forced, int node, SCIP_LPSOLSTAT expected)
{
   SCIP* scip;
   SCIP_VAR* origvar;
   SCIP_VAR* var;
   SCIP_COL* col;
   SCIP_ROW* row;
   SCIP_Real coef = 1.0;
   SCIP_Bool lperror;
   int i;

   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "farkas_retry") );
   SCIP_CALL( SCIPsetBoolParam(scip, "lp/checkfarkas", TRUE) );
   SCIP_CALL( SCIPsetIntParam(scip, "lp/threads", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "lp/fastmip", 0) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &origvar, "x", -1.0, 1.0, 1.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, origvar) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, origvar, &var) );
   SCIP_CALL( SCIPvarColumn(var, SCIPblkmem(scip), scip->set, scip->stat, scip->transprob, scip->lp) );
   col = SCIPvarGetCol(var);
   SCIP_CALL( SCIPlpAddCol(scip->lp, scip->set, col, 0) );
   for( i = 0; i < 2; ++i )
   {
      SCIP_CALL( SCIProwCreate(&row, SCIPblkmem(scip), scip->set, scip->stat, i == 0 ? "lower" : "upper", 1,
            &col, &coef, i == 0 ? lhs : -SCIPinfinity(scip), i == 0 ? SCIPinfinity(scip) : 0.0,
            SCIP_ROWORIGINTYPE_UNSPEC, NULL, FALSE, FALSE, FALSE) );
      SCIP_CALL( SCIPlpAddRow(scip->lp, SCIPblkmem(scip), scip->set, scip->eventqueue, scip->eventfilter, row, 0) );
      SCIP_CALL( SCIProwRelease(&row, SCIPblkmem(scip), scip->set, scip->lp) );
   }

   /* The fixture bypasses the tree and sets the node number used by LP recovery. */
   scip->stat->nnodes = node;
   nproofs = 0;
   SCIP_CALL( SCIPlpSolveAndEval(scip->lp, scip->set, scip->messagehdlr, SCIPblkmem(scip), scip->stat,
         scip->eventqueue, scip->eventfilter, scip->transprob, -1, TRUE, TRUE, FALSE, forced, &lperror) );
   cr_expect_eq(nproofs, lhs > 0.0 ? 1 : 2);
   cr_expect_eq(lperror, expected == SCIP_LPSOLSTAT_NOTSOLVED);
   cr_expect_eq(SCIPlpGetSolstat(scip->lp), expected);
   if( expected == SCIP_LPSOLSTAT_OPTIMAL )
      cr_expect_eq(col->primsol, lhs);

   SCIP_CALL( SCIPlpClear(scip->lp, SCIPblkmem(scip), scip->set, scip->eventqueue, scip->eventfilter) );
   SCIP_CALL( SCIPreleaseVar(scip, &origvar) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

Test(farkasretry, optional_node)
{
   checkRetry(0.0, FALSE, 2, SCIP_LPSOLSTAT_NOTSOLVED);
}

Test(farkasretry, recovery)
{
   checkRetry(0.0, TRUE, 2, SCIP_LPSOLSTAT_OPTIMAL);
   checkRetry(0.0, FALSE, 1, SCIP_LPSOLSTAT_OPTIMAL);
   /* Same multipliers, but distinct sides. The ordinary retry should still solve this LP. */
   checkRetry(-0.5, FALSE, 2, SCIP_LPSOLSTAT_OPTIMAL);
}

Test(farkasretry, genuine_contradiction)
{
   checkRetry(0.5, FALSE, 2, SCIP_LPSOLSTAT_INFEASIBLE);
}
