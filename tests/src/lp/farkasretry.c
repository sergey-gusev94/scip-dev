/* Licensed under the Apache License, Version 2.0. */
/** @file farkasretry.c
 *  @brief Recovery after a rejected pair of opposing Farkas multipliers.
 */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/struct_scip.h"
#include "scip/struct_tree.h"
#include "include/scip_test.h"
#include "lpi/lpi.h"

enum SolveMode
{
   OPTIONAL_NODE,
   REPROCESSED_ROOT,
   FORCED_NODE,
   NONINITIAL_LP,
   FASTMIP_REPEAT,
   FASTMIP_INTERRUPTED,
   OBSOLETE_ROW
};

static enum SolveMode scenario;
static int nproofs;

/* Let the second solve return its real optimum so that SCIP can remove the obsolete row. */
static SCIP_Bool agingSolve(SCIP_LPI* lpi)
{
   int nrows;

   if( scenario != OBSOLETE_ROW || nproofs != 1 )
      return FALSE;
   SCIP_CALL( SCIPlpiGetNRows(lpi, &nrows) );
   return nrows == 3;
}

/* Report infeasibility on warm solves except when aging rows. A cold solve gets the real status. */
static SCIP_Bool injectRay(SCIP_LPI* lpi)
{
   int cold;
   SCIP_CALL( SCIPlpiGetIntpar(lpi, SCIP_LPPAR_FROMSCRATCH, &cold) );
   return !cold && !agingSolve(lpi);
}

static SCIP_RETCODE suppliedRay(SCIP_LPI* lpi, SCIP_Real* ray)
{
   if( !injectRay(lpi) )
      return SCIPlpiGetDualfarkas(lpi, ray);

   ++nproofs;
   if( scenario == OBSOLETE_ROW && nproofs == 1 )
      ray[2] = 0.0;
   ray[0] = (scenario == FASTMIP_INTERRUPTED && nproofs == 2) ? 2.0 : 1.0;
   ray[1] = -ray[0];
   return SCIP_OKAY;
}

#define SCIPlpiIsOptimal(lpi) (!injectRay(lpi) && SCIPlpiIsOptimal(lpi))
#define SCIPlpiIsPrimalInfeasible(lpi) (injectRay(lpi) || SCIPlpiIsPrimalInfeasible(lpi))
#define SCIPlpiHasDualRay(lpi) (injectRay(lpi) || SCIPlpiHasDualRay(lpi))
#define SCIPlpiGetDualfarkas suppliedRay
/* Aging requires a counted solve even if the LPI reuses the optimal basis without a pivot. */
#define SCIPlpiGetIterations(lpi, iters) (agingSolve(lpi) ? (*(iters) = 1, SCIP_OKAY) : SCIPlpiGetIterations(lpi, iters))
#include "scip/lp.c"
#undef SCIPlpiGetIterations
#undef SCIPlpiGetDualfarkas
#undef SCIPlpiHasDualRay
#undef SCIPlpiIsPrimalInfeasible
#undef SCIPlpiIsOptimal

/* min x, -1 <= x <= 1, x >= lhs, x <= 0. The ray proves 0 >= lhs up to a positive factor. */
static void checkRetry(SCIP_Real lhs, enum SolveMode mode, SCIP_LPSOLSTAT expected)
{
   int fastmip = (mode == FASTMIP_REPEAT || mode == FASTMIP_INTERRUPTED);
   SCIP_NODE focus = { 0 };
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
   SCIP_CALL( SCIPsetIntParam(scip, "lp/fastmip", fastmip) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &origvar, "x", -1.0, 1.0, 1.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, origvar) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, origvar, &var) );
   SCIP_CALL( SCIPvarColumn(var, SCIPblkmem(scip), scip->set, scip->stat, scip->transprob, scip->lp) );
   col = SCIPvarGetCol(var);
   SCIP_CALL( SCIPlpAddCol(scip->lp, scip->set, col, 0) );
   if( fastmip )
   {
      /* Exercise SCIP's FASTMIP retry even with an LPI that ignores the parameter.
       * Flush the column first since adding columns disables FASTMIP for that solve.
       */
      scip->lp->lpihasfastmip = TRUE;
      SCIP_CALL( SCIPlpFlush(scip->lp, SCIPblkmem(scip), scip->set, scip->transprob, scip->eventqueue) );
   }
   if( mode == OBSOLETE_ROW )
      SCIP_CALL( SCIPsetIntParam(scip, "lp/rowagelimit", 0) );
   for( i = 0; i < (mode == OBSOLETE_ROW ? 3 : 2); ++i )
   {
      SCIP_CALL( SCIProwCreate(&row, SCIPblkmem(scip), scip->set, scip->stat, i == 0 ? "lower" : "upper", 1,
            &col, &coef, i == 0 ? lhs : -SCIPinfinity(scip), i == 0 ? SCIPinfinity(scip) : 0.0,
            SCIP_ROWORIGINTYPE_UNSPEC, NULL, FALSE, FALSE, mode == OBSOLETE_ROW && i == 1) );
      SCIP_CALL( SCIPlpAddRow(scip->lp, SCIPblkmem(scip), scip->set, scip->eventqueue, scip->eventfilter, row, 0) );
      SCIP_CALL( SCIProwRelease(&row, SCIPblkmem(scip), scip->set, scip->lp) );
   }

   /* A reprocessed root and a child can have the same processed-node count. */
   scip->stat->nnodes = 2;
   focus.depth = mode == REPROCESSED_ROOT ? 0 : 1;
   scip->tree->focusnode = &focus;
   scenario = mode;
   nproofs = 0;
   SCIP_CALL( SCIPlpSolveAndEval(scip->lp, scip->set, scip->messagehdlr, SCIPblkmem(scip), scip->stat,
         scip->eventqueue, scip->eventfilter, scip->transprob, -1, mode != NONINITIAL_LP, TRUE, FALSE,
         mode == FORCED_NODE, &lperror) );
   scip->tree->focusnode = NULL;
   cr_expect_eq(scip->lp->nlpirows, 2);
   cr_expect_eq(nproofs, lhs > 0.0 ? 1 : 2 + fastmip);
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
   checkRetry(0.0, OPTIONAL_NODE, SCIP_LPSOLSTAT_NOTSOLVED);
}

Test(farkasretry, recovery)
{
   checkRetry(0.0, FORCED_NODE, SCIP_LPSOLSTAT_OPTIMAL);
   checkRetry(0.0, REPROCESSED_ROOT, SCIP_LPSOLSTAT_OPTIMAL);
   checkRetry(0.0, NONINITIAL_LP, SCIP_LPSOLSTAT_OPTIMAL);
   /* Same multipliers, but distinct sides. The ordinary retry should still solve this LP. */
   checkRetry(-0.5, OPTIONAL_NODE, SCIP_LPSOLSTAT_OPTIMAL);
}

Test(farkasretry, fastmip)
{
   checkRetry(0.0, FASTMIP_REPEAT, SCIP_LPSOLSTAT_NOTSOLVED);
   /* A non-unit ray between two unit pairs must break the repetition. */
   checkRetry(0.0, FASTMIP_INTERRUPTED, SCIP_LPSOLSTAT_OPTIMAL);
}

Test(farkasretry, obsolete_row)
{
   /* The duplicate upper row takes the index of the removed upper row between rays. */
   checkRetry(0.0, OBSOLETE_ROW, SCIP_LPSOLSTAT_OPTIMAL);
}

Test(farkasretry, genuine_contradiction)
{
   checkRetry(0.5, OPTIONAL_NODE, SCIP_LPSOLSTAT_INFEASIBLE);
}
