/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#ifndef SCIP_SEPA_FRUSTRATEDCYCLES_H
#define SCIP_SEPA_FRUSTRATEDCYCLES_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C" {
#endif
/** Includes the frustrated-cycles separator. Its switches separating/frustratedcycles/{enabled,bounds,cuts,outsidetree}
 *  are read when the problem is transformed; changing them afterwards takes effect at the next transform
 *  (SCIPfreeTransform()). Changing numerics tolerances on a retained transform after a floor was published is
 *  unsupported, since the floor's certificate assumed the old tolerances. */
SCIP_EXPORT SCIP_RETCODE SCIPincludeSepaFrustratedcycles(SCIP* scip);
/** Whether this handler is the built-in frustrated-cycles event handler, identified by its event callback. */
SCIP_EXPORT SCIP_Bool SCIPfrustratedcyclesIsBuiltin(SCIP_EVENTHDLR* eventhdlr);
/** Whether the capture at transformation accepted the original model. Without an accepted model the
 *  separator, its node-focus event and its expression hook do nothing. The answer ignores the switch, which is
 *  read at transformation. Capture runs once, in SEPAINIT, before presolve, so FALSE
 *  holds until the transformed problem is freed. */
SCIP_EXPORT SCIP_Bool SCIPfrustratedcyclesCaptured(SCIP* scip);
/* Private provenance hook: never identifies a model by its name or degree. */
SCIP_RETCODE SCIPfrustratedcyclesRecordFactor(SCIP* scip, SCIP_VAR* auxiliary,
   SCIP_VAR* factor, SCIP_VAR** partners, SCIP_Real* coefficients, int n,
   SCIP_Real lower, SCIP_Real upper, SCIP_CONS** rows);
SCIP_RETCODE SCIPfrustratedcyclesInventory(SCIP* scip);
/* Checkpoint of a waiting long packing at the start of each separation round, which SCIP calls outside event
 * processing whether or not this separator runs in the round. It returns nothing SCIP's separation uses: only a
 * published floor and the packing's time can affect the solve. */
SCIP_RETCODE SCIPfrustratedcyclesSeparationRound(SCIP* scip);
/* Private accepted-point pricing boundary for this certificate. */
SCIP_Bool SCIPfrustratedcyclesRefreshPrice(SCIP* scip, SCIP_SOL* sol);
SCIP_Bool SCIPfrustratedcyclesBasicPowers(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
