/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#ifndef SCIP_SEPA_FRUSTRATEDCYCLES_H
#define SCIP_SEPA_FRUSTRATEDCYCLES_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C" {
#endif
SCIP_EXPORT SCIP_RETCODE SCIPincludeSepaFrustratedcycles(SCIP* scip);
/** Whether this handler is the built-in frustrated-cycles event handler, identified by its event callback. */
SCIP_EXPORT SCIP_Bool SCIPfrustratedcyclesIsBuiltin(SCIP_EVENTHDLR* eventhdlr);
/** Whether the switch is on now and the capture at transformation accepted the original model. Without an
 *  accepted model the separator, its node-focus event and its expression hook do nothing. Capture runs once,
 *  in SEPAINIT, before presolve. FALSE after a refused capture holds until the transformed problem is freed;
 *  FALSE because the switch is off holds only while it stays off. */
SCIP_EXPORT SCIP_Bool SCIPfrustratedcyclesActive(SCIP* scip);
/* Private provenance hook: never identifies a model by its name or degree. */
SCIP_RETCODE SCIPfrustratedcyclesRecordFactor(SCIP* scip, SCIP_VAR* auxiliary,
   SCIP_VAR* factor, SCIP_VAR** partners, SCIP_Real* coefficients, int n,
   SCIP_Real lower, SCIP_Real upper, SCIP_CONS** rows);
SCIP_RETCODE SCIPfrustratedcyclesInventory(SCIP* scip);
/* Private accepted-point pricing boundary for this certificate. */
SCIP_Bool SCIPfrustratedcyclesRefreshPrice(SCIP* scip, SCIP_SOL* sol);
SCIP_Bool SCIPfrustratedcyclesBasicPowers(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
