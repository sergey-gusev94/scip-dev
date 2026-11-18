/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#ifndef SCIP_SEPA_FRUSTRATEDCYCLES_H
#define SCIP_SEPA_FRUSTRATEDCYCLES_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C" {
#endif
SCIP_EXPORT SCIP_RETCODE SCIPincludeSepaFrustratedcycles(SCIP* scip);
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
