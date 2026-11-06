#ifndef SCIP_PRESOL_LOGSPACE_H
#define SCIP_PRESOL_LOGSPACE_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C" {
#endif
SCIP_EXPORT SCIP_RETCODE SCIPincludePresolLogspace(SCIP* scip);
/* Complete only feature-owned auxiliary columns, never physical values. */
SCIP_RETCODE SCIPcompleteSolLogspace(SCIP* scip, SCIP_SOL* sol);
#ifdef __cplusplus
}
#endif
#endif
