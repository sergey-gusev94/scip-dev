#ifndef SCIP_PRESOL_LOWDIM_H
#define SCIP_PRESOL_LOWDIM_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C" {
#endif
SCIP_EXPORT SCIP_RETCODE SCIPincludePresolLowdim(SCIP *scip);
/* Read-only diagnostic, valid after reading the original problem. */
SCIP_EXPORT SCIP_RETCODE SCIPprobeLowdim(SCIP *scip);
#ifdef __cplusplus
}
#endif
#endif
