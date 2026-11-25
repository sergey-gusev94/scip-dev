#ifndef SCIP_PRESOL_PEDIGREELIFT_H
#define SCIP_PRESOL_PEDIGREELIFT_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C" {
#endif
SCIP_EXPORT SCIP_RETCODE SCIPincludePresolPedigreelift(SCIP *scip);
SCIP_EXPORT SCIP_Bool SCIPpedigreeliftIsActive(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
