#ifndef __SCIP_PRESOL_FINITELOG_H__
#define __SCIP_PRESOL_FINITELOG_H__
#include "scip/def.h"
#include "scip/type_retcode.h"
#include "scip/type_scip.h"
#ifdef __cplusplus
extern "C" {
#endif
/** Adds bounded finite-image formulations for logarithms of affine integer expressions. */
SCIP_EXPORT SCIP_RETCODE SCIPincludePresolFinitelog(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
