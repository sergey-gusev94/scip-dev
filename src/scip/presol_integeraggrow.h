/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#ifndef SCIP_PRESOL_INTEGERAGGROW_H
#define SCIP_PRESOL_INTEGERAGGROW_H
#include "scip/def.h"
#include "scip/type_retcode.h"
#include "scip/type_scip.h"
#ifdef __cplusplus
extern "C" {
#endif
/** Includes optional exact integer-aggregate quadratic row cuts. */
SCIP_EXPORT SCIP_RETCODE SCIPincludePresolIntegeraggrow(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
