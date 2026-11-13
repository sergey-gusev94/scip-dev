/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#ifndef SCIP_PRESOL_FINITEFIBERS_H
#define SCIP_PRESOL_FINITEFIBERS_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C" {
#endif
/** Includes the optional exact finite-image and triangular-fiber presolver. */
SCIP_EXPORT SCIP_RETCODE SCIPincludePresolFinitefibers(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
