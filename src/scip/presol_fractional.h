/* Copyright (c) 2026 Zuse Institute Berlin. Licensed under Apache-2.0. */
#ifndef SCIP_PRESOL_FRACTIONAL_H
#define SCIP_PRESOL_FRACTIONAL_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C"
{
#endif
   /** Include the opt-in common-denominator bound presolver and root publisher. */
   SCIP_EXPORT SCIP_RETCODE SCIPincludePresolFractional(SCIP *scip);
#ifdef __cplusplus
}
#endif
#endif
