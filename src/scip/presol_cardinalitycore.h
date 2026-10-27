/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */
#ifndef SCIP_PRESOL_CARDINALITYCORE_H
#define SCIP_PRESOL_CARDINALITYCORE_H
#include "scip/def.h"
#include "scip/type_retcode.h"
#include "scip/type_scip.h"
#ifdef __cplusplus
extern "C" {
#endif
/** Includes bounded exact Boolean cardinality optimization, disabled by default. */
SCIP_EXPORT SCIP_RETCODE SCIPincludePresolCardinalitycore(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
