/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */
#ifndef SCIP_PRESOL_REFLECTIONRESCUE_H
#define SCIP_PRESOL_REFLECTIONRESCUE_H
#include "scip/def.h"
#include "scip/type_retcode.h"
#include "scip/type_scip.h"
#ifdef __cplusplus
extern "C" {
#endif
SCIP_EXPORT SCIP_RETCODE SCIPincludePresolReflectionrescue(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
