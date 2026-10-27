/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */
#ifndef SCIP_PRESOL_RESOURCEBAND_H
#define SCIP_PRESOL_RESOURCEBAND_H
#include "scip/def.h"
#include "scip/type_scip.h"
#include "scip/type_retcode.h"
#ifdef __cplusplus
extern "C" {
#endif
/** includes bounded exact dense binary resource optimization (default off) */
SCIP_EXPORT SCIP_RETCODE SCIPincludePresolResourceband(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
