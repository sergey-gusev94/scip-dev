/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */

/**@file presol_gridcounts.h
 * @brief exact reduction of complete ordered-grid assignment cliques
 */

#ifndef __SCIP_PRESOL_GRIDCOUNTS_H__
#define __SCIP_PRESOL_GRIDCOUNTS_H__

#include "scip/def.h"
#include "scip/type_scip.h"
#include "scip/type_retcode.h"

#ifdef __cplusplus
extern "C" {
#endif

SCIP_EXPORT
SCIP_RETCODE SCIPincludePresolGridcounts(SCIP* scip);

#ifdef __cplusplus
}
#endif
#endif
