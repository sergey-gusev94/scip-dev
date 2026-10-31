/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

#ifndef __SCIP_PRESOL_COUNTFRONTIER_H__
#define __SCIP_PRESOL_COUNTFRONTIER_H__

#include "scip/def.h"
#include "scip/type_retcode.h"
#include "scip/type_scip.h"

#ifdef __cplusplus
extern "C" {
#endif

/** includes the exact count-conditioned binary frontier presolver (disabled by default) */
SCIP_EXPORT
SCIP_RETCODE SCIPincludePresolCountfrontier(SCIP* scip);

#ifdef __cplusplus
}
#endif
#endif
