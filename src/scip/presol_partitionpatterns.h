/* Copyright (c) 2026. Licensed under the Apache License, Version 2.0. */
#ifndef SCIP_PRESOL_PARTITIONPATTERNS_H
#define SCIP_PRESOL_PARTITIONPATTERNS_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C" {
#endif
SCIP_EXPORT SCIP_RETCODE SCIPincludePresolPartitionpatterns(SCIP *scip);
/** Read-only structural gate for production affected-set scans (after transformation). */
SCIP_EXPORT SCIP_RETCODE SCIPpartitionpatternsScan(SCIP *scip, SCIP_Bool *applicable);
#ifdef __cplusplus
}
#endif
#endif
