/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */
#ifndef SCIP_PRESOL_CONCAVECARDINALITY_H
#define SCIP_PRESOL_CONCAVECARDINALITY_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C" {
#endif
/** includes the default-off exact concave rank-one cardinality presolver */
SCIP_EXPORT SCIP_RETCODE SCIPincludePresolConcavecardinality(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
