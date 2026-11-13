/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB).
 * Licensed under the Apache License, Version 2.0. */
#ifndef SCIP_SEPA_SHAREDSCALAR_H
#define SCIP_SEPA_SHAREDSCALAR_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C" {
#endif
/** Includes bounded root separation for shared square/cube expression graphs. */
SCIP_EXPORT SCIP_RETCODE SCIPincludeSepaSharedscalar(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
