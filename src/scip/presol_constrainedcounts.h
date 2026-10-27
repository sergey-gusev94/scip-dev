/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */
#ifndef SCIP_PRESOL_CONSTRAINEDCOUNTS_H
#define SCIP_PRESOL_CONSTRAINEDCOUNTS_H

#include "scip/def.h"
#include "scip/type_retcode.h"
#include "scip/type_scip.h"

#ifdef __cplusplus
extern "C" {
#endif

/** includes the optional exact ordered assignment count presolver */
SCIP_EXPORT SCIP_RETCODE SCIPincludePresolConstrainedcounts(SCIP* scip);

#ifdef __cplusplus
}
#endif
#endif
