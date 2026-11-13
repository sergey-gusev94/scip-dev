/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */
#ifndef __SCIP_PRESOL_POTTSELIMINATION_H__
#define __SCIP_PRESOL_POTTSELIMINATION_H__
#include "scip/def.h"
#include "scip/type_retcode.h"
#include "scip/type_scip.h"
#ifdef __cplusplus
extern "C" {
#endif
/** includes the disabled-by-default bounded signed categorical objective presolver */
SCIP_EXPORT SCIP_RETCODE SCIPincludePresolPottselimination(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
