/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

/**@file presol_booleanlowreach.h
 * @brief exact bounded-reach Boolean objective presolver
 */

#ifndef __SCIP_PRESOL_BOOLEANLOWREACH_H__
#define __SCIP_PRESOL_BOOLEANLOWREACH_H__

#include "scip/def.h"
#include "scip/type_retcode.h"
#include "scip/type_scip.h"

#ifdef __cplusplus
extern "C" {
#endif

/** includes the exact bounded-reach Boolean objective presolver (disabled by default) */
SCIP_EXPORT
SCIP_RETCODE SCIPincludePresolBooleanlowreach(SCIP* scip);

#ifdef __cplusplus
}
#endif
#endif
