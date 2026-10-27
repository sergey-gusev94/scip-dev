/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0.
 */

/**@file presol_diagonal.h
 * @brief finite integer diagonal attainment for exchangeable objectives
 */

#ifndef __SCIP_PRESOL_DIAGONAL_H__
#define __SCIP_PRESOL_DIAGONAL_H__

#include "scip/scip.h"

#ifdef __cplusplus
extern "C" {
#endif

/** includes the optional diagonal attainment presolver */
SCIP_EXPORT
SCIP_RETCODE SCIPincludePresolDiagonal(SCIP* scip);

#ifdef __cplusplus
}
#endif

#endif
