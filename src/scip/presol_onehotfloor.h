/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */

/**@file   presol_onehotfloor.h
 * @ingroup PRESOLVERS
 * @brief  exact integer floor on one-hot line-metric pair objectives
 */

#ifndef __SCIP_PRESOL_ONEHOTFLOOR_H__
#define __SCIP_PRESOL_ONEHOTFLOOR_H__

#include "scip/def.h"
#include "scip/type_retcode.h"
#include "scip/type_scip.h"

#ifdef __cplusplus
extern "C" {
#endif

/** creates the one-hot transport floor presolver and includes it in SCIP
 *
 * @ingroup PresolverIncludes
 */
SCIP_EXPORT
SCIP_RETCODE SCIPincludePresolOnehotfloor(
   SCIP*                 scip                /**< SCIP data structure */
   );

/** whether a paid grid bound is installed in the current tree; SCIP does not restart then, because a restart
 *  would carry the bound through SCIP's floating-point objective conversions */
SCIP_EXPORT
SCIP_Bool SCIPonehotGridBoundActive(
   SCIP*                 scip                /**< SCIP data structure */
   );

#ifdef __cplusplus
}
#endif

#endif
