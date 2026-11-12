/** @file presol_mixfix.h
 *  @brief register original-space mixing certificates before presolving
 *  SPDX-License-Identifier: Apache-2.0
 */
#ifndef SCIP_PRESOL_MIXFIX_H
#define SCIP_PRESOL_MIXFIX_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C" {
#endif
SCIP_EXPORT SCIP_RETCODE SCIPincludePresolMixfix(SCIP *scip);
#ifdef __cplusplus
}
#endif
#endif
