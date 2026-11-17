/* Exclusive shared-service perspective separation. SPDX-License-Identifier: Apache-2.0 */
#ifndef SCIP_SEPA_SHAREDSERVICE_H
#define SCIP_SEPA_SHAREDSERVICE_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C" {
#endif
SCIP_EXPORT SCIP_RETCODE SCIPincludeSepaSharedservice(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
