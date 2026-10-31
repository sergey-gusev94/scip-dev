/* Licensed under the Apache License, Version 2.0. */
#ifndef __SCIP_SEPA_SHAREDSCALAR_H__
#define __SCIP_SEPA_SHAREDSCALAR_H__
#include "scip/scip.h"
#ifdef __cplusplus
extern "C" {
#endif
/** Includes the default-OFF bounded original cubic graph separator. */
SCIP_EXPORT SCIP_RETCODE SCIPincludeSepaSharedscalar(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
