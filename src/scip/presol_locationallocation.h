#ifndef SCIP_PRESOL_LOCATIONALLOCATION_H
#define SCIP_PRESOL_LOCATIONALLOCATION_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C"
{
#endif
   SCIP_EXPORT SCIP_RETCODE SCIPincludePresolLocationallocation (SCIP *scip);
   /* Called once after presolve, at root initialization; outputs stay unused on refusal. */
   SCIP_EXPORT SCIP_RETCODE SCIPgetLocationallocationRootCertificate (
       SCIP *scip, SCIP_Real *external, SCIP_Real *internal, SCIP_Bool *valid);
#ifdef __cplusplus
}
#endif
#endif
