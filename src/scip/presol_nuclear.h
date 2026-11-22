#ifndef SCIP_PRESOL_NUCLEAR_H
#define SCIP_PRESOL_NUCLEAR_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C"
{
#endif
   SCIP_EXPORT
   SCIP_RETCODE SCIPincludePresolNuclear(SCIP *scip);
   /* Internal PROBLEM-stage capture and synchronous post-transform arm. */
   SCIP_Bool SCIPnuclearEnabled(SCIP *scip);
   SCIP_RETCODE SCIPnuclearRecognize(SCIP *scip, SCIP_VAR **target, SCIP_Real *cap);
   SCIP_RETCODE SCIPnuclearArm(SCIP *scip, SCIP_VAR *orig, SCIP_Real cap, SCIP_Real paidfeastol);
#ifdef __cplusplus
}
#endif
#endif
