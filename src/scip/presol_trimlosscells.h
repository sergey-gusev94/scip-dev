#ifndef SCIP_PRESOL_TRIMLOSSCELLS_H
#define SCIP_PRESOL_TRIMLOSSCELLS_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C"
{
#endif
   SCIP_EXPORT SCIP_RETCODE SCIPincludePresolTrimlosscells(SCIP *scip);
   SCIP_RETCODE SCIPexecuteTrimLossCellsPresolve(SCIP *scip);
   SCIP_RETCODE SCIPexecuteTrimLossCellsRoot(SCIP *scip);
   void SCIPresetTrimLossCells(SCIP *scip);
#ifdef __cplusplus
}
#endif
#endif
