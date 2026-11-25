#ifndef SCIP_PUMP_FLOORS_H
#define SCIP_PUMP_FLOORS_H
#include "scip/type_scip.h"
#include "scip/def.h"
#include "scip/type_retcode.h"
#ifdef __cplusplus
extern "C"
{
#endif
   SCIP_RETCODE SCIPincludePumpFloors(SCIP *scip, void **data);
   SCIP_RETCODE SCIPapplyPumpFloors(SCIP *scip);
   /** certifies and adds the rows on the presolved model; called by SCIPsolve before the search starts */
   SCIP_RETCODE SCIPinstallPumpFloors(SCIP *scip);
   SCIP_RETCODE SCIPresetPumpFloors(SCIP *scip);
   SCIP_RETCODE SCIPrefreshPumpFloors(SCIP *scip);
   /** whether certified pump rows are in use; SCIP does not restart then */
   SCIP_Bool SCIPpumpFloorsActive(SCIP *scip);
   SCIP_RETCODE SCIPfreePumpFloors(SCIP *scip, void **data);
#ifdef __cplusplus
}
#endif
#endif
