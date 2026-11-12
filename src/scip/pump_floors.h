#ifndef SCIP_PUMP_FLOORS_H
#define SCIP_PUMP_FLOORS_H
#include "scip/type_scip.h"
#include "scip/def.h"
#include "scip/type_retcode.h"
#ifdef __cplusplus
extern "C" {
#endif
SCIP_RETCODE SCIPincludePumpFloors(SCIP* scip);
SCIP_RETCODE SCIPapplyPumpFloors(SCIP* scip);
SCIP_RETCODE SCIPfreePumpFloors(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
