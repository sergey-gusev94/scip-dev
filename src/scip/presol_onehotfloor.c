/* Copyright (c) 2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */
#include "scip/presol_onehotfloor.h"
#include "scip/scip.h"

#define PRESOL_NAME "onehotfloor"
#define PRESOL_DESC "audited original-model assignment and DAG certificates"
#define PRESOL_PRIORITY 11000000
#define PRESOL_MAXROUNDS 1
#define PRESOL_TIMING SCIP_PRESOLTIMING_FAST
#define DEFAULT_ENABLED FALSE

struct SCIP_PresolData
{
   SCIP_Bool enabled;
   SCIP_Bool done;
};

extern SCIP_RETCODE SCIPtryConditionedOnehot(SCIP*, SCIP_Bool*, SCIP_Bool*, SCIP_Bool*);
extern SCIP_RETCODE SCIPincludeOnehotConditionedAudit(SCIP*);

static
SCIP_DECL_PRESOLFREE(presolFreeOnehotfloor)
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);

   SCIPfreeBlockMemory(scip, &data);
   SCIPpresolSetData(presol, NULL);
   return SCIP_OKAY;
}

static
SCIP_DECL_PRESOLINIT(presolInitOnehotfloor)
{
   SCIPpresolGetData(presol)->done = FALSE;
   return SCIP_OKAY;
}


static
SCIP_DECL_PRESOLEXEC(presolExecOnehotfloor)
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);
   *result = SCIP_DIDNOTRUN;
   if( !data->enabled || data->done )
      return SCIP_OKAY;
   data->done = TRUE;
   {
      SCIP_Bool solved = FALSE, admitted = FALSE, submitted = FALSE;
      SCIP_Real started = SCIPgetSolvingTime(scip);
      *result = SCIP_DIDNOTFIND;
      SCIP_CALL( SCIPtryConditionedOnehot(scip, &solved, &admitted, &submitted) );
      if( solved ) *result = SCIP_CUTOFF;
      SCIPinfoMessage(scip, NULL, "[feature] name=onehotfloor applicable=%d acted=%d seconds=%.9f\n",
         (int)admitted, (int)submitted, MAX(0.0, SCIPgetSolvingTime(scip) - started));
   }
   return SCIP_OKAY;
}

/*
 * presolver specific interface methods
 */

SCIP_RETCODE SCIPincludePresolOnehotfloor(
   SCIP*                 scip
   )
{
   SCIP_PRESOLDATA* data;
   SCIP_PRESOL* presol;

   SCIP_CALL( SCIPallocBlockMemory(scip, &data) );
   SCIP_CALL( SCIPincludeOnehotConditionedAudit(scip) );
   data->enabled = DEFAULT_ENABLED;
   data->done = FALSE;

   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, PRESOL_NAME, PRESOL_DESC, PRESOL_PRIORITY, PRESOL_MAXROUNDS,
         PRESOL_TIMING, presolExecOnehotfloor, data) );
   SCIP_CALL( SCIPsetPresolFree(scip, presol, presolFreeOnehotfloor) );
   SCIP_CALL( SCIPsetPresolInit(scip, presol, presolInitOnehotfloor) );

   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/" PRESOL_NAME "/enabled",
         "enable audited original-model assignment and DAG certificates",
         &data->enabled, FALSE, DEFAULT_ENABLED, NULL, NULL) );

   return SCIP_OKAY;
}
