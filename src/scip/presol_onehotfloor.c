/* Copyright (c) 2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */
#include "scip/presol_onehotfloor.h"
#include "scip/scip.h"

#define PRESOL_NAME "onehotfloor"
#define PRESOL_DESC "disabled unsafe one-hot span publisher"
#define PRESOL_PRIORITY 11000000
#define PRESOL_MAXROUNDS 1
#define PRESOL_TIMING SCIP_PRESOLTIMING_FAST
#define DEFAULT_ENABLED FALSE

struct SCIP_PresolData
{
   SCIP_Bool enabled;
   SCIP_Bool done;
};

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
   /* The former span publisher used merged coefficients for its error
    * allowance and ignored acceptance branches. Even explicit opt-in must
    * refuse until an audited replacement is available. */
   SCIPinfoMessage(scip, NULL, "[onehotfloor] unsafe_span_disabled=1\n");
   SCIPinfoMessage(scip, NULL, "[feature] name=onehotfloor applicable=0 acted=0 seconds=0\n");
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
   data->enabled = DEFAULT_ENABLED;
   data->done = FALSE;

   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, PRESOL_NAME, PRESOL_DESC, PRESOL_PRIORITY, PRESOL_MAXROUNDS,
         PRESOL_TIMING, presolExecOnehotfloor, data) );
   SCIP_CALL( SCIPsetPresolFree(scip, presol, presolFreeOnehotfloor) );
   SCIP_CALL( SCIPsetPresolInit(scip, presol, presolInitOnehotfloor) );

   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/" PRESOL_NAME "/enabled",
         "enable disabled unsafe one-hot span publisher",
         &data->enabled, FALSE, DEFAULT_ENABLED, NULL, NULL) );

   return SCIP_OKAY;
}
