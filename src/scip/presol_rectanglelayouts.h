/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#ifndef SCIP_PRESOL_RECTANGLELAYOUTS_H
#define SCIP_PRESOL_RECTANGLELAYOUTS_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C"
{
#endif
   SCIP_EXPORT SCIP_RETCODE SCIPincludePresolRectanglelayouts(SCIP *scip);
   /** Stores the pending witness and publishes the root bound. Called by the node solve at the root, outside
    *  any event dispatch, because storing a solution raises solution events on the global event filter. */
   SCIP_EXPORT SCIP_RETCODE SCIPexecuteRectanglelayoutsRoot(SCIP *scip);
#ifdef __cplusplus
}
#endif
#endif
