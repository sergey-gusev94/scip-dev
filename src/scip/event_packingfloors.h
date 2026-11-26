#ifndef SCIP_EVENT_PACKINGFLOORS_H
#define SCIP_EVENT_PACKINGFLOORS_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C"
{
#endif
   SCIP_EXPORT SCIP_RETCODE SCIPincludeEventhdlrPackingfloors(SCIP* scip);
   /** Whether this handler is the built-in packing-floors handler, identified by its event callback. */
   SCIP_EXPORT SCIP_Bool SCIPpackingfloorsIsBuiltin(SCIP_EVENTHDLR* eventhdlr);
   /** Whether the capture at transformation recognized a block and caught the node-focus event, the
    *  feature's only way to act. The answer ignores the current switch, which can be turned back on during
    *  the solve. Capture runs once, in EVENTINIT, before presolve, so FALSE holds until the transformed
    *  problem is freed. */
   SCIP_EXPORT SCIP_Bool SCIPpackingfloorsCaptured(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
