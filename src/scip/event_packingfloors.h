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
   /** Whether the switch is on now and the capture at transformation recognized a block and caught the
    *  node-focus event, the feature's only way to act. Capture runs once, in EVENTINIT, before presolve.
    *  FALSE after a refused capture holds until the transformed problem is freed; FALSE because the switch
    *  is off holds only while it stays off. */
   SCIP_EXPORT SCIP_Bool SCIPpackingfloorsActive(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
