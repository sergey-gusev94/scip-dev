#ifndef SCIP_EVENT_DUALGAP_H
#define SCIP_EVENT_DUALGAP_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C" {
#endif
SCIP_EXPORT SCIP_RETCODE SCIPincludeEventhdlrDualgap(SCIP *scip);
SCIP_RETCODE SCIPdualGapRoot(SCIP *scip, SCIP_Bool *changed);
/** Run the deferred search that the node-focus handler requested, outside any event dispatch, because it
 *  may store a solution. Called at the start of the node solve. */
SCIP_RETCODE SCIPdualGapFocus(SCIP *scip);
/** Run the production source gate after transformation, without a search. */
SCIP_EXPORT SCIP_RETCODE SCIPdualGapScan(SCIP *scip, SCIP_Bool *applicable);
/** Whether this handler is the built-in dual-gap handler, identified by its event callback. An application
 *  may include another handler named dualgap in a SCIP without the built-in one. */
SCIP_EXPORT SCIP_Bool SCIPdualGapIsBuiltin(SCIP_EVENTHDLR *eventhdlr);
/** Whether the capture at transformation registered its adoption hooks and its node-focus event, whatever the
 *  switch says now. Capture runs once, in EVENTINIT, before presolve, and only with the switch on. The capture is
 *  held until the transformed problem is freed, also while the switch is off, since the switch can be turned back
 *  on during the solve and the feature then acts on it. */
SCIP_EXPORT SCIP_Bool SCIPdualGapCaptured(SCIP *scip);
#ifdef __cplusplus
}
#endif
#endif
