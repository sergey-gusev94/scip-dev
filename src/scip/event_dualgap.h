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
/** Whether the feature can still change this solve: the switch is on and the capture at transformation
 *  registered its adoption hooks and its node-focus event. Capture runs once, in EVENTINIT, before presolve;
 *  a refused capture leaves the feature inert until the transformed problem is freed. */
SCIP_EXPORT SCIP_Bool SCIPdualGapActive(SCIP *scip);
#ifdef __cplusplus
}
#endif
#endif
