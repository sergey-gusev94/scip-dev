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
#ifdef __cplusplus
}
#endif
#endif
