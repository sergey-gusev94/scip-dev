#ifndef SCIP_EVENT_DUALGAP_H
#define SCIP_EVENT_DUALGAP_H
#include "scip/scip.h"
#ifdef __cplusplus
extern "C" {
#endif
SCIP_EXPORT SCIP_RETCODE SCIPincludeEventhdlrDualgap(SCIP *scip);
SCIP_RETCODE SCIPdualGapRoot(SCIP *scip, SCIP_Bool *changed);
/** Run the production source gate after transformation, without a search. */
SCIP_EXPORT SCIP_RETCODE SCIPdualGapScan(SCIP *scip, SCIP_Bool *applicable);
#ifdef __cplusplus
}
#endif
#endif
