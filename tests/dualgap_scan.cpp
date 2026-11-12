#include "scip/event_dualgap.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <cstdio>
int main(int argc, char **argv) {
   for (int k = 1; k < argc; ++k) {
      SCIP *scip = nullptr;
      SCIP_CALL_ABORT(SCIPcreate(&scip));
      SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "display/verblevel", 0));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", TRUE));
      SCIP_CALL_ABORT(SCIPreadProb(scip, argv[k], nullptr));
      SCIP_CALL_ABORT(SCIPtransformProb(scip));
      SCIP_Bool applicable = FALSE;
      SCIP_CALL_ABORT(SCIPdualGapScan(scip, &applicable));
      std::printf("[dualgap-scan] path=%s applicable=%d\n", argv[k], int(applicable));
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
}
