/* Read a model and time only the read-only feature probe; no ordinary solve. */
#include "scip/presol_lowdim.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
int main(int argc, char **argv) {
   if (argc != 2)
      return 2;
   SCIP *scip = nullptr;
   SCIP_CALL(SCIPcreate(&scip));
   SCIP_CALL(SCIPincludeDefaultPlugins(scip));
   SCIP_CALL(SCIPreadProb(scip, argv[1], nullptr));
   SCIP_CALL(SCIPprobeLowdim(scip));
   SCIP_CALL(SCIPfree(&scip));
   return 0;
}
