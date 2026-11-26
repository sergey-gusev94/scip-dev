/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#include "scip/pub_presol.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <cstdio>
#include <string>
#define CALL(x)                                                                                    \
   do                                                                                              \
   {                                                                                               \
      if ((x) != SCIP_OKAY)                                                                        \
         return 2;                                                                                 \
   } while (0)
static SCIP_DECL_PRESOLEXEC(stopAfterGate)
{
   *result = SCIP_DIDNOTFIND;
   SCIP_CALL(SCIPinterruptSolve(scip));
   return SCIP_OKAY;
}
int main(int argc, char **argv)
{
   // Usage: booleanlevels_gate MODEL [largecap]
   if (argc < 2 || argc > 3 || (argc == 3 && std::string(argv[2]) != "largecap"))
      return 2;
   SCIP *scip = nullptr;
   CALL(SCIPcreate(&scip));
   CALL(SCIPincludeDefaultPlugins(scip));
   CALL(SCIPsetBoolParam(scip, "presolving/booleanlowreach/enabled", TRUE));
   CALL(SCIPsetBoolParam(scip, "presolving/booleanlowreach/levels", TRUE));
   CALL(SCIPsetRealParam(scip, "presolving/booleanlowreach/levelseconds", 0));
   CALL(SCIPsetBoolParam(scip, "presolving/booleanlowreach/largelevelcap", argc == 3));
   CALL(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
   CALL(SCIPsetRealParam(scip, "limits/time", 30));
   SCIP_PRESOL *stop = nullptr;
   CALL(SCIPincludePresolBasic(scip, &stop, "gateprobe", "stop after exact gates", 99999998, 1,
                               SCIP_PRESOLTIMING_FAST, stopAfterGate, nullptr));
   CALL(SCIPreadProb(scip, argv[1], nullptr));
   CALL(SCIPpresolve(scip));
   CALL(SCIPfree(&scip));
   return 0;
}
