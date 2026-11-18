/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#ifdef NDEBUG
#undef NDEBUG
#endif
#include "scip/pub_presol.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <cassert>
#include <cstdlib>
#include <string>
#include <vector>
#define CALL(x)                                                                                    \
   do                                                                                              \
   {                                                                                               \
      if ((x) != SCIP_OKAY)                                                                        \
         std::abort();                                                                             \
   } while (0)
int main()
{
   SCIP *scip = nullptr;
   CALL(SCIPcreate(&scip));
   CALL(SCIPincludeDefaultPlugins(scip));
   CALL(SCIPcreateProbBasic(scip, "integer_boolean_source"));
   std::vector<SCIP_VAR *> vars(128);
   for (int i = 0; i < 128; ++i)
   {
      std::string name = "x" + std::to_string(i);
      // The NL reader creates general integers before assigning their bounds.
      CALL(SCIPcreateVarBasic(scip, &vars[i], name.c_str(), -SCIPinfinity(scip), SCIPinfinity(scip),
                              0, SCIP_VARTYPE_INTEGER));
      CALL(SCIPaddVar(scip, vars[i]));
      CALL(SCIPchgVarLb(scip, vars[i], 0));
      CALL(SCIPchgVarUb(scip, vars[i], 1));
      assert(SCIPvarGetType(vars[i]) == SCIP_VARTYPE_INTEGER);
   }
   SCIP_VAR *z = nullptr;
   CALL(SCIPcreateVarBasic(scip, &z, "z", -SCIPinfinity(scip), SCIPinfinity(scip), 1,
                           SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(scip, z));
   std::string text = "[nonlinear] <source>: <z>";
   for (int i = 0; i < 127; ++i)
   {
      std::string u = "<x" + std::to_string((37 * i) % 128) + ">";
      std::string v = "<x" + std::to_string((37 * (i + 1)) % 128) + ">";
      text += " + " + u + " + " + v + " - 2*" + u + "*" + v;
   }
   text += " >= 0;";
   SCIP_CONS *cons = nullptr;
   SCIP_Bool success = FALSE;
   CALL(SCIPparseCons(scip, &cons, text.c_str(), TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE,
                      FALSE, FALSE, &success));
   assert(success);
   CALL(SCIPaddCons(scip, cons));
   CALL(SCIPreleaseCons(scip, &cons));
   CALL(SCIPsetBoolParam(scip, "presolving/booleanlowreach/enabled", TRUE));
   CALL(SCIPsetBoolParam(scip, "presolving/booleanlowreach/levels", TRUE));
   CALL(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
   CALL(SCIPsolve(scip));
   assert(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "booleanlowreachlevels")) > 0);
   assert(SCIPgetStatus(scip) == SCIP_STATUS_OPTIMAL);
   assert(SCIPgetPrimalbound(scip) == -127 && SCIPgetDualbound(scip) == -127);
   assert(SCIPgetNNodes(scip) == 0);
   for (auto &v : vars)
      CALL(SCIPreleaseVar(scip, &v));
   CALL(SCIPreleaseVar(scip, &z));
   CALL(SCIPfree(&scip));
}
