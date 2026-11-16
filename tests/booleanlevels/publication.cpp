/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#ifdef NDEBUG
#undef NDEBUG
#endif
#include "scip/booleanlowreach_publication.h"
#include "scip/pub_presol.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <cassert>
#include <cmath>
#include <cstdio>
static SCIP_VAR *carrier;
static double observed;
#define CALL(x)                                                                                    \
   do                                                                                              \
   {                                                                                               \
      if ((x) != SCIP_OKAY)                                                                        \
         std::abort();                                                                             \
   } while (0)
static SCIP_DECL_PRESOLEXEC(observe)
{
   SCIP_VAR *v = nullptr;
   CALL(SCIPgetTransformedVar(scip, carrier, &v));
   observed = SCIPvarGetLbGlobal(v);
   *result = SCIP_DIDNOTFIND;
   CALL(SCIPinterruptSolve(scip));
   return SCIP_OKAY;
}
static void check(bool negative)
{
   SCIP *scip = nullptr;
   CALL(SCIPcreate(&scip));
   CALL(SCIPincludeDefaultPlugins(scip));
   assert(SCIPpresolGetPriority(SCIPfindPresol(scip, "booleanlowreach")) == 100000000);
   assert(SCIPpresolGetPriority(SCIPfindPresol(scip, "booleanlowreachlevels")) == 99999999);
   CALL(SCIPcreateProbBasic(scip, "publication"));
   SCIP_VAR *x = nullptr, *y = nullptr;
   CALL(SCIPcreateVarBasic(scip, &x, "x", 0, 1, 0, SCIP_VARTYPE_BINARY));
   CALL(SCIPaddVar(scip, x));
   CALL(SCIPcreateVarBasic(scip, &y, "y", 0, 1, 0, SCIP_VARTYPE_BINARY));
   CALL(SCIPaddVar(scip, y));
   CALL(SCIPcreateVarBasic(scip, &carrier, "z", -SCIPinfinity(scip), SCIPinfinity(scip), 1,
                           SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(scip, carrier));
   SCIP_CONS *row = nullptr;
   SCIP_Bool success = FALSE;
   CALL(SCIPparseCons(scip, &row,
                      "[nonlinear] <source>: <z> + 999*<x> - <y> + 2*<x>*<y> - 1000*<x>^2 >= 0;",
                      TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &success));
   assert(success);
   CALL(SCIPaddCons(scip, row));
   CALL(SCIPreleaseCons(scip, &row));
   SCIP_SOL *sol = nullptr;
   CALL(SCIPcreateOrigSol(scip, &sol, nullptr));
   double r = negative ? std::ldexp(1.0, -20) : 0;
   CALL(SCIPsetSolVal(scip, sol, x, r));
   CALL(SCIPsetSolVal(scip, sol, y, 0));
   CALL(SCIPsetSolVal(scip, sol, carrier, r + 1000 * r * r - 1000 * r));
   SCIP_Bool stored = FALSE;
   CALL(SCIPaddSolFree(scip, &sol, &stored));
   assert(stored);
   CALL(SCIPsetBoolParam(scip, "presolving/booleanlowreach/enabled", TRUE));
   CALL(SCIPsetBoolParam(scip, "presolving/booleanlowreach/levels", FALSE));
   CALL(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_PRESOL *inspector = nullptr;
   CALL(SCIPincludePresolBasic(scip, &inspector, "publicationcheck",
                               "stop immediately after the Boolean route", 99999998, 1,
                               SCIP_PRESOLTIMING_FAST, observe, nullptr));
   observed = 0;
   CALL(SCIPpresolve(scip));
   assert(SCIPisInfinity(scip, -observed));
   assert(!SCIPbooleanPublicationAllowed(scip, 0, FALSE));
   if (negative)
      assert(!SCIPbooleanIncumbentsCompatible(scip, 0));
   CALL(SCIPreleaseVar(scip, &x));
   CALL(SCIPreleaseVar(scip, &y));
   CALL(SCIPreleaseVar(scip, &carrier));
   CALL(SCIPfree(&scip));
}
int main()
{
   check(true);
   check(false);
   std::puts("legacy low incumbent and declined-witness publication guards passed");
}
