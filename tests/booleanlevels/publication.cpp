/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#ifdef NDEBUG
#undef NDEBUG
#endif
#include "scip/optimum_publication.h"
#include "scip/booleanlevels_native.h"
#include "scip/pub_presol.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <cassert>
#include <cmath>
#include <cstdio>
#include "fixture.hpp"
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
static void check(double r)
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
   assert(!SCIPoptimumPublicationAllowed(scip, 0, nullptr, FALSE));
   if (r != 0)
      assert(!SCIPoptimumIncumbentsCompatible(scip, 0));
   CALL(SCIPreleaseVar(scip, &x));
   CALL(SCIPreleaseVar(scip, &y));
   CALL(SCIPreleaseVar(scip, &carrier));
   CALL(SCIPfree(&scip));
}
int main()
{
   check(std::ldexp(1.0, -20));
   check(std::ldexp(1.0, -32)); // below epsilon but inside feastol
   check(0); // duplicate witness must be stored, conservatively refuses
   for (bool max : {false, true})
   {
      for (int sides : {0, 1, 2})
      {
         LevelFixture f(max, "", sides);
         f.run();
         assert(f.tightened());
         assert(max ? f.upper == 127 : f.lower == -127);
      }
      for (double delta : {0.0, 5e-7, 1e-3})
      {
         LevelFixture f(max, max ? " - 1000*<x0> + 1000*<x0>^2"
                                  : " + 1000*<x0> - 1000*<x0>^2");
         const double r = delta == 1e-3 ? std::ldexp(1.0, -20) : 0;
         const double improvement = r ? 999*r - 1000*r*r : delta;
         f.incumbent(max ? 127+improvement : -127-improvement, false, r);
         if (delta == 0) f.incumbent(max ? 127 : -127, true);
         f.run();
         assert(!f.tightened());
         assert(SCIPisInfinity(f.scip, -f.lower) && SCIPisInfinity(f.scip, f.upper));
      }
      LevelFixture offset(max, "", 0, 1);
      offset.run();
      assert(!offset.tightened());
      LevelFixture infinite(max, "", 3);
      infinite.run();
      assert(!infinite.tightened());
   }
   for (bool detectOnly : {false, true})
   {
      // Close the path's first three edges with a double-weight edge. It
      // dominates at x0, and alternating bits cut all 129 units of weight.
      LevelFixture f(false, " + 2*<x0> + 2*<x111> - 4*<x0>*<x111>");
      if (detectOnly)
         CALL(SCIPsetRealParam(f.scip, "presolving/booleanlowreach/levelseconds", 0));
      f.run();
      int aggregated = SCIPpresolGetNAggrVars(SCIPfindPresol(f.scip, "binaryaliases"));
      if (detectOnly)
         assert(!f.tightened() && aggregated > 0);
      else
         assert(f.tightened() && f.lower == -129 && aggregated == 0);
   }
   {
      LevelFixture f(false, " + 0.25*<x0>");
      f.run();
      assert(f.tightened() && f.lower == -127.25);
   }
   {
      LevelFixture f(false, " + 36028797018963968*<x0> - 4*<x0> + 2*<x0>"
                            " - 36028797018963968*<x0> + 3*<x0>");
      f.incumbent(-129, true); // exact optimum -128; native checker accepts -129
      f.run();
      assert(!f.tightened());
      assert(!SCIPoptimumIncumbentsCompatible(f.scip, -128));
   }
   {
      LevelFixture f;
      const double eps = std::ldexp(1.0, -30);
      CALL(SCIPsetRealParam(f.scip, "numerics/epsilon", eps));
      f.incumbent(-127-eps);
      f.run();
      assert(SCIPoptimumIncumbentsCompatible(f.scip, -127));
      assert(!SCIPoptimumIncumbentsCompatible(f.scip, std::nextafter(-127.0, INFINITY)));
      assert(scip_booleanlevels::witnessObjectiveCompatible(f.scip, 0, eps));
      assert(!scip_booleanlevels::witnessObjectiveCompatible(f.scip, 0, std::nextafter(eps, INFINITY)));
   }
   std::puts("legacy low incumbent and declined-witness publication guards passed");
}
