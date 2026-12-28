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
   assert(SCIPpresolGetPriority(inspector) > SCIPpresolGetPriority(SCIPfindPresol(scip, "binaryaliases")));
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
static void checkAliasFallback()
{
   enum Mode { Levels, SmallReach, BooleanOff, LevelsOff, DetectOnly, OutOfRange };
   for (auto mode : {Levels, SmallReach, BooleanOff, LevelsOff, DetectOnly, OutOfRange})
   {
      // Close the path's first three edges with a double-weight edge. It
      // dominates at x0, and alternating bits cut every edge.
      const bool small = mode == SmallReach;
      std::string extra = small ? " + 2*<x0> + 2*<x7> - 4*<x0>*<x7>"
                                : " + 2*<x0> + 2*<x111> - 4*<x0>*<x111>";
      // The denominator of binary64 0.1 scales the edge costs past the integer limit.
      if (mode == OutOfRange)
         extra += " + 0.1*<x0>";
      LevelFixture f(false, extra, 0, 0, small ? 8 : 128);
      if (mode == BooleanOff)
         CALL(SCIPsetBoolParam(f.scip, "presolving/booleanlowreach/enabled", FALSE));
      if (mode == LevelsOff)
         CALL(SCIPsetBoolParam(f.scip, "presolving/booleanlowreach/levels", FALSE));
      if (mode == DetectOnly)
         CALL(SCIPsetRealParam(f.scip, "presolving/booleanlowreach/levelseconds", 0));

      // Only these cases need to let the alias presolver run before stopping.
      SCIP_PRESOL *aliases = SCIPfindPresol(f.scip, "binaryaliases");
      SCIP_PRESOL *observer = nullptr;
      CALL(SCIPincludePresolBasic(f.scip, &observer, "aliasobserver", "inspect after binary aliases",
                                  99999989, 1, SCIP_PRESOLTIMING_FAST, LevelFixture::observe,
                                  reinterpret_cast<SCIP_PRESOLDATA *>(&f)));
      assert(SCIPpresolGetPriority(aliases) > SCIPpresolGetPriority(observer));
      CALL(SCIPpresolve(f.scip));
      assert(SCIPpresolGetNCalls(observer) == 1 && SCIPpresolGetNCalls(aliases) == 1);
      SCIP_PRESOL *window = SCIPfindPresol(f.scip, "booleanlowreach");
      SCIP_PRESOL *levels = SCIPfindPresol(f.scip, "booleanlowreachlevels");
      assert(SCIPpresolGetNCalls(window) == (mode != BooleanOff));
      assert(SCIPpresolGetNChgBds(window) == small);
      assert(SCIPpresolGetNCalls(levels) == (mode == Levels || mode == DetectOnly || mode == OutOfRange));
      assert(f.tightened() == (mode == Levels));
      if (mode == Levels || small)
      {
         assert(f.lower == (small ? -9 : -129));
         assert(SCIPpresolGetNAggrVars(aliases) == 0 && SCIPpresolGetNFixedVars(aliases) == 0);
      }
      else
         assert(SCIPisInfinity(f.scip, -f.lower) && SCIPpresolGetNAggrVars(aliases) > 0);
   }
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
   checkAliasFallback();
   {
      LevelFixture f(false, " + 0.25*<x0>");
      // Isolate the rational adapter from alias reductions.
      CALL(SCIPsetBoolParam(f.scip, "presolving/binaryaliases/enabled", FALSE));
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
