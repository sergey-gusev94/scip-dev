/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */

/* Tests of the exact overload of the shared optimum guard (optimum_publication.h), which every feature with a
 * rational optimum uses. At the root of a tiny model, a test stores an original-space witness and asks the guard
 * whether it may carry the publication of an optimum m.
 *
 * - Closure within 1e-9: with numerics/epsilon = 1e-7, SCIP's cutoff test accepts a bound one ulp (2^-26) below a
 *   witness at 3 * 2^25. The guard must refuse an optimum just below the witness whose binary64 image lies there; at
 *   the default epsilon it refuses anyway, and an optimum equal to the witness is accepted at both.
 * - Reported value: SCIP reports its retransform of the upper bound. With two offsets and an objective near 2^25, the
 *   round trip through the transformed space can move that number more than 1e-9 away from the optimum, although
 *   the witness's own objectives match it in both units. This needs a best solution kept in original space, here
 *   with misc/transorigsols off; by default SCIP copies the witness into the transformed space, where its original
 *   objective is that retransform. The guard must refuse; without offsets it accepts.
 */

#include "scip/optimum_publication.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/struct_prob.h"
#include "scip/struct_scip.h"
#include "scip/struct_var.h"
#include <cmath>
#include <cstdio>
#include <stdexcept>

using scip_optimum::Rational;

static int checks = 0;
static void check(bool yes, const char* what)
{
   ++checks;
   if( !yes )
      throw std::runtime_error(what);
}

static void call(SCIP_RETCODE code)
{
   if( code != SCIP_OKAY )
      throw std::runtime_error("SCIP call failed");
}

struct Case
{
   double epsilon = 1e-9;
   double lower = 0;       // lower bound of the objective variable t, its value in the witness
   double origoffset = 0;  // original objective offset
   double transoffset = 0; // objective of a variable at 1 in the witness, moved into the transformed offset at the root
   bool transfer = true;   // misc/transorigsols: SCIP copies a stored original solution into the transformed space
   Rational minimum;       // the optimum offered to the guard, transformed units without offset
   // readings at the root
   bool ran = false, stored = false, allowed = false;
   double witnessorig = 0, upper = 0, reported = 0;
};

static SCIP_DECL_EVENTEXEC(atRoot)
{
   Case& c = *reinterpret_cast<Case*>(SCIPeventhdlrGetData(eventhdlr));
   (void)event, (void)eventdata;
   if( c.ran )
      return SCIP_OKAY;
   c.ran = true;
   SCIP_VAR* t = SCIPfindVar(scip, "t");
   SCIP_VAR* moved = SCIPfindVar(scip, "moved");
   SCIP_VAR* trans = nullptr;
   if( moved != nullptr )
   {
      /* What presolve does when it fixes this variable at 1 and removes it: its objective moves into the transformed
       * offset. */
      SCIP_CALL(SCIPgetTransformedVar(scip, moved, &trans));
      trans->obj = 0.0;
      scip->transprob->objoffset = c.transoffset;
   }
   SCIP_SOL* sol = nullptr;
   SCIP_CALL(SCIPcreateOrigSol(scip, &sol, nullptr));
   if( moved != nullptr )
      SCIP_CALL(SCIPsetSolVal(scip, sol, moved, 1.0));
   SCIP_CALL(SCIPsetSolVal(scip, sol, t, c.lower));
   SCIP_Bool stored = FALSE;
   SCIP_CALL(SCIPtrySol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
   SCIP_SOL* best = scip_optimum::bestWithValues(scip, sol);
   SCIP_CALL(SCIPfreeSol(scip, &sol));
   c.stored = stored && best != nullptr;
   if( c.stored )
   {
      c.allowed = scip_optimum::publicationAllowed(scip, c.minimum, best, TRUE);
      c.witnessorig = SCIPgetSolOrigObj(scip, best);
      c.upper = SCIPgetUpperbound(scip);
      c.reported = SCIPretransformObj(scip, c.upper);
   }
   return SCIPinterruptSolve(scip);
}

static SCIP_DECL_EVENTINIT(catchFocus)
{
   SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, nullptr));
   return SCIP_OKAY;
}

/* minimize t + transoffset * moved + origoffset with t >= lower and moved in [0, 1] */
static void run(Case& c)
{
   SCIP* scip = nullptr;
   call(SCIPcreate(&scip));
   call(SCIPincludeDefaultPlugins(scip));
   SCIPsetMessagehdlrQuiet(scip, TRUE);
   SCIP_EVENTHDLR* handler = nullptr;
   call(SCIPincludeEventhdlrBasic(scip, &handler, "guard", "asks the optimum guard at the root", atRoot,
      reinterpret_cast<SCIP_EVENTHDLRDATA*>(&c)));
   call(SCIPsetEventhdlrInit(scip, handler, catchFocus));
   call(SCIPsetRealParam(scip, "numerics/epsilon", c.epsilon));
   call(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
   call(SCIPsetBoolParam(scip, "misc/transorigsols", c.transfer));
   call(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
   call(SCIPcreateProbBasic(scip, "guard"));
   if( c.origoffset != 0 )
      call(SCIPaddOrigObjoffset(scip, c.origoffset));
   SCIP_VAR* t = nullptr;
   call(SCIPcreateVarBasic(scip, &t, "t", c.lower, c.lower + 1000, 1.0, SCIP_VARTYPE_CONTINUOUS));
   call(SCIPaddVar(scip, t));
   SCIP_VAR* moved = nullptr;
   if( c.transoffset != 0 )
   {
      call(SCIPcreateVarBasic(scip, &moved, "moved", 0, 1, c.transoffset, SCIP_VARTYPE_CONTINUOUS));
      call(SCIPaddVar(scip, moved));
   }
   call(SCIPsolve(scip));
   call(SCIPreleaseVar(scip, &t));
   if( moved != nullptr )
      call(SCIPreleaseVar(scip, &moved));
   call(SCIPfree(&scip));
   check(c.ran && c.stored, "witness stored at the root");
}

int main()
{
   try
   {
      // Closure within 1e-9.
      const double witness = 100663296.0; // 3 * 2^25; an ulp of it is 2^-26
      const Rational below = Rational(witness) - Rational(1, 1000000000000LL);
      for( double epsilon : {1e-9, 1e-7} )
      {
         Case equal, under;
         equal.epsilon = under.epsilon = epsilon;
         equal.lower = under.lower = witness;
         equal.minimum = Rational(witness);
         under.minimum = below;
         run(equal);
         run(under);
         check(equal.allowed, "optimum equal to the witness: refused");
         check(!under.allowed, "optimum one ulp above its binary64 image: accepted by an epsilon above 1e-9");
      }

      // Reported value. The witness objective is exact in both units, its transformed value is the upper bound, but
      // the retransform of the upper bound misses the optimum by about 3.5e-9.
      Case drift;
      drift.transfer = false;
      drift.origoffset = -0x1.17476c75339acp+21;
      drift.transoffset = -0x1.4b7094ee4a396p+10;
      drift.lower = 0x1.c9b900b796f97p+24;
      drift.minimum = Rational(drift.lower);
      run(drift);
      const Rational original = Rational(drift.lower) + Rational(drift.transoffset) + Rational(drift.origoffset);
      const Rational epsilon(1, 1000000000);
      check(drift.upper == drift.lower, "drift: upper bound is the witness's transformed value");
      check(abs(Rational(drift.witnessorig) - original) <= epsilon, "drift: witness original objective");
      check(abs(Rational(drift.reported) - original) > epsilon, "drift: retransform within 1e-9 (no drift to test)");
      check(!drift.allowed, "drift: accepted although SCIP reports a value more than 1e-9 from the optimum");

      Case plain;
      plain.lower = drift.lower;
      plain.minimum = Rational(plain.lower);
      run(plain);
      check(plain.allowed, "no offsets: refused");

      std::printf("optimum publication guard checks passed: %d\n", checks);
      return 0;
   }
   catch( const std::exception& e )
   {
      std::fprintf(stderr, "%s\n", e.what());
      return 1;
   }
}
