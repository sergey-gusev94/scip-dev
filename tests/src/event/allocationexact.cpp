/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */

/* Tests of the allocation exact search: the header-only search against exact enumeration and its limits, and the
 * SCIP plugin on small models built like the .nl reader builds squfl (a cost epigraph with carrier nlobjvar): it
 * closes at the enumerated optimum with the switch on, also with an objective offset, a fixed priced variable, a
 * reversed link and an opening-only row; it refuses when a stored solution lies below the optimum, when the model
 * leaves the class (also through an unchecked or modifiable row, an implied integral opening or too many openings),
 * and when the installed bound or its retransform, also through cancelling offsets, would lie more than 1e-9 from
 * the witness; it does nothing with the switch off. SCIPallocationExactCaptures() is true exactly when the model is in
 * the class, whatever the switch, and refuses a one-row model before it reads the expression. */

#include "scip/allocation_exact.hpp"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/event_allocationexact.h"
#include "scip/expr_pow.h"
#include "scip/expr_sum.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <chrono>
#include <cmath>
#include <cstdio>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using namespace allocationexact;

static void check(bool yes, const char* what)
{
   if( !yes )
      throw std::runtime_error(what);
}

/** Exact minimum of the master value over all nonempty covering opening vectors. */
static Q enumerate(const Instance& instance, const Master& master)
{
   const int F = int(master.fees.size()), J = int(master.demand2.size());
   bool have = false;
   Q best = 0;
   for( int mask = 1; mask < (1 << F); ++mask )
   {
      std::vector<int> opened;
      for( int i = 0; i < F; ++i )
         if( mask >> i & 1 )
            opened.push_back(i);
      bool covered = true;
      for( int j = 0; j < J && covered; ++j )
      {
         Q s = 0;
         for( int i : opened )
            s += master.w[j][i];
         covered = s > 0;
      }
      if( !covered )
         continue;
      const Q v = instance.value(opened);
      if( !have || v < best )
         best = v;
      have = true;
   }
   check(have, "no covering vector");
   return best;
}

/** Random masters, some with sparse arcs and negative fees: the bound never exceeds the enumerated optimum, the
 *  returned openings attain it within their price enclosure, and the enclosure is tight. */
static void searchMatchesEnumeration()
{
   std::mt19937 rng(20261125);
   for( int round = 0; round < 300; ++round )
   {
      const int F = 1 + int(rng() % 9), J = 1 + int(rng() % 12);
      Master master;
      master.w.assign(J, std::vector<Q>(F, Q(0)));
      for( int j = 0; j < J; ++j )
      {
         bool any = false;
         for( int i = 0; i < F; ++i )
            if( round % 3 != 0 || rng() % 2 == 0 )
            {
               master.w[j][i] = Q(1 + int(rng() % 997), 1 + int(rng() % 89));
               any = true;
            }
         if( !any )
            master.w[j][rng() % F] = Q(3, 7);
         master.demand2.push_back(Q(1 + int(rng() % 50), 1 + int(rng() % 5)));
      }
      for( int i = 0; i < F; ++i )
         master.fees.push_back(Q(int(rng() % 400) - (round % 5 == 0 ? 100 : 0), 1 + int(rng() % 3)));
      master.constant = Q(int(rng() % 100) - 50, 7);
      Instance instance(master);
      const Result result = instance.search([]() { return false; });
      const Q optimum = enumerate(instance, master);
      check(result.lower <= optimum, "bound above the optimum");
      check(result.upper >= instance.value(result.opened), "upper price below the value");
      // Fixed-point pricing has about 64 significant bits: the enclosure and the returned vector's excess over
      // the optimum are far below 2^-30.
      check(result.upper - result.lower <= Q(1, Z(1) << 30), "loose enclosure");
      check(instance.value(result.opened) - optimum <= Q(1, Z(1) << 30), "returned vector not optimal");
   }
}

/** A budget that stops at once refuses; a node cap that is too small refuses. */
static void budgetsRefuse()
{
   Master master;
   master.w = {{Q(1), Q(2), Q(3)}, {Q(2), Q(1), Q(5)}};
   master.demand2 = {Q(4), Q(9)};
   master.fees = {Q(1), Q(1), Q(1)};
   Instance instance(master);
   bool refused = false;
   try
   {
      instance.search([]() { return true; });
   }
   catch( const Refuse& )
   {
      refused = true;
   }
   check(refused, "stopped search not refused");
   refused = false;
   try
   {
      instance.search([]() { return false; }, 1);
   }
   catch( const Refuse& )
   {
      refused = true;
   }
   check(refused, "node cap not refused");
   refused = false;
   try
   {
      Master wide = master;
      wide.w[0][0] = Q(Z(1) << 210);
      Instance bad(wide);
   }
   catch( const Refuse& )
   {
      refused = true;
   }
   check(refused, "data range not refused");

   std::string reason;
   try
   {
      Master wide;
      wide.w = {std::vector<Q>(MAX_OPENINGS + 1, Q(1))};
      wide.demand2 = {Q(1)};
      wide.fees.assign(MAX_OPENINGS + 1, Q(1));
      Instance bad(wide);
   }
   catch( const Refuse& refusal )
   {
      reason = refusal.what();
   }
   check(reason == "opening count", "opening count not refused");

   // Zero fees: the greedy start closes nothing and the search visits fewer than 64 nodes, so only the poll
   // inside the greedy trials sees the deadline that expires after the first poll.
   reason.clear();
   try
   {
      Master free = master;
      free.fees = {Q(0), Q(0), Q(0)};
      Instance greedy(free);
      int calls = 0;
      greedy.search([&calls]() { return ++calls > 1; });
   }
   catch( const Refuse& refusal )
   {
      reason = refusal.what();
   }
   check(reason == "search budget", "deadline in the greedy start not refused");
}

/** Transformed offset 2^23 and original offset -2^23 cancel, and SCIP's binary64 retransform
 *  s (x + 2^23) - 2^23 rounds to multiples of 2^-29. With m = L = 2^-30 and a witness at W = U = 2^-29 in both
 *  units, L' = 0 and U' = W lie within 2^-30 < 1e-9 of m, but L' lies 2^-29 > 1e-9 from W: refused. The same
 *  offsets with m = L = U = W = 2^-29 are accepted. */
static void cancellingOffsets()
{
   const double half = std::ldexp(1.0, -30), one = std::ldexp(1.0, -29), offset = std::ldexp(1.0, 23);
   volatile double transoffset = offset, origoffset = -offset;
   auto retransform = [&](double x) { return 1.0 * (x + transoffset) + origoffset; };
   const Q epsilon(1e-9);
   check(retransform(half) == 0.0 && retransform(one) == one, "cancelling offsets: retransform");
   check(!publishedBoundsWithin(half, one, 1.0, retransform(half), retransform(one), one, Q(half), Q(one), epsilon),
      "cancelling offsets: endpoint far from the witness accepted");
   check(publishedBoundsWithin(one, one, 1.0, retransform(one), retransform(one), one, Q(one), Q(one), epsilon),
      "cancelling offsets: exact endpoints refused");

   // Offsets 2^24 and -2^24 round the retransform to multiples of 2^-28, so L = m = 2^-30 and U = v = 3 * 2^-31
   // both map to 0, and a witness priced at 0 agrees with them. The exact witness value v lies 1.4e-9 > 1e-9 above
   // the reported 0: refused.
   const double wide = std::ldexp(1.0, 24), upper = 3 * std::ldexp(1.0, -31);
   volatile double transwide = wide, origwide = -wide;
   auto retransformWide = [&](double x) { return 1.0 * (x + transwide) + origwide; };
   check(retransformWide(half) == 0.0 && retransformWide(upper) == 0.0, "cancelling offsets 2^24: retransform");
   check(!publishedBoundsWithin(half, upper, 1.0, retransformWide(half), retransformWide(upper), 0.0, Q(half),
      Q(upper), epsilon), "cancelling offsets 2^24: endpoints far from the exact witness accepted");
}

/* ---------------------------------------------------------------------------------------------------------- */

static SCIP_DECL_MESSAGEINFO(recordInfo)
{
   auto* messages = reinterpret_cast<std::string*>(SCIPmessagehdlrGetData(messagehdlr));
   if( msg != nullptr && messages != nullptr )
      *messages += msg;
}

/* Data of a small facility model: fees, unit demands, square costs c[i][j]. */
static const double FEES[3] = {3.0, 2.5, 4.0};
static const double COSTS[3][4] = {{1.0, 4.0, 2.5, 6.0}, {5.0, 1.5, 3.0, 2.0}, {2.0, 2.0, 1.0, 1.25}};

/** Exact optimum of the small model by enumeration: sum f_i b_i + sum_j 1 / sum_{i open} 1 / c_ij. */
static Q smallOptimum()
{
   bool have = false;
   Q best = 0;
   for( int mask = 1; mask < 8; ++mask )
   {
      Q v = 0;
      for( int i = 0; i < 3; ++i )
         if( mask >> i & 1 )
            v += Q(FEES[i]);
      for( int j = 0; j < 4; ++j )
      {
         Q s = 0;
         for( int i = 0; i < 3; ++i )
            if( mask >> i & 1 )
               s += 1 / Q(COSTS[i][j]);
         v += 1 / s;
      }
      if( !have || v < best )
         best = v;
      have = true;
   }
   return best;
}

/** Changes to the small model. */
struct Variant
{
   bool extra = false;                      /**< a row with two flows: outside the class */
   bool offset = false;                     /**< objective offset 0.75 and an unused variable fixed at 2, price 1.5 */
   bool reversed = false;                   /**< one link stored as 2 y - 2 x >= 0, and the row y0 + y1 + y2 >= 1 */
   bool modifiable = false;                 /**< one link row modifiable */
   bool implied = false;                    /**< opening y0 continuous and implied integral */
};

/** Builds the small model as the .nl reader would, with the changes of a variant. */
static SCIP_RETCODE buildSmall(SCIP* scip, const Variant& variant, std::vector<SCIP_VAR*>& x,
   std::vector<SCIP_VAR*>& y, SCIP_VAR*& t)
{
   SCIP_CALL(SCIPcreateProbBasic(scip, "small-allocation"));
   y.assign(3, nullptr);
   x.assign(12, nullptr);
   for( int i = 0; i < 3; ++i )
   {
      const std::string name = "y" + std::to_string(i);
      if( variant.implied && i == 0 )
         SCIP_CALL(SCIPcreateVarImpl(scip, &y[i], name.c_str(), 0.0, 1.0, FEES[i], SCIP_VARTYPE_CONTINUOUS,
            SCIP_IMPLINTTYPE_WEAK, TRUE, FALSE, nullptr, nullptr, nullptr, nullptr, nullptr));
      else
         SCIP_CALL(SCIPcreateVarBasic(scip, &y[i], name.c_str(), 0.0, 1.0, FEES[i], SCIP_VARTYPE_BINARY));
      SCIP_CALL(SCIPaddVar(scip, y[i]));
      for( int j = 0; j < 4; ++j )
      {
         SCIP_VAR*& v = x[i * 4 + j];
         SCIP_CALL(SCIPcreateVarBasic(scip, &v, ("x" + std::to_string(i) + "_" + std::to_string(j)).c_str(), 0.0,
            SCIPinfinity(scip), 0.0, SCIP_VARTYPE_CONTINUOUS));
         SCIP_CALL(SCIPaddVar(scip, v));
      }
   }
   SCIP_CALL(SCIPcreateVarBasic(scip, &t, "nlobjvar", -SCIPinfinity(scip), SCIPinfinity(scip), 1.0,
      SCIP_VARTYPE_CONTINUOUS));
   SCIP_CALL(SCIPaddVar(scip, t));
   for( int j = 0; j < 4; ++j )
   {
      SCIP_VAR* vars[3] = {x[j], x[4 + j], x[8 + j]};
      double ones[3] = {1.0, 1.0, 1.0};
      SCIP_CONS* row;
      SCIP_CALL(SCIPcreateConsBasicLinear(scip, &row, ("demand" + std::to_string(j)).c_str(), 3, vars, ones, 1.0,
         1.0));
      SCIP_CALL(SCIPaddCons(scip, row));
      SCIP_CALL(SCIPreleaseCons(scip, &row));
   }
   for( int i = 0; i < 3; ++i )
      for( int j = 0; j < 4; ++j )
      {
         SCIP_VAR* vars[2] = {x[i * 4 + j], y[i]};
         SCIP_CONS* row;
         if( variant.reversed && i == 1 && j == 2 )
         {
            double vals[2] = {-2.0, 2.0};
            SCIP_CALL(SCIPcreateConsBasicLinear(scip, &row, "link", 2, vars, vals, 0.0, SCIPinfinity(scip)));
         }
         else
         {
            double vals[2] = {1.0, -1.0};
            SCIP_CALL(SCIPcreateConsBasicLinear(scip, &row, "link", 2, vars, vals, -SCIPinfinity(scip), 0.0));
         }
         if( variant.modifiable && i == 0 && j == 0 )
            SCIP_CALL(SCIPsetConsModifiable(scip, row, TRUE));
         SCIP_CALL(SCIPaddCons(scip, row));
         SCIP_CALL(SCIPreleaseCons(scip, &row));
      }
   std::vector<double> coefs(12), lin = {-1.0};
   for( int i = 0; i < 3; ++i )
      for( int j = 0; j < 4; ++j )
         coefs[i * 4 + j] = COSTS[i][j];
   SCIP_CONS* epigraph;
   SCIP_CALL(SCIPcreateConsBasicQuadraticNonlinear(scip, &epigraph, "objcons", 1, &t, lin.data(), 12, x.data(),
      x.data(), coefs.data(), -SCIPinfinity(scip), 0.0));
   SCIP_CALL(SCIPaddCons(scip, epigraph));
   SCIP_CALL(SCIPreleaseCons(scip, &epigraph));
   if( variant.reversed )
   {
      double ones[3] = {1.0, 1.0, 1.0};
      SCIP_CONS* row;
      SCIP_CALL(SCIPcreateConsBasicLinear(scip, &row, "some-open", 3, y.data(), ones, 1.0, SCIPinfinity(scip)));
      SCIP_CALL(SCIPaddCons(scip, row));
      SCIP_CALL(SCIPreleaseCons(scip, &row));
   }
   if( variant.offset )
   {
      SCIP_VAR* z;
      SCIP_CALL(SCIPcreateVarBasic(scip, &z, "fixed", 2.0, 2.0, 1.5, SCIP_VARTYPE_CONTINUOUS));
      SCIP_CALL(SCIPaddVar(scip, z));
      SCIP_CALL(SCIPreleaseVar(scip, &z));
      SCIP_CALL(SCIPaddOrigObjoffset(scip, 0.75));
   }
   if( variant.extra )
   {
      // A second use of two flows: outside the class.
      SCIP_VAR* vars[3] = {x[0], x[5], y[0]};
      double vals[3] = {1.0, 1.0, 1.0};
      SCIP_CONS* row;
      SCIP_CALL(SCIPcreateConsBasicLinear(scip, &row, "extra", 3, vars, vals, -SCIPinfinity(scip), 3.0));
      SCIP_CALL(SCIPaddCons(scip, row));
      SCIP_CALL(SCIPreleaseCons(scip, &row));
   }
   return SCIP_OKAY;
}

struct Outcome
{
   std::string output;
   SCIP_STATUS status = SCIP_STATUS_UNKNOWN;
   double primal = 0, dual = 0;
   SCIP_Longint nodes = 0;
   bool active = false;                     /**< SCIPallocationExactCaptures() before the solve */
};

/** Solves the small model. below adds, before the solve, a solution SCIP accepts within its tolerances whose
 *  objective lies below the optimum. */
/** Creates SCIP with default plugins, quiet, recording its messages in an outcome. */
static SCIP_RETCODE createScip(SCIP** scip, bool enabled, Outcome& outcome)
{
   SCIP_CALL(SCIPcreate(scip));
   SCIP_MESSAGEHDLR* handler = nullptr;
   SCIP_CALL(SCIPmessagehdlrCreate(&handler, FALSE, nullptr, FALSE, nullptr, nullptr, recordInfo, nullptr,
      reinterpret_cast<SCIP_MESSAGEHDLRDATA*>(&outcome.output)));
   SCIP_CALL(SCIPsetMessagehdlr(*scip, handler));
   SCIP_CALL(SCIPmessagehdlrRelease(&handler));
   SCIP_CALL(SCIPincludeDefaultPlugins(*scip));
   SCIP_CALL(SCIPsetIntParam(*scip, "display/verblevel", 0));
   SCIP_CALL(SCIPsetBoolParam(*scip, "constraints/allocationexact/enabled", enabled ? TRUE : FALSE));
   return SCIP_OKAY;
}

static void record(SCIP* scip, Outcome& outcome)
{
   outcome.status = SCIPgetStatus(scip);
   outcome.primal = SCIPgetPrimalbound(scip);
   outcome.dual = SCIPgetDualbound(scip);
   outcome.nodes = SCIPgetNTotalNodes(scip);
}

static SCIP_RETCODE solveSmall(bool enabled, const Variant& variant, bool below, Outcome& outcome)
{
   SCIP* scip = nullptr;
   SCIP_CALL(createScip(&scip, enabled, outcome));
   std::vector<SCIP_VAR*> x, y;
   SCIP_VAR* t = nullptr;
   SCIP_CALL(buildSmall(scip, variant, x, y, t));
   if( below )
   {
      // The optimal openings with flows scaled down by 1 - 1e-7: every demand row is short by 1e-7, within the
      // feasibility tolerance, and the square cost falls by about 2e-7 of itself, far more than 1e-9.
      SCIP_CALL(SCIPsolve(scip));
      SCIP_SOL* best = SCIPgetBestSol(scip);
      std::vector<double> values;
      for( SCIP_VAR* v : x )
         values.push_back(SCIPgetSolVal(scip, best, v));
      std::vector<double> open;
      for( SCIP_VAR* v : y )
         open.push_back(SCIPgetSolVal(scip, best, v));
      SCIP_CALL(SCIPfreeTransform(scip));
      outcome.output.clear();
      SCIP_SOL* sol;
      SCIP_CALL(SCIPcreateOrigSol(scip, &sol, nullptr));
      double cost = 0;
      for( int k = 0; k < 12; ++k )
      {
         const double v = values[k] * (1.0 - 1e-7);
         SCIP_CALL(SCIPsetSolVal(scip, sol, x[k], v));
         cost += COSTS[k / 4][k % 4] * v * v;
      }
      for( int i = 0; i < 3; ++i )
         SCIP_CALL(SCIPsetSolVal(scip, sol, y[i], open[i]));
      SCIP_CALL(SCIPsetSolVal(scip, sol, t, cost));
      SCIP_Bool stored = FALSE;
      SCIP_CALL(SCIPaddSolFree(scip, &sol, &stored));
      check(stored, "below-optimum solution not stored");
   }
   SCIP_CALL(SCIPtransformProb(scip));
   check(SCIPallocationExactIsBuiltin(SCIPfindEventhdlr(scip, "allocationexact")), "built-in handler");
   outcome.active = SCIPallocationExactCaptures(scip);
   SCIP_CALL(SCIPsolve(scip));
   record(scip, outcome);
   for( SCIP_VAR*& v : x )
      SCIP_CALL(SCIPreleaseVar(scip, &v));
   for( SCIP_VAR*& v : y )
      SCIP_CALL(SCIPreleaseVar(scip, &v));
   SCIP_CALL(SCIPreleaseVar(scip, &t));
   SCIP_CALL(SCIPfree(&scip));
   return SCIP_OKAY;
}

/** One opening, one customer: minimize t subject to t >= q x^2, x - y <= 0 and x = 1, y binary, with presolving
 *  and heuristics off. unchecked gives the row x = 1 every flag off, as an LP-format user cut has: SCIP's check
 *  of a solution then skips it, and the point x = y = t = 0 is feasible. */
static SCIP_RETCODE solveTiny(bool enabled, double q, bool unchecked, double epsilon, Outcome& outcome)
{
   SCIP* scip = nullptr;
   SCIP_CALL(createScip(&scip, enabled, outcome));
   SCIP_CALL(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL(SCIPsetRealParam(scip, "numerics/epsilon", epsilon));
   SCIP_CALL(SCIPcreateProbBasic(scip, "tiny-allocation"));
   SCIP_VAR *x, *y, *t;
   SCIP_CALL(SCIPcreateVarBasic(scip, &x, "x", 0.0, SCIPinfinity(scip), 0.0, SCIP_VARTYPE_CONTINUOUS));
   SCIP_CALL(SCIPcreateVarBasic(scip, &y, "y", 0.0, 1.0, 0.0, SCIP_VARTYPE_BINARY));
   SCIP_CALL(SCIPcreateVarBasic(scip, &t, "nlobjvar", -SCIPinfinity(scip), SCIPinfinity(scip), 1.0,
      SCIP_VARTYPE_CONTINUOUS));
   for( SCIP_VAR* v : {x, y, t} )
      SCIP_CALL(SCIPaddVar(scip, v));
   SCIP_CONS* row;
   double one = 1.0, lin = -1.0;
   SCIP_CALL(SCIPcreateConsLinear(scip, &row, "demand", 1, &x, &one, 1.0, 1.0, !unchecked, !unchecked, !unchecked,
      !unchecked, !unchecked, FALSE, FALSE, FALSE, FALSE, FALSE));
   SCIP_CALL(SCIPaddCons(scip, row));
   SCIP_CALL(SCIPreleaseCons(scip, &row));
   SCIP_VAR* link[2] = {x, y};
   double vals[2] = {1.0, -1.0};
   SCIP_CALL(SCIPcreateConsBasicLinear(scip, &row, "link", 2, link, vals, -SCIPinfinity(scip), 0.0));
   SCIP_CALL(SCIPaddCons(scip, row));
   SCIP_CALL(SCIPreleaseCons(scip, &row));
   SCIP_CALL(SCIPcreateConsBasicQuadraticNonlinear(scip, &row, "objcons", 1, &t, &lin, 1, &x, &x, &q,
      -SCIPinfinity(scip), 0.0));
   SCIP_CALL(SCIPaddCons(scip, row));
   SCIP_CALL(SCIPreleaseCons(scip, &row));
   for( SCIP_VAR* v : {x, y, t} )
      SCIP_CALL(SCIPreleaseVar(scip, &v));
   SCIP_CALL(SCIPsolve(scip));
   record(scip, outcome);
   SCIP_CALL(SCIPfree(&scip));
   return SCIP_OKAY;
}

/** MAX_OPENINGS + 1 openings serve one customer; the last link x - y / 2 <= 0 cannot carry the demand 1, which
 *  the capture finds after it has collected the openings. The solve stops after the root. */
static SCIP_RETCODE solveWide(Outcome& outcome)
{
   SCIP* scip = nullptr;
   SCIP_CALL(createScip(&scip, true, outcome));
   SCIP_CALL(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL(SCIPsetLongintParam(scip, "limits/nodes", 1));
   SCIP_CALL(SCIPcreateProbBasic(scip, "wide-allocation"));
   const int F = MAX_OPENINGS + 1;
   std::vector<SCIP_VAR*> x(F), y(F);
   for( int i = 0; i < F; ++i )
   {
      SCIP_CALL(SCIPcreateVarBasic(scip, &y[i], ("y" + std::to_string(i)).c_str(), 0.0, 1.0, 1.0,
         SCIP_VARTYPE_BINARY));
      SCIP_CALL(SCIPcreateVarBasic(scip, &x[i], ("x" + std::to_string(i)).c_str(), 0.0, SCIPinfinity(scip), 0.0,
         SCIP_VARTYPE_CONTINUOUS));
      SCIP_CALL(SCIPaddVar(scip, y[i]));
      SCIP_CALL(SCIPaddVar(scip, x[i]));
   }
   SCIP_VAR* t;
   SCIP_CALL(SCIPcreateVarBasic(scip, &t, "nlobjvar", -SCIPinfinity(scip), SCIPinfinity(scip), 1.0,
      SCIP_VARTYPE_CONTINUOUS));
   SCIP_CALL(SCIPaddVar(scip, t));
   SCIP_CONS* row;
   std::vector<double> ones(F, 1.0);
   SCIP_CALL(SCIPcreateConsBasicLinear(scip, &row, "demand", F, x.data(), ones.data(), 1.0, 1.0));
   SCIP_CALL(SCIPaddCons(scip, row));
   SCIP_CALL(SCIPreleaseCons(scip, &row));
   for( int i = 0; i < F; ++i )
   {
      SCIP_VAR* link[2] = {x[i], y[i]};
      double vals[2] = {1.0, i == F - 1 ? -0.5 : -1.0};
      SCIP_CALL(SCIPcreateConsBasicLinear(scip, &row, "link", 2, link, vals, -SCIPinfinity(scip), 0.0));
      SCIP_CALL(SCIPaddCons(scip, row));
      SCIP_CALL(SCIPreleaseCons(scip, &row));
   }
   double lin = -1.0;
   SCIP_CALL(SCIPcreateConsBasicQuadraticNonlinear(scip, &row, "objcons", 1, &t, &lin, F, x.data(), x.data(),
      ones.data(), -SCIPinfinity(scip), 0.0));
   SCIP_CALL(SCIPaddCons(scip, row));
   SCIP_CALL(SCIPreleaseCons(scip, &row));
   for( int i = 0; i < F; ++i )
   {
      SCIP_CALL(SCIPreleaseVar(scip, &x[i]));
      SCIP_CALL(SCIPreleaseVar(scip, &y[i]));
   }
   SCIP_CALL(SCIPreleaseVar(scip, &t));
   SCIP_CALL(SCIPsolve(scip));
   record(scip, outcome);
   SCIP_CALL(SCIPfree(&scip));
   return SCIP_OKAY;
}

/** One row, t >= 3^(2^27), the constant written as 27 nested squares of 3, as reflection rescue's one-row models
 *  reach the predicate. Read exactly, the constant has about 2^27 * 1.585 bits, and squaring it level by level takes
 *  the parser about half a minute; the predicate must refuse on the row count before it reads the expression.
 *  Returns the seconds the predicate took. */
static SCIP_RETCODE oneRowPredicate(bool& active, double& seconds)
{
   Outcome outcome;
   SCIP* scip = nullptr;
   SCIP_CALL(createScip(&scip, true, outcome));
   SCIP_CALL(SCIPcreateProbBasic(scip, "one-row"));
   SCIP_VAR* t;
   SCIP_CALL(SCIPcreateVarBasic(scip, &t, "nlobjvar", -SCIPinfinity(scip), SCIPinfinity(scip), 1.0,
      SCIP_VARTYPE_CONTINUOUS));
   SCIP_CALL(SCIPaddVar(scip, t));
   for( int i = 0; i < 2; ++i )
   {
      SCIP_VAR* y;
      SCIP_CALL(SCIPcreateVarBasic(scip, &y, ("y" + std::to_string(i)).c_str(), 0.0, 1.0, 1.0,
         SCIP_VARTYPE_BINARY));
      SCIP_CALL(SCIPaddVar(scip, y));
      SCIP_CALL(SCIPreleaseVar(scip, &y));
   }
   SCIP_EXPR* constant;
   SCIP_CALL(SCIPcreateExprValue(scip, &constant, 3.0, nullptr, nullptr));
   for( int level = 0; level < 27; ++level )
   {
      SCIP_EXPR* square;
      SCIP_CALL(SCIPcreateExprPow(scip, &square, constant, 2.0, nullptr, nullptr));
      SCIP_CALL(SCIPreleaseExpr(scip, &constant));
      constant = square;
   }
   SCIP_EXPR* carrier;
   SCIP_CALL(SCIPcreateExprVar(scip, &carrier, t, nullptr, nullptr));
   SCIP_EXPR* children[2] = {carrier, constant};
   double coefs[2] = {-1.0, 1.0};
   SCIP_EXPR* root;
   SCIP_CALL(SCIPcreateExprSum(scip, &root, 2, children, coefs, 0.0, nullptr, nullptr));
   SCIP_CONS* row;
   SCIP_CALL(SCIPcreateConsBasicNonlinear(scip, &row, "objcons", root, -SCIPinfinity(scip), 0.0));
   SCIP_CALL(SCIPaddCons(scip, row));
   SCIP_CALL(SCIPreleaseCons(scip, &row));
   SCIP_CALL(SCIPreleaseExpr(scip, &root));
   SCIP_CALL(SCIPreleaseExpr(scip, &carrier));
   SCIP_CALL(SCIPreleaseExpr(scip, &constant));
   SCIP_CALL(SCIPreleaseVar(scip, &t));
   SCIP_CALL(SCIPtransformProb(scip));
   const auto start = std::chrono::steady_clock::now();
   active = SCIPallocationExactCaptures(scip);
   seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
   SCIP_CALL(SCIPfree(&scip));
   return SCIP_OKAY;
}

static bool contains(const std::string& text, const char* part)
{
   return text.find(part) != std::string::npos;
}

/** The solve closes after the root at the optimum. */
static void checkClosed(const Outcome& outcome, const Q& optimum, const char* what)
{
   const Q epsilon(1e-9);
   const std::string name(what);
   check(contains(outcome.output, "[feature] name=allocationexact applicable=1 acted=1"), (name + ": marker").c_str());
   check(contains(outcome.output, "closed=1 reason=none"), (name + ": not closed").c_str());
   check(outcome.status == SCIP_STATUS_OPTIMAL, (name + ": status").c_str());
   check(outcome.nodes == 1, (name + ": closed after the root").c_str());
   check(Q(outcome.primal) - optimum <= epsilon && optimum - Q(outcome.primal) <= epsilon,
      (name + ": objective").c_str());
   check(Q(outcome.dual) <= optimum && optimum - Q(outcome.dual) <= epsilon, (name + ": bound").c_str());
}

/** The model is outside the class for the given reason. */
static void checkOutside(const Outcome& outcome, const char* reason, const char* what)
{
   const std::string name(what);
   check(contains(outcome.output, "[feature] name=allocationexact applicable=0 acted=0"), (name + ": marker").c_str());
   check(contains(outcome.output, (std::string("reason=") + reason + "\n").c_str()), (name + ": reason").c_str());
}

/** The switch is on by default. */
static void defaultOn()
{
   SCIP* scip = nullptr;
   check(SCIPcreate(&scip) == SCIP_OKAY && SCIPincludeDefaultPlugins(scip) == SCIP_OKAY, "create SCIP");
   SCIP_Bool enabled = FALSE;
   check(SCIPgetBoolParam(scip, "constraints/allocationexact/enabled", &enabled) == SCIP_OKAY, "read the switch");
   check(enabled == TRUE, "switch off by default");
   check(SCIPfree(&scip) == SCIP_OKAY, "free SCIP");
}

static void nativeSolves()
{
   const Q optimum = smallOptimum();

   Outcome on;
   check(solveSmall(true, Variant(), false, on) == SCIP_OKAY, "solve with the switch on");
   checkClosed(on, optimum, "switch on");
   check(on.active, "switch on: not active");

   Outcome off;
   check(solveSmall(false, Variant(), false, off) == SCIP_OKAY, "solve with the switch off");
   check(!contains(off.output, "allocationexact"), "switch off: output");
   // The switch can be turned on after reflection rescue asks, so the answer must not depend on it.
   check(off.active, "switch off: capture not reported");

   Variant variant;
   variant.offset = true;
   Outcome offset;
   check(solveSmall(true, variant, false, offset) == SCIP_OKAY, "solve with an offset");
   checkClosed(offset, optimum + Q(1.5) * 2 + Q(0.75), "offset");

   variant = Variant();
   variant.reversed = true;
   Outcome reversed;
   check(solveSmall(true, variant, false, reversed) == SCIP_OKAY, "solve with a reversed link");
   checkClosed(reversed, optimum, "reversed link");

   variant = Variant();
   variant.extra = true;
   Outcome extra;
   check(solveSmall(true, variant, false, extra) == SCIP_OKAY, "solve outside the class");
   checkOutside(extra, "flow row", "outside");
   check(!extra.active, "outside: active");

   variant = Variant();
   variant.modifiable = true;
   Outcome modifiable;
   check(solveSmall(true, variant, false, modifiable) == SCIP_OKAY, "solve with a modifiable row");
   checkOutside(modifiable, "modifiable row", "modifiable row");
   check(!modifiable.active, "modifiable row: active");

   variant = Variant();
   variant.implied = true;
   Outcome implied;
   check(solveSmall(true, variant, false, implied) == SCIP_OKAY, "solve with an implied integral opening");
   checkOutside(implied, "opening type", "implied integral opening");

   // SCIP's check skips the unchecked row and accepts x = y = t = 0; the certificate must not assume the row.
   Outcome uncheckedOn, uncheckedOff;
   check(solveTiny(true, 1.0, true, 1e-9, uncheckedOn) == SCIP_OKAY, "solve with an unchecked row");
   check(solveTiny(false, 1.0, true, 1e-9, uncheckedOff) == SCIP_OKAY, "solve with an unchecked row, switch off");
   checkOutside(uncheckedOn, "unchecked row", "unchecked row");
   check(uncheckedOn.status == uncheckedOff.status && uncheckedOn.primal == uncheckedOff.primal
      && uncheckedOn.dual == uncheckedOff.dual, "unchecked row: result differs from the switch off");

   // q = 3 * 2^25: one ulp of the optimum is 2^-26, above 1e-9. With epsilon 1e-7 SCIP would close on a bound one
   // ulp below the witness; the shared guard requires the closure within 1e-9 and refuses.
   Outcome scaled;
   check(solveTiny(true, 100663296.0, false, 1e-7, scaled) == SCIP_OKAY, "solve with a scaled cost");
   check(contains(scaled.output, "closed=0 reason=optimum guard"), "scaled cost: not refused by the shared guard");
   check(scaled.status == SCIP_STATUS_OPTIMAL, "scaled cost: status");

   Outcome wide;
   check(solveWide(wide) == SCIP_OKAY, "solve with too many openings");
   checkOutside(wide, "opening count", "too many openings");

   bool oneRowActive = true;
   double oneRowSeconds = 0;
   check(oneRowPredicate(oneRowActive, oneRowSeconds) == SCIP_OKAY, "predicate on one row");
   check(!oneRowActive, "one row: active");
   check(oneRowSeconds < 1.0, "one row: the predicate read the expression");

   Outcome below;
   check(solveSmall(true, Variant(), true, below) == SCIP_OKAY, "solve with a stored point below the optimum");
   check(contains(below.output, "[feature] name=allocationexact applicable=1 acted=0"), "below: marker");
   check(contains(below.output, "reason=stored solution below the optimum"), "below: reason");
}

int main()
{
   try
   {
      searchMatchesEnumeration();
      budgetsRefuse();
      cancellingOffsets();
      defaultOn();
      nativeSolves();
   }
   catch( const std::exception& error )
   {
      std::fprintf(stderr, "allocation exact test failed: %s\n", error.what());
      return 1;
   }
   std::printf("allocation exact tests passed\n");
   return 0;
}
