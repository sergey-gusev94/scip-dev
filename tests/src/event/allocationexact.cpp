/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */

/* Tests of the allocation exact search: the header-only search against exact enumeration, and the SCIP plugin on
 * small models built like the .nl reader builds squfl (a cost epigraph with carrier nlobjvar): it closes at the
 * enumerated optimum with the switch on, refuses when a stored solution lies below the optimum or the model leaves
 * the class, and does nothing with the switch off. */

#include "scip/allocation_exact.hpp"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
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

/** Builds the small model as the .nl reader would; extra adds a row that takes it out of the class. */
static SCIP_RETCODE buildSmall(SCIP* scip, bool extra, std::vector<SCIP_VAR*>& x, std::vector<SCIP_VAR*>& y,
   SCIP_VAR*& t)
{
   SCIP_CALL(SCIPcreateProbBasic(scip, "small-allocation"));
   y.assign(3, nullptr);
   x.assign(12, nullptr);
   for( int i = 0; i < 3; ++i )
   {
      SCIP_CALL(SCIPcreateVarBasic(scip, &y[i], ("y" + std::to_string(i)).c_str(), 0.0, 1.0, FEES[i],
         SCIP_VARTYPE_BINARY));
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
         double vals[2] = {1.0, -1.0};
         SCIP_CONS* row;
         SCIP_CALL(SCIPcreateConsBasicLinear(scip, &row, "link", 2, vars, vals, -SCIPinfinity(scip), 0.0));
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
   if( extra )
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
};

/** Solves the small model. below adds, before the solve, a solution SCIP accepts within its tolerances whose
 *  objective lies below the optimum. */
static SCIP_RETCODE solveSmall(bool enabled, bool extra, bool below, Outcome& outcome)
{
   SCIP* scip = nullptr;
   SCIP_CALL(SCIPcreate(&scip));
   SCIP_MESSAGEHDLR* handler = nullptr;
   SCIP_CALL(SCIPmessagehdlrCreate(&handler, FALSE, nullptr, FALSE, nullptr, nullptr, recordInfo, nullptr,
      reinterpret_cast<SCIP_MESSAGEHDLRDATA*>(&outcome.output)));
   SCIP_CALL(SCIPsetMessagehdlr(scip, handler));
   SCIP_CALL(SCIPmessagehdlrRelease(&handler));
   SCIP_CALL(SCIPincludeDefaultPlugins(scip));
   SCIP_CALL(SCIPsetIntParam(scip, "display/verblevel", 0));
   SCIP_CALL(SCIPsetBoolParam(scip, "constraints/allocationexact/enabled", enabled ? TRUE : FALSE));
   std::vector<SCIP_VAR*> x, y;
   SCIP_VAR* t = nullptr;
   SCIP_CALL(buildSmall(scip, extra, x, y, t));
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
   SCIP_CALL(SCIPsolve(scip));
   outcome.status = SCIPgetStatus(scip);
   outcome.primal = SCIPgetPrimalbound(scip);
   outcome.dual = SCIPgetDualbound(scip);
   outcome.nodes = SCIPgetNTotalNodes(scip);
   for( SCIP_VAR*& v : x )
      SCIP_CALL(SCIPreleaseVar(scip, &v));
   for( SCIP_VAR*& v : y )
      SCIP_CALL(SCIPreleaseVar(scip, &v));
   SCIP_CALL(SCIPreleaseVar(scip, &t));
   SCIP_CALL(SCIPfree(&scip));
   return SCIP_OKAY;
}

static bool contains(const std::string& text, const char* part)
{
   return text.find(part) != std::string::npos;
}

static void nativeSolves()
{
   const Q optimum = smallOptimum();
   const double epsilon = 1e-9;

   Outcome on;
   check(solveSmall(true, false, false, on) == SCIP_OKAY, "solve with the switch on");
   check(contains(on.output, "[feature] name=allocationexact applicable=1 acted=1"), "switch on: marker");
   check(contains(on.output, "closed=1 reason=none"), "switch on: not closed");
   check(on.status == SCIP_STATUS_OPTIMAL, "switch on: status");
   check(on.nodes == 1, "switch on: closed after the root");
   check(Q(on.primal) - optimum <= Q(epsilon) && optimum - Q(on.primal) <= Q(epsilon), "switch on: objective");
   check(Q(on.dual) <= optimum && optimum - Q(on.dual) <= Q(epsilon), "switch on: bound");

   Outcome off;
   check(solveSmall(false, false, false, off) == SCIP_OKAY, "solve with the switch off");
   check(!contains(off.output, "allocationexact"), "switch off: output");

   Outcome extra;
   check(solveSmall(true, true, false, extra) == SCIP_OKAY, "solve outside the class");
   check(contains(extra.output, "[feature] name=allocationexact applicable=0 acted=0"), "outside: marker");
   check(contains(extra.output, "reason=flow row"), "outside: reason");

   Outcome below;
   check(solveSmall(true, false, true, below) == SCIP_OKAY, "solve with a stored point below the optimum");
   check(contains(below.output, "[feature] name=allocationexact applicable=1 acted=0"), "below: marker");
   check(contains(below.output, "reason=stored solution below the optimum"), "below: reason");
}

int main()
{
   try
   {
      searchMatchesEnumeration();
      budgetsRefuse();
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
