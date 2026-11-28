/* Frustrated cycles adds exactly its own separator and leaves the order of every other separator unchanged, with its
 * switch off and on, through a solve lifecycle that sorts the separators and changes their priorities.
 *
 * The baseline is the current default plugins with this separator's include replaced by a no-op, as in the dual-gap
 * and facility-Lagrangian registration tests, so separators that later features add appear in both. */
#include "scip/scip.h"
#include "scip/pub_sepa.h"
/* Not every plugin header declares C linkage itself. */
extern "C" {
#include "scip/scipdefplugins.h"
}
/* scipdefplugins.c includes this header itself; declare the routine before the macro below replaces it. */
#include "scip/sepa_frustratedcycles.h"
#include <cstdio>
#include <cstring>
#include <stdexcept>
#include <string>
#include <vector>

#define SCIPincludeDefaultPlugins baselinePlugins
#define SCIPincludeSepaFrustratedcycles(scip) SCIP_OKAY
/* The benchmark has CONOPT off; its unexported include routine is a no-op. */
#ifndef SCIP_WITH_CONOPT
#define SCIPincludeNlpSolverConopt(scip) SCIP_OKAY
#endif
#include "scip/scipdefplugins.c"
#undef SCIPincludeDefaultPlugins
#undef SCIPincludeSepaFrustratedcycles
#ifndef SCIP_WITH_CONOPT
#undef SCIPincludeNlpSolverConopt
#endif

static void call(SCIP_RETCODE code)
{
   if( code != SCIP_OKAY )
      throw std::runtime_error("SCIP API error");
}

static void require(bool yes, const std::string& what)
{
   if( !yes )
      throw std::runtime_error(what);
}

/* the separators other than frustrated cycles, in SCIP's current order, with their priorities */
static std::string order(SCIP* scip)
{
   std::string line;
   SCIP_SEPA** sepas = SCIPgetSepas(scip);
   for( int i = 0; i < SCIPgetNSepas(scip); ++i )
      if( std::strcmp(SCIPsepaGetName(sepas[i]), "frustratedcycles") != 0 )
         line += std::string(" ") + SCIPsepaGetName(sepas[i]) + ":" + std::to_string(SCIPsepaGetPriority(sepas[i]));
   return line;
}

static void solve(SCIP* scip)
{
   SCIP_VAR* x = nullptr;
   call(SCIPcreateProbBasic(scip, "sort lifecycle"));
   call(SCIPcreateVarBasic(scip, &x, "x", 0, 1, 1, SCIP_VARTYPE_BINARY));
   call(SCIPaddVar(scip, x));
   call(SCIPreleaseVar(scip, &x));
   call(SCIPsolve(scip));
}

/* the separator orders at ten points of a lifecycle; switch < 0 leaves frustrated cycles out */
static std::vector<std::string> lifecycle(int enabled)
{
   std::vector<std::string> orders;
   SCIP* scip = nullptr;
   call(SCIPcreate(&scip));
   call(enabled < 0 ? baselinePlugins(scip) : SCIPincludeDefaultPlugins(scip));
   SCIPsetMessagehdlrQuiet(scip, TRUE);
   if( enabled < 0 )
      require(SCIPfindSepa(scip, "frustratedcycles") == nullptr, "baseline includes frustrated cycles");
   else
   {
      require(SCIPfindSepa(scip, "frustratedcycles") != nullptr, "frustrated cycles is not a default separator");
      call(SCIPsetBoolParam(scip, "separating/frustratedcycles/enabled", enabled > 0));
   }
   orders.push_back(order(scip));
   orders.push_back(order(scip));
   solve(scip);
   call(SCIPprintStatistics(scip, nullptr));
   orders.push_back(order(scip));
   call(SCIPfreeTransform(scip));
   call(SCIPsolve(scip));
   orders.push_back(order(scip));
   call(SCIPfreeProb(scip));
   orders.push_back(order(scip));
   solve(scip);
   orders.push_back(order(scip));
   call(SCIPsetSepaPriority(scip, SCIPfindSepa(scip, "cgmip"), 123456));
   orders.push_back(order(scip));
   call(SCIPsetIntParam(scip, "separating/gomory/priority", 2000000));
   call(SCIPsetIntParam(scip, "separating/mixing/priority", -49));
   orders.push_back(order(scip));
   call(SCIPprintStatistics(scip, nullptr));
   orders.push_back(order(scip));
   call(SCIPfreeTransform(scip));
   call(SCIPsolve(scip));
   orders.push_back(order(scip));
   call(SCIPfree(&scip));
   return orders;
}

int main()
{
   try
   {
      SCIP *baseline = nullptr, *candidate = nullptr;
      call(SCIPcreate(&baseline));
      call(SCIPcreate(&candidate));
      call(baselinePlugins(baseline));
      call(SCIPincludeDefaultPlugins(candidate));
      require(SCIPgetNSepas(candidate) == SCIPgetNSepas(baseline) + 1, "frustrated cycles adds more than one separator");
      call(SCIPfree(&candidate));
      call(SCIPfree(&baseline));

      const std::vector<std::string> expected = lifecycle(-1);
      for( int enabled : {0, 1} )
      {
         const std::vector<std::string> actual = lifecycle(enabled);
         for( size_t i = 0; i < expected.size(); ++i )
            require(actual[i] == expected[i], "separator order at lifecycle point " + std::to_string(i)
               + (enabled ? " (switch on)" : " (switch off)") + "\nbaseline: " + expected[i] + "\ncandidate:" + actual[i]);
      }
      std::printf("%zu lifecycle orders match the baseline with frustrated cycles off and on\n", expected.size());
      return 0;
   }
   catch( const std::exception& error )
   {
      std::fprintf(stderr, "%s\n", error.what());
      return 1;
   }
}
