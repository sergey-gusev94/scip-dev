/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#ifdef NDEBUG
#undef NDEBUG
#endif
#include "fixture.hpp"
#include "scip/optimum_publication.h"
#include "scip/booleanlevels_native.h"
#include "scip/presol_booleanlowreach.h"
#include <tuple>
static LevelFixture *fixture;
static bool injectCompetitor;
static SCIP_SOL *submittedWitness, *competingWitness;
template<class... A> static SCIP_RETCODE checkedSubmit(A... a)
{
   submittedWitness = *std::get<1>(std::make_tuple(a...));
   auto rc = SCIPtrySolFree(a...);
   assert(*std::get<sizeof...(A)-1>(std::make_tuple(a...)));
   if (!injectCompetitor) return rc;
   SCIP *scip = std::get<0>(std::make_tuple(a...));
   SCIP_SOL *sol = nullptr;
   CALL(SCIPcreateSol(scip, &sol, nullptr));
   for (int i = 0; i < SCIPgetNVars(scip); ++i)
   {
      SCIP_VAR *v = SCIPgetVars(scip)[i];
      double value = SCIPgetSolVal(scip, SCIPgetBestSol(scip), v);
      if (SCIPvarGetType(v) != SCIP_VARTYPE_CONTINUOUS) value = 1-value;
      CALL(SCIPsetSolVal(scip, sol, v, value));
   }
   SCIP_VAR *z = nullptr;
   CALL(SCIPgetTransformedVar(scip, fixture->z, &z));
   double delta = std::ldexp(1., -31);
   CALL(SCIPsetSolVal(scip, sol, z, fixture->maximize ? 7+delta : -7-delta));
   competingWitness = sol;
   SCIP_Bool stored = FALSE;
   CALL(SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
   assert(stored && SCIPgetBestSol(scip) == competingWitness);
   return rc;
}
// Rename the exported inclusion function so this test does not interpose on
// libscip. Register the actual legacy callback locally, with its own data.
SCIP_RETCODE testIncludeBooleanlowreach(SCIP* scip);
static SCIP_RETCODE unusedLevelRoute(SCIP*, SCIP_Bool*, SCIP_Bool*, int*, double, SCIP_Bool)
{
   std::abort(); // Only the legacy callback is registered in this test.
}
#define SCIPpresolveBooleanLevels unusedLevelRoute
#define SCIPincludePresolBooleanlowreach testIncludeBooleanlowreach
#define SCIPtrySolFree checkedSubmit
#include "../../src/scip/presol_booleanlowreach.cpp"
#undef SCIPtrySolFree
#undef SCIPpresolveBooleanLevels
#undef SCIPincludePresolBooleanlowreach
static void check(bool maximize, bool competitor, const char *refusal = nullptr)
{
   PresolData data{};
   data.enabled = TRUE;
   LevelFixture model(maximize, "", 0, 0, 8);
   fixture = &model;
   injectCompetitor = competitor;
   CALL(SCIPsetBoolParam(model.scip, "presolving/booleanlowreach/enabled", FALSE));
   SCIP_PRESOL *adapter = nullptr;
   CALL(SCIPincludePresolBasic(model.scip, &adapter, "testwindowadapter", "submission seam",
      100000001, 1, SCIP_PRESOLTIMING_FAST, presolExecLegacyBooleanlowreach,
      reinterpret_cast<SCIP_PRESOLDATA *>(&data)));
   submittedWitness = nullptr;
   if (refusal) CALL(SCIPsetBoolParam(model.scip, refusal, std::strcmp(refusal, "reoptimization/enable") == 0));
   model.run();
   if (refusal)
   {
      assert(!data.applicable && submittedWitness == nullptr && SCIPpresolGetNChgBds(adapter) == 0);
      return;
   }
   assert(data.applicable);
   if (competitor)
   {
      assert(SCIPgetBestSol(model.scip) == competingWitness);
      bool retained = false;
      for (int i = 0; i < SCIPgetNSols(model.scip); ++i)
         retained |= SCIPgetSols(model.scip)[i] == submittedWitness;
      assert(retained && SCIPgetSolTransObj(model.scip, submittedWitness) == -7);
      assert(SCIPoptimumIncumbentsCompatible(model.scip, -7));
      assert(!SCIPoptimumPublicationAllowed(model.scip, -7, submittedWitness, TRUE));
      assert(SCIPpresolGetNChgBds(adapter) == 0);
      assert(SCIPisInfinity(model.scip, -model.lower) && SCIPisInfinity(model.scip, model.upper));
      assert(SCIPgetStatus(model.scip) != SCIP_STATUS_OPTIMAL);
   }
   else
   {
      assert(SCIPgetBestSol(model.scip) == submittedWitness);
      assert(SCIPpresolGetNChgBds(adapter) == 1);
      assert(maximize ? model.upper == 7 : model.lower == -7);
   }
}
int main()
{
   for (bool maximize : {false, true})
   {
      check(maximize, false, "reoptimization/enable");
      check(maximize, false, "misc/allowweakdualreds");
      check(maximize, false);
      check(maximize, true);
   }
}
