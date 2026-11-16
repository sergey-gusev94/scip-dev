/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#ifdef NDEBUG
#undef NDEBUG
#endif
#include "fixture.hpp"
#include "scip/booleanlevels_internal.hpp"
#include "scip/booleanlevels_native.h"
#include "scip/booleanlowreach_publication.h"
#include "scip/pub_expr.h"
#include <tuple>
// Compile the actual adapter with test-local native call seams. No fault switch
// or alternate publication path is added to the solver. Counts pin the exact
// check before native checks, each native check before submission, and the two
// incumbent checks on either side of submission.
enum Fault { NONE, EXACT_POINT, NATIVE_CURRENT, NATIVE_ORIGINAL, POST_INCUMBENT };
static Fault fault;
static int currentChecks, originalChecks, submissions, changes;
static bool observedAdmission;
static LevelFixture *fixture;
namespace scip_booleanlevels
{
static Result checkedMinimize(const Problem &p, const std::function<bool()> &stop,
                              const Limits &limits, bool *admitted)
{
   auto r = minimize(p, stop, limits, admitted);
   if (fault == EXACT_POINT) r.point[0] ^= 1;
   return r;
}
}
template<class... A> static SCIP_RETCODE checkedCurrent(A... a)
{
   ++currentChecks;
   auto rc = SCIPcheckSol(a...);
   if (fault == NATIVE_CURRENT) *std::get<sizeof...(A)-1>(std::make_tuple(a...)) = FALSE;
   return rc;
}
template<class... A> static SCIP_RETCODE checkedOriginal(A... a)
{
   ++originalChecks;
   auto rc = SCIPcheckSolOrig(a...);
   // feasible is the third, rather than last, argument of SCIPcheckSolOrig.
   if (fault == NATIVE_ORIGINAL) *std::get<2>(std::make_tuple(a...)) = FALSE;
   return rc;
}
template<class... A> static SCIP_RETCODE checkedSubmit(A... a)
{
   ++submissions;
   auto rc = SCIPtrySolFree(a...);
   if (fault == POST_INCUMBENT)
   {
      SCIP *scip = std::get<0>(std::make_tuple(a...));
      SCIP_SOL *low = nullptr;
      CALL(SCIPcreateSol(scip, &low, nullptr));
      for (int i = 0; i < SCIPgetNVars(scip); ++i)
      {
         SCIP_VAR *v = SCIPgetVars(scip)[i];
         CALL(SCIPsetSolVal(scip, low, v, SCIPgetSolVal(scip, SCIPgetBestSol(scip), v)));
      }
      SCIP_VAR *z = nullptr;
      CALL(SCIPgetTransformedVar(scip, fixture->z, &z));
      CALL(SCIPsetSolVal(scip, low, z, -127-5e-7));
      SCIP_Bool stored = FALSE;
      CALL(SCIPtrySolFree(scip, &low, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
      assert(stored);
   }
   return rc;
}
#define minimize checkedMinimize
#define SCIPcheckSol checkedCurrent
#define SCIPcheckSolOrig checkedOriginal
#define SCIPtrySolFree checkedSubmit
#define SCIPpresolveBooleanLevels testedLevels
#include "../../src/scip/presol_booleanlevels.cpp"
#undef SCIPpresolveBooleanLevels
#undef SCIPtrySolFree
#undef SCIPcheckSolOrig
#undef SCIPcheckSol
#undef minimize
static SCIP_DECL_PRESOLEXEC(testAdapter)
{
   SCIP_Bool admitted = FALSE, acted = FALSE;
   CALL(testedLevels(scip, &admitted, &acted, &changes, 10));
   observedAdmission = admitted;
   *result = changes ? SCIP_SUCCESS : SCIP_DIDNOTFIND;
   return SCIP_OKAY;
}
static void check(Fault f, int low = 0)
{
   LevelFixture model;
   fixture = &model;
   fault = f;
   changes = currentChecks = originalChecks = submissions = 0;
   observedAdmission = false;
   // Keep the real level hook disabled; only the renamed copy runs. The
   // 128-variable source is outside the legacy window route's column cap.
   CALL(SCIPsetBoolParam(model.scip, "presolving/booleanlowreach/levels", FALSE));
   if (low) model.incumbent(low == 1 ? -127-5e-7 : -127);
   if (low == 2) model.incumbent(-127, true);
   SCIP_PRESOL *adapter = nullptr;
   CALL(SCIPincludePresolBasic(model.scip, &adapter, "testleveladapter", "fault-injected adapter",
                              99999999, 1, SCIP_PRESOLTIMING_FAST, testAdapter, nullptr));
   model.run();
   assert(observedAdmission);
   if (low == 1)
      assert(currentChecks == 0 && originalChecks == 0 && submissions == 0 && changes == 0);
   else if (f == EXACT_POINT)
      assert(currentChecks == 0 && originalChecks == 0 && submissions == 0 && changes == 0);
   else if (f == NATIVE_CURRENT)
      assert(currentChecks == 1 && originalChecks == 0 && submissions == 0 && changes == 0);
   else if (f == NATIVE_ORIGINAL)
      assert(currentChecks == 1 && originalChecks == 1 && submissions == 0 && changes == 0);
   else if (f == POST_INCUMBENT || low == 2)
      assert(currentChecks == 1 && originalChecks == 1 && submissions == 1 && changes == 0);
   else
      assert(currentChecks == 1 && originalChecks == 1 && submissions == 1 && changes == 1);
}
int main()
{
   check(NONE);
   check(EXACT_POINT);
   check(NATIVE_CURRENT);
   check(NATIVE_ORIGINAL);
   check(NONE, 1); // incumbent below m-epsilon before checking the witness
   check(NONE, 2); // duplicate witness: native store declines it
   check(POST_INCUMBENT); // a lower native incumbent appears during submission
}
