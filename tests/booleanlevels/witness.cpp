/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#ifdef NDEBUG
#undef NDEBUG
#endif
#include "fixture.hpp"
#include "scip/booleanlevels_internal.hpp"
#include "scip/booleanlevels_native.h"
#include "scip/optimum_publication.h"
#include "scip/pub_expr.h"
#include <tuple>
// Compile the actual adapter with test-local native call seams. No fault switch
// or alternate publication path is added to the solver. Counts pin the exact
// check before native checks, each native check before submission, and the two
// incumbent checks on either side of submission.
enum Fault { NONE, EXACT_POINT, NATIVE_CURRENT, NATIVE_ORIGINAL, POST_INCUMBENT, POST_INSIDE_EPSILON, NONREPRESENTABLE, IDENTITY, REOPT, NO_WEAK_DUAL, CARRIER_BOUND,
             AT_VISIT_LIMIT, OVER_VISIT_LIMIT };
static Fault fault;
static int currentChecks, originalChecks, submissions, changes;
static bool observedAdmission;
static LevelFixture *fixture;
static SCIP_SOL *submittedWitness, *competingWitness;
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
   submittedWitness = *std::get<1>(std::make_tuple(a...));
   auto rc = SCIPtrySolFree(a...);
   if (fault == POST_INCUMBENT || fault == POST_INSIDE_EPSILON)
   {
      SCIP *scip = std::get<0>(std::make_tuple(a...));
      SCIP_SOL *low = nullptr;
      CALL(SCIPcreateSol(scip, &low, nullptr));
      for (int i = 0; i < SCIPgetNVars(scip); ++i)
      {
         SCIP_VAR *v = SCIPgetVars(scip)[i];
         double value = SCIPgetSolVal(scip, SCIPgetBestSol(scip), v);
         if (fault == POST_INSIDE_EPSILON && SCIPvarGetType(v) != SCIP_VARTYPE_CONTINUOUS)
            value = 1 - value;
         CALL(SCIPsetSolVal(scip, low, v, value));
      }
      SCIP_VAR *z = nullptr;
      CALL(SCIPgetTransformedVar(scip, fixture->z, &z));
      double delta = fault == POST_INSIDE_EPSILON ? std::ldexp(1., -31) : 5e-7;
      CALL(SCIPsetSolVal(scip, low, z, fixture->maximize ? 127+delta : -127-delta));
      competingWitness = low;
      SCIP_Bool stored = FALSE;
      CALL(SCIPtrySolFree(scip, &low, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
      assert(stored);
   }
   return rc;
}
// A changed current side can still admit the attainer of the changed
// objective. Simulate that live/original mismatch at the adapter boundary.
static SCIP_Real checkedLhs(SCIP_CONS *cons)
{
   return fault == IDENTITY && cons == SCIPgetConss(fixture->scip)[0]
      ? 1 : SCIPgetLhsNonlinear(cons);
}
static SCIP_EXPR *paddedOriginal;
static SCIP_EXPR *checkedExpr(SCIP_CONS *cons)
{
   return paddedOriginal && cons == SCIPgetOrigConss(fixture->scip)[0]
      ? paddedOriginal : SCIPgetExprNonlinear(cons);
}
#define SCIPgetExprNonlinear checkedExpr
#define SCIPgetLhsNonlinear checkedLhs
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
#undef SCIPgetLhsNonlinear
#undef SCIPgetExprNonlinear

// Pad only the original row. Each zero-weight reference to the same power
// still costs two visits, one for the power and one for its base.
static void padOriginal(SCIP *scip, int target)
{
   SCIP_EXPR *orig = SCIPgetExprNonlinear(SCIPgetOrigConss(scip)[0]);
   SCIP_EXPRITER *it = nullptr;
   CALL(SCIPcreateExpriter(scip, &it));
   CALL(SCIPexpriterInit(it, nullptr, SCIP_EXPRITER_DFS, TRUE));
   int extra = target - 1; // the new outer sum
   for (auto root : {SCIPgetExprNonlinear(SCIPgetConss(scip)[0]), orig})
      for (auto e = SCIPexpriterRestartDFS(it, root); e; e = SCIPexpriterGetNext(it))
         --extra;
   SCIPfreeExpriter(&it);
   SCIP_EXPR *one = nullptr, *shared = nullptr;
   CALL(SCIPcreateExprValue(scip, &one, 1, nullptr, nullptr));
   CALL(SCIPcreateExprPow(scip, &shared, one, 0, nullptr, nullptr));
   CALL(SCIPcreateExprSum(scip, &paddedOriginal, 1, &orig, nullptr, 0, nullptr, nullptr));
   for (int i = 0; i < extra / 2; ++i)
      CALL(SCIPappendExprSumExpr(scip, paddedOriginal, shared, 0));
   if (extra % 2)
      CALL(SCIPappendExprSumExpr(scip, paddedOriginal, one, 0));
   CALL(SCIPreleaseExpr(scip, &shared));
   CALL(SCIPreleaseExpr(scip, &one));
}
static SCIP_DECL_PRESOLEXEC(testAdapter)
{
   SCIP_Bool admitted = FALSE, acted = FALSE;
   if (fault == CARRIER_BOUND)
   {
      SCIP_VAR *z = nullptr;
      CALL(SCIPgetTransformedVar(scip, fixture->z, &z));
      CALL(SCIPchgVarLbGlobal(scip, z, -126));
      ++*nchgbds;
   }
   if (fault == AT_VISIT_LIMIT || fault == OVER_VISIT_LIMIT)
      padOriginal(scip, fault == AT_VISIT_LIMIT ? 100000 : 100001);
   CALL(testedLevels(scip, &admitted, &acted, &changes, 10, FALSE));
   if (paddedOriginal)
      CALL(SCIPreleaseExpr(scip, &paddedOriginal));
   observedAdmission = admitted;
   *result = changes || fault == CARRIER_BOUND ? SCIP_SUCCESS : SCIP_DIDNOTFIND;
   return SCIP_OKAY;
}
static void check(Fault f, int low = 0, bool maximize = false)
{
   LevelFixture model(maximize, f == NONREPRESENTABLE ? " - 1152921504606846976" : "");
   fixture = &model;
   fault = f;
   changes = currentChecks = originalChecks = submissions = 0;
   observedAdmission = false;
   // Keep the real level hook disabled; only the renamed copy runs. The
   // 128-variable source is outside the legacy window route's column cap.
   CALL(SCIPsetBoolParam(model.scip, "presolving/booleanlowreach/levels", FALSE));
   if (f == REOPT) CALL(SCIPsetBoolParam(model.scip, "reoptimization/enable", TRUE));
   if (f == NO_WEAK_DUAL) CALL(SCIPsetBoolParam(model.scip, "misc/allowweakdualreds", FALSE));
   if (low) model.incumbent(low == 1 ? -127-5e-7 : -127);
   if (low == 2) model.incumbent(-127, true);
   SCIP_PRESOL *adapter = nullptr;
   CALL(SCIPincludePresolBasic(model.scip, &adapter, "testleveladapter", "fault-injected adapter",
                              99999999, 1, SCIP_PRESOLTIMING_FAST, testAdapter, nullptr));
   model.run();
   if (f == POST_INSIDE_EPSILON)
   {
      assert(SCIPgetBestSol(model.scip) == competingWitness);
      assert(SCIPgetBestSol(model.scip) != submittedWitness);
      bool retained = false;
      for (int i = 0; i < SCIPgetNSols(model.scip); ++i)
         retained |= SCIPgetSols(model.scip)[i] == submittedWitness;
      assert(retained && SCIPgetSolTransObj(model.scip, submittedWitness) == -127);
      assert(SCIPoptimumIncumbentsCompatible(model.scip, -127));
      assert(!SCIPoptimumPublicationAllowed(model.scip, -127, submittedWitness, TRUE));
      assert(SCIPisInfinity(model.scip, -model.lower) && SCIPisInfinity(model.scip, model.upper));
      assert(SCIPgetStatus(model.scip) != SCIP_STATUS_OPTIMAL);
   }
   if (f == IDENTITY || f == REOPT || f == NO_WEAK_DUAL || f == OVER_VISIT_LIMIT)
   {
      assert(!observedAdmission && currentChecks == 0 && submissions == 0 && changes == 0);
      return;
   }
   assert(observedAdmission);
   if (f == NONREPRESENTABLE || f == CARRIER_BOUND)
   {
      assert(currentChecks == 0 && originalChecks == 0 && submissions == 0 && changes == 0);
      if (f == CARRIER_BOUND) assert(model.lower == -126);
   }
   else if (low == 1)
      assert(currentChecks == 0 && originalChecks == 0 && submissions == 0 && changes == 0);
   else if (f == EXACT_POINT)
      assert(currentChecks == 0 && originalChecks == 0 && submissions == 0 && changes == 0);
   else if (f == NATIVE_CURRENT)
      assert(currentChecks == 1 && originalChecks == 0 && submissions == 0 && changes == 0);
   else if (f == NATIVE_ORIGINAL)
      assert(currentChecks == 1 && originalChecks == 1 && submissions == 0 && changes == 0);
   else if (f == POST_INCUMBENT || f == POST_INSIDE_EPSILON || low == 2)
      assert(currentChecks == 1 && originalChecks == 1 && submissions == 1 && changes == 0);
   else
      assert(currentChecks == 1 && originalChecks == 1 && submissions == 1 && changes == 1);
}
int main()
{
   check(AT_VISIT_LIMIT);
   check(OVER_VISIT_LIMIT);
   check(NONREPRESENTABLE);
   check(IDENTITY);
   check(REOPT);
   check(NO_WEAK_DUAL);
   check(CARRIER_BOUND);
   check(NONE);
   check(EXACT_POINT);
   check(NATIVE_CURRENT);
   check(NATIVE_ORIGINAL);
   check(NONE, 1); // incumbent below m-epsilon before checking the witness
   check(NONE, 2); // duplicate witness: native store declines it
   check(POST_INSIDE_EPSILON);
   check(POST_INSIDE_EPSILON, 0, true);
   check(POST_INCUMBENT); // a lower native incumbent appears during submission
}
