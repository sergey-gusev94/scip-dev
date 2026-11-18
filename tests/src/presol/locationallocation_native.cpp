/* Native acceptance and publication tests. Link against SCIP with this main. */
#include "locationallocation_fixture.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_sum.h"
#include "scip/expr_var.h"
#include "scip/pub_cons.h"
#include "scip/pub_message.h"
#include "scip/pub_nlp.h"
#include "scip/scip_nlp.h"
#include "scip/struct_presol.h"
#include "scip/struct_cons.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <algorithm>
#include <cstring>

static void
ok (SCIP_RETCODE code)
{
   assert (code == SCIP_OKAY);
}
static std::string capturedInfo;
static SCIP_RETCODE
invokePreparation (SCIP *scip)
{
   // Exercise the actual registered gate after controlled model mutations.
   // SCIPpresolInitpre is private and not exported by shared-library builds;
   // the callback has the same model boundary without its statistics wrapper.
   auto presol = SCIPfindPresol (scip, "locationallocation");
   assert (presol && presol->presolinitpre);
   return presol->presolinitpre (scip, presol);
}
static SCIP_DECL_MESSAGEINFO (captureInfo)
{
   if (msg)
      capturedInfo += msg;
}
static SCIP *
nativeModel (const Data &d, std::vector<SCIP_VAR *> &vars)
{
   SCIP *scip = nullptr;
   ok (SCIPcreate (&scip));
   ok (SCIPincludeDefaultPlugins (scip));
   ok (SCIPsetIntParam (scip, "display/verblevel", 0));
   ok (SCIPcreateProbBasic (scip, "location-contract"));
   for (size_t j = 0; j < d.lo.size (); ++j)
      {
         SCIP_VAR *v = nullptr;
         ok (SCIPcreateVarBasic (scip, &v, ("x" + std::to_string (j)).c_str (), down (d.lo[j]), up (d.hi[j]),
                                 d.objective.count (j) ? 1. : 0.,
                                 d.binary.count (j) ? SCIP_VARTYPE_BINARY : SCIP_VARTYPE_CONTINUOUS));
         ok (SCIPaddVar (scip, v));
         vars.push_back (v);
         ok (SCIPreleaseVar (scip, &v));
      }
   for (size_t j = 0; j < d.rows.size (); ++j)
      {
         const auto &r = d.rows[j];
         std::vector<SCIP_VAR *> linear, q1, q2;
         std::vector<double> lc, qc;
         for (auto term : r.p)
            {
               if (term.first.size () == 1)
                  {
                     linear.push_back (vars[term.first[0]]);
                     lc.push_back (down (term.second));
                  }
               else
                  {
                     assert (term.first.size () == 2);
                     q1.push_back (vars[term.first[0]]);
                     q2.push_back (vars[term.first[1]]);
                     qc.push_back (down (term.second));
                  }
            }
         SCIP_CONS *cons = nullptr;
         double lhs = down (r.rhs), rhs = r.eq ? lhs : SCIPinfinity (scip);
         std::string name = "r" + std::to_string (j);
         if (qc.empty ())
            ok (SCIPcreateConsBasicLinear (scip, &cons, name.c_str (), linear.size (), linear.data (),
                                           lc.data (), lhs, rhs));
         else
            ok (SCIPcreateConsBasicQuadraticNonlinear (scip, &cons, name.c_str (), linear.size (),
                                                       linear.data (), lc.data (), qc.size (), q1.data (),
                                                       q2.data (), qc.data (), lhs, rhs));
         ok (SCIPaddCons (scip, cons));
         ok (SCIPreleaseCons (scip, &cons));
      }
   return scip;
}
static void
nearToleranceAndGuard (int exponent = 23, bool limitedPool = false)
{
   auto d = toy ();
   Work work (30);
   Structure s (d, work);
   work.stage (50000000);
   auto a = allowances (s, 1e-6);
   auto f = floor (s, a.capacity);
   work.stage (500000000);
   auto p = partitions (s, f, a.capacity);
   auto point = witness (s, p);
   double r = std::ldexp (1., -exponent);
   for (auto entry : s.costs)
      {
         int b = entry.first;
         auto cost = entry.second;
         int c = s.cols[b].first, k = s.cols[b].second;
         if (point.first[b] == 1. && point.first[cost.delta] > .01)
            {
               for (auto ar : s.absolute)
                  if (std::get<0> (ar.first) == c && std::get<1> (ar.first) == k)
                     point.first[std::get<2> (ar.first)] -= r;
               point.first[cost.delta] -= r;
               point.first[cost.o] -= r * s.gamma[c].convert_to<double> ();
               point.first[s.links[cost.o].first] -= r * s.gamma[c].convert_to<double> ();
            }
      }
   std::vector<SCIP_VAR *> vars;
   SCIP *scip = nativeModel (d, vars);
   if (limitedPool)
      {
         ok (SCIPsetPresolving (scip, SCIP_PARAMSETTING_OFF, TRUE));
         ok (SCIPsetIntParam (scip, "limits/maxsol", 1));
         ok (SCIPsetIntParam (scip, "presolving/locationallocation/maxrounds", 1));
      }
   SCIP_SOL *sol = nullptr;
   ok (SCIPcreateOrigSol (scip, &sol, nullptr));
   ok (SCIPsetSolVals (scip, sol, vars.size (), vars.data (), point.first.data ()));
   SCIP_Bool feasible = FALSE;
   ok (SCIPcheckSolOrig (scip, sol, &feasible, FALSE, TRUE));
   assert (feasible);
   double incumbent = SCIPgetSolOrigObj (scip, sol);
   assert (incumbent < p.lower && Q (incumbent) >= Q (p.lower) - a.error);
   SCIP_Bool stored = FALSE;
   ok (SCIPaddSol (scip, sol, &stored));
   assert (stored);
   ok (SCIPfreeSol (scip, &sol));
   ok (SCIPsetBoolParam (scip, "presolving/locationallocation/enabled", TRUE));
   ok (SCIPsetIntParam (scip, "presolving/maxrounds", limitedPool ? 1 : 0));
   ok (SCIPpresolve (scip));
   SCIP_CONS *floorcons = SCIPfindCons (scip, "location_allocation_floor");
   assert (floorcons);
   // The floor is a checked row of the model, not a cut on the presolved search.
   assert (SCIPconsIsChecked (floorcons) && SCIPconsIsEnforced (floorcons)
           && SCIPconsIsPropagated (floorcons));
   assert (!SCIPconsIsRemovable (floorcons) && !SCIPconsIsModifiable (floorcons)
           && SCIPconsIsInitial (floorcons));
   assert (SCIPgetLhsLinear (scip, floorcons) <= incumbent);
   // The native incumbent is below the unpaid certificate: only the paid row survives.
   assert (SCIPgetDualbound (scip) < p.lower - 1e-9);
   ok (SCIPfree (&scip));
}
static void
optionalNoiseModeRefuses ()
{
   Data d;
   int x = variable (d, 0, 1);
   row (d, { { { x }, 1 } }, 1);
   std::vector<SCIP_VAR *> vars;
   SCIP *scip = nativeModel (d, vars);
   ok (SCIPsetRealParam (scip, "numerics/feastol", 1e-17));
   SCIP_SOL *sol = nullptr;
   ok (SCIPcreateOrigSol (scip, &sol, nullptr));
   ok (SCIPsetSolVal (scip, sol, vars[x], 1. - std::ldexp (1., -50)));
   SCIP_Bool feasible = TRUE;
   ok (SCIPcheckSolOrig (scip, sol, &feasible, FALSE, TRUE));
   assert (!feasible);
   ok (SCIPsetBoolParam (scip, "constraints/linear/checkrelmaxabs", TRUE));
   ok (SCIPcheckSolOrig (scip, sol, &feasible, FALSE, TRUE));
   assert (feasible);
   ok (SCIPfreeSol (scip, &sol));
   ok (SCIPfree (&scip));
   vars.clear ();
   scip = nativeModel (toy (), vars);
   ok (SCIPsetBoolParam (scip, "presolving/locationallocation/enabled", TRUE));
   ok (SCIPsetBoolParam (scip, "constraints/linear/checkrelmaxabs", TRUE));
   ok (SCIPsetIntParam (scip, "presolving/maxrounds", 0));
   ok (SCIPpresolve (scip));
   assert (!SCIPfindCons (scip, "location_allocation_floor"));
   ok (SCIPfree (&scip));
}
static void
nonidentityMapRefuses ()
{
   std::vector<SCIP_VAR *> vars;
   SCIP *scip = nativeModel (toy (), vars);
   ok (SCIPsetBoolParam (scip, "presolving/locationallocation/enabled", TRUE));
   ok (SCIPtransformProb (scip));
   SCIP_VAR *trans = nullptr;
   ok (SCIPgetTransformedVar (scip, vars[0], &trans));
   ok (SCIPchgVarUbGlobal (scip, trans, .9));
   ok (SCIPsetIntParam (scip, "presolving/maxrounds", 0));
   ok (SCIPpresolve (scip));
   assert (!SCIPfindCons (scip, "location_allocation_floor"));
   ok (SCIPfree (&scip));
}
static void
gcdScaledRowRefuses ()
{
   Data d = toy ();
   Work work (30);
   Structure original (d, work);
   int r = original.absolute.begin ()->second[0].row;
   for (auto &term : d.rows[r].p)
      term.second *= 2;
   d.rows[r].rhs *= 2;
   std::vector<SCIP_VAR *> vars;
   SCIP *scip = nativeModel (d, vars);
   SCIP_CONS *source = SCIPfindCons (scip, ("r" + std::to_string (r)).c_str ());
   assert (source && SCIPgetNVarsLinear (scip, source) == 2);
   for (int j = 0; j < 2; ++j)
      assert (std::fabs (SCIPgetValsLinear (scip, source)[j]) == 2.);
   ok (SCIPtransformProb (scip));
   SCIP_CONS *working = nullptr;
   ok (SCIPgetTransformedCons (scip, source, &working));
   std::vector<SCIP_VAR *> columns;
   std::vector<double> coefficients;
   for (auto term : d.rows[r].p)
      {
         SCIP_VAR *v = nullptr;
         ok (SCIPgetTransformedVar (scip, vars[term.first[0]], &v));
         columns.push_back (v);
         coefficients.push_back (down (term.second / 2));
      }
   SCIP_CONS *scaled = nullptr;
   ok (SCIPcreateConsBasicLinear (scip, &scaled, "gcd-scaled", columns.size (), columns.data (),
                                  coefficients.data (), down (d.rows[r].rhs / 2), SCIPinfinity (scip)));
   ok (SCIPaddCons (scip, scaled));
   ok (SCIPdelCons (scip, working));
   ok (SCIPreleaseCons (scip, &scaled));
   ok (SCIPsetBoolParam (scip, "presolving/locationallocation/enabled", TRUE));
   ok (SCIPsetIntParam (scip, "presolving/maxrounds", 0));
   ok (SCIPpresolve (scip));
   assert (!SCIPfindCons (scip, "location_allocation_floor"));
   ok (SCIPfree (&scip));
}
static SCIP_VAR *aggregateLeft = nullptr, *aggregateRight = nullptr;
static bool aggregateDone = false;
static SCIP_DECL_PRESOLEXEC (aggregateDistance)
{
   *result = SCIP_DIDNOTRUN;
   if (!aggregateDone)
      {
         SCIP_Bool infeasible = FALSE, redundant = FALSE, aggregated = FALSE;
         SCIP_CALL (SCIPaggregateVars (scip, aggregateLeft, aggregateRight, 1., -1., 0.,
                                      &infeasible, &redundant, &aggregated));
         assert (!infeasible && aggregated);
         aggregateDone = true;
         ++*naggrvars;
         *result = SCIP_SUCCESS;
      }
   return SCIP_OKAY;
}
static void
aggregatedRowRefuses ()
{
   auto d = toy ();
   Work work (30);
   Structure original (d, work);
   auto distance = original.distance.at ({ 0, 0 });
   int t = std::get<2> (original.absolute.begin ()->first);
   std::vector<SCIP_VAR *> vars;
   SCIP *scip = nativeModel (d, vars);
   // Keep this setup presolve free of our now default-on INITPRE action.
   // SCIPsetPresolving(OFF) disables rounds, not initialization callbacks.
   ok (SCIPsetBoolParam (scip, "presolving/locationallocation/enabled", FALSE));
   ok (SCIPsetPresolving (scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_PRESOL *helper = nullptr;
   aggregateDone = false;
   ok (SCIPincludePresolBasic (scip, &helper, "test-aggregate-location", "test", 100000000, 1,
                               SCIP_PRESOLTIMING_FAST, aggregateDistance, nullptr));
   ok (SCIPsetIntParam (scip, "presolving/maxrounds", 1));
   ok (SCIPtransformProb (scip));
   ok (SCIPgetTransformedVar (scip, vars[distance.first], &aggregateLeft));
   ok (SCIPgetTransformedVar (scip, vars[t], &aggregateRight));
   ok (SCIPpresolve (scip));
   assert (aggregateDone);
   ok (SCIPsetBoolParam (scip, "presolving/locationallocation/enabled", TRUE));
   // Invoke the publication gate against the actual aggregated working model.
   ok (invokePreparation (scip));
   assert (!SCIPfindCons (scip, "location_allocation_floor"));
   ok (SCIPfree (&scip));
}
static void
exactCompletion ()
{
   std::vector<SCIP_VAR *> vars;
   SCIP *scip = nativeModel (toy (), vars);
   ok (SCIPsetBoolParam (scip, "presolving/locationallocation/enabled", TRUE));
   ok (SCIPsetIntParam (scip, "presolving/maxrounds", 0));
   ok (SCIPsolve (scip));
   assert (SCIPgetStatus (scip) == SCIP_STATUS_OPTIMAL && SCIPgetNNodes (scip) == 0);
   assert (SCIPgetBestSol (scip) && std::fabs (SCIPgetPrimalbound (scip) - .03) < 1e-12);
   ok (SCIPfree (&scip));
}
static void
absoluteCheckRowRefuses ()
{
   // The nonlinear-to-linear upgrade is the only setter of checkabsolute.
   // Obtain genuine flagged data without exposing a production test setter or
   // duplicating the linear handler's private bitfield layout.
   SCIP *donor = nullptr;
   ok (SCIPcreate (&donor));
   ok (SCIPincludeDefaultPlugins (donor));
   ok (SCIPsetIntParam (donor, "display/verblevel", 0));
   ok (SCIPcreateProbBasic (donor, "absolute-check-source"));
   SCIP_EXPR *children[3], *sum = nullptr;
   for (int j = 0; j < 3; ++j)
      {
         SCIP_VAR *v = nullptr;
         ok (SCIPcreateVarBasic (donor, &v, ("a" + std::to_string (j)).c_str (), 0., 1.,
                                 1., SCIP_VARTYPE_CONTINUOUS));
         ok (SCIPaddVar (donor, v));
         ok (SCIPcreateExprVar (donor, &children[j], v, nullptr, nullptr));
         ok (SCIPreleaseVar (donor, &v));
      }
   ok (SCIPcreateExprSum (donor, &sum, 3, children, nullptr, 0., nullptr, nullptr));
   SCIP_CONS *nonlinear = nullptr;
   ok (SCIPcreateConsBasicNonlinear (donor, &nonlinear, "upgrade-me", sum, 1.5,
                                     SCIPinfinity (donor)));
   ok (SCIPaddCons (donor, nonlinear));
   ok (SCIPreleaseCons (donor, &nonlinear));
   ok (SCIPreleaseExpr (donor, &sum));
   for (auto &child : children)
      ok (SCIPreleaseExpr (donor, &child));
   ok (SCIPsetPresolving (donor, SCIP_PARAMSETTING_OFF, TRUE));
   ok (SCIPsetIntParam (donor, "constraints/nonlinear/maxprerounds", 1));
   ok (SCIPsetIntParam (donor, "presolving/maxrounds", 1));
   ok (SCIPpresolve (donor));
   SCIP_CONS *flagged = nullptr;
   for (int j = 0; j < SCIPgetNConss (donor); ++j)
      {
         auto cons = SCIPgetConss (donor)[j];
         if (!std::strcmp (SCIPconshdlrGetName (SCIPconsGetHdlr (cons)), "linear")
             && SCIPisCheckabsoluteLinear (donor, cons))
            flagged = cons;
      }
   assert (flagged);

   std::vector<SCIP_VAR *> vars;
   SCIP *scip = nativeModel (toy (), vars);
   SCIP_MESSAGEHDLR *handler = nullptr;
   capturedInfo.clear ();
   ok (SCIPmessagehdlrCreate (&handler, FALSE, nullptr, FALSE, nullptr, nullptr,
                              captureInfo, nullptr, nullptr));
   ok (SCIPsetMessagehdlr (scip, handler));
   ok (SCIPmessagehdlrRelease (&handler));
   ok (SCIPtransformProb (scip));
   auto halfrow = SCIPfindOrigCons (scip, "r3");
   assert (halfrow && !SCIPisCheckabsoluteLinear (scip, halfrow));
   // Borrow the opaque data only for the gate call. The checkabsolute guard
   // must refuse before accessing its columns. Restore ownership before any
   // solve or cleanup; neither model is otherwise changed.
   std::swap (halfrow->consdata, flagged->consdata);
   assert (SCIPisCheckabsoluteLinear (scip, halfrow));
   ok (SCIPsetBoolParam (scip, "presolving/locationallocation/enabled", TRUE));
   auto code = invokePreparation (scip);
   std::swap (halfrow->consdata, flagged->consdata);
   ok (code);
   assert (capturedInfo.find ("stop=checkabsolute") != std::string::npos);
   assert (capturedInfo.find ("internal-error") == std::string::npos);
   assert (!SCIPfindCons (scip, "location_allocation_floor"));
   ok (SCIPsetIntParam (scip, "presolving/maxrounds", 0));
   ok (SCIPsetRealParam (scip, "limits/time", 5));
   ok (SCIPsolve (scip));
   assert (SCIPgetStatus (scip) == SCIP_STATUS_OPTIMAL);
   assert (!SCIPfindCons (scip, "location_allocation_floor"));
   ok (SCIPfree (&scip));
   ok (SCIPfree (&donor));
}
static void
malformedCoordinatesFallBack ()
{
   for (int kind = 0; kind < 3; ++kind)
      {
         std::vector<SCIP_VAR *> vars;
         auto d = kind == 2 ? differentCustomerAxes () : malformedCoordinateIncidence (kind == 1);
         SCIP *scip = nativeModel (d, vars);
         SCIP_MESSAGEHDLR *handler = nullptr;
         capturedInfo.clear ();
         ok (SCIPmessagehdlrCreate (&handler, FALSE, nullptr, FALSE, nullptr, nullptr,
                                    captureInfo, nullptr, nullptr));
         ok (SCIPsetMessagehdlr (scip, handler));
         ok (SCIPmessagehdlrRelease (&handler));
         ok (SCIPsetBoolParam (scip, "presolving/locationallocation/enabled", TRUE));
         ok (SCIPsetIntParam (scip, "presolving/maxrounds", 0));
         ok (SCIPsetRealParam (scip, "limits/time", 5));
         ok (SCIPpresolve (scip));
         assert (!SCIPfindCons (scip, "location_allocation_floor"));
         assert (capturedInfo.find (kind == 1 ? "stop=duplicate coordinate role" : "stop=coordinate incidence")
                 != std::string::npos);
         assert (capturedInfo.find ("internal-error") == std::string::npos);
         ok (SCIPsolve (scip));
         assert (SCIPgetStatus (scip) == SCIP_STATUS_OPTIMAL);
         assert (std::fabs (SCIPgetPrimalbound (scip) - (kind == 2 ? 0. : kind == 1 ? .06 : .03)) < 1e-6);
         ok (SCIPfree (&scip));
      }
}
static void
largeOriginalOffsetRefuses ()
{
   std::vector<SCIP_VAR *> vars;
   SCIP *scip = nativeModel (toy (), vars);
   ok (SCIPaddOrigObjoffset (scip, std::ldexp (1., 50)));
   ok (SCIPsetBoolParam (scip, "presolving/locationallocation/enabled", TRUE));
   ok (SCIPsetIntParam (scip, "presolving/maxrounds", 0));
   ok (SCIPpresolve (scip));
   assert (!SCIPfindCons (scip, "location_allocation_floor"));
   ok (SCIPfree (&scip));
}
static bool requestedRestart = false;
static SCIP_DECL_EVENTEXEC (restartAtRoot)
{
   if (!requestedRestart)
      {
         requestedRestart = true;
         SCIP_CALL (SCIPrestartSolve (scip));
      }
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINITSOL (catchRoot)
{
   SCIP_CALL (SCIPcatchEvent (scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, nullptr));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXITSOL (dropRoot)
{
   SCIP_CALL (SCIPdropEvent (scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, -1));
   return SCIP_OKAY;
}
static void
restartKeepsFloor ()
{
   std::vector<SCIP_VAR *> vars;
   SCIP *scip = nativeModel (toy (false, true), vars);
   SCIP_EVENTHDLR *handler = nullptr;
   requestedRestart = false;
   ok (SCIPincludeEventhdlrBasic (scip, &handler, "location-restart-test", "restart", restartAtRoot,
                                  nullptr));
   ok (SCIPsetEventhdlrInitsol (scip, handler, catchRoot));
   ok (SCIPsetEventhdlrExitsol (scip, handler, dropRoot));
   ok (SCIPsetBoolParam (scip, "presolving/locationallocation/enabled", TRUE));
   ok (SCIPsetPresolving (scip, SCIP_PARAMSETTING_OFF, TRUE));
   ok (SCIPsetIntParam (scip, "presolving/maxrestarts", 1));
   ok (SCIPsetHeuristics (scip, SCIP_PARAMSETTING_OFF, TRUE));
   ok (SCIPsetSeparating (scip, SCIP_PARAMSETTING_OFF, TRUE));
   ok (SCIPsetLongintParam (scip, "limits/nodes", 3));
   ok (SCIPsetRealParam (scip, "limits/time", 5));
   ok (SCIPsolve (scip));
   assert (requestedRestart && SCIPgetNRuns (scip) >= 2);
   assert (SCIPfindCons (scip, "location_allocation_floor") || SCIPgetDualbound (scip) >= .029);
   ok (SCIPfree (&scip));
}
// A presolve step after INITPRE rescales each row v - o >= 0 to
// 1e-3 v - 1e-3 o >= 0, as SCIP's normalization rescales rows: its check
// then accepts v - o >= -1e-3, where the original row accepts only -1e-6.
// A point that lowers every positive v by 9e-4 passes every presolved
// constraint except the floor, fails the original checks, and lies below the
// floor. The floor is
// a checked row, so SCIP's acceptance rejects the point; an unchecked floor
// would let it be stored below the floor.
static std::vector<int> objectiveRows;
static bool rescaled = false;
static SCIP_DECL_PRESOLEXEC (rescaleObjectiveRows)
{
   *result = SCIP_DIDNOTRUN;
   if (rescaled)
      return SCIP_OKAY;
   for (int j : objectiveRows)
      {
         SCIP_CONS *working = SCIPfindCons (scip, ("r" + std::to_string (j)).c_str ());
         assert (working && SCIPgetRhsLinear (scip, working) >= SCIPinfinity (scip));
         std::vector<double> coefficients (SCIPgetValsLinear (scip, working),
                                           SCIPgetValsLinear (scip, working) + SCIPgetNVarsLinear (scip, working));
         for (auto &c : coefficients)
            c *= 1e-3;
         SCIP_CONS *scaled = nullptr;
         SCIP_CALL (SCIPcreateConsBasicLinear (scip, &scaled, ("scaled" + std::to_string (j)).c_str (),
                                               SCIPgetNVarsLinear (scip, working), SCIPgetVarsLinear (scip, working),
                                               coefficients.data (), 1e-3 * SCIPgetLhsLinear (scip, working),
                                               SCIPinfinity (scip)));
         SCIP_CALL (SCIPaddCons (scip, scaled));
         SCIP_CALL (SCIPreleaseCons (scip, &scaled));
         SCIP_CALL (SCIPdelCons (scip, working));
         ++*nchgcoefs;
      }
   rescaled = true;
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}
static void
presolvedOnlyPoint ()
{
   Data d = toy ();
   objectiveRows.clear ();
   for (size_t j = 0; j < d.rows.size (); ++j)
      for (auto &term : d.rows[j].p)
         if (term.first.size () == 1 && d.objective.count (term.first[0]))
            objectiveRows.push_back (j);
   assert (objectiveRows.size () == 6);
   Work work (30);
   Structure s (d, work);
   work.stage (50000000);
   auto a = allowances (s, 1e-6);
   auto f = floor (s, a.capacity);
   work.stage (500000000);
   auto p = partitions (s, f, a.capacity);
   auto point = witness (s, p);
   std::vector<SCIP_VAR *> vars;
   SCIP *scip = nativeModel (d, vars);
   ok (SCIPsetBoolParam (scip, "presolving/locationallocation/enabled", TRUE));
   ok (SCIPsetPresolving (scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_PRESOL *helper = nullptr;
   rescaled = false;
   ok (SCIPincludePresolBasic (scip, &helper, "test-rescale-rows", "test", 100000000, 1, SCIP_PRESOLTIMING_FAST,
                               rescaleObjectiveRows, nullptr));
   ok (SCIPsetIntParam (scip, "presolving/maxrounds", 1));
   ok (SCIPpresolve (scip));
   assert (rescaled);
   SCIP_CONS *floorcons = SCIPfindCons (scip, "location_allocation_floor");
   assert (floorcons);
   double paid = SCIPgetLhsLinear (scip, floorcons);
   SCIP_SOL *sol = nullptr;
   ok (SCIPcreateSol (scip, &sol, nullptr));
   Q activity = 0;
   for (size_t j = 0; j < vars.size (); ++j)
      {
         SCIP_VAR *t = nullptr;
         ok (SCIPgetTransformedVar (scip, vars[j], &t));
         assert (SCIPvarIsActive (t));
         double value = point.first[j];
         if (d.objective.count (j) && value >= 1e-3)
            value -= 9e-4;
         ok (SCIPsetSolVal (scip, sol, t, value));
         if (d.objective.count (j))
            activity += Q (SCIPgetSolVal (scip, sol, t));
      }
   // Below the floor by more than the floor's own check accepts.
   std::cerr << "presolved-only point: paid=" << paid << " activity=" << activity.convert_to<double> () << "\n";
   assert (activity < Q (paid) - Q (1, 10000));
   for (int i = 0; i < SCIPgetNConss (scip); ++i)
      {
         SCIP_CONS *c = SCIPgetConss (scip)[i];
         SCIP_RESULT result = SCIP_DIDNOTRUN;
         ok (SCIPcheckCons (scip, c, sol, TRUE, TRUE, FALSE, &result));
         assert ((result == SCIP_FEASIBLE) == (c != floorcons));
      }
   SCIP_Bool presolved = TRUE, original = TRUE;
   ok (SCIPcheckSol (scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &presolved));
   ok (SCIPcheckSolOrig (scip, sol, &original, FALSE, TRUE));
   assert (!presolved && !original);
   assert (SCIPconsIsChecked (floorcons) && SCIPconsIsEnforced (floorcons));
   ok (SCIPfreeSol (scip, &sol));
   ok (SCIPfree (&scip));
}
// The checked floor row stays out of SCIP's NLP, which the NLP heuristics
// solve, and is still enforced: a candidate below the floor that passes every
// other constraint (the point of presolvedOnlyPoint) is refused at storage.
static bool floorChecked = false;
static SCIP_DECL_EVENTEXEC (noFloorEvent)
{
   return SCIP_OKAY;
}
// Constraint handlers add their NLP rows at INITSOL, before event handlers.
static SCIP_DECL_EVENTINITSOL (checkFloorOutOfNlp)
{
   // SCIPfindCons does not search in INITSOLVE; look in the linear handler.
   SCIP_CONS *floorcons = nullptr;
   SCIP_CONSHDLR *linear = SCIPfindConshdlr (scip, "linear");
   for (int i = 0; i < SCIPconshdlrGetNConss (linear); ++i)
      if (std::strcmp (SCIPconsGetName (SCIPconshdlrGetConss (linear)[i]), "location_allocation_floor") == 0)
         floorcons = SCIPconshdlrGetConss (linear)[i];
   assert (floorcons && SCIPconsIsActive (floorcons) && SCIPconsIsChecked (floorcons)
           && SCIPconsIsEnforced (floorcons));
   assert (SCIPisNLPConstructed (scip));
   int linearRows = 0;
   for (int i = 0; i < SCIPgetNNLPNlRows (scip); ++i)
      {
         SCIP_NLROW *row = SCIPgetNLPNlRows (scip)[i];
         assert (std::strcmp (SCIPnlrowGetName (row), "location_allocation_floor") != 0);
         if (SCIPnlrowGetExpr (row) == nullptr)
            ++linearRows;
      }
   // The model's other checked linear rows are in the NLP.
   assert (linearRows > 0);
   floorChecked = true;
   return SCIP_OKAY;
}
static void
floorOutOfNlp ()
{
   Data d = toy ();
   objectiveRows.clear ();
   for (size_t j = 0; j < d.rows.size (); ++j)
      for (auto &term : d.rows[j].p)
         if (term.first.size () == 1 && d.objective.count (term.first[0]))
            objectiveRows.push_back (j);
   Work work (30);
   Structure s (d, work);
   work.stage (50000000);
   auto a = allowances (s, 1e-6);
   auto f = floor (s, a.capacity);
   work.stage (500000000);
   auto p = partitions (s, f, a.capacity);
   auto point = witness (s, p);
   std::vector<SCIP_VAR *> vars;
   SCIP *scip = nativeModel (d, vars);
   ok (SCIPsetBoolParam (scip, "presolving/locationallocation/enabled", TRUE));
   ok (SCIPsetPresolving (scip, SCIP_PARAMSETTING_OFF, TRUE));
   ok (SCIPsetHeuristics (scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_PRESOL *helper = nullptr;
   rescaled = false;
   ok (SCIPincludePresolBasic (scip, &helper, "test-rescale-rows", "test", 100000000, 1, SCIP_PRESOLTIMING_FAST,
                               rescaleObjectiveRows, nullptr));
   ok (SCIPsetIntParam (scip, "presolving/maxrounds", 1));
   SCIP_EVENTHDLR *handler = nullptr;
   floorChecked = false;
   ok (SCIPincludeEventhdlrBasic (scip, &handler, "test-floor-nlp", "test", noFloorEvent, nullptr));
   ok (SCIPsetEventhdlrInitsol (scip, handler, checkFloorOutOfNlp));
   ok (SCIPpresolve (scip));
   assert (rescaled);
   // Storage: the candidate below the floor, as an NLP heuristic could submit it.
   SCIP_SOL *sol = nullptr;
   ok (SCIPcreateSol (scip, &sol, nullptr));
   for (size_t j = 0; j < vars.size (); ++j)
      {
         SCIP_VAR *t = nullptr;
         ok (SCIPgetTransformedVar (scip, vars[j], &t));
         double value = point.first[j];
         if (d.objective.count (j) && value >= 1e-3)
            value -= 9e-4;
         ok (SCIPsetSolVal (scip, sol, t, value));
      }
   SCIP_RESULT floorresult = SCIP_DIDNOTRUN;
   ok (SCIPcheckCons (scip, SCIPfindCons (scip, "location_allocation_floor"), sol, TRUE, TRUE, FALSE,
                      &floorresult));
   assert (floorresult == SCIP_INFEASIBLE);
   SCIP_Bool stored = TRUE;
   ok (SCIPtrySolFree (scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
   assert (!stored);
   // NLP: built without the floor row.
   ok (SCIPsolve (scip));
   assert (floorChecked);
   ok (SCIPfree (&scip));
}
// NLP-based heuristics (mpec, nlpdiving) submit candidates with checklprows
// = FALSE, which skips constraints whose rows are in the LP. The floor is
// out of their NLP, so it must be checked anyway: a candidate below the floor,
// submitted that way while the floor row is in the LP, is refused.
static std::vector<double> lpRowPoint;
static std::vector<SCIP_VAR *> lpRowVars;
static bool lpRowChecked = false;
static SCIP_DECL_HEUREXEC (submitBelowFloor)
{
   *result = SCIP_DIDNOTRUN;
   if (lpRowChecked || SCIPgetDepth (scip) != 0)
      return SCIP_OKAY;
   SCIP_CONS *floorcons = nullptr;
   SCIP_CONSHDLR *linear = SCIPfindConshdlr (scip, "linear");
   for (int i = 0; i < SCIPconshdlrGetNConss (linear); ++i)
      if (std::strcmp (SCIPconsGetName (SCIPconshdlrGetConss (linear)[i]), "location_allocation_floor") == 0)
         floorcons = SCIPconshdlrGetConss (linear)[i];
   assert (floorcons && SCIPgetRowLinear (scip, floorcons) && SCIProwIsInLP (SCIPgetRowLinear (scip, floorcons)));
   SCIP_SOL *sol = nullptr;
   SCIP_CALL (SCIPcreateSol (scip, &sol, heur));
   for (size_t j = 0; j < lpRowVars.size (); ++j)
      {
         SCIP_VAR *t = nullptr;
         SCIP_CALL (SCIPgetTransformedVar (scip, lpRowVars[j], &t));
         SCIP_CALL (SCIPsetSolVal (scip, sol, t, lpRowPoint[j]));
      }
   // The floor is what refuses the point: it violates the floor and passes
   // every other constraint as checked with checklprows = FALSE.
   for (int i = 0; i < SCIPgetNConss (scip); ++i)
      {
         SCIP_CONS *c = SCIPgetConss (scip)[i];
         SCIP_RESULT res = SCIP_DIDNOTRUN;
         SCIP_CALL (SCIPcheckCons (scip, c, sol, TRUE, c == floorcons, FALSE, &res));
         assert ((res == SCIP_FEASIBLE) == (c != floorcons));
      }
   SCIP_Bool stored = TRUE;
   SCIP_CALL (SCIPtrySolFree (scip, &sol, FALSE, TRUE, TRUE, TRUE, FALSE, &stored));
   assert (!stored);
   lpRowChecked = true;
   SCIP_CALL (SCIPinterruptSolve (scip));
   return SCIP_OKAY;
}
static void
floorCheckedAsLpRow ()
{
   // The split variant has a floor but no exact certificate that would close
   // the root before its LP.
   Data d = toy (false, true);
   std::vector<SCIP_VAR *> vars;
   SCIP *plain = nativeModel (d, vars);
   ok (SCIPsetBoolParam (plain, "presolving/locationallocation/enabled", FALSE));
   ok (SCIPsolve (plain));
   assert (SCIPgetStatus (plain) == SCIP_STATUS_OPTIMAL);
   lpRowPoint.clear ();
   for (size_t j = 0; j < vars.size (); ++j)
      {
         double value = SCIPgetSolVal (plain, SCIPgetBestSol (plain), vars[j]);
         if (d.objective.count (j) && value >= 1e-3)
            value -= 9e-4;
         lpRowPoint.push_back (value);
      }
   ok (SCIPfree (&plain));
   lpRowVars.clear ();
   SCIP *scip = nativeModel (d, lpRowVars);
   ok (SCIPsetBoolParam (scip, "presolving/locationallocation/enabled", TRUE));
   ok (SCIPsetPresolving (scip, SCIP_PARAMSETTING_OFF, TRUE));
   ok (SCIPsetHeuristics (scip, SCIP_PARAMSETTING_OFF, TRUE));
   ok (SCIPsetSeparating (scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_HEUR *heur = nullptr;
   lpRowChecked = false;
   ok (SCIPincludeHeurBasic (scip, &heur, "test-below-floor", "test", 't', 1000000, 1, 0, -1,
                             SCIP_HEURTIMING_AFTERLPNODE, FALSE, submitBelowFloor, nullptr));
   ok (SCIPsolve (scip));
   assert (lpRowChecked);
   for (int i = 0; i < SCIPgetNSols (scip); ++i)
      {
         SCIP_Bool feasible = FALSE;
         ok (SCIPcheckSolOrig (scip, SCIPgetSols (scip)[i], &feasible, FALSE, TRUE));
         assert (feasible);
      }
   ok (SCIPfree (&scip));
}
int
main ()
{
   optionalNoiseModeRefuses ();
   nearToleranceAndGuard ();
   nearToleranceAndGuard (40, true);
   presolvedOnlyPoint ();
   floorOutOfNlp ();
   floorCheckedAsLpRow ();
   nonidentityMapRefuses ();
   gcdScaledRowRefuses ();
   aggregatedRowRefuses ();
   absoluteCheckRowRefuses ();
   exactCompletion ();
   largeOriginalOffsetRefuses ();
   malformedCoordinatesFallBack ();
   restartKeepsFloor ();
   std::cout << "location-allocation native contracts passed\n";
}
