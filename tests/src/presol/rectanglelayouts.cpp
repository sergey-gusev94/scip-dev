/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#include "scip/rectangle_layouts.hpp"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <stdexcept>
using namespace rectanglelayouts;
static void check(bool yes)
{
   if (!yes)
      throw std::runtime_error("rectangle layout certificate regression");
}

static SCIP_DECL_MESSAGEINFO(recordInfo)
{
   auto *messages = reinterpret_cast<std::string *>(SCIPmessagehdlrGetData(messagehdlr));
   if (msg && messages)
      *messages += msg;
}
static SCIP_DECL_EVENTEXEC(unusedEvent)
{
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINITSOL(changeSource)
{
   auto *row = reinterpret_cast<SCIP_CONS *>(SCIPeventhdlrGetData(eventhdlr));
   /* Weaken the source row: the old witness stays feasible, so the source
    * replay (not a native point rejection) must prevent stale publication. */
   return SCIPchgRhsLinear(scip, row, 10.5);
}
static SCIP_DECL_EVENTEXEC(tightenEpsilon)
{
   return SCIPsetRealParam(scip, "numerics/epsilon", 1e-20);
}
static SCIP_DECL_EVENTEXEC(interruptOnBest)
{
   return SCIPinterruptSolve(scip);
}
static SCIP_DECL_EVENTINITSOL(catchBestSol)
{
   return SCIPcatchEvent(scip, SCIP_EVENTTYPE_BESTSOLFOUND, eventhdlr, nullptr, nullptr);
}
static SCIP_DECL_EVENTEXITSOL(dropBestSol)
{
   return SCIPdropEvent(scip, SCIP_EVENTTYPE_BESTSOLFOUND, eventhdlr, nullptr, -1);
}
/* Kinds 14 and 15: the witness is stored after the root node-focus event, not while it is being dispatched,
 * and before native root work. Storing inside that dispatch nests a solution event on the same global event
 * filter, which SCIP does not allow. The order check relies on the test handler being called after any
 * handler of the solver in the node-focus dispatch; an assertion build checks nesting directly. Kind 16
 * interrupts at the first root focus, while the feature is switched off, and resumes with it switched on and
 * without a node limit, so the resumed solve processes the root again. */
static bool sawBest = false, focusSawBest = false, focused = false, bestBeforeNativeWork = false;
static bool interruptAtFocus = false;
static double bestPoint[9];
static SCIP_VAR **orderVars = nullptr;
static SCIP_DECL_EVENTEXEC(recordOrder)
{
   if (SCIPeventGetType(event) & SCIP_EVENTTYPE_BESTSOLFOUND)
   {
      SCIP_SOL *best = SCIPeventGetSol(event);
      if (!sawBest)
      {
         /* The witness is the first solution of the solve, it comes from no heuristic, and the root has
          * solved no LP yet. */
         bestBeforeNativeWork = SCIPgetNSolsFound(scip) == 1 && SCIPsolGetHeur(best) == nullptr &&
                                SCIPgetNLPs(scip) == 0;
         for (int i = 0; i < 9; ++i)
            bestPoint[i] = SCIPgetSolVal(scip, best, orderVars[i]);
      }
      sawBest = true;
   }
   else if (SCIPgetDepth(scip) == 0)
   {
      focused = true;
      focusSawBest = sawBest;
      if (interruptAtFocus)
      {
         interruptAtFocus = false;
         return SCIPinterruptSolve(scip);
      }
   }
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINITSOL(catchOrder)
{
   return SCIPcatchEvent(scip, SCIP_EVENTTYPE_BESTSOLFOUND | SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, nullptr);
}
static SCIP_DECL_EVENTEXITSOL(dropOrder)
{
   return SCIPdropEvent(scip, SCIP_EVENTTYPE_BESTSOLFOUND | SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, -1);
}
/* Base, zero linear costs, offset transport, incumbent guard, source replay,
 * extra row, objective on a binary, a ranged premise, large-epsilon guard,
 * large-epsilon completion, stored-incumbent-only activity, and an incumbent
 * inside the epsilon band below the optimum that stays best over the witness,
 * the certified witness already stored before solving, an interruption
 * while the witness is stored, the witness stored after the root
 * node-focus event and before native root work (also with root
 * propagation and heuristics off), and a certificate refused at an
 * interrupted root that is not used when the solve resumes. */
static void nativeLayout(int kind)
{
   SCIP *s = nullptr;
   check(SCIPcreate(&s) == SCIP_OKAY);
   std::string messages;
   SCIP_MESSAGEHDLR *handler = nullptr;
   check(SCIPmessagehdlrCreate(&handler, FALSE, nullptr, FALSE, nullptr, nullptr, recordInfo, nullptr,
                               reinterpret_cast<SCIP_MESSAGEHDLRDATA *>(&messages)) == SCIP_OKAY);
   check(SCIPsetMessagehdlr(s, handler) == SCIP_OKAY);
   check(SCIPmessagehdlrRelease(&handler) == SCIP_OKAY);
   check(SCIPincludeDefaultPlugins(s) == SCIP_OKAY);
   check(SCIPcreateProbBasic(s, "renamed_layout") == SCIP_OKAY);
   check(SCIPsetIntParam(s, "display/verblevel", 0) == SCIP_OKAY);
   check(SCIPsetLongintParam(s, "limits/nodes", 1) == SCIP_OKAY);
   check(SCIPsetRealParam(s, "limits/time", 1) == SCIP_OKAY);
   if (kind == 2)
      check(SCIPaddOrigObjoffset(s, 13) == SCIP_OKAY);
   if (kind == 8 || kind == 9)
      check(SCIPsetRealParam(s, "numerics/epsilon", 1e-6) == SCIP_OKAY);
   if (kind == 13)
   {
      SCIP_EVENTHDLR *event = nullptr;
      check(SCIPincludeEventhdlrBasic(s, &event, "interrupt", "test interruption during storage",
                                     interruptOnBest, nullptr) == SCIP_OKAY);
      check(SCIPsetEventhdlrInitsol(s, event, catchBestSol) == SCIP_OKAY);
      check(SCIPsetEventhdlrExitsol(s, event, dropBestSol) == SCIP_OKAY);
   }
   if (kind >= 14)
   {
      sawBest = focusSawBest = focused = bestBeforeNativeWork = false;
      interruptAtFocus = kind == 16;
      orderVars = nullptr;
      SCIP_EVENTHDLR *event = nullptr;
      check(SCIPincludeEventhdlrBasic(s, &event, "record-order", "test storage outside event dispatch",
                                     recordOrder, nullptr) == SCIP_OKAY);
      check(SCIPsetEventhdlrInitsol(s, event, catchOrder) == SCIP_OKAY);
      check(SCIPsetEventhdlrExitsol(s, event, dropOrder) == SCIP_OKAY);
   }
   if (kind == 15)
   {
      check(SCIPsetHeuristics(s, SCIP_PARAMSETTING_OFF, TRUE) == SCIP_OKAY);
      check(SCIPsetIntParam(s, "propagating/maxroundsroot", 0) == SCIP_OKAY);
   }
   if (kind == 10)
   {
      SCIP_EVENTHDLR *event = nullptr;
      check(SCIPincludeEventhdlrBasic(s, &event, "tighten-epsilon", "test incumbent-only activity",
                                     tightenEpsilon, nullptr) == SCIP_OKAY);
      check(SCIPsetEventhdlrInitsol(s, event, catchBestSol) == SCIP_OKAY);
      check(SCIPsetEventhdlrExitsol(s, event, dropBestSol) == SCIP_OKAY);
      /* The root goes on to separate with epsilon 1e-20, and SCIP's MIR code asserts on that
       * (cuts.c). This case tests only the publication decision, so it separates no cuts. */
      check(SCIPsetSeparating(s, SCIP_PARAMSETTING_OFF, TRUE) == SCIP_OKAY);
   }
   SCIP_VAR *x[9];
   for (int i = 0; i < 9; ++i)
   {
      std::string name = "v" + std::to_string(i);
      check(SCIPcreateVarBasic(s, &x[i], name.c_str(), i == 8 ? -SCIPinfinity(s) : 0,
                               i == 8  ? SCIPinfinity(s)
                               : i < 4 ? 10
                                       : 1,
                               i == 8 || (kind == 6 && i == 4) ? 1 : 0,
                               i >= 4 && i < 8 ? SCIP_VARTYPE_BINARY : SCIP_VARTYPE_CONTINUOUS) == SCIP_OKAY);
      check(SCIPaddVar(s, x[i]) == SCIP_OKAY);
   }
   orderVars = x;
   auto linear = [&](int n, SCIP_VAR **vars, double *coefs, double lhs, double rhs)
   {
      SCIP_CONS *con = nullptr;
      check(SCIPcreateConsBasicLinear(s, &con, "row", n, vars, coefs, lhs, rhs) == SCIP_OKAY);
      check(SCIPaddCons(s, con) == SCIP_OKAY);
      if (kind == 4 && n == 3 && vars[2] == x[4])
      {
         SCIP_EVENTHDLR *event = nullptr;
         check(SCIPincludeEventhdlrBasic(s, &event, "change-source", "test replay refusal", unusedEvent,
                                        reinterpret_cast<SCIP_EVENTHDLRDATA *>(con)) == SCIP_OKAY);
         check(SCIPsetEventhdlrInitsol(s, event, changeSource) == SCIP_OKAY);
      }
      check(SCIPreleaseCons(s, &con) == SCIP_OKAY);
   };
   double ones[] = {1, 1, 1, 1};
   linear(4, x + 4, ones, 1, 1);
   int left[] = {0, 1, 2, 3}, right[] = {1, 0, 3, 2};
   for (int k = 0; k < 4; ++k)
   {
      SCIP_VAR *vars[] = {x[left[k]], x[right[k]], x[4 + k]};
      double a[] = {1, -1, 11};
      linear(3, vars, a, kind == 7 ? -20 : -SCIPinfinity(s), 10);
   }
   if (kind == 5)
   {
      double a[] = {1, 1};
      linear(2, x, a, -SCIPinfinity(s), 19);
   }
   std::vector<SCIP_EXPR *> terms;
   std::vector<double> coefficients;
   for (int i = 0; i < 9; ++i)
   {
      SCIP_EXPR *var = nullptr;
      check(SCIPcreateExprVar(s, &var, x[i], nullptr, nullptr) == SCIP_OKAY);
      if (i < 4)
      {
         SCIP_EXPR *square = nullptr;
         check(SCIPcreateExprPow(s, &square, var, 2, nullptr, nullptr) == SCIP_OKAY);
         terms.push_back(square);
         coefficients.push_back(3);
         terms.push_back(var);
         coefficients.push_back(kind == 1 ? 0 : -2);
      }
      else if (i == 8)
      {
         terms.push_back(var);
         coefficients.push_back(-1);
      }
      else
         check(SCIPreleaseExpr(s, &var) == SCIP_OKAY);
   }
   SCIP_EXPR *expression = nullptr;
   check(SCIPcreateExprSum(s, &expression, int(terms.size()), terms.data(), coefficients.data(), 7, nullptr,
                           nullptr) == SCIP_OKAY);
   SCIP_CONS *con = nullptr;
   check(SCIPcreateConsBasicNonlinear(s, &con, "objective", expression, -SCIPinfinity(s), 0) == SCIP_OKAY);
   check(SCIPaddCons(s, con) == SCIP_OKAY);
   check(SCIPreleaseCons(s, &con) == SCIP_OKAY);
   check(SCIPreleaseExpr(s, &expression) == SCIP_OKAY);
   for (auto &term : terms)
      check(SCIPreleaseExpr(s, &term) == SCIP_OKAY);
   SCIP_Bool enabled = TRUE;
   check(SCIPgetBoolParam(s, "presolving/rectanglelayouts/enabled", &enabled) == SCIP_OKAY && enabled);
   check(SCIPsetBoolParam(s, "presolving/rectanglelayouts/enabled", TRUE) == SCIP_OKAY);
   if (kind == 12)
   {
      /* The certified witness itself, stored before solving: it is the stored witness. */
      SCIP_SOL *start = nullptr;
      check(SCIPcreateOrigSol(s, &start, nullptr) == SCIP_OKAY);
      double point[] = {0, 1, 0.33333333333333304, 0.33333333333333304, 1, 0, 0, 0, 7.3333333333333339};
      for (int i = 0; i < 9; ++i)
         check(SCIPsetSolVal(s, start, x[i], point[i]) == SCIP_OKAY);
      SCIP_Bool stored = FALSE;
      check(SCIPaddSolFree(s, &start, &stored) == SCIP_OKAY && stored);
   }
   if (kind == 3 || kind == 8 || kind == 11)
   {
      SCIP_SOL *start = nullptr;
      check(SCIPcreateOrigSol(s, &start, nullptr) == SCIP_OKAY);
      /* Use the other axis so duplicate-solution refusal cannot mask a
       * missing incumbent guard when the configured epsilon is 1e-6. */
      /* Kind 11: binary64 22/3 lies below the optimum 22/3 by less than epsilon, and below the witness. */
      double point[] = {1.0 / 3, 1.0 / 3, 0, 1, 0, 0, 1, 0, kind == 11 ? 22.0 / 3 : 22.0 / 3 - 1e-7};
      for (int i = 0; i < 9; ++i)
         check(SCIPsetSolVal(s, start, x[i], point[i]) == SCIP_OKAY);
      SCIP_Bool accepted = FALSE, stored = FALSE;
      check(SCIPcheckSolOrig(s, start, &accepted, FALSE, TRUE) == SCIP_OKAY && accepted);
      check(SCIPaddSol(s, start, &stored) == SCIP_OKAY && stored);
      check(SCIPfreeSol(s, &start) == SCIP_OKAY);
   }
   if (kind == 16)
   {
      /* The first root attempt refuses, because the feature is off; the resumed root must not use the
       * certificate, although the feature is on again and no new presolve clears it. */
      check(SCIPpresolve(s) == SCIP_OKAY);
      check(messages.find("pending_certificate=1") != std::string::npos);
      check(SCIPsetBoolParam(s, "presolving/rectanglelayouts/enabled", FALSE) == SCIP_OKAY);
      check(SCIPsolve(s) == SCIP_OKAY);
      check(focused && SCIPgetNSols(s) == 0);
      check(messages.find("incumbent_submitted=0 bound_published=0") != std::string::npos);
      check(SCIPsetBoolParam(s, "presolving/rectanglelayouts/enabled", TRUE) == SCIP_OKAY);
      /* Lift the fixture's one-node limit: the interrupted attempt counted the root, so without this the
       * resumed solve stops at the node limit before the root is processed again. */
      check(SCIPsetLongintParam(s, "limits/nodes", -1) == SCIP_OKAY);
      check(SCIPsolve(s) == SCIP_OKAY);
      /* The resumed solve processed the root itself: it solved LPs and finished. */
      check(SCIPgetStatus(s) == SCIP_STATUS_OPTIMAL && SCIPgetNLPs(s) > 0);
      check(messages.find("bound_published=1") == std::string::npos);
      check(messages.find("acted=1") == std::string::npos);
      check(SCIPfreeTransform(s) == SCIP_OKAY);
      for (auto &v : x)
         check(SCIPreleaseVar(s, &v) == SCIP_OKAY);
      check(SCIPfree(&s) == SCIP_OKAY);
      return;
   }
   check(SCIPsolve(s) == SCIP_OKAY);
   if (kind == 14 || kind == 15)
   {
      check(focused && sawBest && !focusSawBest && bestBeforeNativeWork);
      /* The certified witness, coordinate for coordinate (kind 12 stores the same point). */
      double witness[] = {0, 1, 0.33333333333333304, 0.33333333333333304, 1, 0, 0, 0, 7.3333333333333339};
      for (int i = 0; i < 9; ++i)
         check(bestPoint[i] == witness[i]);
   }
   if (kind <= 2 || kind == 9 || kind == 12 || kind == 14 || kind == 15)
   {
      check(SCIPgetStatus(s) == SCIP_STATUS_OPTIMAL);
      double expected = kind == 1 ? 10 : 22.0 / 3 + (kind == 2 ? 13 : 0);
      check(std::abs(SCIPgetPrimalbound(s) - expected) < 1e-9);
      check(SCIPgetDualbound(s) <= SCIPgetPrimalbound(s) + 1e-9);
      check(messages.find("bound_published=1") != std::string::npos);
   }
   else
   {
      check(messages.find("bound_published=1") == std::string::npos);
      if (kind == 10 || kind == 11 || kind == 13)
      {
         check(messages.find("incumbent_submitted=1 bound_published=0") != std::string::npos);
         check(messages.find("applicable=1 acted=1") != std::string::npos);
      }
      else
         check(messages.find("acted=1") == std::string::npos);
      if (kind <= 4 || kind == 8)
      {
         check(messages.find("pending_certificate=1") != std::string::npos);
         check(messages.find("incumbent_submitted=0 bound_published=0") != std::string::npos);
      }
      else if (kind != 10 && kind != 11 && kind != 13)
         check(messages.find("applicable=0") != std::string::npos);
      if (kind == 3 || kind == 8)
         check(SCIPgetPrimalbound(s) < 22.0 / 3 - 1e-8);
   }
   check(SCIPfreeTransform(s) == SCIP_OKAY);
   check(SCIPsetBoolParam(s, "presolving/rectanglelayouts/enabled", FALSE) == SCIP_OKAY);
   check(SCIPsetIntParam(s, "presolving/maxrounds", 0) == SCIP_OKAY);
   check(SCIPsetLongintParam(s, "limits/nodes", 0) == SCIP_OKAY);
   messages.clear();
   check(SCIPsolve(s) == SCIP_OKAY);
   check(SCIPgetNNodes(s) == 0 && SCIPgetStatus(s) == SCIP_STATUS_NODELIMIT);
   check(messages.find("rectanglelayouts") == std::string::npos);
   for (auto &v : x)
      check(SCIPreleaseVar(s, &v) == SCIP_OKAY);
   check(SCIPfree(&s) == SCIP_OKAY);
}
int main()
{
   Problem p;
   p.n = 2;
   p.lo = {0, 0};
   p.hi = {38, 38};
   p.c = {1, 1};
   p.e = {20, 20};
   std::vector<Row> rows{{0, 1, 5}};
   Budget b(5);
   auto a = solve(p, rows, nullptr, b, 128);
   auto optimum = polish(p, rows, a.x, b);
   check(optimum.valid && optimum.optimum == 125 && a.lower <= 125);
   check(!feasible(p, rows, {Q(0), Q(5) - Q(1) / 10000000}));
   check(empty(p, {{0, 1, 40}}, b));
   check(!empty(p, {{0, 1, 38}}, b));
   Problem q;
   q.n = 1;
   q.lo = {0};
   q.hi = {1};
   q.c = {3};
   q.e = {-2};
   auto aq = solve(q, {}, nullptr, b);
   auto exact = polish(q, {}, aq.x, b);
   check(exact.valid && exact.optimum == -Q(1) / 3);
   auto x = rounded(q, {}, exact);
   Q v = value(q, {Q(x[0])});
   check(v > exact.optimum && precisionGap(exact.optimum, v, 1e-9));
   check(!precisionGap(0, Q(1) / 10000000000, 1e-12));
   check(!precisionGap(0, Q(2) / 1000000000, 1e-6));
   check(!precisionGap(1, 0, 1e-9));
   check(incumbentBelow(1, Q(1) - Q(1e-7), 1e-6));
   check(!incumbentBelow(1, Q(1) - Q(1e-9), 1e-6));
   check(incumbentBelow(1, Q(1) - Q(1e-9) - Q(1e-12), 1e-6));
   check(incumbentBelow(1, Q(1) - Q(1e-10), 1e-12));
   /* A native accepted near-boundary point is still not exactly feasible. */
   SCIP *s = nullptr;
   check(SCIPcreate(&s) == SCIP_OKAY);
   check(SCIPincludeDefaultPlugins(s) == SCIP_OKAY);
   check(SCIPcreateProbBasic(s, "boundary") == SCIP_OKAY);
   SCIP_VAR *z = nullptr;
   check(SCIPcreateVarBasic(s, &z, "z", 0, 10, 0, SCIP_VARTYPE_CONTINUOUS) == SCIP_OKAY);
   check(SCIPaddVar(s, z) == SCIP_OKAY);
   SCIP_CONS *c = nullptr;
   double coef = 1;
   check(SCIPcreateConsBasicLinear(s, &c, "row", 1, &z, &coef, 5, SCIPinfinity(s)) == SCIP_OKAY);
   check(SCIPaddCons(s, c) == SCIP_OKAY);
   SCIP_SOL *sol = nullptr;
   check(SCIPcreateOrigSol(s, &sol, nullptr) == SCIP_OKAY);
   check(SCIPsetSolVal(s, sol, z, 5 - 1e-7) == SCIP_OKAY);
   SCIP_Bool accepted = FALSE;
   check(SCIPcheckSolOrig(s, sol, &accepted, FALSE, TRUE) == SCIP_OKAY);
   check(accepted);
   check(!feasible(p, rows, {Q(0), Q(5 - 1e-7)}));
   SCIPfreeSol(s, &sol);
   SCIPreleaseCons(s, &c);
   SCIPreleaseVar(s, &z);
   SCIPfree(&s);
   Problem cover;
   cover.n = 4;
   cover.c = {3, 3, 3, 3};
   cover.e = {-2, -2, -2, -2};
   cover.lo = {0, 0, 0, 0};
   cover.hi = {10, 10, 10, 10};
   cover.constant = 7;
   cover.groups.push_back({{{0, 1, 1}, {1, 0, 1}, {2, 3, 1}, {3, 2, 1}}});
   Budget budget(5);
   auto answer = search(cover, budget);
   check(answer.complete && answer.haspoint && answer.lower == Q(22) / 3);
   Budget interrupted(5);
   interrupted.stopped = []() { return true; };
   check(!search(cover, interrupted).complete);
   for (int kind = 0; kind < 17; ++kind)
      nativeLayout(kind);
   return 0;
}
