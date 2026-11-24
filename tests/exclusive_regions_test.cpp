/* Standalone feature checks; no Criterion/GMP build is required.
 * Build target: unittest-exclusive-regions. Run through agent-tools/solver.sh. */
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/exclusive_regions.hpp"
#include "scip/expr_pow.h"
#include "scip/expr_sum.h"
#include "scip/expr_var.h"
#include "scip/pub_message.h"
#include "scip/pub_prop.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <cstdio>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
using namespace exclusive_regions;
static void verify(bool ok)
{
   if (!ok)
      throw std::runtime_error("feature contract failed");
}
static void call(SCIP_RETCODE code)
{
   if (code != SCIP_OKAY)
      throw std::runtime_error("SCIP API failure");
}
static void row(SCIP *s, const char *name, std::vector<SCIP_VAR *> vars, std::vector<double> coef, double lo,
                double hi)
{
   SCIP_CONS *c = nullptr;
   call(SCIPcreateConsBasicLinear(s, &c, name, static_cast<int>(vars.size()), vars.data(), coef.data(), lo,
                                  hi));
   call(SCIPaddCons(s, c));
   call(SCIPreleaseCons(s, &c));
}
static SCIP_VAR *variable(SCIP *s, const char *name, SCIP_VARTYPE type, double upper, double obj = 0)
{
   SCIP_VAR *v = nullptr;
   call(SCIPcreateVarBasic(s, &v, name, 0, upper, obj, type));
   call(SCIPaddVar(s, v));
   return v;
}
static SCIP_DECL_MESSAGEINFO(collect_message)
{
   (void)file;
   if (msg)
      *reinterpret_cast<std::string *>(SCIPmessagehdlrGetData(messagehdlr)) += msg;
}
static void rejected_dense_equality(bool grid)
{
   SCIP *s = nullptr;
   call(SCIPcreate(&s));
   call(SCIPincludeDefaultPlugins(s));
   call(SCIPcreateProbBasic(s, "dense equality budget"));
   std::string messages;
   SCIP_MESSAGEHDLR *handler = nullptr;
   call(SCIPmessagehdlrCreate(&handler, FALSE, nullptr, FALSE, collect_message, collect_message,
                              collect_message, nullptr, reinterpret_cast<SCIP_MESSAGEHDLRDATA *>(&messages)));
   call(SCIPsetMessagehdlr(s, handler));
   call(SCIPmessagehdlrRelease(&handler));
   call(SCIPsetIntParam(s, "presolving/maxrounds", 0));
   call(SCIPsetIntParam(s, "misc/usesymmetry", 0));
   call(SCIPsetHeuristics(s, SCIP_PARAMSETTING_OFF, TRUE));
   call(SCIPsetSeparating(s, SCIP_PARAMSETTING_OFF, TRUE));
   call(SCIPsetBoolParam(s, "presolving/exclusiveregions/enabled", TRUE));
   call(SCIPsetRealParam(s, "limits/time", 10));
   call(SCIPsetLongintParam(s, "limits/nodes", 1));
   std::vector<SCIP_VAR *> all, continuous;
   std::vector<double> coefficients;
   for (int j = 0; j < 5000; ++j)
   {
      SCIP_VAR *v = nullptr;
      call(SCIPcreateVarBasic(s, &v, "continuous", -1, 1, j == 0 ? 1 : 0, SCIP_VARTYPE_CONTINUOUS));
      call(SCIPaddVar(s, v));
      all.push_back(v);
      continuous.push_back(v);
      coefficients.push_back(1);
   }
   row(s, "dense equality", continuous, coefficients, 0, 0);
   if (grid)
   {
      SCIP_VAR *z[2][3];
      for (int i = 0; i < 2; ++i)
      {
         for (int a = 0; a < 3; ++a)
         {
            z[i][a] = variable(s, "selector", SCIP_VARTYPE_BINARY, 1);
            all.push_back(z[i][a]);
         }
         row(s, "one hot", {z[i][0], z[i][1], z[i][2]}, {1, 1, 1}, 1, 1);
      }
      for (int a = 0; a < 3; ++a)
         row(s, "capacity", {z[0][a], z[1][a]}, {1, 1}, -SCIPinfinity(s), 1);
   }
   else
      all.push_back(variable(s, "selector", SCIP_VARTYPE_BINARY, 1));
   call(SCIPsolve(s));
   std::string prefix = "[feature] name=exclusive-region-points applicable=0 acted=0 seconds=";
   size_t marker = messages.find(prefix);
   verify(marker != std::string::npos);
   double seconds = std::stod(messages.substr(marker + prefix.size()));
   // Deterministic work bounds the gate; the 5 s wall clock is a backstop.
   // This tighter regression guard catches the former 1.7 s quadratic scan.
   verify(seconds < 0.3);
   verify(messages.find("refusal=work/deadline") != std::string::npos ||
          messages.find(grid ? "refusal=complete selected ball grid" : "refusal=binary grid") !=
              std::string::npos);
   int restarts = 0;
   call(SCIPgetIntParam(s, "presolving/maxrestarts", &restarts));
   verify(restarts == -1);
   verify(!SCIPisParamFixed(s, "numerics/epsilon"));
   std::printf("dense equality refusal grid=%d seconds=%.9f\n", grid ? 1 : 0, seconds);
   for (SCIP_VAR *v : all)
      call(SCIPreleaseVar(s, &v));
   call(SCIPfree(&s));
}
static void rejected_implicit_file(bool joint)
{
   SCIP *s = nullptr;
   call(SCIPcreate(&s));
   call(SCIPincludeDefaultPlugins(s));
   std::string messages;
   SCIP_MESSAGEHDLR *handler = nullptr;
   call(SCIPmessagehdlrCreate(&handler, FALSE, nullptr, FALSE, collect_message, collect_message,
                              collect_message, nullptr, reinterpret_cast<SCIP_MESSAGEHDLRDATA *>(&messages)));
   call(SCIPsetMessagehdlr(s, handler));
   call(SCIPmessagehdlrRelease(&handler));
   call(SCIPsetBoolParam(s, "reading/dynamicconss", FALSE));
   call(SCIPsetIntParam(s, "presolving/maxrounds", 0));
   call(SCIPsetHeuristics(s, SCIP_PARAMSETTING_OFF, TRUE));
   call(SCIPsetSeparating(s, SCIP_PARAMSETTING_OFF, TRUE));
   call(SCIPsetBoolParam(s, "presolving/exclusiveregions/enabled", TRUE));
   call(SCIPsetRealParam(s, "limits/time", 10));
   call(SCIPsetBoolParam(s, "presolving/exclusiveregions/joint", joint));
   call(SCIPreadProb(s, EXCLUSIVE_REGION_TEST_CIP, nullptr));
   SCIP_VAR *z = SCIPfindVar(s, "z00");
   verify(z && SCIPvarGetType(z) == SCIP_VARTYPE_CONTINUOUS && SCIPvarIsBinary(z));
   call(SCIPsolve(s));
   verify(SCIPgetStatus(s) == SCIP_STATUS_OPTIMAL && std::abs(SCIPgetPrimalbound(s)) < 1e-12);
   verify(messages.find("refusal=binary grid") != std::string::npos);
   verify(messages.find("applicable=0 acted=0") != std::string::npos);
   // With the switch on, a refused gate still reports the joint stage as not applicable.
   verify((messages.find("[feature] name=exclusive-region-joint applicable=0 acted=0") != std::string::npos) ==
          joint);
   verify(joint || messages.find("exclusive-region-joint") == std::string::npos);
   call(SCIPfree(&s));
}
static SCIP_DECL_PROPEXEC(stop_before_lp)
{
   *reinterpret_cast<bool *>(SCIPpropGetData(prop)) = true;
   *result = SCIP_DIDNOTFIND;
   SCIP_CALL(SCIPinterruptSolve(scip));
   return SCIP_OKAY;
}
enum class PublicationCase
{
   Normal,
   Initial,
   Later,
   NearCutoff,
   ChangedEpsilon,
   Resume,
   ResumeFixed
};
static void model(bool enabled, bool scaled, bool aggregated, double weight = 1, double offset = 0,
                  bool contradict = false, bool lower = false, bool dynamic = false, bool overflow = false,
                  PublicationCase scenario = PublicationCase::Normal)
{
   SCIP *s = nullptr;
   call(SCIPcreate(&s));
   call(SCIPincludeDefaultPlugins(s));
   call(SCIPcreateProbBasic(s, "region certificate contract"));
   call(SCIPsetIntParam(s, "display/verblevel", 0));
   call(SCIPsetIntParam(s, "presolving/maxrounds", aggregated ? -1 : 0));
   call(SCIPsetHeuristics(s, SCIP_PARAMSETTING_OFF, TRUE));
   call(SCIPsetSeparating(s, SCIP_PARAMSETTING_OFF, TRUE));
   call(SCIPsetLongintParam(s, "limits/nodes", 1));
   call(SCIPsetRealParam(s, "limits/time", 10));
   call(SCIPsetBoolParam(s, "presolving/exclusiveregions/enabled", enabled));
   bool resume = scenario == PublicationCase::Resume || scenario == PublicationCase::ResumeFixed;
   bool epsilonwasfixed = scenario == PublicationCase::ResumeFixed;
   if (resume)
      call(SCIPsetLongintParam(s, "limits/nodes", 100));
   if (epsilonwasfixed)
      call(SCIPfixParam(s, "numerics/epsilon"));
   std::string messages;
   if (scenario != PublicationCase::Normal)
   {
      SCIP_MESSAGEHDLR *handler = nullptr;
      call(SCIPmessagehdlrCreate(&handler, FALSE, nullptr, FALSE, collect_message, collect_message,
                                 collect_message, nullptr,
                                 reinterpret_cast<SCIP_MESSAGEHDLRDATA *>(&messages)));
      call(SCIPsetMessagehdlr(s, handler));
      call(SCIPmessagehdlrRelease(&handler));
   }
   bool stopped = false;
   if (scenario != PublicationCase::Normal)
   {
      SCIP_PROP *stopper = nullptr;
      call(SCIPincludePropBasic(s, &stopper, "stop-before-lp", "check paid publication before ordinary LP",
                                999999, 0, FALSE, SCIP_PROPTIMING_BEFORELP, stop_before_lp,
                                reinterpret_cast<SCIP_PROPDATA *>(&stopped)));
   }
   if (scenario != PublicationCase::Normal)
   {
      if (!resume)
         weight = 1e-8;
      call(SCIPsetBoolParam(s, "misc/scaleobj", FALSE));
   }
   if (scenario == PublicationCase::NearCutoff)
      call(SCIPsetObjlimit(s, 8.5e-9));
   call(SCIPaddOrigObjoffset(s, offset));
   SCIP_VAR *x[2], *z[2][3];
   std::vector<SCIP_VAR *> all;
   for (int i = 0; i < 2; ++i)
   {
      char name[32];
      std::snprintf(name, sizeof(name), "position_%d", i);
      x[i] = variable(s, name, SCIP_VARTYPE_CONTINUOUS, 10);
      all.push_back(x[i]);
      for (int a = 0; a < 3; ++a)
      {
         std::snprintf(name, sizeof(name), "assignment_%d_%d", i, a);
         z[i][a] = variable(s, name, SCIP_VARTYPE_BINARY, 1);
         all.push_back(z[i][a]);
      }
      double factor = scaled ? 2. : 1.;
      row(s, "one hot", {z[i][0], z[i][1], z[i][2]}, {factor, factor, factor}, factor, factor);
   }
   for (int a = 0; a < 3; ++a)
      row(s, "capacity", {z[0][a], z[1][a]}, {1, 1}, -SCIPinfinity(s), 1);
   SCIP_VAR *t = variable(s, "distance", SCIP_VARTYPE_CONTINUOUS, 10, weight);
   all.push_back(t);
   row(s, "positive epigraph", {x[0], x[1], t}, {1, -1, -1}, -SCIPinfinity(s), 0);
   row(s, "negative epigraph", {x[0], x[1], t}, {-1, 1, -1}, -SCIPinfinity(s), 0);
   if (aggregated)
   {
      SCIP_VAR *alias = variable(s, "carrier alias", SCIP_VARTYPE_CONTINUOUS, 20);
      all.push_back(alias);
      row(s, "aggregated carrier", {alias, t}, {1, -2}, 0, 0);
   }
   const double centers[3] = {2, 5, 9};
   for (int i = 0; i < 2; ++i)
      for (int a = 0; a < 3; ++a)
      {
         SCIP_EXPR *v = nullptr, *shift = nullptr, *square = nullptr, *y = nullptr, *body = nullptr;
         SCIP_CONS *c = nullptr;
         call(SCIPcreateExprVar(s, &v, x[i], nullptr, nullptr));
         double unit = 1;
         call(SCIPcreateExprSum(s, &shift, 1, &v, &unit, -centers[a], nullptr, nullptr));
         call(SCIPcreateExprPow(s, &square, shift, 2, nullptr, nullptr));
         call(SCIPcreateExprVar(s, &y, z[i][a], nullptr, nullptr));
         SCIP_EXPR *children[2] = {square, y};
         double coeff[2] = {1, 200};
         if (lower)
         {
            coeff[0] = -1;
            coeff[1] = -200;
         }
         call(SCIPcreateExprSum(s, &body, 2, children, coeff, 0, nullptr, nullptr));
         call(SCIPcreateConsBasicNonlinear(s, &c, "selected ball", body, lower ? -201 : -SCIPinfinity(s),
                                           lower ? SCIPinfinity(s) : 201));
         if (dynamic)
            call(SCIPsetConsDynamic(s, c, TRUE));
         call(SCIPaddCons(s, c));
         call(SCIPreleaseCons(s, &c));
         for (SCIP_EXPR **e : {&body, &y, &square, &shift, &v})
            call(SCIPreleaseExpr(s, e));
      }
   auto point = [&](double delta, double selector = 1., double slack = 0.)
   {
      SCIP_SOL *sol = nullptr;
      if (SCIPgetStage(s) == SCIP_STAGE_PROBLEM)
         call(SCIPcreateOrigSol(s, &sol, nullptr));
      else
         call(SCIPcreateSol(s, &sol, nullptr));
      for (SCIP_VAR *v : all)
         call(SCIPsetSolVal(s, sol, v, 0));
      call(SCIPsetSolVal(s, sol, x[0], 3 + delta));
      call(SCIPsetSolVal(s, sol, x[1], 4 - delta));
      call(SCIPsetSolVal(s, sol, z[0][0], selector));
      call(SCIPsetSolVal(s, sol, z[1][1], selector));
      call(SCIPsetSolVal(s, sol, t, 1 - 2 * delta - slack));
      return sol;
   };
   if (scenario == PublicationCase::Initial || resume)
   {
      SCIP_SOL *sol = point(0.);
      SCIP_Bool stored = FALSE;
      call(SCIPaddSol(s, sol, &stored));
      verify(stored);
      call(SCIPfreeSol(s, &sol));
   }
   call(SCIPsolve(s));
   if (scenario != PublicationCase::Normal)
      verify(stopped);
   // A valid tolerance-paid floor stays below the exact optimum 1.
   double bound = SCIPgetDualbound(s);
   verify(!std::isfinite(bound) || bound <= weight + offset + 1e-9);
   if (resume)
   {
      verify(SCIPgetStatus(s) == SCIP_STATUS_USERINTERRUPT && SCIPgetNLPIterations(s) == 0);
      verify(SCIPgetPrimalbound(s) == weight + offset);
      verify(SCIPisParamFixed(s, "numerics/epsilon") == (enabled || epsilonwasfixed));
      double epsilon = SCIPepsilon(s);
      SCIP_RETCODE code = SCIPsetRealParam(s, "numerics/epsilon", 1e-3);
      if (enabled || epsilonwasfixed)
         verify(code == SCIP_PARAMETERWRONGVAL && SCIPepsilon(s) == epsilon);
      else
      {
         call(code);
         verify(SCIPepsilon(s) == 1e-3);
      }
      stopped = false;
      call(SCIPsolve(s));
      verify(stopped && SCIPgetStatus(s) == SCIP_STATUS_USERINTERRUPT);
      verify(SCIPgetNLPIterations(s) == 0 && SCIPgetDualbound(s) == bound);
      verify(!enabled || bound > .9 * weight + offset);
      call(SCIPfreeTransform(s));
      verify(SCIPisParamFixed(s, "numerics/epsilon") == epsilonwasfixed);
      if (!epsilonwasfixed)
         call(SCIPsetRealParam(s, "numerics/epsilon", epsilon));
      std::printf("existing-incumbent resume enabled=%d originally_fixed=%d stays interrupted\n",
                  enabled ? 1 : 0, epsilonwasfixed ? 1 : 0);
   }
   if (!resume && enabled && !aggregated && !dynamic && !overflow && scenario != PublicationCase::NearCutoff)
   {
      verify(bound > (scenario == PublicationCase::Normal ? .9 : .7) * weight + offset);
      int restarts = -1;
      call(SCIPgetIntParam(s, "presolving/maxrestarts", &restarts));
      verify(restarts == 0);
      verify(SCIPisParamFixed(s, "numerics/epsilon"));
      // An accepted point outside the exact selected balls must remain above
      // the paid floor. This tests the native row check, not just the formula.
      SCIP_SOL *sol = point(1e-7);
      SCIP_Bool feasible = FALSE;
      call(SCIPcheckSol(s, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
      verify(feasible && bound <= SCIPgetSolOrigObj(s, sol));
      call(SCIPfreeSol(s, &sol));
      if (scenario == PublicationCase::Normal && !contradict)
      {
         double selector = std::nextafter(1. - SCIPfeastol(s), 1.);
         double slack = SCIPfeastol(s) - 8 * std::numeric_limits<double>::epsilon();
         auto accepted = [&](double delta)
         {
            SCIP_SOL *trial = point(delta, selector, slack);
            SCIP_Bool ok = FALSE;
            call(SCIPcheckSol(s, trial, FALSE, TRUE, TRUE, TRUE, TRUE, &ok));
            call(SCIPfreeSol(s, &trial));
            return ok;
         };
         double lo = 0, hi = .01;
         verify(accepted(lo) && !accepted(hi));
         for (int j = 0; j < 60; ++j)
         {
            double mid = (lo + hi) / 2;
            if (mid == lo || mid == hi)
               break;
            if (accepted(mid))
               lo = mid;
            else
               hi = mid;
         }
         verify(accepted(lo) && !accepted(hi));
         sol = point(lo, selector, slack);
         verify(bound <= SCIPgetSolOrigObj(s, sol));
         call(SCIPfreeSol(s, &sol));
      }
      if (scenario == PublicationCase::Initial || scenario == PublicationCase::Later ||
          scenario == PublicationCase::ChangedEpsilon)
      {
         verify(SCIPgetStatus(s) != SCIP_STATUS_OPTIMAL);
         double cutoff = SCIPgetCutoffbound(s);
         if (scenario != PublicationCase::Initial)
         {
            if (scenario == PublicationCase::ChangedEpsilon)
            {
               double epsilon = SCIPepsilon(s);
               verify(SCIPsetRealParam(s, "numerics/epsilon", 1e-7) == SCIP_PARAMETERWRONGVAL);
               verify(SCIPepsilon(s) == epsilon);
            }
            sol = point(0.);
            SCIP_Bool stored = FALSE;
            SCIP_RETCODE code = SCIPaddSol(s, sol, &stored);
            call(code);
            verify(stored && !SCIPisGE(s, bound, SCIPgetCutoffbound(s)));
            call(SCIPfreeSol(s, &sol));
         }
         else
            verify(!SCIPisGE(s, bound, cutoff));
      }
      if (contradict)
      {
         // Deliberately bypass feasibility with the unchecked native admission
         // API. A later contradiction must fail, never produce a claimed solve.
         call(SCIPcreateSol(s, &sol, nullptr));
         for (SCIP_VAR *v : all)
            call(SCIPsetSolVal(s, sol, v, 0));
         SCIP_Bool stored = FALSE;
         call(SCIPaddSol(s, sol, &stored));
         verify(stored && SCIPsolve(s) == SCIP_INVALIDDATA && SCIPgetStatus(s) == SCIP_STATUS_UNKNOWN);
         call(SCIPfreeSol(s, &sol));
      }
      call(SCIPfreeTransform(s));
      call(SCIPgetIntParam(s, "presolving/maxrestarts", &restarts));
      verify(restarts == -1);
      verify(!SCIPisParamFixed(s, "numerics/epsilon"));
   }
   if (scenario == PublicationCase::NearCutoff)
      verify(messages.find("refusal=paid bound near cutoff") != std::string::npos);
   if (dynamic || overflow || scenario == PublicationCase::NearCutoff)
   {
      int restarts = 0;
      call(SCIPgetIntParam(s, "presolving/maxrestarts", &restarts));
      verify(restarts == -1);
      verify(!SCIPisParamFixed(s, "numerics/epsilon"));
   }
   for (SCIP_VAR *v : all)
      call(SCIPreleaseVar(s, &v));
   call(SCIPfree(&s));
}
/* Three objects and three unit regions on a line, centered at 1, 6 and 11. The pair
 * floors sum to 3 + 3 + 8 = 14, but one position per region forces 2(x_3 - x_1) >= 16,
 * which is also the optimum. Only the joint stage can raise the floor above 14.
 * A positive jointwork limits the joint stage's work units, to interrupt it. */
static double line_model(bool joint, int jointwork = 0)
{
   SCIP *s = nullptr;
   call(SCIPcreate(&s));
   call(SCIPincludeDefaultPlugins(s));
   call(SCIPcreateProbBasic(s, "joint region certificate"));
   std::string messages;
   SCIP_MESSAGEHDLR *handler = nullptr;
   call(SCIPmessagehdlrCreate(&handler, FALSE, nullptr, FALSE, collect_message, collect_message,
                              collect_message, nullptr, reinterpret_cast<SCIP_MESSAGEHDLRDATA *>(&messages)));
   call(SCIPsetMessagehdlr(s, handler));
   call(SCIPmessagehdlrRelease(&handler));
   call(SCIPsetIntParam(s, "presolving/maxrounds", 0));
   call(SCIPsetHeuristics(s, SCIP_PARAMSETTING_OFF, TRUE));
   call(SCIPsetSeparating(s, SCIP_PARAMSETTING_OFF, TRUE));
   call(SCIPsetLongintParam(s, "limits/nodes", 1));
   call(SCIPsetRealParam(s, "limits/time", 10));
   call(SCIPsetBoolParam(s, "presolving/exclusiveregions/joint", joint));
   if (jointwork > 0)
      call(SCIPsetIntParam(s, "presolving/exclusiveregions/jointwork", jointwork));
   const int n = 3;
   const double centers[n] = {1, 6, 11};
   SCIP_VAR *x[n], *z[n][n];
   std::vector<SCIP_VAR *> all;
   for (int i = 0; i < n; ++i)
   {
      char name[32];
      std::snprintf(name, sizeof(name), "position_%d", i);
      x[i] = variable(s, name, SCIP_VARTYPE_CONTINUOUS, 12);
      all.push_back(x[i]);
      for (int a = 0; a < n; ++a)
      {
         std::snprintf(name, sizeof(name), "assignment_%d_%d", i, a);
         z[i][a] = variable(s, name, SCIP_VARTYPE_BINARY, 1);
         all.push_back(z[i][a]);
      }
      row(s, "one hot", {z[i][0], z[i][1], z[i][2]}, {1, 1, 1}, 1, 1);
   }
   for (int a = 0; a < n; ++a)
      row(s, "capacity", {z[0][a], z[1][a], z[2][a]}, {1, 1, 1}, -SCIPinfinity(s), 1);
   for (int i = 0; i < n; ++i)
      for (int j = i + 1; j < n; ++j)
      {
         SCIP_VAR *t = variable(s, "distance", SCIP_VARTYPE_CONTINUOUS, 12, 1);
         all.push_back(t);
         row(s, "positive epigraph", {x[i], x[j], t}, {1, -1, -1}, -SCIPinfinity(s), 0);
         row(s, "negative epigraph", {x[i], x[j], t}, {-1, 1, -1}, -SCIPinfinity(s), 0);
      }
   for (int i = 0; i < n; ++i)
      for (int a = 0; a < n; ++a)
      {
         SCIP_EXPR *v = nullptr, *shift = nullptr, *square = nullptr, *y = nullptr, *body = nullptr;
         SCIP_CONS *c = nullptr;
         call(SCIPcreateExprVar(s, &v, x[i], nullptr, nullptr));
         double unit = 1;
         call(SCIPcreateExprSum(s, &shift, 1, &v, &unit, -centers[a], nullptr, nullptr));
         call(SCIPcreateExprPow(s, &square, shift, 2, nullptr, nullptr));
         call(SCIPcreateExprVar(s, &y, z[i][a], nullptr, nullptr));
         SCIP_EXPR *children[2] = {square, y};
         double coeff[2] = {1, 200};
         call(SCIPcreateExprSum(s, &body, 2, children, coeff, 0, nullptr, nullptr));
         call(SCIPcreateConsBasicNonlinear(s, &c, "selected ball", body, -SCIPinfinity(s), 201));
         call(SCIPaddCons(s, c));
         call(SCIPreleaseCons(s, &c));
         for (SCIP_EXPR **e : {&body, &y, &square, &shift, &v})
            call(SCIPreleaseExpr(s, e));
      }
   call(SCIPsolve(s));
   double bound = SCIPgetDualbound(s);
   verify(messages.find("name=exclusive-region-points applicable=1 acted=1") != std::string::npos);
   verify(bound <= 16);
   if (joint && jointwork > 0)
   {
      // The interrupted joint stage keeps the pair bound and reports no action.
      verify(messages.find("[feature] name=exclusive-region-joint applicable=1 acted=0") != std::string::npos);
      verify(messages.find("complete=0") != std::string::npos);
   }
   else if (joint)
   {
      verify(bound > 15.9);
      verify(messages.find("[feature] name=exclusive-region-joint applicable=1 acted=1") != std::string::npos);
      verify(messages.find("complete=1") != std::string::npos);
   }
   else
   {
      verify(bound > 13.9 && bound <= 14);
      verify(messages.find("exclusive-region-joint") == std::string::npos);
   }
   std::printf("three-region line joint=%d jointwork=%d bound=%.9g\n", joint ? 1 : 0, jointwork, bound);
   for (SCIP_VAR *v : all)
      call(SCIPreleaseVar(s, &v));
   call(SCIPfree(&s));
   return bound;
}
int main()
{
   verify(Q(0.1) * 10 != 1);
   verify(floorint(Q(-3) / 2) == -2);
   Q q = Q(7) / 13, root = sqrtup(q);
   verify(root * root >= q);
   SCIP *comparison = nullptr;
   call(SCIPcreate(&comparison));
   for (double side : {-10000., -1., 0., 1., 10000.})
   {
      double lo = side, hi = side + 4 * SCIPfeastol(comparison) * std::max(1., std::abs(side));
      for (int j = 0; j < 80; ++j)
      {
         double mid = lo + (hi - lo) / 2;
         if (mid == lo || mid == hi)
            break;
         if (SCIPisFeasLE(comparison, mid, side))
            lo = mid;
         else
            hi = mid;
      }
      verify(number(lo) - number(side) <= relative_allowance(number(side), number(SCIPfeastol(comparison))));
   }
   call(SCIPfree(&comparison));
   Work w(1);
   Ball a{{Q(0)}, Q(1)}, b{{Q(5)}, Q(1)};
   Q value = pairfloor(a, b, {Q(2)}, w);
   verify(value <= 6 && value > Q(599999) / 100000);
   bool invalid = false;
   try
   {
      pairfloor(Ball{{Q(0)}, Q(-1)}, b, {Q(1)}, w);
   }
   catch (const Refusal &)
   {
      invalid = true;
   }
   verify(invalid);
   std::vector<std::vector<Q>> cost(4, std::vector<Q>(4));
   for (int i = 0; i < 4; ++i)
      for (int j = 0; j < 4; ++j)
         cost[i][j] = std::abs(i - j);
   Cover full = subsetfloor(cost, 2, w);
   verify(full.floor == 1);
   Work interrupted(1);
   interrupted.count = 1000000 - 100;
   Cover partial = subsetfloor(cost, 2, interrupted);
   verify(partial.floor <= 1 && partial.expansions < full.expansions);
   bool refused = false;
   try
   {
      subsetfloor(cost, 5, w);
   }
   catch (const Refusal &)
   {
      refused = true;
   }
   verify(refused);
   // Joint certificates: any clipped proposal is a lower bound on the joint optimum,
   // and refinement from the pair vectors reaches it on the three-region line.
   {
      Work jw(10);
      std::vector<Ball> line{{{Q(1)}, Q(1)}, {{Q(6)}, Q(1)}, {{Q(11)}, Q(1)}};
      std::vector<std::vector<std::vector<double>>> edges(3, std::vector<std::vector<double>>(3));
      Q pairs = 0;
      for (int i = 0; i < 3; ++i)
         for (int j = i + 1; j < 3; ++j)
         {
            std::vector<Q> s;
            pairs += pairfloor(line[i], line[j], {Q(1)}, jw, &s);
            edges[i][j] = {s[0].convert_to<double>()};
         }
      // With exact support functions the pair vectors already dominate the pair sum.
      verify(pairs <= 14 && jointfloor(line, {Q(1)}, edges, jw) >= pairs);
      for (double u : {-3., -1., -.5, 0., .25, 1., 7.})
         for (double v : {-2., -1., 0., .5, 1.})
         {
            auto trial = edges;
            trial[0][1][0] = u;
            trial[1][2][0] = v;
            trial[0][2][0] = u * v;
            verify(jointfloor(line, {Q(1)}, trial, jw) <= 16);
         }
      std::vector<std::vector<std::vector<double>>> zero(3, std::vector<std::vector<double>>(3, {0.}));
      verify(jointfloor(line, {Q(1)}, zero, jw) == 0);
      Q joint = jointrefine(line, {Q(1)}, zero, 64, jw);
      verify(joint <= 16 && joint > Q(159) / 10);
      // A leaf certificate raises records; the cover is their exact minimum.
      Cover raised = subsetfloor(cost, 2, jw, [](const std::vector<int> &T) { return Q(T[1] - T[0] + 1); });
      verify(raised.complete && raised.floor == 2 && raised.leaves >= 1);
      // A refusing leaf keeps the leaf in the cover: the bound stays at most the pair floor.
      Cover kept = subsetfloor(cost, 2, jw, [](const std::vector<int> &) -> Q { throw Refusal("work/deadline"); });
      verify(!kept.complete && kept.floor <= full.floor);
   }
   double pairs = line_model(false);
   line_model(true);
   verify(line_model(true, 1) == pairs);
   model(true, false, false);
   model(true, true, false);
   model(true, true, true);
   model(false, false, false);
   model(true, true, false, .25, 7);
   model(true, false, false, 1, 0, true);
   model(true, false, false, 1, 0, false, true);
   model(true, false, false, 1, 0, false, false, true);
   model(true, false, false, 1, 1e20, false, false, false, true);
   rejected_dense_equality(false);
   rejected_dense_equality(true);
   rejected_implicit_file(false);
   rejected_implicit_file(true);
   for (PublicationCase scenario : {PublicationCase::Initial, PublicationCase::Later,
                                    PublicationCase::NearCutoff, PublicationCase::ChangedEpsilon})
      model(true, false, false, 1, 0, false, false, false, false, scenario);
   for (PublicationCase scenario : {PublicationCase::Resume, PublicationCase::ResumeFixed})
      for (bool enabled : {false, true})
         model(enabled, false, false, 1, 0, false, false, false, false, scenario);
   std::puts("exclusive-region certificate and native row checks passed");
   return 0;
}
