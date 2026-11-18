/* Written-perspective supports preserve source checks and clean restart cuts. */
#include "blockmemshell/memory.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <criterion/criterion.h>
#include <string.h>

typedef struct
{
   int checked;
   int restart;
   int requested;
   int restarted;
   int injected;
   int scaled;
   int dropped;
} Context;

static SCIP_DECL_PRESOLINITPRE(observeInitpre)
{
   Context *ctx = (Context *)SCIPpresolGetData(presol);
   if (ctx->restart && SCIPgetNRuns(scip) >= 2)
   {
      SCIP_CONS *stale;
      SCIP_VAR *x;
      SCIP_Real a = 1.0;
      SCIP_CALL(SCIPgetTransformedVar(scip, SCIPfindVar(scip, "x"), &x));
      /* A converted cut whose context ended must never propagate. */
      SCIP_CALL(SCIPcreateConsLinear(scip, &stale, "onoffhull_0_F_restart_1", 1, &x, &a,
                                     -SCIPinfinity(scip), -1.5, TRUE, TRUE, FALSE, FALSE,
                                     TRUE, FALSE, FALSE, FALSE, TRUE, FALSE));
      SCIP_CALL(SCIPaddCons(scip, stale));
      SCIP_CALL(SCIPreleaseCons(scip, &stale));
      ++ctx->injected;
   }
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLEXEC(observePresolve)
{
   Context *ctx = (Context *)SCIPpresolGetData(presol);
   *result = SCIP_DIDNOTRUN;
   if (SCIPgetNRuns(scip) >= 2)
   {
      SCIP_CONS *stale = SCIPfindCons(scip, "onoffhull_0_F_restart_1");
      SCIP_VAR *x;
      cr_assert(stale == NULL || SCIPconsIsDeleted(stale));
      SCIP_CALL(SCIPgetTransformedVar(scip, SCIPfindVar(scip, "x"), &x));
      cr_assert_gt(SCIPvarGetUbGlobal(x), -1.0);
      ++ctx->restarted;
   }
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXEC(observeLP)
{
   Context *ctx = (Context *)SCIPeventhdlrGetData(eventhdlr);
   SCIP_SOL *point;
   SCIP_Bool feasible;
   int i;
   int scaledrow = 0;
   if (ctx->checked || SCIPsepaGetNCutsAdded(SCIPfindSepa(scip, "onoffhull")) == 0)
      return SCIP_OKAY;
   cr_assert_eq(SCIPgetStage(scip), SCIP_STAGE_SOLVING);
   cr_assert(SCIPparamIsFixed(SCIPgetParam(scip, "numerics/checkfeastolfac")));
   SCIP_CALL(SCIPcreateLPSol(scip, &point, NULL));
   cr_assert(!SCIPsolIsOriginal(point));
   for (i = 0; i < SCIPgetNOrigVars(scip); ++i)
   {
      SCIP_VAR *v = SCIPgetOrigVars(scip)[i];
      const char *name = SCIPvarGetName(v);
      SCIP_Real value = strcmp(name, "y") == 0 ? 1.0 :
         strcmp(name, "z") == 0 ? (ctx->dropped ? 0.49 : 0.5) - 0.5 * SCIPfeastol(scip) :
         strcmp(name, "u") == 0 ? 1e6 : 0.5;
      SCIP_VAR *transformed;
      SCIP_CALL(SCIPgetTransformedVar(scip, v, &transformed));
      SCIP_CALL(SCIPsetSolVal(scip, point, transformed, value));
   }
   for (i = 0; i < SCIPgetNConss(scip); ++i)
   {
      SCIP_CONS *cons = SCIPgetConss(scip)[i];
      if (ctx->scaled && strcmp(SCIPconsGetName(cons), "simplex") == 0)
      {
         ++scaledrow;
         cr_assert_eq(SCIPgetLhsLinear(scip, cons), 1.0);
         cr_assert_eq(SCIPgetNVarsLinear(scip, cons), 2);
         cr_assert_eq(SCIPgetValsLinear(scip, cons)[0], 1.0);
         cr_assert_eq(SCIPgetValsLinear(scip, cons)[1], 1.0);
      }
      if (strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)), "nonlinear") == 0)
      {
         SCIP_EXPR *stack[64];
         int remaining = 1;
         stack[0] = SCIPgetExprNonlinear(cons);
         SCIP_CALL(SCIPevalExpr(scip, stack[0], point, 0));
         while (remaining > 0)
         {
            SCIP_EXPR *expr = stack[--remaining];
            SCIP_VAR *aux = SCIPgetExprAuxVarNonlinear(expr);
            int child;
            if (aux != NULL)
               SCIP_CALL(SCIPsetSolVal(scip, point, aux, SCIPexprGetEvalValue(expr)));
            for (child = 0; child < SCIPexprGetNChildren(expr); ++child)
            {
               cr_assert_lt(remaining, 64);
               stack[remaining++] = SCIPexprGetChildren(expr)[child];
            }
         }
      }
   }
   if (ctx->scaled)
      cr_assert_eq(scaledrow, 1);
   SCIP_CALL(SCIPcheckSol(scip, point, TRUE, TRUE, TRUE, TRUE, TRUE, &feasible));
   cr_assert(feasible);
   for (i = 0; i < SCIPgetNLPRows(scip); ++i)
   {
      SCIP_ROW *row = SCIPgetLPRows(scip)[i];
      SCIP_Real activity = SCIProwGetConstant(row);
      int j;
      if (strncmp(SCIProwGetName(row), "onoffhull_0_F_", 14) != 0)
         continue;
      for (j = 0; j < SCIProwGetNNonz(row); ++j)
      {
         if (ctx->dropped)
            cr_assert_str_neq(SCIPvarGetName(SCIPcolGetVar(SCIProwGetCols(row)[j])), "t_u");
         activity += SCIProwGetVals(row)[j] *
            SCIPgetSolVal(scip, point, SCIPcolGetVar(SCIProwGetCols(row)[j]));
      }
      cr_assert_leq(activity, SCIProwGetRhs(row));
   }
   SCIP_CALL(SCIPfreeSol(scip, &point));
   {
      SCIP_Real tolerance = SCIPfeastol(scip);
      cr_assert_eq(SCIPchgFeastol(scip, 10 * tolerance), SCIP_PARAMETERWRONGVAL);
      cr_assert_eq(SCIPfeastol(scip), tolerance);
   }
   ctx->checked = 1;
   if (ctx->restart && SCIPgetNRuns(scip) == 1)
   {
      ctx->requested = 1;
      SCIP_CALL(SCIPrestartSolve(scip));
   }
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT(initEvent)
{
   SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_LPSOLVED, eventhdlr, NULL, NULL));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(exitEvent)
{
   SCIP_CALL(SCIPdropEvent(scip, SCIP_EVENTTYPE_LPSOLVED, eventhdlr, NULL, -1));
   return SCIP_OKAY;
}
static void addrow(SCIP *scip, const char *text)
{
   SCIP_CONS *cons;
   SCIP_Bool success;
   SCIP_CALL_ABORT(SCIPparseCons(scip, &cons, text, TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE,
                                 FALSE, &success));
   cr_assert(success);
   SCIP_CALL_ABORT(SCIPaddCons(scip, cons));
   SCIP_CALL_ABORT(SCIPreleaseCons(scip, &cons));
}
static void runPerspective(SCIP_Bool implied, int restart, int scaled, int dropped, SCIP_Real checkfactor)
{
   SCIP *scip;
   SCIP_VAR *v;
   SCIP_EVENTHDLR *event;
   SCIP_PRESOL *observer;
   Context ctx = {0, 0, 0, 0, 0, 0, 0};
   ctx.restart = restart;
   ctx.scaled = scaled;
   ctx.dropped = dropped;
   SCIP_CALL_ABORT(SCIPcreate(&scip));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
   cr_assert_null(SCIPfindEventhdlr(scip, "onoffhull"));
   SCIP_CALL_ABORT(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/onoffhull/maxrounds", -1));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 1));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrestarts", restart ? 2 : 0));
   if (scaled)
   {
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "constraints/linear/maxprerounds", 1));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/linear/dualpresolving", FALSE));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/linear/aggregatevariables", FALSE));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "presolving/donotaggr", TRUE));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "presolving/donotmultaggr", TRUE));
   }
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "presolving/onoffhull/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "timing/clocktype", 1));
   SCIP_CALL_ABORT(SCIPsetRealParam(scip, "limits/time", 60.0));
   SCIP_CALL_ABORT(SCIPsetRealParam(scip, "numerics/checkfeastolfac", checkfactor));
   if (!implied && checkfactor == 1.0)
   {
      SCIP_CALL_ABORT(SCIPincludePresolBasic(scip, &observer, "perspective-observer", "test F cleanup", 9999999,
                                             -1, SCIP_PRESOLTIMING_FAST, observePresolve,
                                             (SCIP_PRESOLDATA *)&ctx));
      SCIP_CALL_ABORT(SCIPsetPresolInitpre(scip, observer, observeInitpre));
      SCIP_CALL_ABORT(SCIPincludeEventhdlrBasic(scip, &event, "perspective-observer", "test F supports", observeLP,
                                                (SCIP_EVENTHDLRDATA *)&ctx));
      SCIP_CALL_ABORT(SCIPsetEventhdlrInit(scip, event, initEvent));
      SCIP_CALL_ABORT(SCIPsetEventhdlrExit(scip, event, exitEvent));
   }
   SCIP_CALL_ABORT(SCIPcreateProbBasic(scip, "canonical-perspective"));
   SCIP_CALL_ABORT(SCIPcreateVarBasic(scip, &v, "x", 0.0, 1.0, 0.0, SCIP_VARTYPE_CONTINUOUS));
   SCIP_CALL_ABORT(SCIPaddVar(scip, v));
   SCIP_CALL_ABORT(SCIPreleaseVar(scip, &v));
   SCIP_CALL_ABORT(SCIPcreateVarBasic(scip, &v, "w", 0.0, 1.0, 0.0, SCIP_VARTYPE_CONTINUOUS));
   SCIP_CALL_ABORT(SCIPaddVar(scip, v));
   SCIP_CALL_ABORT(SCIPreleaseVar(scip, &v));
   if (implied)
   {
      SCIP_CALL_ABORT(SCIPcreateVarImpl(scip, &v, "y", 0.0, 1.0, 0.0, SCIP_VARTYPE_CONTINUOUS,
                                         SCIP_IMPLINTTYPE_WEAK, TRUE, FALSE, NULL, NULL, NULL, NULL, NULL));
      cr_assert(SCIPvarIsBinary(v));
   }
   else
      SCIP_CALL_ABORT(SCIPcreateVarBasic(scip, &v, "y", 0.0, 1.0, 0.0, SCIP_VARTYPE_BINARY));
   SCIP_CALL_ABORT(SCIPaddVar(scip, v));
   SCIP_CALL_ABORT(SCIPreleaseVar(scip, &v));
   SCIP_CALL_ABORT(SCIPcreateVarBasic(scip, &v, "z", 0.0, 2.0, 1.0, SCIP_VARTYPE_CONTINUOUS));
   SCIP_CALL_ABORT(SCIPaddVar(scip, v));
   SCIP_CALL_ABORT(SCIPreleaseVar(scip, &v));
   if (implied)
   {
      SCIP_CALL_ABORT(SCIPcreateVarBasic(scip, &v, "dummy", 0.0, 1.0, 0.0, SCIP_VARTYPE_BINARY));
      SCIP_CALL_ABORT(SCIPaddVar(scip, v));
      SCIP_CALL_ABORT(SCIPreleaseVar(scip, &v));
   }
   if (dropped)
   {
      SCIP_CALL_ABORT(SCIPcreateVarBasic(scip, &v, "u", 0.0, 1e6, 0.0, SCIP_VARTYPE_CONTINUOUS));
      SCIP_CALL_ABORT(SCIPaddVar(scip, v));
      SCIP_CALL_ABORT(SCIPreleaseVar(scip, &v));
   }
   if (scaled)
   {
      SCIP_CONS *cons;
      SCIP_VAR *vars[2] = {SCIPfindVar(scip, "x"), SCIPfindVar(scip, "w")};
      SCIP_Real coefs[2] = {2.0, 2.0};
      SCIP_CALL_ABORT(SCIPcreateConsBasicLinear(scip, &cons, "simplex", 2, vars, coefs,
                                                2.0, SCIPinfinity(scip)));
      SCIP_CALL_ABORT(SCIPaddCons(scip, cons));
      SCIP_CALL_ABORT(SCIPreleaseCons(scip, &cons));
   }
   else
      addrow(scip, "[linear] <simplex>: <x> + <w> >= 1;");
   if (dropped)
      addrow(scip, "[nonlinear] <perspective>: (<x>^2+<w>^2)/(0.5+0.5*<y>) - <z> - 0.00000001*<u> <= 0;");
   else
      addrow(scip, "[nonlinear] <perspective>: (<x>^2+<w>^2)/(0.5+0.5*<y>) - <z> <= 0;");
   SCIP_CALL_ABORT(SCIPsolve(scip));
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), dropped ? 0.49 : 0.5, 1e-5);
   if (implied || checkfactor != 1.0)
      cr_assert_eq(SCIPsepaGetNCutsAdded(SCIPfindSepa(scip, "onoffhull")), 0);
   else
   {
      cr_assert_gt(SCIPsepaGetNCutsAdded(SCIPfindSepa(scip, "onoffhull")), 0);
      cr_assert(ctx.checked);
      if (restart)
      {
         cr_assert(ctx.requested);
         cr_assert_gt(ctx.restarted, 0);
         cr_assert_gt(ctx.injected, 0);
      }
   }
   if (checkfactor != 1.0)
   {
      SCIP_Real retained;
      SCIP_CALL_ABORT(SCIPgetRealParam(scip, "numerics/checkfeastolfac", &retained));
      cr_assert_eq(retained, checkfactor);
      cr_assert(!SCIPparamIsFixed(SCIPgetParam(scip, "numerics/checkfeastolfac")));
   }
   else if (!implied)
   {
      if (!restart)
         cr_assert(SCIPparamIsFixed(SCIPgetParam(scip, "numerics/checkfeastolfac")));
      SCIP_CALL_ABORT(SCIPfreeTransform(scip));
      cr_assert(!SCIPparamIsFixed(SCIPgetParam(scip, "numerics/checkfeastolfac")));
   }
   SCIP_CALL_ABORT(SCIPfree(&scip));
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}
Test(onoffhull, canonical_perspective) { runPerspective(FALSE, 0, 0, 0, 1.0); }
Test(onoffhull, restart) { runPerspective(FALSE, 1, 0, 0, 1.0); }
Test(onoffhull, implied_perspective_selector_refuses) { runPerspective(TRUE, 0, 0, 0, 1.0); }
Test(onoffhull, presolved_tolerance) { runPerspective(FALSE, 0, 1, 0, 1.0); }
Test(onoffhull, dropped_coefficient_payment) { runPerspective(FALSE, 0, 0, 1, 1.0); }
Test(onoffhull, enlarged_original_check_refuses) { runPerspective(FALSE, 0, 0, 0, 10.0); }
Test(onoffhull, tightened_original_check_refuses) { runPerspective(FALSE, 0, 0, 0, 0.1); }
Test(onoffhull, hull_plus_compact_wrong_answer)
{
   SCIP *scip;
   SCIP_CALL_ABORT(SCIPcreate(&scip));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "presolving/onoffhull/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "timing/clocktype", 1));
   SCIP_CALL_ABORT(SCIPsetRealParam(scip, "limits/time", 60.0));
   SCIP_CALL_ABORT(SCIPreadProb(scip, "data/onoffhull/ball-hull-plus-compact.cip", NULL));
   SCIP_CALL_ABORT(SCIPsolve(scip));
   cr_assert_neq(SCIPgetStatus(scip), SCIP_STATUS_INFEASIBLE);
   cr_assert_not_null(SCIPgetBestSol(scip));
   cr_assert_geq(SCIPgetPrimalbound(scip), 18.7186 - 0.002);
   cr_assert_leq(SCIPgetDualbound(scip), 18.7186 + 0.002);
   if (SCIPgetStatus(scip) == SCIP_STATUS_OPTIMAL)
      cr_assert_float_eq(SCIPgetPrimalbound(scip), 18.7186, 0.002);
   SCIP_CALL_ABORT(SCIPfree(&scip));
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}
