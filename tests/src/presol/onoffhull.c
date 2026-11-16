/* On/off publication must run after EXITPRE and before the initial root LP. */
#include "blockmemshell/memory.h"
#include "scip/cons_linear.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <criterion/criterion.h>
#include <string.h>

typedef struct
{
   SCIP_CONS *source;
   int published;
   int restarted;
   int refuse;
   int changed;
   int restart;
   int injected;
} Context;

static SCIP_DECL_PRESOLEXEC(observePresolve)
{
   Context *ctx = (Context *)SCIPpresolGetData(presol);
   SCIP_CONS *source;
   *result = SCIP_DIDNOTRUN;
   SCIP_CALL(SCIPgetTransformedCons(scip, ctx->source, &source));
   if (SCIPgetNRuns(scip) >= 2)
   {
      SCIP_CONS *stale = SCIPfindCons(scip, "onoffhull_0_F_restart_1");
      SCIP_VAR *x;
      cr_assert(stale == NULL || SCIPconsIsDeleted(stale));
      SCIP_CALL(SCIPgetTransformedVar(scip, SCIPfindVar(scip, "x"), &x));
      /* A deleted row is insufficient if it already tightened the bound. */
      cr_assert_gt(SCIPvarGetUbGlobal(x), -1.0);
      cr_assert(SCIPconsIsInitial(source));
      cr_assert(SCIPconsIsSeparated(source));
      ctx->restarted++;
   }
   if (ctx->refuse == 4 && !ctx->changed)
   {
      int i;
      for (i = 0; i < 2; ++i)
      {
         SCIP_VAR *y;
         SCIP_Bool infeasible;
         SCIP_CALL(SCIPgetTransformedVar(scip, SCIPfindVar(scip, i == 0 ? "y0" : "y1"), &y));
         SCIP_CALL(SCIPchgVarType(scip, y, SCIP_VARTYPE_CONTINUOUS, &infeasible));
         cr_assert(!infeasible);
      }
      ctx->changed = 1;
      *result = SCIP_SUCCESS;
   }
   if (ctx->refuse == 1 && !ctx->changed)
   {
      SCIP_CALL(SCIPchgLhsLinear(scip, source, -0.125));
      ctx->changed = 1;
      *result = SCIP_SUCCESS;
   }
   return SCIP_OKAY;
}

static SCIP_DECL_EVENTEXEC(observeLP)
{
   Context *ctx = (Context *)SCIPeventhdlrGetData(eventhdlr);
   SCIP_CONS *source;
   SCIP_CONS **conss = SCIPgetConss(scip);
   int n = 0;
   int i;
   cr_assert_eq(SCIPgetStage(scip), SCIP_STAGE_SOLVING);
   for (i = 0; i < SCIPgetNConss(scip); ++i)
   {
      if (strncmp(SCIPconsGetName(conss[i]), "onoffhull_0_H_", 14) != 0)
         continue;
      ++n;
      cr_assert(SCIPconsIsInitial(conss[i]));
      cr_assert(SCIPconsIsSeparated(conss[i]));
      cr_assert(SCIPconsIsPropagated(conss[i]));
      cr_assert(!SCIPconsIsChecked(conss[i]));
      cr_assert(!SCIPconsIsEnforced(conss[i]));
      cr_assert(!SCIPconsIsModifiable(conss[i]));
   }
   for (i = 0; i < SCIPgetNLPRows(scip); ++i)
      cr_assert(strcmp(SCIProwGetName(SCIPgetLPRows(scip)[i]), "term0") != 0 || ctx->refuse);
   SCIP_CALL(SCIPgetTransformedCons(scip, ctx->source, &source));
   cr_assert(SCIPconsIsChecked(source));
   cr_assert(SCIPconsIsEnforced(source));
   if (ctx->refuse)
   {
      cr_assert_eq(n, 0);
      cr_assert(SCIPconsIsInitial(source));
      cr_assert(SCIPconsIsSeparated(source));
   }
   else
   {
      SCIP_SOL *accepted;
      SCIP_Bool feasible;
      SCIP_Real vx = 0.5 - 1.4e-6;
      SCIP_Real vw = -1.0e-6;
      cr_assert_gt(n, 0);
      cr_assert(!SCIPconsIsInitial(source));
      cr_assert(!SCIPconsIsSeparated(source));
      ++ctx->published;
      {
         SCIP_Real tolerance = SCIPfeastol(scip);
         cr_assert_eq(SCIPchgFeastol(scip, 10 * tolerance), SCIP_PARAMETERWRONGVAL);
         cr_assert_eq(SCIPfeastol(scip), tolerance);
         SCIP_CALL(SCIPsetRealParam(scip, "numerics/feastol", 10 * tolerance));
         cr_assert_eq(SCIPfeastol(scip), tolerance);
         cr_assert(SCIPisParamFixed(scip, "constraints/linear/checkrelmaxabs"));
      }
      SCIP_CALL(SCIPcreateOrigSol(scip, &accepted, NULL));
      for (i = 0; i < SCIPgetNOrigVars(scip); ++i)
      {
         SCIP_VAR *v = SCIPgetOrigVars(scip)[i];
         const char *name = SCIPvarGetName(v);
         SCIP_Real value = 0.0;
         if (strcmp(name, "x") == 0)
            value = vx;
         if (strcmp(name, "w") == 0)
            value = vw;
         if (strcmp(name, "v0") == 0)
            value = 0.5 - 4e-7;
         if (strcmp(name, "v1") == 0 || strcmp(name, "u1") == 0)
            value = -5e-7;
         if (strcmp(name, "y0") == 0)
            value = 1.0;
         if (strcmp(name, "z") == 0)
            value = (vx + vw) * (vx + vw);
         SCIP_CALL(SCIPsetSolVal(scip, accepted, v, value));
      }
      SCIP_CALL(SCIPcheckSol(scip, accepted, TRUE, TRUE, TRUE, TRUE, TRUE, &feasible));
      cr_assert(feasible);
      /* The compact active row is violated in exact arithmetic without its
       * allowance. Check the generated side itself, without another feastol. */
      for (i = 0; i < SCIPgetNConss(scip); ++i)
      {
         SCIP_CONS *cons = SCIPgetConss(scip)[i];
         SCIP_Real activity = 0.0;
         int j;
         if (strncmp(SCIPconsGetName(cons), "onoffhull_0_H_", 14) != 0)
            continue;
         for (j = 0; j < SCIPgetNVarsLinear(scip, cons); ++j)
            activity += SCIPgetValsLinear(scip, cons)[j] *
                        SCIPgetSolVal(scip, accepted, SCIPgetVarsLinear(scip, cons)[j]);
         cr_assert_leq(activity, SCIPgetRhsLinear(scip, cons));
      }
      SCIP_CALL(SCIPfreeSol(scip, &accepted));
   }
   if (ctx->restart && SCIPgetNRuns(scip) == 1)
      SCIP_CALL(SCIPrestartSolve(scip));
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLINITPRE(observeInitpre)
{
   Context *ctx = (Context *)SCIPpresolGetData(presol);
   if (ctx->restart && SCIPgetNRuns(scip) >= 2)
   {
      SCIP_CONS *stale;
      SCIP_VAR *x;
      SCIP_Real a = 1.0;
      SCIP_CALL(SCIPgetTransformedVar(scip, SCIPfindVar(scip, "x"), &x));
      /* Inject an invalidated converted cut only in the restarted presolve,
       * after the old solving context has ended. It must never propagate. */
      SCIP_CALL(SCIPcreateConsLinear(scip, &stale, "onoffhull_0_F_restart_1", 1, &x, &a,
                                     -SCIPinfinity(scip), -1.5, TRUE, TRUE, FALSE, FALSE,
                                     TRUE, FALSE, FALSE, FALSE, TRUE, FALSE));
      SCIP_CALL(SCIPaddCons(scip, stale));
      SCIP_CALL(SCIPreleaseCons(scip, &stale));
      ++ctx->injected;
   }
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT(initEvent)
{
   SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_FIRSTLPSOLVED, eventhdlr, NULL, NULL));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(exitEvent)
{
   SCIP_CALL(SCIPdropEvent(scip, SCIP_EVENTTYPE_FIRSTLPSOLVED, eventhdlr, NULL, -1));
   return SCIP_OKAY;
}
static void addrow(SCIP *scip, const char *text, Context *ctx)
{
   SCIP_CONS *cons;
   SCIP_Bool success;
   SCIP_CALL_ABORT(SCIPparseCons(scip, &cons, text, TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE,
                                 FALSE, &success));
   cr_assert(success);
   SCIP_CALL_ABORT(SCIPaddCons(scip, cons));
   if (strcmp(SCIPconsGetName(cons), "term0") == 0)
   {
      SCIP_CALL_ABORT(SCIPcaptureCons(scip, cons));
      ctx->source = cons;
   }
   SCIP_CALL_ABORT(SCIPreleaseCons(scip, &cons));
}
static void run(int refuse, int restart)
{
   SCIP *scip;
   SCIP_EVENTHDLR *event;
   SCIP_PRESOL *observer;
   Context ctx = {NULL, 0, 0, 0, 0, 0, 0};
   const char *names[] = {"x", "v0", "v1", "w", "u0", "u1", "y0", "y1", "z"};
   int i;
   ctx.refuse = refuse;
   ctx.restart = restart;
   SCIP_CALL_ABORT(SCIPcreate(&scip));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
   if (refuse != 2)
      SCIP_CALL_ABORT(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/onoffhull/maxrounds", -1));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "presolving/onoffhull/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 1));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrestarts", 2));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "misc/usesymmetry", 0));
   SCIP_CALL_ABORT(SCIPsetRealParam(scip, "limits/time", 20.0));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "timing/clocktype", 1));
   SCIP_CALL_ABORT(SCIPincludePresolBasic(scip, &observer, "hull-observer", "test restart cleanup", 9999999,
                                          -1, SCIP_PRESOLTIMING_FAST, observePresolve,
                                          (SCIP_PRESOLDATA *)&ctx));
   SCIP_CALL_ABORT(SCIPsetPresolInitpre(scip, observer, observeInitpre));
   SCIP_CALL_ABORT(SCIPincludeEventhdlrBasic(scip, &event, "hull-observer", "test publication", observeLP,
                                             (SCIP_EVENTHDLRDATA *)&ctx));
   SCIP_CALL_ABORT(SCIPsetEventhdlrInit(scip, event, initEvent));
   SCIP_CALL_ABORT(SCIPsetEventhdlrExit(scip, event, exitEvent));
   SCIP_CALL_ABORT(SCIPcreateProbBasic(scip, "two-term-hull"));
   for (i = 0; i < 9; ++i)
   {
      SCIP_VAR *v;
      if (refuse == 3 && (i == 6 || i == 7))
      {
         SCIP_CALL_ABORT(SCIPcreateVarImpl(scip, &v, names[i], 0.0, 1.0, 0.0,
                                            SCIP_VARTYPE_CONTINUOUS, SCIP_IMPLINTTYPE_WEAK,
                                            TRUE, FALSE, NULL, NULL, NULL, NULL, NULL));
         cr_assert(SCIPvarIsBinary(v));
         cr_assert_eq(SCIPvarGetType(v), SCIP_VARTYPE_CONTINUOUS);
      }
      else
         SCIP_CALL_ABORT(SCIPcreateVarBasic(scip, &v, names[i], i >= 6 ? 0.0 : -2.0,
                                         i == 6 || i == 7 ? 1.0 : 4.0, i == 8 ? 1.0 : 0.0,
                                         i == 6 || i == 7 ? SCIP_VARTYPE_BINARY : SCIP_VARTYPE_CONTINUOUS));
      SCIP_CALL_ABORT(SCIPaddVar(scip, v));
      SCIP_CALL_ABORT(SCIPreleaseVar(scip, &v));
   }
   addrow(scip, "[linear] <partition>: <y0> + <y1> == 1;", &ctx);
   addrow(scip, "[linear] <aggregate>: <x> - <v0> - <v1> == 0;", &ctx);
   addrow(scip, "[linear] <lo0>: <v0> +2<y0> >= 0;", &ctx);
   addrow(scip, "[linear] <hi0>: <v0> -2<y0> <= 0;", &ctx);
   addrow(scip, "[linear] <lo1>: <v1> +2<y1> >= 0;", &ctx);
   addrow(scip, "[linear] <hi1>: <v1> -2<y1> <= 0;", &ctx);
   addrow(scip, "[linear] <aggregate_w>: <w> - <u0> - <u1> == 0;", &ctx);
   addrow(scip, "[linear] <ul0>: <u0> +2<y0> >= 0;", &ctx);
   addrow(scip, "[linear] <uh0>: <u0> -2<y0> <= 0;", &ctx);
   addrow(scip, "[linear] <ul1>: <u1> +2<y1> >= 0;", &ctx);
   addrow(scip, "[linear] <uh1>: <u1> -2<y1> <= 0;", &ctx);
   addrow(scip, "[linear] <term0>: <v0> + <u0> -0.5<y0> >= 0;", &ctx);
   addrow(scip, "[linear] <term1>: <v1> + <u1> +0.5<y1> <= 0;", &ctx);
   addrow(scip, "[nonlinear] <cost>: (<x>+<w>)^2 - <z> <= 0;", &ctx);
   SCIP_CALL_ABORT(SCIPsolve(scip));
   cr_assert(ctx.published > 0 || refuse);
   if (restart)
   {
      cr_assert_gt(ctx.restarted, 0);
      cr_assert_gt(ctx.injected, 0);
   }
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), refuse >= 3 ? 0.0 : refuse == 1 ? 0.140625 : 0.25, 1e-5);
   SCIP_CALL_ABORT(SCIPreleaseCons(scip, &ctx.source));
   SCIP_CALL_ABORT(SCIPfree(&scip));
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}
Test(onoffhull, publication) { run(0, 0); }
Test(onoffhull, refusal) { run(1, 0); }
Test(onoffhull, aggregated_or_upgraded_refusal) { run(2, 0); }
Test(onoffhull, restart) { run(0, 1); }
Test(onoffhull, implied_continuous_selectors_refuse) { run(3, 0); }
Test(onoffhull, weakened_selector_type_refuses) { run(4, 0); }
static void runPerspective(SCIP_Bool implied)
{
   SCIP *scip;
   SCIP_VAR *v;
   Context ctx = {NULL, 0, 0, 0, 0, 0, 0};
   SCIP_CALL_ABORT(SCIPcreate(&scip));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
   SCIP_CALL_ABORT(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/onoffhull/maxrounds", -1));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 1));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "presolving/onoffhull/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "timing/clocktype", 1));
   SCIP_CALL_ABORT(SCIPsetRealParam(scip, "limits/time", 20.0));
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
   addrow(scip, "[linear] <simplex>: <x> + <w> >= 1;", &ctx);
   addrow(scip, "[nonlinear] <perspective>: (<x>^2+<w>^2)/(0.5+0.5*<y>) - <z> <= 0;", &ctx);
   SCIP_CALL_ABORT(SCIPsolve(scip));
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 0.5, 1e-5);
   if (implied)
      cr_assert_eq(SCIPsepaGetNCutsAdded(SCIPfindSepa(scip, "onoffhull")), 0);
   else
      cr_assert_gt(SCIPsepaGetNCutsAdded(SCIPfindSepa(scip, "onoffhull")), 0);
   SCIP_CALL_ABORT(SCIPfree(&scip));
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}
Test(onoffhull, canonical_perspective) { runPerspective(FALSE); }
Test(onoffhull, implied_perspective_selector_refuses) { runPerspective(TRUE); }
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
