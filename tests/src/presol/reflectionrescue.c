#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_nonlinear.h"
#include "scip/cons_linear.h"
#include "scip/pub_presol.h"
#include "scip/pub_var.h"
#include "scip/event_packingfloors.h"
#include "scip/sepa_frustratedcycles.h"
#include "scip/expr_var.h"
#include "scip/expr_pow.h"
#include "scip/expr_log.h"
#include "scip/expr_sum.h"
#include "scip/event_dualgap.h"
#include "scip/event_allocationexact.h"
#include <criterion/criterion.h>
#include <stdio.h>
#include <string.h>

static SCIP_VAR* original[26];
static SCIP_CONS* sourcerow;
static SCIP_VAR* extraowner;
static SCIP_CONS* retainedrow;
static int guardvariant;
static int guardcalls;
/* Prefix the cycle with one product of four spins, as in autocorr. */
static int quartic;
/* Build without the default plugins and their built-in dual-gap handler. */
static int minimal;
/* Close the cycle with a positive product, so that it is frustrated. */
static int frustrated;
/* Output lines the test waits for, and whether each was printed. */
static const char* wanted[2];
static int seen[2];

static SCIP_DECL_MESSAGEOUTPUTFUNC(captureInfo)
{
   int k;
   for( k = 0; k < 2; ++k )
      if( wanted[k] && strstr(msg, wanted[k]) ) seen[k] = 1;
}

static void capture_messages(SCIP* scip, const char* first, const char* second)
{
   SCIP_MESSAGEHDLR* handler = NULL;
   SCIP_CALL_ABORT(SCIPmessagehdlrCreate(&handler, FALSE, NULL, FALSE, NULL, NULL, captureInfo, NULL, NULL));
   SCIP_CALL_ABORT(SCIPsetMessagehdlr(scip, handler));
   SCIP_CALL_ABORT(SCIPmessagehdlrRelease(&handler));
   wanted[0] = first;
   wanted[1] = second;
   seen[0] = seen[1] = 0;
}

/* The plugins this source and the reflection proof need, and no event handler
 * of a feature. */
static void include_minimal_plugins(SCIP* scip)
{
   SCIP_CALL_ABORT(SCIPincludeConshdlrNonlinear(scip));
   SCIP_CALL_ABORT(SCIPincludeNlhdlrDefault(scip));
   SCIP_CALL_ABORT(SCIPincludeNlhdlrQuadratic(scip));
   SCIP_CALL_ABORT(SCIPincludeConshdlrLinear(scip));
   SCIP_CALL_ABORT(SCIPincludeExprhdlrPow(scip));
   SCIP_CALL_ABORT(SCIPincludeExprhdlrProduct(scip));
   SCIP_CALL_ABORT(SCIPincludeExprhdlrSum(scip));
   SCIP_CALL_ABORT(SCIPincludeExprhdlrValue(scip));
   SCIP_CALL_ABORT(SCIPincludeExprhdlrVar(scip));
   SCIP_CALL_ABORT(SCIPincludeExprhdlrVaridx(scip));
   SCIP_CALL_ABORT(SCIPincludePresolReflectionrescue(scip));
   SCIP_CALL_ABORT(SCIPincludeConshdlrAnd(scip));
   SCIP_CALL_ABORT(SCIPincludeConshdlrCountsols(scip));
   SCIP_CALL_ABORT(SCIPincludeNodeselBfs(scip));
}

static void create_model(SCIP** scip)
{
   char expression[20000];
   int position = 0;
   SCIP_EXPR* expr = NULL;
   int i;
   SCIP_CALL_ABORT(SCIPcreate(scip));
   if( minimal ) include_minimal_plugins(*scip);
   else SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(*scip));
   SCIP_CALL_ABORT(SCIPsetIntParam(*scip, "display/verblevel", 0));
   /* Dual gap, on by default, captures the quadratic source and then refuses
    * the proof. It refuses the quartic source, as on autocorr. Tests that need
    * it on the quadratic source switch it on. */
   if( !minimal && !quartic ) SCIP_CALL_ABORT(SCIPsetBoolParam(*scip, "constraints/dualgap/enabled", FALSE));
   /* Frustrated cycles, on by default, captures the frustrated variant, and a
    * capture makes this presolver refuse. Tests that need it switch it on. */
   if( !minimal ) SCIP_CALL_ABORT(SCIPsetBoolParam(*scip, "separating/frustratedcycles/enabled", FALSE));
   SCIP_CALL_ABORT(SCIPcreateProbBasic(*scip, "wide-reflection-cycle"));
   for( i = 0; i < 26; ++i )
   {
      char name[16];
      snprintf(name, sizeof(name), i < 25 ? "x%d" : "z", i);
      SCIP_CALL_ABORT(SCIPcreateVarBasic(*scip, &original[i], name,
         i < 25 ? 0 : -SCIPinfinity(*scip), i < 25 ? 1 : SCIPinfinity(*scip),
         i < 25 ? 0 : 1, i < 25 ? SCIP_VARTYPE_BINARY : SCIP_VARTYPE_CONTINUOUS));
      SCIP_CALL_ABORT(SCIPaddVar(*scip, original[i]));
   }
   if( quartic )
      position += snprintf(expression, sizeof(expression), "(2*<x0>-1)*(2*<x1>-1)*(2*<x2>-1)*(2*<x3>-1)+");
   for( i = 0; i < 24; ++i )
      position += snprintf(expression + position, sizeof(expression) - position,
         "%s(2*<x%d>-1)*(2*<x%d>-1)", i ? "+" : "", i, i + 1);
   snprintf(expression + position, sizeof(expression) - position, "%s(2*<x24>-1)*(2*<x0>-1)-<z>",
      frustrated ? "+" : "-");
   SCIP_CALL_ABORT(SCIPparseExpr(*scip, &expr, expression, NULL, NULL, NULL));
   SCIP_CALL_ABORT(SCIPcreateConsBasicNonlinear(*scip, &sourcerow, "objective", expr, -SCIPinfinity(*scip), 0));
   SCIP_CALL_ABORT(SCIPaddCons(*scip, sourcerow));
   SCIP_CALL_ABORT(SCIPreleaseExpr(*scip, &expr));
   SCIP_CALL_ABORT(SCIPsetIntParam(*scip, "lp/threads", 1));
   SCIP_CALL_ABORT(SCIPsetIntParam(*scip, "parallel/maxnthreads", 1));
   extraowner = NULL;
   retainedrow = NULL;
}

static void free_model(SCIP** scip)
{
   int i;
   if( extraowner ) SCIP_CALL_ABORT(SCIPreleaseVar(*scip, &extraowner));
   if( retainedrow )
   {
      /* The refusal assertions have finished. Adopt this redundant row only
       * for teardown, so the ordinary nonlinear lifecycle drops its events. */
      SCIP_CALL_ABORT(SCIPaddCons(*scip, retainedrow));
      SCIP_CALL_ABORT(SCIPreleaseCons(*scip, &retainedrow));
   }
   SCIP_CALL_ABORT(SCIPreleaseCons(*scip, &sourcerow));
   for( i = 0; i < 26; ++i ) SCIP_CALL_ABORT(SCIPreleaseVar(*scip, &original[i]));
   SCIP_CALL_ABORT(SCIPfree(scip));
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

static SCIP_DECL_PRESOLEXEC(changeSource)
{
   SCIP_CONS* current = NULL;
   SCIP_VAR* vars[2];
   SCIP_Bool infeasible = FALSE;
   int changes = 0;
   SCIP_CALL(SCIPgetTransformedCons(scip, sourcerow, &current));
   SCIP_CALL(SCIPgetTransformedVar(scip, original[1], &vars[0]));
   SCIP_CALL(SCIPgetTransformedVar(scip, original[3], &vars[1]));
   *result = SCIP_DIDNOTFIND;
   if( guardvariant == 0 ) SCIP_CALL(SCIPdisableCons(scip, current));
   else if( guardvariant == 1 )
   {
      SCIP_CALL(SCIPaddClique(scip, vars, NULL, 2, FALSE, &infeasible, &changes));
      cr_assert_gt(SCIPgetNCliques(scip), 0);
   }
   else if( guardvariant == 2 )
   {
      SCIP_Real coefficients[2] = {1, 1};
      SCIP_Bool aggregated = FALSE;
      SCIP_CALL(SCIPcreateVarBasic(scip, &extraowner, "hidden-owner", 0, 1, 0, SCIP_VARTYPE_CONTINUOUS));
      SCIP_CALL(SCIPaddVar(scip, extraowner));
      SCIP_CALL(SCIPmultiaggregateVar(scip, extraowner, 2, vars, coefficients, 0, &infeasible, &aggregated));
      cr_assert(aggregated);
      cr_assert_eq(SCIPgetNVars(scip), SCIPgetNOrigVars(scip));
      cr_assert_gt(SCIPgetNFixedVars(scip), 0);
      ++*naggrvars;
      *result = SCIP_SUCCESS;
   }
   else if( guardvariant == 3 )
   {
      /* Binary-to-binary implications may be stored as cliques. Use the
       * continuous carrier to exercise an actual implication list. */
      SCIP_CALL(SCIPgetTransformedVar(scip, original[25], &vars[1]));
      SCIP_CALL(SCIPaddVarImplication(scip, vars[0], TRUE, vars[1], SCIP_BOUNDTYPE_LOWER, 0, &infeasible, &changes));
      cr_assert_gt(SCIPvarGetNImpls(vars[0], TRUE), 0);
   }
   else if( guardvariant == 4 ) SCIP_CALL(SCIPinterruptSolve(scip));
   else if( guardvariant == 5 )
   {
      SCIP_EXPR* expression = NULL;
      SCIP_CALL(SCIPcreateExprVar(scip, &expression, vars[0], NULL, NULL));
      SCIP_CALL(SCIPcreateConsBasicNonlinear(scip, &retainedrow, "retained-unadded", expression, 0, 1));
      SCIP_CALL(SCIPreleaseExpr(scip, &expression));
      /* This inactive owned constraint is not asserted to enforce a new row.
       * It demonstrates that the global array does not close handler ownership. */
      cr_assert_eq(SCIPgetNConss(scip), 1);
      cr_assert_eq(SCIPgetNOrigConss(scip), 1);
      cr_assert_eq(SCIPconshdlrGetNConss(SCIPconsGetHdlr(current)), 2);
   }
   else if( guardvariant == 6 )
   {
      SCIP_CONS* replacement = NULL;
      SCIP_CALL(SCIPcreateConsBasicNonlinear(scip, &replacement, "changed-side",
         SCIPgetExprNonlinear(current), -SCIPinfinity(scip), 1));
      SCIP_CALL(SCIPdelCons(scip, current));
      SCIP_CALL(SCIPaddCons(scip, replacement));
      SCIP_CALL(SCIPreleaseCons(scip, &replacement));
   }
   else if( guardvariant == 7 )
   {
      SCIP_CALL(SCIPgetTransformedVar(scip, original[25], &vars[1]));
      SCIP_CALL(SCIPchgVarUb(scip, vars[1], -26));
   }
   else if( guardvariant == 8 )
   {
      SCIP_CALL(SCIPgetTransformedVar(scip, original[25], &vars[1]));
      SCIP_CALL(SCIPchgVarObj(scip, vars[1], 2));
   }
   ++guardcalls;
   return SCIP_OKAY;
}

Test(reflectionrescue, disabled_and_exact_native_activation)
{
   int enabled;
   for( enabled = 0; enabled <= 1; ++enabled )
   {
      SCIP* scip = NULL;
      SCIP_PRESOL* presol;
      create_model(&scip);
      SCIP_CALL_ABORT(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 1));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/reflectionrescue/maxrounds", 1));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "presolving/reflectionrescue/enabled", enabled));
      SCIP_CALL_ABORT(SCIPpresolve(scip));
      presol = SCIPfindPresol(scip, "reflectionrescue");
      cr_assert_eq(SCIPpresolGetNChgBds(presol), enabled);
      if( enabled )
      {
         cr_assert_float_eq(SCIPgetPrimalbound(scip), -25, 1e-9);
         cr_assert_not_null(SCIPgetBestSol(scip));
      }
      else cr_assert_null(SCIPgetBestSol(scip));
      free_model(&scip);
   }
}

Test(reflectionrescue, default_plugins_activate_on_autocorr)
{
   SCIP* scip = NULL;
   quartic = 1;
   create_model(&scip);
   SCIP_CALL_ABORT(SCIPpresolve(scip));
   cr_assert_gt(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "reflectionrescue")), 0);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), -24, 1e-9);
   cr_assert_not_null(SCIPgetBestSol(scip));
   free_model(&scip);
}

/* Dual gap captures the quadratic source and frustrated cycles its frustrated
 * variant, so their hooks are in force. Packing floors needs several distance
 * rows in every mode and never captures a one-row reflection source;
 * tests/packingfloors/check.cpp checks its predicate on models it captures. */
Test(reflectionrescue, active_domain_event_handlers_are_refused)
{
   const char* parameters[] = {"constraints/dualgap/enabled", "separating/frustratedcycles/enabled"};
   int i;
   for( i = 0; i < 2; ++i )
   {
      SCIP* scip = NULL;
      SCIP_PRESOL* presol;
      frustrated = i;
      create_model(&scip);
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, parameters[i], TRUE));
      SCIP_CALL_ABORT(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 1));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/reflectionrescue/maxrounds", 1));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "display/verblevel", SCIP_VERBLEVEL_FULL));
      capture_messages(scip, "reflectionrescue: refused custom or active domain-changing event handler\n", NULL);
      SCIP_CALL_ABORT(SCIPpresolve(scip));
      cr_assert(seen[0], "%s", parameters[i]);
      if( i == 0 )
      {
         cr_assert(SCIPdualGapIsBuiltin(SCIPfindEventhdlr(scip, "dualgap")));
         cr_assert(SCIPdualGapCaptured(scip));
      }
      else
      {
         cr_assert(SCIPfrustratedcyclesIsBuiltin(SCIPfindEventhdlr(scip, "frustratedcycles")));
         cr_assert(SCIPfrustratedcyclesCaptured(scip));
      }
      presol = SCIPfindPresol(scip, "reflectionrescue");
      cr_assert_gt(SCIPpresolGetNCalls(presol), 0, "%s", parameters[i]);
      cr_assert_eq(SCIPpresolGetNChgBds(presol), 0, "%s", parameters[i]);
      cr_assert_null(SCIPgetBestSol(scip), "%s", parameters[i]);
      free_model(&scip);
   }
}

/* Dual-gap refuses a source of degree above two at capture, as on autocorr,
 * and then registers no hooks and catches no event. Its switch alone does not
 * refuse the reflection proof, which closes the model at the root. */
Test(reflectionrescue, refused_dual_gap_capture_is_admitted)
{
   SCIP* scip = NULL;
   quartic = 1;
   create_model(&scip);
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", TRUE));
   capture_messages(scip, "[feature] name=dual-gap-budgets applicable=0 acted=0 ",
      "[dual-gap-budgets] completed=0 published=0 incumbents=0 fixing_attempts=0 fixings=0 ties=0 ambiguous=0 "
      "values=0 exact=0 floating=0 reason=degree\n");
   SCIP_CALL_ABORT(SCIPtransformProb(scip));
   cr_assert_not(SCIPdualGapCaptured(scip));
   SCIP_CALL_ABORT(SCIPsolve(scip));
   cr_assert_gt(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "reflectionrescue")), 0);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetNNodes(scip), 0);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), -24, 1e-9);
   cr_assert_float_eq(SCIPgetDualbound(scip), -24, 1e-9);
   /* Dual-gap prints its statistics, with the capture refusal, in EXITSOL. */
   SCIP_CALL_ABORT(SCIPfreeTransform(scip));
   cr_assert(seen[0]);
   cr_assert(seen[1]);
   free_model(&scip);
}

/* The allocation search registers an event handler that catches no event.
 * Its presence once refused every reflection source, with its switch on or
 * off. Its capture refuses this single-row source, whatever the switch. */
Test(reflectionrescue, allocation_handler_is_admitted)
{
   int enabled;
   for( enabled = 0; enabled <= 1; ++enabled )
   {
      SCIP* scip = NULL;
      create_model(&scip);
      cr_assert(SCIPallocationExactIsBuiltin(SCIPfindEventhdlr(scip, "allocationexact")));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/allocationexact/enabled", enabled));
      SCIP_CALL_ABORT(SCIPtransformProb(scip));
      cr_assert_not(SCIPallocationExactCaptures(scip), "enabled=%d", enabled);
      SCIP_CALL_ABORT(SCIPsolve(scip));
      cr_assert_gt(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "reflectionrescue")), 0, "enabled=%d", enabled);
      cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL, "enabled=%d", enabled);
      cr_assert_eq(SCIPgetNNodes(scip), 0, "enabled=%d", enabled);
      cr_assert_float_eq(SCIPgetPrimalbound(scip), -25, 1e-9);
      cr_assert_float_eq(SCIPgetDualbound(scip), -25, 1e-9);
      free_model(&scip);
   }
}

Test(reflectionrescue, initialization_only_handler_is_admitted)
{
   SCIP* scip = NULL;
   create_model(&scip);
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "presolving/mixfix/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPpresolve(scip));
   cr_assert_gt(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "reflectionrescue")), 0);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), -25, 1e-9);
   free_model(&scip);
}

Test(reflectionrescue, rectangle_layout_handler_is_admitted)
{
   SCIP* scip = NULL;
   create_model(&scip);
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "presolving/rectanglelayouts/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPpresolve(scip));
   cr_assert_gt(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "reflectionrescue")), 0);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), -25, 1e-9);
   cr_assert_not_null(SCIPgetBestSol(scip));
   free_model(&scip);
}

/* Facility Lagrangian registers a SOLFOUND audit handler that subscribes only
 * in INITSOL. Its presence alone once refused every reflection source, with the
 * feature on or off. The full solve also runs its subscription, the relaxator
 * and the drop. */
Test(reflectionrescue, facility_lagrangian_audit_handler_is_admitted)
{
   int enabled;
   for( enabled = 0; enabled <= 1; ++enabled )
   {
      SCIP* scip = NULL;
      create_model(&scip);
      cr_assert_not_null(SCIPfindEventhdlr(scip, "facilitylagrangian"));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "relaxing/facilitylagrangian/enabled", enabled));
      SCIP_CALL_ABORT(SCIPsolve(scip));
      cr_assert_gt(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "reflectionrescue")), 0, "enabled=%d", enabled);
      cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL, "enabled=%d", enabled);
      cr_assert_float_eq(SCIPgetPrimalbound(scip), -25, 1e-9);
      cr_assert_float_eq(SCIPgetDualbound(scip), -25, 1e-9);
      free_model(&scip);
   }
}

/* Packing floors and frustrated cycles do not capture this non-frustrated
 * quadratic source, so turning their switches off after transformation leaves
 * nothing behind. Dual gap does capture it; that case is
 * dual_gap_capture_retained_while_switched_off_is_refused. */
Test(reflectionrescue, disabled_after_initialization_is_admitted)
{
   const char* parameters[] = {"constraints/packingfloors/enabled", "separating/frustratedcycles/enabled"};
   int i;
   for( i = 0; i < 2; ++i )
   {
      SCIP* scip = NULL;
      create_model(&scip);
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, parameters[i], TRUE));
      SCIP_CALL_ABORT(SCIPtransformProb(scip));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, parameters[i], FALSE));
      SCIP_CALL_ABORT(SCIPpresolve(scip));
      cr_assert_gt(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "reflectionrescue")), 0, "%s", parameters[i]);
      cr_assert_float_eq(SCIPgetPrimalbound(scip), -25, 1e-9);
      free_model(&scip);
   }
}

/* Set a switch that only some builds have, such as a feature's outside-tree
 * mode. */
static void set_if_present(SCIP* scip, const char* name)
{
   if( SCIPgetParam(scip, name) ) SCIP_CALL_ABORT(SCIPsetBoolParam(scip, name, TRUE));
}

/* Packing floors and frustrated cycles capture their class in INIT, before
 * presolve, and install their hooks only on success. On this quartic source,
 * as on autocorr, both captures refuse: packing floors needs several distance
 * rows, frustrated cycles a quadratic row. With their switches on, the
 * built-in handlers are then inert and the reflection proof closes the model.
 * Their switches alone once refused every reflection source. */
Test(reflectionrescue, refused_feature_captures_are_admitted)
{
   int k;
   quartic = 1;
   for( k = 0; k < 2; ++k )
   {
      SCIP* scip = NULL;
      create_model(&scip);
      if( k == 0 )
      {
         cr_assert(SCIPpackingfloorsIsBuiltin(SCIPfindEventhdlr(scip, "packingfloors")));
         SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/packingfloors/enabled", TRUE));
         set_if_present(scip, "constraints/packingfloors/outsidetree");
      }
      else
      {
         cr_assert(SCIPfrustratedcyclesIsBuiltin(SCIPfindEventhdlr(scip, "frustratedcycles")));
         SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "separating/frustratedcycles/enabled", TRUE));
         SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "separating/frustratedcycles/bounds", TRUE));
         SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "separating/frustratedcycles/cuts", FALSE));
         set_if_present(scip, "separating/frustratedcycles/outsidetree");
      }
      SCIP_CALL_ABORT(SCIPtransformProb(scip));
      cr_assert_not(SCIPpackingfloorsCaptured(scip), "k=%d", k);
      cr_assert_not(SCIPfrustratedcyclesCaptured(scip), "k=%d", k);
      SCIP_CALL_ABORT(SCIPsolve(scip));
      cr_assert_gt(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "reflectionrescue")), 0, "k=%d", k);
      cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL, "k=%d", k);
      cr_assert_eq(SCIPgetNNodes(scip), 0, "k=%d", k);
      cr_assert_float_eq(SCIPgetPrimalbound(scip), -24, 1e-9);
      cr_assert_float_eq(SCIPgetDualbound(scip), -24, 1e-9);
      free_model(&scip);
   }
}

/* A capture made at transformation stays in force while the switch is off,
 * since the switch can be turned back on before the solve. Frustrated cycles
 * captures the frustrated source with its switch on, is switched off for
 * presolve and on again for the solve. The proof must refuse. Frustrated
 * cycles then runs on its retained capture, and the solve proves the optimum
 * -23 of the frustrated cycle. */
Test(reflectionrescue, capture_retained_while_switched_off_is_refused)
{
   SCIP* scip = NULL;
   SCIP_PRESOL* presol;
   frustrated = 1;
   create_model(&scip);
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "separating/frustratedcycles/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL_ABORT(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 1));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/reflectionrescue/maxrounds", 1));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "display/verblevel", SCIP_VERBLEVEL_FULL));
   capture_messages(scip, "reflectionrescue: refused custom or active domain-changing event handler\n",
      "[feature] name=frustrated-cycles applicable=1 ");
   SCIP_CALL_ABORT(SCIPtransformProb(scip));
   cr_assert(SCIPfrustratedcyclesCaptured(scip));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "separating/frustratedcycles/enabled", FALSE));
   cr_assert(SCIPfrustratedcyclesCaptured(scip));
   SCIP_CALL_ABORT(SCIPpresolve(scip));
   cr_assert(seen[0]);
   presol = SCIPfindPresol(scip, "reflectionrescue");
   cr_assert_gt(SCIPpresolGetNCalls(presol), 0);
   cr_assert_eq(SCIPpresolGetNChgBds(presol), 0);
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "separating/frustratedcycles/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPsolve(scip));
   cr_assert_eq(SCIPpresolGetNChgBds(presol), 0);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), -23, 1e-9);
   cr_assert_float_eq(SCIPgetDualbound(scip), -23, 1e-9);
   /* Frustrated cycles prints its marker in EXIT, when the transform is freed;
    * applicable=1 shows it still held the capture. */
   SCIP_CALL_ABORT(SCIPfreeTransform(scip));
   cr_assert(seen[1]);
   cr_assert_not(SCIPfrustratedcyclesCaptured(scip));
   free_model(&scip);
}

/* The same for dual gap, which captures this quadratic source at
 * transformation: switched off for presolve, it still holds its hooks, and
 * the switch can be turned back on before the solve. The proof must refuse.
 * The solve then runs with dual gap on again and proves the optimum -25. */
Test(reflectionrescue, dual_gap_capture_retained_while_switched_off_is_refused)
{
   SCIP* scip = NULL;
   SCIP_PRESOL* presol;
   create_model(&scip);
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL_ABORT(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 1));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/reflectionrescue/maxrounds", 1));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "display/verblevel", SCIP_VERBLEVEL_FULL));
   capture_messages(scip, "reflectionrescue: refused custom or active domain-changing event handler\n",
      "[feature] name=dual-gap-budgets applicable=");
   SCIP_CALL_ABORT(SCIPtransformProb(scip));
   cr_assert(SCIPdualGapCaptured(scip));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", FALSE));
   cr_assert(SCIPdualGapCaptured(scip));
   SCIP_CALL_ABORT(SCIPpresolve(scip));
   cr_assert(seen[0]);
   presol = SCIPfindPresol(scip, "reflectionrescue");
   cr_assert_gt(SCIPpresolGetNCalls(presol), 0);
   cr_assert_eq(SCIPpresolGetNChgBds(presol), 0);
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPsolve(scip));
   cr_assert_eq(SCIPpresolGetNChgBds(presol), 0);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), -25, 1e-9);
   cr_assert_float_eq(SCIPgetDualbound(scip), -25, 1e-9);
   /* Dual gap prints its marker in EXITSOL only with its switch on. */
   cr_assert(SCIPdualGapCaptured(scip));
   SCIP_CALL_ABORT(SCIPfreeTransform(scip));
   cr_assert(seen[1]);
   cr_assert_not(SCIPdualGapCaptured(scip));
   free_model(&scip);
}

Test(reflectionrescue, current_authority_and_hidden_native_stores)
{
   int variant;
   for( variant = 0; variant < 9; ++variant )
   {
      SCIP* scip = NULL;
      SCIP_PRESOL* hook = NULL;
      guardvariant = variant;
      guardcalls = 0;
      create_model(&scip);
      SCIP_CALL_ABORT(SCIPincludePresolBasic(scip, &hook, "test-change", "change proof owner", 100000001, 1,
         SCIP_PRESOLTIMING_FAST, changeSource, NULL));
      SCIP_CALL_ABORT(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 1));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/reflectionrescue/maxrounds", 1));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/test-change/maxrounds", 1));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "presolving/reflectionrescue/enabled", TRUE));
      SCIP_CALL_ABORT(SCIPpresolve(scip));
      cr_assert_eq(guardcalls, 1);
      cr_assert_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "reflectionrescue")), 0);
      cr_assert_null(SCIPgetBestSol(scip));
      free_model(&scip);
   }
}

static SCIP_DECL_EVENTEXEC(customEvent)
{
   return SCIP_OKAY;
}

static SCIP_DECL_CONSCHECK(customCheck)
{
   *result = SCIP_INFEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSENFOLP(customEnfolp)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSENFOPS(customEnfops)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSLOCK(customLocks)
{
   return SCIP_OKAY;
}

Test(reflectionrescue, custom_semantics_and_unchecked_original_rows_decline)
{
   int variant;
   for( variant = 0; variant < 4; ++variant )
   {
      SCIP* scip = NULL;
      create_model(&scip);
      if( variant == 0 )
      {
         SCIP_CONSHDLR* handler = NULL;
         SCIP_CALL_ABORT(SCIPincludeConshdlrBasic(scip, &handler, "rowless-test", "custom feasibility", 0, 0, 1,
            FALSE, customEnfolp, customEnfops, customCheck, customLocks, NULL));
      }
      else if( variant == 1 )
      {
         SCIP_EVENTHDLR* handler = NULL;
         SCIP_CALL_ABORT(SCIPincludeEventhdlrBasic(scip, &handler, "test-event", "custom event", customEvent, NULL));
      }
      else if( variant == 2 ) SCIP_CALL_ABORT(SCIPsetConsChecked(scip, sourcerow, FALSE));
      else SCIP_CALL_ABORT(SCIPsetConsEnforced(scip, sourcerow, FALSE));
      SCIP_CALL_ABORT(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 1));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/reflectionrescue/maxrounds", 1));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "presolving/reflectionrescue/enabled", TRUE));
      SCIP_CALL_ABORT(SCIPpresolve(scip));
      cr_assert_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "reflectionrescue")), 0);
      cr_assert_null(SCIPgetBestSol(scip));
      free_model(&scip);
   }
}

/* An application may include its own event handler named dualgap or
 * allocationexact, here in a SCIP without the built-in ones. Only a built-in
 * handler can be inert, so this one still refuses the proof. The same plugins
 * without it admit it. */
Test(reflectionrescue, custom_handler_named_dualgap_is_refused)
{
   const char* names[] = {"dualgap", "allocationexact"};
   int custom;
   int k;
   for( k = 0; k < 2; ++k ) for( custom = 0; custom <= 1; ++custom )
   {
      SCIP* scip = NULL;
      minimal = 1;
      create_model(&scip);
      if( custom )
      {
         SCIP_EVENTHDLR* handler = NULL;
         SCIP_CALL_ABORT(SCIPincludeEventhdlrBasic(scip, &handler, names[k], "custom event", customEvent, NULL));
         cr_assert_not(SCIPdualGapIsBuiltin(handler));
         cr_assert_not(SCIPdualGapCaptured(scip));
         cr_assert_not(SCIPallocationExactIsBuiltin(handler));
         cr_assert_not(SCIPallocationExactCaptures(scip));
      }
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "presolving/reflectionrescue/enabled", TRUE));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "display/verblevel", SCIP_VERBLEVEL_FULL));
      capture_messages(scip, "reflectionrescue: refused custom or active domain-changing event handler\n", NULL);
      SCIP_CALL_ABORT(SCIPpresolve(scip));
      cr_assert_eq(seen[0], custom, "%s", names[k]);
      if( custom )
      {
         cr_assert_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "reflectionrescue")), 0);
         cr_assert_null(SCIPgetBestSol(scip));
      }
      else
      {
         cr_assert_gt(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "reflectionrescue")), 0);
         cr_assert_float_eq(SCIPgetPrimalbound(scip), -25, 1e-9);
      }
      free_model(&scip);
   }
}

/* Custom handlers named packingfloors or frustratedcycles, in a SCIP without
 * the built-in ones, still refuse the proof, even beside a FALSE parameter
 * under the built-in switch's name. Only a built-in handler can be inert. */
Test(reflectionrescue, custom_feature_handlers_are_refused)
{
   const char* names[] = {"packingfloors", "frustratedcycles"};
   const char* parameters[] = {"constraints/packingfloors/enabled", "separating/frustratedcycles/enabled"};
   int k;
   minimal = 1;
   for( k = 0; k < 2; ++k )
   {
      SCIP* scip = NULL;
      SCIP_EVENTHDLR* handler = NULL;
      create_model(&scip);
      SCIP_CALL_ABORT(SCIPincludeEventhdlrBasic(scip, &handler, names[k], "custom event", customEvent, NULL));
      SCIP_CALL_ABORT(SCIPaddBoolParam(scip, parameters[k], "custom switch", NULL, FALSE, FALSE, NULL, NULL));
      cr_assert_not(SCIPpackingfloorsIsBuiltin(handler));
      cr_assert_not(SCIPfrustratedcyclesIsBuiltin(handler));
      cr_assert_not(SCIPpackingfloorsCaptured(scip));
      cr_assert_not(SCIPfrustratedcyclesCaptured(scip));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "presolving/reflectionrescue/enabled", TRUE));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "display/verblevel", SCIP_VERBLEVEL_FULL));
      capture_messages(scip, "reflectionrescue: refused custom or active domain-changing event handler\n", NULL);
      SCIP_CALL_ABORT(SCIPpresolve(scip));
      cr_assert(seen[0], "%s", names[k]);
      cr_assert_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "reflectionrescue")), 0, "%s", names[k]);
      cr_assert_null(SCIPgetBestSol(scip), "%s", names[k]);
      free_model(&scip);
   }
}

Test(reflectionrescue, ranged_carrier_direction_and_original_offset)
{
   int maximize, sign;
   for( maximize = 0; maximize <= 1; ++maximize ) for( sign = -1; sign <= 1; sign += 2 )
   {
      SCIP* scip = NULL;
      create_model(&scip);
      SCIP_CALL_ABORT(SCIPsetObjsense(scip, maximize ? SCIP_OBJSENSE_MAXIMIZE : SCIP_OBJSENSE_MINIMIZE));
      SCIP_CALL_ABORT(SCIPchgVarObj(scip, original[25], sign));
      SCIP_CALL_ABORT(SCIPaddOrigObjoffset(scip, 5.25));
      SCIP_CALL_ABORT(SCIPchgLhsNonlinear(scip, sourcerow, -7));
      SCIP_CALL_ABORT(SCIPchgRhsNonlinear(scip, sourcerow, 5));
      SCIP_CALL_ABORT(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 1));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/reflectionrescue/maxrounds", 1));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "presolving/reflectionrescue/enabled", TRUE));
      SCIP_CALL_ABORT(SCIPpresolve(scip));
      cr_assert_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "reflectionrescue")), 1);
      /* The signed cycle has exact extrema -25 and 23; the range permits
       * q-5 <= z <= q+7. Both objective directions therefore attain +/-30. */
      cr_assert_float_eq(SCIPgetPrimalbound(scip), 5.25 + (maximize ? 30 : -30), 1e-9);
      free_model(&scip);
   }
}

Test(reflectionrescue, continuous_square_and_zero_hidden_domain_are_refused)
{
   int variant;
   for( variant = 0; variant < 2; ++variant )
   {
      SCIP* scip = NULL;
      SCIP_EXPR* var = NULL;
      SCIP_EXPR* unsafe = NULL;
      SCIP_EXPR* expression = NULL;
      SCIP_EXPR* children[3];
      SCIP_Real coefficients[3] = {1, 1, -1};
      create_model(&scip);
      SCIP_CALL_ABORT(SCIPcreateExprVar(scip, &var, original[variant ? 0 : 25], NULL, NULL));
      if( variant ) SCIP_CALL_ABORT(SCIPcreateExprLog(scip, &unsafe, var, NULL, NULL));
      else SCIP_CALL_ABORT(SCIPcreateExprPow(scip, &unsafe, var, 2, NULL, NULL));
      children[0] = SCIPgetExprNonlinear(sourcerow);
      children[1] = children[2] = unsafe;
      if( variant ) coefficients[1] = 0;
      SCIP_CALL_ABORT(SCIPcreateExprSum(scip, &expression, variant ? 2 : 3, children, coefficients, 0, NULL, NULL));
      SCIP_CALL_ABORT(SCIPchgExprNonlinear(scip, sourcerow, expression));
      SCIP_CALL_ABORT(SCIPreleaseExpr(scip, &expression));
      SCIP_CALL_ABORT(SCIPreleaseExpr(scip, &unsafe));
      SCIP_CALL_ABORT(SCIPreleaseExpr(scip, &var));
      SCIP_CALL_ABORT(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 1));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/reflectionrescue/maxrounds", 1));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "presolving/reflectionrescue/enabled", TRUE));
      SCIP_CALL_ABORT(SCIPpresolve(scip));
      cr_assert_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "reflectionrescue")), 0);
      cr_assert_null(SCIPgetBestSol(scip));
      free_model(&scip);
   }
}

Test(reflectionrescue, reduction_permission_and_original_copy)
{
   int variant;
   for( variant = 0; variant < 3; ++variant )
   {
      SCIP* source = NULL;
      SCIP* target = NULL;
      SCIP_Bool valid = FALSE;
      create_model(&source);
      SCIP_CALL_ABORT(SCIPsetPresolving(source, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetHeuristics(source, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetIntParam(source, "presolving/maxrounds", 1));
      SCIP_CALL_ABORT(SCIPsetIntParam(source, "presolving/reflectionrescue/maxrounds", 1));
      SCIP_CALL_ABORT(SCIPsetBoolParam(source, "presolving/reflectionrescue/enabled", TRUE));
      if( variant == 0 ) SCIP_CALL_ABORT(SCIPsetBoolParam(source, "misc/allowweakdualreds", FALSE));
      if( variant == 1 ) SCIP_CALL_ABORT(SCIPsetBoolParam(source, "misc/allowstrongdualreds", FALSE));
      target = source;
      if( variant == 2 )
      {
         SCIP_CALL_ABORT(SCIPcreate(&target));
         SCIP_CALL_ABORT(SCIPcopyOrig(source, target, NULL, NULL, "copy", FALSE, FALSE, FALSE, &valid));
         cr_assert(valid);
         cr_assert_eq(SCIPgetSubscipDepth(target), 1);
         cr_assert_not_null(SCIPfindPresol(target, "reflectionrescue"));
      }
      SCIP_CALL_ABORT(SCIPpresolve(target));
      cr_assert_eq(SCIPpresolGetNChgBds(SCIPfindPresol(target, "reflectionrescue")), variant == 1);
      if( variant == 1 ) cr_assert_float_eq(SCIPgetPrimalbound(target), -25, 1e-9);
      else cr_assert_null(SCIPgetBestSol(target));
      if( variant == 2 ) SCIP_CALL_ABORT(SCIPfree(&target));
      free_model(&source);
   }
}

Test(reflectionrescue, duplicate_inclusion_releases_unowned_data)
{
   SCIP* scip = NULL;
   create_model(&scip);
   cr_assert_eq(SCIPincludePresolReflectionrescue(scip), SCIP_INVALIDDATA);
   free_model(&scip);
}
