/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_presol.h"
#include "scip/struct_presol.h"
#include "include/scip_test.h"

#if defined(SCIP_WITH_INTEGERAGGROW) || defined(SCIP_WITH_BOOST)
static SCIP* scip;
static void setup(void)
{
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   cr_assert_not_null(SCIPfindPresol(scip, "integeraggrow"));
   SCIP_CALL( SCIPcreateProbBasic(scip, "integer-row") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetSeparating(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/integeraggrow/maxrounds", 1) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/integeraggrow/enabled", TRUE) );
}
static void teardown(void)
{
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}
TestSuite(integeraggrow, .init = setup, .fini = teardown);

static void variable(const char* name, double lower, double upper, double objective, SCIP_VARTYPE type)
{
   SCIP_VAR* var;
   SCIP_CALL( SCIPcreateVarBasic(scip, &var, name, lower, upper, objective, type) );
   SCIP_CALL( SCIPaddVar(scip, var) );
   SCIP_CALL( SCIPreleaseVar(scip, &var) );
}
static void integers(void)
{
   variable("x", -5, 5, 0, SCIP_VARTYPE_INTEGER);
   variable("y", -5, 5, 0, SCIP_VARTYPE_INTEGER);
}
static void rowflags(const char* text, SCIP_Bool enforced, SCIP_Bool checked)
{
   SCIP_CONS* cons;
   SCIP_Bool success;
   SCIP_CALL( SCIPparseCons(scip, &cons, text, TRUE, TRUE, enforced, checked, TRUE,
      FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
}
static void row(const char* text) { rowflags(text, TRUE, TRUE); }
static int added(void) { return SCIPpresolGetNAddConss(SCIPfindPresol(scip, "integeraggrow")); }
static SCIP_CONS* affine(void)
{
   int i;
   for( i = 0; i < SCIPgetNConss(scip); ++i )
      if( strcmp(SCIPconsGetName(SCIPgetConss(scip)[i]), "integeraggrow_q") == 0 )
         return SCIPgetConss(scip)[i];
   return NULL;
}

static int continuousprobes;
static SCIP_DECL_PRESOLEXEC(probeContinuousRefusal)
{
   SCIP_PRESOL* target = SCIPfindPresol(scip, "integeraggrow");
   int before = *naddconss;
   int i;

   for( i = 0; i < 2; ++i )
   {
      SCIP_RESULT observed = SCIP_SUCCESS;
      SCIP_CALL( target->presolexec(scip, target, nrounds, presoltiming,
         nnewfixedvars, nnewaggrvars, nnewchgvartypes, nnewchgbds, nnewholes,
         nnewdelconss, nnewaddconss, nnewupgdconss, nnewchgcoefs, nnewchgsides,
         nfixedvars, naggrvars, nchgvartypes, nchgbds, naddholes,
         ndelconss, naddconss, nupgdconss, nchgcoefs, nchgsides, &observed) );
      cr_assert_eq(observed, i == 0 ? SCIP_DIDNOTFIND : SCIP_DIDNOTRUN);
      cr_assert_eq(*naddconss, before);
   }
   ++continuousprobes;
   *result = SCIP_DIDNOTFIND;
   return SCIP_OKAY;
}

Test(integeraggrow, continuous_refusal_marks_run_and_resets_on_transform)
{
   int transform;
   variable("x", -5, 5, 0, SCIP_VARTYPE_CONTINUOUS);
   variable("y", -5, 5, 0, SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <q>: (2*<x>-3*<y>)^2 <= 4;");
   /* Invoke the real callback from a presolver, before constraint-handler presolving.
    * Disable its scheduled calls so the probe observes its first and second results. */
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/integeraggrow/maxrounds", 0) );
   SCIP_CALL( SCIPincludePresolBasic(scip, NULL, "continuousprobe", "probe continuous refusal",
      210000000, 1, SCIP_PRESOLTIMING_FAST, probeContinuousRefusal, NULL) );
   continuousprobes = 0;
   for( transform = 0; transform < 2; ++transform )
   {
      SCIP_CALL( SCIPpresolve(scip) );
      cr_assert_eq(continuousprobes, transform + 1);
      cr_assert_eq(added(), 0);
      cr_assert_null(affine());
      cr_assert_not_null(SCIPfindCons(scip, "q"));
      if( transform == 0 )
         SCIP_CALL( SCIPfreeTransform(scip) );
   }
}

static void impliedpair(SCIP_VARTYPE type)
{
   SCIP_Bool infeasible;
   double lower = type == SCIP_VARTYPE_BINARY ? 0 : -5;
   double upper = type == SCIP_VARTYPE_BINARY ? 1 : 5;
   variable("x", lower, upper, 0, type);
   variable("y", lower, upper, 0, type);
   /* The all-zero assignment is feasible and optimal for these zero-objective
    * test models, so both variables are jointly weakly implied integral. */
   SCIP_CALL( SCIPchgVarImplType(scip, SCIPfindVar(scip, "x"), SCIP_IMPLINTTYPE_WEAK, &infeasible) );
   cr_assert_not(infeasible);
   SCIP_CALL( SCIPchgVarImplType(scip, SCIPfindVar(scip, "y"), SCIP_IMPLINTTYPE_WEAK, &infeasible) );
   cr_assert_not(infeasible);
   cr_assert_eq(SCIPgetNOrigBinVars(scip), 0);
   cr_assert_eq(SCIPgetNOrigIntVars(scip), 0);
   cr_assert_eq(SCIPgetNOrigBinImplVars(scip), type == SCIP_VARTYPE_BINARY ? 2 : 0);
   cr_assert_eq(SCIPgetNOrigIntImplVars(scip), type == SCIP_VARTYPE_INTEGER ? 2 : 0);
}

static void transformedimpliedpair(SCIP_VARTYPE type)
{
   SCIP_CALL( SCIPtransformProb(scip) );
   cr_assert_eq(SCIPgetNBinVars(scip), 0);
   cr_assert_eq(SCIPgetNIntVars(scip), 0);
   cr_assert_eq(SCIPgetNBinImplVars(scip), type == SCIP_VARTYPE_BINARY ? 2 : 0);
   cr_assert_eq(SCIPgetNIntImplVars(scip), type == SCIP_VARTYPE_INTEGER ? 2 : 0);
}

Test(integeraggrow, implied_binary_variables_still_add_affine_consequence)
{
   impliedpair(SCIP_VARTYPE_BINARY);
   row("[nonlinear] <q>: (2*<x>+3*<y>)^2 <= 10;");
   transformedimpliedpair(SCIP_VARTYPE_BINARY);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 1);
   cr_assert_not_null(affine());
   cr_assert_eq(SCIPgetLhsLinear(scip, affine()), -3);
   cr_assert_eq(SCIPgetRhsLinear(scip, affine()), 3);
   cr_assert_not_null(SCIPfindCons(scip, "q"));
}

Test(integeraggrow, implied_integer_variables_still_add_affine_consequence)
{
   impliedpair(SCIP_VARTYPE_INTEGER);
   row("[nonlinear] <q>: (2*<x>-3*<y>)^2 <= 4;");
   transformedimpliedpair(SCIP_VARTYPE_INTEGER);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 1);
   cr_assert_not_null(affine());
   cr_assert_eq(SCIPgetLhsLinear(scip, affine()), -2);
   cr_assert_eq(SCIPgetRhsLinear(scip, affine()), 2);
   cr_assert_not_null(SCIPfindCons(scip, "q"));
}

Test(integeraggrow, signed_dyadic_primitive_interval_retains_source)
{
   SCIP_CONS* cut;
   integers();
   row("[nonlinear] <q>: (0.5*<x>-0.75*<y>-2)^2 <= 2;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 1);
   cr_assert_not_null(SCIPfindCons(scip, "q"));
   cut = affine(); cr_assert_not_null(cut);
   cr_assert_eq(SCIPgetNVarsLinear(scip, cut), 2);
   cr_assert_eq(SCIPgetLhsLinear(scip, cut), 3);
   cr_assert_eq(SCIPgetRhsLinear(scip, cut), 13);
   cr_assert_eq(SCIPgetValsLinear(scip, cut)[0], 2);
   cr_assert_eq(SCIPgetValsLinear(scip, cut)[1], -3);
}

Test(integeraggrow, concave_lower_side)
{
   integers();
   row("[nonlinear] <q>: -(2*<x>-3*<y>)^2 >= -5;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 1);
   cr_assert_eq(SCIPgetLhsLinear(scip, affine()), -2);
   cr_assert_eq(SCIPgetRhsLinear(scip, affine()), 2);
}

Test(integeraggrow, equality_keeps_two_root_source)
{
   integers();
   row("[nonlinear] <q>: (2*<x>-3*<y>)^2 == 4;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 1);
   cr_assert_eq(SCIPgetLhsLinear(scip, affine()), -2);
   cr_assert_eq(SCIPgetRhsLinear(scip, affine()), 2);
   cr_assert_not_null(SCIPfindCons(scip, "q"));
}

Test(integeraggrow, nonproportional_linear_declines)
{
   integers();
   row("[nonlinear] <q>: (2*<x>-3*<y>)^2+<x> <= 4;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 0);
}
Test(integeraggrow, rank_two_declines)
{
   integers();
   row("[nonlinear] <q>: <x>^2+<y>^2 <= 4;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 0);
}
Test(integeraggrow, continuous_factor_declines)
{
   variable("x", -5, 5, 0, SCIP_VARTYPE_INTEGER);
   variable("y", -5, 5, 0, SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <q>: (2*<x>-3*<y>)^2 <= 4;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 0);
}

Test(integeraggrow, unsupported_domain_under_zero_declines)
{
   integers();
   row("[nonlinear] <q>: (2*<x>-3*<y>)^2+0*log(<x>) <= 4;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 0);
}
Test(integeraggrow, source_owner_flags)
{
   integers();
   rowflags("[nonlinear] <q>: (2*<x>-3*<y>)^2 <= 4;", FALSE, FALSE);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 0);
}
Test(integeraggrow, disabled_current_owner_declines)
{
   SCIP_CONS* transformed;
   integers();
   row("[nonlinear] <q>: (2*<x>-3*<y>)^2 <= 4;");
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip, SCIPgetOrigConss(scip)[0], &transformed) );
   SCIP_CALL( SCIPdisableCons(scip, transformed) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 0);
}

Test(integeraggrow, unchecked_current_owner_declines)
{
   integers();
   rowflags("[nonlinear] <q>: (2*<x>-3*<y>)^2 <= 4;", TRUE, FALSE);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 0);
}
Test(integeraggrow, unenforced_current_owner_declines)
{
   integers();
   rowflags("[nonlinear] <q>: (2*<x>-3*<y>)^2 <= 4;", FALSE, TRUE);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 0);
}

Test(integeraggrow, mutated_live_expression_supplies_math)
{
   SCIP_CONS* transformed;
   SCIP_EXPR* expression;
   integers();
   row("[nonlinear] <q>: 1+<x>^2+2*<x>*<y>+<y>^2 <= 5;");
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip, SCIPgetOrigConss(scip)[0], &transformed) );
   expression = SCIPgetExprNonlinear(transformed);
   cr_assert_str_eq(SCIPexprhdlrGetName(SCIPexprGetHdlr(expression)), "sum");
   SCIPsetConstantExprSum(expression, -95);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 1);
   cr_assert_eq(SCIPgetLhsLinear(scip, affine()), -10);
   cr_assert_eq(SCIPgetRhsLinear(scip, affine()), 10);
}

Test(integeraggrow, hidden_clique_does_not_invalidate_row_consequence)
{
   SCIP_VAR* vars[2];
   SCIP_Bool infeasible;
   variable("x", 0, 1, 0, SCIP_VARTYPE_BINARY);
   variable("y", 0, 1, 0, SCIP_VARTYPE_BINARY);
   row("[nonlinear] <q>: (2*<x>+3*<y>)^2 <= 10;");
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "x"), &vars[0]) );
   SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "y"), &vars[1]) );
   SCIP_CALL( SCIPaddClique(scip, vars, NULL, 2, FALSE, &infeasible, NULL) );
   cr_assert_not(infeasible);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 1);
   cr_assert_eq(SCIPgetRhsLinear(scip, affine()), 3);
}

Test(integeraggrow, feature_off)
{
   integers();
   row("[nonlinear] <q>: (2*<x>-3*<y>)^2 <= 4;");
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/integeraggrow/enabled", FALSE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 0);
}
Test(integeraggrow, unrepresentable_primitive_coefficients_decline)
{
   integers();
   row("[nonlinear] <q>: (<x>+8.67361737988403547205962240695953369140625e-19*<y>)^2 <= 4;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 0);
}

Test(integeraggrow, arithmetic_bit_limit_declines)
{
   integers();
   row("[nonlinear] <q>: 1e-300*(<x>+<y>)^2 <= 1;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 0);
}

Test(integeraggrow, no_integer_between_real_roots)
{
   variable("x", -5, 5, 1, SCIP_VARTYPE_INTEGER);
   row("[nonlinear] <q>: (2*<x>-1)^2 <= 0.5;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(added(), 1);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_INFEASIBLE);
}

Test(integeraggrow, arbitrary_other_rows_and_continuous_objective)
{
   integers();
   variable("z", -10, 10, 1, SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <q>: (2*<x>-3*<y>)^2 <= 4;");
   row("[nonlinear] <other>: <x>^2-<z> <= 0;");
   row("[linear] <coupling>: <x>+<y> >= 2;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(added(), 1);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 1, 1e-7);
}

Test(integeraggrow, randomized_exact_grid_truth)
{
   unsigned int seed = 0x918273u;
   int trial;
   integers();
   for( trial = 0; trial < 120; ++trial )
   {
      char text[300];
      int w0, w1, b, bound, x, y, i;
      double a;
      SCIP_CONS* cut;
      SCIP_CONS** originals;
      int noriginals;
      seed = 1664525u*seed+1013904223u; w0 = 1+(int)(seed%5);
      seed = 1664525u*seed+1013904223u; w1 = 1+(int)(seed%5);
      if( trial%2 ) w1 = -w1;
      seed = 1664525u*seed+1013904223u; b = (int)(seed%17)-8;
      seed = 1664525u*seed+1013904223u; bound = (int)(seed%33)-8;
      a = trial%3 == 0 ? 0.25 : trial%3 == 1 ? 0.5 : 1;
      (void)SCIPsnprintf(text, sizeof(text),
         "[nonlinear] <q>: %.17g*(%d*<x>%+d*<y>)^2%+.17g*(%d*<x>%+d*<y>) <= %.17g;",
         a, w0, w1, b*0.5, w0, w1, bound*0.25);
      row(text);
      SCIP_CALL( SCIPpresolve(scip) );
      cr_assert_eq(added(), 1, "trial%d", trial);
      cut = affine(); cr_assert_not_null(cut, "trial%d", trial);
      for( x = -5; x <= 5; ++x ) for( y = -5; y <= 5; ++y )
      {
         int t = w0*x+w1*y;
         double value = 0;
         SCIP_Bool truth = a*t*t+0.5*b*t <= 0.25*bound;
         SCIP_Bool admitted;
         for( i = 0; i < SCIPgetNVarsLinear(scip, cut); ++i )
            value += SCIPgetValsLinear(scip, cut)[i]
               *(strcmp(SCIPvarGetName(SCIPgetVarsLinear(scip, cut)[i]), "t_x") == 0 ? x : y);
         admitted = value >= SCIPgetLhsLinear(scip, cut) && value <= SCIPgetRhsLinear(scip, cut);
         cr_assert_eq(truth, admitted, "trial%d x%d y%d", trial, x, y);
      }
      SCIP_CALL( SCIPfreeTransform(scip) );
      originals = SCIPgetOrigConss(scip); noriginals = SCIPgetNOrigConss(scip);
      cr_assert_eq(noriginals, 1);
      SCIP_CALL( SCIPdelCons(scip, originals[0]) );
   }
}

Test(integeraggrow, duplicate_inclusion_preserves_registered_owner)
{
   cr_assert_eq(SCIPincludePresolIntegeraggrow(scip), SCIP_INVALIDDATA);
   integers();
   row("[nonlinear] <q>: (2*<x>-3*<y>)^2 <= 4;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 1);
}

Test(integeraggrow, copied_problem_has_fresh_state_and_needs_no_dual_permission)
{
   SCIP* copy;
   SCIP_Bool valid;
   SCIP_Bool enabled;
   integers();
   row("[nonlinear] <q>: (2*<x>-3*<y>)^2 <= 4;");
   SCIP_CALL( SCIPsetBoolParam(scip, "misc/allowstrongdualreds", FALSE) );
   SCIP_CALL( SCIPsetBoolParam(scip, "misc/allowweakdualreds", FALSE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(added(), 1);
   SCIP_CALL( SCIPcreate(&copy) );
   SCIP_CALL( SCIPcopyOrig(scip, copy, NULL, NULL, "_copy", TRUE, FALSE, FALSE, &valid) );
   cr_assert(valid);
   cr_assert_eq(SCIPgetSubscipDepth(copy), 1);
   SCIP_CALL( SCIPgetBoolParam(copy, "presolving/integeraggrow/enabled", &enabled) );
   cr_assert(enabled);
   SCIP_CALL( SCIPpresolve(copy) );
   cr_assert_eq(SCIPpresolGetNAddConss(SCIPfindPresol(copy, "integeraggrow")), 1);
   cr_assert_not_null(SCIPfindCons(copy, "q"));
   SCIP_CALL( SCIPfree(&copy) );
}

static int retainedmapchecks;
static SCIP_DECL_PRESOLEXEC(probeRetainedMaps)
{
   int i;
   cr_assert_eq(SCIPgetNOrigConss(scip), 3);
   cr_assert_eq(added(), 1);
   for( i = 0; i < SCIPgetNOrigConss(scip); ++i )
   {
      SCIP_CONS* live;
      SCIP_CALL( SCIPgetTransformedCons(scip, SCIPgetOrigConss(scip)[i], &live) );
      cr_assert_not_null(live);
      cr_assert_not(SCIPconsIsDeleted(live));
   }
   ++retainedmapchecks;
   *result = SCIP_DIDNOTFIND;
   return SCIP_OKAY;
}

Test(integeraggrow, original_and_live_maps_keep_objective_offset_domains_and_rows)
{
   SCIP_VAR* originals[3];
   SCIP_VAR* transformed[3];
   SCIP_CONS* originalrows[3];
   SCIP_SOL* sol;
   SCIP_Bool feasible;
   int i;
   integers();
   variable("z", -10, 100, 2, SCIP_VARTYPE_CONTINUOUS);
   SCIP_CALL( SCIPaddOrigObjoffset(scip, 7.5) );
   retainedmapchecks = 0;
   /* Observe producer retention before ordinary handlers may remove redundant rows. */
   SCIP_CALL( SCIPincludePresolBasic(scip, NULL, "retainedmaps", "check producer row retention",
      190000000, 1, SCIP_PRESOLTIMING_FAST, probeRetainedMaps, NULL) );
   row("[nonlinear] <q>: (2*<x>-3*<y>)^2 <= 4;");
   row("[nonlinear] <other>: <x>^2-<z> <= 0;");
   row("[linear] <coupling>: <x>+<y> >= 2;");
   for( i = 0; i < 3; ++i )
   {
      originals[i] = SCIPgetOrigVars(scip)[i];
      originalrows[i] = SCIPgetOrigConss(scip)[i];
   }
   SCIP_CALL( SCIPtransformProb(scip) );
   for( i = 0; i < 3; ++i )
      SCIP_CALL( SCIPgetTransformedVar(scip, originals[i], &transformed[i]) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(added(), 1);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 9.5, 1e-7);
   cr_assert_eq(retainedmapchecks, 1);
   cr_assert_eq(SCIPgetNOrigVars(scip), 3);
   cr_assert_eq(SCIPgetNOrigConss(scip), 3);
   cr_assert_eq(SCIPgetOrigObjoffset(scip), 7.5);
   sol = SCIPgetBestSol(scip);
   cr_assert_not_null(sol);
   SCIP_CALL( SCIPcheckSolOrig(scip, sol, &feasible, TRUE, TRUE) );
   cr_assert(feasible);
   for( i = 0; i < 3; ++i )
   {
      SCIP_CONS* live;
      cr_assert_eq(originals[i], SCIPgetOrigVars(scip)[i]);
      cr_assert_eq(originalrows[i], SCIPgetOrigConss(scip)[i]);
      SCIP_CALL( SCIPgetTransformedCons(scip, originalrows[i], &live) );
      cr_assert_not_null(live);
      cr_assert_float_eq(SCIPgetSolVal(scip, sol, originals[i]),
         SCIPgetSolVal(scip, sol, transformed[i]), 1e-9);
      cr_assert_eq(SCIPvarGetObj(originals[i]), i == 2 ? 2 : 0);
      cr_assert_eq(SCIPvarGetLbOriginal(originals[i]), i == 2 ? -10 : -5);
      cr_assert_eq(SCIPvarGetUbOriginal(originals[i]), i == 2 ? 100 : 5);
      cr_assert_eq(SCIPvarGetType(originals[i]), i == 2 ? SCIP_VARTYPE_CONTINUOUS : SCIP_VARTYPE_INTEGER);
   }
}

#else
Test(integeraggrow, unavailable_enable_reports_and_remains_off)
{
   SCIP* owner;
   SCIP_Bool enabled = TRUE;
   SCIP_CALL( SCIPcreate(&owner) );
   SCIP_CALL( SCIPincludeDefaultPlugins(owner) );
   cr_assert_not_null(SCIPfindPresol(owner, "integeraggrow"));
   cr_assert_eq(SCIPsetBoolParam(owner, "presolving/integeraggrow/enabled", TRUE), SCIP_INVALIDCALL);
   SCIP_CALL( SCIPgetBoolParam(owner, "presolving/integeraggrow/enabled", &enabled) );
   cr_assert_not(enabled);
   SCIP_CALL( SCIPfree(&owner) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}
#endif
