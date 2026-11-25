/* Copyright (c) 2026. Licensed under the Apache License, Version 2.0. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/pub_presol.h"
#include "scip/cons_linear.h"
#include <math.h>
#include "scip/presol_binaryaliases.h"
#include "include/scip_test.h"

static SCIP* scip;
static SCIP_VAR* vars[4];

static void setup(void)
{
   const char* names[] = {"x0", "x1", "x2", "w"};
   int i;
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   if( SCIPfindPresol(scip, "binaryaliases") == NULL )
      SCIP_CALL( SCIPincludePresolBinaryaliases(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "binaryaliases") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetSeparating(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/binaryaliases/maxrounds", 1) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/binaryaliases/enabled", TRUE) );
   for( i = 0; i < 4; ++i )
   {
      SCIP_CALL( SCIPcreateVarBasic(scip, &vars[i], names[i], i == 3 ? -SCIPinfinity(scip) : 0.0,
         i == 3 ? SCIPinfinity(scip) : 1.0, i == 3 ? 1.0 : 0.0,
         i == 3 ? SCIP_VARTYPE_CONTINUOUS : SCIP_VARTYPE_BINARY) );
      SCIP_CALL( SCIPaddVar(scip, vars[i]) );
   }
}
static void teardown(void)
{
   int i;
   for( i = 0; i < 4; ++i )
      SCIP_CALL( SCIPreleaseVar(scip, &vars[i]) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}
static void addcons(const char* text)
{
   SCIP_CONS* cons;
   SCIP_Bool success;
   SCIP_CALL( SCIPparseCons(scip, &cons, text, TRUE, TRUE, TRUE, TRUE, TRUE,
      FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
}
static int reductions(void)
{
   SCIP_PRESOL* presol = SCIPfindPresol(scip, "binaryaliases");
   return SCIPpresolGetNFixedVars(presol) + SCIPpresolGetNAggrVars(presol);
}
TestSuite(binaryaliases, .init = setup, .fini = teardown);

Test(binaryaliases, endpoint_aliases)
{
   addcons("[linear] <link>: <x0> + <x1> -2<x2> == 0;");
   addcons("[nonlinear] <obj>: <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_geq(SCIPpresolGetNAggrVars(SCIPfindPresol(scip, "binaryaliases")), 2);
}
Test(binaryaliases, endpoint_complements)
{
   addcons("[linear] <link>: <x0> - <x1> -2<x2> == -1;");
   addcons("[nonlinear] <obj>: <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_geq(SCIPpresolGetNAggrVars(SCIPfindPresol(scip, "binaryaliases")), 2);
}
Test(binaryaliases, ordinary_pair_equality_is_left_to_linear_handler)
{
   addcons("[linear] <link>: <x0> + <x1> == 1;");
   addcons("[nonlinear] <obj>: <x0>*<x2> - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 0.0, 1e-8);
}
Test(binaryaliases, canceled_participant_does_not_make_pair_multiway)
{
   SCIP_CONS* cons;
   SCIP_VAR* participants[4] = {vars[0], vars[1], vars[2], vars[2]};
   SCIP_Real coefficients[4] = {1.0, 1.0, 2.0, -2.0};
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "padded-pair", 4, participants, coefficients, 1.0, 1.0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   addcons("[nonlinear] <obj>: <x0>*<x2> - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}
Test(binaryaliases, endpoint_requires_constant_alignment)
{
   addcons("[linear] <link>: <x0> + <x1> -2<x2> == 0.00000001;");
   addcons("[nonlinear] <obj>: <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}
/* The endpoint row (1+2^-22) x0 = x1 + 2^-22 x2 implies x2 = x0 at exact
 * binaries, but SCIP accepts x0 = x1 = 0, x2 = 1 (residual 2^-22 < feastol).
 * The smallest other coefficient does not exceed the row allowance. */
Test(binaryaliases, endpoint_margin_below_row_allowance_declines)
{
   SCIP_SOL* sol;
   SCIP_Bool accepted = FALSE;
   addcons("[linear] <link>: 1.0000002384185791015625<x0> -<x1> -0.0000002384185791015625<x2> == 0;");
   addcons("[nonlinear] <obj>: <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPcreateOrigSol(scip, &sol, NULL) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, vars[2], 1.0) );
   SCIP_CALL( SCIPcheckSolOrig(scip, sol, &accepted, FALSE, FALSE) );
   SCIP_CALL( SCIPfreeSol(scip, &sol) );
   cr_assert(accepted);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}
/* F = 1e-7 x0 + x0 x1 passes the exact test |H_0| > |q_01| by 2e-7, but the
 * accepted point x0 = 1, x1 = -1e-6 has F = -9e-7, below every point with
 * x0 = 0. The widened test refuses. */
Test(binaryaliases, field_margin_below_integrality_allowance_declines)
{
   SCIP_SOL* sol;
   SCIP_Bool accepted = FALSE;
   addcons("[nonlinear] <obj>: 0.0000001*<x0> + <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPcreateOrigSol(scip, &sol, NULL) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, vars[0], 1.0) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, vars[1], -1e-6) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, vars[3], 1e-7 - 1e-6) );
   SCIP_CALL( SCIPcheckSolOrig(scip, sol, &accepted, FALSE, FALSE) );
   SCIP_CALL( SCIPfreeSol(scip, &sol) );
   cr_assert(accepted);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}
/* Both routes must include the value that rounds up in SCIP's floor test.
 * The model coefficients put each strict margin between the old and new
 * thresholds at feastol = 1e-8. */
static void checkFloorBoundary(SCIP_Real y, SCIP_Real z, SCIP_Real carrier)
{
   SCIP_SOL* sol;
   SCIP_Bool accepted = FALSE;
   SCIP_Real tau = SCIPfeastol(scip);
   SCIP_Real x = 1.0 - tau;
   cr_assert(1.0 - x > tau + ldexp(tau, -30));
   cr_assert(SCIPisFeasIntegral(scip, x));
   SCIP_CALL( SCIPcreateOrigSol(scip, &sol, NULL) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, vars[0], x) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, vars[1], y) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, vars[2], z) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, vars[3], carrier) );
   SCIP_CALL( SCIPcheckSolOrig(scip, sol, &accepted, FALSE, FALSE) );
   SCIP_CALL( SCIPfreeSol(scip, &sol) );
   cr_assert(accepted);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}
Test(binaryaliases, endpoint_margin_includes_floor_rounding)
{
   SCIP_CONS* cons;
   SCIP_Real small = 0x1.602ff7p-25;
   SCIP_Real coefs[] = { -(1.0 + small), 1.0, small };
   SCIP_CALL( SCIPsetRealParam(scip, "numerics/feastol", 1e-8) );
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "link", 3, vars, coefs, 0.0, 0.0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   addcons("[nonlinear] <obj>: <x0>*<x1> - <w> <= 0;");
   SCIP_Real boundary = 1.0 - SCIPfeastol(scip);
   checkFloorBoundary(boundary, boundary, boundary * boundary);
}
Test(binaryaliases, quadratic_margin_includes_floor_rounding)
{
   SCIP_CALL( SCIPsetRealParam(scip, "numerics/feastol", 1e-8) );
   addcons("[nonlinear] <obj>: 3.00000149e-8*<x0> + <x0>*<x1> - <w> <= 0;");
   checkFloorBoundary(0.0, 0.0, 3.00000149e-8);
}
/* Endpoint activity error counts raw entries: 2^53 x3 - 2^53 x3 cancels in the
 * merged row but makes SCIP accept x0 = 1, x1 = x2 = 0, x3 = 1. */
Test(binaryaliases, endpoint_error_counts_duplicate_entries)
{
   SCIP_CONS* cons;
   SCIP_VAR* extra;
   SCIP_VAR* entries[5];
   SCIP_Real coefficients[5] = {1.0, 1.0, -2.0, 9007199254740992.0, -9007199254740992.0};
   SCIP_CALL( SCIPcreateVarBasic(scip, &extra, "x3", 0.0, 1.0, 0.0, SCIP_VARTYPE_BINARY) );
   SCIP_CALL( SCIPaddVar(scip, extra) );
   entries[0] = vars[0]; entries[1] = vars[1]; entries[2] = vars[2]; entries[3] = extra; entries[4] = extra;
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "link", 5, entries, coefficients, 0.0, 0.0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   addcons("[nonlinear] <obj>: <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
   SCIP_CALL( SCIPreleaseVar(scip, &extra) );
}
/* SCIP evaluates the stored tree: with K = 2^30 + 0.5 the products near 2^60
 * round by 256, although the expanded polynomial is x0*x1 + 0.25*x0. */
Test(binaryaliases, strict_error_follows_the_stored_tree)
{
   addcons("[nonlinear] <obj>: -1152921504606846976 + (<x0> + 1073741824.5)*(<x1> + 1073741824.5)"
      " - 1073741824.5*<x0> - 1073741824.5*<x1> + 0.25*<x0> - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}
/* x0^2 = x0 holds only at exact binaries; the strict route refuses it. */
Test(binaryaliases, collapsed_square_declines)
{
   addcons("[nonlinear] <obj>: 6*<x0>^2 + <x1> + <x2> + <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}
Test(binaryaliases, nonlinear_domain_declines_alias)
{
   addcons("[linear] <link>: <x0> + <x1> -2<x2> == 0;");
   addcons("[nonlinear] <obj>: log(<x0>+1) - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}
Test(binaryaliases, field_fixing)
{
   addcons("[nonlinear] <obj>: 6*<x0> + <x1> + <x2> + <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_geq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "binaryaliases")), 2);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 0.0, 1e-8);
}
Test(binaryaliases, pendant_bond_is_not_published)
{
   addcons("[nonlinear] <obj>: -10*<x0> -10*<x1> +20*<x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(reductions(), 0);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), -10.0, 1e-8);
}
Test(binaryaliases, interacting_bond_is_published)
{
   addcons("[nonlinear] <obj>: -21*<x0> -21*<x1> -2*<x2> +40*<x0>*<x1> +2*<x0>*<x2> +2*<x1>*<x2> - <w> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPpresolGetNAggrVars(SCIPfindPresol(scip, "binaryaliases")), 1);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), -21.0, 1e-8);
}
Test(binaryaliases, unpublished_leaf_lemma_enables_later_published_bond)
{
   SCIP_VAR* extra;
   double optimum = SCIPinfinity(scip);
   int mask;
   SCIP_CALL( SCIPcreateVarBasic(scip, &extra, "x3", 0.0, 1.0, 0.0, SCIP_VARTYPE_BINARY) );
   SCIP_CALL( SCIPaddVar(scip, extra) );
   /* Spin fields (6,-6,4,4), edges q01=-8,q12=-6,q13=q23=2.
    * The leaf identity s0=s1 is omitted, but its field update makes the
    * degree-two identity s1=s2 strict. Reverse and final tests tie. */
   addcons("[nonlinear] <obj>: 7*<x0> +3*<x1> +4*<x2> -8*<x0>*<x1> -6*<x1>*<x2> +2*<x1>*<x3> +2*<x2>*<x3> - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNAggrVars(SCIPfindPresol(scip, "binaryaliases")), 1);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "binaryaliases")), 0);
   for( mask = 0; mask < 16; ++mask )
   {
      int x0 = mask & 1;
      int x1 = (mask >> 1) & 1;
      int x2 = (mask >> 2) & 1;
      int x3 = (mask >> 3) & 1;
      double value = 7*x0 + 3*x1 + 4*x2 - 8*x0*x1 - 6*x1*x2 + 2*x1*x3 + 2*x2*x3;
      optimum = MIN(optimum, value);
   }
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), optimum, 1e-8);
   cr_assert_float_eq(SCIPgetDualbound(scip), optimum, 1e-8);
   SCIP_CALL( SCIPreleaseVar(scip, &extra) );
}
Test(binaryaliases, unpublished_leaf_lemma_enables_later_field_fixing)
{
   /* Spin fields (6,0,0), edges q01=-8,q12=2. The omitted leaf
    * identity changes field1 to6, then fixes x1=0 and x2=1. */
   addcons("[nonlinear] <obj>: 7*<x0> +3*<x1> -<x2> -8*<x0>*<x1> +2*<x1>*<x2> -<w> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPpresolGetNAggrVars(SCIPfindPresol(scip, "binaryaliases")), 0);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "binaryaliases")), 2);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), -1.0, 1e-8);
   cr_assert_float_eq(SCIPgetDualbound(scip), -1.0, 1e-8);
}
Test(binaryaliases, tied_domination_declines)
{
   addcons("[nonlinear] <obj>: <x0> - <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}
Test(binaryaliases, side_constraint_protects_flip)
{
   addcons("[linear] <side>: <x0> == 1;");
   addcons("[nonlinear] <obj>: 6*<x0> + <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(reductions(), 0);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 6.0, 1e-8);
}
Test(binaryaliases, finite_carrier_refuses)
{
   SCIP_CALL( SCIPchgVarLb(scip, vars[3], 5.0) );
   addcons("[nonlinear] <obj>: 6*<x0> + <x0>*<x1> - <w> == 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(reductions(), 0);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 6.0, 1e-8);
}
Test(binaryaliases, maximization_orientation)
{
   SCIP_CALL( SCIPsetObjsense(scip, SCIP_OBJSENSE_MAXIMIZE) );
   addcons("[nonlinear] <obj>: 6*<x0> + <x1> + <x2> + <x0>*<x1> - <w> >= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_geq(reductions(), 2);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 9.0, 1e-8);
}
Test(binaryaliases, disabled_has_no_reductions)
{
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/binaryaliases/enabled", FALSE) );
   addcons("[nonlinear] <obj>: 6*<x0> + <x1> + <x2> + <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}

Test(binaryaliases, hidden_domain_under_zero_multiplier)
{
   addcons("[linear] <link>: <x0> + <x1> -2<x2> == 0;");
   addcons("[nonlinear] <obj>: 0*log(<x0>) + <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}
Test(binaryaliases, direct_objective_and_scaled_carrier)
{
   SCIP_CALL( SCIPchgVarObj(scip, vars[0], -3.0) );
   SCIP_CALL( SCIPchgVarObj(scip, vars[3], 3.0) );
   addcons("[nonlinear] <obj>: 6*<x0> + <x1> + <x0>*<x1> -2*<w> <= 4;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_geq(reductions(), 1);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), -6.0, 1e-8);
}
Test(binaryaliases, exhaustive_small_quadratics)
{
   int trial;
   unsigned int state = 19;
   for( trial = 0; trial < 48; ++trial )
   {
      char text[1024];
      int coefficients[6];
      int i;
      int mask;
      double optimum = trial % 2 ? -1e20 : 1e20;
      if( trial > 0 )
      {
         teardown();
         setup();
      }
      for( i = 0; i < 6; ++i )
      {
         state = 1664525u * state + 1013904223u;
         coefficients[i] = (int)((state >> 16) % 15u) - 7;
      }
      if( trial % 2 )
         SCIP_CALL( SCIPsetObjsense(scip, SCIP_OBJSENSE_MAXIMIZE) );
      (void) SCIPsnprintf(text, sizeof(text),
         "[nonlinear] <obj>: %d*<x0> %+d*<x1> %+d*<x2> %+d*<x0>*<x1> %+d*<x0>*<x2> %+d*<x1>*<x2> -<w> %s 0;",
         coefficients[0], coefficients[1], coefficients[2], coefficients[3], coefficients[4], coefficients[5],
         trial % 2 ? ">=" : "<=");
      addcons(text);
      for( mask = 0; mask < 8; ++mask )
      {
         int x = mask & 1;
         int y = (mask >> 1) & 1;
         int z = (mask >> 2) & 1;
         double value = coefficients[0]*x + coefficients[1]*y + coefficients[2]*z
            + coefficients[3]*x*y + coefficients[4]*x*z + coefficients[5]*y*z;
         optimum = trial % 2 ? MAX(optimum, value) : MIN(optimum, value);
      }
      SCIP_CALL( SCIPsolve(scip) );
      cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL, "trial %d", trial);
      cr_assert_float_eq(SCIPgetPrimalbound(scip), optimum, 1e-7, "trial %d", trial);
   }
}

Test(binaryaliases, active_pricer_declines)
{
   SCIP_CALL( SCIPincludePricerBasic(scip, NULL, "alias-pricer", "test", 0, FALSE,
      pricerRedcostTest, NULL, NULL) );
   SCIP_CALL( SCIPactivatePricer(scip, SCIPfindPricer(scip, "alias-pricer")) );
   addcons("[nonlinear] <obj>: 6*<x0> + <x1> + <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}
Test(binaryaliases, modifiable_row_declines)
{
   SCIP_CONS* cons;
   SCIP_Bool success;
   SCIP_CALL( SCIPparseCons(scip, &cons, "[linear] <link>: <x0> + <x1> -2<x2> == 0;",
      TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, TRUE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   addcons("[nonlinear] <obj>: <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}

Test(binaryaliases, live_transformed_side_constraint)
{
   SCIP_VAR* transformed;
   SCIP_CONS* side;
   SCIP_Real one = 1.0;
   addcons("[nonlinear] <obj>: 6*<x0> + <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, vars[0], &transformed) );
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &side, "live-side", 1, &transformed, &one, 1.0, 1.0) );
   SCIP_CALL( SCIPaddCons(scip, side) );
   SCIP_CALL( SCIPreleaseCons(scip, &side) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(reductions(), 0);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 6.0, 1e-8);
}

Test(binaryaliases, weak_implied_continuous_is_not_a_binary_source)
{
   SCIP_Bool infeasible;
   SCIP_CALL( SCIPchgVarType(scip, vars[0], SCIP_VARTYPE_CONTINUOUS, &infeasible) );
   cr_assert_not(infeasible);
   SCIP_CALL( SCIPchgVarImplType(scip, vars[0], SCIP_IMPLINTTYPE_WEAK, &infeasible) );
   cr_assert_not(infeasible);
   addcons("[nonlinear] <obj>: 6*<x0> + <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}
Test(binaryaliases, disabled_transformed_row_declines)
{
   SCIP_CONS* transformed;
   addcons("[nonlinear] <obj>: 6*<x0> + <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPtransformProb(scip) );
   transformed = SCIPgetConss(scip)[0];
   SCIP_CALL( SCIPdisableCons(scip, transformed) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}

Test(binaryaliases, hidden_clique_declines_objective_flips)
{
   SCIP_VAR* transformed[2];
   SCIP_Bool infeasible;
   addcons("[nonlinear] <obj>: -6*<x0> -6*<x1> + <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, vars[0], &transformed[0]) );
   SCIP_CALL( SCIPgetTransformedVar(scip, vars[1], &transformed[1]) );
   SCIP_CALL( SCIPaddClique(scip, transformed, NULL, 2, FALSE, &infeasible, NULL) );
   cr_assert_not(infeasible);
   cr_assert_gt(SCIPgetNCliques(scip), 0);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}
Test(binaryaliases, hidden_carrier_implication_declines)
{
   SCIP_VAR* transformed;
   SCIP_VAR* carrier;
   SCIP_Bool infeasible;
   addcons("[nonlinear] <obj>: -6*<x0> -6*<x1> + <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, vars[0], &transformed) );
   SCIP_CALL( SCIPgetTransformedVar(scip, vars[3], &carrier) );
   SCIP_CALL( SCIPaddVarImplication(scip, transformed, TRUE, carrier, SCIP_BOUNDTYPE_LOWER, 0.0,
      &infeasible, NULL) );
   cr_assert_not(infeasible);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}

Test(binaryaliases, reviewer_scaled_signed_carrier_exact_cube)
{
   unsigned int seed = 73391u;
   int trial;
   for( trial = 0; trial < 64; ++trial )
   {
      SCIP_Real p[6];
      SCIP_Real direct[3];
      SCIP_Real cw = (trial % 4 < 2) ? 3.0 : -3.0;
      SCIP_Real a;
      SCIP_Real best;
      SCIP_Bool maximize = trial % 2;
      char row[1024];
      int i;
      int mask;
      if( trial > 0 )
      {
         teardown();
         setup();
      }
      a = ((maximize ? -cw : cw) > 0.0) ? -2.0 : 2.0;
      if( maximize )
         SCIP_CALL( SCIPsetObjsense(scip, SCIP_OBJSENSE_MAXIMIZE) );
      SCIP_CALL( SCIPchgVarObj(scip, vars[3], cw) );
      SCIP_CALL( SCIPaddOrigObjoffset(scip, 13.5) );
      for( i = 0; i < 6; ++i )
      {
         seed = 1664525u * seed + 1013904223u;
         p[i] = ((int)((seed >> 15) % 49u) - 24) / 4.0;
      }
      for( i = 0; i < 3; ++i )
      {
         seed = 1664525u * seed + 1013904223u;
         direct[i] = ((int)((seed >> 15) % 17u) - 8) / 2.0;
         SCIP_CALL( SCIPchgVarObj(scip, vars[i], direct[i]) );
      }
      (void)SCIPsnprintf(row, sizeof(row),
         "[nonlinear] <obj>: %.17g*<x0> %+.17g*<x1> %+.17g*<x2> %+.17g*<x0>*<x1> %+.17g*<x0>*<x2> %+.17g*<x1>*<x2> %+.17g*<w> %s 1.75;",
         p[0], p[1], p[2], p[3], p[4], p[5], a, trial % 3 ? "<=" : "==");
      addcons(row);
      best = maximize ? -SCIPinfinity(scip) : SCIPinfinity(scip);
      for( mask = 0; mask < 8; ++mask )
      {
         int x = mask & 1;
         int y = (mask >> 1) & 1;
         int z = (mask >> 2) & 1;
         SCIP_Real poly = p[0]*x + p[1]*y + p[2]*z + p[3]*x*y + p[4]*x*z + p[5]*y*z;
         SCIP_Real value = cw*(1.75-poly)/a + direct[0]*x + direct[1]*y + direct[2]*z + 13.5;
         best = maximize ? MAX(best, value) : MIN(best, value);
      }
      SCIP_CALL( SCIPsolve(scip) );
      cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL, "trial %d", trial);
      cr_assert_float_eq(SCIPgetPrimalbound(scip), best, 1e-7, "trial %d", trial);
      cr_assert_float_eq(SCIPgetDualbound(scip), best, 1e-7, "trial %d", trial);
   }
}

Test(binaryaliases, reviewer_endpoint_weakening_uses_live_row)
{
   SCIP_CONS* live;
   addcons("[linear] <link>: <x0> + <x1> -2<x2> == 0;");
   addcons("[nonlinear] <obj>: <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip, SCIPgetOrigConss(scip)[0], &live) );
   SCIP_CALL( SCIPchgLhsLinear(scip, live, -2.0) );
   SCIP_CALL( SCIPchgRhsLinear(scip, live, 2.0) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}

Test(binaryaliases, reviewer_two_sided_carrier_refuses)
{
   addcons("[nonlinear] <obj>: 6*<x0> + <x1> + <x2> - <w> >= -1;");
   {
      SCIP_CONS* cons = SCIPgetOrigConss(scip)[0];
      SCIP_CALL( SCIPchgRhsNonlinear(scip, cons, 1.0) );
   }
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}

/* A no-constraint handler owns a global x0+x1>=1 restriction. It installs
 * the corresponding downward locks independently of constraint objects. */
static SCIP_VAR* hiddenLocked[2];
static SCIP_Bool hiddenLocksInstalled;
static int hiddenChecks;

static SCIP_DECL_CONSINIT(initHiddenRestriction)
{
   int i;
   for( i = 0; i < 2; ++i )
   {
      SCIP_CALL( SCIPgetTransformedVar(scip, vars[i], &hiddenLocked[i]) );
      SCIP_CALL( SCIPaddVarLocksType(scip, hiddenLocked[i], SCIP_LOCKTYPE_MODEL, 1, 0) );
   }
   hiddenLocksInstalled = TRUE;
   return SCIP_OKAY;
}
static SCIP_DECL_CONSEXIT(exitHiddenRestriction)
{
   int i;
   if( hiddenLocksInstalled )
      for( i = 0; i < 2; ++i )
         SCIP_CALL( SCIPaddVarLocksType(scip, hiddenLocked[i], SCIP_LOCKTYPE_MODEL, -1, 0) );
   hiddenLocksInstalled = FALSE;
   return SCIP_OKAY;
}
static SCIP_DECL_CONSCHECK(checkHiddenRestriction)
{
   ++hiddenChecks;
   *result = SCIPgetSolVal(scip, sol, vars[0]) + SCIPgetSolVal(scip, sol, vars[1]) < 1.0 - 1e-6
      ? SCIP_INFEASIBLE : SCIP_FEASIBLE;
   return SCIP_OKAY;
}
static SCIP_RETCODE enforceHiddenRestriction(SCIP* scip, SCIP_RESULT* result)
{
   if( SCIPgetSolVal(scip, NULL, vars[0]) + SCIPgetSolVal(scip, NULL, vars[1]) < 1.0 - 1e-6 )
   {
      SCIP_CONS* row;
      SCIP_VAR* variables[2] = {vars[0], vars[1]};
      SCIP_Real values[2] = {1.0, 1.0};
      SCIP_CALL( SCIPcreateConsBasicLinear(scip, &row, "hidden-owner-row", 2, variables, values,
         1.0, SCIPinfinity(scip)) );
      SCIP_CALL( SCIPaddCons(scip, row) );
      SCIP_CALL( SCIPreleaseCons(scip, &row) );
      *result = SCIP_CONSADDED;
   }
   else
      *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}
static SCIP_DECL_CONSENFOLP(enforceHiddenRestrictionLp)
{
   return enforceHiddenRestriction(scip, result);
}
static SCIP_DECL_CONSENFOPS(enforceHiddenRestrictionPs)
{
   return enforceHiddenRestriction(scip, result);
}
static SCIP_DECL_CONSLOCK(lockHiddenRestriction)
{
   /* Global variable locks are installed/removed in init/exit, since this
    * handler has no constraint objects whose lock callbacks could own them. */
   return SCIP_OKAY;
}
Test(binaryaliases, unknown_global_feasibility_handler_with_locks_declines)
{
   SCIP_CONSHDLR* handler;
   SCIP_SOL* point;
   SCIP_Bool feasible;
   SCIP_CALL( SCIPincludeConshdlrBasic(scip, &handler, "hidden-alias-feasibility", "global test restriction",
      1000000, 1000000, 1, FALSE, enforceHiddenRestrictionLp, enforceHiddenRestrictionPs,
      checkHiddenRestriction, lockHiddenRestriction, NULL) );
   SCIP_CALL( SCIPsetConshdlrInit(scip, handler, initHiddenRestriction) );
   SCIP_CALL( SCIPsetConshdlrExit(scip, handler, exitHiddenRestriction) );
   addcons("[nonlinear] <obj>: 6*<x0> +6*<x1> +<x0>*<x1> -<w> <= 0;");
   SCIP_CALL( SCIPtransformProb(scip) );
   cr_assert(hiddenLocksInstalled);
   cr_assert_gt(SCIPvarGetNLocksDownType(hiddenLocked[0], SCIP_LOCKTYPE_MODEL), 0);
   cr_assert_gt(SCIPvarGetNLocksDownType(hiddenLocked[1], SCIP_LOCKTYPE_MODEL), 0);
   SCIP_CALL( SCIPcreateSol(scip, &point, NULL) );
   SCIP_CALL( SCIPsetSolVal(scip, point, vars[0], 0.0) );
   SCIP_CALL( SCIPsetSolVal(scip, point, vars[1], 0.0) );
   SCIP_CALL( SCIPsetSolVal(scip, point, vars[2], 0.0) );
   SCIP_CALL( SCIPsetSolVal(scip, point, vars[3], 0.0) );
   hiddenChecks = 0;
   SCIP_CALL( SCIPcheckSol(scip, point, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible) );
   cr_assert_not(feasible);
   cr_assert_gt(hiddenChecks, 0);
   SCIP_CALL( SCIPfreeSol(scip, &point) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 6.0, 1e-7);
}

Test(binaryaliases, active_counting_mode_declines_objective_reductions)
{
   SCIP_CALL( SCIPsetBoolParam(scip, "constraints/countsols/active", TRUE) );
   cr_assert(SCIPallowStrongDualReds(scip));
   addcons("[nonlinear] <obj>: 6*<x0> +6*<x1> +<x0>*<x1> -<w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}

static SCIP_CONS* boundedLink;
static SCIP_VAR* boundedExtra;
static SCIP_DECL_PRESOLEXEC(aggregateBoundedExtra)
{
   SCIP_VAR* target;
   SCIP_VAR* xs[2];
   SCIP_CONS* row;
   SCIP_Real coefficients[2] = {0.25, 0.25};
   SCIP_Bool infeasible;
   SCIP_Bool aggregated;
   *result = SCIP_DIDNOTRUN;
   if( nrounds != 0 ) return SCIP_OKAY;
   SCIP_CALL( SCIPgetTransformedVar(scip, boundedExtra, &target) );
   if( SCIPvarGetStatus(target) != SCIP_VARSTATUS_LOOSE ) return SCIP_OKAY;
   SCIP_CALL( SCIPgetTransformedVar(scip, vars[0], &xs[0]) );
   SCIP_CALL( SCIPgetTransformedVar(scip, vars[1], &xs[1]) );
   SCIP_CALL( SCIPmultiaggregateVar(scip, target, 2, xs, coefficients, 0.0, &infeasible, &aggregated) );
   cr_assert(!infeasible && aggregated);
   SCIP_CALL( SCIPgetTransformedCons(scip, boundedLink, &row) );
   SCIP_CALL( SCIPdelCons(scip, row) );
   ++*naggrvars;
   ++*ndelconss;
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

Test(binaryaliases, bounded_inactive_original_variable_declines)
{
   SCIP_PRESOL* presol;
   SCIP_CALL( SCIPcreateVarBasic(scip, &boundedExtra, "bounded-extra", 0.0, 0.25, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, boundedExtra) );
   addcons("[linear] <bounded-link>: <bounded-extra> -0.25<x0> -0.25<x1> == 0;");
   boundedLink = SCIPfindCons(scip, "bounded-link");
   addcons("[nonlinear] <obj>: -6*<x0> -6*<x1> +<x0>*<x1> -<w> <= 0;");
   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, "test-bounded-extra", "eliminate a defining source equality",
      300000000, 1, SCIP_PRESOLTIMING_FAST, aggregateBoundedExtra, NULL) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_gt(SCIPgetNFixedVars(scip), 0);
   cr_assert_eq(reductions(), 0);
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), -6.0, 1e-7);
   SCIP_CALL( SCIPreleaseVar(scip, &boundedExtra) );
}

Test(binaryaliases, implied_integral_carrier_declines)
{
   SCIP_Bool infeasible;
   SCIP_CALL( SCIPchgVarImplType(scip, vars[3], SCIP_IMPLINTTYPE_WEAK, &infeasible) );
   cr_assert_not(infeasible);
   addcons("[nonlinear] <obj>: 6*<x0> +6*<x1> +<x0>*<x1> -<w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 0.0, 1e-7);
}

Test(binaryaliases, default_registration_is_enabled)
{
   SCIP* fresh;
   SCIP_Bool enabled = FALSE;
   SCIP_CALL( SCIPcreate(&fresh) );
   SCIP_CALL( SCIPincludeDefaultPlugins(fresh) );
   cr_assert_not_null(SCIPfindPresol(fresh, "binaryaliases"));
   SCIP_CALL( SCIPgetBoolParam(fresh, "presolving/binaryaliases/enabled", &enabled) );
   cr_assert(enabled);
   SCIP_CALL( SCIPfree(&fresh) );
}

Test(binaryaliases, copied_original_preserves_enabled_reductions)
{
   SCIP* copy;
   SCIP_Bool valid;
   SCIP_Bool enabled = FALSE;
   addcons("[nonlinear] <obj>: -21*<x0> -21*<x1> -2*<x2> +40*<x0>*<x1> +2*<x0>*<x2> +2*<x1>*<x2> - <w> <= 0;");
   SCIP_CALL( SCIPcreate(&copy) );
   SCIP_CALL( SCIPcopyOrig(scip, copy, NULL, NULL, "-copy", FALSE, FALSE, FALSE, &valid) );
   cr_assert(valid);
   SCIP_CALL( SCIPgetBoolParam(copy, "presolving/binaryaliases/enabled", &enabled) );
   cr_assert(enabled);
   cr_assert_gt(SCIPgetSubscipDepth(copy), 0);
   SCIP_CALL( SCIPsolve(copy) );
   cr_assert_eq(SCIPgetStatus(copy), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPpresolGetNAggrVars(SCIPfindPresol(copy, "binaryaliases")), 1);
   cr_assert_float_eq(SCIPgetPrimalbound(copy), -21.0, 1e-8);
   SCIP_CALL( SCIPfree(&copy) );
   cr_assert_eq(reductions(), 0);
}

Test(binaryaliases, objective_requires_strong_dual_permission)
{
   SCIP_CALL( SCIPsetBoolParam(scip, "misc/allowstrongdualreds", FALSE) );
   addcons("[nonlinear] <obj>: 6*<x0> + <x1> + <x2> + <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(reductions(), 0);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 0.0, 1e-8);
}

Test(binaryaliases, endpoint_without_dual_permission_reconstructs_original_solution)
{
   SCIP_Bool feasible;
   SCIP_SOL* best;
   SCIP_CALL( SCIPsetBoolParam(scip, "misc/allowstrongdualreds", FALSE) );
   SCIP_CALL( SCIPchgVarObj(scip, vars[2], -2.0) );
   addcons("[linear] <link>: <x0> - <x1> -2<x2> == -1;");
   addcons("[nonlinear] <obj>: <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPpresolGetNAggrVars(SCIPfindPresol(scip, "binaryaliases")), 2);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   best = SCIPgetBestSol(scip);
   cr_assert_not_null(best);
   SCIP_CALL( SCIPcheckSolOrig(scip, best, &feasible, TRUE, TRUE) );
   cr_assert(feasible);
   cr_assert_float_eq(SCIPgetSolVal(scip, best, vars[0]), 1.0, 1e-8);
   cr_assert_float_eq(SCIPgetSolVal(scip, best, vars[1]), 0.0, 1e-8);
   cr_assert_float_eq(SCIPgetSolVal(scip, best, vars[2]), 1.0, 1e-8);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), -2.0, 1e-8);
   cr_assert_float_eq(SCIPgetDualbound(scip), -2.0, 1e-8);
}

Test(binaryaliases, aggregation_permission_blocks_endpoint_publication)
{
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/donotaggr", TRUE) );
   addcons("[linear] <link>: <x0> + <x1> -2<x2> == 0;");
   addcons("[nonlinear] <obj>: <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(reductions(), 0);
}

Test(binaryaliases, stopped_presolve_publishes_nothing)
{
   SCIP_CALL( SCIPsetRealParam(scip, "limits/time", 0.0) );
   addcons("[linear] <link>: <x0> + <x1> -2<x2> == 0;");
   addcons("[nonlinear] <obj>: <x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert(SCIPisStopped(scip));
   cr_assert_eq(reductions(), 0);
}
