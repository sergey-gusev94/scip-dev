/* Copyright (c) 2026. Licensed under the Apache License, Version 2.0. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/pub_presol.h"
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
Test(binaryaliases, endpoint_requires_constant_alignment)
{
   addcons("[linear] <link>: <x0> + <x1> -2<x2> == 0.00000001;");
   addcons("[nonlinear] <obj>: <x0>*<x1> - <w> <= 0;");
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
Test(binaryaliases, dominant_bond)
{
   addcons("[nonlinear] <obj>: -10*<x0> -10*<x1> +20*<x0>*<x1> - <w> <= 0;");
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_geq(SCIPpresolGetNAggrVars(SCIPfindPresol(scip, "binaryaliases")), 1);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), -10.0, 1e-8);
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
