/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_presol.h"
#include "include/scip_test.h"

/** Solve a single-row Boolean epigraph and check the resulting original objective. */
static void checkBoundedInstance(const char* expression, SCIP_Real lhs, SCIP_Real rhs,
   SCIP_Real cost, SCIP_OBJSENSE sense, SCIP_Real expected, SCIP_Bool enabled,
   SCIP_Real auxlb, SCIP_Real auxub, int extrarow, int expectedchanges)
{
   SCIP* scip = NULL;
   SCIP_VAR* vars[4] = {NULL, NULL, NULL, NULL};
   SCIP_CONS* cons = NULL;
   SCIP_EXPR* expr = NULL;
   int i;
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "booleanlowreach") );
   SCIP_CALL( SCIPsetObjsense(scip, sense) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &vars[0], "x", 0.0, 1.0, 0.0, SCIP_VARTYPE_BINARY) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &vars[1], "y", 0.0, 1.0, 0.0, SCIP_VARTYPE_BINARY) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &vars[2], "w", 0.0, 1.0, 0.0, SCIP_VARTYPE_BINARY) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &vars[3], "z", auxlb, auxub, cost,
         SCIP_VARTYPE_CONTINUOUS) );
   for( i = 0; i < 4; ++i )
      SCIP_CALL( SCIPaddVar(scip, vars[i]) );
   SCIP_CALL( SCIPparseExpr(scip, &expr, expression, NULL, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, "epigraph", expr, lhs, rhs) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   if( extrarow )
   {
      SCIP_Real coefs[2] = {1.0, -1.0};
      SCIP_VAR* rowvars[2] = {vars[0], vars[1]};
      if( extrarow == 2 )
      {
         SCIP_CALL( SCIPtransformProb(scip) );
         SCIP_CALL( SCIPgetTransformedVar(scip, vars[0], &rowvars[0]) );
         SCIP_CALL( SCIPgetTransformedVar(scip, vars[1], &rowvars[1]) );
      }
      SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "extra", 2, rowvars, coefs, 0.0, 0.0) );
      SCIP_CALL( SCIPaddCons(scip, cons) );
      SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   }
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/booleanlowreach/enabled", enabled) );
   SCIP_CALL( SCIPsetIntParam(scip, "lp/threads", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "parallel/maxnthreads", 1) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_expect_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), expected, 1e-9);
   cr_expect_float_eq(SCIPgetDualbound(scip), expected, 1e-9);
   if( expectedchanges > 0 )
      cr_expect_gt(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "booleanlowreach")), 0);
   if( expectedchanges == 0 )
      cr_expect_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "booleanlowreach")), 0);
   for( i = 0; i < 4; ++i )
      SCIP_CALL( SCIPreleaseVar(scip, &vars[i]) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}

static void checkInstance(const char* expression, SCIP_Real lhs, SCIP_Real rhs,
   SCIP_Real cost, SCIP_OBJSENSE sense, SCIP_Real expected, SCIP_Bool enabled)
{
   checkBoundedInstance(expression, lhs, rhs, cost, sense, expected, enabled, -1e20, 1e20, FALSE,
      !enabled ? 0 : ((expected == -3 || expected == 3) ? 1 : -1));
}

Test(booleanlowreach, min_max_and_unit_row_signs)
{
   checkInstance("3*<x> + 3*<y> - 6*<x>*<y> - <z>", -1e20, 0, 1,
      SCIP_OBJSENSE_MINIMIZE, 0, TRUE);
   checkInstance("-3*<x> - 3*<y> + 6*<x>*<y> + <z>", 0, 1e20, 1,
      SCIP_OBJSENSE_MINIMIZE, 0, TRUE);
   checkInstance("-3*<x> - 3*<y> + 6*<x>*<y> - <z>", 0, 1e20, 1,
      SCIP_OBJSENSE_MAXIMIZE, 0, TRUE);
   checkInstance("3*<x> + 3*<y> - 6*<x>*<y> - <z>", 0, 1e20, 1,
      SCIP_OBJSENSE_MAXIMIZE, 3, TRUE);
   checkInstance("-3*<x> - 3*<y> + 6*<x>*<y> + <z>", -1e20, 0, -1,
      SCIP_OBJSENSE_MINIMIZE, -3, TRUE);
}

Test(booleanlowreach, negative_nontrivial_optimum_and_off)
{
   checkInstance("-3*<x> - 3*<y> + 6*<x>*<y> - <z>", -1e20, 0, 1,
      SCIP_OBJSENSE_MINIMIZE, -3, TRUE);
   checkInstance("-3*<x> - 3*<y> + 6*<x>*<y> - <z>", -1e20, 0, 1,
      SCIP_OBJSENSE_MINIMIZE, -3, FALSE);
}

Test(booleanlowreach, asymmetric_source_falls_back)
{
   checkInstance("<x> + <y> + <x>*<y> - <z>", -1e20, 0, 1,
      SCIP_OBJSENSE_MINIMIZE, 0, TRUE);
}

Test(booleanlowreach, finite_auxiliary_bounds_and_extra_rows_fall_back)
{
   checkBoundedInstance("-3*<x> - 3*<y> + 6*<x>*<y> - <z>", -1e20, 0, 1,
      SCIP_OBJSENSE_MINIMIZE, 0, TRUE, 0, 10, FALSE, 0);
   checkBoundedInstance("-3*<x> - 3*<y> + 6*<x>*<y> - <z>", -1e20, 0, 1,
      SCIP_OBJSENSE_MINIMIZE, 0, TRUE, -10, 10, TRUE, 0);
   checkBoundedInstance("-3*<x> - 3*<y> + 6*<x>*<y> - <z>", -1e20, 0, 1,
      SCIP_OBJSENSE_MINIMIZE, 0, TRUE, -10, 10, 2, 0);
}

Test(booleanlowreach, noninteger_and_unsupported_sources_fall_back)
{
   checkBoundedInstance("0.5*<x> + 0.5*<y> - <x>*<y> - <z>", -1e20, 0, 1,
      SCIP_OBJSENSE_MINIMIZE, 0, TRUE, -10, 10, FALSE, 0);
   checkBoundedInstance("log(1+<x>) - <z>", -1e20, 0, 1,
      SCIP_OBJSENSE_MINIMIZE, 0, TRUE, -10, 10, FALSE, 0);
   checkBoundedInstance("<z>^2", -1e20, 1, 1,
      SCIP_OBJSENSE_MINIMIZE, -1, TRUE, -10, 10, FALSE, 0);
}

Test(booleanlowreach, nonzero_and_ranged_sides)
{
   checkBoundedInstance("-3*<x> - 3*<y> + 6*<x>*<y> - <z>", -8, -7, 1,
      SCIP_OBJSENSE_MINIMIZE, 4, TRUE, -10, 10, FALSE, 1);
}
