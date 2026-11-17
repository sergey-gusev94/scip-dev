/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_presol.h"
#include "include/scip_test.h"

static SCIP_VAR* couplingvars[3];
static SCIP_CONS* couplingrows[2];
static int couplingmode;
static SCIP_Bool couplinginstalled;
static int hiddenchecks;
static SCIP_VAR* boundedowner;
static SCIP_CONS* boundedlink;

static SCIP_DECL_PRESOLEXEC(aggregateBoundedOwner)
{
   SCIP_VAR* owner;
   SCIP_VAR* vars[2];
   SCIP_CONS* relation;
   SCIP_Real coefs[2] = {1, 1};
   SCIP_Bool infeasible;
   SCIP_Bool aggregated;
   *result = SCIP_DIDNOTRUN;
   if( nrounds != 0 )
      return SCIP_OKAY;
   SCIP_CALL( SCIPgetTransformedVar(scip, boundedowner, &owner) );
   if( SCIPvarGetStatus(owner) != SCIP_VARSTATUS_LOOSE )
      return SCIP_OKAY;
   SCIP_CALL( SCIPgetTransformedVar(scip, couplingvars[0], &vars[0]) );
   SCIP_CALL( SCIPgetTransformedVar(scip, couplingvars[1], &vars[1]) );
   SCIP_CALL( SCIPmultiaggregateVar(scip, owner, 2, vars, coefs, 0, &infeasible, &aggregated) );
   cr_assert(!infeasible);
   cr_assert(aggregated);
   SCIP_CALL( SCIPgetTransformedCons(scip, boundedlink, &relation) );
   SCIP_CALL( SCIPdelCons(scip, relation) );
   ++*naggrvars;
   ++*ndelconss;
   cr_assert_gt(SCIPgetNFixedVars(scip), 0);
   cr_assert_eq(SCIPgetNConss(scip), 1);
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

/** Replace explicit original rows by equivalent native restrictions before the feature runs. */
static SCIP_DECL_PRESOLEXEC(installCoupling)
{
   SCIP_VAR* vars[3];
   SCIP_Bool infeasible = FALSE;
   int boundchanges = 0;
   int nrows = couplingmode == 0 ? 1 : 2;
   int i;
   *result = SCIP_DIDNOTRUN;
   if( couplinginstalled )
      return SCIP_OKAY;
   couplinginstalled = TRUE;
   for( i = 0; i < 3; ++i )
      SCIP_CALL( SCIPgetTransformedVar(scip, couplingvars[i], &vars[i]) );
   if( couplingmode == 0 )
   {
      SCIP_Bool first[2] = {TRUE, FALSE};
      SCIP_Bool second[2] = {FALSE, TRUE};
      SCIP_CALL( SCIPaddClique(scip, vars, first, 2, FALSE, &infeasible, &boundchanges) );
      *nchgbds += boundchanges;
      SCIP_CALL( SCIPaddClique(scip, vars, second, 2, FALSE, &infeasible, &boundchanges) );
      *nchgbds += boundchanges;
   }
   else
      for( i = 0; i < 2; ++i )
      {
         if( couplingmode == 1 )
         {
            SCIP_CALL( SCIPaddVarImplication(scip, vars[i], TRUE, vars[2], SCIP_BOUNDTYPE_LOWER,
                  0.0, &infeasible, &boundchanges) );
         }
         else if( couplingmode == 2 )
         {
            SCIP_CALL( SCIPaddVarVlb(scip, vars[2], vars[i], 2.0, -2.0, &infeasible, &boundchanges) );
         }
         else
         {
            SCIP_CALL( SCIPaddVarVub(scip, vars[2], vars[i], -2.0, 2.0, &infeasible, &boundchanges) );
         }
         *nchgbds += boundchanges;
      }
   cr_assert(!infeasible);
   for( i = 0; i < nrows; ++i )
   {
      SCIP_CONS* transformed;
      SCIP_CALL( SCIPgetTransformedCons(scip, couplingrows[i], &transformed) );
      SCIP_CALL( SCIPdelCons(scip, transformed) );
      ++*ndelconss;
   }
   cr_assert_eq(SCIPgetNConss(scip), 1);
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSCHECK(checkHidden)
{
   ++hiddenchecks;
   *result = SCIPgetSolVal(scip, sol, SCIPfindVar(scip, "x"))
      + SCIPgetSolVal(scip, sol, SCIPfindVar(scip, "y")) > 0.5 ? SCIP_INFEASIBLE : SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSENFOLP(enforceHiddenLp)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSENFOPS(enforceHiddenPs)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSLOCK(lockHidden)
{
   return SCIP_OKAY;
}

/** Exercise publication only: zero nodes and no other primal or presolving shortcuts. */
static void checkPublicationBoundary(int mode)
{
   SCIP* scip = NULL;
   SCIP_EXPR* expr;
   SCIP_CONS* cons;
   SCIP_PRESOL* presol;
   SCIP_CONSHDLR* handler;
   SCIP_Bool feasible;
   SCIP_SOL* sol;
   int nrows = mode == 0 ? 1 : 2;
   int i;
   couplingmode = mode;
   couplinginstalled = FALSE;
   hiddenchecks = 0;
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "publication-boundary") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetIntParam(scip, "lp/threads", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "parallel/maxnthreads", 1) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/booleanlowreach/maxrounds", 1) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/booleanlowreach/enabled", TRUE) );
   SCIP_CALL( SCIPsetLongintParam(scip, "limits/nodes", 0) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &couplingvars[0], "x", 0, 1, 0, SCIP_VARTYPE_BINARY) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &couplingvars[1], "y", 0, 1, 0, SCIP_VARTYPE_BINARY) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &couplingvars[2], "z", mode == 3 ? -SCIPinfinity(scip) : -2,
         SCIPinfinity(scip), mode == 3 ? -1 : 1, SCIP_VARTYPE_CONTINUOUS) );
   for( i = 0; i < 3; ++i )
      SCIP_CALL( SCIPaddVar(scip, couplingvars[i]) );
   SCIP_CALL( SCIPparseExpr(scip, &expr, mode == 3 ? "-<x>-<y>+2*<x>*<y>+<z>"
         : "-<x>-<y>+2*<x>*<y>-<z>", NULL, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, "objective", expr, -SCIPinfinity(scip), 0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   if( mode < 4 )
   {
      if( mode == 0 )
      {
         SCIP_Real coefs[2] = {1, -1};
         SCIP_CALL( SCIPcreateConsBasicLinear(scip, &couplingrows[0], "equal", 2, couplingvars, coefs, 0, 0) );
      }
      else
         for( i = 0; i < 2; ++i )
         {
            SCIP_VAR* vars[2] = {couplingvars[2], couplingvars[i]};
            SCIP_Real coefs[2] = {1, mode == 3 ? 2 : -2};
            SCIP_CALL( SCIPcreateConsBasicLinear(scip, &couplingrows[i], i ? "bound-y" : "bound-x", 2,
                  vars, coefs, mode == 3 ? -SCIPinfinity(scip) : -2,
                  mode == 3 ? 2 : SCIPinfinity(scip)) );
         }
      for( i = 0; i < nrows; ++i )
         SCIP_CALL( SCIPaddCons(scip, couplingrows[i]) );
      SCIP_CALL( SCIPincludePresolBasic(scip, &presol, "native-coupling", "replace rows by equivalent native facts",
            200000000, 1, SCIP_PRESOLTIMING_FAST, installCoupling, NULL) );
   }
   else if( mode == 4 )
   {
      SCIP_CALL( SCIPincludeConshdlrBasic(scip, &handler, "hidden-owner", "no explicit constraint objects",
            1000000, 1000000, 1, FALSE, enforceHiddenLp, enforceHiddenPs, checkHidden, lockHidden, NULL) );
   }
   else
      SCIP_CALL( SCIPsetBoolParam(scip, "constraints/countsols/active", TRUE) );

   SCIP_CALL( SCIPsolve(scip) );
   presol = SCIPfindPresol(scip, "booleanlowreach");
   cr_assert_eq(SCIPpresolGetNChgBds(presol), 0, "mode=%d", mode);
   cr_assert_eq(SCIPgetNSols(scip), 0, "mode=%d", mode);
   if( mode < 4 )
   {
      cr_assert(couplinginstalled);
      for( i = 0; i < nrows; ++i )
         SCIP_CALL( SCIPreleaseCons(scip, &couplingrows[i]) );
   }
   else if( mode == 4 )
      cr_assert_gt(hiddenchecks, 0);
   /* Unknown NeedsCons=FALSE owners and counting are checked by the current-point gate. */
   if( mode >= 4 )
   {
      SCIP_CALL( SCIPcreateSol(scip, &sol, NULL) );
      SCIP_CALL( SCIPsetSolVal(scip, sol, couplingvars[0], 1) );
      SCIP_CALL( SCIPsetSolVal(scip, sol, couplingvars[1], 0) );
      SCIP_CALL( SCIPsetSolVal(scip, sol, couplingvars[2], -1) );
      SCIP_CALL( SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible) );
      cr_assert(!feasible);
      SCIP_CALL( SCIPfreeSol(scip, &sol) );
   }
   for( i = 0; i < 3; ++i )
      SCIP_CALL( SCIPreleaseVar(scip, &couplingvars[i]) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}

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

Test(booleanlowreach, native_couplings_cannot_publish_an_unchecked_attainer)
{
   int mode;
   for( mode = 0; mode < 4; ++mode )
      checkPublicationBoundary(mode);
}

Test(booleanlowreach, constraint_owner_without_objects_checks_the_attainer)
{
   checkPublicationBoundary(4);
}

Test(booleanlowreach, active_counting_rejects_primal_publication)
{
   checkPublicationBoundary(5);
}

Test(booleanlowreach, inactive_bounded_owner_prevents_publication)
{
   SCIP* scip = NULL;
   SCIP_VAR* third;
   SCIP_VAR* rowvars[3];
   SCIP_Real coefs[3] = {1, -1, -1};
   SCIP_EXPR* expr;
   SCIP_CONS* cons;
   SCIP_PRESOL* presol;
   int i;
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "inactive-bounded-owner") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetIntParam(scip, "lp/threads", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "parallel/maxnthreads", 1) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/booleanlowreach/maxrounds", 1) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/booleanlowreach/enabled", TRUE) );
   SCIP_CALL( SCIPsetLongintParam(scip, "limits/nodes", 0) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &couplingvars[0], "x", 0, 1, 0, SCIP_VARTYPE_BINARY) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &couplingvars[1], "y", 0, 1, 0, SCIP_VARTYPE_BINARY) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &couplingvars[2], "t", -10, 10, 1, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &third, "u", 0, 1, 0, SCIP_VARTYPE_BINARY) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &boundedowner, "owner", 0, 1, 0, SCIP_VARTYPE_CONTINUOUS) );
   for( i = 0; i < 3; ++i )
      SCIP_CALL( SCIPaddVar(scip, couplingvars[i]) );
   SCIP_CALL( SCIPaddVar(scip, third) );
   SCIP_CALL( SCIPaddVar(scip, boundedowner) );
   rowvars[0] = boundedowner;
   rowvars[1] = couplingvars[0];
   rowvars[2] = couplingvars[1];
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &boundedlink, "owner-definition", 3, rowvars, coefs, 0, 0) );
   SCIP_CALL( SCIPaddCons(scip, boundedlink) );
   /* The free-cube winner (x,y,u)=(1,1,0) violates owner=x+y<=1. */
   SCIP_CALL( SCIPparseExpr(scip, &expr, "1+<y>-<u>-2*<x>*<y>+2*<x>*<u>-<t>", NULL, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, "objective", expr, -SCIPinfinity(scip), 0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, "bounded-owner", "eliminate a bounded original coordinate",
         200000000, 1, SCIP_PRESOLTIMING_FAST, aggregateBoundedOwner, NULL) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "booleanlowreach")), 0);
   cr_assert_eq(SCIPgetNSols(scip), 0);
   SCIP_CALL( SCIPreleaseCons(scip, &boundedlink) );
   SCIP_CALL( SCIPreleaseVar(scip, &boundedowner) );
   SCIP_CALL( SCIPreleaseVar(scip, &third) );
   for( i = 0; i < 3; ++i )
      SCIP_CALL( SCIPreleaseVar(scip, &couplingvars[i]) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}

Test(booleanlowreach, disabled_or_optional_row_cannot_supply_a_bound)
{
   int mode;
   for( mode = 0; mode < 3; ++mode )
   {
      SCIP* scip = NULL;
      SCIP_VAR* vars[3];
      SCIP_EXPR* expr;
      SCIP_CONS* row;
      SCIP_CONS* current;
      int i;
      SCIP_CALL( SCIPcreate(&scip) );
      SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
      SCIP_CALL( SCIPcreateProbBasic(scip, "optional-source-row") );
      SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
      SCIP_CALL( SCIPsetIntParam(scip, "lp/threads", 1) );
      SCIP_CALL( SCIPsetIntParam(scip, "parallel/maxnthreads", 1) );
      SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
      SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
      SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
      SCIP_CALL( SCIPsetIntParam(scip, "presolving/booleanlowreach/maxrounds", 1) );
      SCIP_CALL( SCIPsetBoolParam(scip, "presolving/booleanlowreach/enabled", TRUE) );
      SCIP_CALL( SCIPsetLongintParam(scip, "limits/nodes", 0) );
      SCIP_CALL( SCIPcreateVarBasic(scip, &vars[0], "x", 0, 1, 0, SCIP_VARTYPE_BINARY) );
      SCIP_CALL( SCIPcreateVarBasic(scip, &vars[1], "y", 0, 1, 0, SCIP_VARTYPE_BINARY) );
      SCIP_CALL( SCIPcreateVarBasic(scip, &vars[2], "z", -10, 10, 1, SCIP_VARTYPE_CONTINUOUS) );
      for( i = 0; i < 3; ++i )
         SCIP_CALL( SCIPaddVar(scip, vars[i]) );
      SCIP_CALL( SCIPparseExpr(scip, &expr, "-<x>-<y>+2*<x>*<y>-<z>", NULL, NULL, NULL) );
      SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &row, "source", expr, -SCIPinfinity(scip), 0) );
      SCIP_CALL( SCIPaddCons(scip, row) );
      SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
      if( mode != 1 )
         SCIP_CALL( SCIPsetConsChecked(scip, row, FALSE) );
      if( mode != 0 )
         SCIP_CALL( SCIPsetConsEnforced(scip, row, FALSE) );
      if( mode == 2 )
      {
         SCIP_CALL( SCIPsetConsSeparated(scip, row, FALSE) );
         SCIP_CALL( SCIPsetConsPropagated(scip, row, FALSE) );
      }
      SCIP_CALL( SCIPtransformProb(scip) );
      SCIP_CALL( SCIPgetTransformedCons(scip, row, &current) );
      if( mode == 2 )
         SCIP_CALL( SCIPdisableCons(scip, current) );
      cr_assert_eq(SCIPgetNConss(scip), 1);
      cr_assert(SCIPconsIsActive(current));
      cr_assert(!SCIPconsIsChecked(current) || !SCIPconsIsEnforced(current));
      SCIP_CALL( SCIPsolve(scip) );
      cr_assert_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "booleanlowreach")), 0, "mode=%d", mode);
      cr_assert_eq(SCIPgetNSols(scip), 0, "mode=%d", mode);
      SCIP_CALL( SCIPreleaseCons(scip, &row) );
      for( i = 0; i < 3; ++i )
         SCIP_CALL( SCIPreleaseVar(scip, &vars[i]) );
      SCIP_CALL( SCIPfree(&scip) );
      cr_expect_eq(BMSgetMemoryUsed(), 0);
   }
}

/** Keep copies structurally eligible so only instance ownership prevents publication. */
static void createScopeProblem(SCIP* scip)
{
   SCIP_VAR* vars[3];
   SCIP_EXPR* expr;
   SCIP_CONS* cons;
   int i;
   SCIP_CALL( SCIPcreateProbBasic(scip, "eligible-Boolean-source") );
   SCIP_CALL( SCIPcreateVarBasic(scip, &vars[0], "x", 0, 1, 0, SCIP_VARTYPE_BINARY) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &vars[1], "y", 0, 1, 0, SCIP_VARTYPE_BINARY) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &vars[2], "z", -10, 10, 1, SCIP_VARTYPE_CONTINUOUS) );
   for( i = 0; i < 3; ++i )
      SCIP_CALL( SCIPaddVar(scip, vars[i]) );
   SCIP_CALL( SCIPparseExpr(scip, &expr, "-3*<x>-3*<y>+6*<x>*<y>-<z>", NULL, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, "objective", expr, -SCIPinfinity(scip), 0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   for( i = 0; i < 3; ++i )
      SCIP_CALL( SCIPreleaseVar(scip, &vars[i]) );
}

Test(booleanlowreach, copied_eligible_models_do_not_run_even_with_enabled_parameter)
{
   SCIP* main = NULL;
   SCIP* copies[3] = {NULL, NULL, NULL};
   SCIP_Bool valid;
   SCIP_Bool enabled;
   int i;
   SCIP_CALL( SCIPcreate(&main) );
   SCIP_CALL( SCIPincludeDefaultPlugins(main) );
   createScopeProblem(main);
   SCIP_CALL( SCIPsetIntParam(main, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetIntParam(main, "lp/threads", 1) );
   SCIP_CALL( SCIPsetIntParam(main, "parallel/maxnthreads", 1) );
   SCIP_CALL( SCIPsetHeuristics(main, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetPresolving(main, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetIntParam(main, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPsetIntParam(main, "presolving/booleanlowreach/maxrounds", 1) );
   SCIP_CALL( SCIPsetBoolParam(main, "presolving/booleanlowreach/enabled", TRUE) );
   SCIP_CALL( SCIPsetLongintParam(main, "limits/nodes", 0) );
   cr_assert_eq(SCIPgetSubscipDepth(main), 0);

   /* The standard API copies plugins, parameters, then the original problem and depth. */
   SCIP_CALL( SCIPcreate(&copies[0]) );
   SCIP_CALL( SCIPcopyOrig(main, copies[0], NULL, NULL, "standard", FALSE, FALSE, FALSE, &valid) );
   cr_assert(valid);
   cr_assert_eq(SCIPgetSubscipDepth(copies[0]), 1);

   /* A plugin-only auxiliary construction can retain depth zero; private ownership must still survive parameters. */
   SCIP_CALL( SCIPcreate(&copies[1]) );
   SCIP_CALL( SCIPcopyPlugins(main, copies[1], FALSE, FALSE, TRUE, FALSE, TRUE, FALSE,
         FALSE, FALSE, TRUE, FALSE, TRUE, TRUE, FALSE, FALSE, TRUE, FALSE, FALSE, TRUE, TRUE, TRUE, &valid) );
   cr_assert(valid);
   SCIP_CALL( SCIPcopyParamSettings(main, copies[1]) );
   createScopeProblem(copies[1]);
   cr_assert_eq(SCIPgetSubscipDepth(copies[1]), 0);

   /* Independently installed plugins plus problem/variable/constraint copying rely on the public copy depth. */
   SCIP_CALL( SCIPcreate(&copies[2]) );
   SCIP_CALL( SCIPincludeDefaultPlugins(copies[2]) );
   SCIP_CALL( SCIPcopyParamSettings(main, copies[2]) );
   {
      SCIP_HASHMAP* varmap;
      SCIP_HASHMAP* consmap;
      SCIP_CALL( SCIPhashmapCreate(&varmap, SCIPblkmem(copies[2]), 3) );
      SCIP_CALL( SCIPhashmapCreate(&consmap, SCIPblkmem(copies[2]), 1) );
      SCIP_CALL( SCIPcopyOrigProb(main, copies[2], varmap, consmap, "preloaded") );
      SCIP_CALL( SCIPcopyOrigVars(main, copies[2], varmap, consmap, NULL, NULL, 0) );
      SCIP_CALL( SCIPcopyOrigConss(main, copies[2], varmap, consmap, FALSE, &valid) );
      cr_assert(valid);
      SCIPhashmapFree(&consmap);
      SCIPhashmapFree(&varmap);
   }
   cr_assert_eq(SCIPgetSubscipDepth(copies[2]), 1);

   for( i = 0; i < 3; ++i )
   {
      SCIP_CALL( SCIPgetBoolParam(copies[i], "presolving/booleanlowreach/enabled", &enabled) );
      cr_assert(enabled, "copy mode=%d", i);
      cr_assert_eq(SCIPgetNOrigVars(copies[i]), 3);
      cr_assert_eq(SCIPgetNOrigConss(copies[i]), 1);
      SCIP_CALL( SCIPsolve(copies[i]) );
      cr_expect_eq(SCIPpresolGetNChgBds(SCIPfindPresol(copies[i], "booleanlowreach")), 0, "copy mode=%d", i);
      cr_expect_eq(SCIPgetNSols(copies[i]), 0, "copy mode=%d", i);
      SCIP_CALL( SCIPfree(&copies[i]) );
   }
   SCIP_CALL( SCIPsolve(main) );
   cr_expect_gt(SCIPpresolGetNChgBds(SCIPfindPresol(main, "booleanlowreach")), 0);
   cr_expect_float_eq(SCIPgetPrimalbound(main), -3, 1e-9);
   cr_expect_eq(SCIPgetNNodes(main), 0);
   SCIP_CALL( SCIPfree(&main) );
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}
