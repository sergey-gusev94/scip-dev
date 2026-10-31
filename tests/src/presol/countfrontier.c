/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_presol.h"
#include "scip/presol_countfrontier.h"
#include "scip/struct_scip.h"
#include "scip/struct_primal.h"
#include "include/scip_test.h"

#include <stdio.h>

static SCIP_VAR* boundedowner;
static SCIP_VAR* ownerbits[2];
static SCIP_CONS* ownerlink;
static int hiddenchecks;
static int publicationmode;
static int initialsolutions;

static SCIP_DECL_PRESOLEXEC(recordSolutionOwnership)
{
   initialsolutions = scip->primal->nexistingsols - SCIPgetNSols(scip);
   *result = SCIP_DIDNOTRUN;
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(aggregateOwner)
{
   SCIP_VAR* owner;
   SCIP_VAR* bits[2];
   SCIP_CONS* row;
   SCIP_Real coefs[2] = {1, 1};
   SCIP_Bool infeasible;
   SCIP_Bool aggregated;
   *result = SCIP_DIDNOTRUN;
   if( nrounds != 0 )
      return SCIP_OKAY;
   SCIP_CALL( SCIPgetTransformedVar(scip, boundedowner, &owner) );
   if( SCIPvarGetStatus(owner) != SCIP_VARSTATUS_LOOSE )
      return SCIP_OKAY;
   SCIP_CALL( SCIPgetTransformedVar(scip, ownerbits[0], &bits[0]) );
   SCIP_CALL( SCIPgetTransformedVar(scip, ownerbits[1], &bits[1]) );
   SCIP_CALL( SCIPmultiaggregateVar(scip, owner, 2, bits, coefs, 0, &infeasible, &aggregated) );
   cr_assert(!infeasible);
   cr_assert(aggregated);
   SCIP_CALL( SCIPgetTransformedCons(scip, ownerlink, &row) );
   SCIP_CALL( SCIPdelCons(scip, row) );
   ++*naggrvars;
   ++*ndelconss;
   cr_assert_gt(SCIPgetNFixedVars(scip), 0);
   cr_assert_eq(SCIPgetNConss(scip), 2);
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSCHECK(checkHidden)
{
   ++hiddenchecks;
   if( publicationmode != 0 )
   {
      *result = SCIP_FEASIBLE;
      if( hiddenchecks == 1 + (publicationmode - 15) % 3 )
      {
         if( publicationmode < 18 )
            return SCIP_ERROR;
         SCIP_CALL( SCIPinterruptSolve(scip) );
      }
      return SCIP_OKAY;
   }
   *result = SCIPgetSolVal(scip, sol, SCIPfindVar(scip, "x0"))
      + SCIPgetSolVal(scip, sol, SCIPfindVar(scip, "x1")) > 0.5 ? SCIP_INFEASIBLE : SCIP_FEASIBLE;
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

/* Native variable-bound metadata may be installed during presolving, not in
 * the TRANSFORMED stage. Keep the feature refusal test in that legal stage. */
static SCIP_VAR* metadatabit;
static SCIP_VAR* metadataauxiliary;
static int metadatakind;
static SCIP_Bool metadatainstalled;

static SCIP_DECL_PRESOLEXEC(installNativeBoundMetadata)
{
   SCIP_VAR* bit;
   SCIP_VAR* auxiliary;
   SCIP_Bool infeasible = FALSE;
   int changes;
   *result = SCIP_DIDNOTRUN;
   if( nrounds != 0 )
      return SCIP_OKAY;
   SCIP_CALL( SCIPgetTransformedVar(scip, metadatabit, &bit) );
   SCIP_CALL( SCIPgetTransformedVar(scip, metadataauxiliary, &auxiliary) );
   if( metadatakind == 10 )
   {
      SCIP_CALL( SCIPaddVarVlb(scip, auxiliary, bit, 1000, -500, &infeasible, &changes) );
      cr_assert_gt(SCIPvarGetNVlbs(auxiliary), 0);
   }
   else
   {
      cr_assert_eq(metadatakind, 11);
      SCIP_CALL( SCIPaddVarVub(scip, auxiliary, bit, 1000, -500, &infeasible, &changes) );
      cr_assert_gt(SCIPvarGetNVubs(auxiliary), 0);
   }
   cr_assert(!infeasible);
   metadatainstalled = TRUE;
   *nchgbds += changes;
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

/** The zero-node limit isolates this presolver's proof and incumbent publication. */
static void checkSource(const char* expression, SCIP_Real lhs, SCIP_Real rhs,
   const SCIP_Real* weights, SCIP_Real lower, SCIP_Real upper, int n,
   SCIP_Real cost, SCIP_OBJSENSE sense, SCIP_Real expected, SCIP_Bool enabled, int refusal)
{
   SCIP* scip = NULL;
   SCIP_VAR* vars[64];
   SCIP_VAR* carrier;
   SCIP_CONS* row;
   SCIP_CONS* count;
   SCIP_CONS* transformed;
   SCIP_EXPR* expr;
   SCIP_SOL* best;
   SCIP_Bool feasible;
   int i;
   publicationmode = refusal >= 15 && refusal <= 20 ? refusal : 0;
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "count-frontier") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetIntParam(scip, "lp/threads", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "parallel/maxnthreads", 1) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/countfrontier/maxrounds", 1) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/countfrontier/enabled", enabled) );
   SCIP_CALL( SCIPsetLongintParam(scip, "limits/nodes", 0) );
   SCIP_CALL( SCIPsetObjsense(scip, sense) );
   if( refusal == -2 )
      SCIP_CALL( SCIPaddOrigObjoffset(scip, 17) );
   for( i = 0; i < n; ++i )
   {
      char name[16];
      (void)snprintf(name, sizeof(name), "x%d", i);
      SCIP_CALL( SCIPcreateVarBasic(scip, &vars[i], name, 0, 1, 0,
            refusal == -1 ? SCIP_VARTYPE_INTEGER : (refusal == 8 ? SCIP_VARTYPE_CONTINUOUS : SCIP_VARTYPE_BINARY)) );
      SCIP_CALL( SCIPaddVar(scip, vars[i]) );
   }
   SCIP_CALL( SCIPcreateVarBasic(scip, &carrier, "z", -100000, 100000, cost, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, carrier) );
   SCIP_CALL( SCIPparseExpr(scip, &expr, expression, NULL, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &row, "objective", expr, lhs, rhs) );
   SCIP_CALL( SCIPaddCons(scip, row) );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &count, "resource", n, vars, (SCIP_Real*)weights, lower, upper) );
   SCIP_CALL( SCIPaddCons(scip, count) );
   if( refusal == 21 )
      SCIP_CALL( SCIPchgVarUb(scip, carrier, 124) );
   if( refusal == 22 )
      SCIP_CALL( SCIPsetConsModifiable(scip, row, TRUE) );
   if( refusal == 1 )
      SCIP_CALL( SCIPsetConsChecked(scip, count, FALSE) );
   if( refusal == 2 )
      SCIP_CALL( SCIPsetConsEnforced(scip, row, FALSE) );
   if( refusal == 3 )
   {
      SCIP_CALL( SCIPsetConsChecked(scip, count, FALSE) );
      SCIP_CALL( SCIPsetConsEnforced(scip, count, FALSE) );
      SCIP_CALL( SCIPsetConsSeparated(scip, count, FALSE) );
      SCIP_CALL( SCIPsetConsPropagated(scip, count, FALSE) );
      SCIP_CALL( SCIPtransformProb(scip) );
      SCIP_CALL( SCIPgetTransformedCons(scip, count, &transformed) );
      SCIP_CALL( SCIPdisableCons(scip, transformed) );
      cr_assert(SCIPconsIsActive(transformed));
      cr_assert(!SCIPconsIsEnabled(transformed));
   }
   if( refusal == 4 )
   {
      SCIP_Bool infeasible = FALSE;
      int changes;
      SCIP_VAR* transformedvars[2];
      SCIP_Bool values[2] = {TRUE, TRUE};
      SCIP_CALL( SCIPtransformProb(scip) );
      SCIP_CALL( SCIPgetTransformedVar(scip, vars[0], &transformedvars[0]) );
      SCIP_CALL( SCIPgetTransformedVar(scip, vars[1], &transformedvars[1]) );
      SCIP_CALL( SCIPaddClique(scip, transformedvars, values, 2, FALSE, &infeasible, &changes) );
      cr_assert(!infeasible);
      cr_assert_gt(SCIPgetNCliques(scip), 0);
   }
   if( refusal == 5 )
      SCIP_CALL( SCIPsetBoolParam(scip, "constraints/countsols/active", TRUE) );
   if( refusal == 9 )
   {
      SCIP_VAR* bit;
      SCIP_VAR* auxiliary;
      SCIP_Bool infeasible = FALSE;
      int changes;
      SCIP_CALL( SCIPtransformProb(scip) );
      SCIP_CALL( SCIPgetTransformedVar(scip, vars[0], &bit) );
      SCIP_CALL( SCIPgetTransformedVar(scip, carrier, &auxiliary) );
      SCIP_CALL( SCIPaddVarImplication(scip, bit, TRUE, auxiliary, SCIP_BOUNDTYPE_LOWER,
            500, &infeasible, &changes) );
      cr_assert_gt(SCIPvarGetNImpls(bit, TRUE), 0);
      cr_assert(!infeasible);
   }
   if( refusal == 10 || refusal == 11 )
   {
      SCIP_PRESOL* earlier;
      metadatabit = vars[0];
      metadataauxiliary = carrier;
      metadatakind = refusal;
      metadatainstalled = FALSE;
      SCIP_CALL( SCIPincludePresolBasic(scip, &earlier, "native-bound-metadata",
            "install metadata before feature recognition", 300000000, 1,
            SCIP_PRESOLTIMING_FAST, installNativeBoundMetadata, NULL) );
   }
   if( publicationmode != 0 )
   {
      SCIP_PRESOL* earlier;
      initialsolutions = -1;
      SCIP_CALL( SCIPincludePresolBasic(scip, &earlier, "solution-ownership", "record preexisting solver-owned solutions",
            300000000, 1, SCIP_PRESOLTIMING_FAST, recordSolutionOwnership, NULL) );
   }
   if( refusal == 13 || publicationmode != 0 )
   {
      SCIP_CONSHDLR* handler;
      hiddenchecks = 0;
      SCIP_CALL( SCIPincludeConshdlrBasic(scip, &handler, "hidden-owner", "needs no explicit constraint objects",
            1000000, 1000000, 1, FALSE, enforceHiddenLp, enforceHiddenPs, checkHidden, lockHidden, NULL) );
   }
   if( refusal == 14 )
   {
      SCIP_VAR* rowvars[3];
      SCIP_Real coefs[3] = {1, -1, -1};
      SCIP_PRESOL* earlier;
      SCIP_CALL( SCIPcreateVarBasic(scip, &boundedowner, "owner", 0, 1, 0, SCIP_VARTYPE_CONTINUOUS) );
      SCIP_CALL( SCIPaddVar(scip, boundedowner) );
      ownerbits[0] = vars[0];
      ownerbits[1] = vars[2];
      rowvars[0] = boundedowner;
      rowvars[1] = ownerbits[0];
      rowvars[2] = ownerbits[1];
      SCIP_CALL( SCIPcreateConsBasicLinear(scip, &ownerlink, "owner-definition", 3, rowvars, coefs, 0, 0) );
      SCIP_CALL( SCIPaddCons(scip, ownerlink) );
      SCIP_CALL( SCIPincludePresolBasic(scip, &earlier, "bounded-owner", "retain a bounded inactive coordinate",
            200000000, 1, SCIP_PRESOLTIMING_FAST, aggregateOwner, NULL) );
   }
   if( refusal == -3 )
   {
      SCIP* copies[2];
      SCIP* source = scip;
      int depth;
      for( depth = 0; depth < 2; ++depth )
      {
         SCIP_Bool valid;
         SCIP_Bool copiedenabled;
         SCIP_CALL( SCIPcreate(&copies[depth]) );
         SCIP_CALL( SCIPcopyOrig(source, copies[depth], NULL, NULL, "nested", FALSE, FALSE, FALSE, &valid) );
         cr_assert(valid);
         cr_assert_eq(SCIPgetSubscipDepth(copies[depth]), depth + 1);
         SCIP_CALL( SCIPgetBoolParam(copies[depth], "presolving/countfrontier/enabled", &copiedenabled) );
         cr_assert(copiedenabled);
         source = copies[depth];
      }
      for( depth = 1; depth >= 0; --depth )
      {
         SCIP_Bool valid;
         SCIP_CALL( SCIPsolve(copies[depth]) );
         cr_expect_gt(SCIPpresolGetNChgBds(SCIPfindPresol(copies[depth], "countfrontier")), 0);
         cr_expect_float_eq(SCIPgetPrimalbound(copies[depth]), expected, 1e-9);
         SCIP_CALL( SCIPcheckSolOrig(copies[depth], SCIPgetBestSol(copies[depth]), &valid, FALSE, TRUE) );
         cr_expect(valid);
         SCIP_CALL( SCIPsetBoolParam(copies[depth], "presolving/countfrontier/enabled", FALSE) );
         SCIP_CALL( SCIPgetBoolParam(scip, "presolving/countfrontier/enabled", &valid) );
         cr_expect(valid); /* plugin data belongs to each SCIP instance */
         SCIP_CALL( SCIPfree(&copies[depth]) );
      }
   }
   if( publicationmode >= 15 && publicationmode <= 17 )
      cr_assert_eq(SCIPsolve(scip), SCIP_ERROR);
   else
      SCIP_CALL( SCIPsolve(scip) );
   if( publicationmode != 0 )
   {
      SCIP_VAR* auxiliary;
      SCIP_CALL( SCIPgetTransformedVar(scip, carrier, &auxiliary) );
      cr_expect_eq(hiddenchecks, 1 + (publicationmode - 15) % 3);
      cr_expect_eq(SCIPvarGetLbGlobal(auxiliary), -100000);
      /* No unsubmitted solution may survive a callback error. Stored solutions
       * after an interruption during trySol are allowed by the publication contract. */
      cr_assert_geq(initialsolutions, 0);
      cr_expect_eq(scip->primal->nexistingsols, initialsolutions + SCIPgetNSols(scip));
   }
   if( refusal == 10 || refusal == 11 )
      cr_assert(metadatainstalled);
   if( !enabled || refusal > 0 )
   {
      cr_expect_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "countfrontier")), 0);
      if( publicationmode != 20 )
         cr_expect_eq(SCIPgetNSols(scip), 0);
   }
   else
   {
      cr_assert_gt(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "countfrontier")), 0);
      cr_expect_float_eq(SCIPgetPrimalbound(scip), expected + (refusal == -2 ? 17 : 0), 1e-9);
      /* At zero nodes with every other presolver disabled, SCIP need not yet refresh the global dual bound. */
      {
         SCIP_VAR* auxiliary;
         SCIP_CALL( SCIPgetTransformedVar(scip, carrier, &auxiliary) );
         cr_expect_float_eq(SCIPvarGetObj(auxiliary) > 0 ? SCIPvarGetLbGlobal(auxiliary)
            : SCIPvarGetUbGlobal(auxiliary), expected / cost, 1e-9);
      }
      best = SCIPgetBestSol(scip);
      cr_assert_not_null(best);
      SCIP_CALL( SCIPcheckSolOrig(scip, best, &feasible, FALSE, TRUE) );
      cr_expect(feasible);
      {
         SCIP_Real total = 0;
         SCIP_VAR* live;
         SCIP_CALL( SCIPgetTransformedVar(scip, carrier, &live) );
         cr_expect_float_eq(SCIPgetSolVal(scip, best, carrier), expected / cost, 1e-9);
         cr_expect_eq(SCIPgetSolVal(scip, best, carrier), SCIPgetSolVal(scip, best, live));
         for( i = 0; i < n; ++i )
         {
            SCIP_Real bit = SCIPgetSolVal(scip, best, vars[i]);
            SCIP_CALL( SCIPgetTransformedVar(scip, vars[i], &live) );
            cr_expect(bit == 0 || bit == 1);
            cr_expect_eq(bit, SCIPgetSolVal(scip, best, live));
            cr_expect_eq(SCIPvarGetLbGlobal(live), 0);
            cr_expect_eq(SCIPvarGetUbGlobal(live), 1);
            total += weights[i] * bit;
         }
         cr_expect(total >= lower && total <= upper);
         cr_expect_float_eq(SCIPgetSolOrigObj(scip, best), expected + (refusal == -2 ? 17 : 0), 1e-9);
         cr_expect_float_eq(SCIPgetSolTransObj(scip, best),
            SCIPtransformObj(scip, SCIPgetSolOrigObj(scip, best)), 1e-9);
      }
      cr_expect_eq(SCIPgetNNodes(scip), 0);
   }
   if( refusal == 13 )
      cr_expect_gt(hiddenchecks, 0);
   if( refusal == 14 )
   {
      SCIP_CALL( SCIPreleaseCons(scip, &ownerlink) );
      SCIP_CALL( SCIPreleaseVar(scip, &boundedowner) );
   }
   SCIP_CALL( SCIPreleaseCons(scip, &count) );
   SCIP_CALL( SCIPreleaseCons(scip, &row) );
   for( i = 0; i < n; ++i )
      SCIP_CALL( SCIPreleaseVar(scip, &vars[i]) );
   SCIP_CALL( SCIPreleaseVar(scip, &carrier) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}

Test(countfrontier, count_conditioned_minimum_and_disabled)
{
   SCIP_Real weights[2] = {1, 1};
   /* The free-box minimum is -5 at (1,1), excluded by the count. */
   checkSource("125*<x0>+126*<x1>-256*<x0>*<x1>-<z>", -1e20, 0,
      weights, 1, 1, 2, 1, SCIP_OBJSENSE_MINIMIZE, 125, TRUE, 0);
   checkSource("125*<x0>+126*<x1>-256*<x0>*<x1>-<z>", -1e20, 0,
      weights, 1, 1, 2, 1, SCIP_OBJSENSE_MINIMIZE, 125, FALSE, 0);
   /* The NL reader represents nonlinear binary declarations as explicit [0,1] integers. */
   checkSource("125*<x0>+126*<x1>-256*<x0>*<x1>-<z>", -1e20, 0,
      weights, 1, 1, 2, 1, SCIP_OBJSENSE_MINIMIZE, 125, TRUE, -1);
}

Test(countfrontier, signed_resource_and_primitive_integer_row)
{
   SCIP_Real signedweights[2] = {2, -2};
   SCIP_Real weights[2] = {2, 2};
   /* Retaining signed prefixes is necessary for feasible (1,1), value -5. */
   checkSource("-3*<x0>-2*<x1>-<z>", -1e20, 0,
      signedweights, 0, 0, 2, 1, SCIP_OBJSENSE_MINIMIZE, -5, TRUE, 0);
   /* ceil(-1/2)<=x0+x1<=floor(3/2) admits only totals 0,1. */
   checkSource("-3*<x0>-2*<x1>-<z>", -1e20, 0,
      weights, -1, 3, 2, 1, SCIP_OBJSENSE_MINIMIZE, -3, TRUE, 0);
}

Test(countfrontier, row_signs_senses_offsets_and_ranged_rows)
{
   SCIP_Real weights[2] = {1, 1};
   checkSource("3*<x0>+2*<x1>+<z>", -1e20, 7,
      weights, 1, 1, 2, -1, SCIP_OBJSENSE_MINIMIZE, -5, TRUE, 0);
   checkSource("3*<x0>+2*<x1>-<z>", 7, 8,
      weights, 1, 1, 2, 1, SCIP_OBJSENSE_MAXIMIZE, -4, TRUE, 0);
}

Test(countfrontier, resource_or_objective_without_authority_refuses)
{
   SCIP_Real weights[2] = {1, 1};
   int refusal;
   for( refusal = 1; refusal <= 5; ++refusal )
      checkSource("125*<x0>+126*<x1>-256*<x0>*<x1>-<z>", -1e20, 0,
         weights, 1, 1, 2, 1, SCIP_OBJSENSE_MINIMIZE, 125, TRUE, refusal);
   for( refusal = 9; refusal <= 11; ++refusal )
      checkSource("125*<x0>+126*<x1>-256*<x0>*<x1>-<z>", -1e20, 0,
         weights, 1, 1, 2, 1, SCIP_OBJSENSE_MINIMIZE, 125, TRUE, refusal);
}

Test(countfrontier, unsupported_coefficients_domains_and_empty_count_refuse)
{
   SCIP_Real weights[2] = {1, 1};
   SCIP_Real fractional[2] = {1, 0.5};
   SCIP_Real wide[2] = {1, 257};
   checkSource("0.5*<x0>+<x1>-<z>", -1e20, 0,
      weights, 1, 1, 2, 1, SCIP_OBJSENSE_MINIMIZE, 0, TRUE, 6);
   checkSource("log(1+<x0>)-<z>", -1e20, 0,
      weights, 1, 1, 2, 1, SCIP_OBJSENSE_MINIMIZE, 0, TRUE, 6);
   checkSource("<x0>*<z>+<x1>-<z>", -1e20, 0,
      weights, 1, 1, 2, 1, SCIP_OBJSENSE_MINIMIZE, 0, TRUE, 6);
   checkSource("<x0>+<x1>-<z>", -1e20, 0,
      fractional, 1, 1, 2, 1, SCIP_OBJSENSE_MINIMIZE, 0, TRUE, 6);
   checkSource("<x0>+<x1>-<z>", -1e20, 0,
      wide, 1, 1, 2, 1, SCIP_OBJSENSE_MINIMIZE, 0, TRUE, 6);
   checkSource("<x0>+<x1>-<z>", -1e20, 0,
      weights, 3, 3, 2, 1, SCIP_OBJSENSE_MINIMIZE, 0, TRUE, 6);
   checkSource("<x0>+<x1>-<z>", -1e20, 0,
      weights, 1, 1, 2, 1, SCIP_OBJSENSE_MINIMIZE, 0, TRUE, 8);
}

Test(countfrontier, sixty_four_bit_path_retains_half_count)
{
   char expression[20000];
   size_t used = 0;
   SCIP_Real weights[64];
   int i;
   for( i = 0; i < 64; ++i )
   {
      int coef = (i == 0 || i == 63 ? 128 : 256) - (1 + i % 3);
      weights[i] = 1;
      used += (size_t)snprintf(expression + used, sizeof(expression) - used,
         "%s%d*<x%d>", i == 0 ? "" : "+", coef, i);
   }
   for( i = 0; i < 63; ++i )
      used += (size_t)snprintf(expression + used, sizeof(expression) - used,
         "-256*<x%d>*<x%d>", i, i+1);
   (void)snprintf(expression + used, sizeof(expression) - used, "-<z>");
   /* Independent two-state path recurrence gives 64 for the half-count optimum. */
   checkSource(expression, -1e20, 0, weights, 32, 32, 64,
      1, SCIP_OBJSENSE_MINIMIZE, 64, TRUE, 0);
}

Test(countfrontier, hidden_and_inactive_owners_prevent_primal_publication)
{
   SCIP_Real weights[3] = {1, 1, 0};
   checkSource("-3*<x0>-2*<x1>-3*<x2>-<z>", -1e20, 0,
      weights, 1, 1, 3, 1, SCIP_OBJSENSE_MINIMIZE, -6, TRUE, 13);
   /* The relaxed winner has x0=x2=1, violating the retained owner=x0+x2<=1. */
   checkSource("-3*<x0>-2*<x1>-3*<x2>-<z>", -1e20, 0,
      weights, 1, 1, 3, 1, SCIP_OBJSENSE_MINIMIZE, -6, TRUE, 14);
}


Test(countfrontier, checker_errors_release_unsubmitted_solution)
{
   SCIP_Real weights[2] = {1, 1};
   int mode;
   for( mode = 15; mode <= 17; ++mode )
      checkSource("125*<x0>+126*<x1>-256*<x0>*<x1>-<z>", -1e20, 0,
         weights, 1, 1, 2, 1, SCIP_OBJSENSE_MINIMIZE, 125, TRUE, mode);
}

Test(countfrontier, stop_during_each_publication_check_prevents_tightening)
{
   SCIP_Real weights[2] = {1, 1};
   int mode;
   for( mode = 18; mode <= 20; ++mode )
      checkSource("125*<x0>+126*<x1>-256*<x0>*<x1>-<z>", -1e20, 0,
         weights, 1, 1, 2, 1, SCIP_OBJSENSE_MINIMIZE, 125, TRUE, mode);
}


Test(countfrontier, original_objective_offset_and_nested_copy_maps)
{
   SCIP_Real weights[2] = {1, 1};
   checkSource("125*<x0>+126*<x1>-256*<x0>*<x1>-<z>", -1e20, 0,
      weights, 1, 1, 2, 1, SCIP_OBJSENSE_MINIMIZE, 125, TRUE, -2);
   checkSource("125*<x0>+126*<x1>-256*<x0>*<x1>-<z>", -1e20, 0,
      weights, 1, 1, 2, 1, SCIP_OBJSENSE_MINIMIZE, 125, TRUE, -3);
}

Test(countfrontier, carrier_bound_and_modifiable_row_refuse)
{
   SCIP_Real weights[2] = {1, 1};
   int mode;
   for( mode = 21; mode <= 22; ++mode )
      checkSource("125*<x0>+126*<x1>-256*<x0>*<x1>-<z>", -1e20, 0,
         weights, 1, 1, 2, 1, SCIP_OBJSENSE_MINIMIZE, 125, TRUE, mode);
}


Test(countfrontier, failed_duplicate_registration_releases_data)
{
   SCIP* scip;
   SCIP_Longint used;
   SCIP_Bool enabled;
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPgetBoolParam(scip, "presolving/countfrontier/enabled", &enabled) );
   cr_expect_not(enabled);
   used = BMSgetBlockMemoryUsed(SCIPblkmem(scip));
   cr_expect_eq(SCIPincludePresolCountfrontier(scip), SCIP_INVALIDDATA);
   cr_expect_eq(BMSgetBlockMemoryUsed(SCIPblkmem(scip)), used);
   SCIP_CALL( SCIPfree(&scip) );
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}
