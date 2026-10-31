/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

/** Exercise default registration with the optional PaPILO route disabled.
 * Other native tests cover mathematical recognition and actual optimization.
 */
#include "scip/scip.h"

/* config.h has already been included. Build this default-plugin registry with
 * the PaPILO macro absent, even when the surrounding library enables PaPILO.
 */
#undef SCIP_WITH_PAPILO
/* CONOPT registration is private to libscip. This test only checks presolver
 * registration; use its ordinary no-CONOPT stub in the embedded registry. */
#define SCIPincludeNlpSolverConopt SCIPincludeNlpSolverConoptForRegistrationTest
#include "scip/nlpi_conopt_dummy.c"
#define SCIPincludeDefaultPlugins SCIPincludeDefaultPluginsWithoutPapilo
#include "scip/scipdefplugins.c"
#undef SCIPincludeDefaultPlugins
#undef SCIPincludeNlpSolverConopt

#include "include/scip_test.h"

Test(potts_registration, without_papilo)
{
   SCIP* scip = NULL;
   SCIP_Bool enabled = TRUE;
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPluginsWithoutPapilo(scip) );
   cr_assert_null(SCIPfindPresol(scip, "milp"), "the test must exercise the PaPILO-disabled registry");
   cr_assert_not_null(SCIPfindPresol(scip, "pottselimination"));
   SCIP_CALL( SCIPgetBoolParam(scip, "presolving/pottselimination/enabled", &enabled) );
   cr_assert_not(enabled);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/pottselimination/enabled", TRUE) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0, "SCIP resources must be released");
}

typedef struct OwnerMetadata
{
   SCIP_VAR** originalvars;
   int kind;
   SCIP_Bool added;
   SCIP_VAR* boundedextra;
   SCIP_CONS* boundedlink;
   SCIP_CONS* authorityrow;
} OWNER_METADATA;

/** Add unsupported native owners through public APIs during presolving. */
static SCIP_DECL_PRESOLEXEC(addOwnerMetadata)
{
   OWNER_METADATA* data = (OWNER_METADATA*) SCIPpresolGetData(presol);
   SCIP_VAR* vars[5];
   SCIP_Bool infeasible = FALSE;
   int changed = 0;
   int i;
   *result = SCIP_DIDNOTFIND;
   if( data->added ) return SCIP_OKAY;
   data->added = TRUE;
   for( i = 0; i < 5; ++i )
      SCIP_CALL( SCIPgetTransformedVar(scip, data->originalvars[i], &vars[i]) );
   if( data->kind >= 6 && data->kind <= 9 )
   {
      SCIP_CONS* live = NULL;
      SCIP_CALL( SCIPgetTransformedCons(scip, data->authorityrow, &live) );
      SCIP_CONS* replacement = NULL;
      SCIP_EXPR* expression = SCIPgetExprNonlinear(live);
      /* Build the desired flags before registration. Never toggle checking on
       * a registered nonlinear row; preserve the exact expression and sides. */
      SCIPcaptureExpr(expression);
      SCIP_CALL( SCIPcreateConsNonlinear(scip, &replacement, "replacement-authority", expression,
         SCIPgetLhsNonlinear(live), SCIPgetRhsNonlinear(live),
         SCIPconsIsInitial(live), SCIPconsIsSeparated(live), data->kind != 9, data->kind != 8,
         SCIPconsIsPropagated(live), SCIPconsIsLocal(live), SCIPconsIsModifiable(live),
         SCIPconsIsDynamic(live), SCIPconsIsRemovable(live)) );
      SCIP_CALL( SCIPreleaseExpr(scip, &expression) );
      SCIP_CALL( SCIPdelCons(scip, live) );
      SCIP_CALL( SCIPaddCons(scip, replacement) );
      live = replacement;
      cr_assert_not(SCIPconsIsOriginal(live));
      ++*ndelconss;
      ++*naddconss;
      *result = SCIP_SUCCESS;
      cr_assert_eq(SCIPconsIsChecked(data->authorityrow), data->kind != 6);
      cr_assert_eq(SCIPconsIsEnforced(data->authorityrow), data->kind != 7);
      cr_assert(SCIPconsIsEnabled(live));
      cr_assert(SCIPconsIsActive(live));
      cr_assert_eq(SCIPconsIsChecked(live), data->kind != 8);
      cr_assert_eq(SCIPconsIsEnforced(live), data->kind != 9);
      SCIP_CALL( SCIPreleaseCons(scip, &replacement) );
      return SCIP_OKAY;
   }
   else if( data->kind == 1 )
   {
      SCIP_VAR* clique[] = { vars[1], vars[2] };
      SCIP_CALL( SCIPaddClique(scip, clique, NULL, 2, FALSE, &infeasible, &changed) );
   }
   else if( data->kind == 2 )
      SCIP_CALL( SCIPaddVarImplication(scip, vars[1], TRUE, vars[4], SCIP_BOUNDTYPE_LOWER,
         2.0, &infeasible, &changed) );
   else if( data->kind == 3 )
      SCIP_CALL( SCIPaddVarVlb(scip, vars[4], vars[1], 2.0, 0.0, &infeasible, &changed) );
   else if( data->kind == 4 )
      SCIP_CALL( SCIPaddVarVub(scip, vars[4], vars[1], -2.0, 2.0, &infeasible, &changed) );
   else if( data->kind == 5 )
   {
      SCIP_VAR* target = NULL;
      SCIP_VAR* columns[] = { vars[1], vars[2] };
      SCIP_Real coefficients[] = { 1.0, 1.0 };
      SCIP_CONS* link = NULL;
      SCIP_Bool aggregated = FALSE;
      SCIP_CALL( SCIPgetTransformedVar(scip, data->boundedextra, &target) );
      SCIP_CALL( SCIPmultiaggregateVar(scip, target, 2, columns, coefficients, 0.0,
         &infeasible, &aggregated) );
      cr_assert_not(infeasible);
      cr_assert(aggregated);
      SCIP_CALL( SCIPgetTransformedCons(scip, data->boundedlink, &link) );
      SCIP_CALL( SCIPdelCons(scip, link) );
      ++*naggrvars;
      ++*ndelconss;
      cr_assert_eq(SCIPvarGetStatus(target), SCIP_VARSTATUS_MULTAGGR);
      cr_assert_eq(SCIPvarGetUbGlobal(target), 1.0);
      cr_assert_eq(SCIPgetNVars(scip), 5);
      cr_assert_eq(SCIPgetNOrigVars(scip), 6);
      cr_assert_eq(SCIPgetNConss(scip), 3);
      cr_assert_eq(SCIPgetNCliques(scip), 0);
      for( i = 0; i < 5; ++i )
      {
         cr_assert_eq(SCIPvarGetNVlbs(vars[i]), 0);
         cr_assert_eq(SCIPvarGetNVubs(vars[i]), 0);
         cr_assert_eq(SCIPvarGetNImpls(vars[i], FALSE), 0);
         cr_assert_eq(SCIPvarGetNImpls(vars[i], TRUE), 0);
      }
      fprintf(stderr, "Potts bounded inactive owner: original=6 active=5, bound retained, no clique/VLB/VUB/implications\n");
      *result = SCIP_SUCCESS;
      return SCIP_OKAY;
   }
   else if( data->kind == 10 )
   {
      SCIP_VAR* columns[] = { vars[1], vars[2] };
      SCIP_Real coefficients[] = { 0.25, 0.25 };
      SCIP_Bool aggregated = FALSE;
      /* An owner created only in the transformed model does not disturb the
       * original-to-active bijection. Its retained bound still has authority. */
      SCIP_CALL( SCIPcreateVarBasic(scip, &data->boundedextra, "transformed-extra",
         0.0, 0.25, 0.0, SCIP_VARTYPE_CONTINUOUS) );
      SCIP_CALL( SCIPaddVar(scip, data->boundedextra) );
      SCIP_CALL( SCIPmultiaggregateVar(scip, data->boundedextra, 2, columns, coefficients,
         0.0, &infeasible, &aggregated) );
      cr_assert_not(infeasible);
      cr_assert(aggregated);
      cr_assert_eq(SCIPvarGetStatus(data->boundedextra), SCIP_VARSTATUS_MULTAGGR);
      cr_assert_eq(SCIPvarGetUbGlobal(data->boundedextra), 0.25);
      cr_assert_eq(SCIPgetNOrigVars(scip), 5);
      cr_assert_eq(SCIPgetNVars(scip), 5);
      cr_assert_eq(SCIPgetNFixedVars(scip), 1);
      cr_assert_eq(SCIPgetNCliques(scip), 0);
      for( i = 0; i < 5; ++i )
      {
         cr_assert_eq(SCIPvarGetNVlbs(vars[i]), 0);
         cr_assert_eq(SCIPvarGetNVubs(vars[i]), 0);
         cr_assert_eq(SCIPvarGetNImpls(vars[i], FALSE), 0);
         cr_assert_eq(SCIPvarGetNImpls(vars[i], TRUE), 0);
      }
      ++*naggrvars;
      *result = SCIP_SUCCESS;
      return SCIP_OKAY;
   }
   cr_assert_not(infeasible);
   {
      SCIP_SOL* witness = NULL;
      SCIP_Bool feasible = FALSE;
      int best = 100;
      int a;
      int b;
      SCIP_CALL( SCIPcreateSol(scip, &witness, NULL) );
      SCIP_CALL( SCIPsetSolVal(scip, witness, vars[0], 0.0) );
      SCIP_CALL( SCIPsetSolVal(scip, witness, vars[1], 1.0) );
      SCIP_CALL( SCIPsetSolVal(scip, witness, vars[2], 1.0) );
      SCIP_CALL( SCIPsetSolVal(scip, witness, vars[3], 0.0) );
      SCIP_CALL( SCIPsetSolVal(scip, witness, vars[4], 1.0) );
      SCIP_CALL( SCIPcheckSol(scip, witness, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible) );
      cr_assert(feasible, "handler checks omit this native metadata");
      SCIP_CALL( SCIPcheckSolOrig(scip, witness, &feasible, FALSE, TRUE) );
      cr_assert(feasible, "original-row checks also omit this native metadata");
      SCIP_CALL( SCIPfreeSol(scip, &witness) );
      /* Enumerate the two one-hot labels, including the added native relation.
       * The relaxed source minimum is 1; the restricted minimum is 2. */
      for( a = 0; a < 2; ++a ) for( b = 0; b < 2; ++b )
      {
         int x0 = a == 0;
         int x1 = a == 1;
         int x2 = b == 0;
         int x3 = b == 1;
         int value = 1 + x0 + x0*x2 + x1*x3;
         SCIP_Bool allowed = data->kind == 1 ? x1+x2 <= 1
            : data->kind == 4 ? value <= 2-2*x1 : value >= 2*x1;
         if( allowed && value < best ) best = value;
      }
      cr_assert_eq(best, 2, "a feasible higher-valued alternative exists");
   }
   *nchgbds += changed;
   if( changed > 0 ) *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

static int hiddenChecks;
static int hiddenError;
static int hiddenInterrupt;
static SCIP_DECL_CONSCHECK(checkHiddenModel)
{
   ++hiddenChecks;
   if( hiddenError ) return SCIP_ERROR;
   if( hiddenInterrupt )
   {
      SCIP_CALL( SCIPinterruptSolve(scip) );
      *result = SCIP_FEASIBLE;
      return SCIP_OKAY;
   }
   *result = SCIP_INFEASIBLE;
   return SCIP_OKAY;
}
static SCIP_DECL_CONSENFOLP(enforceHiddenLP)
{
   *result = SCIP_CUTOFF;
   return SCIP_OKAY;
}
static SCIP_DECL_CONSENFOPS(enforceHiddenPseudo)
{
   *result = SCIP_CUTOFF;
   return SCIP_OKAY;
}
static SCIP_DECL_CONSLOCK(lockHiddenModel)
{
   return SCIP_OKAY;
}

/** A disabled live row remains addressable through the current model. It must
 * not authorize a new carrier floor even when a point satisfies its syntax.
 */
static
void checkLiveRows(int scenario)
{
   SCIP* scip = NULL;
   SCIP_VAR* vars[5] = { NULL, NULL, NULL, NULL, NULL };
   SCIP_VAR* carrier = NULL;
   SCIP_CONS* objective = NULL;
   SCIP_CONS* transformed = NULL;
   SCIP_CONS* cons = NULL;
   SCIP_CONS* extra = NULL;
   SCIP_Bool success = FALSE;
   OWNER_METADATA owner = { vars, scenario >= 14 ? scenario-8 : scenario == 13 ? 5
      : scenario >= 3 ? (scenario-3)/2+1 : 0, FALSE, NULL, NULL, NULL };
   SCIP_PRESOL* ownerpresol = NULL;
   SCIP_CONSHDLR* hidden = NULL;
   int i;
   const char* names[] = { "x0", "x1", "x2", "x3", "z" };
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPluginsWithoutPapilo(scip) );
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/pottselimination/maxrounds", 1) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/pottselimination/enabled", scenario < 3 || scenario >= 11 || scenario % 2 == 1) );
   if( scenario == 11 || scenario == 19 || scenario == 21 )
   {
      hiddenChecks = 0;
      hiddenError = scenario == 19;
      hiddenInterrupt = scenario == 21;
      SCIP_CALL( SCIPincludeConshdlrBasic(scip, &hidden, "hidden-potts-model",
         "infeasible model with no explicit constraint objects", 300000000, 300000000, -1,
         FALSE, enforceHiddenLP, enforceHiddenPseudo, checkHiddenModel, lockHiddenModel, NULL) );
   }
   if( scenario == 12 )
      SCIP_CALL( SCIPsetBoolParam(scip, "constraints/countsols/active", TRUE) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "disabled-carrier") );
   for( i = 0; i < 5; ++i )
   {
      SCIP_CALL( SCIPcreateVarBasic(scip, &vars[i], names[i], i < 4 ? 0.0 : -100.0,
         i < 4 ? 1.0 : 100.0, i < 4 ? 0.0 : 1.0,
         i < 4 ? SCIP_VARTYPE_BINARY : SCIP_VARTYPE_CONTINUOUS) );
      SCIP_CALL( SCIPaddVar(scip, vars[i]) );
   }
   SCIP_CALL( SCIPparseCons(scip, &objective,
      "[nonlinear] <objective>: <x0>*<x2> + <x1>*<x3> + <x0> + 1 - <z> == 0;",
      TRUE, scenario < 14, scenario != 15, scenario != 14, scenario < 14,
      FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip, objective) );
   owner.authorityrow = objective;
   SCIP_CALL( SCIPparseCons(scip, &cons, "[linear] <group0>: <x0> + <x1> == 1;",
      TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPparseCons(scip, &cons, "[linear] <group1>: <x2> + <x3> == 1;",
      TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   if( scenario == 2 )
   {
      SCIP_CALL( SCIPparseCons(scip, &extra, "[linear] <extra>: <x0> == 1;",
         TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
      cr_assert(success);
      SCIP_CALL( SCIPaddCons(scip, extra) );
   }
   if( scenario == 13 )
   {
      SCIP_CALL( SCIPcreateVarBasic(scip, &owner.boundedextra, "bounded-extra", 0.0, 1.0,
         0.0, SCIP_VARTYPE_CONTINUOUS) );
      SCIP_CALL( SCIPaddVar(scip, owner.boundedextra) );
      SCIP_CALL( SCIPparseCons(scip, &owner.boundedlink,
         "[linear] <bounded-link>: <bounded-extra> - <x1> - <x2> == 0;",
         TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
      cr_assert(success);
      SCIP_CALL( SCIPaddCons(scip, owner.boundedlink) );
   }
   if( (scenario >= 3 && scenario <= 10) || (scenario >= 13 && scenario <= 18) )
      SCIP_CALL( SCIPincludePresolBasic(scip, &ownerpresol, "owner-metadata", "test native metadata",
         200000000, 1, SCIP_PRESOLTIMING_FAST, addOwnerMetadata, (SCIP_PRESOLDATA*) &owner) );
   if( scenario == 20 )
   {
      SCIP* copy = NULL;
      SCIP_Bool valid = FALSE;
      SCIP_Bool enabled = FALSE;
      SCIP_CALL( SCIPcreate(&copy) );
      SCIP_CALL( SCIPcopyOrig(scip, copy, NULL, NULL, "copy", FALSE, FALSE, FALSE, &valid) );
      cr_assert(valid);
      SCIP_CALL( SCIPgetBoolParam(copy, "presolving/pottselimination/enabled", &enabled) );
      cr_assert(enabled);
      SCIP_CALL( SCIPpresolve(copy) );
      cr_assert_eq(SCIPpresolGetNChgBds(SCIPfindPresol(copy, "pottselimination")), 1);
      cr_assert_not_null(SCIPgetBestSol(copy));
      cr_assert_eq(SCIPgetSolOrigObj(copy, SCIPgetBestSol(copy)), 1.0);
      SCIP_CALL( SCIPfree(&copy) );
   }
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip, objective, &transformed) );
   SCIP_CALL( SCIPgetTransformedVar(scip, vars[4], &carrier) );
   if( scenario == 1 )
   {
      SCIP_CALL( SCIPdisableCons(scip, transformed) );
      cr_assert_not(SCIPconsIsEnabled(transformed));
   }
   else if( scenario == 2 )
   {
      SCIP_CALL( SCIPgetTransformedCons(scip, extra, &transformed) );
      SCIP_CALL( SCIPdelCons(scip, transformed) );
   }
   cr_assert_eq(SCIPgetNConss(scip), scenario == 13 ? 4 : 3);
   if( scenario == 19 )
   {
      cr_assert_eq(SCIPpresolve(scip), SCIP_ERROR, "native checker error must propagate");
      cr_assert_eq(hiddenChecks, 1, "error must occur while checking the feature point");
      cr_assert_eq(SCIPgetNSols(scip), 0);
      cr_assert_eq(SCIPvarGetLbGlobal(carrier), -100.0);
      hiddenError = 0;
   }
   else
      SCIP_CALL( SCIPpresolve(scip) );
   if( scenario == 21 )
   {
      cr_assert_gt(hiddenChecks, 0);
      cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_USERINTERRUPT);
      cr_assert_eq(SCIPvarGetLbGlobal(carrier), -100.0);
      hiddenInterrupt = 0;
   }
   if( scenario == 0 )
      cr_assert_eq(SCIPvarGetLbGlobal(carrier), 1.0, "positive control must execute exact Potts publication");
   else if( scenario < 3 )
      cr_assert_eq(SCIPvarGetLbGlobal(carrier), -100.0,
         "inactive syntax or an original-infeasible point must not authorize publication");
   if( scenario >= 3 && scenario <= 10 )
   {
      cr_assert(owner.added);
      fprintf(stderr, "Potts owner kind=%d enabled=%d feature-bound-changes=%d solutions=%d\n",
         owner.kind, scenario % 2 == 1,
         SCIPpresolGetNChgBds(SCIPfindPresol(scip, "pottselimination")), SCIPgetNSols(scip));
      cr_assert_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "pottselimination")), 0);
      cr_assert_eq(SCIPgetNSols(scip), 0, "unsupported native metadata must withhold the source attainer");
   }
   if( scenario >= 11 )
   {
      if( scenario >= 14 && scenario <= 18 )
      {
         cr_assert(owner.added);
         cr_assert_eq(SCIPvarGetLbGlobal(carrier), -100.0,
            "an unsupported proof owner must withhold the carrier floor");
      }
      if( scenario == 13 )
      {
         cr_assert(owner.added);
         cr_assert_eq(SCIPgetNOrigVars(scip), 6);
         cr_assert_eq(SCIPgetNVars(scip), 5);
         cr_assert_eq(SCIPvarGetLbGlobal(carrier), -100.0);
      }
      if( scenario == 11 ) cr_assert_gt(hiddenChecks, 0, "the no-cons checker must see the candidate");
      if( scenario != 20 )
      {
         cr_assert_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "pottselimination")), 0);
         cr_assert_eq(SCIPgetNSols(scip), 0);
      }
   }
   if( owner.boundedlink != NULL ) SCIP_CALL( SCIPreleaseCons(scip, &owner.boundedlink) );
   if( owner.boundedextra != NULL ) SCIP_CALL( SCIPreleaseVar(scip, &owner.boundedextra) );
   if( extra != NULL ) SCIP_CALL( SCIPreleaseCons(scip, &extra) );
   SCIP_CALL( SCIPreleaseCons(scip, &objective) );
   for( i = 0; i < 5; ++i ) SCIP_CALL( SCIPreleaseVar(scip, &vars[i]) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

Test(potts_registration, disabled_carrier_row)
{
   checkLiveRows(1);
}

Test(potts_registration, original_row_point_validation)
{
   checkLiveRows(2);
}

Test(potts_registration, live_rows_positive_control)
{
   checkLiveRows(0);
}

Test(potts_registration, native_clique_on) { checkLiveRows(3); }
Test(potts_registration, native_clique_off) { checkLiveRows(4); }
Test(potts_registration, native_implication_on) { checkLiveRows(5); }
Test(potts_registration, native_implication_off) { checkLiveRows(6); }
Test(potts_registration, native_vlb_on) { checkLiveRows(7); }
Test(potts_registration, native_vlb_off) { checkLiveRows(8); }
Test(potts_registration, native_vub_on) { checkLiveRows(9); }
Test(potts_registration, native_vub_off) { checkLiveRows(10); }

Test(potts_registration, hidden_no_constraint_checker) { checkLiveRows(11); }
Test(potts_registration, active_countsols_checker) { checkLiveRows(12); }

Test(potts_registration, bounded_inactive_original_owner) { checkLiveRows(13); }

Test(potts_registration, unchecked_original_row) { checkLiveRows(14); }
Test(potts_registration, unenforced_original_row) { checkLiveRows(15); }
Test(potts_registration, unchecked_live_row) { checkLiveRows(16); }
Test(potts_registration, unenforced_live_row) { checkLiveRows(17); }
Test(potts_registration, transformed_only_inactive_owner) { checkLiveRows(18); }

Test(potts_registration, native_checker_error_cleanup) { checkLiveRows(19); }
Test(potts_registration, ordinary_copy_publication) { checkLiveRows(20); }

Test(potts_registration, duplicate_registration_cleanup)
{
   SCIP* scip = NULL;
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludePresolPottselimination(scip) );
   cr_assert_eq(SCIPincludePresolPottselimination(scip), SCIP_INVALIDDATA);
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

/** Independently enumerate the original five-column model, including the
 * objective sense, carrier sign, row side and objective offset. */
Test(potts_registration, carrier_sense_offset_maps)
{
   int sense;
   int objective;
   int coefficient;
   for( sense = -1; sense <= 1; sense += 2 )
   for( objective = -1; objective <= 1; objective += 2 )
   for( coefficient = -1; coefficient <= 1; coefficient += 2 )
   {
      SCIP* scip = NULL;
      SCIP_VAR* vars[5];
      SCIP_CONS* cons = NULL;
      SCIP_SOL* sol;
      SCIP_Bool success;
      SCIP_Bool feasible;
      char row[256];
      int i;
      int a;
      int b;
      SCIP_Real expected = sense == 1 ? 1e6 : -1e6;
      const char* names[] = { "x0", "x1", "x2", "x3", "z" };
      SCIP_CALL( SCIPcreate(&scip) );
      SCIP_CALL( SCIPincludeDefaultPluginsWithoutPapilo(scip) );
      SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
      SCIP_CALL( SCIPsetBoolParam(scip, "presolving/pottselimination/enabled", TRUE) );
      SCIP_CALL( SCIPcreateProbBasic(scip, "offset-and-carrier") );
      SCIP_CALL( SCIPsetObjsense(scip, sense == 1 ? SCIP_OBJSENSE_MINIMIZE : SCIP_OBJSENSE_MAXIMIZE) );
      SCIP_CALL( SCIPaddOrigObjoffset(scip, 11.0) );
      for( i = 0; i < 5; ++i )
      {
         SCIP_CALL( SCIPcreateVarBasic(scip, &vars[i], names[i], i < 4 ? 0.0 : -100.0,
            i < 4 ? 1.0 : 100.0, i < 4 ? 0.0 : objective,
            i < 4 ? SCIP_VARTYPE_BINARY : SCIP_VARTYPE_CONTINUOUS) );
         SCIP_CALL( SCIPaddVar(scip, vars[i]) );
      }
      for( i = 0; i < 2; ++i )
      {
         (void) SCIPsnprintf(row, sizeof(row), "[linear] <g%d>: <x%d> + <x%d> == 1;", i, 2*i, 2*i+1);
         SCIP_CALL( SCIPparseCons(scip, &cons, row, TRUE, TRUE, TRUE, TRUE, TRUE,
            FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
         cr_assert(success);
         SCIP_CALL( SCIPaddCons(scip, cons) );
         SCIP_CALL( SCIPreleaseCons(scip, &cons) );
      }
      (void) SCIPsnprintf(row, sizeof(row),
         "[nonlinear] <objective>: 1 + <x0> + <x0>*<x2> + <x1>*<x3> + (%d)*<z> == 7;", coefficient);
      SCIP_CALL( SCIPparseCons(scip, &cons, row, TRUE, TRUE, TRUE, TRUE, TRUE,
         FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
      cr_assert(success);
      SCIP_CALL( SCIPaddCons(scip, cons) );
      SCIP_CALL( SCIPreleaseCons(scip, &cons) );
      for( a = 0; a < 2; ++a ) for( b = 0; b < 2; ++b )
      {
         SCIP_Real value = 11 + objective*coefficient*(7-(1+(a==0)+(a==b)));
         if( sense*value < sense*expected ) expected = value;
      }
      SCIP_CALL( SCIPsolve(scip) );
      cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
      cr_assert_eq(SCIPgetPrimalbound(scip), expected);
      cr_assert_eq(SCIPgetDualbound(scip), expected);
      cr_assert_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "pottselimination")), 1);
      cr_assert_eq(SCIPgetDepth(scip), -1, "presolve closes the model before a search node exists");
      sol = SCIPgetBestSol(scip);
      cr_assert_not_null(sol);
      cr_assert_eq(SCIPgetSolVal(scip, sol, vars[0])+SCIPgetSolVal(scip, sol, vars[1]), 1.0);
      cr_assert_eq(SCIPgetSolVal(scip, sol, vars[2])+SCIPgetSolVal(scip, sol, vars[3]), 1.0);
      cr_assert_eq(11+objective*SCIPgetSolVal(scip, sol, vars[4]), expected);
      SCIP_CALL( SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE) );
      cr_assert(feasible);
      for( i = 0; i < 5; ++i ) SCIP_CALL( SCIPreleaseVar(scip, &vars[i]) );
      SCIP_CALL( SCIPfree(&scip) );
      cr_assert_eq(BMSgetMemoryUsed(), 0);
   }
}

Test(potts_registration, interrupted_checker_withholds_publication) { checkLiveRows(21); }
