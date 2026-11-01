/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_event.h"
#include "scip/pub_presol.h"
#include "scip/struct_scip.h"
#include "scip/struct_primal.h"
#include "scip/struct_event.h"
#include "include/scip_test.h"

static SCIP_SOL* candidate;
static SCIP_SOL* inserted;
static int initialsolutions;
static int checks;
static int events;
static SCIP_RETCODE eventerror;

static SCIP_Bool registered(SCIP* scip, SCIP_SOL* sol)
{
   int i;
   for( i = 0; i < scip->primal->nexistingsols; ++i )
      if( scip->primal->existingsols[i] == sol )
         return TRUE;
   return FALSE;
}

static SCIP_DECL_CONSCHECK(observeCandidate)
{
   /* All three checks see a genuine, successfully constructed native solution.
    * Observing it neither captures it nor transfers ownership. */
   cr_assert(registered(scip, sol));
   candidate = sol;
   ++checks;
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSENFOLP(enforceLp)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSENFOPS(enforcePs)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSLOCK(lock)
{
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(recordRegistry)
{
   initialsolutions = scip->primal->nexistingsols;
   cr_assert_eq(SCIPgetNSols(scip), 0);
   *result = SCIP_DIDNOTRUN;
   return SCIP_OKAY;
}

static SCIP_DECL_EVENTEXEC(observeInsertion)
{
   inserted = SCIPeventGetSol(event);
   ++events;
   cr_assert_eq(SCIPgetNSols(scip), 1);
   cr_assert_eq(inserted, SCIPgetBestSol(scip));
   cr_assert(registered(scip, inserted));
   cr_assert(registered(scip, candidate));
   /* Check before returning the error, while both pointers are live. */
   cr_expect_neq(inserted, candidate, "the pool must receive a separate copy");
   cr_expect_eq(scip->primal->nexistingsols, initialsolutions + 2);
   return eventerror;
}

static SCIP_DECL_EVENTINIT(initObserver)
{
   SCIP_CALL( SCIPcatchEvent(scip, SCIP_EVENTTYPE_BESTSOLFOUND, eventhdlr, NULL, NULL) );
   return SCIP_OKAY;
}

static SCIP_DECL_EVENTEXIT(exitObserver)
{
   SCIP_CALL( SCIPdropEvent(scip, SCIP_EVENTTYPE_BESTSOLFOUND, eventhdlr, NULL, -1) );
   return SCIP_OKAY;
}

static void checkInsertionError(SCIP_RETCODE error, SCIP_Bool stock)
{
   SCIP* scip = NULL;
   SCIP_VAR* bits[2];
   SCIP_VAR* carrier;
   SCIP_VAR* live;
   SCIP_CONS* objective;
   SCIP_CONS* resource;
   SCIP_EXPR* expr;
   SCIP_EVENTHDLR* observer;
   SCIP_CONSHDLR* checker;
   SCIP_PRESOL* recorder;
   SCIP_Real weights[2] = {1, 1};
   SCIP_Bool poolalive;
   SCIP_Bool feasible;
   int i;

   candidate = NULL;
   inserted = NULL;
   checks = 0;
   events = 0;
   initialsolutions = -1;
   eventerror = stock ? SCIP_OKAY : error;
   SCIP_CALL( SCIPcreate(&scip) );
   /* Register the observer first, so stock callback failures cannot hide it. */
   SCIP_CALL( SCIPincludeEventhdlrBasic(scip, &observer, "insertion-observer",
         "observe native solution storage before an error", observeInsertion, NULL) );
   SCIP_CALL( SCIPsetEventhdlrInit(scip, observer, initObserver) );
   SCIP_CALL( SCIPsetEventhdlrExit(scip, observer, exitObserver) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPincludeConshdlrBasic(scip, &checker, "candidate-observer",
         "observe constructor and caller ownership", 1000000, 1000000, 1, FALSE,
         enforceLp, enforcePs, observeCandidate, lock, NULL) );
   SCIP_CALL( SCIPincludePresolBasic(scip, &recorder, "registry-before-frontier",
         "record native scratch-solution ownership", 300000000, 1,
         SCIP_PRESOLTIMING_FAST, recordRegistry, NULL) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "countfrontier-post-insertion-error") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetIntParam(scip, "lp/threads", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "parallel/maxnthreads", 1) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/registry-before-frontier/maxrounds", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/countfrontier/maxrounds", 1) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/countfrontier/enabled", TRUE) );
   SCIP_CALL( SCIPsetLongintParam(scip, "limits/nodes", 0) );
   if( stock )
   {
      char filename[SCIP_MAXSTRLEN];
      TESTsetTestfilename(filename, __FILE__, "countfrontier_invalid.set");
      SCIP_CALL( SCIPsetBoolParam(scip, "solvingphases/enabled", TRUE) );
      SCIP_CALL( SCIPsetBoolParam(scip, "solvingphases/useemphsettings", FALSE) );
      SCIP_CALL( SCIPsetCharParam(scip, "solvingphases/transitionmethod", 'o') );
      SCIP_CALL( SCIPsetRealParam(scip, "solvingphases/optimalvalue", -100000) );
      SCIP_CALL( SCIPsetStringParam(scip, "solvingphases/improvesetname", filename) );
   }
   SCIP_CALL( SCIPcreateVarBasic(scip, &bits[0], "x0", 0, 1, 0, SCIP_VARTYPE_BINARY) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &bits[1], "x1", 0, 1, 0, SCIP_VARTYPE_BINARY) );
   for( i = 0; i < 2; ++i )
      SCIP_CALL( SCIPaddVar(scip, bits[i]) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &carrier, "z", -100000, 100000, 1, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, carrier) );
   SCIP_CALL( SCIPparseExpr(scip, &expr, "125*<x0>+126*<x1>-256*<x0>*<x1>-<z>", NULL, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &objective, "objective", expr, -SCIPinfinity(scip), 0) );
   SCIP_CALL( SCIPreleaseExpr(scip, &expr) );
   SCIP_CALL( SCIPaddCons(scip, objective) );
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &resource, "resource", 2, bits, weights, 1, 1) );
   SCIP_CALL( SCIPaddCons(scip, resource) );

   cr_expect_eq(SCIPsolve(scip), error, "preserve the first native submission error");
   cr_assert_eq(events, 1);
   cr_expect_eq(checks, 3);
   cr_assert_geq(initialsolutions, 0);
   poolalive = registered(scip, inserted);
   printf("post-insertion stock=%d error=%d checks=%d events=%d baseline=%d registry=%d poolalive=%d temporary_registered=%d\n",
      stock, error, checks, events, initialsolutions, scip->primal->nexistingsols,
      poolalive, registered(scip, candidate));
   cr_expect(poolalive, "stored solution must remain registered after submission error");
   cr_expect_not(registered(scip, candidate), "caller-owned temporary must be released");
   cr_expect_eq(scip->primal->nexistingsols, initialsolutions + 1);
   cr_expect_eq(SCIPgetNSols(scip), 1);
   cr_expect_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "countfrontier")), 0);
   cr_expect_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "countfrontier")), 0);
   for( i = 0; i < 3; ++i )
   {
      SCIP_CALL( SCIPgetTransformedVar(scip, i < 2 ? bits[i] : carrier, &live) );
      cr_expect_eq(SCIPvarGetLbGlobal(live), i < 2 ? 0 : -100000);
      cr_expect_eq(SCIPvarGetUbGlobal(live), i < 2 ? 1 : 100000);
      cr_expect_eq(SCIPvarGetLbLocal(live), i < 2 ? 0 : -100000);
      cr_expect_eq(SCIPvarGetUbLocal(live), i < 2 ? 1 : 100000);
   }
   if( poolalive )
   {
      cr_expect_eq(SCIPgetSolVal(scip, inserted, carrier), 125);
      cr_expect_eq(SCIPgetSolVal(scip, inserted, bits[0]), 1);
      cr_expect_eq(SCIPgetSolVal(scip, inserted, bits[1]), 0);
      SCIP_CALL( SCIPcheckSolOrig(scip, inserted, &feasible, FALSE, TRUE) );
      cr_expect(feasible);
   }
   else
   {
      /* Negative-witness safety only: the old owner freed the allocation.
       * Remove its dangling pool slot without dereferencing or freeing it. */
      scip->primal->sols[0] = NULL;
      scip->primal->nsols = 0;
   }
   /* Native event dispatch returns before clearing delayupdates on errors.
    * No callback changed this filter. Restore precisely that invariant before
    * dropping subscriptions and teardown; this is test-owned recovery. */
   cr_assert(scip->eventfilter->delayupdates);
   cr_assert_eq(scip->eventfilter->firstdeletedpos, -1);
   cr_assert_eq(scip->eventfilter->delayedeventmask, SCIP_EVENTTYPE_DISABLED);
   scip->eventfilter->delayupdates = FALSE;
   SCIP_CALL( SCIPreleaseCons(scip, &resource) );
   SCIP_CALL( SCIPreleaseCons(scip, &objective) );
   for( i = 0; i < 2; ++i )
      SCIP_CALL( SCIPreleaseVar(scip, &bits[i]) );
   SCIP_CALL( SCIPreleaseVar(scip, &carrier) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}

Test(countfrontier_ownership, stock_phase_settings_error_after_insertion)
{
   checkInsertionError(SCIP_PARAMETERWRONGVAL, TRUE);
}

Test(countfrontier_ownership, callback_error_after_insertion)
{
   checkInsertionError(SCIP_ERROR, FALSE);
}

Test(countfrontier_ownership, callback_distinct_error_after_insertion)
{
   checkInsertionError(SCIP_INVALIDDATA, FALSE);
}
