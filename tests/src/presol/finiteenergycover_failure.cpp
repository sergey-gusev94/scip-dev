/**@file finiteenergycover_failure.cpp
 * @brief native publication ownership, including a stock post-insertion error
 */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_presol.h"
#include "scip/struct_scip.h"
#include "scip/struct_primal.h"
#include "scip/struct_sol.h"
#include "scip/struct_event.h"
#include <criterion/criterion.h>

namespace
{
int failure = 0;
int assignments = 0;
int releases = 0;
int submissions = 0;
int poolFreeAttempts = 0;
SCIP_SOL* retained = NULL;
SCIP_SOL* submitted = NULL;
SCIP_SOL* poolAtReturn = NULL;
SCIP_RETCODE nativeSubmissionCode = SCIP_OKAY;

SCIP_RETCODE assignValue(SCIP* scip, SCIP_SOL* sol, SCIP_VAR* var, SCIP_Real value)
{
   ++assignments;
   retained = sol;
   if( failure == 1 && assignments == 2 ) return SCIP_NOMEMORY;
   return SCIPsetSolVal(scip, sol, var, value);
}

SCIP_RETCODE releaseSolution(SCIP* scip, SCIP_SOL** sol)
{
   ++releases;
   retained = NULL;
   if( *sol == SCIPgetBestSol(scip) )
   {
      /* Negative-witness rescue only: record the old producer's invalid free
       * request and leave the genuine pool/registry owner intact for teardown.
       * Never dereference a solution after freeing it to demonstrate failure. */
      ++poolFreeAttempts;
      *sol = NULL;
      return SCIP_OKAY;
   }
   SCIP_RETCODE code = SCIPfreeSol(scip, sol);
   /* Free really completed. A distinct second error must not hide the first. */
   return code == SCIP_OKAY && (failure == 4 || failure == 5) ? SCIP_NOMEMORY : code;
}

SCIP_RETCODE submitCopy(SCIP* scip, SCIP_SOL* sol, SCIP_Bool printreason,
   SCIP_Bool completely, SCIP_Bool bounds, SCIP_Bool integrality, SCIP_Bool rows, SCIP_Bool* stored)
{
   ++submissions;
   submitted = sol;
   if( failure == 2 ) return SCIP_ERROR;
   nativeSubmissionCode = SCIPtrySol(scip, sol, printreason, completely, bounds, integrality, rows, stored);
   poolAtReturn = SCIPgetBestSol(scip);
   return nativeSubmissionCode;
}

/* The identical harness can compile the exact pre-fix producer as a witness. */
SCIP_RETCODE submitConsuming(SCIP* scip, SCIP_SOL** sol, SCIP_Bool printreason,
   SCIP_Bool completely, SCIP_Bool bounds, SCIP_Bool integrality, SCIP_Bool rows, SCIP_Bool* stored)
{
   ++submissions;
   submitted = *sol;
   if( failure == 2 ) return SCIP_ERROR;
   nativeSubmissionCode = SCIPtrySolFree(scip, sol, printreason, completely, bounds, integrality, rows, stored);
   poolAtReturn = SCIPgetBestSol(scip);
   return nativeSubmissionCode;
}

void checkRegistry(SCIP* scip)
{
   for( int i = 0; i < scip->primal->nexistingsols; ++i )
   {
      cr_assert_not_null(scip->primal->existingsols[i]);
      cr_assert_eq(scip->primal->existingsols[i]->primalindex, i);
   }
   for( int i = 0; i < scip->primal->nsols; ++i )
   {
      SCIP_SOL* sol = scip->primal->sols[i];
      cr_assert_geq(sol->primalindex, 0);
      cr_assert_lt(sol->primalindex, scip->primal->nexistingsols);
      cr_assert_eq(scip->primal->existingsols[sol->primalindex], sol);
   }
}

void finishFailedEventDispatch(SCIP* scip)
{
   /* The pinned native dispatcher returns before eventfilterProcessUpdates.
    * The stock error occurs before it drops its subscription, so no additions
    * or deletions are pending. Under these checked preconditions this is the
    * exact missing native epilogue, not a reset of the pool or its registry. */
   SCIP_EVENTFILTER* filter = scip->eventfilter;
   cr_assert(filter->delayupdates);
   cr_assert_eq(filter->firstdeletedpos, -1);
   cr_assert_eq(filter->delayedeventmask, SCIP_EVENTTYPE_DISABLED);
   filter->delayupdates = FALSE;
}
}

/* Only this included producer's API boundaries are interposed. Native
 * constructors, registry, copying, pool insertion and stock callbacks are real. */
#define SCIPsetSolVal assignValue
#define SCIPfreeSol releaseSolution
#define SCIPtrySol submitCopy
#define SCIPtrySolFree submitConsuming
#include "scip/presol_finiteenergycover.cpp"
#undef SCIPsetSolVal
#undef SCIPfreeSol
#undef SCIPtrySol
#undef SCIPtrySolFree

static void requireCleanup(int mode, SCIP_RETCODE expected)
{
   SCIP* scip = NULL;
   SCIP_VAR* vars[3] = {NULL, NULL, NULL};
   SCIP_CONS* cons = NULL;
   SCIP_Real diagonal[3] = {1.0, 1.0, 1.0};
   SCIP_Real linear[3] = {-0.5, -0.5, -0.5};
   failure = mode;
   assignments = releases = submissions = poolFreeAttempts = 0;
   retained = submitted = poolAtReturn = NULL;
   nativeSubmissionCode = SCIP_OKAY;
   cr_assert_eq(SCIPcreate(&scip), SCIP_OKAY);
   cr_assert_eq(SCIPincludeDefaultPlugins(scip), SCIP_OKAY);
   cr_assert_eq(SCIPcreateProbBasic(scip, "native-error-cleanup"), SCIP_OKAY);
   cr_assert_eq(SCIPsetIntParam(scip, "display/verblevel", 0), SCIP_OKAY);
   cr_assert_eq(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE), SCIP_OKAY);
   cr_assert_eq(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE), SCIP_OKAY);
   cr_assert_eq(SCIPsetIntParam(scip, "presolving/maxrounds", 1), SCIP_OKAY);
   cr_assert_eq(SCIPsetIntParam(scip, "presolving/finiteenergycover/maxrounds", 1), SCIP_OKAY);
   cr_assert_eq(SCIPsetBoolParam(scip, "presolving/finiteenergycover/enabled", TRUE), SCIP_OKAY);
   if( mode == 3 || mode == 4 )
   {
      /* Admitted, unmodified stock BESTSOLFOUND callback. Fixing limits/time
       * makes its attempted soft-time update return PARAMETERWRONGVAL. */
      cr_assert_eq(SCIPsetRealParam(scip, "limits/softtime", 1.0), SCIP_OKAY);
      cr_assert_eq(SCIPsetRealParam(scip, "limits/time", 20.0), SCIP_OKAY);
      cr_assert_eq(SCIPfixParam(scip, "limits/time"), SCIP_OKAY);
   }
   for( int i = 0; i < 3; ++i )
   {
      std::string name = "x" + std::to_string(i);
      cr_assert_eq(SCIPcreateVarBasic(scip, &vars[i], name.c_str(), -1, 1, -1, SCIP_VARTYPE_INTEGER), SCIP_OKAY);
      cr_assert_eq(SCIPaddVar(scip, vars[i]), SCIP_OKAY);
   }
   cr_assert_eq(SCIPcreateConsQuadraticNonlinear(scip, &cons, "energy", 3, vars, linear,
      3, vars, vars, diagonal, -SCIPinfinity(scip), 0.0,
      TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE), SCIP_OKAY);
   cr_assert_eq(SCIPaddCons(scip, cons), SCIP_OKAY);
   SCIP_RETCODE code = SCIPpresolve(scip);
   int fixings = SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "finiteenergycover"));
   bool cleaned = retained == NULL;
   if( mode >= 3 )
   {
      cr_assert_not_null(submitted);
      cr_assert_eq(submissions, 1);
      cr_assert_not_null(poolAtReturn);
      cr_assert_eq(SCIPgetBestSol(scip), poolAtReturn);
      cr_assert_eq(SCIPgetNSols(scip), 1);
      checkRegistry(scip);
      for( SCIP_VAR* var : vars )
      {
         SCIP_VAR* current = NULL;
         cr_assert_eq(SCIPgetTransformedVar(scip, var, &current), SCIP_OKAY);
         cr_assert_eq(SCIPvarGetLbGlobal(current), -1.0);
         cr_assert_eq(SCIPvarGetUbGlobal(current), 1.0);
         cr_assert_eq(SCIPgetSolVal(scip, poolAtReturn, var), 0.0);
      }
      cr_assert_eq(SCIPgetSolOrigObj(scip, poolAtReturn), 0.0);
      SCIP_Bool feasible = FALSE;
      cr_assert_eq(SCIPcheckSolOrig(scip, poolAtReturn, &feasible, FALSE, TRUE), SCIP_OKAY);
      cr_assert(feasible);
      cr_assert_eq(nativeSubmissionCode, mode == 5 ? SCIP_OKAY : SCIP_PARAMETERWRONGVAL);
      if( mode != 5 ) finishFailedEventDispatch(scip);
   }
   /* Old-source negative-witness recovery never substitutes for an assertion. */
   if( retained != NULL ) cr_assert_eq(SCIPfreeSol(scip, &retained), SCIP_OKAY);
   cr_assert_eq(SCIPreleaseCons(scip, &cons), SCIP_OKAY);
   for( SCIP_VAR*& var : vars ) cr_assert_eq(SCIPreleaseVar(scip, &var), SCIP_OKAY);
   cr_assert_eq(SCIPfree(&scip), SCIP_OKAY);
   cr_assert_eq(BMSgetMemoryUsed(), 0);
   cr_assert_eq(code, expected);
   cr_assert_eq(assignments, mode == 1 ? 2 : 3);
   cr_assert_eq(fixings, 0);
   cr_assert_eq(releases, 1, "producer must release its temporary on native error");
   cr_assert(cleaned);
   cr_assert_eq(poolFreeAttempts, 0, "producer attempted to free a native pool owner");
   if( mode >= 3 ) cr_assert_neq(submitted, poolAtReturn, "pool must own a separate copy");
}

Test(finiteenergycover_failure, coordinate_assignment_failure)
{
   requireCleanup(1, SCIP_NOMEMORY);
}

Test(finiteenergycover_failure, submission_failure_before_consumption)
{
   requireCleanup(2, SCIP_ERROR);
}

Test(finiteenergycover_failure, submission_failure_after_native_insertion)
{
   requireCleanup(3, SCIP_PARAMETERWRONGVAL);
}

Test(finiteenergycover_failure, native_error_precedes_cleanup_error)
{
   requireCleanup(4, SCIP_PARAMETERWRONGVAL);
}

Test(finiteenergycover_failure, cleanup_error_after_successful_copy)
{
   requireCleanup(5, SCIP_NOMEMORY);
}
