/* Licensed under the Apache License, Version 2.0; see LICENSE. */
/** Witness API errors, native partial construction, and post-insertion ownership. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/struct_presol.h"
#include "scip/expr_log.h"
#include "scip/expr_pow.h"
#include "scip/expr_var.h"
#include <criterion/criterion.h>
#include <cstdio>
#include <cstring>
#include <vector>
#if defined(CARDINALITYCORE_NATIVE_FAULT_TESTS)
#include <dlfcn.h>
#include "scip/struct_scip.h"
#include "scip/struct_primal.h"
#include "scip/struct_sol.h"
#include "scip/struct_misc.h"
#endif

SCIP_RETCODE includeLifetimeTest(SCIP* scip);

static int failure;
static int reached;
static SCIP_SOL* outstanding;

/* The Linux probes refuse actual allocator calls inside the native constructor.
 * They never replace SCIPcreateSol with an early error return. */
#if defined(CARDINALITYCORE_NATIVE_FAULT_TESTS)
static int nativeFailure;
static int allocationNumber;
static int refusedAllocations;
static bool armed;
static void* allocated[3];
static size_t allocatedSizes[3];
static int allocatedCount;
static SCIP_SOL* incomplete;
static SCIP_SOL* poolCopy;
static int unsafeFreeAttempts;
static int witnessFrees;
static int eventCalls;
static int existingBeforeWitness;
static int boundsAfterFailure;
static int fixingsAfterFailure;
static SCIP_RETCODE constructorResult;
static SCIP_RETCODE submissionResult;
static SCIP_Bool submissionStored;
static SCIP_Longint blocksBeforeConstruction;
static std::vector<SCIP_SOL*> registryFillers;

extern "C" void* BMSallocBlockMemory_call(BMS_BLKMEM* mem, size_t size, const char* file, int line)
{
   using Alloc = void* (*)(BMS_BLKMEM*, size_t, const char*, int);
   static Alloc realAlloc = reinterpret_cast<Alloc>(dlsym(RTLD_NEXT, "BMSallocBlockMemory_call"));
   if( armed && ++allocationNumber == nativeFailure + 1 && nativeFailure <= 2 )
   {
      cr_assert(std::strstr(file, "misc.c") != nullptr);
      ++refusedAllocations;
      std::fprintf(stderr, "native allocation refused: %s:%d size=%zu boundary=%d\n", file, line, size, nativeFailure);
      return nullptr;
   }
   void* result = realAlloc(mem, size, file, line);
   if( armed )
   {
      cr_assert_lt(allocatedCount, 3);
      allocated[allocatedCount] = result;
      allocatedSizes[allocatedCount++] = size;
   }
   return result;
}

extern "C" void* BMSreallocMemoryArray_call(void* ptr, size_t count, size_t size, const char* file, int line)
{
   using Realloc = void* (*)(void*, size_t, size_t, const char*, int);
   static Realloc realRealloc = reinterpret_cast<Realloc>(dlsym(RTLD_NEXT, "BMSreallocMemoryArray_call"));
   if( armed && nativeFailure == 3 )
   {
      cr_assert(std::strstr(file, "primal.c") != nullptr);
      ++refusedAllocations;
      std::fprintf(stderr, "native registry allocation refused: %s:%d count=%zu size=%zu\n", file, line, count, size);
      return nullptr;
   }
   return realRealloc(ptr, count, size, file, line);
}
#endif

static SCIP_RETCODE createWitness(SCIP* scip, SCIP_SOL** sol, SCIP_HEUR* heur)
{
#if defined(CARDINALITYCORE_NATIVE_FAULT_TESTS)
   if( nativeFailure >= 1 && nativeFailure <= 3 )
   {
      /* Make the real registration call need growth without altering its fields. */
      if( nativeFailure == 3 )
         while( scip->primal->nexistingsols < scip->primal->existingsolssize )
         {
            SCIP_SOL* filler = nullptr;
            cr_assert_eq(SCIPcreateSol(scip, &filler, nullptr), SCIP_OKAY);
            registryFillers.push_back(filler);
         }
      blocksBeforeConstruction = BMSgetBlockMemoryUsed(SCIPblkmem(scip));
      armed = true;
   }
#endif
#if defined(CARDINALITYCORE_NATIVE_FAULT_TESTS)
   existingBeforeWitness = scip->primal->nexistingsols;
#endif
   SCIP_RETCODE ret = SCIPcreateSol(scip, sol, heur);
   outstanding = *sol;
#if defined(CARDINALITYCORE_NATIVE_FAULT_TESTS)
   armed = false;
   constructorResult = ret;
   if( ret != SCIP_OKAY ) incomplete = *sol;
#endif
   return ret;
}
static SCIP_RETCODE releaseWitness(SCIP* scip, SCIP_SOL** sol)
{
   cr_assert_eq(*sol, outstanding);
#if defined(CARDINALITYCORE_NATIVE_FAULT_TESTS)
   if( *sol == incomplete || (*sol == poolCopy && poolCopy != nullptr) )
   {
      /* Negative-parent containment: record the invalid free request and stop
       * before dereferencing the incomplete object or freeing a pool owner.
       * Recovery below is test-owned, not native constructor rollback. */
      ++unsafeFreeAttempts;
      std::fprintf(stderr, "QUARANTINE: feature requested invalid public free; incomplete=%d pool=%d\n",
         *sol == incomplete, *sol == poolCopy);
      *sol = nullptr;
      outstanding = nullptr;
      return SCIP_OKAY;
   }
   ++witnessFrees;
#endif
   SCIP_RETCODE ret = SCIPfreeSol(scip, sol);
   outstanding = nullptr;
   return ret;
}
static SCIP_RETCODE setWitness(SCIP* scip, SCIP_SOL* sol, SCIP_VAR* var, SCIP_Real value)
{
   if( failure == 1 ) { ++reached; return SCIP_ERROR; }
   return SCIPsetSolVal(scip, sol, var, value);
}
static SCIP_RETCODE checkWitness(SCIP* scip, SCIP_SOL* sol, SCIP_Bool printreason,
   SCIP_Bool completely, SCIP_Bool bounds, SCIP_Bool integral, SCIP_Bool rows, SCIP_Bool* feasible)
{
   if( failure == 2 ) { ++reached; return SCIP_ERROR; }
   return SCIPcheckSol(scip, sol, printreason, completely, bounds, integral, rows, feasible);
}
static SCIP_RETCODE checkOriginal(SCIP* scip, SCIP_SOL* sol, SCIP_Bool* feasible,
   SCIP_Bool printreason, SCIP_Bool completely)
{
   if( failure == 3 ) { ++reached; return SCIP_ERROR; }
   SCIP_RETCODE ret = SCIPcheckSolOrig(scip, sol, feasible, printreason, completely);
   if( failure == 5 ) { ++reached; SCIP_CALL( SCIPinterruptSolve(scip) ); }
   return ret;
}
static SCIP_RETCODE submitWitness(SCIP* scip, SCIP_SOL* sol, SCIP_Bool printreason,
   SCIP_Bool completely, SCIP_Bool bounds, SCIP_Bool integral, SCIP_Bool rows, SCIP_Bool* stored)
{
   if( failure == 4 ) { ++reached; return SCIP_ERROR; }
   SCIP_RETCODE ret = SCIPtrySol(scip, sol, printreason, completely, bounds, integral, rows, stored);
#if defined(CARDINALITYCORE_NATIVE_FAULT_TESTS)
   submissionResult = ret;
   submissionStored = *stored;
#endif
   if( failure == 6 ) { ++reached; SCIP_CALL( SCIPinterruptSolve(scip) ); }
   return ret;
}

#if defined(CARDINALITYCORE_NATIVE_FAULT_TESTS)
static SCIP_RETCODE submitConsumingWitness(SCIP* scip, SCIP_SOL** sol, SCIP_Bool printreason,
   SCIP_Bool completely, SCIP_Bool bounds, SCIP_Bool integral, SCIP_Bool rows, SCIP_Bool* stored)
{
   SCIP_RETCODE ret = SCIPtrySolFree(scip, sol, printreason, completely, bounds, integral, rows, stored);
   submissionResult = ret;
   submissionStored = *stored;
   outstanding = *sol;
   return ret;
}
#endif

#if defined(CARDINALITYCORE_NATIVE_FAULT_TESTS)
static SCIP_RETCODE boundWitnessLb(SCIP* scip, SCIP_VAR* var, SCIP_Real bound, SCIP_Bool force,
   SCIP_Bool* infeasible, SCIP_Bool* tightened)
{
   if( nativeFailure != 0 ) ++boundsAfterFailure;
   return SCIPtightenVarLb(scip, var, bound, force, infeasible, tightened);
}
static SCIP_RETCODE boundWitnessUb(SCIP* scip, SCIP_VAR* var, SCIP_Real bound, SCIP_Bool force,
   SCIP_Bool* infeasible, SCIP_Bool* tightened)
{
   if( nativeFailure != 0 ) ++boundsAfterFailure;
   return SCIPtightenVarUb(scip, var, bound, force, infeasible, tightened);
}
static SCIP_RETCODE fixWitness(SCIP* scip, SCIP_VAR* var, SCIP_Real value,
   SCIP_Bool* infeasible, SCIP_Bool* fixed)
{
   if( nativeFailure != 0 ) ++fixingsAfterFailure;
   return SCIPfixVar(scip, var, value, infeasible, fixed);
}
#define SCIPtightenVarLb boundWitnessLb
#define SCIPtightenVarUb boundWitnessUb
#define SCIPfixVar fixWitness
#endif

#define SCIPcreateSol createWitness
#define SCIPfreeSol releaseWitness
#define SCIPsetSolVal setWitness
#define SCIPcheckSol checkWitness
#define SCIPcheckSolOrig checkOriginal
#define SCIPtrySol submitWitness
#if defined(CARDINALITYCORE_NATIVE_FAULT_TESTS)
#define SCIPtrySolFree submitConsumingWitness
#endif
#define SCIPincludePresolCardinalitycore includeLifetimeTest
#include "scip/presol_cardinalitycore.cpp"
#undef SCIPtightenVarLb
#undef SCIPtightenVarUb
#undef SCIPfixVar
#undef SCIPcreateSol
#undef SCIPfreeSol
#undef SCIPsetSolVal
#undef SCIPcheckSol
#undef SCIPcheckSolOrig
#undef SCIPtrySol
#undef SCIPtrySolFree
#undef SCIPincludePresolCardinalitycore

#define CHECK(call) cr_assert_eq((call), SCIP_OKAY)

static void nativeModel(SCIP*& scip, SCIP_VAR** vars)
{
   SCIP_CONS* cons = nullptr;
   SCIP_EXPR* expr = nullptr;
   SCIP_Real coefficients[4] = {1, 1, 1, 1};
   CHECK(SCIPcreate(&scip));
   CHECK(SCIPincludeDefaultPlugins(scip));
   CHECK(SCIPsetIntParam(scip, "display/verblevel", 0));
   CHECK(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
   CHECK(SCIPcreateProbBasic(scip, "witness-errors"));
   for( int i = 0; i < 5; ++i )
   {
      char name[16];
      std::snprintf(name, sizeof(name), "x%d", i);
      CHECK(SCIPcreateVarBasic(scip, &vars[i], name, i == 4 ? -100 : 0,
         i == 4 ? 100 : 1, i == 4 ? 1 : 0,
         i == 4 ? SCIP_VARTYPE_CONTINUOUS : SCIP_VARTYPE_BINARY));
      CHECK(SCIPaddVar(scip, vars[i]));
   }
   CHECK(SCIPcreateConsBasicLinear(scip, &cons, "count", 4, vars, coefficients, 2, 2));
   CHECK(SCIPaddCons(scip, cons));
   CHECK(SCIPreleaseCons(scip, &cons));
   CHECK(SCIPparseExpr(scip, &expr, "<x0>*<x1>-<x4>", nullptr, nullptr, nullptr));
   CHECK(SCIPcreateConsBasicNonlinear(scip, &cons, "carrier", expr, -SCIPinfinity(scip), 0));
   CHECK(SCIPaddCons(scip, cons));
   CHECK(SCIPreleaseCons(scip, &cons));
   CHECK(SCIPreleaseExpr(scip, &expr));
   CHECK(SCIPsetBoolParam(scip, "presolving/cardinalitycore/enabled", TRUE));
   /* Run the included producer against native data, injecting only API failures. */
   SCIPfindPresol(scip, "cardinalitycore")->presolexec = executePresol;
}


Test(cardinalitycore_lifetime, native_errors_and_late_stops_release_witness_before_return)
{
   for( failure = 1; failure <= 6; ++failure )
   {
      SCIP* scip = nullptr;
      SCIP_VAR* vars[5];
      reached = 0;
      outstanding = nullptr;
      nativeModel(scip, vars);
      cr_expect_eq(SCIPpresolve(scip), failure <= 4 ? SCIP_ERROR : SCIP_OKAY);
      cr_expect_eq(reached, 1);
      cr_expect_null(outstanding, "native error %d retained its witness", failure);
      cr_expect_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "cardinalitycore")), 0);
      if( failure != 6 ) cr_expect_null(SCIPgetBestSol(scip));
      else cr_expect_not_null(SCIPgetBestSol(scip));
      /* Keep a failed preimage probe runnable too: release its leaked witness. */
      if( outstanding != nullptr ) CHECK(SCIPfreeSol(scip, &outstanding));
      for( auto& var : vars ) CHECK(SCIPreleaseVar(scip, &var));
      CHECK(SCIPfree(&scip));
      cr_expect_eq(BMSgetMemoryUsed(), 0);
   }
}

Test(cardinalitycore_lifetime, duplicate_registration_owns_no_new_data)
{
   SCIP* scip = nullptr;
   CHECK(SCIPcreate(&scip));
   CHECK(SCIPincludePresolCardinalitycore(scip));
   SCIP_Longint before = BMSgetBlockMemoryUsed(SCIPblkmem(scip));
   cr_expect_eq(includeLifetimeTest(scip), SCIP_INVALIDDATA);
   cr_expect_eq(BMSgetBlockMemoryUsed(SCIPblkmem(scip)), before);
   CHECK(SCIPfree(&scip));
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}

static bool cancelExtraction(void* data)
{
   return --*static_cast<int*>(data) == 0;
}

Test(cardinalitycore_lifetime, depth_cache_copy_stop_and_retained_domain_are_refused)
{
   SCIP* scip = nullptr;
   SCIP_VAR* var = nullptr;
   SCIP_EXPR* expr = nullptr;
   CHECK(SCIPcreate(&scip));
   CHECK(SCIPincludeDefaultPlugins(scip));
   CHECK(SCIPcreateProbBasic(scip, "extractor-contracts"));
   CHECK(SCIPcreateVarBasic(scip, &var, "x", 0, 1, 0, SCIP_VARTYPE_BINARY));
   CHECK(SCIPaddVar(scip, var));
   std::unordered_map<SCIP_VAR*, int> positions = {{var, 0}};
   CHECK(SCIPcreateExprVar(scip, &expr, var, nullptr, nullptr));
   for( int depth = 0; depth < 102; ++depth )
   {
      SCIP_EXPR* parent = nullptr;
      CHECK(SCIPcreateExprSum(scip, &parent, 1, &expr, nullptr, 0, nullptr, nullptr));
      CHECK(SCIPreleaseExpr(scip, &expr));
      expr = parent;
   }
   Extractor deep(positions, 1, {});
   cr_expect_throw(deep.read(expr), Refusal);
   CHECK(SCIPreleaseExpr(scip, &expr));

   /* A repeated DAG child uses cached copies; these edges must still charge work
    * and poll for a stop. The source is shallow and has only one final term. */
   CHECK(SCIPcreateExprVar(scip, &expr, var, nullptr, nullptr));
   std::vector<SCIP_EXPR*> children(1000, expr);
   SCIP_EXPR* repeated = nullptr;
   CHECK(SCIPcreateExprSum(scip, &repeated, int(children.size()), children.data(), nullptr, 0, nullptr, nullptr));
   int polls = 2;
   Extractor canceled(positions, 1, {cancelExtraction, &polls});
   cr_expect_throw(canceled.read(repeated), Refusal);
   cr_expect_eq(polls, 0);
   Extractor complete(positions, 1, {});
   cr_expect_eq(complete.read(repeated).begin()->second.n, 125);
   cr_expect_eq(complete.read(repeated).begin()->second.e, 3);
   CHECK(SCIPreleaseExpr(scip, &repeated));
   CHECK(SCIPreleaseExpr(scip, &expr));

   /* b4 keeps domain-bearing zero branches. Cancellation and a zero power
    * must not hide log(x)'s undefined point at the admitted binary x=0. */
   for( int style = 0; style < 2; ++style )
   {
      SCIP_EXPR* varexpr = nullptr;
      SCIP_EXPR* logarithm = nullptr;
      SCIP_EXPR* original = nullptr;
      SCIP_EXPR* simplified = nullptr;
      SCIP_Bool changed = FALSE, infeasible = FALSE;
      CHECK(SCIPcreateExprVar(scip, &varexpr, var, nullptr, nullptr));
      CHECK(SCIPcreateExprLog(scip, &logarithm, varexpr, nullptr, nullptr));
      if( style == 0 )
      {
         SCIP_EXPR* terms[2] = {logarithm, logarithm};
         SCIP_Real coefficients[2] = {1, -1};
         CHECK(SCIPcreateExprSum(scip, &original, 2, terms, coefficients, 0, nullptr, nullptr));
      }
      else CHECK(SCIPcreateExprPow(scip, &original, logarithm, 0, nullptr, nullptr));
      CHECK(SCIPsimplifyExpr(scip, original, &simplified, &changed, &infeasible, nullptr, nullptr));
      cr_assert_not(infeasible);
      Extractor retained(positions, 1, {});
      cr_expect_throw(retained.read(simplified), Refusal);
      CHECK(SCIPreleaseExpr(scip, &simplified));
      CHECK(SCIPreleaseExpr(scip, &original));
      CHECK(SCIPreleaseExpr(scip, &logarithm));
      CHECK(SCIPreleaseExpr(scip, &varexpr));
   }
   CHECK(SCIPreleaseVar(scip, &var));
   CHECK(SCIPfree(&scip));
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}

#if defined(CARDINALITYCORE_NATIVE_FAULT_TESTS)
/* All allocation calls are unarmed outside the feature's constructor. */
static void resetNative(int boundary)
{
   failure = 0;
   reached = 0;
   outstanding = nullptr;
   nativeFailure = boundary;
   allocationNumber = refusedAllocations = allocatedCount = 0;
   unsafeFreeAttempts = witnessFrees = eventCalls = 0;
   boundsAfterFailure = fixingsAfterFailure = 0;
   incomplete = poolCopy = nullptr;
   constructorResult = submissionResult = SCIP_OKAY;
   submissionStored = FALSE;
   registryFillers.clear();
}


static void expectNoPublication(SCIP* scip, SCIP_VAR** vars)
{
   cr_expect_eq(boundsAfterFailure, 0);
   cr_expect_eq(fixingsAfterFailure, 0);
   cr_expect_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "cardinalitycore")), 0);
   cr_expect_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "cardinalitycore")), 0);
   for( int i = 0; i < 5; ++i )
   {
      SCIP_VAR* live = nullptr;
      CHECK(SCIPgetTransformedVar(scip, vars[i], &live));
      cr_expect_eq(SCIPvarGetLbGlobal(live), i == 4 ? -100 : 0);
      cr_expect_eq(SCIPvarGetUbGlobal(live), i == 4 ? 100 : 1);
   }
}

static void finishNative(SCIP*& scip, SCIP_VAR** vars)
{
   for( SCIP_SOL*& filler : registryFillers ) CHECK(SCIPfreeSol(scip, &filler));
   registryFillers.clear();
   for( int i = 0; i < 5; ++i ) CHECK(SCIPreleaseVar(scip, &vars[i]));
   CHECK(SCIPfree(&scip));
   cr_expect_null(scip);
   /* Release BMSgetMemoryUsed is constant, so this is only a conventional check.
    * Partial recovery is independently checked against live block accounting. */
   cr_expect_eq(BMSgetMemoryUsed(), 0);
   std::fprintf(stderr, "native teardown completed: boundary=%d scip=null\n", nativeFailure);
   nativeFailure = 0;
}

static void constructorBoundary(int boundary)
{
   resetNative(boundary);
   SCIP* scip = nullptr;
   SCIP_VAR* vars[5];
   nativeModel(scip, vars);
   cr_expect_eq(SCIPpresolve(scip), SCIP_NOMEMORY);
   cr_expect_eq(constructorResult, SCIP_NOMEMORY);
   cr_assert_eq(refusedAllocations, 1);
   cr_assert_not_null(incomplete);
   cr_assert_eq(allocated[0], incomplete);
   cr_assert_eq(allocatedCount, boundary);
   cr_assert_eq(allocatedSizes[0], sizeof(SCIP_SOL));
   if( boundary >= 2 ) cr_assert_eq(allocatedSizes[1], sizeof(SCIP_REALARRAY));
   if( boundary == 3 )
   {
      cr_assert_eq(allocatedSizes[2], sizeof(SCIP_BOOLARRAY));
      cr_expect_eq(incomplete->primalindex, -1);
      cr_expect_eq(scip->primal->nexistingsols, scip->primal->existingsolssize);
   }
   cr_expect_eq(unsafeFreeAttempts, 0, "feature attempted public free of incomplete native output");
   cr_expect_eq(witnessFrees, 0);
   cr_expect_null(SCIPgetBestSol(scip));
   expectNoPublication(scip, vars);
   /* Test-owned recovery: only the three known allocations can exist at these
    * boundaries. No full-object destructor or registry removal is authorized.
    * Do not inspect uninitialized solution fields after either array failure. */
   for( int i = allocatedCount - 1; i >= 0; --i )
      BMSfreeBlockMemorySize(SCIPblkmem(scip), &allocated[i], allocatedSizes[i]);
   incomplete = outstanding = nullptr;
   cr_expect_eq(BMSgetBlockMemoryUsed(SCIPblkmem(scip)), blocksBeforeConstruction);
   std::fprintf(stderr, "constructor boundary=%d ret=%d unsafe_free=%d recovered_blocks=%d\n",
      boundary, constructorResult, unsafeFreeAttempts, allocatedCount);
   finishNative(scip, vars);
}

Test(cardinalitycore_lifetime, native_realarray_failure_leaves_nonnull_incomplete_output)
{
   constructorBoundary(1);
}
Test(cardinalitycore_lifetime, native_boolarray_failure_leaves_nonnull_incomplete_output)
{
   constructorBoundary(2);
}
Test(cardinalitycore_lifetime, native_registry_growth_failure_leaves_unregistered_output)
{
   constructorBoundary(3);
}

static SCIP_DECL_EVENTEXEC(failAfterInsertion)
{
   ++eventCalls;
   poolCopy = SCIPeventGetSol(event);
   cr_assert_not_null(poolCopy);
   cr_expect_eq(SCIPgetBestSol(scip), poolCopy);
   cr_expect_eq(SCIPgetNSols(scip), 1);
   cr_expect_neq(poolCopy, outstanding, "stored solution must be a distinct native copy");
   /* Distinct from the allocation error, to check preservation of the first error. */
   return SCIP_INVALIDRESULT;
}
static SCIP_DECL_EVENTINIT(catchInsertion)
{
   return SCIPcatchEvent(scip, SCIP_EVENTTYPE_BESTSOLFOUND, eventhdlr, nullptr, nullptr);
}
static SCIP_DECL_EVENTEXIT(dropInsertion)
{
   return SCIPdropEvent(scip, SCIP_EVENTTYPE_BESTSOLFOUND, eventhdlr, nullptr, -1);
}

Test(cardinalitycore_lifetime, native_pool_copy_survives_post_insertion_event_error)
{
   resetNative(4);
   SCIP* scip = nullptr;
   SCIP_VAR* vars[5];
   nativeModel(scip, vars);
   SCIP_EVENTHDLR* handler = nullptr;
   CHECK(SCIPincludeEventhdlrBasic(scip, &handler, "cardinality-insertion-error",
      "native post-insertion error", failAfterInsertion, nullptr));
   CHECK(SCIPsetEventhdlrInit(scip, handler, catchInsertion));
   CHECK(SCIPsetEventhdlrExit(scip, handler, dropInsertion));
   cr_expect_eq(SCIPpresolve(scip), SCIP_INVALIDRESULT);
   cr_expect_eq(submissionResult, SCIP_INVALIDRESULT);
   cr_expect_eq(eventCalls, 1);
   cr_expect_eq(unsafeFreeAttempts, 0);
   cr_expect_eq(witnessFrees, 1);
   cr_expect_null(outstanding);
   cr_assert_not_null(poolCopy);
   cr_assert_eq(SCIPgetBestSol(scip), poolCopy);
   cr_expect_eq(SCIPgetNSols(scip), 1);
   cr_expect_eq(scip->primal->nexistingsols, existingBeforeWitness + 1);
   cr_assert_geq(poolCopy->primalindex, 0);
   cr_assert_lt(poolCopy->primalindex, scip->primal->nexistingsols);
   cr_expect_eq(scip->primal->existingsols[poolCopy->primalindex], poolCopy);
   SCIP_Bool feasible = FALSE;
   CHECK(SCIPcheckSol(scip, poolCopy, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
   cr_expect(feasible);
   CHECK(SCIPcheckSolOrig(scip, poolCopy, &feasible, FALSE, TRUE));
   cr_expect(feasible);
   cr_expect_eq(SCIPgetSolOrigObj(scip, poolCopy), 0);
   expectNoPublication(scip, vars);
   std::fprintf(stderr, "post-insertion ret=%d stored=%d events=%d witness_frees=%d unsafe_free=%d pool_registered=%d\n",
      submissionResult, submissionStored, eventCalls, witnessFrees, unsafeFreeAttempts, poolCopy->primalindex);
   /* Pool copy remains solver-owned. Native teardown drops the event handler and
    * frees it normally; no test repair of pool pointers or counters is needed. */
   finishNative(scip, vars);
}
#endif
