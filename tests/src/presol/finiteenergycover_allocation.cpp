/**@file finiteenergycover_allocation.cpp
 * @brief feature-owned C++ allocation errors at the native presolver boundary
 */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_presol.h"
#include <criterion/criterion.h>
#include <cstdio>
#include <cstring>
#include <new>

namespace
{
constexpr int MAXALLOCATIONS = 4096;
bool armed = false;
int failAt = 0;
int allocations = 0;
int captureReads = 0;
int creations = 0;
int submissions = 0;
int fixings = 0;
int failures = 0;
std::size_t sizes[MAXALLOCATIONS];
void* sites[MAXALLOCATIONS];

SCIP_RETCODE observeEnabled(SCIP* scip, const char* name, SCIP_Bool* value)
{
   SCIP_RETCODE code = SCIPgetBoolParam(scip, name, value);
   if( code == SCIP_OKAY && *value && std::strcmp(name, "presolving/finiteenergycover/enabled") == 0 )
      armed = true; /* Inside the real callback, before its first owned allocation. */
   return code;
}
SCIP_VAR** observeCapture(SCIP* scip)
{
   ++captureReads;
   return SCIPgetOrigVars(scip);
}
SCIP_RETCODE observeCreation(SCIP* scip, SCIP_SOL** sol, SCIP_HEUR* heur)
{
   armed = false; /* Never inject in a native constructor or foreign callback. */
   ++creations;
   return SCIPcreateSol(scip, sol, heur);
}
SCIP_RETCODE observeSubmission(SCIP* scip, SCIP_SOL* sol, SCIP_Bool printreason,
   SCIP_Bool completely, SCIP_Bool bounds, SCIP_Bool integrality, SCIP_Bool rows, SCIP_Bool* stored)
{
   ++submissions;
   return SCIPtrySol(scip, sol, printreason, completely, bounds, integrality, rows, stored);
}
SCIP_RETCODE observeFixing(SCIP* scip, SCIP_VAR* var, SCIP_Real value, SCIP_Bool* infeasible, SCIP_Bool* fixed)
{
   ++fixings;
   return SCIPfixVar(scip, var, value, infeasible, fixed);
}
}

/* ELF interposition observes the actual std::allocator -> operator new call.
 * The disabled path delegates unchanged; no native C allocator is replaced. */
extern "C" void* __real__Znwm(std::size_t size);
extern "C" void* __wrap__Znwm(std::size_t size)
{
   if( armed )
   {
      if( allocations < MAXALLOCATIONS )
      {
         sizes[allocations] = size;
         sites[allocations] = __builtin_return_address(0);
      }
      ++allocations;
      if( allocations == failAt )
      {
         ++failures;
         armed = false;
         throw std::bad_alloc();
      }
   }
   return __real__Znwm(size);
}

#define SCIPgetBoolParam observeEnabled
#define SCIPgetOrigVars observeCapture
#define SCIPcreateSol observeCreation
#define SCIPtrySol observeSubmission
#define SCIPfixVar observeFixing
#include "scip/presol_finiteenergycover.cpp"
#undef SCIPgetBoolParam
#undef SCIPgetOrigVars
#undef SCIPcreateSol
#undef SCIPtrySol
#undef SCIPfixVar

static int runAttempt(int target, void* expectedSite = NULL)
{
   armed = false;
   failAt = target;
   allocations = captureReads = creations = submissions = fixings = failures = 0;
   SCIP* scip = NULL;
   SCIP_VAR* vars[3] = {NULL, NULL, NULL};
   SCIP_CONS* cons = NULL;
   SCIP_Real diagonal[3] = {1.0, 1.0, 1.0};
   SCIP_Real linear[3] = {-0.5, -0.5, -0.5};
   cr_assert_eq(SCIPcreate(&scip), SCIP_OKAY);
   cr_assert_eq(SCIPincludeDefaultPlugins(scip), SCIP_OKAY);
   cr_assert_eq(SCIPcreateProbBasic(scip, "owned-allocation"), SCIP_OKAY);
   cr_assert_eq(SCIPsetIntParam(scip, "display/verblevel", 0), SCIP_OKAY);
   cr_assert_eq(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE), SCIP_OKAY);
   cr_assert_eq(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE), SCIP_OKAY);
   cr_assert_eq(SCIPsetIntParam(scip, "presolving/maxrounds", 1), SCIP_OKAY);
   cr_assert_eq(SCIPsetIntParam(scip, "presolving/finiteenergycover/maxrounds", 1), SCIP_OKAY);
   cr_assert_eq(SCIPsetBoolParam(scip, "presolving/finiteenergycover/enabled", TRUE), SCIP_OKAY);
   for( int i = 0; i < 3; ++i )
   {
      char name[8];
      std::snprintf(name, sizeof(name), "x%d", i);
      cr_assert_eq(SCIPcreateVarBasic(scip, &vars[i], name, -1, 1, -1, SCIP_VARTYPE_INTEGER), SCIP_OKAY);
      cr_assert_eq(SCIPaddVar(scip, vars[i]), SCIP_OKAY);
   }
   cr_assert_eq(SCIPcreateConsQuadraticNonlinear(scip, &cons, "energy", 3, vars, linear,
      3, vars, vars, diagonal, -SCIPinfinity(scip), 0.0,
      TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE), SCIP_OKAY);
   cr_assert_eq(SCIPaddCons(scip, cons), SCIP_OKAY);
   SCIP_RETCODE code = SCIP_ERROR;
   bool escaped = false;
   try { code = SCIPpresolve(scip); }
   catch( const std::bad_alloc& ) { escaped = true; }
   armed = false;
   cr_assert_gt(allocations, 0);
   cr_assert_lt(allocations, MAXALLOCATIONS);
   cr_assert_eq(captureReads, 2);
   if( target != 0 )
   {
      cr_assert_eq(allocations, target);
      cr_assert_eq(failures, 1);
      cr_assert_eq(creations, 0);
      cr_assert_eq(submissions, 0);
      cr_assert_eq(fixings, 0);
      cr_assert_eq(SCIPgetNSols(scip), 0);
      cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip, "finiteenergycover")), 0);
      if( expectedSite != NULL ) cr_assert_eq(sites[target - 1], expectedSite);
      for( SCIP_VAR* var : vars )
      {
         SCIP_VAR* current = NULL;
         cr_assert_eq(SCIPgetTransformedVar(scip, var, &current), SCIP_OKAY);
         cr_assert_eq(SCIPvarGetLbGlobal(current), -1.0);
         cr_assert_eq(SCIPvarGetUbGlobal(current), 1.0);
      }
   }
   else
   {
      cr_assert_eq(creations, 1);
      cr_assert_eq(submissions, 1);
      cr_assert_eq(fixings, 3);
   }
   int count = allocations;
   std::fprintf(stderr, "allocation witness: target=%d count=%d bytes=%zu site=%p escaped=%d code=%d create=%d submit=%d fix=%d\n",
      target, count, sizes[count - 1], sites[count - 1], int(escaped), int(code), creations, submissions, fixings);
   cr_assert_eq(SCIPreleaseCons(scip, &cons), SCIP_OKAY);
   for( SCIP_VAR*& var : vars ) cr_assert_eq(SCIPreleaseVar(scip, &var), SCIP_OKAY);
   cr_assert_eq(SCIPfree(&scip), SCIP_OKAY);
   cr_assert_eq(BMSgetMemoryUsed(), 0);
   /* Observe and clean the old owner safely before failing the decisive check. */
   cr_assert_not(escaped, "feature-owned std::bad_alloc escaped the native presolver callback");
   cr_assert_eq(code, target == 0 ? SCIP_OKAY : SCIP_NOMEMORY);
   return count;
}

Test(finiteenergycover_allocation, capture_allocation_failure)
{
   runAttempt(1);
   cr_assert_eq(sizes[0], 3 * sizeof(SCIP_VAR*));
}

Test(finiteenergycover_allocation, publication_values_allocation_failure)
{
   /* Calibrate this exact callback and fixture. The last three preconstructor
    * allocations are the real values vector's growth to one, two, four doubles.
    * Then refuse its final allocation at the identical call site and ordinal. */
   int count = runAttempt(0);
   cr_assert_geq(count, 3);
   cr_assert_eq(sizes[count - 3], sizeof(double));
   cr_assert_eq(sizes[count - 2], 2 * sizeof(double));
   cr_assert_eq(sizes[count - 1], 4 * sizeof(double));
   void* site = sites[count - 1];
   runAttempt(count, site);
   cr_assert_eq(sizes[count - 1], 4 * sizeof(double));
}
