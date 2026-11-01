/**@file finiteenergycover_creation.cpp
 * @brief real constructor failure at native solution-registry growth
 */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/primal.h"
#include "scip/struct_scip.h"
#include "scip/struct_primal.h"
#include "scip/struct_sol.h"
#include <criterion/criterion.h>
#include <vector>

namespace
{
bool armed = false;
void* registry = NULL;
int refusals = 0;
}

extern "C" void* __real_realloc(void*, size_t);
extern "C" void* __wrap_realloc(void* ptr, size_t size)
{
   if( armed && ptr == registry )
   {
      ++refusals;
      return NULL;
   }
   return __real_realloc(ptr, size);
}

Test(finiteenergycover_creation, failed_registration_is_not_a_caller_owned_solution)
{
   SCIP* scip = NULL;
   cr_assert_eq(SCIPcreate(&scip), SCIP_OKAY);
   cr_assert_eq(SCIPincludeDefaultPlugins(scip), SCIP_OKAY);
   cr_assert_eq(SCIPcreateProbBasic(scip, "constructor-registry-failure"), SCIP_OKAY);
   std::vector<SCIP_SOL*> existing;
   SCIP_PRIMAL* primal = scip->origprimal;
   do
   {
      SCIP_SOL* sol = NULL;
      cr_assert_eq(SCIPcreateSol(scip, &sol, NULL), SCIP_OKAY);
      existing.push_back(sol);
   }
   while( primal->nexistingsols < primal->existingsolssize );
   int count = primal->nexistingsols;
   int capacity = primal->existingsolssize;
   registry = primal->existingsols;
   refusals = 0;
   SCIP_SOL* candidate = NULL;
   SCIP_SOL* adopted = NULL;
   armed = true;
   SCIP_RETCODE code = SCIPcreateSol(scip, &candidate, NULL);
   armed = false;
   /* Adoption requires successful completion, even for a nonnull output. */
   if( code == SCIP_OKAY ) adopted = candidate;
   cr_assert_eq(code, SCIP_NOMEMORY);
   cr_assert_eq(refusals, 1);
   cr_assert_null(adopted);
   cr_assert_not_null(candidate);
   cr_assert_eq(candidate->primalindex, -1);
   cr_assert_eq(primal->nexistingsols, count);
   cr_assert_eq(primal->existingsolssize, capacity);
   cr_assert_eq(primal->existingsols, registry);
   for( int i = 0; i < count; ++i )
   {
      cr_assert_eq(primal->existingsols[i], existing[i]);
      cr_assert_eq(existing[i]->primalindex, i);
   }
   /* Test-owned recovery, NOT production OOM recovery: the native constructor
    * has finished initialization but failed its final registry insertion.
    * Complete that native insertion before calling the public free operation.
    * Calling SCIPfreeSol on the unregistered candidate would corrupt registry
    * state. Earlier partial-initialization boundaries are not covered here. */
   cr_assert_eq(SCIPprimalSolCreated(primal, scip->set, candidate), SCIP_OKAY);
   cr_assert_eq(candidate->primalindex, count);
   cr_assert_eq(primal->nexistingsols, count + 1);
   cr_assert_eq(SCIPfreeSol(scip, &candidate), SCIP_OKAY);
   cr_assert_eq(primal->nexistingsols, count);
   for( SCIP_SOL*& sol : existing ) cr_assert_eq(SCIPfreeSol(scip, &sol), SCIP_OKAY);
   cr_assert_eq(primal->nexistingsols, 0);
   cr_assert_eq(SCIPfree(&scip), SCIP_OKAY);
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}
