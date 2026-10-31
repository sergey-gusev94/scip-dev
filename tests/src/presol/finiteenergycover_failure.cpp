/**@file finiteenergycover_failure.cpp
 * @brief temporary-solution ownership when native publication calls fail
 */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_presol.h"
#include <criterion/criterion.h>

namespace
{
int failure = 0;
int assignments = 0;
int releases = 0;
SCIP_SOL* retained = NULL;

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
   return SCIPfreeSol(scip, sol);
}

SCIP_RETCODE submitSolution(SCIP* scip, SCIP_SOL** sol, SCIP_Bool printreason,
   SCIP_Bool completely, SCIP_Bool bounds, SCIP_Bool integrality, SCIP_Bool rows, SCIP_Bool* stored)
{
   if( failure == 2 ) return SCIP_ERROR;
   if( failure == 3 )
   {
      SCIP_RETCODE code = releaseSolution(scip, sol);
      return code == SCIP_OKAY ? SCIP_ERROR : code;
   }
   return SCIPtrySolFree(scip, sol, printreason, completely, bounds, integrality, rows, stored);
}
}

/* Inject errors only at this producer's native API boundary. The linked
 * solver and its other plugins retain their ordinary implementations. */
#define SCIPsetSolVal assignValue
#define SCIPfreeSol releaseSolution
#define SCIPtrySolFree submitSolution
#include "scip/presol_finiteenergycover.cpp"
#undef SCIPsetSolVal
#undef SCIPfreeSol
#undef SCIPtrySolFree

static void requireCleanup(int mode, SCIP_RETCODE expected)
{
   SCIP* scip = NULL;
   SCIP_VAR* vars[3] = {NULL, NULL, NULL};
   SCIP_CONS* cons = NULL;
   SCIP_Real diagonal[3] = {1.0, 1.0, 1.0};
   SCIP_Real linear[3] = {-0.5, -0.5, -0.5};
   failure = mode;
   assignments = 0;
   releases = 0;
   retained = NULL;
   cr_assert_eq(SCIPcreate(&scip), SCIP_OKAY);
   cr_assert_eq(SCIPincludeDefaultPlugins(scip), SCIP_OKAY);
   cr_assert_eq(SCIPcreateProbBasic(scip, "native-error-cleanup"), SCIP_OKAY);
   cr_assert_eq(SCIPsetIntParam(scip, "display/verblevel", 0), SCIP_OKAY);
   cr_assert_eq(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE), SCIP_OKAY);
   cr_assert_eq(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE), SCIP_OKAY);
   cr_assert_eq(SCIPsetIntParam(scip, "presolving/maxrounds", 1), SCIP_OKAY);
   cr_assert_eq(SCIPsetIntParam(scip, "presolving/finiteenergycover/maxrounds", 1), SCIP_OKAY);
   cr_assert_eq(SCIPsetBoolParam(scip, "presolving/finiteenergycover/enabled", TRUE), SCIP_OKAY);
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
   /* Preserve a clean process even when checking the old leaking producer. */
   if( retained != NULL ) cr_assert_eq(SCIPfreeSol(scip, &retained), SCIP_OKAY);
   cr_assert_eq(SCIPreleaseCons(scip, &cons), SCIP_OKAY);
   for( SCIP_VAR*& var : vars ) cr_assert_eq(SCIPreleaseVar(scip, &var), SCIP_OKAY);
   cr_assert_eq(SCIPfree(&scip), SCIP_OKAY);
   cr_assert_eq(code, expected);
   cr_assert_eq(assignments, mode == 1 ? 2 : 3);
   cr_assert_eq(fixings, 0);
   cr_assert_eq(releases, 1, "producer must release its solution on native error");
   cr_assert(cleaned);
}

Test(finiteenergycover_failure, coordinate_assignment_failure)
{
   requireCleanup(1, SCIP_NOMEMORY);
}

Test(finiteenergycover_failure, submission_failure_before_consumption)
{
   requireCleanup(2, SCIP_ERROR);
}

Test(finiteenergycover_failure, submission_failure_after_consumption)
{
   requireCleanup(3, SCIP_ERROR);
}
