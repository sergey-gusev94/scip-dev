/** @file finitelog.c
 *  @brief finite logarithm images preserve original optimization and domain contracts
 */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/presol_finitelog.h"
#include "scip/pub_presol.h"
#include "scip/struct_presol.h"
#include "include/scip_test.h"
#include <math.h>

static SCIP* scip;
static SCIP_VAR* x;
static SCIP_VAR* y;
static SCIP_VAR* z;

static void setup(void)
{
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   /* Allows this suite to be linked against the frozen library during local development. */
   if( SCIPgetParam(scip, "presolving/finitelog/enabled") == NULL )
      SCIP_CALL( SCIPincludePresolFinitelog(scip) );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetIntParam(scip, "lp/threads", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "parallel/maxnthreads", 1) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "finite_log_test") );
   x = NULL; y = NULL; z = NULL;
}
static void teardown(void)
{
   if( x != NULL ) SCIP_CALL( SCIPreleaseVar(scip, &x) );
   if( y != NULL ) SCIP_CALL( SCIPreleaseVar(scip, &y) );
   if( z != NULL ) SCIP_CALL( SCIPreleaseVar(scip, &z) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}
static void variables(SCIP_VARTYPE type, double lb, double ub, double xobj)
{
   SCIP_CALL( SCIPcreateVarBasic(scip, &x, "x", lb, ub, xobj, type) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &y, "y", lb, ub, xobj, type) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &z, "z", -200, 200, 1, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, x) );
   SCIP_CALL( SCIPaddVar(scip, y) );
   SCIP_CALL( SCIPaddVar(scip, z) );
}
static void row(const char* text)
{
   SCIP_CONS* cons;
   SCIP_Bool success;
   SCIP_CALL( SCIPparseCons(scip, &cons, text,
      TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
}
static void solve(SCIP_Bool enabled)
{
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/finitelog/enabled", enabled) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
}
static int additions(void)
{
   return SCIPpresolGetNAddConss(SCIPfindPresol(scip, "finitelog"));
}
TestSuite(finitelog, .init = setup, .fini = teardown);

#ifdef SCIP_WITH_FINITELOG
/** Isolated early-refusal boundary, before a synthetic Benders lifecycle. */
static void expectEarlyRefusal(void)
{
   SCIP_PRESOL* presol = SCIPfindPresol(scip, "finitelog");
   SCIP_RESULT result;
   int changes = 0;
   SCIP_CALL( presol->presolexec(scip, presol, 0, SCIP_PRESOLTIMING_FAST,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      &changes, &changes, &changes, &changes, &changes,
      &changes, &changes, &changes, &changes, &changes, &result) );
   cr_assert_eq(result, SCIP_DIDNOTRUN);
   cr_assert_eq(changes, 0);
}
Test(finitelog, disabled)
{
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 1);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) >= 0;");
   solve(FALSE);
   cr_assert_eq(additions(), 0);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 2-3*log(3), 1e-6);
}
Test(finitelog, convex_objective_interior)
{
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 1);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) >= 0;");
   solve(TRUE);
   cr_assert_eq(additions(), 5);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 2-3*log(3), 1e-6);
}
Test(finitelog, nonpositive_box_refuses)
{
   variables(SCIP_VARTYPE_INTEGER, -2, 2, 0);
   row("[nonlinear] <obj>: <z> - log(<x>+<y>) >= 0;");
   /* This tests refusal only. The baseline has a separately reported
    * endpoint/domain issue on this source, outside the table's scope. */
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/finitelog/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(additions(), 0);
}
Test(finitelog, negative_affine_coefficients)
{
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 0);
   row("[nonlinear] <obj>: <z> - log(10-<x>-2*<y>) >= 0;");
   solve(TRUE);
   cr_assert_eq(additions(), 5);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 0, 1e-6);
}
Test(finitelog, tiny_argument_refuses)
{
   variables(SCIP_VARTYPE_BINARY, 0, 1, 0);
   row("[nonlinear] <obj>: <z> - log(9.094947017729282379150390625e-13*(1+<x>+<y>)) >= 0;");
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/finitelog/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(additions(), 0);
}
Test(finitelog, maximization)
{
   variables(SCIP_VARTYPE_BINARY, 0, 1, 0);
   SCIP_CALL( SCIPsetObjsense(scip, SCIP_OBJSENSE_MAXIMIZE) );
   row("[nonlinear] <obj>: <z> - log(1+<x>+<y>) <= 0;");
   solve(TRUE);
   cr_assert_eq(additions(), 5);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), log(3), 1e-6);
}
Test(finitelog, continuous_argument_refuses)
{
   variables(SCIP_VARTYPE_CONTINUOUS, 0, 3, 0);
   row("[nonlinear] <obj>: <z> - log(1+<x>+<y>) >= 0;");
   solve(TRUE);
   cr_assert_eq(additions(), 0);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 0, 1e-6);
}
Test(finitelog, large_image_refuses)
{
   variables(SCIP_VARTYPE_INTEGER, 0, 16, 0);
   row("[nonlinear] <obj>: <z> - log(1+<x>+<y>) >= 0;");
   solve(TRUE);
   cr_assert_eq(additions(), 0);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 0, 1e-6);
}
Test(finitelog, nonlinear_argument_refuses)
{
   variables(SCIP_VARTYPE_BINARY, 0, 1, 0);
   row("[nonlinear] <obj>: <z> - log(1+<x>*<y>) >= 0;");
   solve(TRUE);
   cr_assert_eq(additions(), 0);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 0, 1e-6);
}

Test(finitelog, reoptimization_refuses)
{
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 1);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) >= 0;");
   SCIP_CALL( SCIPenableReoptimization(scip, TRUE) );
   solve(TRUE);
   cr_assert_eq(additions(), 0);
}
static SCIP_DECL_PRICERREDCOST(noPricing)
{
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}
Test(finitelog, pricing_refuses)
{
   SCIP_PRICER* pricer;
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 1);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) >= 0;");
   SCIP_CALL( SCIPincludePricerBasic(scip, &pricer, "test", "test", 0, FALSE, noPricing, NULL, NULL) );
   SCIP_CALL( SCIPactivatePricer(scip, pricer) );
   solve(TRUE);
   cr_assert_eq(additions(), 0);
}

Test(finitelog, unrelated_nonlinear_row_refuses)
{
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 1);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) >= 0;");
   row("[nonlinear] <other>: <x>*<y> <= 4;");
   solve(TRUE);
   cr_assert_eq(additions(), 0);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 2-3*log(3), 1e-6);
}
Test(finitelog, mixed_unsupported_log_refuses_whole_model)
{
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 1);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) + log(1+<z>^2) >= 0;");
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/finitelog/enabled", TRUE) );
   SCIP_CALL( SCIPsetLongintParam(scip, "limits/nodes", 0) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(additions(), 0);
}

Test(finitelog, weakly_implied_continuous_arguments_refuse)
{
   SCIP_Bool infeasible;
   variables(SCIP_VARTYPE_CONTINUOUS, 0, 3, 1);
   SCIP_CALL( SCIPchgVarImplType(scip, x, SCIP_IMPLINTTYPE_WEAK, &infeasible) );
   cr_assert(!infeasible);
   SCIP_CALL( SCIPchgVarImplType(scip, y, SCIP_IMPLINTTYPE_WEAK, &infeasible) );
   cr_assert(!infeasible);
   cr_assert(SCIPvarIsIntegral(x));
   cr_assert_eq(SCIPvarGetType(x), SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) >= 0;");
   solve(TRUE);
   cr_assert_eq(additions(), 0);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 2-3*log(3), 1e-6);
}
Test(finitelog, stopped_solve_adds_nothing)
{
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 1);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) >= 0;");
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/finitelog/enabled", TRUE) );
   SCIP_CALL( SCIPsetRealParam(scip, "limits/time", 0.0) );
   expectEarlyRefusal();
   cr_assert_eq(additions(), 0);
}
Test(finitelog, active_benders_refuses)
{
   SCIP_BENDERS* benders;
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 1);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) >= 0;");
   benders = SCIPfindBenders(scip, "default");
   cr_assert_not_null(benders);
   SCIP_CALL( SCIPactivateBenders(scip, benders, 0) );
   cr_assert_eq(SCIPgetNActiveBenders(scip), 1);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/finitelog/enabled", TRUE) );
   expectEarlyRefusal();
   cr_assert_eq(additions(), 0);
   SCIP_CALL( SCIPdeactivateBenders(scip, benders) );
}
#else
Test(finitelog, unavailable_enable_is_explicit)
{
   SCIP_Bool enabled;
   SCIP_CALL( SCIPgetBoolParam(scip, "presolving/finitelog/enabled", &enabled) );
   cr_assert(!enabled);
   cr_assert_eq(SCIPsetBoolParam(scip, "presolving/finitelog/enabled", TRUE), SCIP_INVALIDCALL);
   SCIP_CALL( SCIPgetBoolParam(scip, "presolving/finitelog/enabled", &enabled) );
   cr_assert(!enabled);
}
#endif
