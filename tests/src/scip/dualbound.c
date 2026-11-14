/** Regression for scipopt/scip#279, using the issue's two-knapsack problem. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "include/scip_test.h"

static SCIP_Real bound;
static SCIP_Bool done;
static SCIP_DECL_PRESOLEXEC(presolExecPublish)
{
   *result = SCIP_DIDNOTRUN;
   if( !done )
   {
      done = TRUE;
      SCIP_CALL( SCIPupdateLocalDualbound(scip, bound) );
      cr_assert_float_eq(SCIPgetDualbound(scip), bound, 1e-9);
   }
   return SCIP_OKAY;
}

static void checkBound(SCIP_Bool maximize, SCIP_Real offset, SCIP_Real published, SCIP_Real expected)
{
   SCIP* scip;
   SCIP_VAR* vars[30];
   SCIP_CONS* cons;
   SCIP_Real a[30];
   SCIP_Real b[30];
   int i;
   done = FALSE;
   bound = published;
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPincludePresolBasic(scip, NULL, "publish", "publishes a dual bound", 10000000, -1,
         SCIP_PRESOLTIMING_FAST, presolExecPublish, NULL) );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "repro") );
   SCIP_CALL( SCIPsetObjsense(scip, maximize ? SCIP_OBJSENSE_MAXIMIZE : SCIP_OBJSENSE_MINIMIZE) );
   SCIP_CALL( SCIPaddOrigObjoffset(scip, offset) );
   for( i = 0; i < 30; ++i )
   {
      char name[16];
      (void) snprintf(name, sizeof(name), "x%d", i);
      a[i] = 20 + (7 * i) % 31;
      b[i] = 18 + (5 * i) % 29;
      SCIP_CALL( SCIPcreateVarBasic(scip, &vars[i], name, 0.0, 1.0, a[i] + (11 * i) % 13, SCIP_VARTYPE_BINARY) );
      SCIP_CALL( SCIPaddVar(scip, vars[i]) );
   }
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "knapsack", 30, vars, a,
         maximize ? -SCIPinfinity(scip) : 300.5, maximize ? 300.5 : SCIPinfinity(scip)) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, "row2", 30, vars, b,
         maximize ? -SCIPinfinity(scip) : 280.5, maximize ? 280.5 : SCIPinfinity(scip)) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert(done);
   cr_assert_eq(SCIPgetStage(scip), SCIP_STAGE_PRESOLVED);
   /* Exercise the PRESOLVED case with a tighter valid bound, too. */
   SCIP_CALL( SCIPupdateLocalDualbound(scip, published + (maximize ? -1.0 : 1.0)) );
   cr_expect_float_eq(SCIPgetDualbound(scip), published + (maximize ? -1.0 : 1.0), 1e-9);
   SCIP_CALL( SCIPsolve(scip) );
   cr_expect_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), expected, 1e-6);
   for( i = 0; i < 30; ++i )
      SCIP_CALL( SCIPreleaseVar(scip, &vars[i]) );
   SCIP_CALL( SCIPfree(&scip) );
}

Test(dualbound, presolving_maximize) { checkBound(TRUE, 0.0, 1000.0, 391.0); }
Test(dualbound, presolving_offset) { checkBound(FALSE, 500.0, 400.0, 823.0); }
