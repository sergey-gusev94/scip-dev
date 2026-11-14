/** Regressions for scipopt/scip#280: epsilon-close intervals are not fixed values. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "include/scip_test.h"

static void checkModel(const char* file, SCIP_Real expected)
{
   SCIP* scip;
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPreadProb(scip, file, NULL) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_expect_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), expected, 1e-6);
   cr_expect_float_eq(SCIPgetDualbound(scip), expected, 1e-6);
   SCIP_CALL( SCIPfree(&scip) );
}
Test(probingbounds, reciprocal) { checkModel("src/scip/reciprocal.cip", 1.0); }
Test(probingbounds, twoscale) { checkModel("src/scip/twoscale.cip", 0.0); }
