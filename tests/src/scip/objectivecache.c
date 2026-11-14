/** Regression for scipopt/scip#284: admission must price the submitted point. */
#include <math.h>
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "include/scip_test.h"

static SCIP_VAR* x;
static SCIP_VAR* y;
static SCIP_Bool original;
static int method;
static SCIP_Bool injected;
static SCIP_Real offset;
static SCIP_Real price;
static SCIP_Real expected;

static SCIP_DECL_EVENTEXEC(inject)
{
   SCIP_SOL* sol;
   SCIP_Bool stored;
   if( injected )
      return SCIP_OKAY;
   injected = TRUE;
   if( original )
      SCIP_CALL( SCIPcreateOrigSol(scip, &sol, NULL) );
   else
      SCIP_CALL( SCIPcreateSol(scip, &sol, NULL) );
   /* With a negative price, establish an incumbent worse than the submitted point. The stale cache would reject it. */
   if( price < 0.0 )
   {
      SCIP_CALL( SCIPsetSolVal(scip, sol, y, 1.0) );
      SCIP_CALL( SCIPaddSol(scip, sol, &stored) );
      cr_assert(stored);
      SCIP_CALL( SCIPfreeSol(scip, &sol) );
      if( original )
         SCIP_CALL( SCIPcreateOrigSol(scip, &sol, NULL) );
      else
         SCIP_CALL( SCIPcreateSol(scip, &sol, NULL) );
   }
   SCIP_CALL( SCIPsetSolVal(scip, sol, x, 1.0) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, y, price < 0.0 ? 2.0 : 1.0) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, x, 0.0) );
   if( method == 0 )
      SCIP_CALL( SCIPtrySol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored) );
   else if( method == 1 )
      SCIP_CALL( SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored) );
   else if( method == 2 )
      SCIP_CALL( SCIPaddSol(scip, sol, &stored) );
   else
      SCIP_CALL( SCIPaddSolFree(scip, &sol, &stored) );
   cr_expect_float_eq(SCIPgetPrimalbound(scip), expected, 1e-9);
   if( sol != NULL )
      SCIP_CALL( SCIPfreeSol(scip, &sol) );
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINITSOL(start)
{
   SCIP_CALL( SCIPcatchEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, NULL, NULL) );
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXITSOL(stop)
{
   SCIP_CALL( SCIPdropEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, NULL, -1) );
   return SCIP_OKAY;
}
static void checkAdmission(SCIP_Bool orig, int api, SCIP_Real objoffset, SCIP_Real yprice)
{
   SCIP* scip;
   SCIP_EVENTHDLR* eventhdlr;
   original = orig;
   method = api;
   offset = objoffset;
   price = yprice;
   expected = offset + (price < 0.0 ? 2.0 * price : price);
   injected = FALSE;
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "cache") );
   SCIP_CALL( SCIPaddOrigObjoffset(scip, offset) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &x, "large_cost", 0.0, 1.0, ldexp(1.0, 60), SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &y, "price", 1.0, 2.0, price, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, x) );
   SCIP_CALL( SCIPaddVar(scip, y) );
   SCIP_CALL( SCIPincludeEventhdlrBasic(scip, &eventhdlr, "inject", "inject", inject, NULL) );
   SCIP_CALL( SCIPsetEventhdlrInitsol(scip, eventhdlr, start) );
   SCIP_CALL( SCIPsetEventhdlrExitsol(scip, eventhdlr, stop) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 0) );
   if( price < 0.0 )
      SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_expect(injected);
   cr_expect_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), expected, 1e-9);
   cr_expect_float_eq(SCIPgetSolOrigObj(scip, SCIPgetBestSol(scip)), expected, 1e-9);
   SCIP_CALL( SCIPreleaseVar(scip, &x) );
   SCIP_CALL( SCIPreleaseVar(scip, &y) );
   SCIP_CALL( SCIPfree(&scip) );
}
Test(objectivecache, original_try) { checkAdmission(TRUE, 0, 0.0, 1.0); }
Test(objectivecache, original_try_free) { checkAdmission(TRUE, 1, 0.0, 1.0); }
Test(objectivecache, original_add) { checkAdmission(TRUE, 2, 0.0, 1.0); }
Test(objectivecache, original_add_free) { checkAdmission(TRUE, 3, 0.0, 1.0); }
Test(objectivecache, transformed_try) { checkAdmission(FALSE, 0, 0.0, 1.0); }
Test(objectivecache, transformed_try_free) { checkAdmission(FALSE, 1, 0.0, 1.0); }
Test(objectivecache, transformed_add) { checkAdmission(FALSE, 2, 0.0, 1.0); }
Test(objectivecache, transformed_add_free) { checkAdmission(FALSE, 3, 0.0, 1.0); }
Test(objectivecache, original_offset) { checkAdmission(TRUE, 0, 5.0, 1.0); }
Test(objectivecache, transformed_offset) { checkAdmission(FALSE, 0, 5.0, 1.0); }
Test(objectivecache, original_overestimate) { checkAdmission(TRUE, 0, 0.0, -1.0); }
Test(objectivecache, transformed_overestimate) { checkAdmission(FALSE, 0, 0.0, -1.0); }
