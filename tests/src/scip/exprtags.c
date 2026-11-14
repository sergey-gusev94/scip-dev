/** Regression for scipopt/scip#282: original expressions survive freeTransform. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/expr_var.h"
#include "scip/expr_pow.h"
#include "scip/pub_expr.h"
#include "include/scip_test.h"

Test(exprtags, free_transform)
{
   SCIP* scip;
   SCIP_VAR* x;
   SCIP_EXPR* v;
   SCIP_EXPR* r;
   SCIP_SOL* sol;
   SCIP_Longint firsttag;
   SCIP_Longint secondtag;
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "tags") );
   SCIP_CALL( SCIPcreateVarBasic(scip, &x, "x", 1.0, 2.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, x) );
   SCIP_CALL( SCIPcreateExprVar(scip, &v, x, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprPow(scip, &r, v, 0.5, NULL, NULL) );
   SCIP_CALL( SCIPcreateOrigSol(scip, &sol, NULL) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, x, 1.0) );
   firsttag = SCIPgetExprNewSoltag(scip);
   SCIP_CALL( SCIPevalExpr(scip, r, sol, firsttag) );
   SCIP_CALL( SCIPfreeSol(scip, &sol) );
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPfreeTransform(scip) );
   SCIP_CALL( SCIPchgVarUb(scip, x, 4.0) );
   SCIP_CALL( SCIPcreateOrigSol(scip, &sol, NULL) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, x, 4.0) );
   secondtag = SCIPgetExprNewSoltag(scip);
   SCIP_CALL( SCIPevalExpr(scip, r, sol, secondtag) );
   cr_expect_neq(firsttag, secondtag);
   cr_expect_float_eq(SCIPexprGetEvalValue(r), 2.0, 1e-12);
   SCIP_CALL( SCIPfreeSol(scip, &sol) );
   SCIP_CALL( SCIPreleaseExpr(scip, &r) );
   SCIP_CALL( SCIPreleaseExpr(scip, &v) );
   SCIP_CALL( SCIPreleaseVar(scip, &x) );
   SCIP_CALL( SCIPfree(&scip) );
}
