#include "scip/event_dualgap.h"
#include "scip/pub_branch.h"
#include "scip/pub_event.h"
#include "scip/pub_heur.h"
#include "scip/pub_nodesel.h"
#include "scip/pub_presol.h"
#include "scip/pub_prop.h"
#include "scip/pub_sepa.h"
#include "scip/pub_var.h"
#include "scip/scip.h"
extern "C" {
#include "scip/scipdefplugins.h"
}
#include <cstdlib>
#include <cstring>
#include <iostream>

/* Compare registration with precisely the added handler omitted. All existing
 * plugins, their priorities and their lazy sorts run through production code. */
#define SCIPincludeDefaultPlugins baselinePlugins
#define SCIPincludeEventhdlrDualgap(scip) SCIP_OKAY
/* The benchmark has CONOPT off; its unexported include routine is a no-op. */
#ifndef SCIP_WITH_CONOPT
#define SCIPincludeNlpSolverConopt(scip) SCIP_OKAY
#endif
#include "../src/scip/scipdefplugins.c"
#undef SCIPincludeDefaultPlugins
#undef SCIPincludeEventhdlrDualgap
#ifndef SCIP_WITH_CONOPT
#undef SCIPincludeNlpSolverConopt
#endif

static void require(bool v, const char *text) {
   if (!v) {
      std::cerr << text << '\n';
      std::exit(1);
   }
}
#define ORDER(get, n, name)                                                                                  \
   do {                                                                                                      \
      require(n(a) == n(b), "plugin count changed");                                                         \
      for (int i = 0; i < n(a); ++i)                                                                         \
         require(!std::strcmp(name(get(a)[i]), name(get(b)[i])), "plugin order changed");                    \
   } while (false)
static SCIP_DECL_PRICERREDCOST(noPricing) {
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}
int main() {
   SCIP *a = nullptr, *b = nullptr;
   SCIP_CALL_ABORT(SCIPcreate(&a));
   SCIP_CALL_ABORT(SCIPcreate(&b));
   SCIP_CALL_ABORT(baselinePlugins(a));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(b));
   ORDER(SCIPgetHeurs, SCIPgetNHeurs, SCIPheurGetName);
   ORDER(SCIPgetPresols, SCIPgetNPresols, SCIPpresolGetName);
   ORDER(SCIPgetProps, SCIPgetNProps, SCIPpropGetName);
   ORDER(SCIPgetSepas, SCIPgetNSepas, SCIPsepaGetName);
   ORDER(SCIPgetBranchrules, SCIPgetNBranchrules, SCIPbranchruleGetName);
   ORDER(SCIPgetNodesels, SCIPgetNNodesels, SCIPnodeselGetName);
   require(SCIPgetNEventhdlrs(b) == SCIPgetNEventhdlrs(a) + 1, "event handler count");
   for (int j = 0; j < SCIPgetNEventhdlrs(a); ++j)
      require(!std::strcmp(SCIPeventhdlrGetName(SCIPgetEventhdlrs(a)[j]),
                           SCIPeventhdlrGetName(SCIPgetEventhdlrs(b)[j])),
              "event handler prefix changed");
   std::cout << "baseline/candidate event handlers " << SCIPgetNEventhdlrs(a) << '/' << SCIPgetNEventhdlrs(b)
             << " presolvers " << SCIPgetNPresols(b) << " propagators " << SCIPgetNProps(b) << " heuristics "
             << SCIPgetNHeurs(b) << " separators " << SCIPgetNSepas(b) << '\n';
   SCIP_CALL_ABORT(SCIPfree(&a));
   SCIP_CALL_ABORT(SCIPsetBoolParam(b, "constraints/dualgap/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPcreateProbBasic(b, "accepted-band"));
   SCIP_VAR *x = nullptr, *z = nullptr;
   SCIP_CALL_ABORT(SCIPcreateVarBasic(b, &x, "x", 0, 2, 0, SCIP_VARTYPE_INTEGER));
   SCIP_CALL_ABORT(SCIPaddVar(b, x));
   SCIP_CALL_ABORT(
       SCIPcreateVarBasic(b, &z, "z", -SCIPinfinity(b), SCIPinfinity(b), 1, SCIP_VARTYPE_CONTINUOUS));
   SCIP_CALL_ABORT(SCIPaddVar(b, z));
   SCIP_EXPR *vx = nullptr, *vz = nullptr, *shift = nullptr, *square = nullptr, *row = nullptr;
   SCIP_CALL_ABORT(SCIPcreateExprVar(b, &vx, x, nullptr, nullptr));
   SCIP_CALL_ABORT(SCIPcreateExprVar(b, &vz, z, nullptr, nullptr));
   SCIP_Real one = 1;
   SCIP_CALL_ABORT(SCIPcreateExprSum(b, &shift, 1, &vx, &one, -1, nullptr, nullptr));
   SCIP_CALL_ABORT(SCIPcreateExprPow(b, &square, shift, 2, nullptr, nullptr));
   SCIP_EXPR *children[] = {square, vz};
   SCIP_Real coefficients[] = {1, -1};
   SCIP_CALL_ABORT(SCIPcreateExprSum(b, &row, 2, children, coefficients, 0, nullptr, nullptr));
   SCIP_CONS *cons = nullptr;
   SCIP_CALL_ABORT(SCIPcreateConsBasicNonlinear(b, &cons, "epigraph", row, -SCIPinfinity(b), 0));
   SCIP_CALL_ABORT(SCIPaddCons(b, cons));
   SCIP_CALL_ABORT(SCIPreleaseCons(b, &cons));
   SCIP_CALL_ABORT(SCIPcreateConsBasicLinear(b, &cons, "band", 1, &x, &one, 1.0000005, SCIPinfinity(b)));
   SCIP_CALL_ABORT(SCIPaddCons(b, cons));
   SCIP_CALL_ABORT(SCIPreleaseCons(b, &cons));
   SCIP_SOL *sol = nullptr;
   SCIP_CALL_ABORT(SCIPcreateOrigSol(b, &sol, nullptr));
   SCIP_CALL_ABORT(SCIPsetSolVal(b, sol, x, 1));
   SCIP_CALL_ABORT(SCIPsetSolVal(b, sol, z, 0));
   SCIP_Bool feasible = FALSE;
   SCIP_CALL_ABORT(SCIPcheckSolOrig(b, sol, &feasible, FALSE, TRUE));
   require(feasible, "SCIP no longer accepts the near-tolerance fixture");
   SCIP_CALL_ABORT(SCIPfreeSol(b, &sol));
   SCIP_CALL_ABORT(SCIPtransformProb(b));
   SCIP_Bool applicable = FALSE;
   SCIP_CALL_ABORT(SCIPdualGapScan(b, &applicable));
   require(applicable, "production gate missed the quadratic fixture");
   SCIP_CALL_ABORT(SCIPsetRealParam(b, "limits/time", 5));
   SCIP_CALL_ABORT(SCIPsolve(b));
   require(SCIPgetDualbound(b) <= 1e-6, "band-only point was excluded by a certificate");
   SCIP_CALL_ABORT(SCIPreleaseExpr(b, &row));
   SCIP_CALL_ABORT(SCIPreleaseExpr(b, &square));
   SCIP_CALL_ABORT(SCIPreleaseExpr(b, &shift));
   SCIP_CALL_ABORT(SCIPreleaseExpr(b, &vx));
   SCIP_CALL_ABORT(SCIPreleaseExpr(b, &vz));
   SCIP_CALL_ABORT(SCIPreleaseVar(b, &x));
   SCIP_CALL_ABORT(SCIPreleaseVar(b, &z));
   SCIP_CALL_ABORT(SCIPfree(&b));
   std::cout << "[dualgap-test] root completion\n";
   SCIP_CALL_ABORT(SCIPcreate(&b));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(b));
   SCIP_CALL_ABORT(SCIPsetBoolParam(b, "constraints/dualgap/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPsetIntParam(b, "presolving/maxrounds", 0));
   SCIP_CALL_ABORT(SCIPsetHeuristics(b, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL_ABORT(SCIPsetIntParam(b, "separating/maxroundsroot", 0));
   SCIP_CALL_ABORT(SCIPsetLongintParam(b, "limits/nodes", 5));
   SCIP_CALL_ABORT(SCIPsetRealParam(b, "limits/time", 5));
   SCIP_CALL_ABORT(SCIPreadProb(b, DUALGAP_DATA_DIR "/root.cip", nullptr));
   SCIP_CALL_ABORT(SCIPsolve(b));
   SCIP_VAR *fixed = nullptr;
   SCIP_CALL_ABORT(SCIPgetTransformedVar(b, SCIPfindVar(b, "x"), &fixed));
   require(SCIPvarGetLbGlobal(fixed) == 1 && SCIPvarGetUbGlobal(fixed) == 1,
           "global single-tuple reduction missing");
   require(SCIPgetStatus(b) == SCIP_STATUS_OPTIMAL, "root repropagation did not finish");
   SCIP_CALL_ABORT(SCIPfree(&b));
   SCIP_CALL_ABORT(SCIPcreate(&b));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(b));
   SCIP_CALL_ABORT(SCIPsetBoolParam(b, "constraints/dualgap/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPreadProb(b, DUALGAP_DATA_DIR "/root.cip", nullptr));
   SCIP_PRICER *pricer = nullptr;
   SCIP_CALL_ABORT(SCIPincludePricerBasic(b, &pricer, "refusal-test", "pricing refusal", 123457, FALSE,
                                          noPricing, nullptr, nullptr));
   SCIP_CALL_ABORT(SCIPactivatePricer(b, pricer));
   SCIP_CALL_ABORT(SCIPtransformProb(b));
   applicable = TRUE;
   SCIP_CALL_ABORT(SCIPdualGapScan(b, &applicable));
   require(!applicable, "active pricing must refuse source certification");
   SCIP_CALL_ABORT(SCIPfree(&b));
}
