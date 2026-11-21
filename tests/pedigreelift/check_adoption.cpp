#include "scip/cons_and.h"
#include "scip/cons_nonlinear.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/solution_adoption.h"
#include <string>

#undef NDEBUG
#include <cassert>

static SCIP_RETCODE run(SCIP_Bool enabled) {
  SCIP *scip = nullptr;
  SCIP_CALL(SCIPcreate(&scip));
  SCIP_CALL(SCIPincludeDefaultPlugins(scip));
  SCIP_CALL(SCIPcreateProbBasic(scip, "pedigree adoption"));
  SCIP_CALL(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
  SCIP_CALL(SCIPsetIntParam(scip, "misc/usesymmetry", 0));
  SCIP_CALL(SCIPsetBoolParam(scip, "misc/allowstrongdualreds", FALSE));
  SCIP_CALL(SCIPsetBoolParam(scip, "misc/allowweakdualreds", FALSE));
  // Retain the nonlinear handler's linear and AND constraints for checking.
  SCIP_CALL(SCIPsetIntParam(scip, "presolving/maxrounds", 1));
  SCIP_CALL(SCIPsetIntParam(scip, "constraints/linear/maxprerounds", 0));
  SCIP_CALL(SCIPsetIntParam(scip, "constraints/and/maxprerounds", 0));
  SCIP_CALL(SCIPsetBoolParam(scip, "presolving/pedigreelift/enabled", enabled));

  constexpr int n = 6; // two founders and four full siblings
  SCIP_VAR *vars[n];
  std::string body;
  for (int i = 0; i < n; ++i) {
    std::string name = "x" + std::to_string(i);
    SCIP_CALL(SCIPcreateVarBasic(scip, &vars[i], name.c_str(), 0, 1, -1,
                                SCIP_VARTYPE_BINARY));
    SCIP_CALL(SCIPaddVar(scip, vars[i]));
    body += (i ? " + " : "") + ("<" + name + ">^2");
    for (int j = 2; j < n; ++j)
      if (j > i)
        body += " + <" + name + ">*<x" + std::to_string(j) + ">";
  }
  SCIP_Real f = SCIPfeastol(scip);
  SCIP_EXPR *expr = nullptr;
  SCIP_CALL(SCIPparseExpr(scip, &expr, body.c_str(), nullptr, nullptr, nullptr));
  SCIP_CONS *cons = nullptr;
  SCIP_CALL(SCIPcreateConsBasicNonlinear(scip, &cons, "relationship", expr,
                                        -SCIPinfinity(scip), 20 - 44 * f));
  SCIP_CALL(SCIPaddCons(scip, cons));
  SCIP_CALL(SCIPreleaseCons(scip, &cons));
  SCIP_CALL(SCIPreleaseExpr(scip, &expr));
  SCIP_CALL(SCIPpresolve(scip));
  assert(SCIPgetStage(scip) == SCIP_STAGE_PRESOLVED);

  SCIP_SOL *sol = nullptr;
  SCIP_CALL(SCIPcreateSol(scip, &sol, nullptr));
  SCIP_Bool feasible = FALSE;
  SCIP_CALL(SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
  assert(feasible); // all zeros extend to the generated rows
  SCIP_Bool stored = FALSE;
  SCIP_CALL(SCIPaddSol(scip, sol, &stored));
  assert(stored);

  // Each resultant can undershoot 1 by almost 3f. The original quadratic
  // activity exceeds the side by 4.4f, but the presolved activity is below it.
  for (auto var : vars) {
    SCIP_VAR *transvar = nullptr;
    SCIP_CALL(SCIPgetTransformedVar(scip, var, &transvar));
    SCIP_CALL(SCIPsetSolVal(scip, sol, transvar, 1 - 0.99 * f));
  }
  SCIP_CONSHDLR *andhdlr = SCIPfindConshdlr(scip, "and");
  assert(SCIPconshdlrGetNConss(andhdlr) == 14);
  for (int i = 0; i < 14; ++i) {
    SCIP_CONS *link = SCIPconshdlrGetConss(andhdlr)[i];
    SCIP_CALL(SCIPsetSolVal(scip, sol, SCIPgetResultantAnd(scip, link),
                           1 - 2.97 * f));
  }
  SCIP_CALL(SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE));
  assert(!feasible);
  if (!enabled) {
    SCIP_CALL(SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
    assert(feasible);
  }
  // SCIPaddSol skips ordinary feasibility checks. Adoption must still run.
  SCIP_CALL(SCIPaddSol(scip, sol, &stored));
  assert(stored == !enabled);
  assert(SCIPgetNAdoptionChecks(scip) == (enabled ? 1 : 0));
  SCIP_CALL(SCIPfreeSol(scip, &sol));
  SCIP_CALL(SCIPfreeTransform(scip));
  assert(SCIPgetNAdoptionChecks(scip) == 0);
  for (auto &var : vars)
    SCIP_CALL(SCIPreleaseVar(scip, &var));
  SCIP_CALL(SCIPfree(&scip));
  return SCIP_OKAY;
}

int main() {
  return run(FALSE) == SCIP_OKAY && run(TRUE) == SCIP_OKAY ? 0 : 1;
}
