#include "scip/cons_and.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_pow.h"
#include "scip/expr_product.h"
#include "scip/expr_sum.h"
#include "scip/expr_var.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/solution_adoption.h"
#include <algorithm>
#include <string>

#undef NDEBUG
#include <cassert>

constexpr int n = 6; // two founders and four full siblings

static SCIP_RETCODE createProblem(SCIP *scip, SCIP_VAR *(&vars)[n],
                                  SCIP_Bool enabled, bool negate,
                                  SCIP_Bool reopt) {
  SCIP_CALL(SCIPincludeDefaultPlugins(scip));
  SCIP_CALL(SCIPsetBoolParam(scip, "reoptimization/enable", reopt));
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

  SCIP_EXPR *leaves[n];
  for (int i = 0; i < n; ++i) {
    std::string name = "x" + std::to_string(i);
    SCIP_CALL(SCIPcreateVarBasic(scip, &vars[i], name.c_str(), 0, 1, -1,
                                SCIP_VARTYPE_BINARY));
    SCIP_CALL(SCIPaddVar(scip, vars[i]));
    SCIP_VAR *leaf = vars[i];
    if (negate && i == 0)
      SCIP_CALL(SCIPgetNegatedVar(scip, vars[i], &leaf));
    SCIP_CALL(SCIPcreateExprVar(scip, &leaves[i], leaf, nullptr, nullptr));
  }
  SCIP_EXPR *expr = nullptr;
  SCIP_CALL(SCIPcreateExprSum(scip, &expr, 0, nullptr, nullptr, 0, nullptr, nullptr));
  for (int i = 0; i < n; ++i) {
    SCIP_EXPR *term = nullptr;
    SCIP_CALL(SCIPcreateExprPow(scip, &term, leaves[i], 2, nullptr, nullptr));
    SCIP_CALL(SCIPappendExprSumExpr(scip, expr, term, 1));
    SCIP_CALL(SCIPreleaseExpr(scip, &term));
    for (int j = std::max(i + 1, 2); j < n; ++j) {
      SCIP_EXPR *factors[] = {leaves[i], leaves[j]};
      SCIP_CALL(SCIPcreateExprProduct(scip, &term, 2, factors, 1, nullptr, nullptr));
      SCIP_CALL(SCIPappendExprSumExpr(scip, expr, term, 1));
      SCIP_CALL(SCIPreleaseExpr(scip, &term));
    }
  }
  for (auto &leaf : leaves)
    SCIP_CALL(SCIPreleaseExpr(scip, &leaf));
  SCIP_CONS *cons = nullptr;
  SCIP_CALL(SCIPcreateConsBasicNonlinear(
      scip, &cons, "relationship", expr, -SCIPinfinity(scip),
      20 - 44 * SCIPfeastol(scip)));
  SCIP_CALL(SCIPaddCons(scip, cons));
  SCIP_CALL(SCIPreleaseCons(scip, &cons));
  SCIP_CALL(SCIPreleaseExpr(scip, &expr));
  return SCIP_OKAY;
}

static SCIP_RETCODE run(SCIP_Bool enabled) {
  SCIP *scip = nullptr;
  SCIP_VAR *vars[n];
  SCIP_CALL(SCIPcreate(&scip));
  SCIP_CALL(createProblem(scip, vars, enabled, false, FALSE));
  SCIP_Real f = SCIPfeastol(scip);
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
  } else {
    SCIP_CALL(SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
    assert(!feasible);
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

enum class Refusal { NegatedLeaf, Reoptimization, StoredSolution };

static SCIP_RETCODE runRefusal(Refusal reason) {
  SCIP *scip = nullptr;
  SCIP_VAR *vars[n];
  SCIP_CALL(SCIPcreate(&scip));
  SCIP_CALL(createProblem(scip, vars, TRUE, reason == Refusal::NegatedLeaf,
                          reason == Refusal::Reoptimization));
  if (reason == Refusal::StoredSolution) {
    SCIP_CALL(SCIPtransformProb(scip));
    SCIP_SOL *sol = nullptr;
    SCIP_CALL(SCIPcreateSol(scip, &sol, nullptr));
    for (auto var : vars) {
      SCIP_VAR *transvar = nullptr;
      SCIP_CALL(SCIPgetTransformedVar(scip, var, &transvar));
      SCIP_CALL(SCIPsetSolVal(scip, sol, transvar, 1));
    }
    SCIP_Bool feasible = TRUE;
    SCIP_CALL(SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE));
    assert(!feasible);
    SCIP_Bool stored = FALSE;
    SCIP_CALL(SCIPaddSol(scip, sol, &stored));
    assert(stored && SCIPgetNSols(scip) == 1);
    SCIP_CALL(SCIPfreeSol(scip, &sol));
  }
  SCIP_CALL(SCIPpresolve(scip));
  assert(SCIPgetNAdoptionChecks(scip) == 0);
  assert(SCIPfindCons(scip, "pedigree_lift_0") == nullptr);
  for (auto &var : vars)
    SCIP_CALL(SCIPreleaseVar(scip, &var));
  SCIP_CALL(SCIPfree(&scip));
  return SCIP_OKAY;
}

int main() {
  return run(FALSE) == SCIP_OKAY && run(TRUE) == SCIP_OKAY &&
                 runRefusal(Refusal::NegatedLeaf) == SCIP_OKAY &&
                 runRefusal(Refusal::Reoptimization) == SCIP_OKAY &&
                 runRefusal(Refusal::StoredSolution) == SCIP_OKAY
             ? 0
             : 1;
}
