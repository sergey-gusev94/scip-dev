/** Add certified integer-square epigraph rows; retain native nonlinear
 * enforcement. */
#include "presol_pedigreelift.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_pow.h"
#include "scip/expr_product.h"
#include "scip/expr_sum.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "scip/pedigreelift.hpp"
#include "scip/solution_adoption.h"
#include <algorithm>
#include <cstring>
#include <string>
using namespace pedigreelift;
struct PedigreeData {
  SCIP_Bool enabled = TRUE;
  bool done = false;
  bool applied = false;
  SCIP_Real feastol = 0.0;
};
static SCIP_Bool pedigreeAdoption(SCIP *scip, SCIP_SOL *sol, void *ptr) {
  // Only the original quadratic row's tolerance enters the certificate.
  return SCIPadoptionAcceptedByOriginal(
      scip, sol, static_cast<PedigreeData *>(ptr)->feastol, TRUE);
}
static SCIP_DECL_PRESOLEXIT(exitPedigree) {
  SCIPremoveAdoptionCheck(scip, pedigreeAdoption, SCIPpresolGetData(presol));
  return SCIP_OKAY;
}
static SCIP_DECL_PRESOLFREE(freePedigree) {
  delete reinterpret_cast<PedigreeData *>(SCIPpresolGetData(presol));
  return SCIP_OKAY;
}
static SCIP_DECL_PRESOLINIT(initPedigree) {
  auto data = reinterpret_cast<PedigreeData *>(SCIPpresolGetData(presol));
  data->done = data->applied = false;
  return SCIP_OKAY;
}
static SCIP_DECL_PRESOLEXEC(execPedigree) {
  *result = SCIP_DIDNOTRUN;
  return SCIP_OKAY;
}
/* Deliberately narrow flat-quadratic capture. No simplifying binary squares.
 * Every sum/product operation contributes to the forward evaluator error bound.
 */
static void capture(SCIP *scip, SCIP_EXPR *root, std::vector<SCIP_VAR *> &vars,
                    std::map<Pair, Q> &poly, const Q &radius, Q &beta,
                    Budget &budget) {
  if (!SCIPisExprSum(scip, root) || SCIPgetConstantExprSum(root) != 0)
    throw Refuse();
  int nt = SCIPexprGetNChildren(root);
  budget.terms += nt;
  if (budget.terms > 100000)
    throw Refuse();
  std::map<SCIP_VAR *, int> ids;
  std::map<std::pair<SCIP_VAR *, SCIP_VAR *>, Q> terms;
  long visits = 1;
  Q magnitude = 0;
  for (int k = 0; k < nt; ++k) {
    budget.charge();
    SCIP_EXPR *term = SCIPexprGetChildren(root)[k];
    Q c = rational(SCIPgetCoefsExprSum(root)[k]);
    if (c == 0)
      continue;
    std::vector<SCIP_VAR *> factors;
    std::vector<SCIP_EXPR *> todo{term};
    while (!todo.empty()) {
      budget.charge();
      ++visits;
      if (++budget.capturevisits > 1000000)
        throw Refuse();
      auto e = todo.back();
      todo.pop_back();
      if (SCIPisExprVar(scip, e))
        factors.push_back(SCIPgetVarExprVar(e));
      else if (SCIPisExprSum(scip, e) && SCIPexprGetNChildren(e) == 1 &&
               SCIPgetConstantExprSum(e) == 0 &&
               SCIPisExprVar(scip, SCIPexprGetChildren(e)[0])) {
        c = checked(c * rational(SCIPgetCoefsExprSum(e)[0]));
        todo.push_back(SCIPexprGetChildren(e)[0]);
      } else if (SCIPisExprValue(scip, e))
        c = checked(c * rational(SCIPgetValueExprValue(e)));
      else if (SCIPisExprProduct(scip, e)) {
        if (SCIPexprGetNChildren(e) < 1 || SCIPexprGetNChildren(e) > 2)
          throw Refuse();
        for (int j = 0; j < SCIPexprGetNChildren(e); ++j) {
          auto child = SCIPexprGetChildren(e)[j];
          if (SCIPisExprVar(scip, child) || SCIPisExprValue(scip, child))
            continue;
          if (SCIPisExprSum(scip, child) && SCIPexprGetNChildren(child) == 1 &&
              SCIPgetConstantExprSum(child) == 0 &&
              SCIPisExprVar(scip, SCIPexprGetChildren(child)[0]))
            continue;
          if (!SCIPisExprProduct(scip, child) ||
              SCIPexprGetNChildren(child) > 2)
            throw Refuse();
          for (int k = 0; k < SCIPexprGetNChildren(child); ++k)
            if (!SCIPisExprVar(scip, SCIPexprGetChildren(child)[k]) &&
                !SCIPisExprValue(scip, SCIPexprGetChildren(child)[k]))
              throw Refuse();
        }
        c = checked(c * rational(SCIPgetCoefExprProduct(e)));
        for (int j = 0; j < SCIPexprGetNChildren(e); ++j)
          todo.push_back(SCIPexprGetChildren(e)[j]);
      } else if (SCIPisExprPower(scip, e) && SCIPgetExponentExprPow(e) == 2 &&
                 SCIPisExprVar(scip, SCIPexprGetChildren(e)[0])) {
        auto v = SCIPgetVarExprVar(SCIPexprGetChildren(e)[0]);
        factors.push_back(v);
        factors.push_back(v);
      } else
        throw Refuse();
      if (factors.size() + todo.size() > 4)
        throw Refuse();
    }
    if (c == 0)
      continue;
    if (factors.size() != 2)
      throw Refuse();
    auto p = std::minmax(factors[0], factors[1]);
    terms[p] = checked(terms[p] + c);
    for (auto v : factors)
      ids.emplace(v, 0);
    magnitude += abs(c);
  }
  for (auto &p : ids)
    vars.push_back(p.first);
  std::sort(vars.begin(), vars.end(), [](SCIP_VAR *a, SCIP_VAR *b) {
    return SCIPvarGetIndex(a) < SCIPvarGetIndex(b);
  });
  for (size_t i = 0; i < vars.size(); ++i)
    ids[vars[i]] = (int)i;
  for (auto &t : terms)
    if (t.second != 0)
      poly[pair(ids[t.first.first], ids[t.first.second])] = t.second;
  /* All leaves are bounded by 1+radius. At most 4*visits rounded operations
   * on paths through flat terms; gamma times absolute term sum bounds all
   * error. The additive term covers gradual underflow in each operation. */
  Q u(1, Int(1) << 52);
  Q g = checked(Q(16 * visits) * u);
  beta =
      checked(g * magnitude * (1 + radius) * (1 + radius) +
              Q(4 * visits, Int(1) << 100));
}
static SCIP_RETCODE addLift(SCIP *scip, const Lift &lift,
                            std::vector<SCIP_VAR *> vars) {
  for (size_t i = 0; i < lift.lo.size(); ++i) {
    SCIP_VAR *v = nullptr;
    SCIP_CALL(SCIPcreateVarBasic(scip, &v, ((lift.counts.count((int)vars.size()) ? "pedigree_count_" : "pedigree_epigraph_") + std::to_string(i)).c_str(), lift.lo[i],
                                 lift.hi[i], 0, SCIP_VARTYPE_CONTINUOUS));
    SCIP_CALL(SCIPaddVar(scip, v));
    if (lift.counts.count((int)vars.size())) {
      // Keep dense child sums out of the facet rows after presolve as well.
      SCIP_CALL(SCIPmarkDoNotAggrVar(scip, v));
      SCIP_CALL(SCIPmarkDoNotMultaggrVar(scip, v));
    }
    vars.push_back(v);
    SCIP_CALL(SCIPreleaseVar(scip, &v));
  }
  for (size_t i = 0; i < lift.rows.size(); ++i) {
    auto &row = lift.rows[i];
    int largest = 1;
    for (auto a : row.a)
      largest = std::max(largest, std::abs(a.second));
    int ex;
    std::frexp((double)largest, &ex);
    double scale = std::ldexp(1., -ex);
    std::vector<SCIP_VAR *> vs;
    std::vector<double> co;
    for (auto a : row.a) {
      vs.push_back(vars[a.first]);
      co.push_back(a.second * scale);
    }
    Q side =
        (i + 1 == lift.rows.size() ? lift.side : Q(row.side)) * rational(scale);
    SCIP_CONS *c = nullptr;
    SCIP_CALL(SCIPcreateConsBasicLinear(scip, &c, ("pedigree_lift_" + std::to_string(i)).c_str(),
                                        (int)vs.size(), vs.data(), co.data(),
                                        row.equality ? -upper(-side) : -SCIPinfinity(scip),
                                        upper(side)));
    SCIP_CALL(SCIPaddCons(scip, c));
    SCIP_CALL(SCIPreleaseCons(scip, &c));
  }
  return SCIP_OKAY;
}
static SCIP_DECL_PRESOLINITPRE(initprePedigree) {
  auto data = reinterpret_cast<PedigreeData *>(SCIPpresolGetData(presol));
  if (!data->enabled || data->done)
    return SCIP_OKAY;
  data->done = true;
  auto start = std::chrono::steady_clock::now();
  bool acted = false;
  if (SCIPgetSubscipDepth(scip) == 0 && SCIPgetNRuns(scip) <= 1 &&
      !SCIPisExact(scip) && !SCIPisReoptEnabled(scip)) {
    SCIP_Real limit;
    SCIP_CALL(SCIPgetRealParam(scip, "limits/time", &limit));
    Budget budget(limit - SCIPgetSolvingTime(scip));
    data->feastol = SCIPfeastol(scip);
    // Cover rounding in the original integrality and violation comparisons.
    Q radius = rational(data->feastol) + Q(1, Int(1) << 50);
    SCIP_CONS **original = SCIPgetOrigConss(scip);
    for (int i = 0; i < SCIPgetNOrigConss(scip); ++i) {
      auto c = original[i];
      if (strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(c)), "nonlinear") ||
          !SCIPconsIsChecked(c) || !SCIPconsIsEnforced(c) ||
          SCIPconsIsModifiable(c) || SCIPconsIsLocal(c) ||
          SCIPisInfinity(scip, std::abs(SCIPgetRhsNonlinear(c))))
        continue;
      try {
        std::vector<SCIP_VAR *> vars;
        std::map<Pair, Q> poly;
        Q beta;
        capture(scip, SCIPgetExprNonlinear(c), vars, poly, radius, beta, budget);
        std::vector<bool> selected;
        for (auto v : vars) {
          if (SCIPvarGetStatus(v) != SCIP_VARSTATUS_ORIGINAL)
            throw Refuse();
          double lo = SCIPvarGetLbOriginal(v), hi = SCIPvarGetUbOriginal(v);
          bool binary = SCIPvarGetType(v) != SCIP_VARTYPE_CONTINUOUS &&
                        lo == 0 && hi == 1;
          if (!binary && !(lo == 0 && hi == 0))
            throw Refuse();
          selected.push_back(binary);
        }
        Lift lift = certify(poly, selected, rational(SCIPgetRhsNonlinear(c)),
                            radius, radius, beta, budget);
        SCIP_CALL(SCIPgetTransformedVars(scip, (int)vars.size(), vars.data(),
                                         vars.data()));
        // Solutions can already be stored, for example from user starts.
        bool compatible = SCIPadoptionPremisesHold(scip, data->feastol, TRUE);
        for (int j = 0; compatible && j < SCIPgetNSols(scip); ++j)
          compatible = pedigreeAdoption(scip, SCIPgetSols(scip)[j], data);
        if (!compatible || !SCIPaddAdoptionCheck(scip, pedigreeAdoption, data))
          break;
        SCIP_CALL(addLift(scip, lift, vars));
        acted = data->applied = true;
        break; /* One lift per problem; the output ceiling is global. */
      } catch (const Refuse &) {
      } catch (const std::out_of_range &) {
      }
    }
  }
  double seconds =
      std::chrono::duration<double>(std::chrono::steady_clock::now() - start)
          .count();
  SCIPinfoMessage(
      scip, nullptr,
      "[feature] name=pedigreelift applicable=%d acted=%d seconds=%.9f\n",
      acted, acted, seconds);
  return SCIP_OKAY;
}
SCIP_RETCODE SCIPincludePresolPedigreelift(SCIP *scip) {
  auto data = new PedigreeData;
  SCIP_PRESOL *p = nullptr;
  SCIP_CALL(SCIPincludePresolBasic(
      scip, &p, "pedigreelift", "certified two-generation square lifting",
      10000001, 0, SCIP_PRESOLTIMING_FAST, execPedigree,
      reinterpret_cast<SCIP_PRESOLDATA *>(data)));
  SCIP_CALL(SCIPsetPresolFree(scip, p, freePedigree));
  SCIP_CALL(SCIPsetPresolInit(scip, p, initPedigree));
  SCIP_CALL(SCIPsetPresolExit(scip, p, exitPedigree));
  SCIP_CALL(SCIPsetPresolInitpre(scip, p, initprePedigree));
  SCIP_CALL(SCIPaddBoolParam(
      scip, "presolving/pedigreelift/enabled",
      "add certified square lifts while retaining original enforcement",
      &data->enabled, FALSE, TRUE, nullptr, nullptr));
  return SCIP_OKAY;
}

SCIP_Bool SCIPpedigreeliftIsActive(SCIP* scip) {
  auto p=SCIPfindPresol(scip,"pedigreelift");
  return p && reinterpret_cast<PedigreeData*>(SCIPpresolGetData(p))->applied;
}
