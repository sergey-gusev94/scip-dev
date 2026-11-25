/** Paid, add-only deep-pedigree rows. Original enforcement is retained. */
#include "presol_pedigreedeep.h"
#include "lpi/lpi.h"
#include "pedigreedeep_native.hpp"
#include "presol_pedigreelift.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_pow.h"
#include "scip/expr_product.h"
#include "scip/expr_sum.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "scip/struct_cons.h"
#include "scip/struct_presol.h"
#include "scip/struct_prop.h"
#include "scip/fp_environment.hpp"
#include <memory>
namespace pd = pedigreedeep;
// After this insertion no ordinary presolve round remains. Inspect callback
// presence, so unrelated plugins with no cleanup callback need no name entry.
static void checkLifecycle(SCIP *scip, pd::Budget &budget) {
  if (SCIPgetNPresols(scip) > 1024 || SCIPgetNProps(scip) > 1024 ||
      SCIPgetNConshdlrs(scip) > 1024)
    throw pd::Refuse("deep cleanup inventory ceiling");
  auto known = [](const char *name, std::initializer_list<const char *> names) {
    for (const char *candidate : names)
      if (!std::strcmp(name, candidate))
        return true;
    return false;
  };
  for (int i = 0; i < SCIPgetNPresols(scip); ++i) {
    budget.charge();
    auto p = SCIPgetPresols(scip)[i];
    // gateextraction is empty; partitionpatterns only prints its marker.
    if (p->presolexitpre && !known(SCIPpresolGetName(p),
                                  {"gateextraction", "partitionpatterns", "pedigreedeep"}))
      throw pd::Refuse("unproved later presolver cleanup");
  }
  for (int i = 0; i < SCIPgetNProps(scip); ++i) {
    budget.charge();
    auto p = SCIPgetProps(scip)[i];
    // probing frees its sorted-variable cache; genvbounds rewrites only its
    // private bound store. symmetry adds restrictions (allowchgbds=FALSE).
    // None rescales, removes or relaxes the checked certificate premises.
    if (p->propexitpre && !known(SCIPpropGetName(p),
                               {"genvbounds", "probing", "symmetry"}))
      throw pd::Refuse("unproved later propagator cleanup");
  }
  for (int i = 0; i < SCIPgetNConshdlrs(scip); ++i) {
    budget.charge();
    auto h = SCIPgetConshdlrs(scip)[i];
    // Basic callbacks resolve existing aliases or release state. Nonlinear's
    // EXITPRESOLVE canonicalization cannot reform binary products and none of
    // its rows is a certificate premise. Other native cleanup is admitted
    // only with no constraints to process. Pending linear upgrades are excluded.
    if (h->consexitpre && !known(SCIPconshdlrGetName(h),
          {"linear", "exactlinear", "setppc", "and", "logicor", "knapsack",
           "bounddisjunction", "xor", "cumulative", "orbisack", "orbitope_full",
           "orbitope_pp", "symresack", "nonlinear"}))
      throw pd::Refuse("unproved later constraint-handler cleanup");
    if (h->consexitpre && SCIPconshdlrGetNConss(h) > 0 &&
        !known(SCIPconshdlrGetName(h),
               {"linear", "setppc", "and", "logicor", "knapsack", "nonlinear"}))
      throw pd::Refuse("unsupported active cleanup constraints");
  }
}
struct DeepData {
  SCIP_Bool enabled = TRUE;
  bool copied = false;
  bool done = false, captured = false, applied = false, restartsChanged = false;
  int previousRestarts = 0, previousFrequency = -1, rounds = 0, cuts = 0;
  bool frequencyChanged = false;
  SCIP_SEPA *separator = nullptr;
  pd::Form form;
  std::vector<SCIP_VAR *> lifted;
  pd::Source source;
  pd::Factor factor;
  pd::Q radius;
  std::vector<SCIP_VAR *> variables;
  std::vector<double> objective;
  std::string sourceName;
  double seconds = 0;
  pd::Budget budget;
};
static void checkBudgetBox(const pd::Source &source, const pd::Factor &factor,
                           const pd::Form &form, const pd::Q &radius,
                           const pd::Q &gamma, pd::Budget &budget) {
  pd::Q maximum = 0;
  for (int k = 0; k < factor.n; ++k) {
    budget.charge();
    if (form.w[k] >= 0)
      maximum = pd::checked(maximum +
          pd::rational(form.ub[form.w[k] - source.n]));
    else if (factor.unit[k] >= 0)
      maximum = pd::checked(maximum + factor.diagonal[k] * (1 + radius));
  }
  // The staged epigraph upper bounds are already rounded outward. Unit
  // selectors use the containing native box [-radius, 1+radius]. Sum exactly,
  // then round upward once more: only a redundant paid budget may refuse.
  if (pd::dyadicUpper(maximum) <=
      pd::checked(source.side + factor.epsilon + gamma + factor.delta))
    throw pd::Refuse("deep paid budget redundant over box");
}
struct CapturedTerm {
  SCIP_VAR *a;
  SCIP_VAR *b;
  double coefficient;
};
static pd::Q nativeRadius(double factor, double feastol) {
  if (!std::isfinite(factor) || factor < 0)
    throw pd::Refuse("unsupported LP feasibility policy");
  return pd::rational(feastol) * std::max(pd::Q(1), pd::rational(factor)) +
         pd::Q(128, pd::Int(1) << 52);
}
static pd::Q nativeRadius(SCIP *scip) {
  // SCIPgetLPFeastol is a solving-stage API. During presolve use the
  // configured reset policy; relaxfeastol can only tighten this value.
  double factor;
  SCIP_CALL_ABORT(SCIPgetRealParam(scip, "numerics/lpfeastolfactor", &factor));
  return nativeRadius(factor, SCIPfeastol(scip));
}
static double multiply(double a, double b) {
  if (a == 1)
    return b;
  if (b == 1)
    return a;
  double c = a * b;
  if (!std::isfinite(c) || pd::rational(c) != pd::rational(a) * pd::rational(b))
    throw pd::Refuse("combined source coefficient");
  return c;
}
static void capture(SCIP *scip, SCIP_CONS *cons, DeepData &data) {
  auto root = SCIPgetExprNonlinear(cons);
  if (!SCIPisExprSum(scip, root))
    throw pd::Refuse("flat quadratic source required");
  pd::Source source;
  std::vector<CapturedTerm> terms;
  std::unordered_map<SCIP_VAR *, int> ids;
  int nt = SCIPexprGetNChildren(root);
  if (nt > 1000000)
    throw pd::Refuse("deep captured-term ceiling");
  data.budget.charge(nt);
  terms.reserve(nt);
  for (int k = 0; k < nt; ++k) {
    data.budget.visit();
    double c = SCIPgetCoefsExprSum(root)[k];
    if (c == 0)
      continue;
    std::vector<SCIP_EXPR *> stack{SCIPexprGetChildren(root)[k]};
    std::vector<SCIP_VAR *> factors;
    while (!stack.empty()) {
      data.budget.visit();
      auto expr = stack.back();
      stack.pop_back();
      if (SCIPisExprVar(scip, expr))
        factors.push_back(SCIPgetVarExprVar(expr));
      else if (SCIPisExprValue(scip, expr))
        c = multiply(c, SCIPgetValueExprValue(expr));
      else if (SCIPisExprSum(scip, expr) && SCIPexprGetNChildren(expr) == 1 &&
               SCIPgetConstantExprSum(expr) == 0) {
        c = multiply(c, SCIPgetCoefsExprSum(expr)[0]);
        stack.push_back(SCIPexprGetChildren(expr)[0]);
      } else if (SCIPisExprProduct(scip, expr) &&
                 SCIPexprGetNChildren(expr) <= 2) {
        c = multiply(c, SCIPgetCoefExprProduct(expr));
        for (int j = 0; j < SCIPexprGetNChildren(expr); ++j)
          stack.push_back(SCIPexprGetChildren(expr)[j]);
      } else if (SCIPisExprPower(scip, expr) &&
                 SCIPgetExponentExprPow(expr) == 2 &&
                 SCIPisExprVar(scip, SCIPexprGetChildren(expr)[0])) {
        auto v = SCIPgetVarExprVar(SCIPexprGetChildren(expr)[0]);
        factors.push_back(v);
        factors.push_back(v);
      } else
        throw pd::Refuse("unsupported source expression");
      if (stack.size() > 8 || factors.size() > 2)
        throw pd::Refuse("source degree");
    }
    if (c == 0)
      continue;
    if (factors.size() != 2 || !std::isfinite(c) || c < std::ldexp(1., -80) ||
        c > std::ldexp(1., 40))
      throw pd::Refuse("source coefficient/domain range");
    if (++data.budget.terms > 1000000)
      throw pd::Refuse("deep captured-term ceiling");
    for (auto v : factors) {
      if (!v)
        throw pd::Refuse("missing source column");
      ids.emplace(v, 0);
    }
    terms.push_back({factors[0], factors[1], c});
  }
  data.budget.charge(ids.size() *
      (2 + static_cast<int>(std::ceil(std::log2(ids.size() + 1.)))));
  std::vector<SCIP_VAR *> vars;
  for (auto x : ids)
    vars.push_back(x.first);
  std::sort(vars.begin(), vars.end(), [](SCIP_VAR *a, SCIP_VAR *b) {
    return SCIPvarGetIndex(a) < SCIPvarGetIndex(b);
  });
  source.n = static_cast<int>(vars.size());
  if (static_cast<std::size_t>(source.n) * source.n * 24 + terms.size() * sizeof(CapturedTerm) >
      pd::maxbytes)
    throw pd::Refuse("deep staged-storage ceiling");
  for (int i = 0; i < source.n; ++i) {
    ids[vars[i]] = i;
    double lo = SCIPvarGetLbGlobal(vars[i]), hi = SCIPvarGetUbGlobal(vars[i]);
    bool binary = (SCIPvarGetType(vars[i]) == SCIP_VARTYPE_BINARY ||
                   SCIPvarGetType(vars[i]) == SCIP_VARTYPE_INTEGER) &&
                  lo == 0 && hi == 1;
    if (!binary && !(lo == 0 && hi == 0))
      throw pd::Refuse("binary or fixed-zero source required");
    source.selected.push_back(binary);
  }
  data.budget.charge(static_cast<std::uint64_t>(source.n) * source.n);
  source.a.assign(static_cast<std::size_t>(source.n) * source.n, 0);
  for (auto t : terms) {
    data.budget.visit();
    int i = ids.at(t.a), j = ids.at(t.b);
    auto index = static_cast<std::size_t>(i) * source.n + j;
    if (source.a[index] != 0)
      throw pd::Refuse("repeated source monomial");
    source.a[index] = source.a[static_cast<std::size_t>(j) * source.n + i] =
        t.coefficient / (i == j ? 1 : 2);
  }
  source.side = pd::checked(pd::rational(SCIPgetRhsNonlinear(cons)) -
                            pd::rational(SCIPgetConstantExprSum(root)));
  if (source.side <= 0)
    throw pd::Refuse("positive source budget required");
  pd::Q e = nativeRadius(scip);
  if (e <= 0 || e >= pd::Q(1, 100))
    throw pd::Refuse("unsupported native integrality tolerance");
  pd::Factor factor = pd::recognize(source, e, data.budget);
  data.radius = e;
  factor.weights.clear();
  factor.weights.shrink_to_fit();
  data.source = std::move(source);
  data.factor = std::move(factor);
  data.sourceName = SCIPconsGetName(cons);
  for (auto v : vars) {
    SCIP_CALL_ABORT(SCIPcaptureVar(scip, v));
    data.variables.push_back(v);
    data.objective.push_back(SCIPvarGetObj(v));
  }
  data.captured = true;
}
struct ExportRow {
  std::vector<int> indices;
  std::vector<double> values;
  double lhs, rhs;
};
static ExportRow exportRow(SCIP *scip, const pd::Row &row) {
  pd::Q largest = 1;
  std::map<int, pd::Q> combined;
  for (const auto &a : row.coefficients)
    combined[a.first] += a.second;
  for (const auto &a : combined)
    largest = std::max(largest, abs(a.second));
  int exponent;
  std::frexp(pd::upper(largest), &exponent);
  double scale = std::ldexp(1., -exponent);
  if (!std::isfinite(scale) || scale <= 0)
    throw pd::Refuse("deep row scale");
  ExportRow out;
  for (const auto &a : combined)
    if (a.second != 0) {
      pd::Q q = pd::checked(a.second * pd::rational(scale));
      double value = q.numerator().convert_to<double>() /
                     q.denominator().convert_to<double>();
      if (!std::isfinite(value) || pd::rational(value) != q ||
          SCIPisZero(scip, value) ||
          (SCIPisIntegral(scip, value) && SCIPround(scip, value) != value))
        throw pd::Refuse("deep coefficient export");
      out.indices.push_back(a.first);
      out.values.push_back(value);
    }
  out.lhs = row.lower ? pd::lower(row.lhs * pd::rational(scale))
                      : -SCIPinfinity(scip);
  out.rhs =
      row.upper ? pd::upper(row.rhs * pd::rational(scale)) : SCIPinfinity(scip);
  if (row.lower && row.upper && row.lhs == row.rhs && out.lhs != out.rhs)
    throw pd::Refuse("deep defining equality export");
  return out;
}
struct Lpi {
  SCIP_LPI *ptr = nullptr;
  ~Lpi() {
    if (ptr)
      SCIPlpiFree(&ptr);
  }
};
static SCIP_RETCODE separate(SCIP *scip, DeepData &data, pd::Form &form,
                             const std::vector<pd::Row> &affine) {
  int copiednonzeros = 0;
  for (const auto &r : affine)
    copiednonzeros += static_cast<int>(r.coefficients.size());
  if (affine.size() + form.rows.size() > pd::maxbackendrows ||
      copiednonzeros + form.nonzeros > pd::maxnonzeros)
    throw pd::Refuse("deep mandatory backend ceiling");
  Lpi lpi;
  SCIP_CALL(SCIPlpiCreate(&lpi.ptr, SCIPgetMessagehdlr(scip), "pedigreedeep",
                          SCIP_OBJSEN_MINIMIZE));
  int n = data.source.n, columns = n + static_cast<int>(form.lb.size());
  data.budget.charge(4ULL * columns);
  std::vector<double> costs(columns, 0), lo(columns), hi(columns);
  for (int i = 0; i < n; ++i) {
    costs[i] = data.objective[i];
    lo[i] = 0;
    hi[i] = data.source.selected[i] ? 1 : 0;
  }
  for (int i = n; i < columns; ++i) {
    lo[i] = form.lb[i - n];
    hi[i] = form.ub[i - n];
  }
  SCIP_CALL(SCIPlpiAddCols(lpi.ptr, columns, costs.data(), lo.data(), hi.data(),
                           nullptr, 0, nullptr, nullptr, nullptr));
  auto add = [&](const pd::Row &r) -> SCIP_RETCODE {
    data.budget.charge(4ULL * r.coefficients.size() + 1);
    auto x = exportRow(scip, r);
    int beg = 0;
    SCIP_CALL(SCIPlpiAddRows(lpi.ptr, 1, &x.lhs, &x.rhs, nullptr,
                             static_cast<int>(x.indices.size()), &beg,
                             x.indices.data(), x.values.data()));
    return SCIP_OKAY;
  };
  for (const auto &r : affine)
    SCIP_CALL(add(r));
  for (const auto &r : form.rows)
    SCIP_CALL(add(r));
  std::vector<double> solution(columns);
  int iterations = 0;
  for (; data.rounds < 24;) {
    ++data.rounds;
    double remaining =
        std::chrono::duration<double>(data.budget.deadline -
                                      std::chrono::steady_clock::now())
            .count();
    if (remaining <= 0 || iterations >= 50000)
      break;
    SCIP_CALL(
        SCIPlpiSetIntpar(lpi.ptr, SCIP_LPPAR_LPITLIM, 50000 - iterations));
    SCIP_CALL(SCIPlpiSetRealpar(lpi.ptr, SCIP_LPPAR_LPTILIM, remaining));
    SCIP_RETCODE status = SCIPlpiSolveDual(lpi.ptr);
    if (status != SCIP_OKAY || !SCIPlpiIsOptimal(lpi.ptr))
      break;
    int used = 0;
    SCIP_CALL(SCIPlpiGetIterations(lpi.ptr, &used));
    iterations += used;
    data.budget.charge(used + columns);
    SCIP_CALL(SCIPlpiGetSol(lpi.ptr, nullptr, solution.data(), nullptr, nullptr,
                            nullptr));
    std::vector<std::tuple<double, int, int>> proposals;
    for (int k = 0; k < n; ++k)
      if (form.y[k] >= 0) {
        data.budget.charge();
        int d = data.factor.denominators[k];
        double y = solution[form.y[k]];
        if (!std::isfinite(y))
          throw pd::Refuse("nonfinite private LP proposal");
        int j = static_cast<int>(std::floor(std::max(
            0., std::min(static_cast<double>(form.cells[k] - 1), d * y))));
        double value = pd::upper(data.factor.diagonal[k]) *
                           ((2 * j + 1) * y / d -
                            static_cast<double>(j) * (j + 1) / d / d) -
                       solution[form.w[k]];
        if (value > 1e-8 && !form.retained[k].count(j))
          proposals.emplace_back(value, k, j);
      }
    if (proposals.empty())
      break;
    std::sort(proposals.rbegin(), proposals.rend());
    bool stopped = false;
    for (auto proposal : proposals) {
      if (form.rows.size() + affine.size() >= pd::maxbackendrows ||
          form.nonzeros + copiednonzeros + 2 > pd::maxnonzeros ||
          !pd::chord(form, data.factor, std::get<1>(proposal),
                     std::get<2>(proposal))) {
        stopped = true;
        break;
      }
      SCIP_CALL(add(form.rows.back()));
    }
    if (stopped)
      break;
  }
  return SCIP_OKAY;
}
static std::string uniqueName(SCIP *scip, bool variable, int &serial,
                               pd::Budget *budget = nullptr) {
  for (int attempts = 0; attempts < 1000000; ++attempts) {
    if (budget)
      budget->charge();
    std::string name = "__pedigreedeep_" + std::string(variable ? "v_" : "r_") +
                       std::to_string(serial++);
    if (variable ? SCIPfindVar(scip, name.c_str()) == nullptr
                 : SCIPfindCons(scip, name.c_str()) == nullptr)
      return name;
  }
  throw pd::Refuse("deep name-collision ceiling");
}
static pd::Row nativeRow(const pd::Row &row,
                         const pd::NativeCertificate &certificate, int n) {
  pd::Row out = row;
  out.coefficients.clear();
  std::map<int, pd::Q> combined;
  pd::Q constant = 0;
  for (const auto &a : row.coefficients) {
    if (a.first >= n)
      combined[a.first] += a.second;
    else {
      auto axis = certificate.axes[a.first];
      constant += a.second * axis.constant;
      if (axis.index >= 0)
        combined[axis.index] += a.second * axis.sign;
    }
  }
  for (const auto &a : combined)
    if (a.second != 0)
      out.coefficients.push_back(a);
  out.lhs -= constant;
  out.rhs -= constant;
  return out;
}
static SCIP_RETCODE addRows(SCIP *scip, DeepData &data, const pd::Form &form,
                            const pd::NativeCertificate &certificate) {
  // Every refusal guard and export precedes the first model/parameter change.
  std::vector<ExportRow> rows;
  for (const auto &r : form.rows) {
    data.budget.charge(8ULL * r.coefficients.size() + 1);
    rows.push_back(exportRow(scip, nativeRow(r, certificate, data.source.n)));
  }
  std::vector<std::string> names, rownames;
  int serial = 0;
  for (std::size_t i = 0; i < form.lb.size(); ++i)
    names.push_back(uniqueName(scip, true, serial, &data.budget));
  for (std::size_t i = 0; i < rows.size(); ++i)
    rownames.push_back(uniqueName(scip, false, serial, &data.budget));
  SCIP_CALL(
      SCIPgetIntParam(scip, "presolving/maxrestarts", &data.previousRestarts));
  if (data.previousRestarts != 0 &&
      SCIPisParamFixed(scip, "presolving/maxrestarts"))
    throw pd::Refuse("fixed restart policy");
  if (SCIPgetNSols(scip) > 0)
    throw pd::Refuse("stored incumbent before deep augmentation");
  SCIP_CALL(SCIPgetIntParam(scip, "separating/pedigreedeep/freq",
                            &data.previousFrequency));
  if (data.previousFrequency != 1 &&
      SCIPisParamFixed(scip, "separating/pedigreedeep/freq"))
    throw pd::Refuse("fixed deep separation frequency");
  // Prepay the bounded add-only model construction before its first mutation.
  data.budget.charge(4ULL * form.nonzeros + form.lb.size() + rows.size());
  // Final-boundary insertion admits no later presolve. Freeze automatic
  // restarts only for an admitted model, restoring the setting at exit.
  if (data.previousRestarts != 0) {
    SCIP_CALL(SCIPsetIntParam(scip, "presolving/maxrestarts", 0));
    data.restartsChanged = true;
  }
  if (data.previousFrequency != 1) {
    SCIP_CALL(SCIPsetIntParam(scip, "separating/pedigreedeep/freq", 1));
    data.frequencyChanged = true;
  }
  std::vector<SCIP_VAR *> vars = data.variables;
  for (int i = 0; i < data.source.n; ++i)
    if (certificate.basis[i])
      vars[i] = certificate.basis[i];
  for (std::size_t i = 0; i < form.lb.size(); ++i) {
    SCIP_VAR *v = nullptr;
    SCIP_CALL(SCIPcreateVarBasic(scip, &v, names[i].c_str(), form.lb[i],
                                 form.ub[i], 0, SCIP_VARTYPE_CONTINUOUS));
    SCIP_CALL(SCIPaddVar(scip, v));
    SCIP_CALL(SCIPmarkDoNotAggrVar(scip, v));
    SCIP_CALL(SCIPmarkDoNotMultaggrVar(scip, v));
    vars.push_back(v);
    SCIP_CALL(SCIPcaptureVar(scip, v));
    data.lifted.push_back(v);
    SCIP_CALL(SCIPreleaseVar(scip, &v));
  }
  for (std::size_t i = 0; i < rows.size(); ++i) {
    auto &r = rows[i];
    std::vector<SCIP_VAR *> columns;
    for (int j : r.indices)
      columns.push_back(vars[j]);
    SCIP_CONS *c = nullptr;
    SCIP_CALL(SCIPcreateConsBasicLinear(
        scip, &c, rownames[i].c_str(), static_cast<int>(columns.size()),
        columns.data(), r.values.data(), r.lhs, r.rhs));
    SCIP_CALL(SCIPaddCons(scip, c));
    SCIP_CALL(SCIPreleaseCons(scip, &c));
  }
  data.applied = true;
  return SCIP_OKAY;
}
static SCIP_RETCODE clear(SCIP *scip, DeepData &data) {
  if (data.frequencyChanged) {
    int value;
    SCIP_CALL(SCIPgetIntParam(scip, "separating/pedigreedeep/freq", &value));
    if (value == 1 && !SCIPisParamFixed(scip, "separating/pedigreedeep/freq"))
      SCIP_CALL(SCIPsetIntParam(scip, "separating/pedigreedeep/freq",
                                data.previousFrequency));
    data.frequencyChanged = false;
  }
  for (auto &v : data.lifted)
    SCIP_CALL(SCIPreleaseVar(scip, &v));
  data.lifted.clear();
  data.form = pd::Form();
  if (data.restartsChanged) {
    int value;
    SCIP_CALL(SCIPgetIntParam(scip, "presolving/maxrestarts", &value));
    if (value == 0 && !SCIPisParamFixed(scip, "presolving/maxrestarts"))
      SCIP_CALL(SCIPsetIntParam(scip, "presolving/maxrestarts",
                                data.previousRestarts));
    data.restartsChanged = false;
  }
  for (auto &v : data.variables)
    SCIP_CALL(SCIPreleaseVar(scip, &v));
  data.variables.clear();
  data.objective.clear();
  data.source = pd::Source();
  data.factor = pd::Factor();
  data.captured = data.applied = false;
  return SCIP_OKAY;
}
static SCIP_DECL_PRESOLFREE(freeDeep) {
  auto data = reinterpret_cast<DeepData *>(SCIPpresolGetData(presol));
  SCIP_CALL(clear(scip, *data));
  delete data;
  return SCIP_OKAY;
}
static SCIP_DECL_PRESOLINIT(initDeep) {
  auto data = reinterpret_cast<DeepData *>(SCIPpresolGetData(presol));
  data->done = data->captured = data->applied = false;
  data->seconds = 0;
  data->rounds = data->cuts = 0;
  data->budget = pd::Budget();
  return SCIP_OKAY;
}
static SCIP_DECL_PRESOLEXIT(exitDeep) {
  SCIP_CALL(
      clear(scip, *reinterpret_cast<DeepData *>(SCIPpresolGetData(presol))));
  return SCIP_OKAY;
}
static SCIP_DECL_PRESOLINITPRE(captureDeep) {
  auto data = reinterpret_cast<DeepData *>(SCIPpresolGetData(presol));
  if (!data->enabled || data->copied || data->done || SCIPgetSubscipDepth(scip) > 0 ||
      SCIPgetNRuns(scip) > 1)
    return SCIP_OKAY;
  data->done = true;
  auto start = std::chrono::steady_clock::now();
  try {
    if (!scip_fp::binary64Environment() || SCIPisExact(scip) ||
        SCIPgetNActivePricers(scip) > 0 || SCIPgetNActiveBenders(scip) > 0)
      throw pd::Refuse("unsupported native arithmetic mode");
    SCIP_Bool reopt;
    SCIP_CALL(SCIPgetBoolParam(scip, "reoptimization/enable", &reopt));
    if (reopt)
      throw pd::Refuse("reoptimization has a different presolve lifecycle");
    if (SCIPpedigreeliftIsActive(scip))
      throw pd::Refuse("legacy stage already applied");
    double remaining;
    SCIP_CALL(SCIPgetRealParam(scip, "limits/time", &remaining));
    remaining -= SCIPgetSolvingTime(scip);
    data->budget = pd::Budget(remaining);
    if (SCIPgetNOrigVars(scip) > 1000000)
      throw pd::Refuse("deep original-variable ceiling");
    for (int i = 0; i < SCIPgetNOrigVars(scip); ++i) {
      if (i % 256 == 0)
        data->budget.charge(256);
      auto v = SCIPgetOrigVars(scip)[i];
      double lo = SCIPvarGetLbOriginal(v), hi = SCIPvarGetUbOriginal(v);
      if (!((lo == 0 && hi == 0) ||
            ((SCIPvarGetType(v) == SCIP_VARTYPE_BINARY ||
              SCIPvarGetType(v) == SCIP_VARTYPE_INTEGER) &&
             lo == 0 && hi == 1)))
        throw pd::Refuse("deep whole-model domain screen");
    }
    int count = SCIPgetNConss(scip);
    if (count < 0 || count > pd::maxbackendrows)
      throw pd::Refuse("deep source-row ceiling");
    data->budget.charge(count);
    std::vector<SCIP_CONS *> cons(SCIPgetConss(scip),
                                  SCIPgetConss(scip) + SCIPgetNConss(scip));
    for (auto c : cons) {
      data->budget.charge();
      if (std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(c)), "nonlinear") ||
          !SCIPconsIsChecked(c) || !SCIPconsIsEnforced(c) ||
          SCIPconsIsLocal(c) || SCIPconsIsModifiable(c) ||
          SCIPisInfinity(scip, std::abs(SCIPgetRhsNonlinear(c))))
        continue;
      try {
        capture(scip, c, *data);
        break;
      } catch (const pd::Refuse &) {
      }
    }
  } catch (const pd::Limit &r) {
    SCIPinfoMessage(scip, nullptr, "[pedigreedeep] limit: %s\n", r.what());
  } catch (const pd::Refuse &r) {
    SCIPinfoMessage(scip, nullptr, "[pedigreedeep] screen: %s\n", r.what());
  } catch (const pedigreelift::Refuse &) {
    SCIPinfoMessage(scip, nullptr,
                    "[pedigreedeep] capture arithmetic refusal\n");
  } catch (const std::out_of_range &) {
  } catch (const std::bad_alloc &) {
  }
  data->seconds +=
      std::chrono::duration<double>(std::chrono::steady_clock::now() - start)
          .count();
  return SCIP_OKAY;
}
static SCIP_DECL_PRESOLEXITPRE(addDeep) {
  auto data = reinterpret_cast<DeepData *>(SCIPpresolGetData(presol));
  if (!data->enabled || data->copied || !data->done || SCIPgetSubscipDepth(scip) > 0 ||
      SCIPgetNRuns(scip) > 1)
    return SCIP_OKAY;
  auto start = std::chrono::steady_clock::now();
  bool applicable = false;
  try {
    if (!data->captured)
      throw pd::Refuse("deep structural refusal");
    double limit;
    SCIP_CALL(SCIPgetRealParam(scip, "limits/time", &limit));
    data->budget.resume(
        std::min(pd::clockBackstop - data->seconds, limit - SCIPgetSolvingTime(scip)));
    checkLifecycle(scip, data->budget);
    pd::Q e = nativeRadius(scip);
    if (e <= 0 || e >= pd::Q(1, 100))
      throw pd::Refuse("unsupported native integrality tolerance");
    data->factor.delta = pd::checked(data->factor.delta / data->radius * e);
    data->radius = e;
    auto certificate = pd::nativeCertificate(
        scip, data->source, data->variables, data->sourceName, e, data->budget);
    auto form = pd::initialForm(data->source, data->factor, e,
                                certificate.gamma, data->budget);
    checkBudgetBox(data->source, data->factor, form, e,
                   certificate.gamma, data->budget);
    if (separate(scip, *data, form, certificate.affine) != SCIP_OKAY)
      throw pd::Refuse("private LP refusal");
    applicable = true;
    SCIP_CALL(addRows(scip, *data, form, certificate));
    data->form = std::move(form);
    const auto &retained = data->form;
    SCIPinfoMessage(
        scip, nullptr,
        "[pedigreedeep] Gamma_q=%.17g epsilon_minus=%.17g Delta=%.17g "
        "residual=%.17g rows=%d nonzeros=%d ands=%d glovers=%d work=%llu\n",
        pd::upper(certificate.gamma), pd::upper(data->factor.epsilon),
        pd::upper(data->factor.delta), pd::upper(certificate.residual),
        static_cast<int>(retained.rows.size()), retained.nonzeros,
        certificate.ands, certificate.glovers,
        static_cast<unsigned long long>(data->budget.work));
  } catch (const pd::Limit &reason) {
    SCIPinfoMessage(scip, nullptr, "[pedigreedeep] limit: %s work=%llu\n", reason.what(),
                    static_cast<unsigned long long>(data->budget.work));
  } catch (const pd::Refuse &reason) {
    if (data->captured)
      SCIPinfoMessage(scip, nullptr, "[pedigreedeep] refused: %s\n",
                      reason.what());
  } catch (const pedigreelift::Refuse &) {
    SCIPinfoMessage(scip, nullptr,
                    "[pedigreedeep] refused: exact arithmetic/export range\n");
  } catch (const std::out_of_range &) {
    SCIPinfoMessage(scip, nullptr,
                    "[pedigreedeep] refused: missing source/native identity\n");
  }
  // Captured matrices and variable references must not survive a refusal into
  // ordinary search. Retain only successful augmentation state for pricing.
  if (!data->applied)
    SCIP_CALL(clear(scip, *data));
  data->seconds +=
      std::chrono::duration<double>(std::chrono::steady_clock::now() - start)
          .count();
  SCIPinfoMessage(
      scip, nullptr,
      "[feature] name=pedigreedeep applicable=%d acted=%d seconds=%.9f\n",
      applicable, data->applied, data->seconds);
  return SCIP_OKAY;
}
/** Use the remaining round quota after private root separation (at least eight
 * rounds are reserved). Every chord shares the paid full-range side.
 */
static SCIP_DECL_SEPAEXECLP(separateDeep) {
  *result = SCIP_DIDNOTRUN;
  auto data = reinterpret_cast<DeepData *>(SCIPsepaGetData(sepa));
  if (!data->applied || data->copied || SCIPgetSubscipDepth(scip) > 0 || data->rounds >= 32 ||
      data->form.rows.size() >= pd::maxrows || data->seconds >= pd::clockBackstop)
    return SCIP_OKAY;
  auto start = std::chrono::steady_clock::now();
  try {
    double limit;
    SCIP_CALL(SCIPgetRealParam(scip, "limits/time", &limit));
    data->budget.resume(std::min(pd::clockBackstop - data->seconds,
                                  limit - SCIPgetSolvingTime(scip)));
    std::vector<std::tuple<double, int, int>> proposals;
    for (int k = 0; k < data->source.n; ++k)
      if (data->form.y[k] >= 0) {
        data->budget.charge();
        int d = data->factor.denominators[k];
        double y = SCIPgetSolVal(
            scip, nullptr, data->lifted[data->form.y[k] - data->source.n]);
        double w = SCIPgetSolVal(
            scip, nullptr, data->lifted[data->form.w[k] - data->source.n]);
        if (!std::isfinite(y) || !std::isfinite(w))
          throw pd::Refuse("nonfinite node pricing point");
        int j = static_cast<int>(std::floor(
            std::max(0., std::min(static_cast<double>(data->form.cells[k] - 1),
                                  d * y))));
        double violation = pd::upper(data->factor.diagonal[k]) *
                               ((2 * j + 1) * y / d -
                                static_cast<double>(j) * (j + 1) / d / d) -
                           w;
        if (violation > 1e-8 && !data->form.retained[k].count(j))
          proposals.emplace_back(violation, k, j);
      }
    std::sort(proposals.rbegin(), proposals.rend());
    *result = SCIP_DIDNOTFIND;
    if (!proposals.empty())
      ++data->rounds;
    for (auto proposal : proposals) {
      data->budget.charge();
      if (!pd::chord(data->form, data->factor, std::get<1>(proposal),
                     std::get<2>(proposal)))
        break;
      auto exported = exportRow(scip, data->form.rows.back());
      SCIP_ROW *row = nullptr;
      std::string name = "__pedigreedeep_cut_" + std::to_string(data->cuts++);
      SCIP_CALL(SCIPcreateEmptyRowSepa(scip, &row, sepa, name.c_str(),
                                       exported.lhs, exported.rhs, FALSE, FALSE,
                                       TRUE));
      SCIP_CALL(SCIPcacheRowExtensions(scip, row));
      for (std::size_t j = 0; j < exported.indices.size(); ++j)
        SCIP_CALL(SCIPaddVarToRow(
            scip, row, data->lifted[exported.indices[j] - data->source.n],
            exported.values[j]));
      SCIP_CALL(SCIPflushRowExtensions(scip, row));
      SCIP_Bool infeasible = FALSE;
      SCIP_CALL(SCIPaddRow(scip, row, FALSE, &infeasible));
      SCIP_CALL(SCIPreleaseRow(scip, &row));
      *result = infeasible ? SCIP_CUTOFF : SCIP_SEPARATED;
      if (infeasible)
        break;
    }
  } catch (const pd::Limit &) {
    data->rounds = 32;
  } catch (const pd::Refuse &) {
    data->rounds = 32;
  } catch (const pedigreelift::Refuse &) {
    data->rounds = 32;
  }
  data->seconds +=
      std::chrono::duration<double>(std::chrono::steady_clock::now() - start)
          .count();
  if (*result == SCIP_SEPARATED || *result == SCIP_CUTOFF)
    SCIPinfoMessage(scip, nullptr,
                    "[pedigreedeep] emitted_rows=%d node_chords=%d rounds=%d\n",
                    static_cast<int>(data->form.rows.size()), data->cuts,
                    data->rounds);
  return SCIP_OKAY;
}
static SCIP_DECL_PRESOLEXEC(execDeep) {
  *result = SCIP_DIDNOTRUN;
  return SCIP_OKAY;
}
static SCIP_DECL_PRESOLCOPY(copyDeep) {
  SCIP_CALL(SCIPincludePresolPedigreedeep(scip));
  auto target = SCIPfindPresol(scip, "pedigreedeep");
  reinterpret_cast<DeepData *>(SCIPpresolGetData(target))->copied = true;
  return SCIP_OKAY;
}
SCIP_RETCODE SCIPincludePresolPedigreedeep(SCIP *scip) {
  auto data = new DeepData;
  SCIP_PRESOL *p = nullptr;
  SCIP_CALL(SCIPincludeSepaBasic(scip, &data->separator, "pedigreedeep",
                                 "bounded paid lattice chord separation", 100,
                                 -1, 1.0, FALSE, FALSE, separateDeep, nullptr,
                                 reinterpret_cast<SCIP_SEPADATA *>(data)));
  SCIP_CALL(SCIPincludePresolBasic(scip, &p, "pedigreedeep",
                                   "paid sparse deep-pedigree stage", -1, 0,
                                   SCIP_PRESOLTIMING_FAST, execDeep,
                                   reinterpret_cast<SCIP_PRESOLDATA *>(data)));
  SCIP_CALL(SCIPsetPresolCopy(scip, p, copyDeep));
  SCIP_CALL(SCIPsetPresolFree(scip, p, freeDeep));
  SCIP_CALL(SCIPsetPresolInit(scip, p, initDeep));
  SCIP_CALL(SCIPsetPresolExit(scip, p, exitDeep));
  SCIP_CALL(SCIPsetPresolInitpre(scip, p, captureDeep));
  SCIP_CALL(SCIPsetPresolExitpre(scip, p, addDeep));
  SCIP_CALL(
      SCIPaddBoolParam(scip, "presolving/pedigreedeep/enabled",
                       "add paid deep-pedigree rows after native presolve",
                       &data->enabled, FALSE, TRUE, nullptr, nullptr));
  return SCIP_OKAY;
}
