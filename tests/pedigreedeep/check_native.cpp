/* Link against the same SCIP objects and options as the benchmark binary. */
#include "scip/presol_pedigreedeep.cpp"
#include "scip/scipdefplugins.h"
#undef NDEBUG
#include <cassert>
#include <iostream>
#include <iomanip>
#include <sstream>
using namespace pedigreedeep;
#define CALL(x) assert((x) == SCIP_OKAY)
template <class F> static void refuses(const char *reason, F action) {
  bool caught = false;
  std::string actual = "no refusal";
  try { action(); }
  catch (const Refuse &e) { actual = e.what(); caught = actual == reason; }
  if (!caught) std::cerr << "expected: " << reason << "; actual: " << actual << '\n';
  assert(caught);
}
static SCIP_DECL_PRESOLEXITPRE(unprovedCleanup) { return SCIP_OKAY; }
static SCIP_DECL_PRESOLEXEC(inertPresolver) {
  *result = SCIP_DIDNOTRUN;
  return SCIP_OKAY;
}
static SCIP_DECL_PROPEXEC(inertPropagator) {
  *result = SCIP_DIDNOTRUN;
  return SCIP_OKAY;
}
// sol1's counterexample: exact row scaling enlarges its accepted envelope.
static SCIP_DECL_PROPEXITPRE(rescaleQuota) {
  SCIP_CONS *quota = SCIPfindCons(scip, "quota"), *transformed = nullptr;
  SCIP_CALL(SCIPgetTransformedCons(scip, quota, &transformed));
  quota = transformed;
  int n = SCIPgetNVarsLinear(scip, quota);
  std::vector<SCIP_VAR *> vars(SCIPgetVarsLinear(scip, quota),
                              SCIPgetVarsLinear(scip, quota) + n);
  std::vector<double> coefs(SCIPgetValsLinear(scip, quota),
                           SCIPgetValsLinear(scip, quota) + n);
  for (auto &a : coefs)
    a /= 1024;
  SCIP_CONS *replacement = nullptr;
  SCIP_CALL(SCIPcreateConsBasicLinear(scip, &replacement, "scaled_quota", n,
      vars.data(), coefs.data(), -SCIPinfinity(scip),
      SCIPgetRhsLinear(scip, quota) / 1024));
  SCIP_CALL(SCIPaddCons(scip, replacement));
  SCIP_CALL(SCIPdelCons(scip, quota));
  SCIP_CALL(SCIPreleaseCons(scip, &replacement));
  return SCIP_OKAY;
}
static std::string parameters(SCIP *scip) {
  std::ostringstream values;
  values << std::setprecision(17);
  for (int i = 0; i < SCIPgetNParams(scip); ++i) {
    auto p = SCIPgetParams(scip)[i];
    values << SCIPparamGetName(p) << ':' << SCIPparamIsFixed(p) << ':';
    switch (SCIPparamGetType(p)) {
    case SCIP_PARAMTYPE_BOOL: values << SCIPparamGetBool(p); break;
    case SCIP_PARAMTYPE_INT: values << SCIPparamGetInt(p); break;
    case SCIP_PARAMTYPE_LONGINT: values << SCIPparamGetLongint(p); break;
    case SCIP_PARAMTYPE_REAL: values << SCIPparamGetReal(p); break;
    case SCIP_PARAMTYPE_CHAR: values << SCIPparamGetChar(p); break;
    case SCIP_PARAMTYPE_STRING: values << SCIPparamGetString(p); break;
    }
    values << '\n';
  }
  return values.str();
}
static SCIP_CONS *twoGenerationRow(SCIP *scip, const std::vector<SCIP_VAR *> &x,
                                 bool duplicate) {
  std::vector<SCIP_EXPR *> variables, terms, children;
  std::vector<double> coefs;
  for (auto v : x) {
    SCIP_EXPR *e = nullptr;
    CALL(SCIPcreateExprVar(scip, &e, v, nullptr, nullptr));
    variables.push_back(e);
  }
  for (int i = 0; i < 4; ++i) {
    SCIP_EXPR *e = nullptr;
    CALL(SCIPcreateExprPow(scip, &e, variables[i], 2, nullptr, nullptr));
    terms.push_back(e);
    children.push_back(e); coefs.push_back(duplicate && i == 0 ? .5 : 1);
    if (duplicate && i == 0) { children.push_back(e); coefs.push_back(.5); }
    for (int j = 0; j < i; ++j) {
      if (i == 1 && j == 0) continue; // Unrelated founders; two full siblings.
      SCIP_EXPR *product = nullptr;
      SCIP_EXPR *factors[] = {variables[i], variables[j]};
      CALL(SCIPcreateExprProduct(scip, &product, 2, factors, 1, nullptr, nullptr));
      terms.push_back(product); children.push_back(product); coefs.push_back(1);
    }
  }
  SCIP_EXPR *sum = nullptr;
  CALL(SCIPcreateExprSum(scip, &sum, children.size(), children.data(), coefs.data(),
      0, nullptr, nullptr));
  SCIP_CONS *cons = nullptr;
  CALL(SCIPcreateConsBasicNonlinear(scip, &cons, duplicate ? "repeated" : "siblings",
      sum, -SCIPinfinity(scip), 2));
  CALL(SCIPreleaseExpr(scip, &sum));
  for (auto &e : terms) CALL(SCIPreleaseExpr(scip, &e));
  for (auto &e : variables) CALL(SCIPreleaseExpr(scip, &e));
  return cons;
}
static void checkLegacyPreemptionAndSourceGuards() {
  SCIP *scip = nullptr;
  CALL(SCIPcreate(&scip));
  CALL(SCIPincludeDefaultPlugins(scip));
  CALL(SCIPincludePresolPedigreelift(scip));
  CALL(SCIPincludePresolPedigreedeep(scip));
  CALL(SCIPsetBoolParam(scip, "presolving/pedigreelift/enabled", TRUE));
  CALL(SCIPsetBoolParam(scip, "presolving/pedigreedeep/enabled", TRUE));
  CALL(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
  CALL(SCIPcreateProbBasic(scip, "legacy_preemption"));
  std::vector<SCIP_VAR *> x(4);
  for (int i = 0; i < 4; ++i) {
    CALL(SCIPcreateVarBasic(scip, &x[i], ("x" + std::to_string(i)).c_str(),
        0, 1, -1, SCIP_VARTYPE_BINARY));
    CALL(SCIPaddVar(scip, x[i]));
  }
  SCIP_CONS *repeated = twoGenerationRow(scip, x, true);
  DeepData source;
  refuses("repeated source monomial", [&] { capture(scip, repeated, source); });
  CALL(SCIPreleaseCons(scip, &repeated));
  SCIP_CONS *quad = twoGenerationRow(scip, x, false);
  CALL(SCIPaddCons(scip, quad));
  CALL(SCIPtransformProb(scip));
  SCIP_CONS *transformed = nullptr;
  CALL(SCIPgetTransformedCons(scip, quad, &transformed));
  refuses("unsupported native row handler", [&] { readRow(scip, transformed); });
  CALL(SCIPpresolve(scip));
  assert(SCIPpedigreeliftIsActive(scip));
  auto data = reinterpret_cast<DeepData *>(SCIPpresolGetData(SCIPfindPresol(scip, "pedigreedeep")));
  assert(data->done && !data->captured && !data->applied && data->budget.work == 0);
  CALL(SCIPreleaseCons(scip, &quad));
  for (auto &v : x) CALL(SCIPreleaseVar(scip, &v));
  CALL(SCIPfree(&scip));
}
static void checkCopiedPlugin() {
  SCIP *source = nullptr, *target = nullptr;
  CALL(SCIPcreate(&source));
  CALL(SCIPincludeDefaultPlugins(source));
  CALL(SCIPincludePresolPedigreedeep(source));
  CALL(SCIPcreate(&target));
  CALL(SCIPincludeDefaultPlugins(target));
  CALL(copyDeep(target, SCIPfindPresol(source, "pedigreedeep")));
  CALL(SCIPcreateProbBasic(target, "depth_zero_copy"));
  assert(SCIPgetSubscipDepth(target) == 0);
  CALL(SCIPsetBoolParam(target, "presolving/pedigreedeep/enabled", TRUE));
  CALL(SCIPtransformProb(target));
  auto presol = SCIPfindPresol(target, "pedigreedeep");
  auto data = reinterpret_cast<DeepData *>(SCIPpresolGetData(presol));
  assert(data->copied && !data->done);
  CALL(captureDeep(target, presol));
  assert(!data->done && !data->captured && data->budget.work == 0 && data->seconds == 0);
  data->done = data->captured = data->applied = true;
  CALL(addDeep(target, presol));
  SCIP_RESULT result = SCIP_SEPARATED;
  CALL(separateDeep(target, data->separator, &result, FALSE, 0));
  assert(result == SCIP_DIDNOTRUN && data->applied && data->captured);
  assert(data->rounds == 0 && data->cuts == 0 && data->budget.work == 0 && data->seconds == 0);
  data->captured = data->applied = false;
  CALL(SCIPfree(&target));
  CALL(SCIPfree(&source));
}
static void checkGloverAndIncumbent() {
  for (Q scale : {Q(1, 8), Q(1), Q(7)}) {
    Factor f;
    f.diagonal = {scale, scale / 2};
    f.epsilon = f.delta = scale / 8;
    Budget budget(10);
    bool refused = false;
    try { checkPayment(f, scale / 4, budget); }
    catch (const Refuse &) { refused = true; }
    assert(refused); // Equality refuses in every row scale.
    checkPayment(f, scale / 4 - scale / Q(Int(1) << 40), budget);
  }
  for (int variant = 0; variant < 4; ++variant) {
    double offset = variant & 1 ? .001 : 0;
    double scale = variant & 2 ? .125 : 1;
    SCIP *scip = nullptr;
    CALL(SCIPcreate(&scip));
    CALL(SCIPincludeDefaultPlugins(scip));
    CALL(SCIPincludePresolPedigreedeep(scip));
    CALL(SCIPcreateProbBasic(scip, "glover"));
    std::vector<SCIP_VAR *> x(3), tx(3);
    SCIP_VAR *w = nullptr, *tw = nullptr;
    for (int i = 0; i < 3; ++i) {
      CALL(SCIPcreateVarBasic(scip, &x[i], ("x" + std::to_string(i)).c_str(),
          0, 1, 0, SCIP_VARTYPE_BINARY));
      CALL(SCIPaddVar(scip, x[i]));
    }
    CALL(SCIPcreateVarBasic(scip, &w, "load", 0, 2 + offset, 0, SCIP_VARTYPE_CONTINUOUS));
    CALL(SCIPaddVar(scip, w));
    SCIP_CONS *br = nullptr, *lr = nullptr, *ur = nullptr, *quota = nullptr, *poorQuota = nullptr;
    CALL(SCIPcreateConsBasicVarbound(scip, &br, "bound", w, x[2], -2,
        -SCIPinfinity(scip), offset));
    SCIP_VAR *loadcols[] = {x[0], x[1], w, x[2]};
    double loadcoefs[] = {scale, scale, -scale, 2 * scale};
    CALL(SCIPcreateConsBasicLinear(scip, &lr, "lower_load", 3, loadcols,
        loadcoefs, 0, SCIPinfinity(scip)));
    CALL(SCIPcreateConsBasicLinear(scip, &ur, "upper_load", 4, loadcols,
        loadcoefs, -SCIPinfinity(scip), 2 * scale));
    SCIP_VAR *columns[] = {x[0], x[1], x[2], w};
    double coefs[] = {1, 1, 1, 1}, theta = 5 - 6e-6;
    CALL(SCIPcreateConsBasicLinear(scip, &quota, "quota", 4, columns, coefs,
        -SCIPinfinity(scip), theta));
    for (auto c : {br, lr, ur, quota}) CALL(SCIPaddCons(scip, c));
    if (variant == 0) {
      CALL(SCIPcreateConsBasicLinear(scip, &poorQuota, "poor_quota", 3, columns, coefs,
          -SCIPinfinity(scip), theta));
      CALL(SCIPaddCons(scip, poorQuota));
    }
    CALL(SCIPtransformProb(scip));
    for (int i = 0; i < 3; ++i) CALL(SCIPgetTransformedVar(scip, x[i], &tx[i]));
    CALL(SCIPgetTransformedVar(scip, w, &tw));
    Source source;
    source.n = 3;
    source.a = {1, 0, .5, 0, 1, .5, .5, .5, 1};
    source.selected = {true, true, true};
    source.side = rational(theta);
    Budget budget(10);
    Q e = nativeRadius(scip);
    auto cert = nativeCertificate(scip, source, tx, "quota", e, budget);
    assert(cert.glovers == 1 && cert.ands == 0 && cert.residual == 0);
    auto transformed = [&](SCIP_CONS *c) {
      SCIP_CONS *t = nullptr;
      CALL(SCIPgetTransformedCons(scip, c, &t));
      return readRow(scip, t);
    };
    Q tau0 = nativeSlack(scip, transformed(br), false, e, budget) + rational(offset);
    Q taul = nativeSlack(scip, transformed(lr), true, e, budget) / rational(scale);
    Q tauu = nativeSlack(scip, transformed(ur), false, e, budget) / rational(scale);
    Q delta0 = std::max(2 * e + tau0, e);
    Q delta1 = std::max(taul, 2 * e + tauu) + 2 * e;
    assert(offset ? delta0 > delta1 : delta1 > delta0);
    Q expected = dyadicUpper(nativeSlack(scip, transformed(quota), false, e, budget) +
                             3 * e + std::max(delta0, delta1));
    assert(cert.gamma == expected); // Includes inverse scaling and load-gradient units.
    auto factor = recognize(source, e, budget);
    checkPayment(factor, cert.gamma, budget);
    auto form = initialForm(source, factor, e, cert.gamma, budget);
    if (variant == 0) {
      refuses("unsupported LP feasibility policy", [] { nativeRadius(-1, 1e-6); });
      refuses("unsupported LP feasibility policy", [] { nativeRadius(INFINITY, 1e-6); });
      refuses("repeated native row column", [&] { checkColumns({tx[0], tx[0]}); });
      refuses("missing native row column", [&] { checkColumns({nullptr}); });
      refuses("native row staging ceiling", [] { nativeCount(maxnonzeros + 1, maxnonzeros); });
      DeepData attempt;
      attempt.source = source;
      attempt.variables = tx;
      int oldRestarts, oldFrequency;
      CALL(SCIPgetIntParam(scip, "presolving/maxrestarts", &oldRestarts));
      CALL(SCIPgetIntParam(scip, "separating/pedigreedeep/freq", &oldFrequency));
      CALL(SCIPsetIntParam(scip, "presolving/maxrestarts", 2));
      CALL(SCIPfixParam(scip, "presolving/maxrestarts"));
      auto before = parameters(scip);
      refuses("fixed restart policy", [&] { CALL(addRows(scip, attempt, form, cert)); });
      assert(parameters(scip) == before && attempt.lifted.empty());
      CALL(SCIPunfixParam(scip, "presolving/maxrestarts"));
      CALL(SCIPsetIntParam(scip, "separating/pedigreedeep/freq", -1));
      CALL(SCIPfixParam(scip, "separating/pedigreedeep/freq"));
      before = parameters(scip);
      refuses("fixed deep separation frequency", [&] { CALL(addRows(scip, attempt, form, cert)); });
      assert(parameters(scip) == before && attempt.lifted.empty());
      CALL(SCIPunfixParam(scip, "separating/pedigreedeep/freq"));
      attempt.previousRestarts = 2;
      attempt.previousFrequency = -1;
      attempt.restartsChanged = attempt.frequencyChanged = true;
      attempt.variables.clear(); // These were borrowed, not captured.
      CALL(SCIPsetIntParam(scip, "presolving/maxrestarts", 0));
      CALL(SCIPsetIntParam(scip, "separating/pedigreedeep/freq", 1));
      CALL(clear(scip, attempt));
      int value;
      CALL(SCIPgetIntParam(scip, "presolving/maxrestarts", &value)); assert(value == 2);
      CALL(SCIPgetIntParam(scip, "separating/pedigreedeep/freq", &value)); assert(value == -1);
      attempt.restartsChanged = attempt.frequencyChanged = true;
      CALL(SCIPsetIntParam(scip, "presolving/maxrestarts", 3));
      CALL(SCIPsetIntParam(scip, "separating/pedigreedeep/freq", 2));
      before = parameters(scip);
      CALL(clear(scip, attempt));
      assert(parameters(scip) == before); // Do not clobber someone else's changes.
      CALL(SCIPsetIntParam(scip, "presolving/maxrestarts", oldRestarts));
      CALL(SCIPsetIntParam(scip, "separating/pedigreedeep/freq", oldFrequency));
    }
    SCIP_SOL *sol = nullptr;
    CALL(SCIPcreateSol(scip, &sol, nullptr));
    for (bool one : {false, true}) {
      double a = 1 - .8e-6, r = one ? 1 - .9e-6 : .9e-6;
      double load = one ? 2 * a - 2 * (1 - r) - .9e-6 / scale
                        : 2 * r + offset + .9e-6;
      CALL(SCIPsetSolVal(scip, sol, tx[0], a));
      CALL(SCIPsetSolVal(scip, sol, tx[1], a));
      CALL(SCIPsetSolVal(scip, sol, tx[2], r));
      CALL(SCIPsetSolVal(scip, sol, tw, load));
      SCIP_Bool feasible = FALSE;
      CALL(SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
      assert(feasible);
      assert(Q(one ? 5 : 2) <= source.side + cert.gamma);
      if (one) assert(Q(5) > source.side); // Tolerance-only accepted selection.
    }
    for (auto v : tx) CALL(SCIPsetSolVal(scip, sol, v, 0));
    CALL(SCIPsetSolVal(scip, sol, tw, 0));
    SCIP_Bool stored = FALSE;
    CALL(SCIPaddSol(scip, sol, &stored));
    assert(stored && SCIPgetNSols(scip) > 0);
    DeepData attempt;
    attempt.source = source;
    attempt.variables = tx; // Borrowed only for this refused addRows call.
    auto before = parameters(scip);
    int nvars = SCIPgetNVars(scip), nconss = SCIPgetNConss(scip);
    bool refused = false;
    try { CALL(addRows(scip, attempt, form, cert)); }
    catch (const Refuse &reason) {
      refused = std::string(reason.what()) == "stored incumbent before deep augmentation";
    }
    assert(refused && !attempt.applied && attempt.lifted.empty());
    assert(parameters(scip) == before && SCIPgetNVars(scip) == nvars && SCIPgetNConss(scip) == nconss);

    if (variant == 0) {
      // A quota omitting source products pays their full coefficient. This
      // remains a valid certificate but deliberately fails usefulness admission.
      auto poor = nativeCertificate(scip, source, tx, "poor_quota", e, budget);
      assert(poor.residual == 2);
      refused = false;
      try { checkPayment(factor, poor.gamma, budget); }
      catch (const Refuse &) { refused = true; }
      assert(refused);
      auto presol = SCIPfindPresol(scip, "pedigreedeep");
      auto data = reinterpret_cast<DeepData *>(SCIPpresolGetData(presol));
      CALL(SCIPsetBoolParam(scip, "presolving/pedigreedeep/enabled", TRUE));
      CALL(SCIPsetIntParam(scip, "presolving/maxrestarts", 2));
      data->done = data->captured = true;
      data->source = source;
      data->factor = factor;
      data->radius = e;
      data->sourceName = "poor_quota";
      data->variables = tx;
      for (auto v : tx) CALL(SCIPcaptureVar(scip, v));
      before = parameters(scip);
      CALL(addDeep(scip, presol));
      assert(!data->applied && data->variables.empty());
      assert(parameters(scip) == before && SCIPgetNVars(scip) == nvars && SCIPgetNConss(scip) == nconss);
      for (bool equality : {false, true}) {
        SCIP_CONS *guard = nullptr;
        SCIP_VAR *cols[] = {tx[0], tx[1], tx[2], tw};
        const char *name = equality ? "equality_guard" : "infinite_guard";
        CALL(SCIPcreateConsBasicLinear(scip, &guard, name, 4, cols, coefs,
            equality ? theta : -SCIPinfinity(scip), equality ? theta : SCIPinfinity(scip)));
        CALL(SCIPaddCons(scip, guard));
        refuses(equality ? "pending linear-equality provenance" : "native upper budget required", [&] {
          nativeCertificate(scip, source, tx, name, e, budget);
        });
        if (!equality) {
          auto row = readRow(scip, guard);
          refuses("infinite native side", [&] { nativeSlack(scip, row, false, e, budget); });
        }
        CALL(SCIPreleaseCons(scip, &guard));
      }
    }
    CALL(SCIPfreeSol(scip, &sol));
    for (auto c : {br, lr, ur, quota}) CALL(SCIPreleaseCons(scip, &c));
    if (poorQuota) CALL(SCIPreleaseCons(scip, &poorQuota));
    for (auto &v : x) CALL(SCIPreleaseVar(scip, &v));
    CALL(SCIPreleaseVar(scip, &w));
    CALL(SCIPfree(&scip));
  }
}
static void checkPropagatorCleanupRefusal() {
  SCIP *scip = nullptr;
  CALL(SCIPcreate(&scip));
  CALL(SCIPincludeDefaultPlugins(scip));
  CALL(SCIPincludePresolPedigreelift(scip));
  CALL(SCIPincludePresolPedigreedeep(scip));
  SCIP_PROP *prop = nullptr;
  CALL(SCIPincludePropBasic(scip, &prop, "row_scale_cleanup_probe", "test",
      0, -1, FALSE, SCIP_PROPTIMING_BEFORELP, inertPropagator, nullptr));
  Budget budget(10);
  checkLifecycle(scip, budget); // Unknown name with no cleanup is safe.
  CALL(SCIPsetPropExitpre(scip, prop, rescaleQuota));
  CALL(SCIPcreateProbBasic(scip, "propagator_cleanup"));
  std::vector<SCIP_VAR *> x(3), w(2), tx(3);
  for (int i = 0; i < 3; ++i) {
    CALL(SCIPcreateVarBasic(scip, &x[i], ("x" + std::to_string(i)).c_str(),
        0, 1, 0, SCIP_VARTYPE_BINARY));
    CALL(SCIPaddVar(scip, x[i]));
  }
  for (int i = 0; i < 2; ++i) {
    CALL(SCIPcreateVarBasic(scip, &w[i], ("w" + std::to_string(i)).c_str(),
        0, 1, 0, SCIP_VARTYPE_CONTINUOUS));
    CALL(SCIPaddVar(scip, w[i]));
    SCIP_Bool bad = FALSE;
    CALL(SCIPchgVarImplType(scip, w[i], SCIP_IMPLINTTYPE_WEAK, &bad));
    assert(!bad);
    SCIP_VAR *operands[] = {x[i], x[2]};
    SCIP_CONS *c = nullptr;
    CALL(SCIPcreateConsBasicAnd(scip, &c, ("and" + std::to_string(i)).c_str(),
        w[i], 2, operands));
    CALL(SCIPaddCons(scip, c));
    CALL(SCIPreleaseCons(scip, &c));
  }
  SCIP_CONS *quota = nullptr;
  SCIP_VAR *columns[] = {x[0], x[1], x[2], w[0], w[1]};
  double coefs[] = {1, 1, 1, 1, 1}, theta = 2 - 1e-4;
  CALL(SCIPcreateConsBasicLinear(scip, &quota, "quota", 5, columns, coefs,
      -SCIPinfinity(scip), theta));
  CALL(SCIPaddCons(scip, quota));
  CALL(SCIPtransformProb(scip));
  for (int i = 0; i < 3; ++i)
    CALL(SCIPgetTransformedVar(scip, x[i], &tx[i]));
  Source source;
  source.n = 3;
  source.a = {1, 0, .5, 0, 1, .5, .5, .5, 1};
  source.selected = {true, true, true};
  source.side = rational(theta);
  auto radius = nativeRadius(scip);
  auto cert = nativeCertificate(scip, source, tx, "quota", radius, budget);
  auto factor = recognize(source, radius, budget);
  auto form = initialForm(source, factor, radius, cert.gamma, budget);
  for (int k = 0; k < 3; ++k)
    if (form.y[k] >= 0)
      for (int j = 0; j < form.cells[k]; ++j)
        assert(chord(form, factor, k, j));
  SCIP_SOL *sol = nullptr;
  CALL(SCIPcreateSol(scip, &sol, nullptr));
  CALL(SCIPsetSolVal(scip, sol, tx[0], 1));
  CALL(SCIPsetSolVal(scip, sol, tx[1], 1));
  SCIP_Bool feasible = TRUE;
  CALL(SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
  assert(!feasible);

  auto before = parameters(scip);
  int nvars = SCIPgetNVars(scip), nconss = SCIPgetNConss(scip);
  bool refused = false;
  try { checkLifecycle(scip, budget); }
  catch (const Refuse &e) {
    refused = std::string(e.what()) == "unproved later propagator cleanup";
  }
  assert(refused);
  assert(parameters(scip) == before);
  assert(SCIPgetNVars(scip) == nvars && SCIPgetNConss(scip) == nconss);
  auto presol = SCIPfindPresol(scip, "pedigreedeep");
  auto data = reinterpret_cast<DeepData *>(SCIPpresolGetData(presol));
  data->enabled = TRUE;
  data->done = data->captured = true;
  data->source = source;
  data->factor = factor;
  data->radius = radius;
  data->sourceName = "quota";
  data->variables = tx;
  data->objective.assign(3, 0);
  for (auto v : tx)
    CALL(SCIPcaptureVar(scip, v));
  before = parameters(scip);
  CALL(addDeep(scip, presol));
  assert(!data->applied && data->variables.empty());
  assert(parameters(scip) == before);
  assert(SCIPgetNVars(scip) == nvars && SCIPgetNConss(scip) == nconss);
  SCIP_CONS *tquota = nullptr;
  CALL(SCIPgetTransformedCons(scip, quota, &tquota));
  assert(SCIPconsIsActive(tquota) && SCIPgetRhsLinear(scip, tquota) == theta);
  for (int i = 0; i < 5; ++i)
    assert(SCIPgetValsLinear(scip, tquota)[i] == 1);
  // The refused callback really changes native acceptance. The old paid
  // formulation excludes this point, as sol1's original LP probe established.
  CALL(rescaleQuota(scip, prop));
  CALL(SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
  assert(feasible && Q(2) > source.side + cert.gamma + factor.delta);
  Lpi lp;
  CALL(SCIPlpiCreate(&lp.ptr, SCIPgetMessagehdlr(scip), "extension", SCIP_OBJSEN_MINIMIZE));
  int n = 3 + form.lb.size();
  std::vector<double> cost(n, 0), lo{1, 1, 0}, hi = lo;
  lo.insert(lo.end(), form.lb.begin(), form.lb.end());
  hi.insert(hi.end(), form.ub.begin(), form.ub.end());
  CALL(SCIPlpiAddCols(lp.ptr, n, cost.data(), lo.data(), hi.data(), nullptr,
      0, nullptr, nullptr, nullptr));
  for (auto &row : form.rows) {
    auto r = exportRow(scip, row);
    int start = 0;
    CALL(SCIPlpiAddRows(lp.ptr, 1, &r.lhs, &r.rhs, nullptr, r.indices.size(),
        &start, r.indices.data(), r.values.data()));
  }
  CALL(SCIPlpiSolveDual(lp.ptr));
  assert(SCIPlpiIsPrimalInfeasible(lp.ptr));
  CALL(SCIPlpiFree(&lp.ptr));
  CALL(SCIPfreeSol(scip, &sol));
  CALL(SCIPreleaseCons(scip, &quota));
  for (auto &v : x) CALL(SCIPreleaseVar(scip, &v));
  for (auto &v : w) CALL(SCIPreleaseVar(scip, &v));
  CALL(SCIPfree(&scip));
}
int main() {
  checkLegacyPreemptionAndSourceGuards();
  checkCopiedPlugin();
  checkGloverAndIncumbent();
  checkPropagatorCleanupRefusal();
  SCIP *scip = nullptr;
  CALL(SCIPcreate(&scip));
  CALL(SCIPincludeDefaultPlugins(scip));
  CALL(SCIPincludePresolPedigreelift(scip));
  CALL(SCIPincludePresolPedigreedeep(scip));
  SCIP_Bool enabled = TRUE;
  int frequency = 0;
  CALL(SCIPgetBoolParam(scip, "presolving/pedigreedeep/enabled", &enabled));
  CALL(SCIPgetIntParam(scip, "separating/pedigreedeep/freq", &frequency));
  assert(!enabled && frequency == -1);
  Budget inventory(10);
  checkLifecycle(scip, inventory);
  SCIP_PRESOL *extra = nullptr;
  CALL(SCIPincludePresolBasic(scip, &extra, "deep_test_cleanup", "test", -2,
                              0, SCIP_PRESOLTIMING_FAST, inertPresolver, nullptr));
  checkLifecycle(scip, inventory); // No later callback: admitted without a name entry.
  CALL(SCIPsetPresolExitpre(scip, extra, unprovedCleanup));
  bool lifecycleRefused = false;
  try { checkLifecycle(scip, inventory); }
  catch (const Refuse &) { lifecycleRefused = true; }
  assert(lifecycleRefused);
  CALL(SCIPcreateProbBasic(scip, "envelope"));
  std::vector<SCIP_VAR *> x(3);
  SCIP_VAR *w[2];
  for (int i = 0; i < 3; ++i) {
    CALL(SCIPcreateVarBasic(scip, &x[i], ("x" + std::to_string(i)).c_str(), 0,
                            1, 0, SCIP_VARTYPE_BINARY));
    CALL(SCIPaddVar(scip, x[i]));
  }
  for (int i = 0; i < 2; ++i) {
    CALL(SCIPcreateVarBasic(scip, &w[i], ("w" + std::to_string(i)).c_str(), 0,
                            1, 0, SCIP_VARTYPE_CONTINUOUS));
    CALL(SCIPaddVar(scip, w[i]));
    SCIP_Bool infeasible = FALSE;
    CALL(SCIPchgVarImplType(scip, w[i], SCIP_IMPLINTTYPE_WEAK, &infeasible));
    assert(!infeasible);
    SCIP_CONS *c = nullptr;
    SCIP_VAR *operands[] = {x[i], x[2]};
    CALL(SCIPcreateConsBasicAnd(scip, &c, ("and" + std::to_string(i)).c_str(),
                                w[i], 2, operands));
    CALL(SCIPaddCons(scip, c));
    CALL(SCIPreleaseCons(scip, &c));
  }
  double theta = 1 - 5e-6;
  SCIP_CONS *quota = nullptr;
  SCIP_VAR *columns[] = {x[0], x[1], x[2], w[0], w[1]};
  double coefficients[] = {.125, .125, .125, .125, .125};
  CALL(SCIPcreateConsBasicLinear(scip, &quota, "quota", 5, columns,
                                 coefficients, -SCIPinfinity(scip),
                                 theta * .125));
  CALL(SCIPaddCons(scip, quota));
  SCIP_VAR *wideInteger = nullptr;
  CALL(SCIPcreateVarBasic(scip, &wideInteger, "wide_integer", -1, 2, 0,
                          SCIP_VARTYPE_INTEGER));
  CALL(SCIPaddVar(scip, wideInteger));
  SCIP_CONS *cover = nullptr;
  CALL(SCIPcreateConsBasicSetcover(scip, &cover, "cover", 3, x.data()));
  CALL(SCIPaddCons(scip, cover));
  bool missing = false;
  try { leaf(nullptr); } catch (const Refuse &) { missing = true; }
  assert(missing);
  missing = false;
  try { leaf(x[0]); } catch (const Refuse &) { missing = true; }
  assert(missing); // Original variable has no transformed incidence yet.
  // Existing source names cannot be reused by the new continuous columns.
  int serial = 0;
  std::string name = uniqueName(scip, true, serial);
  SCIP_VAR *collision = nullptr;
  CALL(SCIPcreateVarBasic(scip, &collision, name.c_str(), 0, 1, 0,
                          SCIP_VARTYPE_CONTINUOUS));
  CALL(SCIPaddVar(scip, collision));
  serial = 0;
  assert(uniqueName(scip, true, serial) != name);
  CALL(SCIPreleaseVar(scip, &collision));
  CALL(SCIPtransformProb(scip));
  SCIP_VAR *twide = nullptr;
  CALL(SCIPgetTransformedVar(scip, wideInteger, &twide));
  bool wideRefused = false;
  try { leaf(twide); } catch (const Refuse &) { wideRefused = true; }
  assert(wideRefused);
  std::vector<SCIP_VAR *> tx(3);
  for (int i = 0; i < 3; ++i)
    CALL(SCIPgetTransformedVar(scip, x[i], &tx[i]));
  SCIP_VAR *negated = nullptr;
  CALL(SCIPgetNegatedVar(scip, tx[0], &negated));
  auto aliases = tx;
  aliases.push_back(negated);
  Axes identities(aliases);
  auto alias = identities.get(negated);
  assert(alias.index == 0 && alias.sign == -1 && alias.constant == 1);
  SCIP_SOL *sol = nullptr;
  CALL(SCIPcreateSol(scip, &sol, nullptr));
  CALL(SCIPsetSolVal(scip, sol, tx[0], 1 - .5e-6));
  SCIP_Bool feasible = FALSE;
  CALL(SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
  assert(feasible);
  Source source;
  source.n = 3;
  source.a = {1, 0, .5, 0, 1, .5, .5, .5, 1};
  source.selected = {true, true, true};
  source.side = rational(theta);
  Q e = rational(SCIPfeastol(scip)) + Q(128, Int(1) << 52);
  assert(nativeRadius(scip) == e);
  double lpFactor;
  CALL(SCIPgetRealParam(scip, "numerics/lpfeastolfactor", &lpFactor));
  CALL(SCIPsetRealParam(scip, "numerics/lpfeastolfactor", .25));
  assert(nativeRadius(scip) == e);
  CALL(SCIPsetRealParam(scip, "numerics/lpfeastolfactor", lpFactor));
  Budget budget(10);
  auto certificate = nativeCertificate(scip, source, tx, "quota", e, budget);
  auto missingSource = source;
  missingSource.selected.pop_back();
  missing = false;
  try { nativeCertificate(scip, missingSource, tx, "quota", e, budget); }
  catch (const Refuse &) { missing = true; }
  assert(missing);
  SCIP_VAR *tw = nullptr;
  CALL(SCIPgetTransformedVar(scip, w[0], &tw));
  assert(SCIPvarIsBinary(tw) && SCIPvarGetType(tw) == SCIP_VARTYPE_CONTINUOUS);
  bool weakSelector = false;
  try { leaf(tw); } catch (const Refuse &) { weakSelector = true; }
  assert(weakSelector);
  assert(certificate.ands == 2);
  assert(certificate.gamma >= rational(5e-6));
  assert(Q(1) > source.side + e);
  assert(Q(1) <= source.side + certificate.gamma);
  // All stored coefficients need no LP cleanup; zero must remain exact zero.
  SCIP_CONS *tquota = nullptr;
  CALL(SCIPgetTransformedCons(scip, quota, &tquota));
  auto row = readRow(scip, tquota);
  Q slack = nativeSlack(scip, row, false, e, budget);
  assert(slack >= e && slack < Q(2, 1000000));
  SCIP_CONS *tcover = nullptr;
  CALL(SCIPgetTransformedCons(scip, cover, &tcover));
  CALL(SCIPsetSolVal(scip, sol, tx[0], 1));
  CALL(SCIPsetSolVal(scip, sol, tx[1], -.75e-6));
  CALL(SCIPsetSolVal(scip, sol, tx[2], -.75e-6));
  CALL(SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
  assert(feasible); // Full sum is below 1-feastol; checker stops at x0.
  auto covering = readRow(scip, tcover);
  assert(nativeSlack(scip, covering, true, e, budget) >= 4 * e);
  // An exact Boolean polynomial certificate needs non-greedy mass allocation:
  // r0+r1-r0*r1-r0*r2 is paid by assigning (0,1) to 1 and (0,2) to 0.
  Difference difference(3);
  difference.term(0, -1, 1);
  difference.term(1, -1, 1);
  difference.term(0, 1, -1);
  difference.term(0, 2, -1);
  assert(difference.residual(budget) == 0);
  difference.term(-1, -1, -.25);
  assert(difference.residual(budget) == Q(1, 4));
  DeepData refused;
  refused.source = source;
  refused.variables = tx;
  refused.captured = true;
  refused.seconds = 1.25;
  for (auto v : refused.variables)
    CALL(SCIPcaptureVar(scip, v));
  int variables = SCIPgetNVars(scip), constraints = SCIPgetNConss(scip);
  CALL(clear(scip, refused));
  assert(refused.variables.empty() && refused.source.a.empty() &&
         !refused.captured);
  assert(refused.seconds == 1.25 && SCIPgetNVars(scip) == variables &&
         SCIPgetNConss(scip) == constraints);
  CALL(SCIPfreeSol(scip, &sol));
  CALL(SCIPreleaseCons(scip, &quota));
  CALL(SCIPreleaseCons(scip, &cover));
  CALL(SCIPreleaseVar(scip, &wideInteger));
  for (auto &v : x)
    CALL(SCIPreleaseVar(scip, &v));
  for (auto &v : w)
    CALL(SCIPreleaseVar(scip, &v));
  CALL(SCIPfree(&scip));
  std::cout << "PASS actual gcd-scaled native acceptance, weak ANDs, exact "
               "allocation\n";
}
