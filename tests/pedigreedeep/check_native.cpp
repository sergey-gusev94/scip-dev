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
