/* Native original-row adapter tests. This includes the implementation, as the
 * existing SCIP white-box unit tests do, without adding a public solver API. */
#include "scip/scip.h"
#include "scip/scip_nlpi.h"
#include "scip/scip_var.h"
#include "scip/pub_var.h"
#include <string>
#include <vector>
// Control the untrusted numerical proposal. The zero-margin publication test
// also supplies a valid zero certificate; all other checks use the real kernel.
static bool fixedProposal = false;
static bool proposalWitness = false;
static bool zeroProposal = false;
static int fixedNlpCalls = 0;
static SCIP_DECL_NLPISOLVE(testNlpSolve) {
  if (fixedProposal) {
    ++fixedNlpCalls;
    if (param.lobjlimit != SCIP_REAL_MAX) return SCIP_ERROR;
  }
  return fixedProposal ? SCIP_OKAY
                       : SCIPsolveNlpiParam(scip, nlpi, problem, param);
}
static SCIP_DECL_NLPIGETSOLUTION(testNlpSolution) {
  if (!fixedProposal)
    return SCIPgetNlpiSolution(scip, nlpi, problem, primalvalues,
                               consdualvalues, varlbdualvalues, varubdualvalues,
                               objval);
  static std::vector<double> duals;
  duals.assign(SCIPgetNOrigConss(scip), zeroProposal ? 0. : 1.);
  if (!zeroProposal) duals[0] = duals[1] = .5;
  static std::vector<double> point;
  point.resize(SCIPgetNOrigVars(scip));
  for (int i = 0; i < SCIPgetNOrigVars(scip); ++i) {
    std::string name = SCIPvarGetName(SCIPgetOrigVars(scip)[i]);
    point[i] = name == "e" || name == "g" || name == "y" ? 1. : 0.;
  }
  if (primalvalues)
    *primalvalues = proposalWitness ? point.data() : nullptr;
  if (consdualvalues)
    *consdualvalues = duals.data();
  if (varlbdualvalues)
    *varlbdualvalues = nullptr;
  if (varubdualvalues)
    *varubdualvalues = nullptr;
  if (objval)
    *objval = 0;
  return SCIP_OKAY;
}
#include "scip/chordal_shor.hpp"
using namespace chordalshor;
static Certificate checkForNativeTest(
    const Model &model, std::vector<R> lambda, const std::vector<R> &diagonal,
    Budget &budget, bool feasibility, const std::vector<Interval> &bounds,
    const std::vector<std::pair<R, R>> &norms, const std::vector<R> &allowances) {
  auto cert = chordalshor::check(model, lambda, diagonal, budget, feasibility,
                                bounds, norms, allowances);
  if (zeroProposal) {
    if (!feasibility ||
        std::any_of(lambda.begin(), lambda.end(), [](const R &x) { return x != 0; }) ||
        std::any_of(diagonal.begin(), diagonal.end(), [](const R &x) { return x != 0; }))
      throw std::runtime_error("zero-certificate test needs a zero residual");
    // With all multipliers zero, the weighted residual is identically zero
    // on the actual model. Its exact zero certificate is valid; the ordinary
    // factor recipe loses a small positive shift. Supply zero here to test
    // execChordal's strict publication condition independently of that padding.
    cert = {0, 0};
  }
  return cert;
}
// The optimized-build macro form of SCIPconsIsChecked reads cons->check,
// which the rename below would break; use the exported function instead.
#include "scip/pub_cons.h"
#undef SCIPconsIsChecked
#define check checkForNativeTest
#define SCIPsolveNlpiParam testNlpSolve
#define SCIPgetNlpiSolution testNlpSolution
#include "scip/relax_chordalshor.cpp"
#undef check
#undef SCIPsolveNlpiParam
#undef SCIPgetNlpiSolution
#include "scip/scipdefplugins.h"
#include <boost/multiprecision/cpp_dec_float.hpp>
#include <iostream>
#include <stdexcept>
static void ok(SCIP_RETCODE code) {
  if (code != SCIP_OKAY)
    throw std::runtime_error("SCIP test API");
}
static void row(SCIP *scip, const char *name, const char *text, double lhs,
                double rhs) {
  SCIP_EXPR *expr = nullptr;
  SCIP_CONS *cons = nullptr;
  ok(SCIPparseExpr(scip, &expr, text, nullptr, nullptr, nullptr));
  ok(SCIPcreateConsBasicNonlinear(scip, &cons, name, expr, lhs, rhs));
  ok(SCIPaddCons(scip, cons));
  ok(SCIPreleaseCons(scip, &cons));
  ok(SCIPreleaseExpr(scip, &expr));
}
// Builds the network in a new SCIP instance, or in scip if given.
static SCIP *network(double gap, bool epigraph = false, double normscale = 1.,
                     SCIP *scip = nullptr) {
  if (scip == nullptr) {
    ok(SCIPcreate(&scip));
    ok(SCIPincludeDefaultPlugins(scip));
  }
  ok(SCIPcreateProbBasic(scip, "native-phasor-contract"));
  const char *names[] = {"e", "f", "g", "h", "y", "t"};
  for (int i = 0; i < (epigraph ? 6 : 5); ++i) {
    SCIP_VAR *v = nullptr;
    ok(SCIPcreateVarBasic(
        scip, &v, names[i],
        i == 4 ? 1 + gap : (i == 5 ? -SCIPinfinity(scip) : -2),
        i == 5 ? SCIPinfinity(scip) : (i == 4 ? 4 : 2),
        i == (epigraph ? 5 : 4) ? 1 : 0, SCIP_VARTYPE_CONTINUOUS));
    ok(SCIPaddVar(scip, v));
    ok(SCIPreleaseVar(scip, &v));
  }
  std::string norm = std::to_string(normscale) + "*(<e>^2+<f>^2)";
  if (normscale == 1e-12)
    norm = "1e-12*(<e>^2+<f>^2)";
  row(scip, "norm-a", norm.c_str(), -SCIPinfinity(scip), normscale);
  row(scip, "norm-b", "<g>^2+<h>^2", -SCIPinfinity(scip), 1);
  row(scip, "flow", "<y>-<e>*<g>-<f>*<h>", 0, 0);
  if (epigraph) {
    row(scip, "cost", "<y>^2-<t>", -SCIPinfinity(scip), 0);
    ok(SCIPaddOrigObjoffset(scip, 3.));
  }
  return scip;
}
static int cutoffs = 0;
static SCIP_DECL_RELAXEXEC(testCutoff) {
  Original source;
  Budget b(10);
  capture(scip, source, b);
  recognize(source, b);
  auto d = acceptance(scip, source, b);
  auto c =
      check(source.model, std::vector<R>(source.model.rows.size(), 1),
            std::vector<R>(2, R(-1) / 2), b, true, d.bounds, d.norms, d.errors);
  *result = SCIP_DIDNOTRUN;
  if (c.value > 0 && !feasibleWitness(scip, source, {})) {
    *result = SCIP_CUTOFF;
    ++cutoffs;
  }
  return SCIP_OKAY;
}
static SCIP_DECL_RELAXEXEC(testNativeBound) {
  // The native LP also proves y >= 1 in network(0). Keep this stronger bound
  // when chordal's acceptance padding gives a slightly smaller certificate.
  *lowerbound = 1.;
  *result = SCIP_SUCCESS;
  return SCIP_OKAY;
}
static SCIP_DECL_RELAXEXEC(insertWitness) {
  *result = SCIP_DIDNOTRUN;
  if (SCIPgetBestSol(scip)) return SCIP_OKAY;
  SCIP_SOL *sol = nullptr;
  SCIP_Bool stored = FALSE;
  SCIP_CALL(SCIPcreateOrigSol(scip, &sol, nullptr));
  for (int i = 0; i < SCIPgetNOrigVars(scip); ++i) {
    auto var = SCIPgetOrigVars(scip)[i];
    std::string name = SCIPvarGetName(var);
    SCIP_CALL(SCIPsetSolVal(scip, sol, var,
        name == "e" || name == "g" || name == "y" ? 1. : 0.));
  }
  SCIP_CALL(SCIPtrySolFree(scip, &sol, FALSE, FALSE, TRUE, TRUE, TRUE, &stored));
  return stored ? SCIP_OKAY : SCIP_ERROR;
}
static void infeasibilityTests() {
  auto must = [](bool v) { if (!v) throw std::runtime_error("infeasibility route"); };
  for (int mode = 0; mode < 7; ++mode) {
    bool epi = mode == 1 || mode == 2;
    double gap = mode < 2 || mode == 5 ? .05 : mode == 3 ? 5e-7 : 0.;
    SCIP *scip = network(gap, epi);
    fixedProposal = true;
    proposalWitness = mode == 4;
    // Zero multipliers give an exact zero margin, even after allowances. No
    // primal point is supplied: only the strict cutoff comparison can veto it.
    zeroProposal = mode == 6;
    fixedNlpCalls = 0;
    if (mode == 0) {
      ok(SCIPsetObjsense(scip, SCIP_OBJSENSE_MAXIMIZE));
      ok(SCIPaddOrigObjoffset(scip, 1000.25));
    }
    if (mode == 4) {
      // A feasible NLP point must bypass this unbounded unused coordinate,
      // which would otherwise make acceptance() refuse.
      SCIP_VAR *unused = nullptr;
      ok(SCIPcreateVarBasic(scip, &unused, "unused", -SCIPinfinity(scip),
                            SCIPinfinity(scip), 0., SCIP_VARTYPE_CONTINUOUS));
      ok(SCIPaddVar(scip, unused));
      ok(SCIPreleaseVar(scip, &unused));
    }
    if (mode == 5) ok(SCIPsetObjlimit(scip, 1e9));
    ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/enabled", TRUE));
    ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/dualbarrier", FALSE));
    ok(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
    ok(SCIPsetIntParam(scip, "propagating/maxroundsroot", 0));
    ok(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
    ok(SCIPsetLongintParam(scip, "limits/nodes", 1));
    ok(SCIPsetRealParam(scip, "limits/time", 60));
    ok(SCIPsolve(scip));
    auto data = reinterpret_cast<Plugin *>(
        SCIPrelaxGetData(SCIPfindRelax(scip, "chordalshor")));
    must(data->attempted && data->acted == (mode < 2));
    must(fixedNlpCalls == (mode == 5 ? 0 : 1));
    must(!data->original && data->seconds < data->grant);
    if (mode < 2) must(SCIPgetStatus(scip) == SCIP_STATUS_INFEASIBLE);
    if (mode == 4) must(data->refusal == "feasible NLP witness");
    if (mode == 5) must(data->refusal == "objective limit prevents infeasibility claim");
    if (mode == 6) must(data->refusal == "no positive accepted-point infeasibility margin");
    ok(SCIPfree(&scip));
  }
  // A previously accepted point must stop even the proposal solve.
  SCIP *scip = network(0);
  ok(SCIPchgVarObj(scip, SCIPfindVar(scip, "y"), -1.));
  ok(SCIPchgVarLb(scip, SCIPfindVar(scip, "y"), -SCIPinfinity(scip)));
  SCIP_RELAX *driver = nullptr;
  ok(SCIPincludeRelaxBasic(scip, &driver, "witness-insertion-test",
      "known original-model feasible point", 1000, 0, insertWitness, nullptr));
  fixedNlpCalls = 0;
  ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/enabled", TRUE));
  ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/dualbarrier", FALSE));
  ok(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
  ok(SCIPsetIntParam(scip, "propagating/maxroundsroot", 0));
  ok(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
  ok(SCIPsetLongintParam(scip, "limits/nodes", 1));
  ok(SCIPsolve(scip));
  auto data = reinterpret_cast<Plugin *>(
      SCIPrelaxGetData(SCIPfindRelax(scip, "chordalshor")));
  must(data->attempted && !data->acted && fixedNlpCalls == 0);
  must(data->refusal == "existing feasible witness");
  ok(SCIPfree(&scip));
  fixedProposal = proposalWitness = zeroProposal = false;
}
static void trigTest() {
  if (trigUlpLimit("2.34") != 4 || trigUlpLimit("2.39") != 4 ||
      trigUlpLimit("2.35") != 0)
    throw std::runtime_error("runtime libm policy");
  if (!trigPremise())
    return;
  int ulps = 0;
#if defined(__GLIBC__) && defined(__x86_64__)
  ulps = trigUlpLimit(gnu_get_libc_version());
#endif
  using D = boost::multiprecision::cpp_dec_float_100;
  SCIP *scip = nullptr;
  ok(SCIPcreate(&scip));
  ok(SCIPincludeDefaultPlugins(scip));
  ok(SCIPcreateProbBasic(scip, "native-trig-premise"));
  SCIP_VAR *angle = nullptr;
  ok(SCIPcreateVarBasic(scip, &angle, "angle", -16, 16, 0,
                        SCIP_VARTYPE_CONTINUOUS));
  ok(SCIPaddVar(scip, angle));
  SCIP_SOL *sol = nullptr;
  ok(SCIPcreateOrigSol(scip, &sol, nullptr));
  for (int kind = 0; kind < 3; ++kind) {
    SCIP_EXPR *expr = nullptr;
    ok(SCIPparseExpr(scip, &expr,
                     kind == 2 ? "<angle>^2"
                     : kind    ? "cos(<angle>)"
                               : "sin(<angle>)",
                     nullptr, nullptr, nullptr));
    for (int k = -1024; k <= 1024; ++k) {
      double x = k * 16. / 1024.;
      if (k % 2)
        x = k * .261 / 1024.;
      ok(SCIPsetSolVal(scip, sol, angle, x));
      ok(SCIPevalExpr(scip, expr, sol, 0));
      double actual = SCIPexprGetEvalValue(expr);
      D expected = kind == 2 ? D(D(x) * D(x))
                   : kind    ? D(cos(D(x)))
                             : D(sin(D(x)));
      double ref = abs(expected).convert_to<double>();
      double ulp =
          std::nextafter(ref, std::numeric_limits<double>::infinity()) - ref;
      if (abs(D(actual) - expected) > ulps * D(ulp))
        throw std::runtime_error("native trig premise failed");
    }
    ok(SCIPreleaseExpr(scip, &expr));
  }
  ok(SCIPfreeSol(scip, &sol));
  ok(SCIPreleaseVar(scip, &angle));
  ok(SCIPfree(&scip));
}
static void moreNative() {
  auto must = [](bool v) {
    if (!v)
      throw std::runtime_error("native allowance regression");
  };
  // Unchecked, local and modifiable constraints cannot be premises.
  for (int flag = 0; flag < 4; ++flag) {
    SCIP *scip = network(.05);
    auto cons = SCIPfindCons(scip, "norm-a");
    if (flag == 0)
      ok(SCIPsetConsChecked(scip, cons, FALSE));
    if (flag == 1)
      ok(SCIPsetConsEnforced(scip, cons, FALSE));
    if (flag == 2)
      ok(SCIPsetConsLocal(scip, cons, TRUE));
    if (flag == 3)
      ok(SCIPsetConsModifiable(scip, cons, TRUE));
    bool refused = false;
    try {
      Original x;
      Budget b(10);
      capture(scip, x, b);
    } catch (const Refusal &) {
      refused = true;
    }
    must(refused);
    ok(SCIPfree(&scip));
  }
  SCIP *scip = network(0);
  Original x;
  Budget b(10);
  capture(scip, x, b);
  recognize(x, b);
  auto d = acceptance(scip, x, b);
  int y = x.index.at(SCIPfindVar(scip, "y"));
  must(d.bounds[y].lo.value < 1 && d.bounds[y].hi.value > 4);
  double eps = .5 * SCIPfeastol(scip);
  must(feasibleWitness(scip, x, {1, 0, 1 - eps, 0, 1 - eps}));
  must(d.bounds[y].lo.value <= exact(1 - eps));
  // Norm gamma and the positive row allowance both enlarge the interval.
  must(d.norms[0].second > 1 + 2 * exact(SCIPfeastol(scip)));
  row(scip, "singleton", "<y>", 1, 1);
  Original z;
  Budget bz(10);
  capture(scip, z, bz);
  recognize(z, bz);
  auto dz = acceptance(scip, z, bz);
  must(dz.bounds[y].lo.value <= exact(1. - .5 * SCIPfeastol(scip)) &&
       dz.bounds[y].hi.value >= exact(1. + .5 * SCIPfeastol(scip)));
  must(feasibleWitness(scip, z, {1, 0, 1 - eps, 0, 1 - eps}));
  ok(SCIPfree(&scip));
  // A free flow's outer box must include the flow-row allowance, beyond
  // the expanded norm-only product bound.
  scip = network(0);
  ok(SCIPchgVarLb(scip, SCIPfindVar(scip, "y"), -SCIPinfinity(scip)));
  ok(SCIPchgVarUb(scip, SCIPfindVar(scip, "y"), SCIPinfinity(scip)));
  Original flow;
  Budget fb(10);
  capture(scip, flow, fb);
  recognize(flow, fb);
  auto fd = acceptance(scip, flow, fb);
  must(fd.bounds[y].hi.value > 2 * fd.norms[0].second);
  double q = std::sqrt(1 + eps);
  must(feasibleWitness(scip, flow, {q, 0, 1, 0, q + eps / 2}));
  // A lower norm row must permit its native absolute tolerance.
  row(scip, "norm-lower", "<e>^2+<f>^2", 1, SCIPinfinity(scip));
  Original lower;
  Budget lb(10);
  capture(scip, lower, lb);
  recognize(lower, lb);
  auto ld = acceptance(scip, lower, lb);
  double v = std::sqrt(1. - .5 * SCIPfeastol(scip));
  must(ld.norms[0].first <= exact(v) * exact(v));
  must(feasibleWitness(scip, lower, {v, 0, 1, 0, v}));
  ok(SCIPfree(&scip));
  scip = network(0, true);
  Original epi;
  Budget eb(10);
  capture(scip, epi, eb);
  recognize(epi, eb);
  auto ed = acceptance(scip, epi, eb);
  int t = epi.index.at(SCIPfindVar(scip, "t"));
  must(ed.epigraph >= 0 && ed.bounds[t].lo.value == 0 &&
       ed.bounds[t].hi.value == 0 && ed.errors[ed.epigraph] == 0);
  must(feasibleWitness(scip, epi, {1, 0, 1, 0, 1, 1 - eps}));
  ok(SCIPfree(&scip));
  // Projection is allowed only when every retained row is independent of t.
  scip = network(0, true);
  row(scip, "coupled-auxiliary", "<t>-<y>", 0, SCIPinfinity(scip));
  bool auxiliaryRefused = false;
  try {
    Original coupled;
    Budget cb(10);
    capture(scip, coupled, cb);
    recognize(coupled, cb);
    acceptance(scip, coupled, cb);
  } catch (const Refusal &) {
    auxiliaryRefused = true;
  }
  must(auxiliaryRefused);
  ok(SCIPfree(&scip));
  scip = network(0);
  for (const char *name : {"theta", "alpha"}) {
    SCIP_VAR *v = nullptr;
    ok(SCIPcreateVarBasic(scip, &v, name, -1, 1, 0, SCIP_VARTYPE_CONTINUOUS));
    ok(SCIPaddVar(scip, v));
    ok(SCIPreleaseVar(scip, &v));
  }
  row(scip, "trig", "cos(<theta>-<alpha>)", -SCIPinfinity(scip), 1);
  Original tr;
  Budget tb(10);
  capture(scip, tr, tb);
  auto maj = majorantSource(scip, tr.sources.back(), tr, tr.declared, -1, tb);
  must(exact(maj.error.b) >= R(4) / (cpp_int(1) << 52));
  auto allowanceValue =
      allowance(scip, tr.sources.back(), tr, tr.declared, -1, tb);
  R tau =
      exact(up(SCIPfeastol(scip) + SCIPepsilon(scip) + std::ldexp(1., -40)));
  must(exact(allowanceValue.b) >=
       tau / (1 - tau) * (1 + exact(maj.terms.b)) + exact(maj.error.b));
  row(scip, "square-error", "<theta>^2", -SCIPinfinity(scip), 1);
  Original sq;
  Budget sqb(10);
  capture(scip, sq, sqb);
  auto sqm = majorantSource(scip, sq.sources.back(), sq, sq.declared, -1, sqb);
  must(exact(sqm.error.b) >= R(2) / (cpp_int(1) << 53));
  row(scip, "bad-trig", "cos(2*<theta>-2*<alpha>)", -SCIPinfinity(scip), 1);
  bool refused = false;
  try {
    Original z;
    Budget b(10);
    capture(scip, z, b);
  } catch (const Refusal &) {
    refused = true;
  }
  must(refused);
  ok(SCIPfree(&scip));
  scip = network(0);
  row(scip, "concave", "-<y>^2", -SCIPinfinity(scip), 1);
  refused = false;
  try {
    Original z;
    Budget b(10);
    capture(scip, z, b);
    recognize(z, b);
  } catch (const Refusal &) {
    refused = true;
  }
  must(refused);
  ok(SCIPfree(&scip));
  scip = network(0);
  SCIP_CONS *repeated = nullptr;
  SCIP_VAR *vars[] = {SCIPfindVar(scip, "y"), SCIPfindVar(scip, "y")};
  double coefs[] = {1, 1};
  ok(SCIPcreateConsBasicLinear(scip, &repeated, "repeated", 2, vars, coefs,
                               -SCIPinfinity(scip), 2));
  ok(SCIPaddCons(scip, repeated));
  refused = false;
  try {
    Original z;
    Budget b(10);
    capture(scip, z, b);
  } catch (const Refusal &) {
    refused = true;
  }
  must(refused);
  ok(SCIPreleaseCons(scip, &repeated));
  ok(SCIPfree(&scip));
  fixedProposal = true;
  // The infeasibility-only route must preserve a stronger native bound.
  scip = network(0);
  SCIP_RELAX *native = nullptr;
  ok(SCIPincludeRelaxBasic(scip, &native, "native-bound-test",
                           "stronger native bound", 1000, 0, testNativeBound,
                           nullptr));
  ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/enabled", TRUE));
  ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/dualbarrier", FALSE));
  ok(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
  ok(SCIPsetIntParam(scip, "propagating/maxroundsroot", 0));
  ok(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
  ok(SCIPsetLongintParam(scip, "limits/nodes", 1));
  ok(SCIPsetRealParam(scip, "limits/time", 60));
  ok(SCIPsolve(scip));
  auto plugin = reinterpret_cast<Plugin *>(
      SCIPrelaxGetData(SCIPfindRelax(scip, "chordalshor")));
  must(plugin->attempted && !plugin->acted);
  must(SCIPgetDualbound(scip) == 1.);
  ok(SCIPfree(&scip));
  // A finite objective limit must not enable the objective-free claim.
  scip = network(.05);
  ok(SCIPsetObjlimit(scip, 1e9));
  ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/enabled", TRUE));
  ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/dualbarrier", FALSE));
  ok(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
  ok(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
  ok(SCIPsetIntParam(scip, "propagating/maxroundsroot", 0));
  ok(SCIPsetRealParam(scip, "limits/time", 60));
  ok(SCIPsetLongintParam(scip, "limits/nodes", 1));
  ok(SCIPsolve(scip));
  plugin = reinterpret_cast<Plugin *>(
      SCIPrelaxGetData(SCIPfindRelax(scip, "chordalshor")));
  must(plugin->attempted && !plugin->acted);
  ok(SCIPfree(&scip));
  fixedProposal = false;
}
// A feasible chain of n buses. Its n - 1 flow rows are the model rows, and the
// norm rows give n diagonals.
static SCIP *chain(int n) {
  SCIP *scip = nullptr;
  ok(SCIPcreate(&scip));
  ok(SCIPincludeDefaultPlugins(scip));
  ok(SCIPcreateProbBasic(scip, "native-phasor-chain"));
  for (int i = 0; i < n; ++i)
    for (const char *p : {"e", "f", "y"}) {
      if (*p == 'y' && i == n - 1)
        continue;
      SCIP_VAR *v = nullptr;
      std::string name = p + std::to_string(i);
      ok(SCIPcreateVarBasic(scip, &v, name.c_str(), *p == 'y' ? 1 : -2,
                            *p == 'y' ? 4 : 2, *p == 'y' ? 1 : 0,
                            SCIP_VARTYPE_CONTINUOUS));
      ok(SCIPaddVar(scip, v));
      ok(SCIPreleaseVar(scip, &v));
    }
  for (int i = 0; i < n; ++i) {
    std::string a = std::to_string(i), b = std::to_string(i + 1);
    row(scip, ("norm" + a).c_str(), ("<e" + a + ">^2+<f" + a + ">^2").c_str(),
        -SCIPinfinity(scip), 1);
    if (i < n - 1)
      row(scip, ("flow" + a).c_str(),
          ("<y" + a + ">-<e" + a + ">*<e" + b + ">-<f" + a + ">*<f" + b + ">").c_str(), 0, 0);
  }
  return scip;
}
// Collects SCIP's info messages, to read the stage's log line.
static std::string infoLog;
static SCIP_DECL_MESSAGEINFO(collectInfo) {
  (void)messagehdlr, (void)file;
  infoLog += msg;
}
static void collectOutput(SCIP *scip) {
  SCIP_MESSAGEHDLR *hdlr = nullptr;
  ok(SCIPmessagehdlrCreate(&hdlr, FALSE, nullptr, FALSE, nullptr, nullptr,
                           collectInfo, nullptr, nullptr));
  ok(SCIPsetMessagehdlr(scip, hdlr));
  ok(SCIPmessagehdlrRelease(&hdlr));
  infoLog.clear();
}
// The dual barrier stage runs before the NLP proposal, keeps the vetoes, and
// falls through to the NLP proposal when it does not certify.
static void dualBarrierTests() {
  auto must = [](bool v) { if (!v) throw std::runtime_error("dual barrier route"); };
  for (int mode = 0; mode < 3; ++mode) {
    SCIP *scip = network(mode == 1 ? 0. : .05);
    fixedProposal = true;
    fixedNlpCalls = 0;
    if (mode == 2) ok(SCIPsetObjlimit(scip, 1e9));
    ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/enabled", TRUE));
    ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/dualbarrier", TRUE));
    ok(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
    ok(SCIPsetIntParam(scip, "propagating/maxroundsroot", 0));
    ok(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
    ok(SCIPsetLongintParam(scip, "limits/nodes", 1));
    ok(SCIPsetRealParam(scip, "limits/time", 60));
    ok(SCIPsolve(scip));
    auto data = reinterpret_cast<Plugin *>(
        SCIPrelaxGetData(SCIPfindRelax(scip, "chordalshor")));
    must(data->attempted && data->acted == (mode == 0));
    must(fixedNlpCalls == (mode == 1 ? 1 : 0)); // a certificate skips the NLP
    if (mode == 0) must(SCIPgetStatus(scip) == SCIP_STATUS_INFEASIBLE);
    if (mode == 1) must(data->refusal == "no positive accepted-point infeasibility margin");
    if (mode == 2) must(data->refusal == "objective limit prevents infeasibility claim");
    ok(SCIPfree(&scip));
  }
  // The proposal itself: strictly dual feasible, a positive exact margin on the
  // infeasible network and none on the feasible one.
  for (double gap : {.05, 0.}) {
    SCIP *scip = network(gap);
    Original source;
    Budget b(10);
    capture(scip, source, b);
    recognize(source, b);
    auto d = acceptance(scip, source, b);
    BarrierResult bar;
    dualBarrier(source.model, d, 10, bar);
    auto c = check(source.model, bar.lambda, bar.diagonal, b, true, d.bounds,
                   d.norms, d.errors);
    must(bar.steps <= 50 && (c.value > 0) == (gap > 0) && (bar.margin > 1) == (gap > 0));
    // A spent time cap refuses before the first step and proposes nothing.
    BarrierResult late;
    std::string reason;
    try {
      dualBarrier(source.model, d, 0., late);
    } catch (const Refusal &e) {
      reason = e.what();
    }
    must(reason == "dual barrier time cap after 0 steps" && late.lambda.empty());
    ok(SCIPfree(&scip));
  }
  // Above 1000 multipliers and diagonals the stage refuses at once and the NLP
  // proposal still runs.
  SCIP *scip = chain(501);
  {
    Original source;
    Budget b(10);
    capture(scip, source, b);
    recognize(source, b);
    must(source.model.rows.size() + source.model.norms.size() > 1000);
  }
  collectOutput(scip);
  fixedNlpCalls = 0;
  ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/enabled", TRUE));
  ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/dualbarrier", TRUE));
  ok(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
  ok(SCIPsetIntParam(scip, "propagating/maxroundsroot", 0));
  ok(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
  ok(SCIPsetLongintParam(scip, "limits/nodes", 1));
  ok(SCIPsetRealParam(scip, "limits/time", 60));
  ok(SCIPsolve(scip));
  auto data = reinterpret_cast<Plugin *>(
      SCIPrelaxGetData(SCIPfindRelax(scip, "chordalshor")));
  must(data->applicable && data->attempted && !data->acted && fixedNlpCalls == 1);
  must(infoLog.find("[chordalshor] dual barrier steps=0 margin=-inf: dual barrier size\n") !=
       std::string::npos);
  ok(SCIPfree(&scip));
  // Both switches are on by default.
  scip = network(.05);
  SCIP_Bool enabled = FALSE, barrier = FALSE;
  ok(SCIPgetBoolParam(scip, "relaxing/chordalshor/enabled", &enabled));
  ok(SCIPgetBoolParam(scip, "relaxing/chordalshor/dualbarrier", &barrier));
  must(enabled && barrier);
  // The stage switch alone does nothing: the feature stays off.
  collectOutput(scip);
  fixedNlpCalls = 0;
  ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/enabled", FALSE));
  ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/dualbarrier", TRUE));
  ok(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
  ok(SCIPsetIntParam(scip, "propagating/maxroundsroot", 0));
  ok(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
  ok(SCIPsetLongintParam(scip, "limits/nodes", 1));
  ok(SCIPsetRealParam(scip, "limits/time", 60));
  ok(SCIPsolve(scip));
  data = reinterpret_cast<Plugin *>(
      SCIPrelaxGetData(SCIPfindRelax(scip, "chordalshor")));
  must(!data->applicable && !data->attempted && !data->acted && fixedNlpCalls == 0);
  // Other default plugins print their own marker lines; only this feature's count.
  must(infoLog.find("[chordalshor]") == std::string::npos &&
       infoLog.find("[feature] name=chordalshor ") == std::string::npos);
  ok(SCIPfree(&scip));
  fixedProposal = false;
}
// A heuristic that stores the known feasible point of network(0).
static SCIP_DECL_HEUREXEC(storeWitness) {
  (void)heur, (void)heurtiming, (void)nodeinfeasible;
  *result = SCIP_DIDNOTRUN;
  if (SCIPgetBestSol(scip)) return SCIP_OKAY;
  SCIP_SOL *sol = nullptr;
  SCIP_Bool stored = FALSE;
  SCIP_CALL(SCIPcreateOrigSol(scip, &sol, nullptr));
  for (int i = 0; i < SCIPgetNOrigVars(scip); ++i) {
    auto var = SCIPgetOrigVars(scip)[i];
    std::string name = SCIPvarGetName(var);
    SCIP_CALL(SCIPsetSolVal(scip, sol, var,
        name == "e" || name == "g" || name == "y" ? 1. : 0.));
  }
  SCIP_CALL(SCIPtrySolFree(scip, &sol, FALSE, FALSE, TRUE, TRUE, TRUE, &stored));
  *result = stored ? SCIP_FOUNDSOL : SCIP_DIDNOTFIND;
  return SCIP_OKAY;
}
// Records whether the attempt had run when the heuristics after the first root
// LP ran.
static bool attemptedAtHeuristics = true;
static SCIP_DECL_HEUREXEC(probeOrder) {
  (void)heur, (void)heurtiming, (void)nodeinfeasible;
  attemptedAtHeuristics = reinterpret_cast<Plugin *>(
      SCIPrelaxGetData(SCIPfindRelax(scip, "chordalshor")))->attempted;
  *result = SCIP_DIDNOTRUN;
  return SCIP_OKAY;
}
// Asks for a restart in the first presolving round of the first run, so the
// solve restarts before the root node.
static SCIP_DECL_PRESOLEXEC(askRestart) {
  (void)presol, (void)nrounds, (void)presoltiming, (void)nnewfixedvars,
      (void)nnewaggrvars, (void)nnewchgvartypes, (void)nnewchgbds,
      (void)nnewholes, (void)nnewdelconss, (void)nnewaddconss,
      (void)nnewupgdconss, (void)nnewchgcoefs, (void)nnewchgsides,
      (void)nfixedvars, (void)naggrvars, (void)nchgvartypes, (void)nchgbds,
      (void)naddholes, (void)ndelconss, (void)naddconss, (void)nupgdconss,
      (void)nchgcoefs, (void)nchgsides;
  *result = SCIP_DIDNOTFIND;
  if (SCIPgetNRuns(scip) == 1)
    SCIP_CALL(SCIPrestartSolve(scip));
  return SCIP_OKAY;
}
static int markers(const std::string &log, const char *text) {
  int count = 0;
  for (auto at = log.find(text); at != std::string::npos; at = log.find(text, at + 1))
    ++count;
  return count;
}
// The attempt runs in the first root separation round, after the heuristics
// that follow the first root LP.
static void deferralTests() {
  auto must = [](bool v, const char *what) {
    if (!v) throw std::runtime_error(std::string("deferred attempt: ") + what);
  };
  auto setup = [](SCIP *scip, long long nodes) {
    ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/enabled", TRUE));
    ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/dualbarrier", TRUE));
    ok(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
    ok(SCIPsetIntParam(scip, "propagating/maxroundsroot", 0));
    ok(SCIPsetLongintParam(scip, "limits/nodes", nodes));
    ok(SCIPsetRealParam(scip, "limits/time", 60));
  };
  auto plugin = [](SCIP *scip) {
    return reinterpret_cast<Plugin *>(
        SCIPrelaxGetData(SCIPfindRelax(scip, "chordalshor")));
  };
  fixedProposal = true;
  // Infeasible: the attempt follows those heuristics and cuts off the root.
  SCIP *scip = network(.05);
  SCIP_HEUR *heur = nullptr;
  ok(SCIPincludeHeurBasic(scip, &heur, "order-probe", "root heuristic order",
      'p', 0, 0, 0, 0, SCIP_HEURTIMING_DURINGLPLOOP, FALSE, probeOrder, nullptr));
  setup(scip, 1);
  fixedNlpCalls = 0;
  attemptedAtHeuristics = true;
  ok(SCIPsolve(scip));
  must(!attemptedAtHeuristics, "order");
  must(plugin(scip)->attempted && plugin(scip)->acted && fixedNlpCalls == 0,
       "root certificate");
  must(SCIPgetStatus(scip) == SCIP_STATUS_INFEASIBLE && SCIPgetNNodes(scip) == 1,
       "root status");
  ok(SCIPfree(&scip));
  // Feasible: a heuristic stores a point after the first root LP, so neither
  // the barrier nor the NLP proposal runs. Maximizing y keeps the root gap open.
  scip = network(0);
  ok(SCIPchgVarObj(scip, SCIPfindVar(scip, "y"), -1.));
  ok(SCIPincludeHeurBasic(scip, &heur, "witness-heuristic-test",
      "known original-model feasible point", 'w', 0, 0, 0, 0,
      SCIP_HEURTIMING_DURINGLPLOOP, FALSE, storeWitness, nullptr));
  collectOutput(scip);
  setup(scip, 1);
  fixedNlpCalls = 0;
  ok(SCIPsolve(scip));
  must(plugin(scip)->attempted && !plugin(scip)->acted && fixedNlpCalls == 0, "skip");
  must(plugin(scip)->refusal == "existing feasible witness", "skip reason");
  must(infoLog.find("[chordalshor] dual barrier") == std::string::npos, "no barrier");
  ok(SCIPfree(&scip));
  // Without root separation the attempt falls to the first node after the
  // root, and the certificate cuts off every later node.
  scip = network(.05);
  setup(scip, 100);
  ok(SCIPsetIntParam(scip, "separating/maxroundsroot", 0));
  fixedNlpCalls = 0;
  ok(SCIPsolve(scip));
  must(plugin(scip)->attempted && plugin(scip)->acted && fixedNlpCalls == 0,
       "node certificate");
  must(SCIPgetStatus(scip) == SCIP_STATUS_INFEASIBLE && SCIPgetNNodes(scip) > 1,
       "node status");
  ok(SCIPfree(&scip));
  // With the separator disabled the relaxator makes the attempt at the root.
  scip = network(.05);
  setup(scip, 1);
  ok(SCIPsetIntParam(scip, "separating/chordalshor-root/freq", -1));
  ok(SCIPsolve(scip));
  must(plugin(scip)->acted && SCIPgetStatus(scip) == SCIP_STATUS_INFEASIBLE &&
       SCIPgetNNodes(scip) == 1, "relaxator route");
  ok(SCIPfree(&scip));
  // A relaxator frequency of -1 turns the feature off: the separator makes no
  // attempt either.
  scip = network(.05);
  collectOutput(scip);
  setup(scip, 1);
  ok(SCIPsetIntParam(scip, "relaxing/chordalshor/freq", -1));
  fixedNlpCalls = 0;
  ok(SCIPsolve(scip));
  must(!plugin(scip)->attempted && fixedNlpCalls == 0 &&
       SCIPgetStatus(scip) != SCIP_STATUS_INFEASIBLE, "frequency -1");
  ok(SCIPfreeTransform(scip));
  must(infoLog.find("[chordalshor] dual barrier") == std::string::npos &&
       markers(infoLog, "[feature] name=chordalshor applicable=1 acted=0 ") == 1,
       "frequency -1 marker");
  ok(SCIPfree(&scip));
  // A certificate does not carry over to the next problem in the same
  // instance, even when that problem is transformed with the switch off and
  // the switch is turned on before it is solved.
  scip = network(.05);
  setup(scip, 1);
  ok(SCIPsolve(scip));
  must(plugin(scip)->acted && SCIPgetStatus(scip) == SCIP_STATUS_INFEASIBLE,
       "first problem");
  ok(SCIPfreeProb(scip));
  network(0, false, 1., scip);
  setup(scip, 1);
  ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/enabled", FALSE));
  ok(SCIPtransformProb(scip));
  ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/enabled", TRUE));
  ok(SCIPsolve(scip));
  must(!plugin(scip)->acted && SCIPgetStatus(scip) != SCIP_STATUS_INFEASIBLE,
       "no stale certificate");
  ok(SCIPfree(&scip));
  // A restart before the root node: the attempt runs in the second run and
  // the single marker reports the certificate.
  scip = network(.05);
  SCIP_PRESOL *presol = nullptr;
  ok(SCIPincludePresolBasic(scip, &presol, "restart-test", "asks for a restart",
                            0, -1, SCIP_PRESOLTIMING_FAST, askRestart, nullptr));
  collectOutput(scip);
  setup(scip, 1);
  ok(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE));
  ok(SCIPsetIntParam(scip, "presolving/maxrounds", 1));
  ok(SCIPsetIntParam(scip, "presolving/maxrestarts", -1)); // off sets 0
  ok(SCIPsetIntParam(scip, "presolving/restart-test/maxrounds", -1));
  ok(SCIPsolve(scip));
  must(SCIPgetNRuns(scip) == 2 && plugin(scip)->acted &&
       SCIPgetStatus(scip) == SCIP_STATUS_INFEASIBLE, "restart certificate");
  ok(SCIPfreeTransform(scip));
  must(markers(infoLog, "[feature] name=chordalshor ") == 1 &&
       markers(infoLog, "[feature] name=chordalshor applicable=1 acted=1 ") == 1,
       "restart marker");
  ok(SCIPfree(&scip));
  fixedProposal = false;
}
int main() {
  try {
    for (double gap : {0., 5e-7, .05}) {
      SCIP *scip = network(gap);
      Original source;
      Budget budget(10);
      capture(scip, source, budget);
      recognize(source, budget);
      auto domain = acceptance(scip, source, budget);
      std::vector<R> lam(source.model.rows.size(), 1), diagonal(2, R(-1) / 2);
      auto cert = check(source.model, lam, diagonal, budget, true,
                        domain.bounds, domain.norms, domain.errors);
      if ((cert.value > 0) != (gap == .05))
        return 1;
      // The native original-row validator accepts both boundary cases. The
      // feasible-witness veto must therefore override every proposed cutoff.
      if (gap != .05) {
        std::vector<double> x = {1, 0, 1, 0, 1 + gap / 2};
        // Original variable order is SCIP's native order, not a presumed order.
        for (std::size_t i = 0; i < source.variables.size(); ++i) {
          std::string name = SCIPvarGetName(source.variables[i]);
          x[i] =
              name == "e" || name == "g" ? 1 : (name == "y" ? 1 + gap / 2 : 0);
        }
        ok(SCIPtransformProb(scip));
        if (!feasibleWitness(scip, source, x))
          return 2;
      }
      ok(SCIPfree(&scip));
    }
    SCIP *scip = network(0, true);
    Original source;
    Budget b(10);
    capture(scip, source, b);
    recognize(source, b);
    auto d = acceptance(scip, source, b);
    if (d.epigraph < 0 || d.errors[d.epigraph] != 0)
      return 3;
    int auxiliary = source.index.at(SCIPfindVar(scip, "t"));
    if (d.bounds[auxiliary].lo.value != 0 || d.bounds[auxiliary].hi.value != 0)
      return 4;
    // The dummy coordinate is safe only after the projected row is removed
    // from f=0. Keep the exact checker and all remaining row allowances.
    std::vector<R> lam(source.model.rows.size(), 1);
    lam[d.epigraph] = 0;
    auto c = check(source.model, lam, std::vector<R>(2, R(-1)/2), b, true,
                   d.bounds, d.norms, d.errors);
    if (c.value > 0) return 7;
    ok(SCIPfree(&scip));
    scip = network(.05, false, 1e-12);
    Original scaled;
    Budget sb(10);
    capture(scip, scaled, sb);
    recognize(scaled, sb);
    auto sd = acceptance(scip, scaled, sb);
    if (sd.norms[0].second < exact(1.05))
      return 5;
    ok(SCIPfree(&scip));
    scip = network(.05);
    SCIP_RELAX *relax = nullptr;
    ok(SCIPincludeRelaxBasic(scip, &relax, "checked-cutoff-test",
                             "supported root cutoff route", 1000, 0, testCutoff,
                             nullptr));
    ok(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
    ok(SCIPsetIntParam(scip, "propagating/maxrounds", 0));
    ok(SCIPsetRealParam(scip, "limits/time", 10.));
    ok(SCIPsolve(scip));
    if (cutoffs != 1 || SCIPgetStatus(scip) != SCIP_STATUS_INFEASIBLE)
      return 6;
    ok(SCIPfree(&scip));
    trigTest();
    moreNative();
    infeasibilityTests();
    dualBarrierTests();
    deferralTests();
    std::cout << "native original rows, accepted boundary, witness veto, "
                 "epigraph projection, scaled norms, dual barrier and deferral passed\n";
  } catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 10;
  }
  return 0;
}
