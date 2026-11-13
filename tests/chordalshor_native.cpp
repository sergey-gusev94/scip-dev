/* Native original-row adapter tests. This includes the implementation, as the
 * existing SCIP white-box unit tests do, without adding a public solver API. */
#include "scip/scip.h"
#include "scip/scip_nlpi.h"
#include "scip/scip_var.h"
#include "scip/pub_var.h"
#include <string>
#include <vector>
// Control only the untrusted numerical proposal in the delivery tests. The
// real solve, original capture, exact checker and execChordal callback run.
static bool fixedProposal = false;
static bool proposalWitness = false;
static int fixedNlpCalls = 0;
static SCIP_DECL_NLPISOLVE(testNlpSolve) {
  if (fixedProposal) ++fixedNlpCalls;
  return fixedProposal ? SCIP_OKAY
                       : SCIPsolveNlpiParam(scip, nlpi, problem, param);
}
static SCIP_DECL_NLPIGETSOLUTION(testNlpSolution) {
  if (!fixedProposal)
    return SCIPgetNlpiSolution(scip, nlpi, problem, primalvalues,
                               consdualvalues, varlbdualvalues, varubdualvalues,
                               objval);
  static double duals[] = {.5, .5, 1};
  static std::vector<double> point;
  point.resize(SCIPgetNOrigVars(scip));
  for (int i = 0; i < SCIPgetNOrigVars(scip); ++i) {
    std::string name = SCIPvarGetName(SCIPgetOrigVars(scip)[i]);
    point[i] = name == "e" || name == "g" || name == "y" ? 1. : 0.;
  }
  if (primalvalues)
    *primalvalues = proposalWitness ? point.data() : nullptr;
  if (consdualvalues)
    *consdualvalues = duals;
  if (varlbdualvalues)
    *varlbdualvalues = nullptr;
  if (varubdualvalues)
    *varubdualvalues = nullptr;
  if (objval)
    *objval = 0;
  return SCIP_OKAY;
}
#define SCIPsolveNlpiParam testNlpSolve
#define SCIPgetNlpiSolution testNlpSolution
#include "scip/relax_chordalshor.cpp"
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
static SCIP *network(double gap, bool epigraph = false, double normscale = 1.) {
  SCIP *scip = nullptr;
  ok(SCIPcreate(&scip));
  ok(SCIPincludeDefaultPlugins(scip));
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
static bool injectLateLimit = false, injected = false;
static int exhaustRetry = 0;
static SCIP_DECL_RELAXEXEC(injectIncumbent) {
  *result = SCIP_DIDNOTRUN;
  if (injected || SCIPgetDepth(scip) != 0)
    return SCIP_OKAY;
  auto data = reinterpret_cast<Plugin *>(
      SCIPrelaxGetData(SCIPfindRelax(scip, "chordalshor")));
  if (exhaustRetry == 2) data->work = 0;
  if (exhaustRetry == 3) data->seconds = data->grant;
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
  if (!stored) return SCIP_ERROR;
  injected = true;
  if (injectLateLimit)
    SCIP_CALL(SCIPsetObjlimit(scip, -1.25));
  return SCIP_OKAY;
}
static void retryTests() {
  auto must = [](bool v) { if (!v) throw std::runtime_error("retry contract"); };
  for (int mode = 0; mode < 4; ++mode) {
    bool late = mode == 1;
    SCIP *scip = network(0);
    ok(SCIPchgVarObj(scip, SCIPfindVar(scip, "y"), -1.));
    ok(SCIPchgVarLb(scip, SCIPfindVar(scip, "y"), -SCIPinfinity(scip)));
    SCIP_RELAX *driver = nullptr;
    ok(SCIPincludeRelaxBasic(scip, &driver, "incumbent-injection-test",
        "known feasible point after initial chordal attempt", -1000, 0,
        injectIncumbent, nullptr));
    injectLateLimit = late; injected = false; exhaustRetry = mode;
    fixedProposal = true; proposalWitness = false; fixedNlpCalls = 0;
    ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/enabled", TRUE));
    ok(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
    ok(SCIPsetIntParam(scip, "propagating/maxroundsroot", 0));
    ok(SCIPsetIntParam(scip, "propagating/maxrounds", 0));
    ok(SCIPsetIntParam(scip, "separating/maxroundsroot", 0));
    ok(SCIPsetIntParam(scip, "separating/maxrounds", 0));
    ok(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
    ok(SCIPsetLongintParam(scip, "limits/nodes", 8));
    ok(SCIPsetRealParam(scip, "limits/time", 60));
    ok(SCIPsolve(scip));
    auto data = reinterpret_cast<Plugin *>(
        SCIPrelaxGetData(SCIPfindRelax(scip, "chordalshor")));
    std::cout << "retry case late=" << late << " attempts=" << data->attempts
              << " acted=" << data->acted << " NLPcalls=" << fixedNlpCalls << "\n";
    must(injected && data->attempts == (mode < 2 ? 2 : 1) && fixedNlpCalls == 1);
    must(data->acted == late && !data->retry_pending && data->filterpos == -1);
    must(!data->original && !data->proposal);
    if (mode < 3) must(data->seconds < data->grant);
    if (late) must(SCIPgetNNodes(scip) == 2);
    int freq = -1; ok(SCIPgetIntParam(scip, "relaxing/chordalshor/freq", &freq));
    must(freq == 0 && data->work < 2000000);
    ok(SCIPfree(&scip));
  }
  SCIP *scip = network(0);
  fixedProposal = proposalWitness = true;
  fixedNlpCalls = 0;
  ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/enabled", TRUE));
  // An unrelated free coordinate makes acceptance() refuse. A feasible
  // witness at infinite cutoff must skip that construction altogether.
  ok(SCIPchgVarUb(scip, SCIPfindVar(scip, "y"), SCIPinfinity(scip)));
  SCIP_VAR *unused = nullptr;
  ok(SCIPcreateVarBasic(scip, &unused, "unused", -SCIPinfinity(scip),
                        SCIPinfinity(scip), 0., SCIP_VARTYPE_CONTINUOUS));
  ok(SCIPaddVar(scip, unused));
  ok(SCIPreleaseVar(scip, &unused));
  ok(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
  ok(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
  ok(SCIPsetLongintParam(scip, "limits/nodes", 1));
  ok(SCIPsolve(scip));
  auto data = reinterpret_cast<Plugin *>(
      SCIPrelaxGetData(SCIPfindRelax(scip, "chordalshor")));
  must(data->attempts == 1 && fixedNlpCalls == 1 && !data->acted);
  must(data->refusal == "feasible NLP witness with infinite cutoff");
  ok(SCIPfree(&scip));
  // Conversely, an already finite cutoff must keep an unsupported acceptance
  // domain ahead of the producer, so a refusal incurs no NLP call.
  scip = network(0);
  unused = nullptr;
  ok(SCIPcreateVarBasic(scip, &unused, "unused", -SCIPinfinity(scip),
                        SCIPinfinity(scip), 0., SCIP_VARTYPE_CONTINUOUS));
  ok(SCIPaddVar(scip, unused));
  ok(SCIPreleaseVar(scip, &unused));
  fixedNlpCalls = 0;
  ok(SCIPsetObjlimit(scip, 1e9));
  ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/enabled", TRUE));
  ok(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
  ok(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
  ok(SCIPsetLongintParam(scip, "limits/nodes", 1));
  ok(SCIPsolve(scip));
  data = reinterpret_cast<Plugin *>(
      SCIPrelaxGetData(SCIPfindRelax(scip, "chordalshor")));
  must(data->attempts == 1 && fixedNlpCalls == 0 && !data->acted);
  must(data->refusal == "acceptance domain not bounded");
  ok(SCIPfree(&scip));
  fixedProposal = proposalWitness = false;
  exhaustRetry = 0;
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
  must(ed.epigraph >= 0 && ed.bounds[t].lo.value < -ed.bounds[t].hi.value);
  must(feasibleWitness(scip, epi, {1, 0, 1, 0, 1, 1 - eps}));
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
  // Exercise execChordal itself, including the maximum-objective offset map.
  scip = network(0);
  ok(SCIPsetObjsense(scip, SCIP_OBJSENSE_MAXIMIZE));
  ok(SCIPaddOrigObjoffset(scip, 1000.25));
  SCIP_VAR *fixed = nullptr;
  ok(SCIPcreateVarBasic(scip, &fixed, "fixed-cost", 2, 2, 2,
                        SCIP_VARTYPE_CONTINUOUS));
  ok(SCIPaddVar(scip, fixed));
  ok(SCIPreleaseVar(scip, &fixed));
  ok(SCIPsetObjlimit(scip, 1005.75)); // native maximum is 1005.25
  ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/enabled", TRUE));
  ok(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE));
  ok(SCIPsetIntParam(scip, "presolving/trivial/maxrounds", 1));
  ok(SCIPsetIntParam(scip, "presolving/maxrounds", 1));
  ok(SCIPsetIntParam(scip, "propagating/maxroundsroot", 0));
  ok(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
  ok(SCIPsetRealParam(scip, "limits/time", 60));
  ok(SCIPsolve(scip));
  auto plugin = reinterpret_cast<Plugin *>(
      SCIPrelaxGetData(SCIPfindRelax(scip, "chordalshor")));
  std::cout << "attempted=" << plugin->attempted << " acted=" << plugin->acted
            << " offset=" << SCIPgetTransObjoffset(scip) << "\n";
  must(plugin->attempted && plugin->acted && SCIPgetNSols(scip) == 0);
  must(SCIPgetTransObjoffset(scip) != 0);
  ok(SCIPfree(&scip));
  // A stronger native bound must survive a weaker finite certificate.
  scip = network(0);
  SCIP_RELAX *native = nullptr;
  ok(SCIPincludeRelaxBasic(scip, &native, "native-bound-test",
                           "stronger native bound", 1000, 0, testNativeBound,
                           nullptr));
  ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/enabled", TRUE));
  ok(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
  ok(SCIPsetIntParam(scip, "propagating/maxroundsroot", 0));
  ok(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
  ok(SCIPsetLongintParam(scip, "limits/nodes", 1));
  ok(SCIPsetRealParam(scip, "limits/time", 60));
  ok(SCIPsolve(scip));
  plugin = reinterpret_cast<Plugin *>(
      SCIPrelaxGetData(SCIPfindRelax(scip, "chordalshor")));
  must(plugin->attempted && !plugin->acted);
  must(SCIPgetDualbound(scip) == 1.);
  ok(SCIPfree(&scip));
  // A finite objective limit must not enable the objective-free claim.
  scip = network(.05);
  ok(SCIPsetObjlimit(scip, 1e9));
  ok(SCIPsetBoolParam(scip, "relaxing/chordalshor/enabled", TRUE));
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
    if (d.epigraph < 0 || d.objectivecap <= 3)
      return 3;
    std::vector<R> lam(source.model.rows.size(), 0);
    lam[d.epigraph] = 1;
    auto c = check(source.model, lam, std::vector<R>(2, 0), b, false, d.bounds,
                   d.norms, d.errors);
    if (c.value > 4)
      return 4;
    // The original t upper end is infinite: a multiplier just above one
    // must be cancelled exactly, even though this is an inequality row.
    lam[d.epigraph] = exact(std::nextafter(1., 2.));
    auto exactEpigraph = check(source.model, lam, std::vector<R>(2, 0), b,
                               false, source.model.bounds, source.model.norms,
                               std::vector<R>(source.model.rows.size(), 0));
    if (exactEpigraph.value > 4 || exactEpigraph.value < R(3999) / 1000)
      return 7;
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
    scip = network(0.);
    ok(SCIPsetObjsense(scip, SCIP_OBJSENSE_MAXIMIZE));
    ok(SCIPaddOrigObjoffset(scip, 3.));
    Original maximization;
    Budget mb(10);
    capture(scip, maximization, mb);
    recognize(maximization, mb);
    auto md = acceptance(scip, maximization, mb);
    auto mc = check(maximization.model,
                    std::vector<R>(maximization.model.rows.size(), 1),
                    std::vector<R>(2, R(-1) / 2), mb, false, md.bounds,
                    md.norms, md.errors);
    ok(SCIPtransformProb(scip));
    R internal = (mc.value - maximization.sense * maximization.originaloffset) /
                     exact(SCIPgetTransObjscale(scip)) -
                 exact(SCIPgetTransObjoffset(scip));
    R external = -exact(SCIPgetTransObjscale(scip)) *
                     (internal + exact(SCIPgetTransObjoffset(scip))) +
                 maximization.originaloffset;
    if (external < 4 || external > R(4001) / 1000)
      return 8;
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
    retryTests();
    std::cout << "native original rows, accepted boundary, witness veto, "
                 "epigraph offset and scaled norms passed\n";
  } catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 10;
  }
  return 0;
}
