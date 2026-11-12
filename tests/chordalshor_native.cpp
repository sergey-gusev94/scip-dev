/* Native original-row adapter tests. This includes the implementation, as the
 * existing SCIP white-box unit tests do, without adding a public solver API. */
#include "scip/relax_chordalshor.cpp"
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
  for (int kind = 0; kind < 2; ++kind) {
    SCIP_EXPR *expr = nullptr;
    ok(SCIPparseExpr(scip, &expr, kind ? "cos(<angle>)" : "sin(<angle>)",
                     nullptr, nullptr, nullptr));
    for (int k = -1024; k <= 1024; ++k) {
      double x = k * 16. / 1024.;
      if (k % 2)
        x = k * .261 / 1024.;
      ok(SCIPsetSolVal(scip, sol, angle, x));
      ok(SCIPevalExpr(scip, expr, sol, 0));
      double actual = SCIPexprGetEvalValue(expr);
      D expected = kind ? D(cos(D(x))) : D(sin(D(x)));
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
    std::cout << "native original rows, accepted boundary, witness veto, "
                 "epigraph offset and scaled norms passed\n";
  } catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 10;
  }
  return 0;
}
