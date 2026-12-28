/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#include "scip/booleanlevels_internal.hpp"
#include "scip/booleanlevels_native.h"
#include "scip/optimum_publication.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_expr.h"
#include <boost/multiprecision/cpp_int.hpp>
#include <cstring>
#include <map>
#include <set>
#include <unordered_map>

namespace
{
using namespace scip_booleanlevels;
using Int = boost::multiprecision::cpp_int;
using Rat = boost::multiprecision::cpp_rational;
using Scope = std::vector<int>;
using Poly = std::map<Scope, Rat>;
Rat canonical(const Rat &q)
{
   // Some Boost builds preserve a common factor after rational arithmetic.
   // Map identity and denominator tests require the reducing constructor.
   return Rat(numerator(q), denominator(q));
}
void bounded(const Rat &q)
{
   Int a = numerator(q);
   if (a < 0)
      a = -a;
   Int b = denominator(q);
   if ((a != 0 && boost::multiprecision::msb(a) >= 512) || boost::multiprecision::msb(b) >= 512)
      throw Refusal("rational bit budget");
}
Rat exact(double x)
{
   if (!std::isfinite(x))
      throw Refusal("nonfinite constant");
   if (x == 0)
      return 0;
   int e;
   double f = std::frexp(std::abs(x), &e);
   Int a = uint64_t(std::ldexp(f, 53));
   Rat r(a);
   e -= 53;
   if (e >= 0)
      r *= Int(1) << e;
   else
      r /= Int(1) << (-e);
   if (x < 0)
      r = -r;
   bounded(r);
   return canonical(r);
}
void add(Poly &p, const Scope &m, const Rat &value)
{
   Rat v = canonical(p[m] + value);
   bounded(v);
   if (v == 0)
      p.erase(m);
   else
      p[m] = v;
   if (p.size() > 40000)
      throw Refusal("term budget");
}
struct Capture
{
   SCIP *scip;
   const std::unordered_map<SCIP_VAR *, int> &columns;
   const std::function<bool()> &stopped;
   uint64_t work = 200000, visits = 100000, stored = 0;
   std::unordered_map<SCIP_EXPR *, Poly> cache;
   Capture(SCIP *solver, const std::unordered_map<SCIP_VAR *, int> &indices,
           const std::function<bool()> &stop)
       : scip(solver), columns(indices), stopped(stop)
   {
   }
   Poly expression(SCIP_EXPR *e, unsigned depth = 0)
   {
      charge(visits);
      charge(work);
      if (depth > 128 || stopped())
         throw Refusal("capture stopped");
      auto old = cache.find(e);
      if (old != cache.end())
      {
         charge(work, old->second.size());
         return old->second;
      }
      const char *name = SCIPexprhdlrGetName(SCIPexprGetHdlr(e));
      Poly p;
      int count = SCIPexprGetNChildren(e);
      SCIP_EXPR **c = SCIPexprGetChildren(e);
      if (std::strcmp(name, "var") == 0)
      {
         auto it = columns.find(SCIPgetVarExprVar(e));
         if (it == columns.end())
            throw Refusal("unmapped column");
         p[{it->second}] = 1;
      }
      else if (std::strcmp(name, "val") == 0)
         add(p, {}, exact(SCIPgetValueExprValue(e)));
      else if (std::strcmp(name, "sum") == 0)
      {
         add(p, {}, exact(SCIPgetConstantExprSum(e)));
         for (int i = 0; i < count; ++i)
         {
            auto child = expression(c[i], depth + 1);
            Rat coef = exact(SCIPgetCoefsExprSum(e)[i]);
            for (auto &t : child)
            {
               charge(work);
               add(p, t.first, coef * t.second);
            }
         }
      }
      else if (std::strcmp(name, "prod") == 0 || std::strcmp(name, "pow") == 0)
      {
         std::vector<Poly> factors;
         Rat scalar = 1;
         if (std::strcmp(name, "pow") == 0)
         {
            Rat exponent = exact(SCIPgetExponentExprPow(e));
            if (count != 1 || denominator(exponent) != 1 || exponent < 0 || exponent > 2)
               throw Refusal("raw power");
            auto child = expression(c[0], depth + 1);
            for (int k = 0; k < exponent.convert_to<int>(); ++k)
               factors.push_back(child);
         }
         else
         {
            scalar = exact(SCIPgetCoefExprProduct(e));
            for (int i = 0; i < count; ++i)
               factors.push_back(expression(c[i], depth + 1));
         }
         add(p, {}, scalar);
         for (auto &f : factors)
         {
            Poly next;
            for (auto &a : p)
               for (auto &b : f)
               {
                  charge(work);
                  Scope m = a.first;
                  m.insert(m.end(), b.first.begin(), b.first.end());
                  if (m.size() > 2)
                     throw Refusal("raw degree");
                  std::sort(m.begin(), m.end());
                  add(next, m, a.second * b.second);
               }
            p = std::move(next);
         }
      }
      else
         throw Refusal("source grammar");
      stored += p.size();
      if (stored > 100000)
         throw Refusal("capture storage");
      cache.emplace(e, p);
      return p;
   }
};
constexpr uint64_t evaluationVisits = 100000;
constexpr unsigned evaluationDepth = 128;

// A successful evaluate() visits every child of each sum and product, even at
// zero weight, and the base of every power, even at exponent zero. Variables
// and values are leaves. Count repeated occurrences without Capture's cache.
void preflightEvaluation(SCIP_EXPR *e, uint64_t &left, const std::function<bool()> &stopped,
                         unsigned depth = 0)
{
   charge(left);
   if (depth > evaluationDepth || (left % 1024 == 0 && stopped()))
      throw Refusal("evaluation preflight stopped");
   int count = SCIPexprGetNChildren(e);
   auto children = SCIPexprGetChildren(e);
   for (int i = 0; i < count; ++i)
      preflightEvaluation(children[i], left, stopped, depth + 1);
}

Rat evaluate(SCIP *scip, SCIP_EXPR *e, const std::unordered_map<SCIP_VAR *, Rat> &point,
             uint64_t &left, unsigned depth = 0)
{
   charge(left);
   if (depth > evaluationDepth || SCIPisStopped(scip))
      throw Refusal("evaluation stopped");
   const char *name = SCIPexprhdlrGetName(SCIPexprGetHdlr(e));
   int count = SCIPexprGetNChildren(e);
   auto c = SCIPexprGetChildren(e);
   Rat v;
   if (std::strcmp(name, "var") == 0)
   {
      auto it = point.find(SCIPgetVarExprVar(e));
      if (it == point.end())
         throw Refusal("point ownership");
      v = it->second;
   }
   else if (std::strcmp(name, "val") == 0)
      v = exact(SCIPgetValueExprValue(e));
   else if (std::strcmp(name, "sum") == 0)
   {
      v = exact(SCIPgetConstantExprSum(e));
      for (int i = 0; i < count; ++i)
      {
         v += exact(SCIPgetCoefsExprSum(e)[i]) * evaluate(scip, c[i], point, left, depth + 1);
         bounded(v);
      }
   }
   else if (std::strcmp(name, "prod") == 0)
   {
      v = exact(SCIPgetCoefExprProduct(e));
      for (int i = 0; i < count; ++i)
      {
         v *= evaluate(scip, c[i], point, left, depth + 1);
         bounded(v);
      }
   }
   else if (std::strcmp(name, "pow") == 0)
   {
      Rat exponent = exact(SCIPgetExponentExprPow(e));
      if (count != 1 || denominator(exponent) != 1 || exponent < 0 || exponent > 2)
         throw Refusal("point power");
      Rat base = evaluate(scip, c[0], point, left, depth + 1);
      v = 1;
      for (int k = 0; k < exponent.convert_to<int>(); ++k)
         v *= base;
   }
   else
      throw Refusal("point grammar");
   bounded(v);
   return v;
}
bool booleanType(SCIP_VAR *var)
{
   SCIP_VARTYPE type = SCIPvarGetType(var);
   return type == SCIP_VARTYPE_BINARY || type == SCIP_VARTYPE_INTEGER;
}
bool row(SCIP_CONS *cons)
{
   return cons && std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)), "nonlinear") == 0 &&
          SCIPconsIsActive(cons) && SCIPconsIsEnabled(cons) && SCIPconsIsChecked(cons) &&
          SCIPconsIsEnforced(cons) && !SCIPconsIsLocal(cons) && !SCIPconsIsModifiable(cons);
}
} // namespace
SCIP_RETCODE SCIPpresolveBooleanLevels(SCIP *scip, SCIP_Bool *applicable, SCIP_Bool *acted,
                                       int *changes, double maxseconds, SCIP_Bool largecap)
{
   *applicable = FALSE;
   *acted = FALSE;
   if (SCIPgetSubscipDepth(scip) || SCIPisReoptEnabled(scip) || !SCIPallowWeakDualReds(scip) ||
       SCIPgetNConss(scip) != 1 || SCIPgetNOrigConss(scip) != 1 ||
       SCIPgetNVars(scip) != SCIPgetNOrigVars(scip) || SCIPgetNVars(scip) > 40001 ||
       SCIPgetNFixedVars(scip) || SCIPgetNCliques(scip) || SCIPgetNActivePricers(scip) ||
       SCIPgetNActiveBenders(scip) || SCIPisStopped(scip))
      return SCIP_OKAY;
   SCIP_CONS *cons = SCIPgetConss(scip)[0];
   SCIP_CONS *orig = SCIPgetOrigConss(scip)[0];
   SCIP_CONS *mapped = nullptr;
   if (!row(cons) || std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(orig)), "nonlinear"))
      return SCIP_OKAY;
   SCIP_CALL(SCIPgetTransformedCons(scip, orig, &mapped));
   if (mapped != cons)
      return SCIP_OKAY;
   auto attemptBegan = std::chrono::steady_clock::now();
   double remaining;
   SCIP_CALL(SCIPgetRealParam(scip, "limits/time", &remaining));
   remaining -= SCIPgetSolvingTime(scip);
   // Reserve a tenth of the half-time allowance for returning to SCIP. A zero
   // action cap measures static admission; it still budgets source capture.
   const double backstopSeconds = 0.9 * std::min(300.0, std::max(0.0, remaining / 2));
   const std::function<bool()> actionStopped = [&]()
   {
      return SCIPisStopped(scip) ||
         std::chrono::duration<double>(std::chrono::steady_clock::now() - attemptBegan).count()
            >= backstopSeconds;
   };
   try
   {
      if (SCIPgetOrigObjoffset(scip) != 0 || SCIPgetTransObjoffset(scip) != 0 ||
          SCIPgetTransObjscale(scip) != 1)
         throw Refusal("objective conversion");
      std::unordered_map<SCIP_VAR *, int> columns;
      std::vector<SCIP_VAR *> binaries;
      SCIP_VAR *carrier = nullptr;
      SCIP_VAR *origcarrier = nullptr;
      int gamma = 0;
      std::vector<SCIP_VAR *> originals;
      for (int i = 0; i < SCIPgetNOrigVars(scip); ++i)
      {
         SCIP_VAR *original = SCIPgetOrigVars(scip)[i];
         SCIP_VAR *v = nullptr;
         SCIP_CALL(SCIPgetTransformedVar(scip, original, &v));
         if (!v || SCIPvarGetStatus(v) != SCIP_VARSTATUS_LOOSE ||
             SCIPvarGetHolelistOriginal(original) || SCIPvarGetHolelistGlobal(v) ||
             SCIPvarGetHolelistLocal(v) || SCIPvarGetNImpls(v, FALSE) ||
             SCIPvarGetNImpls(v, TRUE) || SCIPvarGetNVlbs(v) || SCIPvarGetNVubs(v))
            throw Refusal("native domain ownership");
         double cost = SCIPvarGetObj(v);
         if (cost)
         {
            if (carrier || std::abs(cost) != 1 || SCIPvarGetType(v) != SCIP_VARTYPE_CONTINUOUS ||
                !SCIPisInfinity(scip, -SCIPvarGetLbOriginal(original)) ||
                !SCIPisInfinity(scip, SCIPvarGetUbOriginal(original)))
               throw Refusal("free unit carrier");
            carrier = v;
            origcarrier = original;
            gamma = int(cost);
         }
         else
         {
            if (!booleanType(v) || SCIPvarGetLbGlobal(v) != 0 || SCIPvarGetUbGlobal(v) != 1 ||
                !booleanType(original) || SCIPvarGetLbOriginal(original) != 0 ||
                SCIPvarGetUbOriginal(original) != 1)
               throw Refusal("Boolean box");
            columns[v] = int(binaries.size());
            columns[original] = int(binaries.size());
            binaries.push_back(v);
            originals.push_back(original);
         }
      }
      if (!carrier || binaries.size() < 2)
         throw Refusal("carrier missing");
      int n = int(binaries.size());
      columns[carrier] = n;
      columns[origcarrier] = n;
      // Both rows must fit one witness check before we build either polynomial.
      uint64_t left = evaluationVisits;
      preflightEvaluation(SCIPgetExprNonlinear(cons), left, actionStopped);
      preflightEvaluation(SCIPgetExprNonlinear(orig), left, actionStopped);
      Poly source;
      {
         Capture reader{scip, columns, actionStopped};
         source = reader.expression(SCIPgetExprNonlinear(cons));
      }
      auto it = source.find({n});
      if (it == source.end() || (it->second != 1 && it->second != -1))
         throw Refusal("carrier coefficient");
      Rat alpha = it->second;
      source.erase(it);
      for (auto &t : source)
         if (std::find(t.first.begin(), t.first.end(), n) != t.first.end())
            throw Refusal("nonlinear carrier");
      double lhs = SCIPgetLhsNonlinear(cons), rhs = SCIPgetRhsNonlinear(cons);
      double side = gamma * alpha < 0 ? rhs : lhs;
      if (lhs > rhs || SCIPisInfinity(scip, std::abs(side)))
         throw Refusal("carrier side");
      Poly folded;
      for (auto &t : source)
      {
         Scope m = t.first;
         m.erase(std::unique(m.begin(), m.end()), m.end());
         add(folded, m, -gamma * alpha * t.second);
      }
      add(folded, {}, gamma * alpha * exact(side));
      // Compare the complete original/current Boolean objective, not only a point.
      Poly originalSource;
      {
         Capture reader{scip, columns, actionStopped};
         originalSource = reader.expression(SCIPgetExprNonlinear(orig));
      }
      auto originalAux = originalSource.find({n});
      if (originalAux == originalSource.end() ||
          (originalAux->second != 1 && originalAux->second != -1))
         throw Refusal("original carrier coefficient");
      Rat originalAlpha = originalAux->second;
      originalSource.erase(originalAux);
      double originalSide =
          gamma * originalAlpha < 0 ? SCIPgetRhsNonlinear(orig) : SCIPgetLhsNonlinear(orig);
      if (SCIPisInfinity(scip, std::abs(originalSide)))
         throw Refusal("original side");
      Poly originalFold;
      for (auto &term : originalSource)
      {
         if (std::find(term.first.begin(), term.first.end(), n) != term.first.end())
            throw Refusal("original nonlinear carrier");
         Scope scope = term.first;
         scope.erase(std::unique(scope.begin(), scope.end()), scope.end());
         add(originalFold, scope, -gamma * originalAlpha * term.second);
      }
      add(originalFold, {}, gamma * originalAlpha * exact(originalSide));
      if (originalFold != folded)
         throw Refusal("original/current objective identity");
      std::vector<Rat> fields(n, 0);
      std::vector<std::tuple<int, int, Rat>> edges;
      Rat constant = folded.count({}) ? folded.at({}) : Rat(0);
      unsigned span = 1;
      for (auto &t : folded)
      {
         if (t.first.empty())
            continue;
         span = std::max(span, unsigned(t.first.back() - t.first.front() + 1));
         if (t.first.size() == 1)
         {
            int i = t.first[0];
            constant += t.second / 2;
            fields[i] += t.second / 2;
         }
         else
         {
            int i = t.first[0], j = t.first[1];
            constant += t.second / 4;
            fields[i] += t.second / 4;
            fields[j] += t.second / 4;
            edges.push_back({i, j, t.second / 4});
         }
      }
      if (edges.empty())
         throw Refusal("linear objective");
      Int denominator = 1;
      for (auto &h : fields)
      {
         h = canonical(h);
         Int d = boost::multiprecision::denominator(h);
         denominator = boost::multiprecision::lcm(denominator, d);
         bounded(Rat(denominator));
      }
      for (auto &e : edges)
      {
         std::get<2>(e) = canonical(std::get<2>(e));
         Int d = boost::multiprecision::denominator(std::get<2>(e));
         denominator = boost::multiprecision::lcm(denominator, d);
         bounded(Rat(denominator));
      }
      auto integer = [&](const Rat &q)
      {
         Rat scaled = canonical(q * denominator);
         if (boost::multiprecision::denominator(scaled) != 1 || scaled > INT32_MAX / 3 ||
             scaled < -(INT32_MAX / 3))
            throw Refusal("integer range");
         return numerator(scaled).convert_to<int64_t>();
      };
      Problem problem;
      for (auto &h : fields)
         problem.fields.push_back(integer(h));
      for (auto &e : edges)
         problem.edges.push_back({std::get<0>(e), std::get<1>(e), integer(std::get<2>(e))});
      Poly restored;
      add(restored, {}, constant);
      for (int i = 0; i < n; ++i)
      {
         Rat h(Int(problem.fields[i]), denominator);
         add(restored, {}, -h);
         add(restored, {i}, 2 * h);
      }
      for (const auto &edge : problem.edges)
      {
         Rat j(Int(edge.cost), denominator);
         add(restored, {}, j);
         add(restored, {edge.u}, -2 * j);
         add(restored, {edge.v}, -2 * j);
         add(restored, {edge.u, edge.v}, 4 * j);
      }
      if (restored != folded)
         throw Refusal("native array identity");
      bool flip = std::all_of(problem.fields.begin(), problem.fields.end(),
                              [](int64_t h) { return h == 0; });
      unsigned shift = flip ? 1 : 0;
      uint64_t work = 2000000;
      Graph graph(n);
      for (auto &e : problem.edges)
      {
         graph[e.u].push_back(e.v);
         graph[e.v].push_back(e.u);
      }
      auto partition = levels(graph, work);
      auto order = closing(graph, partition, work);
      unsigned proposedWidth = profile(graph, order, work).width;
      uint64_t metadataBound = 1024 * (source.size() + originalSource.size() + folded.size() +
                                       originalFold.size() + restored.size()) +
                               uint64_t(n) * (2048 + 32 * (proposedWidth + 1)) +
                               problem.edges.size() * 1024;
      if (metadataBound > (uint64_t(1) << 26))
         throw Refusal("native source metadata budget");
      if (proposedWidth >= span - shift - 1)
         throw Refusal("window comparison");
      Limits limits;
      limits.bytes = largecap ? largeLevelBytes : defaultLevelBytes;
      limits.seconds = std::min(maxseconds, std::max(0.0, backstopSeconds -
         std::chrono::duration<double>(std::chrono::steady_clock::now() - attemptBegan).count()));
      bool admitted = false;
      Result solution;
      try
      {
         solution = minimize(problem, actionStopped, limits, &admitted);
      }
      catch (...)
      {
         *applicable = admitted;
         throw;
      }
      *applicable = admitted;
      Rat minimum = canonical(constant + Rat(Int(solution.value), denominator));
      bounded(minimum);
      double value = minimum.convert_to<double>();
      if (!std::isfinite(value) || exact(value) != minimum || SCIPisInfinity(scip, std::abs(value)))
         throw Refusal("exact objective representation");
      double z = gamma * value;
      if (z < SCIPvarGetLbGlobal(carrier) || z > SCIPvarGetUbGlobal(carrier) ||
          !SCIPoptimumIncumbentsCompatible(scip, value))
         throw Refusal("incumbent or carrier bound");
      std::unordered_map<SCIP_VAR *, Rat> point;
      for (int i = 0; i < n; ++i)
      {
         point[binaries[i]] = solution.point[i];
         point[originals[i]] = solution.point[i];
      }
      point[carrier] = gamma * minimum;
      point[origcarrier] = gamma * minimum;
      uint64_t visits = evaluationVisits;
      Rat current = evaluate(scip, SCIPgetExprNonlinear(cons), point, visits),
          original = evaluate(scip, SCIPgetExprNonlinear(orig), point, visits);
      auto exactrow = [&](SCIP_CONS *c, const Rat &activity)
      {
         double l = SCIPgetLhsNonlinear(c), r = SCIPgetRhsNonlinear(c);
         return (SCIPisInfinity(scip, -l) || activity >= exact(l)) &&
                (SCIPisInfinity(scip, r) || activity <= exact(r));
      };
      if (!exactrow(cons, current) || !exactrow(orig, original) || actionStopped())
         throw Refusal("exact witness check");
      SCIP_SOL *sol = nullptr;
      SCIP_CALL(SCIPcreateSol(scip, &sol, nullptr));
      for (int i = 0; i < n; ++i)
         SCIP_CALL(SCIPsetSolVal(scip, sol, binaries[i], solution.point[i]));
      SCIP_CALL(SCIPsetSolVal(scip, sol, carrier, z));
      SCIP_Bool feasible = FALSE;
      SCIP_CALL(SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
      if (feasible)
         SCIP_CALL(SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE));
      // Offsets are zero and transport scale is one; the carrier is the sole
      // objective column, with coefficient gamma in {-1,1}. value is exactly
      // binary64-representable and z=gamma*value, so its transported native
      // objective is exactly minimum. Storage retains those same coordinates.
      if (!feasible || actionStopped() ||
          !scip_booleanlevels::witnessObjectiveCompatible(scip, value, SCIPgetSolTransObj(scip, sol)))
      {
         SCIP_CALL(SCIPfreeSol(scip, &sol));
         return SCIP_OKAY;
      }
      SCIP_Bool stored = FALSE;
      SCIP_SOL* witness = sol;
      SCIP_CALL(SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
      *acted = stored;
      // Submission dispatches solution events synchronously; permission can
      // change after admission, so recheck it at the tightening boundary.
      if (!SCIPoptimumPublicationAllowed(scip, value, witness, stored) || actionStopped() ||
          !SCIPallowWeakDualReds(scip))
         return SCIP_OKAY;
      SCIP_Bool infeasible = FALSE, tightened = FALSE;
      if (gamma > 0)
         SCIP_CALL(SCIPtightenVarLb(scip, carrier, z, TRUE, &infeasible, &tightened));
      else
         SCIP_CALL(SCIPtightenVarUb(scip, carrier, z, TRUE, &infeasible, &tightened));
      if (infeasible)
      {
         SCIPerrorMessage("level DP bound conflicts with stored exact witness\n");
         return SCIP_ERROR;
      }
      if (tightened)
      {
         ++*changes;
         *acted = TRUE;
      }
      SCIPverbMessage(
          scip, SCIP_VERBLEVEL_NORMAL, nullptr,
          "booleanlowreach levels: exact %.17g, width %u, flip %d, storage %llu bytes\n", value,
          solution.width, int(solution.flip), (unsigned long long)solution.bytes);
   }
   catch (const Refusal &)
   {
   }
   catch (const std::bad_alloc &)
   {
   }
   return SCIP_OKAY;
}
