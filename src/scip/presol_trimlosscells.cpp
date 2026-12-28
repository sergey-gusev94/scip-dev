/** Exact objective cells for interchangeable integer pattern slots.
 * Recognition owns every source variable and row. Original checks remain
 * effective at every incumbent adoption, including after aggregation.
 */
#include "scip/fp_environment.hpp"
#include "scip/presol_trimlosscells.h"
#include "scip/optimum_publication.h"
#include "scip/paid_bound_publication.h"
#include "scip/solution_adoption.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/interrupt.h"
#include "scip/struct_scip.h"
#include "scip/struct_set.h"
#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <chrono>
#include <cstdlib>
#include <limits>
#if defined(__GLIBC__) && defined(__x86_64__)
#include <gnu/libc-version.h>
#endif
#include <cmath>
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <numeric>
#include <set>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <vector>
namespace trimloss
{
using Q = boost::multiprecision::cpp_rational;
using Z = boost::multiprecision::cpp_int;
using V = std::vector<long long>;
using A = std::map<int, Q>;
struct Refusal : std::runtime_error
{
   using std::runtime_error::runtime_error;
};
struct Limit : Refusal
{
   using Refusal::Refusal;
};
Q absq(const Q &x) { return x < 0 ? -x : x; }
/* The presolve hook runs in the init-presolve stage. There, with a stored solution, upstream SCIPisStopped()
 * calls SCIPgetGap(), which this stage does not allow (a stage error in debug builds); with limits/primal or
 * limits/dual set before the transformation it reads bounds that do not exist yet. Outside the stages from
 * presolving to solved, only the interrupt flags and the time limit are read. */
static bool stopped(SCIP *scip)
{
   SCIP_STAGE stage = SCIPgetStage(scip);
   if (stage >= SCIP_STAGE_PRESOLVING && stage <= SCIP_STAGE_SOLVED)
      return SCIPisStopped(scip);
   return SCIPisSolveInterrupted(scip) || SCIPinterrupted() ||
          (scip->set->istimelimitfinite && SCIPgetSolvingTime(scip) >= scip->set->limit_time);
}
struct Budget
{
   std::uint64_t work = 0, nodes = 0, domains = 0, reserve = 0, nextcheck = 0;
   bool running = true;
   SCIP *solver = nullptr;
   double share, spent = 0;
   std::chrono::steady_clock::time_point start = std::chrono::steady_clock::now();
   explicit Budget(double remaining) : share(std::min(5.0, std::max(0.0, remaining) * 0.1)) {}
   double seconds() const
   {
      return spent + (running
                          ? std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count()
                          : 0.0);
   }
   std::uint64_t workLimit() const { return 10000000000ULL - reserve; }
   // Leave the final tenth for mandatory native checks and publication.
   double optionalDeadline() const { return share - std::min(0.5, share * 0.1); }
   void charge(std::uint64_t n = 1)
   {
      work += n;
      if (work > workLimit())
         throw Limit("work budget");
      if (work >= nextcheck)
      {
         nextcheck = work + 16384;
         check();
      }
   }
   // A completed paid bound does not depend on either exact objective scan.
   bool chargeCompletion(std::uint64_t n)
   {
      if (work + n > workLimit() || seconds() >= optionalDeadline())
         return false;
      charge(n);
      return true;
   }
   void check()
   {
      if (solver != nullptr && stopped(solver))
         throw Refusal("cancelled");
      if (seconds() >= share)
         throw Limit("time budget");
   }
   void pause()
   {
      spent = seconds();
      running = false;
      start = std::chrono::steady_clock::now();
   }
   void resume()
   {
      start = std::chrono::steady_clock::now();
      running = true;
   }
   Q exact(Q q)
   {
      charge(4);
      if ((numerator(q) != 0 && boost::multiprecision::msb(abs(numerator(q))) >= 2048) ||
          boost::multiprecision::msb(denominator(q)) >= 2048)
         throw Refusal("arithmetic");
      return q;
   }
};
// The runtime must match the numerical envelope. glibc 2.34--2.39's
// dbl-64/e_pow.c states a 0.54-ulp worst-case bound, including no-FMA.
// This includes the benchmark's EL9 server, rather than only this build host.
bool platformState()
{
#if defined(__GLIBC__) && defined(__x86_64__) && !defined(__FAST_MATH__)
   const char *version = gnu_get_libc_version();
   char *end = nullptr;
   long major = std::strtol(version, &end, 10);
   if (*end != '.')
      return false;
   long minor = std::strtol(end + 1, &end, 10);
   return major == 2 && minor >= 34 && minor <= 39 && *end == 0 &&
          scip_fp::binary64Environment();
#else
   return false;
#endif
}
void checkPlatform(Budget &b)
{
   b.charge(8192);
   if (!platformState())
      throw Refusal("floating platform");
   double (*volatile nativepow)(double, double) = std::pow;
   double (*volatile nativesqrt)(double) = std::sqrt;
   Q u = Q(32) / Q(Z(1) << 52);
   for (double x : {std::ldexp(1.0, -1022), 0.25, 1.0 - std::ldexp(1.0, -52), 2.0,
                    std::ldexp(1.0, 100), std::ldexp(1.0, 500)})
   {
      Q q(x);
      double root = nativepow(x, 0.5), square = nativepow(x, 2.0), sqroot = nativesqrt(x);
      if (!std::isfinite(root) || !std::isfinite(square) || !std::isfinite(sqroot) || root < 0 || sqroot < 0 ||
          absq(Q(root) * Q(root) - q) > u * std::max(Q(1), q) ||
          absq(Q(sqroot) * Q(sqroot) - q) > u * std::max(Q(1), q) ||
          absq(Q(square) - q * q) > u * std::max(Q(1), Q(q * q)) || nativepow(x, 1.0) != x ||
          nativepow(x, 0.0) != 1.0)
         throw Refusal("floating arithmetic probe");
   }
}
long long integer(const Q &q)
{
   if (denominator(q) != 1 || absq(q) >= Q(9007199254740992LL))
      throw Refusal("integer data");
   return numerator(q).convert_to<long long>();
}
Q get(const A &a, int x)
{
   auto t = a.find(x);
   return t == a.end() ? Q(0) : t->second;
}
std::set<int> keys(const A &a)
{
   std::set<int> s;
   for (auto &t : a)
      if (t.second != 0)
         s.insert(t.first);
   return s;
}
bool subset(const std::set<int> &a, const std::set<int> &c)
{
   return std::includes(c.begin(), c.end(), a.begin(), a.end());
}
struct Node
{
   char op;
   int var = -1;
   Q value = 0;
   std::vector<int> children;
   std::vector<Q> coefficients;
};
struct Row
{
   int expr;
   A affine;
   Q constant = 0, lhs = 0, rhs = 0;
   bool haslhs = false, hasrhs = false, linear = false;
   std::vector<std::pair<Q, int>> terms;
};
struct Variable
{
   SCIP_VAR *var;
   Q lb = 0, ub = 0;
   bool haslb = false, hasub = false, integral = false, binary = false;
};
struct Source
{
   SCIP *scip;
   Budget &b;
   std::vector<Node> nodes;
   std::vector<Row> rows;
   std::vector<Variable> vars;
   A objective;
   Q offset;
   int objexpr;
   std::unordered_map<SCIP_VAR *, int> ids;
   int add(Node n)
   {
      b.charge(128);
      if (++b.nodes > 200000)
         throw Refusal("expression budget");
      nodes.push_back(std::move(n));
      return static_cast<int>(nodes.size() - 1);
   }
   int value(const Q &q)
   {
      Node n;
      n.op = 'c';
      n.value = q;
      return add(std::move(n));
   }
   int variable(int x)
   {
      Node n;
      n.op = 'v';
      n.var = x;
      return add(std::move(n));
   }
   int capture(SCIP_EXPR *e, int depth = 0)
   {
      b.charge(64);
      if (depth > 768)
         throw Refusal("expression depth");
      std::string name = SCIPexprhdlrGetName(SCIPexprGetHdlr(e));
      Node n;
      if (name == "var")
      {
         auto t = ids.find(SCIPgetVarExprVar(e));
         if (t == ids.end())
            throw Refusal("foreign variable");
         return variable(t->second);
      }
      if (name == "val" || name == "value")
         return value(Q(SCIPgetValueExprValue(e)));
      if (name == "sum")
      {
         n.op = 's';
         n.value = Q(SCIPgetConstantExprSum(e));
         for (int i = 0; i < SCIPexprGetNChildren(e); ++i)
         {
            n.children.push_back(capture(SCIPexprGetChildren(e)[i], depth + 1));
            n.coefficients.emplace_back(SCIPgetCoefsExprSum(e)[i]);
         }
      }
      else if (name == "prod" || name == "product")
      {
         n.op = 'p';
         n.value = Q(SCIPgetCoefExprProduct(e));
         for (int i = 0; i < SCIPexprGetNChildren(e); ++i)
            n.children.push_back(capture(SCIPexprGetChildren(e)[i], depth + 1));
      }
      else if (name == "pow")
      {
         n.op = 'r';
         n.value = Q(SCIPgetExponentExprPow(e));
         if (n.value != Q(1) / 2 && n.value != 0 && n.value != 1 && n.value != 2)
            throw Refusal("power");
         n.children.push_back(capture(SCIPexprGetChildren(e)[0], depth + 1));
      }
      else
         throw Refusal("expression handler");
      return add(std::move(n));
   }
   void split(int id, const Q &scale, Row &row)
   {
      b.charge(48);
      const auto &n = nodes[id];
      if (n.op == 'c')
         row.constant += scale * n.value;
      else if (n.op == 'v')
      {
         if (row.affine.count(n.var))
            throw Refusal("repeated affine column");
         row.affine[n.var] = scale;
      }
      else if (n.op == 's')
      {
         row.constant += scale * n.value;
         for (std::size_t i = 0; i < n.children.size(); ++i)
            split(n.children[i], scale * n.coefficients[i], row);
      }
      else if (n.op == 'p')
      {
         Q factor = scale * n.value;
         int variablechild = -1;
         bool many = false;
         for (auto c : n.children)
         {
            if (nodes[c].op == 'c')
               factor *= nodes[c].value;
            else if (variablechild < 0)
               variablechild = c;
            else
               many = true;
         }
         if (many)
            row.terms.emplace_back(scale, id);
         else if (variablechild >= 0)
            split(variablechild, factor, row);
         else
            row.constant += factor;
      }
      else
         row.terms.emplace_back(scale, id);
   }
   explicit Source(SCIP *s, Budget &budget) : scip(s), b(budget)
   {
      b.charge(32);
      if (SCIPgetNOrigVars(s) < 1 || SCIPgetNOrigBinVars(s) < 1 || SCIPgetNOrigVars(s) > 20000 ||
          SCIPgetNOrigConss(s) > 20000 || SCIPgetObjsense(s) != SCIP_OBJSENSE_MINIMIZE ||
          SCIPgetSubscipDepth(s) > 0 || SCIPisExact(s) || SCIPisReoptEnabled(s) ||
          SCIPgetNActivePricers(s) > 0 || SCIPgetNActiveBenders(s) > 0)
         throw Refusal("source gate");
      checkPlatform(b);
      if (SCIPgetOrigObjscale(s) != 1)
         throw Refusal("original objective scale");
      for (int i = 0; i < SCIPgetNOrigVars(s); ++i)
      {
         b.charge(128);
         auto v = SCIPgetOrigVars(s)[i];
         SCIP_VAR *t = nullptr;
         SCIP_CALL_ABORT(SCIPgetTransformedVar(s, v, &t));
         bool declaredfixed = t != nullptr && SCIPvarGetStatus(t) == SCIP_VARSTATUS_FIXED &&
                              SCIPvarGetLbOriginal(v) == SCIPvarGetUbOriginal(v) &&
                              SCIPvarGetLbGlobal(t) == SCIPvarGetLbOriginal(v);
         if (t == nullptr || (!declaredfixed && (SCIPvarGetStatus(t) != SCIP_VARSTATUS_LOOSE &&
                                                 SCIPvarGetStatus(t) != SCIP_VARSTATUS_COLUMN)))
            throw Refusal("aggregation before capture");
         Variable x;
         x.var = v;
         // Implied integrality is not an original integer acceptance test.
         // Defined finite images can still certify such a coordinate as
         // continuous; direct factors and selectors require checked types.
         x.integral = SCIPvarIsNonimpliedIntegral(v);
         x.binary = x.integral && SCIPvarGetType(v) == SCIP_VARTYPE_BINARY;
         x.haslb = !SCIPisInfinity(s, -SCIPvarGetLbOriginal(v));
         x.hasub = !SCIPisInfinity(s, SCIPvarGetUbOriginal(v));
         if (x.haslb)
            x.lb = Q(SCIPvarGetLbOriginal(v));
         if (x.hasub)
            x.ub = Q(SCIPvarGetUbOriginal(v));
         ids[v] = i;
         vars.push_back(x);
      }
      for (int r = 0; r < SCIPgetNOrigConss(s); ++r)
      {
         auto cons = SCIPgetOrigConss(s)[r];
         std::string handler = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
         Row row;
         double lhs, rhs;
         if (SCIPconsIsModifiable(cons) || !SCIPconsIsChecked(cons))
            throw Refusal("source row flags");
         if (handler == "linear")
         {
            row.linear = true;
            Node sum;
            sum.op = 's';
            for (int k = 0; k < SCIPgetNVarsLinear(s, cons); ++k)
            {
               auto it = ids.find(SCIPgetVarsLinear(s, cons)[k]);
               if (it == ids.end())
                  throw Refusal("unmapped row");
               sum.children.push_back(variable(it->second));
               sum.coefficients.emplace_back(SCIPgetValsLinear(s, cons)[k]);
            }
            row.expr = add(std::move(sum));
            lhs = SCIPgetLhsLinear(s, cons);
            rhs = SCIPgetRhsLinear(s, cons);
         }
         else if (handler == "nonlinear")
         {
            row.expr = capture(SCIPgetExprNonlinear(cons));
            lhs = SCIPgetLhsNonlinear(cons);
            rhs = SCIPgetRhsNonlinear(cons);
         }
         else
            throw Refusal("constraint handler");
         row.haslhs = !SCIPisInfinity(s, -lhs);
         row.hasrhs = !SCIPisInfinity(s, rhs);
         if (row.haslhs)
            row.lhs = Q(lhs);
         if (row.hasrhs)
            row.rhs = Q(rhs);
         split(row.expr, Q(1), row);
         if (row.haslhs)
         {
            row.lhs -= row.constant;
            integer(row.lhs);
         }
         if (row.hasrhs)
         {
            row.rhs -= row.constant;
            integer(row.rhs);
         }
         rows.push_back(std::move(row));
      }
      Node obj;
      obj.op = 's';
      obj.value = Q(SCIPgetOrigObjoffset(s));
      for (std::size_t i = 0; i < vars.size(); ++i)
         if (SCIPvarGetObj(vars[i].var) != 0)
         {
            obj.children.push_back(variable(static_cast<int>(i)));
            obj.coefficients.emplace_back(SCIPvarGetObj(vars[i].var));
         }
      objexpr = add(std::move(obj));
      Row o;
      split(objexpr, Q(1), o);
      objective = o.affine;
      offset = o.constant;
   }
   std::set<int> incidence(int e)
   {
      b.charge(16);
      const auto &n = nodes[e];
      if (n.op == 'v')
         return {n.var};
      std::set<int> out;
      for (auto c : n.children)
      {
         auto a = incidence(c);
         out.insert(a.begin(), a.end());
      }
      return out;
   }
   Q eval(int e, const A &point)
   {
      b.charge(64);
      const auto &n = nodes[e];
      if (n.op == 'v')
      {
         auto t = point.find(n.var);
         if (t == point.end())
            throw Refusal("point coordinate");
         return t->second;
      }
      if (n.op == 'c')
         return n.value;
      Q q = n.op == 'p' ? n.value : n.op == 's' ? n.value : Q(0);
      if (n.op == 's')
         for (std::size_t i = 0; i < n.children.size(); ++i)
            q = b.exact(q + b.exact(n.coefficients[i] * eval(n.children[i], point)));
      else if (n.op == 'p')
         for (auto c : n.children)
            q = b.exact(q * eval(c, point));
      else
      {
         Q a = eval(n.children[0], point);
         if (n.value == Q(1) / 2)
         {
            if (a < 0)
               throw Refusal("root domain");
            Z nn = sqrt(numerator(a)), dd = sqrt(denominator(a));
            if (nn * nn != numerator(a) || dd * dd != denominator(a))
               throw Refusal("nonrational root");
            q = Q(nn) / Q(dd);
         }
         else if (n.value == 0)
            q = 1;
         else if (n.value == 1)
            q = a;
         else
            q = a * a;
      }
      return b.exact(q);
   }
   Q check(const std::vector<Q> &point)
   {
      if (point.size() != vars.size())
         throw Refusal("lift size");
      A p;
      for (std::size_t i = 0; i < point.size(); ++i)
      {
         b.charge(32);
         const auto &v = vars[i];
         const auto &x = point[i];
         double f = x.convert_to<double>();
         if (Q(f) != x || (v.haslb && x < v.lb) || (v.hasub && x > v.ub) ||
             (v.integral && denominator(x) != 1))
            throw Refusal("lift bound/type");
         p[static_cast<int>(i)] = x;
      }
      for (auto &r : rows)
      {
         Q x = eval(r.expr, p) - r.constant;
         if ((r.haslhs && x < r.lhs) || (r.hasrhs && x > r.rhs))
            throw Refusal("original witness row");
      }
      return eval(objexpr, p);
   }
};
struct Count
{
   int x, definition = -1, amo = -1;
   std::vector<int> selectors;
   V values, levels;
   std::map<long long, long long> domain;
   bool encoded() const { return !selectors.empty(); }
};
struct Local
{
   int row;
   A a;
   Q constant;
};
struct Decoded
{
   Source &s;
   Budget &b;
   std::map<int, Count> counts;
   std::vector<int> ms, ys, order;
   std::vector<V> items, patterns;
   V caps, weights, demand;
   long long width = 0, knife = 0;
   Q alpha, offset;
   std::vector<Q> fees;
   std::vector<std::vector<Local>> local, scalar;
   std::set<int> owned(const Count &c) const
   {
      std::set<int> out(c.selectors.begin(), c.selectors.end());
      out.insert(c.x);
      return out;
   }
   long long level(const Count &c, long long state) const { return c.encoded() ? c.levels[state] : state; }
   A point(const Count &c, long long state)
   {
      b.charge(32 * (c.selectors.size() + 1));
      A p;
      p[c.x] = c.encoded() ? c.values[state] : state;
      for (std::size_t i = 0; i < c.selectors.size(); ++i)
         p[c.selectors[i]] = static_cast<int>(i + 1) == state ? 1 : 0;
      return p;
   }
   bool inbounds(int x, const Q &value) const
   {
      const auto &v = s.vars[x];
      return (!v.haslb || value >= v.lb) && (!v.hasub || value <= v.ub) &&
             (!v.integral || denominator(value) == 1);
   }
   bool valid(const Count &c, long long state)
   {
      for (auto &p : point(c, state))
      {
         b.charge(32);
         if (!inbounds(p.first, p.second))
            return false;
      }
      return true;
   }
   V states(const Count &c, bool filter = false)
   {
      V out;
      if (c.encoded())
      {
         for (std::size_t i = 0; i < c.values.size(); ++i)
            if (!filter || valid(c, static_cast<int>(i)))
               out.push_back(static_cast<int>(i));
      }
      else
         for (auto v : c.levels)
            out.push_back(v);
      return out;
   }
   std::pair<A, Q> collapse(A a, Q constant = 0, int only = -1)
   {
      A out;
      for (auto &kv : counts)
      {
         auto &c = kv.second;
         if (!c.encoded() || (only >= 0 && c.x != only))
            continue;
         bool touched = false;
         for (auto x : owned(c))
            touched = touched || a.count(x);
         if (!touched)
            continue;
         if (c.levels.empty())
            throw Refusal("undecoded affine use");
         std::vector<Q> values;
         for (std::size_t i = 0; i < c.values.size(); ++i)
            values.push_back(get(a, c.x) * c.values[i] + (i ? get(a, c.selectors[i - 1]) : Q(0)));
         b.charge(64 * values.size());
         int t = -1;
         for (std::size_t i = 1; i < c.levels.size(); ++i)
            if (c.levels[i] != c.levels[0])
            {
               t = static_cast<int>(i);
               break;
            }
         if (t < 0)
            throw Refusal("constant encoding");
         Q factor = (values[t] - values[0]) / Q(c.levels[t] - c.levels[0]),
           shift = values[0] - factor * c.levels[0];
         for (std::size_t i = 0; i < values.size(); ++i)
            if (values[i] != factor * c.levels[i] + shift)
               throw Refusal("unmatched affine use");
         for (auto x : owned(c))
            a.erase(x);
         if (factor != 0)
            out[c.x] = factor;
         constant += shift;
      }
      for (auto &kv : a)
         if (kv.second != 0)
            out[kv.first] = kv.second;
      return {out, constant};
   }
   static void integer_local(const A &a, const Q &constant)
   {
      if (denominator(constant) != 1)
         throw Refusal("noninteger local row");
      for (auto &kv : a)
         if (denominator(kv.second) != 1)
            throw Refusal("noninteger local row");
   }
   bool holds(const Local &l, const A &values)
   {
      integer_local(l.a, l.constant);
      b.charge(64 * (l.a.size() + 1));
      Q q = l.constant;
      for (auto &kv : l.a)
      {
         auto t = values.find(kv.first);
         if (t == values.end())
            throw Refusal("row ownership");
         q += kv.second * t->second;
      }
      auto &row = s.rows[l.row];
      return (!row.haslhs || q >= row.lhs) && (!row.hasrhs || q <= row.rhs);
   }
   explicit Decoded(Source &source) : s(source), b(s.b)
   {
      std::vector<int> linear;
      std::set<int> used, factors, selector;
      std::size_t enclosing = 0;
      for (std::size_t r = 0; r < s.rows.size(); ++r)
         if (s.rows[r].terms.empty())
            linear.push_back(static_cast<int>(r));
      for (int r : linear)
      {
         b.charge(64 * (s.rows[r].affine.size() + 1));
         auto &row = s.rows[r];
         if (!row.haslhs || !row.hasrhs || row.lhs != row.rhs)
            continue;
         std::vector<int> xs;
         for (auto &kv : row.affine)
            if (kv.second == 1 && !s.vars[kv.first].binary)
               xs.push_back(kv.first);
         if (xs.size() != 1)
            continue;
         Count c;
         c.x = xs[0];
         bool all = true;
         for (auto &kv : row.affine)
            if (kv.first != c.x)
            {
               c.selectors.push_back(kv.first);
               all = all && s.vars[kv.first].binary;
            }
         if (!all || c.selectors.empty())
            continue;
         A amo;
         for (auto v : c.selectors)
            amo[v] = 1;
         std::vector<int> amos;
         for (int t : linear)
         {
            b.charge(64 * (s.rows[t].affine.size() + 1));
            auto &a = s.rows[t];
            if (!a.haslhs && a.hasrhs && a.rhs == 1 && a.affine == amo)
               amos.push_back(t);
         }
         if (amos.size() != 1)
            continue;
         for (auto v : c.selectors)
            if (!selector.insert(v).second)
               throw Refusal("shared encoding");
         if (!s.vars[c.x].integral &&
             ((s.vars[c.x].haslb && denominator(s.vars[c.x].lb) != 1) ||
              (s.vars[c.x].hasub && denominator(s.vars[c.x].ub) != 1)))
            throw Refusal("fractional image bound");
         c.definition = r;
         c.amo = amos[0];
         c.values.push_back(integer(row.rhs));
         for (auto v : c.selectors)
            c.values.push_back(integer(row.rhs - get(row.affine, v)));
         enclosing += c.values.size();
         if (enclosing > 200000)
            throw Refusal("domain enclosure");
         counts[c.x] = c;
         used.insert(r);
         used.insert(c.amo);
      }
      for (auto &row : s.rows)
         for (auto &term : row.terms)
         {
            auto f = s.incidence(term.second);
            factors.insert(f.begin(), f.end());
         }
      for (auto x : factors)
         if (!counts.count(x))
         {
            auto &v = s.vars[x];
            if (selector.count(x) || !v.integral || !v.haslb || !v.hasub)
               throw Refusal("factor domain");
            long long lo = integer(v.lb), hi = integer(v.ub);
            if (lo < 0 || hi < lo || hi - lo + 1 > 10000)
               throw Refusal("direct domain");
            enclosing += static_cast<std::size_t>(hi - lo + 1);
            if (enclosing > 200000)
               throw Refusal("domain enclosure");
            Count c;
            c.x = x;
            for (auto k = lo; k <= hi; ++k)
               c.levels.push_back(k);
            counts[x] = std::move(c);
         }
      // Fixed conservative tariff for all definition, ownership and affine-use
      // passes, including library scalar comparisons/copies and failed roles.
      std::uint64_t entries = 0;
      for (auto &row : s.rows)
         entries += row.affine.size() + row.terms.size() + 1;
      b.charge(256 * (counts.size() + 1) * entries);
      std::map<int, std::tuple<int, int, int>> links;
      std::uint64_t loweriterations = 0, upperiterations = 0;
      for (auto &kv : counts)
      {
         auto &c = kv.second;
         for (int r : linear)
         {
            if ((loweriterations++ & 1023ULL) == 0)
               b.check();
            if (used.count(r))
               continue;
            auto &row = s.rows[r];
            if (row.haslhs || !row.hasrhs)
               continue;
            auto own = owned(c), other = keys(row.affine);
            for (auto x : own)
               other.erase(x);
            if (other.size() != 1)
               continue;
            int y = *other.begin();
            if (factors.count(y) || selector.count(y) || !s.vars[y].binary || get(row.affine, y) != 1)
               continue;
            V levels = c.levels;
            if (c.encoded())
            {
               levels = {integer(row.rhs)};
               for (auto v : c.selectors)
                  levels.push_back(integer(row.rhs - get(row.affine, v)));
            }
            else if (get(row.affine, c.x) != -1 || row.rhs != 0)
               continue;
            if (*std::min_element(levels.begin(), levels.end()) < 0 ||
                std::set<long long>(levels.begin(), levels.end()).size() != levels.size())
               continue;
            V old = c.levels;
            c.levels = levels;
            std::vector<int> upper;
            for (int t : linear)
            {
               if ((upperiterations++ & 1023ULL) == 0)
                  b.check();
               if (used.count(t) || t == r)
                  continue;
               auto co = collapse(s.rows[t].affine, 0, c.x);
               auto &rowt = s.rows[t];
               if (!rowt.haslhs && rowt.hasrhs && keys(co.first) == std::set<int>{c.x, y} &&
                   get(co.first, c.x) == 1 && get(co.first, y) <= -1 && rowt.rhs == co.second)
               {
                  integer(-get(co.first, y));
                  upper.push_back(t);
               }
            }
            if (upper.size() == 1)
            {
               for (auto &l : links)
                  if (std::get<0>(l.second) == y)
                     throw Refusal("shared activation");
               links[c.x] = {y, r, upper[0]};
               used.insert(r);
               used.insert(upper[0]);
               break;
            }
            c.levels = old;
         }
      }
      if (links.empty())
         throw Refusal("activation links");
      for (auto &l : links)
      {
         ms.push_back(l.first);
         ys.push_back(std::get<0>(l.second));
      }
      for (std::size_t r = 0; r < s.rows.size(); ++r)
      {
         auto &row = s.rows[r];
         if (row.terms.empty())
            continue;
         if (row.haslhs == row.hasrhs)
            throw Refusal("demand sides");
         Q sign = row.haslhs ? 1 : -1, side = row.haslhs ? row.lhs : -row.rhs;
         std::map<int, std::tuple<int, Q, int>> terms;
         for (auto &term : row.terms)
         {
            auto vs = s.incidence(term.second);
            std::vector<int> mm;
            for (auto x : vs)
               if (links.count(x))
                  mm.push_back(x);
            if (vs.size() != 2 || mm.size() != 1)
               throw Refusal("two-count term");
            int m = mm[0];
            vs.erase(m);
            int a = *vs.begin();
            if (!counts.count(a) || terms.count(m))
               throw Refusal("slot term");
            auto &cm = counts[m];
            auto &ca = counts[a];
            auto mmstates = states(cm, true), astates = states(ca);
            if (mmstates.size() < 2)
               throw Refusal("multiplicity levels");
            long long m0 = mmstates[0], m1 = mmstates[1];
            long long mu0 = level(cm, m0), mu1 = level(cm, m1);
            V levels;
            for (auto av : astates)
            {
               Q vals[2];
               int index = 0;
               for (auto mv : {m0, m1})
               {
                  b.charge(64);
                  A p{{m, cm.encoded() ? Q(cm.values[mv]) : Q(mv)},
                      {a, ca.encoded() ? Q(ca.values[av]) : Q(av)}};
                  Q q = term.first * s.eval(term.second, p) + get(row.affine, m) * p[m];
                  if (cm.encoded() && mv)
                     q += get(row.affine, cm.selectors[mv - 1]);
                  vals[index++] = sign * q;
               }
               levels.push_back(integer((vals[1] - vals[0]) / Q(mu1 - mu0)));
            }
            if (std::set<long long>(levels.begin(), levels.end()).size() != levels.size() ||
                *std::min_element(levels.begin(), levels.end()) < 0 ||
                (!ca.levels.empty() && ca.levels != levels))
               throw Refusal("count levels");
            ca.levels = levels;
            terms[m] = {a, term.first, term.second};
         }
         if (terms.size() != ms.size())
            throw Refusal("missing slots");
         auto affine = collapse(row.affine);
         std::set<int> paired(ms.begin(), ms.end());
         for (auto &t : terms)
            paired.insert(std::get<0>(t.second));
         if (!subset(keys(affine.first), paired))
            throw Refusal("unpaired affine use");
         Q shift = sign * affine.second;
         V item;
         for (auto m : ms)
         {
            auto t = terms.at(m);
            int a = std::get<0>(t);
            item.push_back(a);
            auto &cm = counts[m];
            auto &ca = counts[a];
            bool first = true;
            Q kappa;
            for (auto mv : states(cm, true))
               for (auto av : states(ca))
               {
                  b.charge(64);
                  long long mu = level(cm, mv), aa = level(ca, av);
                  A p{{m, cm.encoded() ? Q(cm.values[mv]) : Q(mv)},
                      {a, ca.encoded() ? Q(ca.values[av]) : Q(av)}};
                  Q q = sign * (std::get<1>(t) * s.eval(std::get<2>(t), p) + get(affine.first, m) * mu +
                                get(affine.first, a) * aa) -
                        Q(mu) * aa;
                  integer(q);
                  if (first)
                  {
                     kappa = q;
                     first = false;
                  }
                  else if (q != kappa)
                     throw Refusal("grid identity");
               }
            shift += kappa;
         }
         demand.push_back(std::max(0LL, integer(side - shift)));
         items.push_back(item);
         used.insert(static_cast<int>(r));
      }
      if (items.empty() || *std::max_element(demand.begin(), demand.end()) == 0)
         throw Refusal("positive demand");
      std::set<int> content;
      for (auto &item : items)
         for (auto x : item)
            if (!content.insert(static_cast<int>(x)).second || links.count(static_cast<int>(x)))
               throw Refusal("shared content");
      if (counts.size() != content.size() + ms.size())
         throw Refusal("unowned encoding");
      std::set<int> ownership(ys.begin(), ys.end());
      for (auto &kv : counts)
      {
         auto own = owned(kv.second);
         ownership.insert(own.begin(), own.end());
      }
      if (ownership.size() != s.vars.size())
         throw Refusal("unowned variable");
      scalar.resize(ms.size());
      local.resize(ms.size());
      for (std::size_t r = 0; r < s.rows.size(); ++r)
      {
         if (used.count(static_cast<int>(r)))
            continue;
         auto co = collapse(s.rows[r].affine);
         integer_local(co.first, co.second);
         auto kk = keys(co.first);
         bool assigned = false;
         for (std::size_t j = 0; j < ms.size(); ++j)
         {
            std::set<int> contents;
            for (auto &item : items)
               contents.insert(static_cast<int>(item[j]));
            if (subset(kk, {ms[j], ys[j]}))
            {
               scalar[j].push_back({static_cast<int>(r), co.first, co.second});
               assigned = true;
               break;
            }
            if (subset(kk, contents))
            {
               local[j].push_back({static_cast<int>(r), co.first, co.second});
               assigned = true;
               break;
            }
         }
         if (!assigned || kk.empty())
            throw Refusal("cross-slot row");
      }
      for (std::size_t j = 0; j < ms.size(); ++j)
      {
         auto m = ms[j];
         auto &c = counts[m];
         auto link = links.at(m);
         for (int r : {std::get<1>(link), std::get<2>(link)})
         {
            auto co = collapse(s.rows[r].affine);
            scalar[j].push_back({r, co.first, co.second});
         }
         std::set<std::pair<int, long long>> admitted;
         for (auto state : states(c))
         {
            if (!valid(c, state))
               continue;
            auto mu = level(c, state);
            c.domain[mu] = state;
            for (int y : {0, 1})
            {
               b.charge(128);
               if (++b.domains > 200000)
                  throw Refusal("domain budget");
               if (!inbounds(ys[j], Q(y)))
                  continue;
               A vals{{m, Q(mu)}, {ys[j], Q(y)}};
               bool ok = true;
               for (auto &l : scalar[j])
                  if (!holds(l, vals))
                  {
                     ok = false;
                     break;
                  }
               if (ok)
                  admitted.insert({y, mu});
            }
         }
         long long u = 0;
         for (auto a : admitted)
            if (a.first)
               u = std::max(u, a.second);
         std::set<std::pair<int, long long>> expected{{0, 0}};
         for (long long v = 1; v <= u; ++v)
            expected.insert({1, v});
         if (u < 1 || admitted != expected)
            throw Refusal("multiplicity holes");
         for (auto it = c.domain.begin(); it != c.domain.end();)
         {
            if (it->first > u)
               it = c.domain.erase(it);
            else
               ++it;
         }
         caps.push_back(u);
      }
      for (auto x : content)
      {
         auto &c = counts[x];
         for (auto state : states(c))
         {
            b.charge(128);
            if (++b.domains > 200000)
               throw Refusal("domain budget");
            if (valid(c, state))
               c.domain[level(c, state)] = state;
         }
         if (c.domain.empty())
            throw Refusal("empty content domain");
      }
      auto obj = collapse(s.objective, s.offset);
      offset = obj.second;
      alpha = get(obj.first, ms[0]);
      if (alpha <= 0)
         throw Refusal("roll cost");
      for (auto m : ms)
         if (get(obj.first, m) != alpha)
            throw Refusal("heterogeneous roll cost");
      std::set<int> objowned(ms.begin(), ms.end());
      objowned.insert(ys.begin(), ys.end());
      if (!subset(keys(obj.first), objowned))
         throw Refusal("objective ownership");
      for (auto y : ys)
         fees.push_back(get(obj.first, y));
      order.resize(ms.size());
      std::iota(order.begin(), order.end(), 0);
      b.charge(4 * ms.size() * ms.size());
      std::sort(order.begin(), order.end(),
                [&](int a, int c) { return caps[a] != caps[c] ? caps[a] > caps[c] : fees[a] < fees[c]; });
      for (std::size_t j = 1; j < order.size(); ++j)
         if (fees[order[j]] < fees[order[j - 1]])
            throw Refusal("cap fee order");
      using Resource = std::pair<V, long long>;
      std::set<Resource> common;
      std::set<long long> commonknife;
      for (std::size_t j = 0; j < ms.size(); ++j)
      {
         std::set<Resource> resources;
         std::set<long long> knives;
         for (auto &l : local[j])
         {
            auto &r = s.rows[l.row];
            if (!r.hasrhs)
               continue;
            V co;
            bool positive = true;
            for (auto &item : items)
            {
               Q a = get(l.a, static_cast<int>(item[j]));
               if (a <= 0 || denominator(a) != 1)
               {
                  positive = false;
                  break;
               }
               co.push_back(integer(a));
            }
            if (!positive)
               continue;
            long long side = integer(r.rhs - l.constant);
            if (side < 1)
               continue;
            resources.insert({co, side});
            if (std::all_of(co.begin(), co.end(), [](long long a) { return a == 1; }))
               knives.insert(side);
         }
         if (j == 0)
         {
            common = resources;
            commonknife = knives;
         }
         else
         {
            std::set<Resource> next;
            std::set_intersection(common.begin(), common.end(), resources.begin(), resources.end(),
                                  std::inserter(next, next.end()));
            common = std::move(next);
            std::set<long long> q;
            std::set_intersection(commonknife.begin(), commonknife.end(), knives.begin(), knives.end(),
                                  std::inserter(q, q.end()));
            commonknife = std::move(q);
         }
      }
      if (common.empty())
         throw Refusal("common width");
      Q best = -1;
      for (auto &resource : common)
      {
         Q mass = 0;
         for (std::size_t i = 0; i < items.size(); ++i)
         {
            b.charge(64);
            mass += Q(resource.first[i]) * demand[i];
         }
         Q ratio = mass / resource.second;
         if (ratio > best)
         {
            best = ratio;
            weights = resource.first;
            width = resource.second;
         }
      }
      if (!commonknife.empty())
         knife = *commonknife.begin();
      std::vector<V> domains;
      for (auto &item : items)
      {
         std::set<long long> values;
         for (auto x : item)
            for (auto &v : counts[static_cast<int>(x)].domain)
               values.insert(v.first);
         domains.emplace_back(values.begin(), values.end());
      }
      V pattern;
      enumerate(0, 0, 0, domains, pattern);
      if (patterns.empty())
         throw Refusal("empty pattern pool");
   }
   void enumerate(std::size_t i, long long load, long long knives, const std::vector<V> &domains, V &pattern)
   {
      b.charge(64);
      if (i > 768)
         throw Refusal("pattern stack budget");
      if (load > width || (knife > 0 && knives > knife))
         return;
      if (i == domains.size())
      {
         int first = -1;
         for (std::size_t j = 0; j < ms.size(); ++j)
         {
            b.charge(128 * pattern.size());
            A values;
            bool ok = true;
            for (std::size_t t = 0; t < items.size(); ++t)
            {
               int x = static_cast<int>(items[t][j]);
               values[x] = Q(pattern[t]);
               ok = ok && counts[x].domain.count(pattern[t]);
            }
            if (ok)
               for (auto &l : local[j])
                  if (!holds(l, values))
                  {
                     ok = false;
                     break;
                  }
            if (first < 0)
               first = ok ? 1 : 0;
            else if (first != (ok ? 1 : 0))
               throw Refusal("heterogeneous patterns");
         }
         if (first)
         {
            if (patterns.size() >= 200000 ||
                (b.nodes * 1280ULL + (patterns.size() + 1) * pattern.size() * 64ULL) > 512ULL * 1024 * 1024)
               throw Refusal("pattern memory");
            patterns.push_back(pattern);
         }
         return;
      }
      for (auto v : domains[i])
      {
         b.charge(32);
         if (v > 0 && weights[i] > (width - load) / v)
            continue;
         pattern.push_back(v);
         enumerate(i + 1, load + weights[i] * v, knives + v, domains, pattern);
         pattern.pop_back();
      }
   }
   std::vector<Q> lift(const std::vector<std::pair<long long, V>> &columns)
   {
      std::vector<Q> p(s.vars.size(), Q(0));
      for (std::size_t rank = 0; rank < order.size(); ++rank)
      {
         int j = order[rank];
         long long mu = rank < columns.size() ? columns[rank].first : 0;
         const auto &pat = rank < columns.size() ? columns[rank].second : patterns[0];
         p[ys[j]] = rank < columns.size() ? 1 : 0;
         for (std::size_t i = 0; i <= items.size(); ++i)
         {
            int x = i == 0 ? ms[j] : static_cast<int>(items[i - 1][j]);
            long long value = i == 0 ? mu : pat[i - 1];
            auto &c = counts[x];
            for (auto &q : point(c, c.domain.at(value)))
               p[q.first] = q.second;
         }
      }
      return p;
   }
};
// Normalize to [1/2, 4) and bracket an integer square root. Reserve
// headroom so shifts and the exact square check stay within 2048 bits.
Q rootbound(const Q &q, bool upper)
{
   if (q < 0)
      throw Refusal("root enclosure");
   if (q == 0)
      return 0;
   Z n = numerator(q), d = denominator(q);
   int nb = static_cast<int>(boost::multiprecision::msb(n)) + 1;
   int db = static_cast<int>(boost::multiprecision::msb(d)) + 1;
   int precision = std::min(64, (2048 - std::max(nb, db) - 4) / 2);
   if (precision < 16)
      throw Refusal("root enclosure precision");
   int difference = nb - db;
   int exponent = 2 * (difference >= 0 ? difference / 2 : (difference - 1) / 2);
   int shift = 2 * precision - exponent;
   Z scaled = shift >= 0 ? Z((n << shift) / d) : Z(n / (d << -shift));
   Z root = sqrt(scaled);
   if (upper)
      ++root;
   shift = exponent / 2 - precision;
   Q value = shift >= 0 ? Q(root << shift) : Q(root) / Q(Z(1) << -shift);
   if ((upper && value * value <= q) || (!upper && value * value > q))
      throw Refusal("root enclosure check");
   return value;
}
Q sqrtup(const Q &q) { return rootbound(q, true); }
Q sqrtdown(const Q &q) { return rootbound(q, false); }
struct Envelope
{
   Q lo = 0, hi = 0, error = 0, variation = 0;
};
struct Certificate
{
   Decoded &d;
   Source &s;
   Budget &b;
   Q tolerance, u = Q(32) / Q(Z(1) << 52), delta = 0;
   std::vector<Q> eta, margins;
   std::vector<std::pair<Q, Q>> box;
   SCIP_Bool relativezero = FALSE;
   Q boundtau(const Q &side) const
   {
      return (tolerance + u) * std::max(Q(1), absq(side)) / (1 - tolerance - u);
   }
   Q rowtau(const Row &row) const
   {
      if (!row.linear)
         return tolerance + u;
      Q tau = 0;
      for (auto side : {std::make_pair(row.haslhs, row.lhs + row.constant),
                        std::make_pair(row.hasrhs, row.rhs + row.constant)})
         if (side.first)
         {
            Q value = boundtau(side.second);
            if (side.second == 0 && relativezero)
            {
               Q largest = 1;
               for (auto &a : row.affine)
                  largest = std::max(largest, absq(a.second) * std::max(absq(box[a.first].first),
                                                                        absq(box[a.first].second)));
               value = std::max(value, Q((tolerance + u) * largest / (1 - tolerance - u)));
            }
            tau = std::max(tau, value);
         }
      return tau;
   }
   explicit Certificate(Decoded &decoded) : d(decoded), s(d.s), b(d.b), tolerance(SCIPfeastol(s.scip))
   {
      SCIP_CALL_ABORT(SCIPgetBoolParam(s.scip, "constraints/linear/checkrelmaxabs", &relativezero));
      eta.resize(s.vars.size());
      box.resize(s.vars.size());
      std::set<int> definitions;
      for (std::size_t i = 0; i < s.vars.size(); ++i)
      {
         auto &v = s.vars[i];
         b.charge(64);
         if (v.integral)
         {
            if (!v.haslb || !v.hasub)
               throw Refusal("integer bound envelope");
            integer(v.lb);
            integer(v.ub);
            eta[i] = tolerance + u * std::max(Q(1), std::max(absq(v.lb), absq(v.ub)));
            if (boundtau(v.lb) + eta[i] >= 1 || boundtau(v.ub) + eta[i] >= 1)
               throw Refusal("rounded integer bound");
            box[i] = {v.lb - eta[i], v.ub + eta[i]};
         }
      }
      for (auto &kv : d.counts)
      {
         auto &c = kv.second;
         if (!c.encoded())
            continue;
         definitions.insert(c.definition);
         if (s.vars[c.x].integral)
            continue;
         auto &row = s.rows[c.definition];
         Q gsum = 0, rounding = 0;
         for (auto v : c.selectors)
         {
            gsum += absq(get(row.affine, v));
            rounding += absq(get(row.affine, v)) * eta[v];
         }
         Q amo = tolerance + u * (4 * c.selectors.size() + 8) * (c.selectors.size() + 1);
         for (auto v : c.selectors)
            amo += eta[v];
         if (amo >= 1)
            throw Refusal("at-most-one margin");
         Q gamma = u * (4 * row.affine.size() + 8);
         Q largest = 0;
         for (auto v : c.values)
            largest = std::max(largest, absq(Q(v)));
         Q error = gamma * (2 * largest + gsum + 1) / (1 - gamma);
         Q tau = boundtau(row.rhs + row.constant);
         if (relativezero && row.linear && row.rhs + row.constant == 0)
         {
            // The native zero-side check scales with the largest term, which
            // includes the unknown X itself. Solve that allowance outward
            // before using X's envelope; selector rounding is separate.
            Q magnitude = std::max(Q(1), std::max(largest, gsum)) + error + rounding;
            tau = (tolerance + u) * magnitude / (1 - 2 * (tolerance + u));
         }
         eta[c.x] = b.exact(tau + error + rounding);
         auto mm = std::minmax_element(c.values.begin(), c.values.end());
         box[c.x] = {Q(*mm.first) - eta[c.x], Q(*mm.second) + eta[c.x]};
         auto &v = s.vars[c.x];
         if (v.haslb && eta[c.x] + boundtau(v.lb) >= 1)
            throw Refusal("rounded continuous bound");
         if (v.hasub && eta[c.x] + boundtau(v.ub) >= 1)
            throw Refusal("rounded continuous bound");
      }
      for (std::size_t i = 0; i < s.vars.size(); ++i)
         if (!s.vars[i].integral && eta[i] == 0)
            throw Refusal("continuous ownership");
      for (std::size_t r = 0; r < s.rows.size(); ++r)
      {
         auto e = enclose(s.rows[r].expr);
         Q margin = b.exact(rowtau(s.rows[r]) + e.error + e.variation);
         margins.push_back(margin);
         bool definition = false;
         for (auto &kv : d.counts)
            if (kv.second.definition == static_cast<int>(r) && !s.vars[kv.first].integral)
               definition = true;
         if (!definition && margin >= 1)
            throw Refusal("row acceptance margin");
      }
      auto e = enclose(s.objexpr);
      delta = b.exact(e.error + e.variation);
   }
   Envelope enclose(int id)
   {
      b.charge(128);
      const auto &n = s.nodes[id];
      Envelope e;
      if (n.op == 'v')
      {
         e.lo = box[n.var].first;
         e.hi = box[n.var].second;
         e.variation = eta[n.var];
         return e;
      }
      if (n.op == 'c')
      {
         e.lo = e.hi = n.value;
         return e;
      }
      if (n.op == 's')
      {
         e.lo = e.hi = n.value;
         for (std::size_t i = 0; i < n.children.size(); ++i)
         {
            auto a = enclose(n.children[i]);
            Q c = n.coefficients[i];
            e.lo += c * (c >= 0 ? a.lo : a.hi);
            e.hi += c * (c >= 0 ? a.hi : a.lo);
            e.error += absq(c) * a.error + u * (absq(c) * std::max(absq(a.lo), absq(a.hi)) +
                                                std::max(absq(e.lo), absq(e.hi)) + 1);
            e.variation += absq(c) * a.variation;
         }
      }
      else if (n.op == 'p')
      {
         e.lo = e.hi = n.value;
         for (auto child : n.children)
         {
            auto a = enclose(child);
            Q em = std::max(absq(e.lo), absq(e.hi)), am = std::max(absq(a.lo), absq(a.hi));
            std::vector<Q> vals{e.lo * a.lo, e.lo * a.hi, e.hi * a.lo, e.hi * a.hi};
            e.lo = *std::min_element(vals.begin(), vals.end());
            e.hi = *std::max_element(vals.begin(), vals.end());
            e.error = em * a.error + am * e.error + e.error * a.error +
                      u * std::max(Q(1), std::max(absq(e.lo), absq(e.hi)));
            e.variation = em * a.variation + am * e.variation + e.variation * a.variation;
         }
      }
      else
      {
         auto a = enclose(n.children[0]);
         if (n.value == Q(1) / 2)
         {
            if (a.lo < 0)
               throw Refusal("accepted root domain");
            e.lo = sqrtdown(a.lo);
            e.hi = sqrtup(a.hi);
            if (a.lo > a.error)
            {
               Q lip = Q(1) / (2 * sqrtdown(a.lo - a.error));
               e.error = lip * a.error;
               e.variation = lip * a.variation;
            }
            else
            {
               e.error = sqrtup(a.error);
               e.variation = sqrtup(a.variation);
            }
         }
         else if (n.value == 0)
            e.lo = e.hi = 1;
         else if (n.value == 1)
            e = a;
         else
         {
            Q am = std::max(absq(a.lo), absq(a.hi));
            e.lo = a.lo <= 0 && a.hi >= 0 ? Q(0) : std::min(Q(a.lo * a.lo), Q(a.hi * a.hi));
            e.hi = am * am;
            e.error = 2 * am * a.error + a.error * a.error;
            e.variation = 2 * am * a.variation + a.variation * a.variation;
         }
      }
      e.error = b.exact(e.error + u * std::max(Q(1), std::max(absq(e.lo), absq(e.hi))));
      e.variation = b.exact(e.variation);
      return e;
   }
};
struct Column
{
   long long mu, waste;
   V pattern;
};
struct Search
{
   Decoded &d;
   Budget &b;
   V caps;
   std::vector<Column> cols;
   std::vector<std::pair<long long, V>> chosen, witness;
   Q bound = 0;
   std::vector<std::tuple<long long, int, bool>> verdicts;
   explicit Search(Decoded &decoded) : d(decoded), b(d.b)
   {
      for (auto j : d.order)
         caps.push_back(d.caps[j]);
      // All hot i64 arithmetic is justified before the first cell decision.
      Z rolls = 0, mass = 0, counts = 0;
      for (auto u : caps)
         rolls += u;
      for (std::size_t i = 0; i < d.demand.size(); ++i)
      {
         mass += Z(d.weights[i]) * d.demand[i];
         counts += d.demand[i];
         for (auto &p : d.patterns)
         {
            b.charge(64);
            if (Z(p[i]) * caps[0] > std::numeric_limits<long long>::max())
               throw Refusal("search arithmetic");
         }
      }
      if (Z(d.width) * rolls > std::numeric_limits<long long>::max() ||
          mass + d.width > std::numeric_limits<long long>::max() ||
          counts + std::max(1LL, d.knife) > std::numeric_limits<long long>::max())
         throw Refusal("search arithmetic");
      long long r0 = std::max(1LL, (mass.convert_to<long long>() + d.width - 1) / d.width), support = 0,
                total = 0;
      for (std::size_t i = 0; i < d.demand.size(); ++i)
      {
         b.charge(24);
         long long v = (d.demand[i] + caps[0] - 1) / caps[0];
         support += d.weights[i] * v;
         total += v;
      }
      int k0 = static_cast<int>(std::max(1LL, (support + d.width - 1) / d.width));
      if (d.knife)
         k0 = std::max(k0, static_cast<int>((total + d.knife - 1) / d.knife));
      struct Cell
      {
         Q cost, fee;
         long long r, upper;
         int k;
      };
      std::vector<Cell> heap;
      Q fee = 0;
      long long upper = 0;
      auto cmp = [&](const Cell &a, const Cell &c)
      {
         b.charge(32);
         return std::tie(a.cost, a.r, a.k) > std::tie(c.cost, c.r, c.k);
      };
      for (int k = 1; k <= static_cast<int>(caps.size()); ++k)
      {
         b.charge(64);
         fee += d.fees[d.order[k - 1]];
         upper += caps[k - 1];
         long long r = std::max(r0, static_cast<long long>(k));
         if (k >= k0 && r <= upper)
            heap.push_back({b.exact(d.offset + d.alpha * r + fee), fee, r, upper, k});
      }
      if (heap.empty())
         throw Refusal("all cells refuted");
      // A completed capacity floor survives incomplete heap initialization.
      bound = heap[0].cost;
      for (auto &c : heap)
         bound = std::min(bound, c.cost);
      try
      {
         std::make_heap(heap.begin(), heap.end(), cmp);
      }
      catch (const Limit &)
      {
         return;
      }
      while (!heap.empty())
      {
         Cell active = heap.front();
         bound = active.cost;
         bool feasible = false;
         try
         {
            feasible = cell(active.r, active.k);
         }
         catch (const Limit &)
         {
            return;
         }
         verdicts.emplace_back(active.r, active.k, feasible);
         if (feasible)
         {
            witness = chosen;
            return;
         }
         try
         {
            b.charge(64);
            std::pop_heap(heap.begin(), heap.end(), cmp);
            heap.pop_back();
            if (active.r < active.upper)
            {
               ++active.r;
               active.cost = b.exact(d.offset + d.alpha * active.r + active.fee);
               heap.push_back(active);
               std::push_heap(heap.begin(), heap.end(), cmp);
            }
         }
         catch (const Limit &)
         {
            verdicts.pop_back();
            return;
         }
      }
      throw Refusal("all cells refuted");
   }
   bool dfs(int begin, int depth, int k, long long rem, const V &residual, long long previous)
   {
      b.charge(8);
      int left = k - depth;
      if (left == 0)
      {
         if (rem != 0)
            return false;
         for (auto v : residual)
         {
            b.charge(4);
            if (v)
               return false;
         }
         return true;
      }
      long long maxr = 0;
      for (int t = depth; t < k; ++t)
      {
         b.charge(7);
         maxr += std::min(previous, caps[t]);
      }
      b.charge(8);
      if (rem < left || rem > maxr)
         return false;
      long long cap = std::min(previous, caps[depth]), mass = 0, support = 0, total = 0;
      for (std::size_t i = 0; i < residual.size(); ++i)
      {
         b.charge(20);
         long long v = (residual[i] + cap - 1) / cap;
         mass += d.weights[i] * residual[i];
         support += d.weights[i] * v;
         total += v;
      }
      b.charge(10);
      if (mass > d.width * rem || support > left * d.width || (d.knife && total > left * d.knife))
         return false;
      for (int index = begin; index < static_cast<int>(cols.size()); ++index)
      {
         b.charge(22);
         auto &c = cols[index];
         if (c.mu > caps[depth] || c.mu > rem - left + 1)
            continue;
         b.charge(5);
         if (rem - c.mu > (left - 1) * c.mu)
            break;
         V next(residual.size());
         b.charge(residual.size());
         for (std::size_t i = 0; i < residual.size(); ++i)
         {
            b.charge(12);
            next[i] = std::max(0LL, residual[i] - c.mu * c.pattern[i]);
         }
         b.charge(2 * (d.weights.size() + 2));
         chosen.push_back({c.mu, c.pattern});
         if (dfs(index, depth + 1, k, rem - c.mu, next, c.mu))
            return true;
         chosen.pop_back();
      }
      return false;
   }
   bool cell(long long rolls, int k)
   {
      // Bound both explicit recursion frames and column copies before allocation.
      if (k > 768 || static_cast<std::uint64_t>(k + 1) * (d.weights.size() * 16 + 512) > 1024ULL * 1024)
         throw Limit("search stack/storage");
      long long mass = 0;
      for (std::size_t i = 0; i < d.demand.size(); ++i)
      {
         b.charge(7);
         mass += d.weights[i] * d.demand[i];
      }
      long long excess = d.width * rolls - mass;
      cols.clear();
      chosen.clear();
      for (long long mu = caps[0]; mu >= 1; --mu)
      {
         b.charge(3);
         for (auto &p : d.patterns)
         {
            b.charge(6);
            long long waste = d.width * mu;
            for (std::size_t i = 0; i < p.size(); ++i)
            {
               b.charge(12);
               waste -= d.weights[i] * std::min(mu * p[i], d.demand[i]);
            }
            if (waste <= excess)
            {
               if ((cols.size() + 1) * (d.weights.size() * 16 + 128) + b.nodes * 1280ULL >
                   512ULL * 1024 * 1024)
                  throw Limit("column memory");
               b.charge(2 * (p.size() + 2));
               cols.push_back({mu, waste, p});
            }
         }
      }
      std::sort(cols.begin(), cols.end(),
                [&](const Column &a, const Column &c)
                {
                   b.charge(4 * (d.weights.size() + 2) + 7);
                   if (a.mu != c.mu)
                      return a.mu > c.mu;
                   b.charge(4);
                   if (a.waste != c.waste)
                      return a.waste < c.waste;
                   for (std::size_t i = 0; i < a.pattern.size(); ++i)
                   {
                      b.charge(7);
                      if (a.pattern[i] != c.pattern[i])
                         return a.pattern[i] < c.pattern[i];
                   }
                   return false;
                });
      return dfs(0, 0, k, rolls, d.demand, caps[0]);
   }
};
double downward(const Q &q)
{
   double v = q.convert_to<double>();
   if (!std::isfinite(v))
      throw Refusal("bound conversion");
   while (Q(v) > q)
      v = std::nextafter(v, -INFINITY);
   return std::nextafter(v, -INFINITY);
}
struct Data
{
   SCIP_Bool enabled = FALSE;
   int restartlimit = -2;
   bool attempted = false, published = false, applicable = false, reported = false;
   std::unique_ptr<Budget> budget;
   std::unique_ptr<Source> source;
   std::unique_ptr<Decoded> decoded;
   std::unique_ptr<Certificate> certificate;
   std::unique_ptr<Search> search;
   std::vector<Q> point;
   bool identity = false, exact = false;
   double internal = 0; // published floor, transformed units
   Q safe = 0;          // published floor, original units
   int failures = 0;
};
// Check a later incumbent against the paid floor or the exact optimum
// with the same precision required at publication.
// Keep it, so the contradiction stays visible, report it and stop the solve.
// Returns whether it reported.
bool reportBelowFloor(SCIP *scip, SCIP_SOL *sol, Data &d)
{
   if (!d.published)
      return false;
   double value = SCIPgetSolOrigObj(scip, sol);
   if (d.exact ? scip_optimum::objectivesWithin(scip, sol, d.safe, scip_optimum::publicationEpsilon(scip), true)
               : std::isfinite(value) && Q(value) >= d.safe && SCIPgetSolTransObj(scip, sol) >= d.internal)
      return false;
   // Enforcement and storage both run the adoption check on the same point: report it once.
   if (d.failures == 0)
   {
      ++d.failures;
      SCIPwarningMessage(scip, "trim-loss-cells: later incumbent %.17g below published bound %.17g; "
                               "contract failure\n", value, d.safe.convert_to<double>());
      SCIPinfoMessage(scip, nullptr, "[trim-loss-cells] contract_failures=%d later_incumbent=1\n", d.failures);
   }
   // The adoption hook cannot return an error; stop so the run cannot end as optimal.
   if (SCIPgetStage(scip) == SCIP_STAGE_SOLVING)
      (void)SCIPinterruptSolve(scip);
   return true;
}
SCIP_Bool adoption(SCIP *scip, SCIP_SOL *sol, void *ptr)
{
   auto &d = *static_cast<Data *>(ptr);
   if (!d.source || !d.certificate || !platformState())
      return FALSE;
   if (!SCIPadoptionAcceptedByOriginal(scip, sol, d.certificate->tolerance.convert_to<double>(),
                                       d.certificate->relativezero))
      return FALSE;
   for (std::size_t i = 0; i < d.source->vars.size(); ++i)
      if (d.source->vars[i].integral)
      {
         double x = SCIPgetSolVal(scip, sol, d.source->vars[i].var);
         if (!std::isfinite(x) || absq(Q(x) - Q(std::round(x))) > d.certificate->eta[i])
            return FALSE;
      }
   for (int j = 0; j < SCIPgetNVars(scip); ++j)
   {
      auto *v = SCIPgetVars(scip)[j];
      double value = SCIPgetSolVal(scip, sol, v);
      if (!std::isfinite(value))
         return FALSE;
      double lo = SCIPvarGetLbGlobal(v), hi = SCIPvarGetUbGlobal(v);
      if ((!SCIPisInfinity(scip, -lo) && Q(value) < Q(lo) - d.certificate->boundtau(Q(lo))) ||
          (!SCIPisInfinity(scip, hi) && Q(value) > Q(hi) + d.certificate->boundtau(Q(hi))))
         return FALSE;
   }
   (void)reportBelowFloor(scip, sol, d);
   return TRUE;
}
// Current affine substitutions are expanded exactly over their stored dyadics.
// Original bounds, row checks and original integrality stay effective through
// the adoption hook, including unchecked addSol routes.
Q certify_map(SCIP *scip, Data &data)
{
   if (!platformState())
      throw Refusal("floating platform changed");
   auto &s = *data.source;
   auto &b = *data.budget;
   auto &c = *data.certificate;
   if (Q(SCIPfeastol(scip)) > c.tolerance)
      throw Refusal("changed acceptance tolerance");
   if (SCIPgetNVars(scip) > 200000 || SCIPgetNConss(scip) > 200000)
      throw Refusal("current model budget");
   struct Expansion
   {
      A coefficients;
      Q constant = 0, magnitude = 0, error = 0;
      bool complete = false;
   };
   std::map<SCIP_VAR *, Expansion> memo;
   std::map<int, SCIP_VAR *> active;
   std::uint64_t entries = 0;
   std::function<const Expansion &(SCIP_VAR *, int)> expand = [&](SCIP_VAR *v, int depth) -> const Expansion &
   {
      b.charge(64);
      if (depth > 768)
         throw Refusal("aggregation depth");
      auto inserted = memo.emplace(v, Expansion());
      auto &out = inserted.first->second;
      if (!inserted.second)
      {
         if (!out.complete)
            throw Refusal("aggregation cycle");
         return out;
      }
      if (++b.nodes > 200000)
         throw Refusal("aggregation nodes");
      auto status = SCIPvarGetStatus(v);
      if (status == SCIP_VARSTATUS_LOOSE || status == SCIP_VARSTATUS_COLUMN)
      {
         double lo = SCIPvarGetLbGlobal(v), hi = SCIPvarGetUbGlobal(v);
         if (!std::isfinite(lo) || !std::isfinite(hi) || SCIPisInfinity(scip, -lo) ||
             SCIPisInfinity(scip, hi))
            throw Refusal("aggregation bound");
         int index = SCIPvarGetIndex(v);
         active[index] = v;
         out.coefficients[index] = 1;
         out.magnitude = std::max(Q(absq(Q(lo)) + c.boundtau(Q(lo))), Q(absq(Q(hi)) + c.boundtau(Q(hi))));
         ++entries;
      }
      else if (status == SCIP_VARSTATUS_FIXED)
      {
         out.constant = Q(SCIPvarGetLbGlobal(v));
         out.magnitude = absq(out.constant);
      }
      else
      {
         std::vector<std::pair<SCIP_VAR *, Q>> children;
         if (status == SCIP_VARSTATUS_AGGREGATED)
         {
            out.constant = Q(SCIPvarGetAggrConstant(v));
            children.emplace_back(SCIPvarGetAggrVar(v), Q(SCIPvarGetAggrScalar(v)));
         }
         else if (status == SCIP_VARSTATUS_MULTAGGR)
         {
            out.constant = Q(SCIPvarGetMultaggrConstant(v));
            int n = SCIPvarGetMultaggrNVars(v);
            b.charge(64 * static_cast<std::uint64_t>(n));
            if (n > 200000)
               throw Refusal("aggregation references");
            for (int j = 0; j < n; ++j)
               children.emplace_back(SCIPvarGetMultaggrVars(v)[j], Q(SCIPvarGetMultaggrScalars(v)[j]));
         }
         else if (status == SCIP_VARSTATUS_NEGATED)
         {
            out.constant = Q(SCIPvarGetNegationConstant(v));
            children.emplace_back(SCIPvarGetNegationVar(v), Q(-1));
         }
         else
            throw Refusal("aggregation status");
         out.magnitude = absq(out.constant);
         for (auto &child : children)
         {
            auto &part = expand(child.first, depth + 1);
            out.constant = b.exact(out.constant + child.second * part.constant);
            out.error = b.exact(out.error + absq(child.second) * part.error);
            out.magnitude = b.exact(out.magnitude + absq(child.second) * part.magnitude);
            for (auto &term : part.coefficients)
            {
               b.charge(128);
               if (!out.coefficients.count(term.first))
               {
                  ++entries;
                  if (entries > 200000 || b.nodes * 1280ULL + entries * 1536ULL > 512ULL * 1024 * 1024)
                     throw Refusal("aggregation storage");
               }
               out.coefficients[term.first] =
                   b.exact(get(out.coefficients, term.first) + child.second * term.second);
            }
         }
         Q gamma = c.u * (4 * children.size() + 8);
         if (gamma >= 1)
            throw Refusal("aggregation evaluation");
         out.error = b.exact(out.error + gamma * (out.magnitude + out.error + 1) / (1 - gamma));
      }
      out.complete = true;
      return out;
   };
   A objective;
   Q constant = s.offset, error = 0;
   int binarymulti = 0, continuousmulti = 0, aggregated = 0, fixed = 0;
   for (std::size_t i = 0; i < s.vars.size(); ++i)
   {
      b.charge(64);
      SCIP_VAR *t = nullptr;
      SCIP_CALL_ABORT(SCIPgetTransformedVar(scip, s.vars[i].var, &t));
      auto status = SCIPvarGetStatus(t);
      if (status == SCIP_VARSTATUS_MULTAGGR)
      {
         if (s.vars[i].binary)
            ++binarymulti;
         if (!s.vars[i].integral)
            ++continuousmulti;
      }
      if (status == SCIP_VARSTATUS_AGGREGATED)
         ++aggregated;
      if (status == SCIP_VARSTATUS_FIXED)
         ++fixed;
      auto &map = expand(t, 0);
      Q f = get(s.objective, static_cast<int>(i));
      if (s.vars[i].integral)
         integer(map.constant);
      for (auto &term : map.coefficients)
      {
         b.charge(128);
         if (s.vars[i].integral &&
             (denominator(term.second) != 1 || !SCIPvarIsIntegral(active.at(term.first))))
            throw Refusal("noninteger aggregation");
         if (f != 0)
            objective[term.first] = b.exact(get(objective, term.first) + f * term.second);
      }
      constant = b.exact(constant + f * map.constant);
      error = b.exact(error + absq(f) * map.error);
   }
   Q scale = Q(SCIPgetOrigObjscale(scip)) * Q(SCIPgetTransObjscale(scip));
   if (scale <= 0)
      throw Refusal("objective scale");
   Q offset = Q(SCIPgetOrigObjoffset(scip)) + scale * Q(SCIPgetTransObjoffset(scip));
   error += absq(offset - constant);
   Q objective_magnitude = absq(Q(SCIPgetTransObjoffset(scip)));
   for (int j = 0; j < SCIPgetNVars(scip); ++j)
   {
      b.charge(64);
      auto v = SCIPgetVars(scip)[j];
      if (SCIPvarGetObj(v) != 0)
         objective_magnitude =
             b.exact(objective_magnitude + absq(Q(SCIPvarGetObj(v))) * expand(v, 0).magnitude);
      Q diff = scale * Q(SCIPvarGetObj(v)) - get(objective, SCIPvarGetIndex(v));
      objective.erase(SCIPvarGetIndex(v));
      if (diff != 0)
      {
         double lo = SCIPvarGetLbGlobal(v), hi = SCIPvarGetUbGlobal(v);
         if (SCIPisInfinity(scip, -lo) || SCIPisInfinity(scip, hi))
            throw Refusal("objective map bounds");
         error += absq(diff) * std::max(Q(absq(Q(lo)) + c.boundtau(Q(lo))), Q(absq(Q(hi)) + c.boundtau(Q(hi))));
      }
   }
   for (auto &x : objective)
      if (x.second != 0)
         throw Refusal("unmapped objective column");
   // Before charging for floating objective evaluation, zero error certifies
   // exact agreement of the expanded coefficients and constant.
   data.identity = error == 0 && scale == 1 && s.offset == 0 && SCIPgetOrigObjoffset(scip) == 0 &&
                   SCIPgetTransObjoffset(scip) == 0;
   Q gamma = c.u * (4 * SCIPgetNVars(scip) + 16);
   if (gamma >= 1)
      throw Refusal("objective evaluation");
   error = b.exact(error + scale * gamma * (objective_magnitude + 1) / (1 - gamma));
   SCIPinfoMessage(scip, nullptr,
                   "[trim-loss-cells] binary_multaggr=%d continuous_multaggr=%d aggregated=%d fixed=%d\n",
                   binarymulti, continuousmulti, aggregated, fixed);
   return b.exact(error);
}
// A first feasible cell has an exact lower bound m and Source::check
// proves that its lift attains m. Only close on the stored lift, never
// install m as a bound in a continuing search. The shared guard checks
// m in both units. Also check the actual outward binary64 bound.
bool closesExactly(SCIP *scip, Budget &budget, const Q &m, SCIP_SOL *original, double &lower)
{
   if (!SCIPallowWeakDualReds(scip) || !platformState() || SCIPgetOrigObjscale(scip) != 1 ||
       SCIPgetTransObjscale(scip) != 1 || SCIPgetOrigObjoffset(scip) != 0 || SCIPgetTransObjoffset(scip) != 0 ||
       !SCIPpaidBoundTransport(scip, m, &lower) || !SCIPisGE(scip, lower, SCIPgetCutoffbound(scip)))
      return false;
   // One pass for each incumbent, then the witness comparison, objective
   // checks, reported bound check and comparison to the installed value.
   auto work = 128ULL * (SCIPgetNOrigVars(scip) + SCIPgetNVars(scip) + 1) * (SCIPgetNSols(scip) + 4ULL);
   if (!budget.chargeCompletion(work))
      return false;
   SCIP_SOL *best = scip_optimum::bestWithValues(scip, original);
   return scip_optimum::publicationAllowed(scip, m, best, best != nullptr) &&
          scip_optimum::objectivesWithin(scip, best, Q(lower), scip_optimum::publicationEpsilon(scip), false);
}
struct SolOwner
{
   SCIP *scip;
   SCIP_SOL *value = nullptr;
   explicit SolOwner(SCIP *s) : scip(s) {}
   ~SolOwner()
   {
      if (value != nullptr)
      {
         (void)SCIPfreeSol(scip, &value);
      }
   }
};
} // namespace trimloss
extern "C" SCIP_RETCODE SCIPexecuteTrimLossCellsPresolve(SCIP *scip)
{
   if (!scip->set->trimlosscells_enabled)
      return SCIP_OKAY;
   if (scip->set->trimlosscellsplugin == nullptr)
      scip->set->trimlosscellsplugin = new trimloss::Data;
   auto &d = *static_cast<trimloss::Data *>(scip->set->trimlosscellsplugin);
   if (d.attempted)
      return SCIP_OKAY;
   d.enabled = TRUE;
   d.attempted = true;
   SCIP_Real time = 0;
   SCIP_CALL(SCIPgetRealParam(scip, "limits/time", &time));
   d.budget = std::make_unique<trimloss::Budget>(time - SCIPgetSolvingTime(scip));
   d.budget->solver = scip;
   try
   {
      d.source = std::make_unique<trimloss::Source>(scip, *d.budget);
      d.decoded = std::make_unique<trimloss::Decoded>(*d.source);
      d.applicable = true;
      d.certificate = std::make_unique<trimloss::Certificate>(*d.decoded);
      // Reserve work and time for native checks and publication, all within
      // the same ten-billion-unit and five-second/remaining-time budget.
      double full = d.budget->share;
      d.budget->reserve = 4096 * (d.budget->nodes + d.source->vars.size() + d.source->rows.size() + 200000);
      d.budget->share = d.budget->optionalDeadline();
      d.search = std::make_unique<trimloss::Search>(*d.decoded);
      d.budget->share = full;
      d.budget->reserve = 0;
      if (!d.search->witness.empty())
      {
         d.point = d.decoded->lift(d.search->witness);
         if (d.source->check(d.point) != d.search->bound)
            throw trimloss::Refusal("witness objective");
      }
      d.budget->pause();
      return SCIP_OKAY;
   }
   catch (const std::exception &e)
   {
      SCIPinfoMessage(scip, nullptr, "[trim-loss-cells] refusal=%s\n", e.what());
      d.search.reset();
   }
   d.reported = true;
   SCIPinfoMessage(scip, nullptr, "[feature] name=trim-loss-cells applicable=%d acted=0 seconds=%.9f\n",
                   d.applicable ? 1 : 0, d.budget->seconds());
   return SCIP_OKAY;
}
extern "C" SCIP_RETCODE SCIPexecuteTrimLossCellsRoot(SCIP *scip)
{
   auto *data = static_cast<trimloss::Data *>(scip->set->trimlosscellsplugin);
   if (data == nullptr || !data->search || data->published || SCIPgetDepth(scip) != 0)
      return SCIP_OKAY;
   auto &d = *data;
   // An accepted witness survives a later refusal, including a solution limit.
   SCIP_Bool stored = FALSE;
   d.budget->resume();
   try
   {
      if (SCIPgetNRuns(scip) != 1)
         throw trimloss::Refusal("pending restart");
      auto error = trimloss::certify_map(scip, d);
      trimloss::SolOwner originalowner(scip), currentowner(scip);
      SCIP_SOL *&original = originalowner.value;
      SCIP_SOL *&current = currentowner.value;
      for (int i = 0; i < SCIPgetNSols(scip); ++i)
      {
         d.budget->charge(4096 * (d.source->nodes.size() + d.source->vars.size() + d.source->rows.size() + 1));
         d.budget->check();
         if (!trimloss::adoption(scip, SCIPgetSols(scip)[i], &d))
            throw trimloss::Refusal("existing incumbent");
      }
      if (!d.point.empty())
      {
         SCIP_CALL(SCIPcreateOrigSol(scip, &original, nullptr));
         SCIP_CALL(SCIPcreateSol(scip, &current, nullptr));
         std::set<SCIP_VAR *> assigned;
         for (std::size_t i = 0; i < d.point.size(); ++i)
         {
            d.budget->charge(64);
            SCIP_CALL(SCIPsetSolVal(scip, original, d.source->vars[i].var, d.point[i].convert_to<double>()));
            SCIP_VAR *t = nullptr;
            SCIP_CALL(SCIPgetTransformedVar(scip, d.source->vars[i].var, &t));
            if (SCIPvarIsActive(t))
            {
               SCIP_CALL(SCIPsetSolVal(scip, current, t, d.point[i].convert_to<double>()));
               assigned.insert(t);
            }
         }
         for (int i = 0; i < SCIPgetNVars(scip); ++i)
            if (!assigned.count(SCIPgetVars(scip)[i]) && !SCIPvarIsRelaxationOnly(SCIPgetVars(scip)[i]))
            {
               SCIP_CALL(SCIPfreeSol(scip, &original));
               SCIP_CALL(SCIPfreeSol(scip, &current));
               throw trimloss::Refusal("current witness column");
            }
         // Bound the full current check before native evaluation. Presolve
         // can expand expressions and introduce other constraint handlers.
         std::vector<SCIP_EXPR *> roots, pending, expressions;
         std::set<SCIP_EXPR *> seen;
         for (int r = 0; r < SCIPgetNConss(scip); ++r)
         {
            d.budget->charge(128);
            SCIP_CONS *cons = SCIPgetConss(scip)[r];
            int nvars = 0;
            SCIP_Bool known = FALSE;
            SCIP_CALL(SCIPgetConsNVars(scip, cons, &nvars, &known));
            if (!known || nvars < 0 || nvars > 200000 ||
                d.budget->nodes + static_cast<unsigned>(nvars) + 1 > 200000)
               throw trimloss::Refusal("current row budget");
            d.budget->nodes += static_cast<unsigned>(nvars) + 1;
            d.budget->charge(128 * (static_cast<std::uint64_t>(nvars) + 1));
            if (std::string(SCIPconshdlrGetName(SCIPconsGetHdlr(cons))) == "nonlinear")
            {
               auto *root = SCIPgetExprNonlinear(cons);
               roots.push_back(root);
               pending.push_back(root);
            }
         }
         while (!pending.empty())
         {
            d.budget->charge(128);
            auto *expr = pending.back();
            pending.pop_back();
            if (!seen.insert(expr).second)
               continue;
            if (++d.budget->nodes > 200000)
               throw trimloss::Refusal("current expression budget");
            expressions.push_back(expr);
            int n = SCIPexprGetNChildren(expr);
            d.budget->charge(64 * static_cast<std::uint64_t>(n));
            if (n > 200000 || pending.size() + static_cast<unsigned>(n) > 200000)
               throw trimloss::Refusal("current expression queue");
            for (int k = 0; k < n; ++k)
               pending.push_back(SCIPexprGetChildren(expr)[k]);
         }
         // Complete only relaxation-only auxiliaries from the bounded native
         // graph. One tag shares evaluations while the point stays unchanged.
         auto tag = SCIPgetExprNewSoltag(scip);
         for (auto *root : roots)
         {
            d.budget->check();
            SCIP_CALL(SCIPevalExpr(scip, root, current, tag));
         }
         for (auto *expr : expressions)
         {
            d.budget->charge(128);
            SCIP_VAR *aux = SCIPgetExprAuxVarNonlinear(expr);
            if (aux != nullptr && SCIPvarIsRelaxationOnly(aux))
            {
               double value = SCIPexprGetEvalValue(expr);
               if (!std::isfinite(value) || value == SCIP_INVALID)
                  throw trimloss::Refusal("auxiliary witness evaluation");
               SCIP_CALL(SCIPsetSolVal(scip, current, aux, value));
            }
         }
         d.budget->charge(4096 * (d.budget->nodes + d.source->vars.size() + SCIPgetNConss(scip)));
         SCIP_Bool ok = FALSE;
         SCIP_CALL(SCIPcheckSolOrig(scip, original, &ok, FALSE, TRUE));
         if (ok)
            SCIP_CALL(SCIPcheckSol(scip, current, FALSE, TRUE, TRUE, TRUE, TRUE, &ok));
         for (std::size_t i = 0; i < d.point.size() && ok; ++i)
            if (trimloss::Q(SCIPgetSolVal(scip, current, d.source->vars[i].var)) != d.point[i])
               ok = FALSE;
         SCIP_CALL(SCIPfreeSol(scip, &current));
         if (!ok)
         {
            SCIP_CALL(SCIPfreeSol(scip, &original));
            throw trimloss::Refusal("native witness check");
         }
      }
      trimloss::Q scale = trimloss::Q(SCIPgetOrigObjscale(scip)) * trimloss::Q(SCIPgetTransObjscale(scip));
      trimloss::Q offset =
          trimloss::Q(SCIPgetOrigObjoffset(scip)) + scale * trimloss::Q(SCIPgetTransObjoffset(scip));
      trimloss::Q safe = d.search->bound - d.certificate->delta - error;
      double internal = trimloss::downward((safe - offset) / scale);
      if (SCIPisInfinity(scip, std::fabs(internal)))
         throw trimloss::Refusal("native objective infinity");
      d.budget->charge();
      d.budget->check();
      if (!SCIPaddAdoptionCheck(scip, trimloss::adoption, &d))
         throw trimloss::Refusal("adoption check registry full");
      bool exact = false;
      double lower = 0;
      if (original)
      {
         // Check the pool before the offer too. Storage can evict a solution.
         bool eligible = d.identity && !SCIPisObjIntegral(scip) && SCIPallowWeakDualReds(scip);
         if (eligible)
         {
            auto work = 128ULL * (d.source->vars.size() + SCIPgetNVars(scip) + 1) * SCIPgetNSols(scip);
            eligible = d.budget->chargeCompletion(work) &&
                       scip_optimum::incumbentsCompatible(scip, d.search->bound);
            d.budget->check();
         }
         SCIP_CALL(SCIPtrySol(scip, original, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
         if (!stored && SCIPgetNSols(scip) == 0)
            throw trimloss::Refusal("incumbent adoption");
         d.budget->check();
         if (eligible && SCIPisLT(scip, internal, SCIPgetCutoffbound(scip)))
            exact = trimloss::closesExactly(scip, *d.budget, d.search->bound, original, lower);
         SCIP_CALL(SCIPfreeSol(scip, &original));
      }
      // Incumbent guard, immediately before installation and after the
      // witness was offered: no stored solution may lie below the floor.
      if (!SCIPpaidBoundIncumbentsCompatible(scip, internal, safe))
         throw trimloss::Refusal("incumbent below bound");
      d.budget->check();
      d.exact = exact;
      d.internal = exact ? lower : internal;
      d.safe = exact ? d.search->bound : safe;
      // Aggregations are legal only during presolving. Keep this certified
      // transformed map for the lifetime of the published bound; a restart
      // would run another presolve with a different floating objective map.
      SCIP_CALL(SCIPgetIntParam(scip, "presolving/maxrestarts", &d.restartlimit));
      SCIP_CALL(SCIPsetIntParam(scip, "presolving/maxrestarts", 0));
      // At the cutoff SCIP cuts off the root immediately. Arm the check
      // first, as the update can dispatch a dual-bound event.
      d.published = true;
      SCIP_CALL(SCIPupdateNodeLowerbound(scip, SCIPgetCurrentNode(scip), d.internal));
      SCIPinfoMessage(scip, nullptr, "[trim-loss-cells] certificate z=%s deltaq=%s maperror=%s safe=%s\n",
                      d.search->bound.str().c_str(), d.certificate->delta.str().c_str(), error.str().c_str(), safe.str().c_str());
      d.reported = true;
      SCIPinfoMessage(
          scip, nullptr,
          "[trim-loss-cells] work=%llu bound=%.17g delta=%.17g integral=%d scale=%.17g cutoff=%.17g exact=%d\n",
          static_cast<unsigned long long>(d.budget->work), exact ? lower : trimloss::downward(safe),
          d.certificate->delta.convert_to<double>(), SCIPisObjIntegral(scip), scale.convert_to<double>(),
          SCIPgetCutoffbound(scip), int(exact));
      SCIPinfoMessage(scip, nullptr, "[feature] name=trim-loss-cells applicable=1 acted=1 seconds=%.9f\n",
                      d.budget->seconds());
   }
   catch (const std::exception &e)
   {
      SCIPinfoMessage(scip, nullptr, "[trim-loss-cells] refusal=%s\n", e.what());
      SCIPinfoMessage(scip, nullptr, "[feature] name=trim-loss-cells applicable=1 acted=%d seconds=%.9f\n",
                      int(stored), d.budget->seconds());
      d.search.reset();
      d.reported = true;
      SCIPremoveAdoptionCheck(scip, trimloss::adoption, &d);
   }
   return SCIP_OKAY;
}
extern "C" void SCIPresetTrimLossCells(SCIP *scip)
{
   auto *d = static_cast<trimloss::Data *>(scip->set->trimlosscellsplugin);
   if (d != nullptr)
      SCIPremoveAdoptionCheck(scip, trimloss::adoption, d);
   if (d != nullptr && d->attempted && !d->reported && d->budget)
      SCIPinfoMessage(scip, nullptr, "[feature] name=trim-loss-cells applicable=%d acted=0 seconds=%.9f\n",
                      d->applicable ? 1 : 0, d->budget->seconds());
   if (d != nullptr && d->restartlimit >= -1)
   {
      int current = 0;
      if (SCIPgetIntParam(scip, "presolving/maxrestarts", &current) == SCIP_OKAY && current == 0)
         (void)SCIPsetIntParam(scip, "presolving/maxrestarts", d->restartlimit);
   }
   delete d;
   scip->set->trimlosscellsplugin = nullptr;
}
extern "C" SCIP_RETCODE SCIPincludePresolTrimlosscells(SCIP *scip)
{
   // Register only the switch: adding a sorted plugin can permute legacy ties.
   SCIP_CALL(SCIPaddBoolParam(scip, "presolving/trimlosscells/enabled",
                              "enable exact interchangeable pattern cells", &scip->set->trimlosscells_enabled,
                              FALSE, TRUE, nullptr, nullptr));
   return SCIP_OKAY;
}
