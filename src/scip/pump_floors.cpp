/* Certified affinity-law pump prices and fixed station-friction tangents.
 * Exact arithmetic is header-only Boost: scip::Rational is a stub in GMP-off
 * builds. See minlp-bench/report/topics/pump-floors/method.tex for the
 * numerical contract.
 *
 * The rows are certified on the presolved model, immediately before the search
 * starts (also after each restart), against the checks that SCIP applies to
 * candidate solutions during the search. While they are in use SCIP does not
 * restart, because a restart presolves the model again and would keep cuts and
 * conflicts derived from rows certified for the previous presolved model. The
 * rows are deleted before any later presolve.
 */
#include "scip/pump_floors.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/cons_varbound.h"
#include "scip/expr_pow.h"
#include "scip/expr_product.h"
#include "scip/expr_sum.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "scip/pub_expr.h"
#include "scip/pub_misc.h"
#include "scip/scip.h"
#include <algorithm>
#include <array>
#include <boost/multiprecision/cpp_int.hpp>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <deque>
#include <functional>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#if defined(__GLIBC__)
#include <gnu/libc-version.h>
#endif

namespace
{
using Q = boost::multiprecision::cpp_rational;
using Z = boost::multiprecision::cpp_int;
using Mon = std::vector<int>;
using Poly = std::map<Mon, Q>;
using Coeff = std::map<int, Q>;
struct Refusal : std::runtime_error
{
   using std::runtime_error::runtime_error;
};
struct Exhausted : std::runtime_error
{
   using std::runtime_error::runtime_error;
};
Q absq(const Q& x) { return x < 0 ? -x : x; }
Q maxq(const Q& a, const Q& b) { return a > b ? a : b; }
Q minq(const Q& a, const Q& b) { return a < b ? a : b; }
Q rational(double x)
{
   if (!std::isfinite(x))
      throw Refusal("nonfinite exact input");
   int e;
   double f = std::frexp(x, &e);
   Q q(static_cast<int64_t>(std::ldexp(f, 53)));
   e -= 53;
   // Force rational/rational division. The shipped Boost mixed-integer path
   // can leave a zero numerator unnormalised, which breaks exact zero tests.
   return e >= 0 ? Q(q * Q(Z(1) << e)) : Q(q / Q(Z(1) << -e));
}
// Both tagged e_pow.c implementations document a 0.54 ULP worst-case error.
// See method.tex for the versioned sources; unknown libms remain unsupported.
bool coveredLibm(const char* version) { return std::strcmp(version, "2.34") == 0 || std::strcmp(version, "2.39") == 0; }
struct Budget
{
   long work = 0;
   long limit = 1000000;
   double deadline;
   void pay(long n = 1)
   {
      work += n;
      if (work > limit || now() > deadline)
         throw Exhausted("work/deadline");
   }
   static double now()
   {
      return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
   }
   void check(const Q& q)
   {
      pay(0);
      Z a = numerator(q);
      if (a < 0)
         a = -a;
      Z b = denominator(q);
      if ((a != 0 && boost::multiprecision::msb(a) > 4095) || boost::multiprecision::msb(b) > 4095)
         throw Exhausted("exact bit size");
   }
};
struct Box
{
   bool finite = false;
   Q lo = 0, hi = 0;
   Box() = default;
   Box(Q l, Q h) : finite(true), lo(l), hi(h) {}
   Q mag() const
   {
      if (!finite)
         throw Refusal("unbounded premise");
      return maxq(absq(lo), absq(hi));
   }
};
Poly add(Poly p, const Poly& r, Q scale = 1)
{
   for (const auto& t : r)
   {
      p[t.first] += scale * t.second;
      if (p[t.first] == 0)
         p.erase(t.first);
   }
   if (p.size() > 64)
      throw Refusal("term count");
   return p;
}
Poly mul(const Poly& p, const Poly& r)
{
   Poly out;
   for (const auto& a : p)
      for (const auto& b : r)
      {
         Mon m = a.first;
         m.insert(m.end(), b.first.begin(), b.first.end());
         std::sort(m.begin(), m.end());
         if (m.size() > 4)
            throw Refusal("degree");
         out[m] += a.second * b.second;
      }
   if (out.size() > 64)
      throw Refusal("term count");
   return out;
}
Q magnitude(const Poly& p, const std::vector<Box>& box)
{
   Q out = 0;
   for (const auto& t : p)
   {
      Q v = absq(t.second);
      for (int j : t.first)
         v *= box[j].mag();
      out += v;
   }
   return out;
}
struct Node
{
   enum Kind
   {
      VAR,
      VALUE,
      SUM,
      PRODUCT,
      POWER
   } kind;
   int var = -1;
   int exponent = 0;
   Q constant = 0;
   std::vector<std::pair<int, Q>> children;
};
struct Row
{
   Poly p;
   Q side;
   bool eq = false, linear = false;
   std::vector<Node> nodes;
   Q band = 0;
   bool hasband = false;
};
struct Definition
{
   Poly p;
   int row;
   Q coefficient;
};
struct State
{
   SCIP_Bool enabled = FALSE;
   SCIP_Real feastol = 0;
   SCIP_Real epsilon = 0;
   bool installing = false;
   std::vector<SCIP_CONS*> rows;
};
struct Model
{
   SCIP* scip;
   Budget budget;
   Q eps, delta;
   std::vector<SCIP_VAR*> vars;
   std::map<SCIP_VAR*, int> index;
   std::vector<Box> box, original;
   std::vector<Row> rows;
   std::map<int, Definition> defs;
   std::set<int> binary;
   std::vector<std::vector<int>> bycol;
   int visits = 0;
   Model(SCIP* s) : scip(s), eps(0), delta(0) {}
   Poly parse(SCIP_EXPR* expr, std::vector<Node>& nodes, int depth = 0)
   {
      budget.pay();
      if (++visits > 100000 || depth > 64)
         throw Refusal("expression visits/depth");
      Poly p;
      Node node;
      if (SCIPisExprVar(scip, expr))
      {
         node.kind = Node::VAR;
         node.var = index.at(SCIPgetVarExprVar(expr));
         p[{node.var}] = 1;
      }
      else if (SCIPisExprValue(scip, expr))
      {
         node.kind = Node::VALUE;
         node.constant = rational(SCIPgetValueExprValue(expr));
         p[{}] = node.constant;
      }
      else if (SCIPisExprSum(scip, expr))
      {
         node.kind = Node::SUM;
         node.constant = rational(SCIPgetConstantExprSum(expr));
         p[{}] = node.constant;
         for (int i = 0; i < SCIPexprGetNChildren(expr); ++i)
         {
            Poly child = parse(SCIPexprGetChildren(expr)[i], nodes, depth + 1);
            Q coef = rational(SCIPgetCoefsExprSum(expr)[i]);
            node.children.push_back({nodes.size() - 1, coef});
            p = add(p, child, coef);
         }
      }
      else if (SCIPisExprProduct(scip, expr))
      {
         node.kind = Node::PRODUCT;
         node.constant = rational(SCIPgetCoefExprProduct(expr));
         p[{}] = node.constant;
         for (int i = 0; i < SCIPexprGetNChildren(expr); ++i)
         {
            Poly child = parse(SCIPexprGetChildren(expr)[i], nodes, depth + 1);
            node.children.push_back({nodes.size() - 1, 1});
            p = mul(p, child);
         }
      }
      else if (SCIPisExprPower(scip, expr))
      {
         double e = SCIPgetExponentExprPow(expr);
         if (e < 0 || e > 3 || e != std::floor(e))
            throw Refusal("power");
         node.kind = Node::POWER;
         node.exponent = (int)e;
         Poly child = parse(SCIPexprGetChildren(expr)[0], nodes, depth + 1);
         node.children.push_back({nodes.size() - 1, 1});
         p[{}] = 1;
         for (int i = 0; i < e; ++i)
            p = mul(p, child);
      }
      else
         throw Refusal("operator");
      budget.pay(p.size());
      for (const auto& t : p)
         budget.check(t.second);
      nodes.push_back(node);
      return p;
   }
   /* Absolute exact residual band alpha+theta*|unknown|. The latter permits
    * deriving finite accepted bounds for a free lift, without a guessed box.
    * glibc 2.34 and 2.39 dbl-64/e_pow.c gives 0.54 ULP for pow; 256u per stored
    * node also covers scalar arithmetic, side subtraction and comparison here.
    */
   std::pair<Q, Q> band(const Row& row, int unknown = -1)
   {
      // Unsimplified source graph, including ordered sums: cancelled exact
      // polynomials cannot bound floating evaluation error after amplification.
      using Aff = std::array<Q, 2>;
      using Value = std::pair<Aff, Aff>;
      auto checked = [&](Aff a) -> Aff
      {
         for (const auto& q : a)
            budget.check(q);
         return a;
      };
      auto plus = [&](const Aff& a, const Aff& b) -> Aff { return checked({{a[0] + b[0], a[1] + b[1]}}); };
      auto scale = [&](const Aff& a, Q c) -> Aff { return checked({{a[0] * c, a[1] * c}}); };
      auto times = [&](const Aff& a, const Aff& b) -> Aff
      {
         if (a[1] * b[1] != 0)
            throw Refusal("self dependence");
         return checked({{a[0] * b[0], a[0] * b[1] + a[1] * b[0]}});
      };
      const Aff zero{{0, 0}}, one{{1, 0}};
      const Q u = Q(1) / (Z(1) << 53), eta = Q(1) / (Z(1) << 1074);
      auto outward = [&](Value v) -> Value
      {
         for (auto* pair : {&v.first, &v.second})
            for (auto& q : *pair)
            {
               budget.check(q);
               double f = q.convert_to<double>();
               if (!std::isfinite(f))
                  throw Refusal("evaluation overflow");
               if (rational(f) < q)
                  f = std::nextafter(f, INFINITY);
               q = rational(f);
               budget.check(q);
            }
         return v;
      };
      auto product = [&](const Value& a, const Value& b) -> Value
      {
         Aff error = plus(plus(times(a.first, b.second), times(b.first, a.second)), times(a.second, b.second));
         error = plus(error, plus(scale(times(plus(a.first, a.second), plus(b.first, b.second)), u), Aff{{eta, 0}}));
         return {times(a.first, b.first), error};
      };
      std::vector<Value> values;
      for (const auto& node : row.nodes)
      {
         budget.pay(4);
         Value value;
         if (node.kind == Node::VAR)
            value = {node.var == unknown ? Aff{{0, 1}} : Aff{{box[node.var].mag(), 0}}, zero};
         else if (node.kind == Node::VALUE)
            value = {Aff{{absq(node.constant), 0}}, zero};
         else if (node.kind == Node::SUM)
         {
            value = {Aff{{absq(node.constant), 0}}, zero};
            for (const auto& item : node.children)
            {
               budget.pay();
               Value child = product(Value{Aff{{absq(item.second), 0}}, zero}, values[item.first]);
               Aff err = plus(value.second, child.second);
               err = plus(err, plus(scale(plus(plus(value.first, child.first), err), u), Aff{{eta, 0}}));
               value = outward({plus(value.first, child.first), err});
            }
         }
         else if (node.kind == Node::PRODUCT)
         {
            value = {Aff{{absq(node.constant), 0}}, zero};
            for (const auto& item : node.children)
            {
               budget.pay();
               value = outward(product(value, values[item.first]));
            }
         }
         else
         {
            value = {one, zero};
            for (int i = 0; i < node.exponent; ++i)
            {
               budget.pay();
               value = outward(product(value, values[node.children[0].first]));
            }
            value.second = plus(value.second, plus(scale(value.first, 2 * u), Aff{{2 * eta, 0}}));
         }
         value = outward(value);
         values.push_back(value);
      }
      Aff error = values.back().second;
      error[0] += row.linear ? eps * maxq(1, absq(row.side)) / (1 - eps) : eps;
      if (row.linear)
      {
         // In the LP, SCIP checks a linear or varbound row through its LP row,
         // whose coefficients within epsilon of an integer are rounded and whose
         // terms are summed in another order. Charge the coefficient change and
         // an order-independent rounding bound for that evaluation.
         Aff terms = zero;
         std::size_t n = 0;
         for (const auto& t : row.p)
         {
            budget.pay();
            // The row may be the negated copy of a stored side, and the
            // integrality test is not symmetric at its boundary: charge the
            // change if either sign would be rounded.
            double a = t.second.convert_to<double>();
            Q shift = 0;
            if (SCIPisIntegral(scip, a))
               shift = absq(rational(SCIPround(scip, a)) - t.second);
            if (SCIPisIntegral(scip, -a))
               shift = maxq(shift, absq(rational(SCIPround(scip, -a)) + t.second));
            Aff mag = t.first[0] == unknown ? Aff{{0, 1}} : Aff{{box[t.first[0]].mag(), 0}};
            error = plus(error, scale(mag, shift));
            terms = plus(terms, scale(mag, absq(t.second) + shift));
            ++n;
         }
         Q k = Q(2 * n + 2);
         Q gamma = k * u / (1 - k * u);
         error = plus(error, plus(scale(terms, gamma), Aff{{k * eta, 0}}));
      }
      error[0] = maxq(error[0], deleted(row, unknown));
      budget.check(error[0]);
      budget.check(error[1]);
      return {error[0], error[1]};
   }
   /* SCIP deletes a row that it finds redundant on the global box: linear and
    * varbound rows when their activity bounds, maintained in floating point,
    * reach the sides within the absolute numerics/epsilon (the slack below
    * charges epsilon and, for the drift of the maintained bounds, the
    * feasibility tolerance relative to the activity magnitude); nonlinear rows when their interval
    * activity lies within the sides relaxed by the feasibility tolerance. An accepted point
    * then only satisfies the bounds within their tolerance. With bt_i that
    * tolerance for column i and L_i a bound on |dp/dx_i| over the widened box,
    * such a point violates the row by at most slack + sum_i L_i bt_i. A row
    * with a column without finite bounds, or with the free lift, is never found
    * redundant.
    */
   Q deleted(const Row& row, int unknown)
   {
      std::map<int, Q> lipschitz;
      Q activity = 0;
      for (const auto& t : row.p)
      {
         budget.pay(t.first.size());
         std::map<int, int> exponent;
         for (int v : t.first)
         {
            if (v == unknown || !box[v].finite)
               return 0;
            ++exponent[v];
         }
         Q all = absq(t.second);
         for (const auto& e : exponent)
            for (int i = 0; i < e.second; ++i)
               all *= box[e.first].mag();
         activity += all;
         for (const auto& e : exponent)
         {
            Q partial = absq(t.second) * e.second;
            for (const auto& f : exponent)
               for (int i = 0; i < f.second - (f.first == e.first ? 1 : 0); ++i)
                  partial *= box[f.first].mag();
            lipschitz[e.first] += partial;
            budget.check(lipschitz[e.first]);
         }
         budget.check(activity);
      }
      const Q u = Q(1) / (Z(1) << 53), eta = Q(1) / (Z(1) << 1074);
      Q slack;
      if (row.linear)
      {
         Q k = Q(2 * row.p.size() + 2);
         // The redundancy test compares with the absolute numerics/epsilon.
         slack = eps * maxq(maxq(1, absq(row.side)), activity) / (1 - eps) + k * u / (1 - k * u) * activity + k * eta +
                 rational(SCIPepsilon(scip));
      }
      else
         slack = eps;
      for (const auto& l : lipschitz)
         slack += l.second * eps * maxq(1, box[l.first].mag()) / (1 - eps);
      budget.check(slack);
      return slack;
   }

   Q residual(int r)
   {
      if (!rows[r].hasband)
      {
         rows[r].band = band(rows[r]).first;
         rows[r].hasband = true;
      }
      return rows[r].band;
   }
   void capture()
   {
      eps = rational(SCIPfeastol(scip)) + Q(8) / (Z(1) << 53);
      delta = eps / (1 - eps);
      if (eps <= 0 || eps >= Q(1) / 100)
         throw Refusal("tolerance");
      // The rows are in use during the search, so their premises are the rows,
      // bounds and integrality of the presolved model that SCIP checks there.
      SCIP_VAR** vv = SCIPgetVars(scip);
      int n = SCIPgetNVars(scip);
      if (n > 100000)
         throw Refusal("capture size");
      for (int i = 0; i < n; ++i)
      {
         budget.pay();
         vars.push_back(vv[i]);
         index[vv[i]] = i;
         double l = SCIPvarGetLbGlobal(vv[i]), h = SCIPvarGetUbGlobal(vv[i]);
         if ((SCIPvarGetType(vv[i]) == SCIP_VARTYPE_BINARY || SCIPvarGetType(vv[i]) == SCIP_VARTYPE_INTEGER) &&
             l == 0.0 && h == 1.0)
            binary.insert(i);
         if (SCIPisInfinity(scip, -l) || SCIPisInfinity(scip, h))
         {
            box.emplace_back();
            original.emplace_back();
         }
         else
         {
            Q L = rational(l), H = rational(h);
            original.emplace_back(L, H);
            box.emplace_back(L - eps * maxq(1, absq(L)) / (1 - eps), H + eps * maxq(1, absq(H)) / (1 - eps));
         }
      }
      int nr = SCIPgetNConss(scip);
      SCIP_CONS** conss = SCIPgetConss(scip);
      if (nr > 100000)
         throw Refusal("row capture");
      for (int j = 0; j < nr; ++j)
      {
         SCIP_CONS* cons = conss[j];
         if (!SCIPconsIsChecked(cons))
            continue;
         std::string type = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
         Row row;
         double lhs, rhs;
         try
         {
            if (type == "linear")
            {
               row.linear = true;
               lhs = SCIPgetLhsLinear(scip, cons);
               rhs = SCIPgetRhsLinear(scip, cons);
               SCIP_VAR** v = SCIPgetVarsLinear(scip, cons);
               double* a = SCIPgetValsLinear(scip, cons);
               if (SCIPgetNVarsLinear(scip, cons) > 64)
                  throw Refusal("term count");
               Node sum;
               sum.kind = Node::SUM;
               for (int i = 0; i < SCIPgetNVarsLinear(scip, cons); ++i)
               {
                  budget.pay(4);
                  int k = index.at(v[i]);
                  if (row.p.count({k}))
                     throw Refusal("repeated column");
                  row.p[{k}] = rational(a[i]);
                  Node var;
                  var.kind = Node::VAR;
                  var.var = k;
                  row.nodes.push_back(var);
                  sum.children.push_back({row.nodes.size() - 1, rational(a[i])});
               }
               row.nodes.push_back(sum);
            }
            else if (type == "varbound")
            {
               // Checked as lhs <= x + c*y <= rhs with the relative comparison of
               // linear rows; the sum node bounds the product and the addition.
               row.linear = true;
               lhs = SCIPgetLhsVarbound(scip, cons);
               rhs = SCIPgetRhsVarbound(scip, cons);
               SCIP_VAR* v[2] = {SCIPgetVarVarbound(scip, cons), SCIPgetVbdvarVarbound(scip, cons)};
               double a[2] = {1.0, SCIPgetVbdcoefVarbound(scip, cons)};
               Node sum;
               sum.kind = Node::SUM;
               for (int i = 0; i < 2; ++i)
               {
                  budget.pay(4);
                  int k = index.at(v[i]);
                  if (row.p.count({k}))
                     throw Refusal("repeated column");
                  row.p[{k}] = rational(a[i]);
                  Node var;
                  var.kind = Node::VAR;
                  var.var = k;
                  row.nodes.push_back(var);
                  sum.children.push_back({row.nodes.size() - 1, rational(a[i])});
               }
               row.nodes.push_back(sum);
            }
            else if (type == "nonlinear")
            {
               lhs = SCIPgetLhsNonlinear(cons);
               rhs = SCIPgetRhsNonlinear(cons);
               row.p = parse(SCIPgetExprNonlinear(cons), row.nodes);
            }
            else
               continue;
         }
         catch (const Refusal&)
         {
            continue;
         }
         catch (const std::out_of_range&)
         {
            continue; // a column outside the presolved model's active columns
         }
         bool lfinite = !SCIPisInfinity(scip, -lhs), rfinite = !SCIPisInfinity(scip, rhs);
         // Checks clamp activities at SCIP's infinity; a finite side within reach
         // of the clamp could accept a point far beyond it.
         if ((lfinite && std::fabs(lhs) >= SCIPinfinity(scip) / 2) || (rfinite && std::fabs(rhs) >= SCIPinfinity(scip) / 2))
            continue;
         row.eq = lfinite && rfinite && lhs == rhs;
         Q constant = row.p.count({}) ? row.p.at({}) : Q(0);
         row.p.erase(Mon{});
         if (rfinite)
         {
            row.side = rational(rhs) - constant;
            rows.push_back(row);
         }
         if (lfinite && !row.eq)
         {
            for (auto& t : row.p)
               t.second = -t.second;
            row.side = constant - rational(lhs);
            rows.push_back(row);
         }
      }
      for (int j = 0; j < (int)rows.size(); ++j)
      {
         const Row& r = rows[j];
         if (!r.eq || r.side != 0 || r.p.size() != 2)
            continue;
         int output = -1;
         Mon mon;
         Q a, b;
         for (const auto& t : r.p)
         {
            if (t.first.size() == 1)
            {
               output = t.first[0];
               a = t.second;
            }
            else if (t.first.size() > 1)
            {
               mon = t.first;
               b = t.second;
            }
         }
         if (output >= 0 && !mon.empty() && std::find(mon.begin(), mon.end(), output) == mon.end())
            defs[output] = {Poly{{mon, -b / a}}, j, absq(a)};
      }
      for (int pass = 0; pass < 8; ++pass)
         for (int j = 0; j < (int)rows.size(); ++j)
         {
            const Row& r = rows[j];
            if (!r.eq || r.side != 0 || r.p.size() != 2)
               continue;
            auto a = r.p.begin(), b = std::next(a);
            if (a->first.size() != 1 || b->first.size() != 1)
               continue;
            int u = a->first[0], v = b->first[0];
            if (defs.count(u) && !defs.count(v))
               defs[v] = {Poly{{Mon{u}, -a->second / b->second}}, j, absq(b->second)};
            else if (defs.count(v) && !defs.count(u))
               defs[u] = {Poly{{Mon{v}, -b->second / a->second}}, j, absq(a->second)};
         }
      bycol.resize(n);
      for (int j = 0; j < (int)rows.size(); ++j)
      {
         bool linear = true;
         for (const auto& t : rows[j].p)
            if (t.first.size() != 1)
               linear = false;
         if (linear)
            for (const auto& t : rows[j].p)
               bycol[t.first[0]].push_back(j);
      }
   }
   void resolveLifts()
   {
      for (int pass = 0; pass < 9; ++pass)
         for (const auto& d : defs)
            if (!box[d.first].finite)
            {
               try
               {
                  Q B = magnitude(d.second.p, box);
                  auto bt = band(rows[d.second.row], d.first);
                  Q a = d.second.coefficient;
                  if (bt.second >= a)
                     continue;
                  Q bound = (a * B + bt.first) / (a - bt.second);
                  budget.check(bound);
                  box[d.first] = Box(-bound, bound);
               }
               catch (const Refusal&)
               {
               }
            }
   }
   std::pair<Poly, Q> expand(const Poly& p, int gate = -1, int depth = 0, std::set<int> trail = {})
   {
      if (depth > 8)
         throw Refusal("composition depth");
      Poly out;
      Q error = 0;
      for (const auto& t : p)
      {
         Poly product{{Mon{}, Q(1)}};
         Q err = 0;
         for (int v : t.first)
         {
            budget.pay();
            Poly ideal;
            Q e = 0;
            if (v == gate)
            {
               ideal[{}] = 1;
               e = delta;
            }
            else if (defs.count(v))
            {
               if (trail.count(v))
                  throw Refusal("definition cycle");
               auto next = trail;
               next.insert(v);
               auto part = expand(defs.at(v).p, gate, depth + 1, next);
               ideal = part.first;
               e = part.second + residual(defs.at(v).row) / defs.at(v).coefficient;
            }
            else
               ideal[{v}] = 1;
            Q B = magnitude(product, box), C = magnitude(ideal, box);
            err = B * e + C * err + err * e;
            product = mul(product, ideal);
         }
         out = add(out, product, t.second);
         error += absq(t.second) * err;
      }
      budget.check(error);
      return {out, error};
   }
   std::vector<Box> bounds(bool accepted)
   {
      auto b = accepted ? box : original;
      for (int pass = 0; pass < 3; ++pass)
         for (int j = 0; j < (int)rows.size(); ++j)
         {
            const Row& row = rows[j];
            bool lin = true;
            for (const auto& t : row.p)
               if (t.first.size() != 1)
                  lin = false;
            if (!lin)
               continue;
            Q band = 0;
            try
            {
               if (accepted)
                  band = residual(j);
            }
            catch (const Refusal&)
            {
               continue;
            }
            for (int sign : row.eq ? std::vector<int>{1, -1} : std::vector<int>{1})
               for (const auto& t : row.p)
               {
                  budget.pay(row.p.size());
                  int v = t.first[0];
                  if (!b[v].finite)
                     continue;
                  Q rem = 0;
                  bool ok = true;
                  for (const auto& u : row.p)
                     if (u.first != t.first)
                     {
                        int k = u.first[0];
                        if (!b[k].finite)
                        {
                           ok = false;
                           break;
                        }
                        Q a = sign * u.second;
                        rem += a * (a > 0 ? b[k].lo : b[k].hi);
                     }
                  if (ok)
                  {
                     Q a = sign * t.second, val = (sign * row.side + band - rem) / a;
                     budget.check(val);
                     if (a > 0)
                        b[v].hi = minq(b[v].hi, val);
                     else
                        b[v].lo = maxq(b[v].lo, val);
                  }
               }
         }
      return b;
   }
};
Q evaluate(const std::array<Q, 4>& p, Q x)
{
   Q v = 0;
   for (int j = 3; j >= 0; --j)
      v = v * x + p[j];
   return v;
}
Q lower(const std::array<Q, 4>& p, Q l, Q h)
{
   Q m = (l + h) / Q(2), r = (h - l) / Q(2);
   std::array<Q, 4> c{{evaluate(p, m), p[1] + 2 * p[2] * m + 3 * p[3] * m * m, p[2] + 3 * p[3] * m, p[3]}};
   return c[0] - absq(c[1]) * r + minq(0, c[2]) * r * r - absq(c[3]) * r * r * r;
}
bool certify(const std::array<Q, 4>& a, const std::array<Q, 3>& b, Q c, Q d, Q ql, Q qu, Q wl, Q wu, Q k,
             Budget& budget)
{
   if (ql < 0 || ql > qu || wl <= 0 || wl > wu || d <= 0 || k <= 0)
      return false;
   if (qu == 0)
      return true;
   std::array<Q, 4> f{{a[0], a[1] - k * c * b[0], a[2] - k * c * b[1], a[3] - k * c * b[2]}};
   Q lo = ql / wu, hi = qu / wl, split = qu / wu;
   std::set<Q> points{lo, split, hi};
   struct Part
   {
      Q l, h;
      std::array<Q, 4> negphi;
   };
   std::vector<Part> todo;
   auto append = [&](Q l, Q h)
   {
      std::array<Q, 4> p = h <= split ? std::array<Q, 4>{{d - wu * wu * b[0], -wu * wu * b[1], -wu * wu * b[2], 0}}
                                      : std::array<Q, 4>{{-qu * qu * b[0], -qu * qu * b[1], d - qu * qu * b[2], 0}};
      todo.push_back({l, h, p});
   };
   if (lo == hi)
      append(lo, hi);
   else
      for (auto it = points.begin(); std::next(it) != points.end(); ++it)
         append(*it, *std::next(it));
   int work = 0;
   while (!todo.empty())
   {
      auto p = todo.back();
      todo.pop_back();
      budget.pay(64);
      ++work;
      if (lower(p.negphi, p.l, p.h) > 0 || lower(f, p.l, p.h) >= 0)
         continue;
      if (p.l == p.h || work >= 4096)
         return false;
      Q mid = (p.l + p.h) / Q(2);
      budget.check(mid);
      todo.push_back({p.l, mid, p.negphi});
      todo.push_back({mid, p.h, p.negphi});
   }
   return true;
}
struct Pump
{
   int P, q, w, y, D;
   Q k, d, qu, qp, off, beta, ep, c, eh, el, A;
};
struct Output
{
   Coeff co;
   Q side;
};
struct Head
{
   int H;
   std::set<int> pair;
   std::array<Q, 3> b;
   Q error, scale;
   Poly polynomial;
};
// Only support is needed here. Coefficient cancellation can create false
// positives, but cannot hide a genuine head/cubic support in this overestimate.
template <class M> bool structuralCandidate(M& m)
{
   std::function<Mon(const Mon&, std::set<int>)> expand;
   expand = [&](const Mon& mon, std::set<int> trail) -> Mon
   {
      Mon out;
      for (int v : mon)
      {
         m.budget.pay();
         if (m.binary.count(v))
            continue;
         Mon part{v};
         if (m.defs.count(v))
         {
            if (trail.count(v) || trail.size() > 8)
               throw Refusal("screen definition cycle/depth");
            auto next = trail;
            next.insert(v);
            part = expand(m.defs.at(v).p.begin()->first, next);
         }
         out.insert(out.end(), part.begin(), part.end());
         if (out.size() > 3)
         {
            out.resize(4);
            return out;
         }
      }
      std::sort(out.begin(), out.end());
      return out;
   };
   std::map<std::set<int>, std::set<int>> heads;
   for (const auto& row : m.rows)
   {
      m.budget.pay();
      if (row.side != 0)
         continue;
      std::vector<Mon> support;
      std::set<int> linear;
      for (const auto& term : row.p)
      {
         support.push_back(expand(term.first, {}));
         if (term.first.size() == 1 && m.binary.count(term.first[0]))
            linear.insert(term.first[0]);
         if (support.back().size() == 1)
            linear.insert(support.back()[0]);
      }
      for (const auto& mon : support)
         if (mon.size() == 2)
         {
            std::set<int> key(mon.begin(), mon.end());
            for (int h : linear)
               if (!key.count(h))
                  heads[key].insert(h);
         }
   }
   auto compatible = [&](const std::set<int>& pair)
   {
      for (const auto& key : {pair, std::set<int>{*pair.begin()}, std::set<int>{*pair.rbegin()}})
         for (int h : heads[key])
            if (!pair.count(h))
               return true;
      return false;
   };
   for (const auto& row : m.rows)
   {
      m.budget.pay();
      if (row.eq || row.side != 0)
         continue;
      for (const auto& term : row.p)
      {
         if (term.first.size() != 1 || term.second >= 0 || SCIPvarGetObj(m.vars[term.first[0]]) <= 0)
            continue;
         std::set<int> singles;
         for (const auto& other : row.p)
         {
            if (other.first == term.first)
               continue;
            auto mon = expand(other.first, {});
            std::set<int> pair(mon.begin(), mon.end());
            if (mon.size() != 3 || pair.size() > 2)
               continue;
            if (pair.size() == 1)
               singles.insert(*pair.begin());
            else if (compatible(pair))
               return true;
         }
         for (int v : singles)
            for (int w : singles)
            {
               m.budget.pay();
               if (v != w && compatible({v, w}))
                  return true;
            }
      }
   }
   return false;
}

using FastPoly = std::map<Mon, double>;
struct FastRow
{
   FastPoly p;
   double side = 0;
   bool eq = false, homogeneous = false;
};
struct FastDefinition
{
   FastPoly p;
};
struct FastModel
{
   SCIP* scip;
   Budget budget;
   std::vector<SCIP_VAR*> vars;
   std::map<SCIP_VAR*, int> index;
   std::set<int> binary;
   std::vector<FastRow> rows;
   std::map<int, FastDefinition> defs;
   FastPoly multiply(const FastPoly& a, const FastPoly& b)
   {
      FastPoly p;
      for (const auto& x : a)
         for (const auto& y : b)
         {
            budget.pay();
            Mon mon = x.first;
            mon.insert(mon.end(), y.first.begin(), y.first.end());
            if (mon.size() > 4)
               throw Refusal("screen degree");
            std::sort(mon.begin(), mon.end());
            p[mon] += x.second * y.second;
         }
      if (p.size() > 64)
         throw Refusal("screen terms");
      return p;
   }
   FastPoly parse(SCIP_EXPR* e, int depth = 0)
   {
      budget.pay();
      if (depth > 64)
         throw Refusal("screen depth");
      FastPoly p;
      if (SCIPisExprVar(scip, e))
         p[{index.at(SCIPgetVarExprVar(e))}] = 1;
      else if (SCIPisExprValue(scip, e))
         p[{}] = SCIPgetValueExprValue(e);
      else if (SCIPisExprSum(scip, e))
      {
         p[{}] = SCIPgetConstantExprSum(e);
         for (int j = 0; j < SCIPexprGetNChildren(e); ++j)
         {
            auto child = parse(SCIPexprGetChildren(e)[j], depth + 1);
            for (const auto& t : child)
            {
               budget.pay();
               p[t.first] += SCIPgetCoefsExprSum(e)[j] * t.second;
            }
            if (p.size() > 64)
               throw Refusal("screen terms");
         }
      }
      else if (SCIPisExprProduct(scip, e))
      {
         p[{}] = SCIPgetCoefExprProduct(e);
         for (int j = 0; j < SCIPexprGetNChildren(e); ++j)
            p = multiply(p, parse(SCIPexprGetChildren(e)[j], depth + 1));
      }
      else if (SCIPisExprPower(scip, e))
      {
         double n = SCIPgetExponentExprPow(e);
         if (n < 0 || n > 3 || n != std::floor(n))
            throw Refusal("screen power");
         auto child = parse(SCIPexprGetChildren(e)[0], depth + 1);
         p[{}] = 1;
         for (int j = 0; j < (int)n; ++j)
            p = multiply(p, child);
      }
      else
         throw Refusal("screen operator");
      for (const auto& term : p)
      {
         Mon mon;
         for (int v : term.first)
            if (!binary.count(v))
               mon.push_back(v);
         if (mon.size() == 3 && std::set<int>(mon.begin(), mon.end()).size() <= 2)
            budget.limit = 1000000;
      }
      for (auto i = p.begin(); i != p.end();)
      {
         if (!std::isfinite(i->second))
            throw Refusal("screen arithmetic");
         if (i->second == 0)
            i = p.erase(i);
         else
            ++i;
      }
      return p;
   }
};
// This floating proposal is used only to refuse the optional feature. Every
// admitted candidate still needs the unchanged exact acceptance certificates.
bool preflight(SCIP* scip, double deadline)
{
   FastModel m;
   m.scip = scip;
   m.budget.deadline = deadline;
   m.budget.limit = 16384;
   int n = SCIPgetNVars(scip), nr = SCIPgetNConss(scip);
   if (n > 100000 || nr > 100000)
      return false;
   for (int j = 0; j < n; ++j)
   {
      m.budget.pay();
      auto* v = SCIPgetVars(scip)[j];
      m.vars.push_back(v);
      m.index[v] = j;
      if (SCIPvarGetType(v) != SCIP_VARTYPE_CONTINUOUS && SCIPvarGetLbGlobal(v) == 0 && SCIPvarGetUbGlobal(v) == 1)
         m.binary.insert(j);
   }
   for (int j = 0; j < nr; ++j)
   {
      auto* c = SCIPgetConss(scip)[j];
      if (!SCIPconsIsChecked(c))
         continue;
      FastRow row;
      double lhs, rhs;
      try
      {
         const char* type = SCIPconshdlrGetName(SCIPconsGetHdlr(c));
         if (std::strcmp(type, "linear") == 0)
         {
            int k = SCIPgetNVarsLinear(scip, c);
            if (k > 64)
               continue;
            for (int i = 0; i < k; ++i)
            {
               m.budget.pay();
               row.p[{m.index.at(SCIPgetVarsLinear(scip, c)[i])}] += SCIPgetValsLinear(scip, c)[i];
            }
            lhs = SCIPgetLhsLinear(scip, c);
            rhs = SCIPgetRhsLinear(scip, c);
         }
         else if (std::strcmp(type, "varbound") == 0)
         {
            m.budget.pay(2);
            row.p[{m.index.at(SCIPgetVarVarbound(scip, c))}] += 1.0;
            row.p[{m.index.at(SCIPgetVbdvarVarbound(scip, c))}] += SCIPgetVbdcoefVarbound(scip, c);
            lhs = SCIPgetLhsVarbound(scip, c);
            rhs = SCIPgetRhsVarbound(scip, c);
         }
         else if (std::strcmp(type, "nonlinear") == 0)
         {
            row.p = m.parse(SCIPgetExprNonlinear(c));
            lhs = SCIPgetLhsNonlinear(c);
            rhs = SCIPgetRhsNonlinear(c);
         }
         else
            continue;
      }
      catch (const Refusal&)
      {
         continue;
      }
      catch (const std::out_of_range&)
      {
         continue;
      }
      double constant = row.p.count({}) ? row.p.at({}) : 0;
      row.p.erase(Mon{});
      bool lo = !SCIPisInfinity(scip, -lhs), hi = !SCIPisInfinity(scip, rhs);
      row.eq = lo && hi && lhs == rhs;
      row.homogeneous = (hi && rhs == constant) || (lo && lhs == constant);
      if (!hi && lo)
         for (auto& t : row.p)
            t.second = -t.second;
      m.rows.push_back(row);
      if (row.eq && row.homogeneous && row.p.size() == 2)
      {
         int out = -1;
         Mon mon;
         for (const auto& t : row.p)
         {
            if (t.first.size() == 1)
               out = t.first[0];
            else if (t.first.size() > 1)
               mon = t.first;
         }
         if (out >= 0 && !mon.empty() && std::find(mon.begin(), mon.end(), out) == mon.end())
            m.defs[out] = {FastPoly{{mon, 1}}};
      }
   }
   for (int pass = 0; pass < 8; ++pass)
      for (const auto& r : m.rows)
      {
         m.budget.pay();
         if (!r.eq || !r.homogeneous || r.p.size() != 2)
            continue;
         auto a = r.p.begin(), b = std::next(a);
         if (a->first.size() != 1 || b->first.size() != 1)
            continue;
         int u = a->first[0], v = b->first[0];
         if (m.defs.count(u) && !m.defs.count(v))
            m.defs[v] = {FastPoly{{Mon{u}, 1}}};
         else if (m.defs.count(v) && !m.defs.count(u))
            m.defs[u] = {FastPoly{{Mon{v}, 1}}};
      }
   return structuralCandidate(m);
}

bool operatingDomains(SCIP* scip)
{
   int continuous = 0;
   bool speed = false, priced = false;
   for (int j = 0; j < SCIPgetNVars(scip); ++j)
   {
      auto* v = SCIPgetVars(scip)[j];
      priced |= SCIPvarGetObj(v) > 0;
      if (SCIPvarGetType(v) == SCIP_VARTYPE_CONTINUOUS)
      {
         ++continuous;
         double lb = SCIPvarGetLbGlobal(v);
         speed |= lb > 0 && !SCIPisInfinity(scip, lb);
      }
   }
   return priced && speed && continuous >= 2;
}

std::vector<Output> derive(Model& m, int& npumps, int& nstations)
{
   std::vector<Output> out;
   if (!structuralCandidate(m))
      return out;
   m.resolveLifts();
   std::vector<Pump> pumps;
   std::vector<Head> heads;
   for (const auto& d : m.defs)
   {
      try
      {
         auto p = m.expand(d.second.p);
         if (p.first.size() != 1)
            continue;
         const auto& t = *p.first.begin();
         if (t.first.size() == 2 && t.first[0] == t.first[1] && t.second > 0)
         {
            Q e = p.second + m.residual(d.second.row) / d.second.coefficient;
            int v = d.first;
            if (m.box[v].finite)
               m.box[v].lo = maxq(m.box[v].lo, -e);
            if (m.original[v].finite)
               m.original[v].lo = maxq(m.original[v].lo, 0);
         }
      }
      catch (const Refusal&)
      {
      }
   }
   auto exact = m.bounds(false), accepted = m.bounds(true);
   for (int j = 0; j < (int)m.rows.size(); ++j)
   {
      const Row& r = m.rows[j];
      if (r.side != 0)
         continue;
      try
      {
         auto p = m.expand(r.p);
         int H = -1;
         Q scale;
         std::set<int> pair;
         bool ok = true;
         for (const auto& t : p.first)
         {
            if (t.first.size() == 1)
            {
               if (H >= 0)
                  ok = false;
               H = t.first[0];
               scale = t.second;
            }
            else if (t.first.size() == 2)
               pair.insert(t.first.begin(), t.first.end());
            else
               ok = false;
         }
         if (!ok || H < 0 || pair.empty() || pair.size() > 2 || (!r.eq && scale <= 0))
            continue;
         Head head;
         head.H = H;
         head.pair = pair;
         head.error = (p.second + m.residual(j)) / absq(scale);
         head.scale = scale;
         head.polynomial = p.first;
         // The array is filled once q/w orientation is known below; keep both
         // coefficients indexed by the smaller pair member for now.
         int q = *pair.begin();
         head.b = {{0, 0, 0}};
         for (const auto& t : p.first)
            if (t.first.size() == 2)
               head.b[std::count(t.first.begin(), t.first.end(), q)] -= t.second / scale;
         heads.push_back(head);
      }
      catch (const Refusal&)
      {
      }
   }
   SCIPinfoMessage(m.scip, nullptr, "[pumpfloors] captured=%zu definitions=%zu binaries=%zu heads=%zu\n", m.rows.size(),
                   m.defs.size(), m.binary.size(), heads.size());
   std::array<int, 6> steps{{0, 0, 0, 0, 0, 0}};
   std::map<std::vector<Q>, Q> cache;
   for (int rowidx = 0; rowidx < (int)m.rows.size(); ++rowidx)
   {
      const Row& row = m.rows[rowidx];
      if (row.eq || row.side != 0)
         continue;
      int P = -1;
      Q c;
      bool lin = true;
      for (const auto& t : row.p)
      {
         if (t.first.size() != 1)
            continue;
         int v = t.first[0];
         if (SCIPvarGetObj(m.vars[v]) > 0 && t.second < 0)
         {
            if (P >= 0)
            {
               lin = false;
               break;
            }
            P = v;
            c = -t.second;
         }
      }
      if (!lin || P < 0)
         continue;
      ++steps[0];
      Poly remaining = row.p;
      remaining.erase({P});
      Poly expanded;
      try
      {
         expanded = m.expand(remaining).first;
      }
      catch (const Refusal&)
      {
         continue;
      }
      std::set<int> gates, pair;
      bool valid = true;
      for (const auto& t : expanded)
         for (int v : t.first)
            if (m.binary.count(v))
               gates.insert(v);
            else
               pair.insert(v);
      if (gates.size() > 1 || pair.size() != 2)
         continue;
      ++steps[1];
      int powergate = gates.empty() ? -1 : *gates.begin();
      int y = powergate;
      for (const auto& t : expanded)
      {
         int n = std::count(t.first.begin(), t.first.end(), y);
         if (n > 1 || t.first.size() - n != 3)
            valid = false;
      }
      if (!valid)
         continue;
      for (int q : pair)
      {
         int w = *pair.begin() == q ? *std::next(pair.begin()) : *pair.begin();
         y = powergate;
         if (SCIPvarGetType(m.vars[q]) != SCIP_VARTYPE_CONTINUOUS ||
             SCIPvarGetType(m.vars[w]) != SCIP_VARTYPE_CONTINUOUS)
            continue;
         if (y < 0)
         {
            std::set<int> possible;
            for (int j : m.bycol[q])
            {
               const Row& r = m.rows[j];
               if (r.side != 0 || r.p.size() != 2)
                  continue;
               for (const auto& t : r.p)
                  if (m.binary.count(t.first[0]))
                     possible.insert(t.first[0]);
            }
            if (possible.size() > 1)
               continue;
            if (!possible.empty())
               y = *possible.begin();
         }
         int lr = -1, ur = -1;
         Q ql = 0, qu = 0, la = 0, ua = 0;
         for (int j : m.bycol[q])
         {
            if (y < 0)
               break;
            m.budget.pay(m.rows[j].p.size());
            const Row& r = m.rows[j];
            if (r.side != 0 || r.p.size() != 2 || !r.p.count({y}) || r.eq)
               continue;
            Q a = r.p.at({q}), b = r.p.at({y});
            if (a * b >= 0)
               continue;
            if (a < 0 && (lr < 0 || -b / a > ql))
            {
               lr = j;
               ql = -b / a;
               la = -a;
            }
            if (a > 0 && (ur < 0 || -b / a < qu))
            {
               ur = j;
               qu = -b / a;
               ua = a;
            }
         }
         if (y < 0)
         {
            if (!m.original[q].finite || m.original[q].lo < 0)
               continue;
            ql = m.original[q].lo;
            qu = m.original[q].hi;
         }
         else if (lr < 0 || ur < 0)
            continue;
         if (ql < 0 || qu <= 0 || !m.original[w].finite || m.original[w].lo <= 0)
            continue;
         std::vector<Head> hm;
         for (const auto& h : heads)
            if (std::includes(pair.begin(), pair.end(), h.pair.begin(), h.pair.end()))
               hm.push_back(h);
         if (hm.size() != 1)
            continue;
         ++steps[2];
         Head h = hm[0];
         h.b = {{0, 0, 0}};
         for (const auto& t : h.polynomial)
            if (t.first.size() == 2)
               h.b[std::count(t.first.begin(), t.first.end(), q)] -= t.second / h.scale;
         int D = -1, linkidx = -1;
         Q linkscale = 0, M = 0;
         bool ambiguous = false;
         for (int j : m.bycol[h.H])
         {
            m.budget.pay(m.rows[j].p.size());
            const Row& r = m.rows[j];
            if (r.p.at({h.H}) >= 0)
               continue;
            bool unconditional = r.p.size() == 2 && r.side == 0;
            if (!unconditional &&
                (y < 0 || r.p.size() != 3 || !r.p.count({y}) || r.p.at({y}) <= 0 || r.side != r.p.at({y})))
               continue;
            for (const auto& t : r.p)
               if (t.first[0] != y && t.first[0] != h.H && t.second == -r.p.at({h.H}))
               {
                  if (D >= 0)
                  {
                     ambiguous = true;
                     break;
                  }
                  D = t.first[0];
                  linkidx = j;
                  linkscale = t.second;
                  M = unconditional ? Q(0) : Q(r.p.at({y}) / linkscale);
               }
         }
         if (ambiguous || D < 0 || !exact[D].finite || !accepted[D].finite || exact[D].lo <= 0)
            continue;
         ++steps[3];
         try
         {
            auto p = m.expand(remaining, y);
            std::array<Q, 4> a{{0, 0, 0, 0}};
            for (const auto& t : p.first)
               a[std::count(t.first.begin(), t.first.end(), q)] += t.second;
            Q d = exact[D].lo, eh = h.error, ep = p.second + m.residual(rowidx),
              el = m.residual(linkidx) / linkscale + M * m.delta;
            Q E = eh + el + maxq(0, d - accepted[D].lo),
              lowq = y < 0 ? maxq(0, m.box[q].lo) : maxq(0, ql * (1 - m.delta) - m.residual(lr) / la);
            Q highq = y < 0 ? m.box[q].hi : minq(m.box[q].hi, qu * (1 + m.delta) + m.residual(ur) / ua),
              wl = m.box[w].lo, wu = m.box[w].hi;
            if (d <= E || highq <= 0 || wl <= 0)
               continue;
            ++steps[4];
            std::vector<Q> key(a.begin(), a.end());
            key.insert(key.end(), h.b.begin(), h.b.end());
            for (Q x : std::vector<Q>{c, d - E, lowq, highq, wl, wu})
               key.push_back(x);
            Q k;
            if (cache.count(key))
               k = cache.at(key);
            else
            {
               double proposal = INFINITY;
               std::vector<double> points;
               double low = (lowq / wu).convert_to<double>(), high = (highq / wl).convert_to<double>();
               auto quadratic = [&](double A, double B, double C)
               {
                  if (A == 0)
                  {
                     if (B != 0)
                        points.push_back(-C / B);
                     return;
                  }
                  double discriminant = B * B - 4 * A * C;
                  if (discriminant >= 0)
                  {
                     points.push_back((-B - std::sqrt(discriminant)) / (2 * A));
                     points.push_back((-B + std::sqrt(discriminant)) / (2 * A));
                  }
               };
               double bv[3], av[4];
               for (int j = 0; j < 3; ++j)
                  bv[j] = h.b[j].convert_to<double>();
               for (int j = 0; j < 4; ++j)
                  av[j] = a[j].convert_to<double>();
               double W = wu.convert_to<double>(), F = highq.convert_to<double>(), head = (d - E).convert_to<double>();
               quadratic(W * W * bv[2], W * W * bv[1], W * W * bv[0] - head);
               quadratic(F * F * bv[2] - head, F * F * bv[1], F * F * bv[0]);
               double derivative[5] = {0, 0, 0, 0, 0};
               for (int i = 0; i < 4; ++i)
                  for (int j = 1; j <= 3; ++j)
                     if (i != j)
                        derivative[i + j - 1] += (i - j) * av[i] * bv[j - 1];
               auto gradient = [&](double x)
               {
                  double v = 0;
                  for (int j = 4; j >= 0; --j)
                     v = v * x + derivative[j];
                  return v;
               };
               for (int j = 0; j <= 256; ++j)
               {
                  double x = low + j * (high - low) / 256;
                  points.push_back(x);
                  if (j > 0)
                  {
                     double left = low + (j - 1) * (high - low) / 256, right = x;
                     if (gradient(left) * gradient(right) < 0)
                     {
                        for (int k = 0; k < 60; ++k)
                        {
                           double mid = (left + right) / 2;
                           if (gradient(left) * gradient(mid) <= 0)
                              right = mid;
                           else
                              left = mid;
                        }
                        points.push_back((left + right) / 2);
                     }
                  }
               }
               for (double ratio : points)
               {
                  if (!std::isfinite(ratio) || ratio <= 0 || ratio < low || ratio > high)
                     continue;
                  double hv = bv[0] + ratio * (bv[1] + ratio * bv[2]);
                  double speed = std::min(W, F / ratio);
                  if (hv <= 0 || speed * speed * hv < head * (1 - 1e-12))
                     continue;
                  double pv = av[0] + ratio * (av[1] + ratio * (av[2] + ratio * av[3]));
                  proposal = std::min(proposal, pv / (c.convert_to<double>() * ratio * hv));
               }
               if (!std::isfinite(proposal) || proposal <= 0)
                  continue;
               k = rational(std::floor(proposal * (1 - 1e-5) * std::ldexp(1., 36))) / Q(Z(1) << 36);
               bool ok = false;
               for (int attempt = 0; attempt < 3; ++attempt)
               {
                  if (certify(a, h.b, c, d - E, lowq, highq, wl, wu, k, m.budget))
                  {
                     ok = true;
                     break;
                  }
                  k /= Q(2);
               }
               if (!ok)
                  continue;
               cache[key] = k;
            }
            Q beta = maxq(0, -m.box[P].lo), off = y < 0 ? Q(0) : maxq(0, qu * m.delta + m.residual(ur) / ua);
            Q A = maxq(beta, maxq(k * highq * E + ep / c, k * d * off + beta));
            if (A > k * d * qu / Q(100))
               continue;
            ++steps[5];
            pumps.push_back({P, q, w, y, D, k, d, qu, highq, off, beta, ep, c, eh, el, A});
         }
         catch (const Refusal&)
         {
         }
         break;
      }
   }
   SCIPinfoMessage(m.scip, nullptr, "[pumpfloors] stages=%d,%d,%d,%d,%d,%d\n", steps[0], steps[1], steps[2], steps[3],
                   steps[4], steps[5]);
   for (const auto& p : pumps)
      out.push_back({Coeff{{p.P, 1}, {p.q, -p.k * p.d}}, -p.A});
   npumps = pumps.size();
   std::vector<int> parent(m.vars.size());
   for (int j = 0; j < (int)parent.size(); ++j)
      parent[j] = j;
   auto root = [&](int v)
   {
      while (parent[v] != v)
         v = parent[v];
      return v;
   };
   for (const auto& r : m.rows)
      if (r.eq && r.side == 0 && r.p.size() == 2)
      {
         auto a = r.p.begin(), b = std::next(a);
         if (a->first.size() == 1 && b->first.size() == 1 && absq(a->second) == 1 && a->second == -b->second)
            parent[root(a->first[0])] = root(b->first[0]);
      }
   struct Loss
   {
      int L, X;
      Q r, e;
   };
   std::map<int, std::vector<Loss>> losses;
   for (const auto& d : m.defs)
      try
      {
         auto p = m.expand(d.second.p);
         if (p.first.size() != 1)
            continue;
         const auto& t = *p.first.begin();
         if (t.first.size() == 2 && t.first[0] == t.first[1] && t.second > 0)
            losses[root(t.first[0])].push_back(
                {d.first, t.first[0], t.second, p.second + m.residual(d.second.row) / d.second.coefficient});
      }
      catch (const Refusal&)
      {
      }
   std::map<int, std::vector<Pump>> groups;
   for (const auto& p : pumps)
      groups[p.D].push_back(p);
   std::set<int> allqs;
   for (const auto& p : pumps)
      allqs.insert(p.q);
   std::map<std::set<int>, std::vector<int>> totals;
   for (int j = 0; j < (int)m.rows.size(); ++j)
   {
      const Row& row = m.rows[j];
      m.budget.pay(row.p.size());
      if (!row.eq || row.side != 0)
         continue;
      std::set<int> qset;
      int other = 0;
      bool linear = true;
      for (const auto& t : row.p)
      {
         if (t.first.size() != 1)
         {
            linear = false;
            break;
         }
         if (allqs.count(t.first[0]))
            qset.insert(t.first[0]);
         else
            ++other;
      }
      if (linear && !qset.empty() && other == 1)
         totals[qset].push_back(j);
   }
   for (const auto& entry : groups)
   {
      int D = entry.first;
      const auto& group = entry.second;
      std::set<int> qs;
      for (const auto& p : group)
         qs.insert(p.q);
      if (qs.size() != group.size())
         continue; // The pipe identity must count every pump flow exactly once.
      struct Witness
      {
         Loss loss;
         Q RX, TL, Es;
      };
      std::vector<Witness> witnesses;
      for (int j : totals[qs])
      {
         const Row& total = m.rows[j];
         m.budget.pay(total.p.size());
         if (!total.eq || total.side != 0 || total.p.size() != qs.size() + 1)
            continue;
         int V = -1;
         bool ok = true;
         for (const auto& t : total.p)
         {
            if (t.first.size() != 1)
            {
               ok = false;
               break;
            }
            if (!qs.count(t.first[0]))
            {
               if (V >= 0)
                  ok = false;
               V = t.first[0];
            }
         }
         if (!ok || V < 0)
            continue;
         for (int q : qs)
            if (!total.p.count({q}) || total.p.at({q}) != -total.p.at({V}))
               ok = false;
         if (!ok)
            continue;
         for (const auto& loss : losses[root(V)])
         {
            Q RX = -1;
            std::deque<std::pair<int, Q>> aliases{{V, Q(0)}};
            std::set<int> seen;
            while (!aliases.empty())
            {
               auto item = aliases.front();
               aliases.pop_front();
               int v = item.first;
               if (v == loss.X)
               {
                  RX = item.second + m.residual(j) / absq(total.p.at({V}));
                  break;
               }
               if (!seen.insert(v).second)
                  continue;
               for (int k : m.bycol[v])
               {
                  const Row& r = m.rows[k];
                  if (!r.eq || r.side != 0 || r.p.size() != 2)
                     continue;
                  auto a = r.p.begin(), b = std::next(a);
                  if (absq(a->second) != 1 || a->second != -b->second)
                     continue;
                  int u = a->first[0] == v ? b->first[0] : a->first[0];
                  aliases.push_back({u, item.second + m.residual(k)});
               }
            }
            if (RX < 0)
               continue;
            struct Path
            {
               Coeff co;
               Q z, e;
               int depth;
            };
            std::deque<Path> todo{{Coeff{{D, 1}, {loss.L, -1}}, Q(0), Q(0), 0}};
            std::set<std::pair<Coeff, Q>> visited;
            bool found = false;
            Q best = 0, Es = 0;
            while (!todo.empty())
            {
               Path p = todo.front();
               todo.pop_front();
               m.budget.pay(p.co.size());
               if (!visited.insert({p.co, p.z}).second)
                  continue;
               if (!p.co.count(D) && !p.co.count(loss.L))
               {
                  Q nom = p.z, acc = p.z - p.e;
                  bool finite = true;
                  for (const auto& t : p.co)
                  {
                     if (!exact[t.first].finite || !accepted[t.first].finite)
                     {
                        finite = false;
                        break;
                     }
                     nom += t.second * (t.second > 0 ? exact[t.first].lo : exact[t.first].hi);
                     acc += t.second * (t.second > 0 ? accepted[t.first].lo : accepted[t.first].hi);
                  }
                  if (finite && nom > 0 && (!found || nom > best))
                  {
                     best = nom;
                     Es = maxq(0, nom - acc) + loss.e;
                     found = true;
                  }
               }
               if (p.depth >= 3)
                  continue;
               for (const auto& t : p.co)
                  for (int k : m.bycol[t.first])
                  {
                     const Row& r = m.rows[k];
                     if (!r.eq)
                        continue;
                     Q scale = t.second / r.p.at({t.first});
                     Coeff co = p.co;
                     for (const auto& u : r.p)
                     {
                        co[u.first[0]] -= scale * u.second;
                        if (co[u.first[0]] == 0)
                           co.erase(u.first[0]);
                     }
                     if (co.size() <= 4)
                        todo.push_back({co, p.z + scale * r.side, p.e + absq(scale) * m.residual(k), p.depth + 1});
                  }
            }
            if (found)
               witnesses.push_back({loss, RX, best, Es});
         }
      }
      if (witnesses.empty())
         continue;
      auto wit = *std::max_element(witnesses.begin(), witnesses.end(),
                                   [](const Witness& a, const Witness& b) { return a.loss.r < b.loss.r; });
      Q r = wit.loss.r, TL = wit.TL, nu = 0, U = 0, U0 = 0, Bs = 0;
      Q BD = m.box[D].mag(), BX = m.box[wit.loss.X].mag();
      for (const auto& p : group)
      {
         Q ni = maxq(0, -m.box[p.q].lo);
         nu += ni;
         U += p.qp;
         U0 += p.qu;
         Bs += maxq(p.qp * (p.eh + p.el) + p.ep / (p.c * p.k), p.beta / p.k + BD * maxq(ni, p.off));
      }
      Q BQ = maxq(nu, U), C = maxq(U * (wit.Es + r * wit.RX * (BX + BQ)), nu * (BD + absq(TL) + r * nu * nu));
      Q A = Bs + C + r * nu * nu * nu;
      if (A > (TL * U0 + r * U0 * U0 * U0) / Q(100))
         continue;
      for (int j = 0; j < 9; ++j)
      {
         Q t = j * U0 / Q(8);
         Coeff co;
         for (const auto& p : group)
         {
            co[p.P] += 1 / p.k;
            co[p.q] -= TL + 3 * r * t * t;
         }
         out.push_back({co, -2 * r * t * t * t - A});
      }
      ++nstations;
   }
   return out;
}
State* state(SCIP* scip)
{
   SCIP_PARAM* p = SCIPgetParam(scip, "constraints/nonlinear/pumpfloors");
   return p ? reinterpret_cast<State*>(SCIPparamGetData(p)) : nullptr;
}
SCIP_RETCODE clear(SCIP* scip, State* s)
{
   // The rows live in the presolved model. Before another presolve they are
   // deleted, so that presolve never derives reductions from them; when the
   // transformed problem is freed, only our references are released.
   SCIP_STAGE stage = SCIPgetStage(scip);
   bool transformed = stage == SCIP_STAGE_TRANSFORMED || stage == SCIP_STAGE_INITPRESOLVE ||
                      stage == SCIP_STAGE_PRESOLVING || stage == SCIP_STAGE_EXITPRESOLVE;
   for (auto& cons : s->rows)
   {
      // Rows built by a direct call in the problem stage are original constraints.
      bool deletable = SCIPconsIsOriginal(cons) ? stage == SCIP_STAGE_PROBLEM : transformed;
      if (deletable && SCIPconsIsAdded(cons) && !SCIPconsIsDeleted(cons))
         SCIP_CALL(SCIPdelCons(scip, cons));
      SCIP_CALL(SCIPreleaseCons(scip, &cons));
   }
   s->rows.clear();
   return SCIP_OKAY;
}
SCIP_RETCODE publish(SCIP* scip, State* s, Model& m, const Output& output, int number)
{
   Q max = 0;
   for (const auto& t : output.co)
      max = maxq(max, absq(t.second));
   int exponent;
   std::frexp(max.convert_to<double>(), &exponent);
   Q scale = exponent >= 0 ? Q(Z(1) << exponent) : Q(1) / Q(Z(1) << -exponent);
   std::vector<SCIP_VAR*> vars;
   std::vector<double> vals;
   Coeff target;
   for (const auto& t : output.co)
   {
      vars.push_back(m.vars[t.first]);
      Q a = t.second / scale;
      double v = a.convert_to<double>();
      if (!std::isfinite(v) || (a != 0 && v == 0))
         return SCIP_OKAY;
      // Store what the LP row will use, so that the read-back charges it.
      v = SCIPisIntegral(scip, v) ? SCIPround(scip, v) : v;
      vals.push_back(v);
      target[t.first] = a;
   }
   Q side = output.side / scale, error = 0;
   for (const auto& t : target)
      error +=
          absq(rational(vals[std::distance(target.begin(), target.find(t.first))]) - t.second) * m.box[t.first].mag();
   double lhs = (side - error).convert_to<double>();
   if (rational(lhs) > side - error)
      lhs = std::nextafter(lhs, -INFINITY);
   SCIP_CONS* cons = nullptr;
   std::string name = "pumpfloors_" + std::to_string(number);
   SCIP_CALL(SCIPcreateConsLinear(scip, &cons, name.c_str(), vars.size(), vars.data(), vals.data(), lhs,
                                  SCIPinfinity(scip), TRUE, TRUE, FALSE, FALSE, TRUE, FALSE, FALSE, FALSE, FALSE,
                                  FALSE));
   /* Certify precisely what createConsLinear stored. Refuse any support change,
    * duplicate, underflow, or inward side/coefficients without a covered bound.
    */
   bool good = SCIPgetNVarsLinear(scip, cons) == (int)vars.size();
   Coeff actual;
   for (int j = 0; j < SCIPgetNVarsLinear(scip, cons); ++j)
   {
      int v = m.index.at(SCIPgetVarsLinear(scip, cons)[j]);
      if (actual.count(v))
         good = false;
      actual[v] += rational(SCIPgetValsLinear(scip, cons)[j]);
   }
   Q charge = 0;
   for (const auto& t : target)
      charge += absq(actual[t.first] - t.second) * m.box[t.first].mag();
   for (const auto& t : actual)
      if (!target.count(t.first))
         good = false;
   if (rational(SCIPgetLhsLinear(scip, cons)) > side - charge)
      good = false;
   if (good)
   {
      SCIP_CALL(SCIPaddCons(scip, cons));
      s->rows.push_back(cons); // retain owning reference
   }
   else
      SCIP_CALL(SCIPreleaseCons(scip, &cons));
   return SCIP_OKAY;
}
SCIP_RETCODE report(SCIP* scip, State* s, double start, int pumps, int stations, const char* refusal)
{
   SCIPinfoMessage(scip, nullptr, "[feature] name=pumpfloors applicable=%d acted=%d seconds=%.9f\n", pumps > 0,
                   !s->rows.empty(), Budget::now() - start);
   SCIPinfoMessage(scip, nullptr,
                   "[pumpfloors] pumps=%d stations=%d rows=%zu refusal=%s conshdlrs=%d "
                   "presolvers=%d separators=%d nlhdlrs=%d\n",
                   pumps, stations, s->rows.size(), refusal, SCIPgetNConshdlrs(scip), SCIPgetNPresols(scip),
                   SCIPgetNSepas(scip), SCIPgetNNlhdlrsNonlinear(SCIPfindConshdlr(scip, "nonlinear")));
   return SCIP_OKAY;
}
} // namespace

extern "C" SCIP_RETCODE SCIPincludePumpFloors(SCIP* scip, void** data)
{
   State* s = new State;
   SCIP_RETCODE code = SCIPaddBoolParam(scip, "constraints/nonlinear/pumpfloors",
                                        "add certified pump flow prices and fixed station-friction tangents",
                                        &s->enabled, FALSE, TRUE, nullptr, reinterpret_cast<SCIP_PARAMDATA*>(s));
   if (code != SCIP_OKAY)
      delete s;
   else
      *data = s;
   return code;
}
extern "C" SCIP_RETCODE SCIPinstallPumpFloors(SCIP* scip)
{
   State* s = state(scip);
   // Rows from an earlier run were deleted when presolve started again; rows
   // that exist here were installed for this presolved model already.
   if (!s || SCIPgetStage(scip) != SCIP_STAGE_PRESOLVED || !s->rows.empty())
      return SCIP_OKAY;
   s->installing = true;
   SCIP_RETCODE code = SCIPapplyPumpFloors(scip);
   s->installing = false;
   return code;
}
extern "C" SCIP_Bool SCIPpumpFloorsActive(SCIP* scip)
{
   State* s = state(scip);
   return s != nullptr && !s->rows.empty();
}
extern "C" SCIP_RETCODE SCIPfreePumpFloors(SCIP* scip, void** data)
{
   State* s = static_cast<State*>(*data);
   if (!s)
      return SCIP_OKAY;
   for (auto& cons : s->rows)
      SCIP_CALL(SCIPreleaseCons(scip, &cons));
   delete s;
   *data = nullptr;
   return SCIP_OKAY;
}
extern "C" SCIP_RETCODE SCIPrefreshPumpFloors(SCIP* scip)
{
   State* s = state(scip);
   if (!s || s->rows.empty())
      return SCIP_OKAY;
   SCIP_Bool relative = FALSE, primal = TRUE;
   SCIP_CALL(SCIPgetBoolParam(scip, "constraints/linear/checkrelmaxabs", &relative));
   SCIP_CALL(SCIPgetBoolParam(scip, "lp/checkprimfeas", &primal));
   if (!s->enabled || s->feastol != SCIPfeastol(scip) || s->epsilon != SCIPepsilon(scip) || relative || !primal ||
       SCIPisExact(scip))
   {
      // A fresh solve must not use rows certified for different acceptance rules.
      SCIP_STAGE stage = SCIPgetStage(scip);
      if (stage == SCIP_STAGE_TRANSFORMED || stage == SCIP_STAGE_PRESOLVING || stage == SCIP_STAGE_PRESOLVED ||
          stage == SCIP_STAGE_SOLVING || stage == SCIP_STAGE_SOLVED)
         SCIP_CALL(SCIPfreeTransform(scip));
   }
   return SCIP_OKAY;
}
extern "C" SCIP_RETCODE SCIPresetPumpFloors(SCIP* scip)
{
   State* s = state(scip);
   return s ? clear(scip, s) : SCIP_OKAY;
}
extern "C" SCIP_RETCODE SCIPapplyPumpFloors(SCIP* scip)
{
   State* s = state(scip);
   if (!s)
      return SCIP_OKAY;
   if (!s->enabled && s->rows.empty())
      return SCIP_OKAY;
   // In the presolved stage the rows are installed only by the solve, through
   // SCIPinstallPumpFloors, immediately before the search starts; rows cannot
   // be deleted there, so a direct call in that stage does nothing.
   if (SCIPgetStage(scip) == SCIP_STAGE_PRESOLVED && !s->installing)
      return SCIP_OKAY;
   SCIP_CALL(clear(scip, s));
   if (!s->enabled)
      return SCIP_OKAY;
   if (SCIPgetSubscipDepth(scip) > 0)
      return SCIP_OKAY; // No repeated refusal markers from heuristic sub-SCIPs.
   double start = Budget::now();
   // This allocation-free refusal precedes all scratch graph construction.
   if (!operatingDomains(scip))
      return report(scip, s, start, 0, 0, "structural screen");
   int pumps = 0, stations = 0;
   const char* refusal = "no candidate";
   try
   {
      // Without SCIP's own primal feasibility check of LP solutions, the LP
      // solver's check accepts points that the allowances do not cover.
      SCIP_Bool relative = FALSE, primal = TRUE;
      SCIP_CALL(SCIPgetBoolParam(scip, "constraints/linear/checkrelmaxabs", &relative));
      SCIP_CALL(SCIPgetBoolParam(scip, "lp/checkprimfeas", &primal));
      if (relative || !primal || SCIPisExact(scip))
         throw Refusal("unsupported acceptance mode");
#ifdef SCIP_USE_LPSOLVER_ACTIVITY
      // The LP check would then use the LP solver's row activities, not SCIP's sums.
      throw Refusal("unsupported acceptance mode");
#endif
#if defined(__GLIBC__) && defined(__x86_64__)
      if (!coveredLibm(gnu_get_libc_version()))
         throw Refusal("unverified native power evaluation");
#else
      throw Refusal("unverified native power evaluation");
#endif
      SCIP_Real prelimit;
      SCIP_CALL(SCIPgetRealParam(scip, "limits/time", &prelimit));
      double deadline = start + std::max(0., prelimit - SCIPgetSolvingTime(scip));
      if (!preflight(scip, deadline))
         throw Refusal("no cubic/head support");
      Model m(scip);
      SCIP_Real limit;
      SCIP_CALL(SCIPgetRealParam(scip, "limits/time", &limit));
      m.budget.deadline = start + std::max(0., limit - SCIPgetSolvingTime(scip));
      m.capture();
      auto rows = derive(m, pumps, stations);
      s->feastol = SCIPfeastol(scip);
      s->epsilon = SCIPepsilon(scip);
      if (!rows.empty())
         refusal = "none";
      for (int j = 0; j < (int)rows.size(); ++j)
         SCIP_CALL(publish(scip, s, m, rows[j], j));
      if (!rows.empty() && s->rows.empty())
         refusal = "export refused";
   }
   catch (const Refusal& e)
   {
      refusal = "unsupported premise";
   }
   catch (const Exhausted& e)
   {
      refusal = "work/arithmetic budget";
   }
   return report(scip, s, start, pumps, stations, refusal);
}
