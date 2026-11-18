/* Exact joint curvature of small stored rational-log and entropy blocks.
 * No interval Hessian, approximate identity test, or library logarithm is used.
 */
#include "scip/termwise.h"
#include "scip/cons_linear.h"
#include "scip/expr_pow.h"
#include "scip/expr_product.h"
#include "scip/expr_sum.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "scip/pub_expr.h"
#include "scip/pub_misc_rowprep.h"
#include "scip/pub_lp.h"
#include <algorithm>
#include <array>
#include <boost/multiprecision/cpp_int.hpp>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <map>
#include <memory>
#include <stdexcept>
#include <vector>

namespace
{
using Int = boost::multiprecision::cpp_int;
using Rat = boost::multiprecision::cpp_rational;
using Key = std::array<int, 3>;
using Poly = std::map<Key, Rat>;
const Key ZERO{{0, 0, 0}};
const Poly ONE{{ZERO, Rat(1)}};
struct Refuse
{
};
using Clock = std::chrono::steady_clock;

Rat checked(const Rat &x)
{
   Int n = numerator(x);
   if (n < 0)
      n = -n;
   if ((n != 0 && boost::multiprecision::msb(n) >= 4096) ||
       boost::multiprecision::msb(denominator(x)) >= 4096)
      throw Refuse();
   return x;
}
Rat exact(double x)
{
   if (!std::isfinite(x))
      throw Refuse();
   uint64_t bits;
   std::memcpy(&bits, &x, sizeof bits);
   uint64_t mantissa = bits & ((uint64_t(1) << 52) - 1);
   int exponent = int((bits >> 52) & 2047);
   if (exponent)
      mantissa |= uint64_t(1) << 52;
   if (mantissa == 0) return Rat(0);
   int shift = exponent ? exponent - 1023 - 52 : -1074;
   Rat r = Int(mantissa);
   if (shift >= 0)
      r *= Int(1) << shift;
   else
      r /= Int(1) << -shift;
   return (bits >> 63) ? -r : r;
}
struct ProducerBudget
{
   double seconds = 0.0;
   long operations = 0;
   bool exhausted = false;
};
struct Work
{
   Clock::time_point start = Clock::now();
   double seconds = 0.0;
   long operations = 0;
   long visits = 0;
   int applicable = 0;
   int acted = 0;
   Clock::time_point runstart = Clock::now();
   bool running = false;
   std::shared_ptr<ProducerBudget> producer;
   std::shared_ptr<ProducerBudget> totalproducer;
   explicit Work(std::shared_ptr<ProducerBudget> active = nullptr) : producer(std::move(active))
   {
      if (!producer)
         totalproducer = std::make_shared<ProducerBudget>();
   }
   void charge(long n = 1)
   {
      if (producer)
      {
         if (producer->exhausted)
            throw Refuse();
         if (n > 10000000 - producer->operations ||
             producer->seconds + std::chrono::duration<double>(Clock::now() - runstart).count() > 10.0)
         {
            producer->exhausted = true;
            throw Refuse();
         }
         producer->operations += n;
         return;
      }
      operations += n;
      if (operations > 2000000 ||
          seconds + (running ? std::chrono::duration<double>(Clock::now() - runstart).count() : 0.0) > 5.0)
         throw Refuse();
   }
};
struct Bounds
{
   bool lowerfinite = false, upperfinite = false;
   Rat lower = 0, upper = 0;
};
// Declared source bounds and singleton rows cover the original checks; the
// hull with the presolved global bounds covers the presolved checks.
// SCIPrelDiff accepts |v-b| <= eps*max(1,|v|,|b|). Solving this
// inequality gives the outward radius eps*max(1,|b|)/(1-eps).
Bounds acceptedbox(SCIP *scip, SCIP_VAR *v, Work *work = nullptr)
{
   SCIP_VAR *original = v;
   double scalar = 1.0, constant = 0.0, factor = 1.0;
   if (SCIPvarGetOrigvarSum(&original, &scalar, &constant) != SCIP_OKAY || original == NULL ||
       scalar != 1.0 || constant != 0.0)
      throw Refuse();
   if (SCIPgetRealParam(scip, "numerics/checkfeastolfac", &factor) != SCIP_OKAY)
      throw Refuse();
   Rat eps = exact(SCIPfeastol(scip)) * exact(std::max(1.0, factor)) + Rat(1) / Rat(Int(1) << 40);
   if (eps < 0 || eps >= Rat(1) / 10)
      throw Refuse();
   double lo = SCIPvarGetLbOriginal(original), hi = SCIPvarGetUbOriginal(original);
   Bounds b;
   b.lowerfinite = !SCIPisInfinity(scip, -lo);
   b.upperfinite = !SCIPisInfinity(scip, hi);
   if (b.lowerfinite)
   {
      Rat value = exact(lo);
      b.lower = checked(value - eps * std::max(Rat(1), Rat(abs(value))) / (1 - eps));
   }
   if (b.upperfinite)
   {
      Rat value = exact(hi);
      b.upper = checked(value + eps * std::max(Rat(1), Rat(abs(value))) / (1 - eps));
   }
   // Certify the singleton rows as SCIP actually stores them. Relative
   // feasibility is in row units, so a scaled row also needs 1/|a| here.
   SCIP_CONS **constraints = SCIPgetOrigConss(scip);
   for (int k = 0; k < SCIPgetNOrigConss(scip); ++k)
   {
      if (work != nullptr)
         work->charge();
      SCIP_CONS *row = constraints[k];
      if (std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(row)), "linear") != 0 || !SCIPconsIsChecked(row) ||
          SCIPconsIsModifiable(row) || SCIPgetNVarsLinear(scip, row) != 1 ||
          SCIPgetVarsLinear(scip, row)[0] != original)
         continue;
      Rat coefficient = exact(SCIPgetValsLinear(scip, row)[0]);
      if (coefficient == 0)
         continue;
      double sides[2] = {SCIPgetLhsLinear(scip, row), SCIPgetRhsLinear(scip, row)};
      for (int side = 0; side < 2; ++side)
      {
         if (SCIPisInfinity(scip, std::fabs(sides[side])))
            continue;
         Rat cut = checked(exact(sides[side]) / coefficient);
         Rat radius = checked(eps * std::max(Rat(1) / Rat(abs(coefficient)), Rat(abs(cut))) / (1 - eps));
         bool upper = (side == 1) == (coefficient > 0);
         Rat bound = checked(cut + (upper ? radius : -radius));
         if (upper && (!b.upperfinite || bound < b.upper))
         {
            b.upperfinite = true;
            b.upper = bound;
         }
         if (!upper && (!b.lowerfinite || bound > b.lower))
         {
            b.lowerfinite = true;
            b.lower = bound;
         }
      }
   }
   // Presolve may turn a singleton row into a variable bound by any of its
   // rules (division, integer rounding, snapping to 0, side rounding after
   // scaling) and delete the row; the presolved bound check can then accept
   // points outside the box above. Global bounds only tighten during a solve
   // and across restarts, so the hull with the current global bounds,
   // widened by their own check allowance, contains every point the
   // presolved checks accept from now on. An original variable has no
   // presolved checks.
   if (SCIPvarIsOriginal(v))
      return b;
   double globallo = SCIPvarGetLbGlobal(v), globalhi = SCIPvarGetUbGlobal(v);
   if (b.lowerfinite)
   {
      if (SCIPisInfinity(scip, -globallo))
         b.lowerfinite = false;
      else
      {
         Rat value = exact(globallo);
         b.lower = std::min(b.lower, checked(value - eps * std::max(Rat(1), Rat(abs(value))) / (1 - eps)));
      }
   }
   if (b.upperfinite)
   {
      if (SCIPisInfinity(scip, globalhi))
         b.upperfinite = false;
      else
      {
         Rat value = exact(globalhi);
         b.upper = std::max(b.upper, checked(value + eps * std::max(Rat(1), Rat(abs(value))) / (1 - eps)));
      }
   }
   return b;
}
struct Proof
{
   SCIP *owner;
   SCIP_EXPR *expression;
   std::vector<SCIP_VAR *> vars;
   std::vector<Bounds> box;
   SCIP_EXPRCURV curvature;
   std::vector<Rat> lastslopes;
   Rat lastconstant = 0;
   bool hasplane = false;
};
Poly clean(Poly p)
{
   for (auto it = p.begin(); it != p.end();)
   {
      if (it->second == 0)
         it = p.erase(it);
      else
         ++it;
   }
   return p;
}
Poly add(Poly a, const Poly &b, Work &w)
{
   for (const auto &kv : b)
   {
      w.charge();
      a[kv.first] = checked(a[kv.first] + kv.second);
   }
   return clean(a);
}
Poly scale(Poly a, const Rat &c, Work &w)
{
   for (auto &kv : a)
   {
      w.charge();
      kv.second = checked(kv.second * c);
   }
   return clean(a);
}
Poly multiply(const Poly &a, const Poly &b, Work &w)
{
   Poly out;
   for (const auto &ka : a)
      for (const auto &kb : b)
      {
         w.charge();
         Key key = ZERO;
         int degree = 0;
         for (int j = 0; j < 3; ++j)
         {
            key[j] = ka.first[j] + kb.first[j];
            degree += key[j];
         }
         if (degree > 2)
            throw Refuse();
         out[key] = checked(out[key] + ka.second * kb.second);
      }
   return clean(out);
}
int degree(const Key &k) { return k[0] + k[1] + k[2]; }
struct Fraction
{
   Poly n, d;
};
Fraction normalized(Poly n, Poly d, Work &w)
{
   if (d.empty())
      throw Refuse();
   for (const auto &kv : d)
      if (degree(kv.first) > 1)
         throw Refuse();
   if (d.size() == 1 && d.count(ZERO))
      return {scale(n, 1 / d.at(ZERO), w), ONE};
   Rat pivot = 0;
   for (const auto &kv : d)
      if (kv.first != ZERO)
      {
         pivot = kv.second;
         break;
      }
   return {scale(n, 1 / pivot, w), scale(d, 1 / pivot, w)};
}
Fraction sum(const Fraction &a, const Fraction &b, Work &w)
{
   if (a.d == b.d)
      return normalized(add(a.n, b.n, w), a.d, w);
   if (a.d == ONE)
      return normalized(add(multiply(a.n, b.d, w), b.n, w), b.d, w);
   if (b.d == ONE)
      return normalized(add(a.n, multiply(b.n, a.d, w), w), a.d, w);
   throw Refuse();
}
struct Range
{
   bool lf = true, hf = true;
   Rat lo = 0, hi = 0;
};
Rat coefficient(const Poly &p, Key k)
{
   auto it = p.find(k);
   return it == p.end() ? Rat(0) : it->second;
}
Key variablekey(int j)
{
   Key k = ZERO;
   k[j] = 1;
   return k;
}
Range range(const Poly &p, const std::vector<Bounds> &box)
{
   Range r;
   r.lo = r.hi = coefficient(p, ZERO);
   for (const auto &kv : p)
   {
      if (kv.first == ZERO || kv.second == 0)
         continue;
      if (degree(kv.first) != 1)
         throw Refuse();
      int j = 0;
      while (!kv.first[j])
         ++j;
      const Bounds &b = box.at(j);
      bool positive = kv.second > 0;
      bool lf = positive ? b.lowerfinite : b.upperfinite, hf = positive ? b.upperfinite : b.lowerfinite;
      if (!lf)
         r.lf = false;
      else if (r.lf)
         r.lo = checked(r.lo + kv.second * (positive ? b.lower : b.upper));
      if (!hf)
         r.hf = false;
      else if (r.hf)
         r.hi = checked(r.hi + kv.second * (positive ? b.upper : b.lower));
   }
   return r;
}
bool nonzero(const Poly &p, const std::vector<Bounds> &box)
{
   Range r = range(p, box);
   return (r.lf && r.lo > 0) || (r.hf && r.hi < 0);
}
struct Collector
{
   SCIP *scip;
   Work &w;
   std::vector<SCIP_VAR *> vars;
   std::vector<Bounds> box;
   std::vector<Poly> domains;
   int nodes = 0;
   int index(SCIP_VAR *v)
   {
      auto it = std::find(vars.begin(), vars.end(), v);
      if (it != vars.end())
         return int(it - vars.begin());
      if (vars.size() == 3)
         throw Refuse();
      Bounds b = acceptedbox(scip, v, &w);
      vars.push_back(v);
      box.push_back(b);
      return int(vars.size()) - 1;
   }
   Fraction reciprocal(const Fraction &a)
   {
      if (a.d != ONE)
         throw Refuse();
      for (const auto &kv : a.n)
         if (degree(kv.first) > 1)
            throw Refuse();
      domains.push_back(a.n);
      return normalized(ONE, a.n, w);
   }
   Fraction collect(SCIP_EXPR *e)
   {
      w.charge();
      if (++nodes > 128 || ++w.visits > 250000)
         throw Refuse();
      const char *op = SCIPexprhdlrGetName(SCIPexprGetHdlr(e));
      SCIP_EXPR **children = SCIPexprGetChildren(e);
      int count = SCIPexprGetNChildren(e);
      if (std::strcmp(op, "val") == 0)
         return {{{ZERO, exact(SCIPgetValueExprValue(e))}}, ONE};
      if (std::strcmp(op, "var") == 0)
         return {{{variablekey(index(SCIPgetVarExprVar(e))), Rat(1)}}, ONE};
      if (std::strcmp(op, "sum") == 0)
      {
         Fraction out{{{ZERO, exact(SCIPgetConstantExprSum(e))}}, ONE};
         for (int j = 0; j < count; ++j)
         {
            Fraction a = collect(children[j]);
            a.n = scale(a.n, exact(SCIPgetCoefsExprSum(e)[j]), w);
            out = sum(out, a, w);
         }
         return out;
      }
      if (std::strcmp(op, "prod") == 0)
      {
         Fraction out{{{ZERO, exact(SCIPgetCoefExprProduct(e))}}, ONE};
         for (int j = 0; j < count; ++j)
         {
            Fraction a = collect(children[j]);
            out = normalized(multiply(out.n, a.n, w), multiply(out.d, a.d, w), w);
         }
         return out;
      }
      if (std::strcmp(op, "pow") == 0 && SCIPgetExponentExprPow(e) == -1.0)
         return reciprocal(collect(children[0]));
      throw Refuse();
   }
};
bool quadnonnegative(const Rat &p2, const Rat &p1, const Rat &p0, const Bounds &box)
{
   if (!box.lowerfinite)
      throw Refuse();
   auto value = [&](const Rat &x) { return checked((p2 * x + p1) * x + p0); };
   if (value(box.lower) < 0)
      return false;
   if (box.upperfinite)
   {
      if (value(box.upper) < 0)
         return false;
   }
   else if (p2 < 0 || (p2 == 0 && p1 < 0))
      return false;
   if (p2 > 0)
   {
      Rat vertex = checked(-p1 / (2 * p2));
      if (vertex >= box.lower && (!box.upperfinite || vertex <= box.upper) && value(vertex) < 0)
         return false;
   }
   return true;
}
void logproof(Collector &c, const Fraction &f)
{
   Poly n = clean(f.n), d = clean(f.d);
   std::vector<int> support, ds;
   for (int j = 0; j < int(c.vars.size()); ++j)
   {
      bool found = false;
      for (const auto &kv : n)
         found |= kv.first[j] != 0;
      for (const auto &kv : d)
         found |= kv.first[j] != 0;
      if (found)
         support.push_back(j);
      if (coefficient(d, variablekey(j)) != 0)
         ds.push_back(j);
   }
   // Ordinary affine logs already have a cheap native rule.
   if (support.size() != 2)
      throw Refuse();
   int t = -1, x = -1;
   if (d == ONE)
   {
      bool nonlinear = false;
      for (const auto &kv : n)
         nonlinear |= degree(kv.first) > 1;
      if (!nonlinear)
         throw Refuse();
      for (int j : support)
      {
         int other = support[0] == j ? support[1] : support[0];
         if (c.box[j].lowerfinite && c.box[j].upperfinite && c.box[other].lowerfinite)
         {
            t = j;
            x = other;
            break;
         }
      }
   }
   else
   {
      if (ds.size() != 1)
         throw Refuse();
      x = ds[0];
      t = support[0] == x ? support[1] : support[0];
   }
   if (t < 0 || !c.box[t].lowerfinite || !c.box[t].upperfinite || c.box[t].lower >= c.box[t].upper ||
       !c.box[x].lowerfinite)
      throw Refuse();
   Key tx = variablekey(t);
   ++tx[x];
   for (const auto &kv : n)
      if (kv.first != ZERO && kv.first != variablekey(t) && kv.first != variablekey(x) && kv.first != tx)
         throw Refuse();
   Range qr = range(d, c.box);
   if (qr.hf && qr.hi < 0)
   {
      n = scale(n, Rat(-1), c.w);
      d = scale(d, Rat(-1), c.w);
      qr = range(d, c.box);
   }
   if (!qr.lf || qr.lo <= 0)
      throw Refuse();
   Rat a0 = coefficient(n, ZERO), a1 = coefficient(n, variablekey(x)), b0 = coefficient(n, variablekey(t)),
       b1 = coefficient(n, tx);
   if (!nonzero({{ZERO, b0}, {variablekey(x), b1}}, c.box))
      throw Refuse();
   Rat d0 = coefficient(d, ZERO), d1 = coefficient(d, variablekey(x));
   Rat alpha = checked(a1 * d0 - a0 * d1), beta = checked(b1 * d0 - b0 * d1);
   for (const Rat &te : {c.box[t].lower, c.box[t].upper})
   {
      Range nr = range({{ZERO, checked(a0 + b0 * te)}, {variablekey(x), checked(a1 + b1 * te)}}, c.box);
      if (!nr.lf || nr.lo <= 0)
         throw Refuse();
      Rat k = checked(2 * d1 * (alpha + te * beta));
      Rat p2 = checked(k * b1 * b1);
      Rat p1 = checked(2 * alpha * beta * b1 - beta * beta * a1 + 2 * k * b0 * b1 + te * beta * beta * b1);
      Rat p0 = checked(2 * alpha * beta * b0 - beta * beta * a0 + k * b0 * b0 + te * beta * beta * b0);
      if (!quadnonnegative(p2, p1, p0, c.box[x]))
         throw Refuse();
   }
   c.w.charge(100);
}
struct LogTerm
{
   Rat weight;
   SCIP_EXPR *argument;
};
void logs(SCIP_EXPR *e, const Rat &factor, std::vector<LogTerm> &out, Work &w, int depth = 0)
{
   w.charge();
   if (depth > 128)
      throw Refuse();
   const char *op = SCIPexprhdlrGetName(SCIPexprGetHdlr(e));
   if (std::strcmp(op, "val") == 0)
   {
      exact(SCIPgetValueExprValue(e));
      return;
   }
   if (std::strcmp(op, "log") == 0)
   {
      out.push_back({factor, SCIPexprGetChildren(e)[0]});
      return;
   }
   if (std::strcmp(op, "sum") == 0)
   {
      for (int j = 0; j < SCIPexprGetNChildren(e); ++j)
         logs(SCIPexprGetChildren(e)[j], checked(factor * exact(SCIPgetCoefsExprSum(e)[j])), out, w,
              depth + 1);
      return;
   }
   if (std::strcmp(op, "prod") == 0 && SCIPexprGetNChildren(e) == 1)
   {
      logs(SCIPexprGetChildren(e)[0], checked(factor * exact(SCIPgetCoefExprProduct(e))), out, w, depth + 1);
      return;
   }
   throw Refuse();
}
SCIP_EXPRCURV entropyproof(Collector &c, SCIP_EXPR *e)
{
   if (std::strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(e)), "prod") != 0 || SCIPexprGetNChildren(e) != 2)
      throw Refuse();
   Rat factor = exact(SCIPgetCoefExprProduct(e));
   if (factor == 0)
      throw Refuse();
   for (int order = 0; order < 2; ++order)
   {
      try
      {
         Fraction p = c.collect(SCIPexprGetChildren(e)[order]);
         if (p.d != ONE)
            throw Refuse();
         Range pr = range(p.n, c.box);
         if (!pr.lf || pr.lo <= 0)
            throw Refuse();
         std::vector<LogTerm> terms;
         logs(SCIPexprGetChildren(e)[1 - order], factor, terms, c.w);
         if (terms.empty())
            throw Refuse();
         int sign = 0;
         for (const auto &term : terms)
         {
            Fraction a = c.collect(term.argument);
            Range dr = range(a.d, c.box);
            if (dr.hf && dr.hi < 0)
            {
               a.n = scale(a.n, Rat(-1), c.w);
               a.d = scale(a.d, Rat(-1), c.w);
               dr = range(a.d, c.box);
            }
            if (!dr.lf || dr.lo <= 0)
               throw Refuse();
            auto pivot = p.n.begin();
            if (pivot == p.n.end())
               throw Refuse();
            Rat ratio = checked(coefficient(a.n, pivot->first) / pivot->second);
            if (ratio <= 0 || clean(a.n) != scale(p.n, ratio, c.w))
               throw Refuse();
            if (term.weight != 0)
            {
               int here = term.weight > 0 ? 1 : -1;
               if (sign && sign != here)
                  throw Refuse();
               sign = here;
            }
         }
         if (!sign)
            throw Refuse();
         return sign > 0 ? SCIP_EXPRCURV_CONVEX : SCIP_EXPRCURV_CONCAVE;
      }
      catch (const Refuse &)
      {
         c.nodes = 0;
      }
   }
   throw Refuse();
}
const Int GRID = Int(1) << 128;
Int divfloor(const Int &a, const Int &d)
{
   Int q = a / d;
   if (a < 0 && a % d != 0) --q;
   return q;
}
Int divceil(const Int &a, const Int &d) { return -divfloor(-a,d); }
Rat rational(const Int &a) { return a == 0 ? Rat(0) : Rat(a) / GRID; }
struct Interval
{
   Int lo = 0, hi = 0;
   Interval() = default;
   explicit Interval(const Rat &x) : lo(divfloor(numerator(x)*GRID,denominator(x))), hi(divceil(numerator(x)*GRID,denominator(x))) {}
   static Interval endpoints(const Int &l, const Int &h) { Interval r; r.lo=l; r.hi=h; return r; }
};
Interval operator+(const Interval &a, const Interval &b) { return Interval::endpoints(a.lo+b.lo,a.hi+b.hi); }
Interval operator-(const Interval &a) { return Interval::endpoints(-a.hi,-a.lo); }
Interval operator*(const Interval &a, const Interval &b)
{
   std::array<Int,4> v{{a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi}};
   return Interval::endpoints(divfloor(*std::min_element(v.begin(),v.end()),GRID),divceil(*std::max_element(v.begin(),v.end()),GRID));
}
Interval inverse(const Interval &a)
{
   if (a.lo<=0 && a.hi>=0) throw Refuse();
   if (a.hi<0) return -inverse(-a);
   return Interval::endpoints(divfloor(GRID*GRID,a.hi),divceil(GRID*GRID,a.lo));
}
Interval series(const Rat &z, Work &w)
{
   Interval zz(z), square=zz*zz, power=zz, total;
   for(int j=0;j<32;++j)
   {
      w.charge();
      // Divide the scaled endpoints directly; no rational GCD in the series.
      total=total+Interval::endpoints(divfloor(2*power.lo,Int(2*j+1)),divceil(2*power.hi,Int(2*j+1)));
      power=power*square;
   }
   Int tail=divceil(2*power.hi*GRID,65*(GRID-square.hi));
   return Interval::endpoints(total.lo,total.hi+tail);
}
Interval logpoint(const Int &x, Work &w)
{
   if (x<=0) throw Refuse();
   int k=int(boost::multiprecision::msb(x))-128;
   Rat u=rational(x);
   if(k>=0) u/=Int(1)<<k; else u*=Int(1)<<-k;
   // Immutable, thread-safe enclosure, computed only once per process.
   static const Interval logtwo = [&]() { return series(Rat(1)/3,w); }();
   Interval result=series((u-1)/(u+1),w);
   Interval scaled = k>=0 ? Interval::endpoints(logtwo.lo*k,logtwo.hi*k) : Interval::endpoints(logtwo.hi*k,logtwo.lo*k);
   return result+scaled;
}
Interval logarithm(const Interval &a, Work &w)
{
   Interval l=logpoint(a.lo,w);
   // log(hi)-log(lo) <= (hi-lo)/lo. The interval is normally only
   // a few fixed-point units wide; this avoids a second series evaluation.
   if(a.hi-a.lo <= a.lo/1024)
      return Interval::endpoints(l.lo,l.hi+divceil((a.hi-a.lo)*GRID,a.lo));
   return Interval::endpoints(l.lo,logpoint(a.hi,w).hi);
}
struct Jet
{
   Interval value;
   std::array<Interval, 3> gradient;
};
Jet plus(const Jet &a, const Jet &b)
{
   Jet o;
   o.value = a.value + b.value;
   for (int j = 0; j < 3; ++j)
      o.gradient[j] = a.gradient[j] + b.gradient[j];
   return o;
}
Jet times(const Jet &a, const Jet &b)
{
   Jet o;
   o.value = a.value * b.value;
   for (int j = 0; j < 3; ++j)
      o.gradient[j] = a.gradient[j] * b.value + b.gradient[j] * a.value;
   return o;
}
Jet reciprocal(const Jet &a)
{
   Jet o;
   o.value = inverse(a.value);
   for (int j = 0; j < 3; ++j)
      o.gradient[j] = -(a.gradient[j] * o.value * o.value);
   return o;
}
// Store the exact source shape as well as coefficients. A changed native node
// cannot reuse an old certificate or its numerical support.
struct Node
{
   SCIP_EXPR *source;
   std::string op;
   Rat constant = 0;
   std::vector<Rat> coefs;
   int varindex = -1;
   std::vector<std::unique_ptr<Node>> children;
};
std::unique_ptr<Node> snapshot(SCIP_EXPR *e, const std::vector<SCIP_VAR *> &vars, int &nodes)
{
   if (++nodes > 128)
      throw Refuse();
   std::unique_ptr<Node> n(new Node);
   n->source = e;
   n->op = SCIPexprhdlrGetName(SCIPexprGetHdlr(e));
   int count = SCIPexprGetNChildren(e);
   if (n->op == "val")
      n->constant = exact(SCIPgetValueExprValue(e));
   else if (n->op == "var")
   {
      auto it = std::find(vars.begin(), vars.end(), SCIPgetVarExprVar(e));
      if (it == vars.end())
         throw Refuse();
      n->varindex = int(it - vars.begin());
   }
   else if (n->op == "sum")
   {
      n->constant = exact(SCIPgetConstantExprSum(e));
      for (int j = 0; j < count; ++j)
         n->coefs.push_back(exact(SCIPgetCoefsExprSum(e)[j]));
   }
   else if (n->op == "prod")
      n->constant = exact(SCIPgetCoefExprProduct(e));
   else if (n->op == "pow")
   {
      if (SCIPgetExponentExprPow(e) != -1.0)
         throw Refuse();
   }
   else if (n->op != "log")
      throw Refuse();
   for (int j = 0; j < count; ++j)
      n->children.push_back(snapshot(SCIPexprGetChildren(e)[j], vars, nodes));
   return n;
}
bool unchanged(const Node &n, const std::vector<SCIP_VAR *> &vars)
{
   SCIP_EXPR *e = n.source;
   if (n.op != SCIPexprhdlrGetName(SCIPexprGetHdlr(e)) || int(n.children.size()) != SCIPexprGetNChildren(e))
      return false;
   if (n.op == "val" && n.constant != exact(SCIPgetValueExprValue(e)))
      return false;
   if (n.op == "var" && vars[n.varindex] != SCIPgetVarExprVar(e))
      return false;
   if (n.op == "sum")
   {
      if (n.constant != exact(SCIPgetConstantExprSum(e)))
         return false;
      for (int j = 0; j < int(n.coefs.size()); ++j)
         if (n.coefs[j] != exact(SCIPgetCoefsExprSum(e)[j]))
            return false;
   }
   if (n.op == "prod" && n.constant != exact(SCIPgetCoefExprProduct(e)))
      return false;
   if (n.op == "pow" && SCIPgetExponentExprPow(e) != -1.0)
      return false;
   for (int j = 0; j < int(n.children.size()); ++j)
      if (n.children[j]->source != SCIPexprGetChildren(e)[j] || !unchanged(*n.children[j], vars))
         return false;
   return true;
}
Jet evaluate(const Node &n, const std::vector<Rat> &point, Work &w)
{
   w.charge();
   Jet out;
   if (n.op == "val")
   {
      out.value = Interval(n.constant);
      return out;
   }
   if (n.op == "var")
   {
      out.value = Interval(point[n.varindex]);
      out.gradient[n.varindex] = Interval(Rat(1));
      return out;
   }
   if (n.op == "sum")
   {
      out.value = Interval(n.constant);
      for (int j = 0; j < int(n.children.size()); ++j)
      {
         Jet scalejet;
         scalejet.value = Interval(n.coefs[j]);
         out = plus(out, times(scalejet, evaluate(*n.children[j], point, w)));
      }
      return out;
   }
   if (n.op == "prod")
   {
      out.value = Interval(n.constant);
      for (const auto &ch : n.children)
         out = times(out, evaluate(*ch, point, w));
      return out;
   }
   Jet a = evaluate(*n.children[0], point, w);
   if (n.op == "pow")
      return reciprocal(a);
   if (n.op == "log")
   {
      out.value = logarithm(a.value, w);
      Interval inv = inverse(a.value);
      for (int j = 0; j < 3; ++j)
         out.gradient[j] = a.gradient[j] * inv;
      return out;
   }
   throw Refuse();
}
// A complete certificate owns a snapshot; no source expression or variable is
// captured separately from the handler's already captured expression graph.
struct Certificate : Proof
{
   std::unique_ptr<Node> tree;
   std::shared_ptr<ProducerBudget> producer;
   double feastol, checkfactor;
   std::vector<SCIP_VAR*> originals;
   std::vector<std::pair<double,double>> originalbounds;
   struct Premise { int position; SCIP_CONS* row; SCIP_VAR* var; double coefficient,lhs,rhs; };
   std::vector<Premise> premises;
};
double down(const Rat &x)
{
   double v = x.convert_to<double>();
   if (!std::isfinite(v) || std::fabs(v) > 1e20)
      throw Refuse();
   if (exact(v) > x)
      v = std::nextafter(v, -INFINITY);
   if (exact(v) > x)
      throw Refuse();
   return v;
}
double up(const Rat &x) { return -down(-x); }
struct ProducerRun
{
   Work work;
   explicit ProducerRun(std::shared_ptr<ProducerBudget> p) : work(std::move(p))
   {
      work.runstart = Clock::now();
   }
   ~ProducerRun()
   {
      work.producer->seconds += std::chrono::duration<double>(Clock::now() - work.runstart).count();
      if (work.producer->seconds >= 10.0 || work.producer->operations >= 10000000)
         work.producer->exhausted = true;
   }
};
bool currentbox(SCIP *scip, const Certificate &c, Work &work)
{
   double factor;
   work.charge();
   if(SCIPfeastol(scip)!=c.feastol || SCIPgetRealParam(scip,"numerics/checkfeastolfac",&factor)!=SCIP_OKAY || factor!=c.checkfactor) return false;
   for(int j=0;j<int(c.vars.size());++j)
   {
      work.charge();
      SCIP_VAR* original=c.vars[j]; double scalar=1,constant=0;
      if(SCIPvarGetOrigvarSum(&original,&scalar,&constant)!=SCIP_OKAY || original!=c.originals[j] || scalar!=1 || constant!=0 ||
         SCIPvarGetLbOriginal(original)!=c.originalbounds[j].first || SCIPvarGetUbOriginal(original)!=c.originalbounds[j].second) return false;
   }
   for(const auto &p:c.premises)
   {
      work.charge();
      if(p.position>=SCIPgetNOrigConss(scip) || SCIPgetOrigConss(scip)[p.position]!=p.row ||
         !SCIPconsIsChecked(p.row) || SCIPconsIsModifiable(p.row) || SCIPgetNVarsLinear(scip,p.row)!=1 ||
         SCIPgetVarsLinear(scip,p.row)[0]!=p.var || SCIPgetValsLinear(scip,p.row)[0]!=p.coefficient ||
         SCIPgetLhsLinear(scip,p.row)!=p.lhs || SCIPgetRhsLinear(scip,p.row)!=p.rhs) return false;
   }
   work.charge(128);
   return unchanged(*c.tree,c.vars);
}
} // namespace

extern "C" void *SCIPtermwiseWorkCreate(void) { return new (std::nothrow) Work; }
extern "C" void SCIPtermwiseMarkUsed(void *raw) { static_cast<Work *>(raw)->acted = 1; }
extern "C" void SCIPtermwiseWorkFree(SCIP *scip, void **raw)
{
   if (!raw || !*raw)
      return;
   Work *w = static_cast<Work *>(*raw);
   SCIPinfoMessage(scip, NULL, "[feature] name=termwiseconvexity applicable=%d acted=%d seconds=%.6f\n",
                   w->applicable, w->acted, w->seconds + w->totalproducer->seconds);
   SCIPinfoMessage(scip, NULL, "[termwiseconvexity] producer_units=%ld producer_exhausted=%d\n",
                   w->totalproducer->operations, int(w->totalproducer->exhausted));
   delete w;
   *raw = NULL;
}
extern "C" void *SCIPtermwiseCertify(SCIP *scip, SCIP_EXPR *expression, void *raw, SCIP_EXPRCURV *curvature)
{
   Work &w = *static_cast<Work *>(raw);
   auto start = Clock::now();
   w.runstart = start;
   w.running = true;
   std::unique_ptr<Certificate> proof;
   try
   {
      w.charge();
      if (++w.visits > 250000)
         throw Refuse();
      const char *op = SCIPexprhdlrGetName(SCIPexprGetHdlr(expression));
      if (std::strcmp(op, "log") != 0 && std::strcmp(op, "prod") != 0)
         throw Refuse();
      Collector c{scip, w, {}, {}, {}, 0};
      SCIP_EXPRCURV result;
      if (std::strcmp(op, "log") == 0)
      {
         Fraction f = c.collect(SCIPexprGetChildren(expression)[0]);
         logproof(c, f);
         result = SCIP_EXPRCURV_CONCAVE;
      }
      else
         result = entropyproof(c, expression);
      for (const auto &domain : c.domains)
         if (!nonzero(domain, c.box))
            throw Refuse();
      proof.reset(new Certificate);
      proof->owner = scip;
      proof->expression = expression;
      proof->vars = c.vars;
      proof->box = c.box;
      proof->curvature = result;
      proof->producer = w.totalproducer;
      proof->feastol=SCIPfeastol(scip);
      SCIPgetRealParam(scip,"numerics/checkfeastolfac",&proof->checkfactor);
      for(auto v:c.vars)
      {
         double scalar=1,constant=0; SCIP_VAR* original=v;
         SCIPvarGetOrigvarSum(&original,&scalar,&constant);
         proof->originals.push_back(original);
         proof->originalbounds.emplace_back(SCIPvarGetLbOriginal(original),SCIPvarGetUbOriginal(original));
      }
      for(int k=0;k<SCIPgetNOrigConss(scip);++k)
      {
         w.charge(); SCIP_CONS* row=SCIPgetOrigConss(scip)[k];
         if(std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(row)),"linear")!=0 || !SCIPconsIsChecked(row) || SCIPconsIsModifiable(row) || SCIPgetNVarsLinear(scip,row)!=1) continue;
         SCIP_VAR* v=SCIPgetVarsLinear(scip,row)[0];
         if(std::find(proof->originals.begin(),proof->originals.end(),v)!=proof->originals.end())
            proof->premises.push_back({k,row,v,SCIPgetValsLinear(scip,row)[0],SCIPgetLhsLinear(scip,row),SCIPgetRhsLinear(scip,row)});
      }
      int nodes = 0;
      proof->tree = snapshot(expression, c.vars, nodes);
      w.applicable = 1;
      *curvature = result;
   }
   catch (const Refuse &)
   {
      proof.reset();
   }
   catch (const std::exception &)
   {
      proof.reset();
   }
   w.seconds += std::chrono::duration<double>(Clock::now() - start).count();
   w.running = false;
   return proof.release();
}
extern "C" void SCIPtermwiseFree(void **p)
{
   if (p && *p)
   {
      delete static_cast<Certificate *>(*p);
      *p = NULL;
   }
}
extern "C" SCIP_RETCODE SCIPtermwiseEstimate(SCIP *scip, void *raw, SCIP_SOL *sol, SCIP_ROWPREP *rowprep,
                                             SCIP_Bool *success)
{
   *success = FALSE;
   Certificate &c = *static_cast<Certificate *>(raw);
   c.hasplane = false;
   if (c.producer->exhausted)
      return SCIP_OKAY;
   try
   {
      ProducerRun run(c.producer);
      Work &work=run.work;
      work.charge();
      if (!currentbox(scip, c, work))
         return SCIP_OKAY;
      std::vector<Rat> anchor;
      for (int j = 0; j < int(c.vars.size()); ++j)
      {
         double x = SCIPgetSolVal(scip, sol, c.vars[j]);
         if (!std::isfinite(x))
            throw Refuse();
         x = std::max(x, SCIPvarGetLbGlobal(c.vars[j]));
         x = std::min(x, SCIPvarGetUbGlobal(c.vars[j]));
         Rat a = exact(x);
         if ((c.box[j].lowerfinite && a < c.box[j].lower) || (c.box[j].upperfinite && a > c.box[j].upper))
            throw Refuse();
         anchor.push_back(a);
      }
      Jet jet = evaluate(*c.tree, anchor, work);
      int sign = c.curvature == SCIP_EXPRCURV_CONVEX ? 1 : -1;
      if (sign < 0)
      {
         jet.value = -jet.value;
         for (auto &g : jet.gradient)
            g = -g;
      }
      Rat constant = rational(jet.value.lo);
      std::vector<Rat> slopes;
      for (int j = 0; j < int(c.vars.size()); ++j)
      {
         const Interval &d = jet.gradient[j];
         const Bounds &box = c.box[j];
         Rat dlo=rational(d.lo), dhi=rational(d.hi);
         double a = !box.upperfinite ? down(dlo) : !box.lowerfinite ? up(dhi) : ((dlo+dhi)/2).convert_to<double>();
         Rat slope=exact(a), dl=dlo-slope, dh=dhi-slope;
         if ((!box.lowerfinite && dh > 0) || (!box.upperfinite && dl < 0))
            throw Refuse();
         Rat correction = 0;
         if (box.lowerfinite)
         {
            Rat dx = box.lower - anchor[j];
            correction = std::min(correction, std::min(Rat(dl * dx), Rat(dh * dx)));
         }
         if (box.upperfinite)
         {
            Rat dx = box.upper - anchor[j];
            correction = std::min(correction, std::min(Rat(dl * dx), Rat(dh * dx)));
         }
         constant = checked(constant - slope * anchor[j] + correction);
         slopes.push_back(slope);
      }
      // Leave a small valid intercept reserve for later row scaling/cleanup.
      constant -= Rat(1) / Rat(Int(1) << 40) * (1 + abs(constant));
      double intercept = down(constant);
      c.lastconstant = exact(intercept);
      c.lastslopes = slopes;
      c.hasplane = true;
      for (int j = 0; j < int(c.vars.size()); ++j)
         SCIP_CALL(SCIPaddRowprepTerm(scip, rowprep, c.vars[j], sign * slopes[j].convert_to<double>()));
      SCIProwprepAddConstant(rowprep, sign * intercept);
      SCIProwprepSetLocal(rowprep, FALSE);
      *success = TRUE;
   }
   catch (const Refuse &)
   {
   }
   catch (const std::exception &)
   {
   }
   return SCIP_OKAY;
}
namespace {
bool validateplane(Certificate &c, SCIP_VAR* auxvar, const std::vector<SCIP_VAR*> &vars, const std::vector<double> &values, const Rat &side)
{
      Rat aux=0;
      std::vector<Rat> coefs(c.vars.size(),Rat(0));
      for(int k=0;k<int(vars.size());++k)
      {
         Rat coef=exact(values[k]);
         if(vars[k]==auxvar) { aux+=coef; continue; }
         auto it=std::find(c.vars.begin(),c.vars.end(),vars[k]);
         if(it==c.vars.end()) { if(coef!=0) return false; }
         else coefs[it-c.vars.begin()]+=coef;
      }
      if (aux >= 0)
         return FALSE;
      Rat factor = -aux;
      int sign = c.curvature == SCIP_EXPRCURV_CONVEX ? 1 : -1;
      Rat difference = checked(-Rat(sign) * side / factor - c.lastconstant);
      for (int j = 0; j < int(c.vars.size()); ++j)
      {
         Rat delta = checked(Rat(sign) * coefs[j] / factor - c.lastslopes[j]);
         if (delta == 0)
            continue;
         const Bounds &box = c.box[j];
         if ((delta > 0 && !box.upperfinite) || (delta < 0 && !box.lowerfinite))
            return FALSE;
         difference = checked(difference + delta * (delta > 0 ? box.upper : box.lower));
      }
      return difference <= 0;
}
}
extern "C" SCIP_Bool SCIPtermwiseValidate(void* raw, SCIP_VAR* auxvar, SCIP_ROWPREP* rowprep)
{
   Certificate &c = *static_cast<Certificate *>(raw);
   if (c.producer->exhausted)
      return FALSE;
   try {
      ProducerRun run(c.producer); run.work.charge();
      if(!c.hasplane || !currentbox(c.owner,c,run.work) || SCIProwprepGetSidetype(rowprep)!=(c.curvature==SCIP_EXPRCURV_CONVEX?SCIP_SIDETYPE_RIGHT:SCIP_SIDETYPE_LEFT)) return FALSE;
      int n=SCIProwprepGetNVars(rowprep);
      return validateplane(c,auxvar,{SCIProwprepGetVars(rowprep),SCIProwprepGetVars(rowprep)+n},
         {SCIProwprepGetCoefs(rowprep),SCIProwprepGetCoefs(rowprep)+n},exact(SCIProwprepGetSide(rowprep)));
   } catch(const Refuse&) { return FALSE; } catch(const std::exception&) { return FALSE; }
}
extern "C" SCIP_Bool SCIPtermwiseValidateRow(void* raw, SCIP_VAR* auxvar, SCIP_ROW* row)
{
   Certificate &c = *static_cast<Certificate *>(raw);
   if (c.producer->exhausted)
      return FALSE;
   try {
      ProducerRun run(c.producer); run.work.charge();
      if(!c.hasplane || !currentbox(c.owner,c,run.work)) return FALSE;
      bool convex=c.curvature==SCIP_EXPRCURV_CONVEX;
      double side=convex?SCIProwGetRhs(row):SCIProwGetLhs(row);
      if(SCIPisInfinity(c.owner,std::fabs(side)) || !SCIPisInfinity(c.owner,convex?-SCIProwGetLhs(row):SCIProwGetRhs(row))) return FALSE;
      std::vector<SCIP_VAR*> vars;
      for(int i=0;i<SCIProwGetNNonz(row);++i) { run.work.charge(); vars.push_back(SCIPcolGetVar(SCIProwGetCols(row)[i])); }
      return validateplane(c,auxvar,vars,{SCIProwGetVals(row),SCIProwGetVals(row)+vars.size()},exact(side)-exact(SCIProwGetConstant(row)));
   } catch(const Refuse&) { return FALSE; } catch(const std::exception&) { return FALSE; }
}
