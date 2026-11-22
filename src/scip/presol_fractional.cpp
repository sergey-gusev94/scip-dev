/* Copyright (c) 2026 Zuse Institute Berlin. Licensed under Apache-2.0. */
/** @file presol_fractional.cpp
 * Certified common-denominator bounds. The LP supplies multiplier proposals;
 * exact rational residual evaluation supplies the bound. Original rows remain.
 */
#include "scip/fp_environment.hpp"
#include "scip/presol_fractional.h"
#include "lpi/lpi.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_exp.h"
#include "scip/scipdefplugins.h"
#include "scip/paid_bound_publication.h"
#include "scip/solution_adoption.h"
#include "scip/struct_scip.h"
#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <chrono>
#include <cmath>
#include <limits>
#include <map>
#include <stdexcept>
#include <vector>

namespace
{
using Q = boost::multiprecision::cpp_rational;
using Z = boost::multiprecision::cpp_int;
using Clock = std::chrono::steady_clock;
constexpr long VISITS = 8000000;
constexpr int NONZEROS = 2000000;
constexpr int PIVOTS = 100000;
struct Refuse
{
   int line;
   explicit Refuse(int l) : line(l)
   {
   }
};
Q q(double x)
{
   if (!std::isfinite(x))
      throw Refuse(__LINE__);
   if (x == 0.)
      return Q(0);
   int e;
   double f = std::frexp(x, &e);
   Q a(static_cast<int64_t>(std::ldexp(f, 53)));
   e -= 53;
   return e >= 0 ? Q(a * (Z(1) << e)) : Q(a / (Z(1) << -e));
}
void checkbits(const Q &value)
{
   Q magnitude = value < 0 ? Q(-value) : value;
   if (magnitude != 0 && (magnitude < Q(1) / (Z(1) << 128) || magnitude > Q(Z(1) << 128)))
      throw Refuse(__LINE__);
   Z n = boost::multiprecision::numerator(value);
   if (n < 0)
      n = -n;
   const Z d = boost::multiprecision::denominator(value);
   if ((n != 0 && boost::multiprecision::msb(n) > 4095) || boost::multiprecision::msb(d) > 4095)
      throw Refuse(__LINE__);
}
Q ab(const Q &a)
{
   return a < 0 ? Q(-a) : a;
}
Q mx(const Q &a, const Q &b)
{
   return a > b ? a : b;
}
Q mn(const Q &a, const Q &b)
{
   return a < b ? a : b;
}
double down(const Q &a)
{
   double f = a.convert_to<double>();
   if (!std::isfinite(f))
      throw Refuse(__LINE__);
   return q(f) > a ? std::nextafter(f, -INFINITY) : f;
}
double up(const Q &a)
{
   return -down(-a);
}
Q gamma(long n)
{
   Q v = n * q(std::numeric_limits<double>::epsilon());
   if (v >= Q(1) / 100)
      throw Refuse(__LINE__);
   return v / (1 - v);
}
struct Work
{
   long visits = 0;
   int pivots = 0;
   Clock::time_point deadline;
   void tick(long n = 1)
   {
      visits += n;
      if (visits > VISITS || Clock::now() >= deadline)
         throw Refuse(__LINE__);
   }
};
struct Aff
{
   std::map<int, Q> a, w;
   Q c = 0, ca = 0;
   long ops = 1;
   void add(const Aff &b, const Q &s)
   {
      for (const auto &v : b.a)
         a[v.first] += s * v.second;
      for (const auto &v : b.w)
         w[v.first] += ab(s) * v.second;
      c += s * b.c;
      ca += ab(s) * b.ca;
      ops += b.ops + 2;
   }
};
struct Term
{
   SCIP_EXPR *e;
   Q c;
};
struct Row
{
   Aff a;
   Q b, tol;
}; // a*x <= b + tol + evaluator debt
struct Reward
{
   int t, n;
   Q beta, weight;
};
struct Packet
{
   SCIP *scip;
   Work &work;
   std::map<SCIP_VAR *, int> index;
   std::vector<SCIP_VAR *> vars;
   std::vector<Q> lo, hi;
   std::vector<bool> haslo, hashi;
   std::vector<Row> rows;
   std::vector<Reward> rewards;
   Aff num, den;
   int carrier = -1, sign = 1;
   Q alpha = 1, offset = 0, offsetmass = 0, rho = 1, debt = 0, tau = 0, dl, du;
   bool product = false;
   long objops = 1;
   Packet(SCIP *s, Work &w) : scip(s), work(w)
   {
   }
   int variable(SCIP_EXPR *e)
   {
      if (!SCIPisExprVar(scip, e))
         throw Refuse(__LINE__);
      auto it = index.find(SCIPgetVarExprVar(e));
      if (it == index.end())
         throw Refuse(__LINE__);
      return it->second;
   }
   bool contains(SCIP_EXPR *e, int j, int depth = 0)
   {
      work.tick();
      if (SCIPisExprVar(scip, e))
         return variable(e) == j;
      if (depth > 512)
         throw Refuse(__LINE__);
      for (int k = 0; k < SCIPexprGetNChildren(e); ++k)
         if (contains(SCIPexprGetChildren(e)[k], j, depth + 1))
            return true;
      return false;
   }
   void terms(SCIP_EXPR *e, Q c, std::vector<Term> &out, int depth = 0)
   {
      work.tick();
      checkbits(c);
      if (depth > 512)
         throw Refuse(__LINE__);
      if (SCIPisExprSum(scip, e))
      {
         double v = SCIPgetConstantExprSum(e);
         if (v != 0.)
            out.push_back({nullptr, c * q(v)});
         for (int k = 0; k < SCIPexprGetNChildren(e); ++k)
            terms(SCIPexprGetChildren(e)[k], c * q(SCIPgetCoefsExprSum(e)[k]), out, depth + 1);
      }
      else if (SCIPisExprProduct(scip, e))
      {
         SCIP_EXPR *only = nullptr;
         int nonconstant = 0;
         Q scale = c * q(SCIPgetCoefExprProduct(e));
         for (int k = 0; k < SCIPexprGetNChildren(e); ++k)
         {
            SCIP_EXPR *child = SCIPexprGetChildren(e)[k];
            if (SCIPisExprValue(scip, child))
               scale *= q(SCIPgetValueExprValue(child));
            else
            {
               only = child;
               ++nonconstant;
            }
         }
         if (nonconstant == 0)
            out.push_back({nullptr, scale});
         else if (nonconstant == 1)
            terms(only, scale, out, depth + 1);
         else
            out.push_back({e, c});
      }
      else if (SCIPisExprValue(scip, e))
         out.push_back({nullptr, c * q(SCIPgetValueExprValue(e))});
      else
         out.push_back({e, c});
   }
   Aff affine(SCIP_EXPR *e)
   {
      Aff a;
      long before = work.visits;
      std::vector<Term> ts;
      terms(e, 1, ts);
      a.ops = 8 * (work.visits - before) + 8;
      for (const auto &t : ts)
      {
         if (t.e == nullptr)
         {
            a.c += t.c;
            a.ca += ab(t.c);
         }
         else
         {
            int j = variable(t.e);
            a.a[j] += t.c;
            a.w[j] += ab(t.c);
         }
      }
      for (const auto &v : a.a)
         checkbits(v.second);
      for (const auto &v : a.w)
         checkbits(v.second);
      checkbits(a.c);
      checkbits(a.ca);
      return a;
   }
   void factors(SCIP_EXPR *e, Q &scale, std::vector<SCIP_EXPR *> &out, int depth = 0)
   {
      work.tick();
      if (depth > 512)
         throw Refuse(__LINE__);
      if (SCIPisExprProduct(scip, e))
      {
         scale *= q(SCIPgetCoefExprProduct(e));
         checkbits(scale);
         for (int k = 0; k < SCIPexprGetNChildren(e); ++k)
            factors(SCIPexprGetChildren(e)[k], scale, out, depth + 1);
      }
      else if (SCIPisExprValue(scip, e))
      {
         scale *= q(SCIPgetValueExprValue(e));
         checkbits(scale);
      }
      else
         out.push_back(e);
   }
   void ratio(SCIP_EXPR *e, Q c, std::vector<Term> &numerator, Aff &denominator, Q &constant,
              Q *constantmass = nullptr)
   {
      std::vector<Term> ts;
      terms(e, c, ts);
      bool found = false;
      for (const auto &t : ts)
      {
         if (t.e == nullptr)
         {
            constant += t.c;
            if (constantmass)
               *constantmass += ab(t.c);
            else if (t.c != 0)
               throw Refuse(__LINE__);
            continue;
         }
         std::vector<SCIP_EXPR *> ch;
         Q scale = t.c;
         factors(t.e, scale, ch);
         if (found || ch.empty() || ch.size() > 2)
            throw Refuse(__LINE__);
         int k = -1;
         for (int i = 0; i < (int)ch.size(); ++i)
            if (SCIPisExprPower(scip, ch[i]) && SCIPgetExponentExprPow(ch[i]) == -1.)
               k = i;
         if (k < 0)
            throw Refuse(__LINE__);
         denominator = affine(SCIPexprGetChildren(ch[k])[0]);
         if (ch.size() == 1)
            numerator.push_back({nullptr, scale});
         else
            terms(ch[1 - k], scale, numerator);
         found = true;
      }
      if (!found)
         throw Refuse(__LINE__);
   }
   void numerator(const std::vector<Term> &ts)
   {
      for (const auto &t : ts)
      {
         if (t.e == nullptr)
         {
            num.c += t.c;
            num.ca += ab(t.c);
            continue;
         }
         try
         {
            num.add(affine(t.e), t.c);
            continue;
         }
         catch (const Refuse &)
         {
         }
         // Match every child of n*(a+b*exp(-beta*t/n)); no subtree matches.
         std::vector<SCIP_EXPR *> ch;
         Q productscale = 1;
         factors(t.e, productscale, ch);
         if (ch.size() != 2)
            throw Refuse(__LINE__);
         int k = SCIPisExprVar(scip, ch[0]) ? 0 : 1;
         int n = variable(ch[k]);
         std::vector<Term> inner;
         terms(ch[1 - k], 1, inner);
         Q c0 = 0, c0mass = 0, ec = 0;
         SCIP_EXPR *arg = nullptr;
         for (const auto &v : inner)
         {
            if (v.e == nullptr)
            {
               c0 += v.c;
               c0mass += ab(v.c);
            }
            else if (SCIPisExprExp(scip, v.e) && arg == nullptr)
            {
               ec = v.c;
               arg = SCIPexprGetChildren(v.e)[0];
            }
            else
               throw Refuse(__LINE__);
         }
         if (!arg)
            throw Refuse(__LINE__);
         std::vector<Term> nt;
         Aff d;
         Q off = 0;
         ratio(arg, 1, nt, d, off);
         Aff a;
         for (const auto &v : nt)
         {
            if (!v.e)
            {
               a.c += v.c;
               a.ca += ab(v.c);
               continue;
            }
            a.add(affine(v.e), v.c);
         }
         if (off != 0 || a.c != 0 || a.a.size() != 1 || d.c != 0 || d.a.size() != 1 || d.a.begin()->first != n)
            throw Refuse(__LINE__);
         if (a.ca != 0 || d.ca != 0 || a.w.size() != 1 || d.w.size() != 1 ||
             a.w.begin()->second != ab(a.a.begin()->second) || d.w.begin()->second != ab(d.a.begin()->second))
            throw Refuse(__LINE__);
         int tj = a.a.begin()->first;
         Q beta = -a.a.begin()->second / d.a.begin()->second;
         Q weight = t.c * productscale * ec;
         if (beta <= 0 || weight < 0)
            throw Refuse(__LINE__);
         Q linear = t.c * productscale * (c0 + ec);
         num.a[n] += linear;
         num.w[n] += ab(linear) + ab(t.c * productscale) * c0mass;
         rewards.push_back({tj, n, beta, weight});
      }
   }
   Q mag(int j) const
   {
      return mx(ab(lo[j]), ab(hi[j]));
   }
   Q magnitude(const Aff &a) const
   {
      Q v = a.ca;
      for (const auto &p : a.w)
         v += p.second * mag(p.first);
      return v;
   }
   Q eval(const Aff &a, bool upper) const
   {
      Q v = a.c;
      for (const auto &p : a.a)
         v += p.second * ((p.second > 0) == upper ? hi[p.first] : lo[p.first]);
      return v;
   }
   void propagate()
   {
      for (int sweep = 0; sweep < 12; ++sweep)
      {
         bool changed = false;
         for (const auto &r : rows)
         {
            work.tick(r.a.a.size());
            Q g = gamma(r.a.ops), total = 0;
            std::map<int, Q> minimum;
            int missing = 0;
            for (const auto &v : r.a.a)
            {
               int j = v.first;
               Q w = g * r.a.w.at(j);
               if (v.second == 0 || ab(v.second) <= w || !(v.second > 0 ? haslo[j] : hashi[j]))
               {
                  ++missing;
                  continue;
               }
               Q edge = v.second > 0 ? lo[j] : hi[j];
               minimum[j] = v.second * edge - w * ab(edge);
               total += minimum[j];
            }
            for (const auto &v : r.a.a)
            {
               int j = v.first;
               Q w = g * r.a.w.at(j);
               if (v.second == 0 || ab(v.second) <= w || missing - (minimum.count(j) ? 0 : 1) > 0)
                  continue;
               Q c = r.b + r.tol + g * (r.a.ca + 1) - total + (minimum.count(j) ? minimum[j] : Q(0));
               Q t = w / ab(v.second);
               Q b = c / (c >= 0 ? Q(1 - t) : Q(1 + t)) / v.second;
               if (v.second > 0 && (!hashi[j] || b < hi[j]))
               {
                  hi[j] = q(up(b));
                  hashi[j] = true;
                  changed = true;
               }
               if (v.second < 0 && (!haslo[j] || b > lo[j]))
               {
                  lo[j] = q(down(b));
                  haslo[j] = true;
                  changed = true;
               }
            }
         }
         if (!changed)
            break;
      }
   }
   void read()
   {
      if (!scip_fp::binary64Environment())
         throw Refuse(__LINE__);
      SCIP_Bool relative = FALSE;
      if (SCIPgetBoolParam(scip, "constraints/linear/checkrelmaxabs", &relative) != SCIP_OKAY || relative)
         throw Refuse(__LINE__);
      sign = SCIPgetObjsense(scip) == SCIP_OBJSENSE_MINIMIZE ? 1 : -1;
      offset = sign * q(SCIPgetOrigObjoffset(scip));
      offsetmass = ab(offset);
      SCIP_VAR **vv = SCIPgetOrigVars(scip);
      int nv = SCIPgetNOrigVars(scip);
      SCIP_CONS **cc = SCIPgetOrigConss(scip);
      int nc = SCIPgetNOrigConss(scip);
      // The adoption check covers checked, global, unmodifiable rows only; so may the proof.
      for (int i = 0; i < nc; ++i)
         if (!SCIPconsIsChecked(cc[i]) || SCIPconsIsModifiable(cc[i]) || SCIPconsIsLocal(cc[i]))
            throw Refuse(__LINE__);
      if (nv > NONZEROS / 4)
         throw Refuse(__LINE__);
      work.tick(static_cast<long>(nv) + nc);
      bool hasnonlinear = false;
      for (int i = 0; i < nc; ++i)
         if (std::string(SCIPconshdlrGetName(SCIPconsGetHdlr(cc[i]))) == "nonlinear")
         {
            hasnonlinear = true;
            break;
         }
      if (!hasnonlinear)
         throw Refuse(__LINE__);
      long packetnonzeros = 0;
      for (int j = 0; j < nv; ++j)
      {
         index[vv[j]] = j;
         vars.push_back(vv[j]);
         if (SCIPvarGetObj(vv[j]) != 0.)
         {
            if (carrier >= 0)
               throw Refuse(__LINE__);
            carrier = j;
            alpha = q(SCIPvarGetObj(vv[j]));
         }
      }
      if (carrier < 0 || alpha <= 0)
         throw Refuse(__LINE__);
      Q eps = q(SCIPfeastol(scip)), bt = eps / (1 - eps);
      for (int j = 0; j < nv; ++j)
      {
         double l = SCIPvarGetLbOriginal(vv[j]), u = SCIPvarGetUbOriginal(vv[j]);
         haslo.push_back(!SCIPisInfinity(scip, -l));
         hashi.push_back(!SCIPisInfinity(scip, u));
         lo.push_back(haslo.back() ? Q(q(l) - bt * mx(1, ab(q(l)))) : Q(0));
         hi.push_back(hashi.back() ? Q(q(u) + bt * mx(1, ab(q(u)))) : Q(0));
      }
      SCIP_CONS *carriercons = nullptr;
      for (int i = 0; i < nc; ++i)
      {
         SCIP_CONS *con = cc[i];
         if (std::string(SCIPconshdlrGetName(SCIPconsGetHdlr(con))) == "nonlinear" &&
             contains(SCIPgetExprNonlinear(con), carrier))
         {
            if (carriercons)
               throw Refuse(__LINE__);
            carriercons = con;
         }
      }
      if (!carriercons)
         throw Refuse(__LINE__);
      long expressionstart = work.visits;
      SCIP_EXPR *e = SCIPgetExprNonlinear(carriercons);
      std::vector<Term> ts, nt;
      terms(e, 1, ts);
      Aff d;
      Q zc = 0;
      bool hasproduct = false;
      int carrierterms = 0;
      for (const auto &t : ts)
      {
         if (!t.e || !contains(t.e, carrier))
         {
            nt.push_back(t);
            continue;
         }
         if (++carrierterms > 1)
            throw Refuse(__LINE__);
         if (SCIPisExprVar(scip, t.e))
         {
            zc += t.c;
            continue;
         }
         std::vector<SCIP_EXPR *> ch;
         Q productscale = 1;
         factors(t.e, productscale, ch);
         if (ch.size() != 2)
            throw Refuse(__LINE__);
         int k = SCIPisExprVar(scip, ch[0]) && variable(ch[0]) == carrier ? 0 : 1;
         if (variable(ch[k]) != carrier)
            throw Refuse(__LINE__);
         d.add(affine(ch[1 - k]), t.c * productscale);
         hasproduct = true;
      }
      double lhs = SCIPgetLhsNonlinear(carriercons), rhs = SCIPgetRhsNonlinear(carriercons);
      Q side;
      if (hasproduct)
      {
         if (lhs != rhs)
            throw Refuse(__LINE__);
         side = q(rhs);
         d.c += zc;
         d.ca += ab(zc);
         den = d;
         product = true;
         for (auto &t : nt)
            t.c = -t.c;
         nt.push_back({nullptr, side});
      }
      else
      {
         if (zc == 0)
            throw Refuse(__LINE__);
         if (lhs == rhs)
            side = q(rhs);
         else if (sign == 1 && zc < 0 && !SCIPisInfinity(scip, rhs) && SCIPisInfinity(scip, -lhs))
            side = q(rhs);
         else if (sign == -1 && zc < 0 && !SCIPisInfinity(scip, -lhs) && SCIPisInfinity(scip, rhs))
            side = q(lhs);
         else if (sign == 1 && zc > 0 && !SCIPisInfinity(scip, -lhs) && SCIPisInfinity(scip, rhs))
            side = q(lhs);
         else if (sign == -1 && zc > 0 && !SCIPisInfinity(scip, rhs) && SCIPisInfinity(scip, -lhs))
            side = q(rhs);
         else
            throw Refuse(__LINE__);
         rho = ab(zc);
         std::vector<Term> numerator;
         Q off = 0, offmass = 0;
         bool found = false;
         for (const auto &t : nt)
         {
            if (!t.e)
            {
               off += -t.c / zc;
               offmass += ab(t.c / zc);
               continue;
            }
            if (found)
               throw Refuse(__LINE__);
            ratio(t.e, -t.c / zc, numerator, den, off, &offmass);
            found = true;
         }
         if (!found)
            throw Refuse(__LINE__);
         off += side / zc;
         offmass += ab(side / zc);
         offsetmass += alpha * offmass;
         offset += sign * alpha * off;
         nt = numerator;
      }
      if (!std::any_of(den.a.begin(), den.a.end(), [](const auto &a) { return a.second != 0; }) ||
          den.a.count(carrier))
         throw Refuse(__LINE__);
      long carrierops = work.visits - expressionstart;
      for (int i = 0; i < nc; ++i)
      {
         SCIP_CONS *con = cc[i];
         if (con == carriercons)
            continue;
         std::string h = SCIPconshdlrGetName(SCIPconsGetHdlr(con));
         Aff a;
         double l, u;
         bool nonlinear = false;
         if (h == "linear")
         {
            int n = SCIPgetNVarsLinear(scip, con);
            work.tick(n);
            SCIP_VAR **vs = SCIPgetVarsLinear(scip, con);
            double *co = SCIPgetValsLinear(scip, con);
            a.ops = 8 * n + 8;
            for (int k = 0; k < n; ++k)
            {
               int j = index.at(vs[k]);
               if (j == carrier)
                  throw Refuse(__LINE__);
               a.a[j] += q(co[k]);
               a.w[j] += ab(q(co[k]));
            }
            for (const auto &v : a.a)
               checkbits(v.second);
            for (const auto &v : a.w)
               checkbits(v.second);
            l = SCIPgetLhsLinear(scip, con);
            u = SCIPgetRhsLinear(scip, con);
         }
         else if (h == "nonlinear")
         {
            nonlinear = true;
            try
            {
               a = affine(SCIPgetExprNonlinear(con));
            }
            catch (const Refuse &)
            {
               continue;
            }
            l = SCIPgetLhsNonlinear(con);
            u = SCIPgetRhsNonlinear(con);
         }
         else
            throw Refuse(__LINE__);
         for (int sense : {1, -1})
         {
            double b = sense == 1 ? u : -l;
            if (SCIPisInfinity(scip, b))
               continue;
            Aff ar;
            ar.add(a, sense);
            Q tolerance = nonlinear ? eps : Q(bt * mx(1, ab(q(b))));
            packetnonzeros += ar.a.size();
            if (packetnonzeros > NONZEROS)
               throw Refuse(__LINE__);
            rows.push_back({ar, q(b) - ar.c, tolerance});
         }
      }
      bool needs = false;
      for (int j = 0; j < nv; ++j)
         if (j != carrier && (!haslo[j] || !hashi[j]))
            needs = true;
      if (needs)
         propagate();
      for (int j = 0; j < nv; ++j)
         if (j != carrier && (!haslo[j] || !hashi[j] || lo[j] > hi[j]))
            throw Refuse(__LINE__);
      dl = eval(den, false);
      du = eval(den, true);
      if (du < 0)
      {
         Aff nd;
         nd.add(den, -1);
         den = nd;
         Q old = dl;
         dl = -du;
         du = -old;
         for (auto &t : nt)
            t.c = -t.c;
      }
      if (dl <= 0)
         throw Refuse(__LINE__);
      if (dl < Q(1) / (Z(1) << 128) || du > Q(Z(1) << 256))
         throw Refuse(__LINE__);
      for (int j = 0; j < nv; ++j)
         if (j != carrier && mag(j) > Q(Z(1) << 128))
            throw Refuse(__LINE__);
      for (auto &t : nt)
         t.c *= sign * alpha;
      numerator(nt);
      objops = 32 + 8 * carrierops + num.ops + 8 * den.ops + 64 * rewards.size();
      for (const auto &r : rewards)
         if (lo[r.n] <= 0 || r.beta * mx(0, -lo[r.t]) / lo[r.n] > 1)
            throw Refuse(__LINE__);
      Q nm = magnitude(num);
      for (const auto &r : rewards)
         nm += 8 * r.weight * (mag(r.n) + r.beta * mag(r.t));
      Q dm = magnitude(den);
      if (mx(nm, dm) > Q(Z(1) << 256))
         throw Refuse(__LINE__);
      nm += 1; // covers underflow in the admitted exponent range
      Q g = gamma(8 * objops + 64), de = g * dm;
      if (de >= dl / 2)
         throw Refuse(__LINE__);
      debt = g * (nm + nm * dm / dl) / (dl - de) + q(std::numeric_limits<double>::denorm_min()) * (objops + 1);
      debt += alpha * eps / (product ? dl : rho);
      // Row evaluation includes the carrier. Eliminate its |z| term when
      // converting the independently proved ratio floor to objective units.
      debt += g * (ab(side) + 1) * alpha / (product ? dl : rho);
      debt += g * offsetmass;
      tau = product ? Q(g * mx(1, dm / dl)) : g;
      if (tau >= 1)
         throw Refuse(__LINE__);
   }
};
struct LP
{
   SCIP *scip;
   Work &work;
   std::vector<double> lo, hi;
   std::vector<Q> cost;
   std::vector<std::map<int, double>> rows;
   std::vector<double> lhs, rhs;
   long nonzeros = 0;
   int var(Q l, Q u, Q c = 0)
   {
      lo.push_back(down(l));
      hi.push_back(up(u));
      cost.push_back(c);
      return lo.size() - 1;
   }
   void row(const std::map<int, Q> &a, Q l, Q u, bool hasl, bool hasu)
   {
      work.tick(a.size() + 1);
      nonzeros += a.size();
      if (nonzeros > NONZEROS)
         throw Refuse(__LINE__);
      Q err = 0;
      std::map<int, double> b;
      for (const auto &v : a)
      {
         double x = v.second.convert_to<double>();
         if (!std::isfinite(x))
            throw Refuse(__LINE__);
         b[v.first] = x;
         err += ab(v.second - q(x)) * mx(ab(q(lo[v.first])), ab(q(hi[v.first])));
      }
      rows.push_back(b);
      lhs.push_back(hasl ? down(l - err) : -1e100);
      rhs.push_back(hasu ? up(u + err) : 1e100);
   }
   Q solve(std::vector<double> &x)
   {
      work.tick();
      int n = lo.size(), m = rows.size();
      std::vector<std::vector<std::pair<int, double>>> cols(n);
      for (int i = 0; i < m; ++i)
      {
         work.tick(rows[i].size());
         for (const auto &v : rows[i])
            cols[v.first].push_back({i, v.second});
      }
      std::vector<int> beg, ind;
      std::vector<double> val, c(n), pi(m);
      for (int j = 0; j < n; ++j)
      {
         beg.push_back(ind.size());
         c[j] = cost[j].convert_to<double>();
         for (auto v : cols[j])
         {
            ind.push_back(v.first);
            val.push_back(v.second);
         }
      }
      if (ind.size() > NONZEROS)
         throw Refuse(__LINE__);
      SCIP_LPI *raw = nullptr;
      if (SCIPlpiCreate(&raw, SCIPgetMessagehdlr(scip), "fractional", SCIP_OBJSEN_MINIMIZE) != SCIP_OKAY)
         throw Refuse(__LINE__);
      struct Owner
      {
         SCIP_LPI *&p;
         ~Owner()
         {
            if (p)
               SCIPlpiFree(&p);
         }
      } owner{raw};
      if (SCIPlpiLoadColLP(raw, SCIP_OBJSEN_MINIMIZE, n, c.data(), lo.data(), hi.data(), nullptr, m, lhs.data(),
                           rhs.data(), nullptr, ind.size(), beg.data(), ind.data(), val.data()) != SCIP_OKAY)
         throw Refuse(__LINE__);
      SCIPlpiSetIntpar(raw, SCIP_LPPAR_THREADS, 1);
      if (work.pivots >= PIVOTS)
         throw Refuse(__LINE__);
      SCIPlpiSetIntpar(raw, SCIP_LPPAR_LPITLIM, PIVOTS - work.pivots);
      SCIPlpiSetRealpar(raw, SCIP_LPPAR_LPTILIM,
                        std::max(.001, std::chrono::duration<double>(work.deadline - Clock::now()).count()));
      if (SCIPlpiSolveDual(raw) != SCIP_OKAY || !SCIPlpiIsOptimal(raw))
         throw Refuse(__LINE__);
      x.resize(n);
      int iterations = 0;
      SCIPlpiGetIterations(raw, &iterations);
      work.pivots += iterations;
      if (SCIPlpiGetSol(raw, nullptr, x.data(), pi.data(), nullptr, nullptr) != SCIP_OKAY)
         throw Refuse(__LINE__);
      return certify(pi);
   }
   Q certify(const std::vector<double> &pi)
   {
      if (pi.size() != rows.size())
         throw Refuse(__LINE__);
      int n = lo.size(), m = rows.size();
      // Exact rational recomputation of arbitrary signed dual and ALL residuals.
      Q b = 0;
      std::vector<Q> res = cost;
      for (int i = 0; i < m; ++i)
      {
         work.tick(rows[i].size());
         Q p = q(pi[i]);
         double side = p >= 0 ? lhs[i] : rhs[i];
         if (std::abs(side) >= 1e20)
            p = 0;
         else
            b += p * q(side);
         for (const auto &v : rows[i])
            res[v.first] -= p * q(v.second);
      }
      for (int j = 0; j < n; ++j)
         b += res[j] * (res[j] >= 0 ? q(lo[j]) : q(hi[j]));
      return b;
   }
};
Q expupper(Q a)
{
   Q t = 1, s = 1;
   for (int k = 1; k <= 96; ++k)
   {
      t = t * a / k;
      s += t;
   }
   return s + t * a / 97 / (1 - a / 98);
}
Q explower(Q a)
{
   Q t = 1, s = 1;
   for (int k = 1; k <= 96; ++k)
   {
      t = t * a / k;
      s += t;
   }
   return s;
}
Q bound(Packet &p)
{
   LP r{p.scip, p.work, {}, {}, {}, {}, {}, {}};
   Q L = 1 / p.du, U = 1 / p.dl;
   std::vector<int> mp(p.vars.size(), -1);
   for (int j = 0; j < (int)p.vars.size(); ++j)
      if (j != p.carrier)
         mp[j] = r.var(mn(p.lo[j] * L, p.lo[j] * U), mx(p.hi[j] * L, p.hi[j] * U), p.num.a[j]);
   int s = r.var(L, U, p.num.c);
   std::map<int, Q> d;
   for (const auto &v : p.den.a)
      d[mp[v.first]] = v.second;
   d[s] = p.den.c;
   r.row(d, 1, 1, true, true);
   for (int j = 0; j < (int)mp.size(); ++j)
      if (mp[j] >= 0)
      {
         r.row({{mp[j], 1}, {s, -p.lo[j]}}, 0, 0, true, false);
         r.row({{mp[j], 1}, {s, -p.hi[j]}}, 0, 0, false, true);
      }
   for (const auto &row : p.rows)
   {
      p.work.tick(row.a.a.size());
      Q eta = row.tol + gamma(row.a.ops) * (p.magnitude(row.a) + 1);
      std::map<int, Q> a;
      for (const auto &v : row.a.a)
         a[mp[v.first]] = v.second;
      a[s] = -row.b - eta;
      r.row(a, 0, 0, false, true);
   }
   struct R
   {
      int h, t, n;
      Q beta;
   };
   std::vector<R> rr;
   auto tangent = [&](const R &v, Q a)
   {
      if (a < 0 || a >= 32)
         throw Refuse(__LINE__);
      Q el = 1 / expupper(a), eu = 1 / explower(a);
      Q aa = 1 - (1 + a) * el, bb = v.beta * eu;
      Q debt = (eu - el) * v.beta * mx(0, -q(r.lo[v.t]));
      std::map<int, Q> coefficients;
      coefficients[v.h] += 1;
      coefficients[v.n] -= aa;
      coefficients[v.t] -= bb;
      r.row(coefficients, 0, debt, false, true);
   };
   for (const auto &v : p.rewards)
   {
      int h = r.var(-2 * v.beta * mx(0, -p.lo[v.t]) * U, p.hi[v.n] * U, -v.weight);
      R a{h, mp[v.t], mp[v.n], v.beta};
      rr.push_back(a);
      r.row({{h, 1}, {a.n, -1}}, 0, 0, false, true);
      for (int k = 0; k <= 16; ++k)
         tangent(a, Q(k) / 2);
   }
   std::vector<double> x;
   Q best = r.solve(x);
   for (int k = 0; k < 8 && !rr.empty(); ++k)
   {
      try
      {
         for (const auto &v : rr)
            if (x[v.n] > 0)
            {
               double a = std::min(31., std::max(0., v.beta.convert_to<double>() * x[v.t] / x[v.n]));
               tangent(v, q(std::round(a * 1048576.) / 1048576.));
            }
         best = mx(best, r.solve(x));
      }
      catch (const Refuse &)
      {
         // Construction and verification may both exhaust the work budget;
         // neither invalidates the preceding complete certificate.
         break;
      }
   }
   Q g = p.tau, bb = best - p.debt;
   // v >= bb - g*|v|; solve both half-lines, then restore outside offset.
   return p.offset + mn(bb, mn(bb / (1 - g), bb / (1 + g)));
}
struct Data
{
   SCIP_Bool enabled = FALSE;
   bool ready = false, published = false, caught = false, attempted = false, acted = false, audited = false;
   double bound = 0, seconds = 0;
   double feastol = 0; // feasibility tolerance the certificate's allowances pay for
   double transformed = 0; // installed bound in transformed minimization units
   Q minimized = 0;    // installed bound in original minimized units
   int failures = 0;
   long visits = 0;
};
static SCIP_DECL_PRESOLEXEC(execute)
{
   *result = SCIP_DIDNOTRUN;
   return SCIP_OKAY;
}
// The certificate covers the points that pass SCIP's checks of the original
// model. Presolve can make the presolved checks accept more, so every solution
// stored while the bound is installed must pass the original checks.
static SCIP_Bool adoption(SCIP *scip, SCIP_SOL *sol, void *ptr)
{
   return SCIPadoptionAcceptedByOriginal(scip, sol, static_cast<Data *>(ptr)->feastol, FALSE);
}
static bool storedSolutionsCovered(SCIP *scip, Data *d)
{
   if (!SCIPadoptionPremisesHold(scip, d->feastol, FALSE))
      return false;
   SCIP_SOL **sols = SCIPgetSols(scip);
   for (int i = 0; i < SCIPgetNSols(scip); ++i)
      if (!adoption(scip, sols[i], d))
         return false;
   return true;
}
static SCIP_DECL_PRESOLEXIT(release)
{
   SCIPremoveAdoptionCheck(scip, adoption, SCIPpresolGetData(presol));
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLINIT(reset)
{
   auto *d = reinterpret_cast<Data *>(SCIPpresolGetData(presol));
   // A new transformed problem must discard the old certificate even when off.
   d->ready = false;
   d->published = false;
   d->acted = false;
   d->caught = false;
   d->attempted = false;
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLINITPRE(prepare)
{
   auto *d = reinterpret_cast<Data *>(SCIPpresolGetData(presol));
   if (!d->enabled || d->attempted || SCIPisReoptEnabled(scip))
      return SCIP_OKAY;
   d->attempted = true;
   auto start = Clock::now();
   double limit;
   SCIP_CALL(SCIPgetRealParam(scip, "limits/time", &limit));
   Work work{0, 0,
             start + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(
                         std::min(3600., std::max(0., limit - SCIPgetSolvingTime(scip)))))};
   bool applicable = false;
   try
   {
      Packet p(scip, work);
      d->feastol = SCIPfeastol(scip);
      p.read();
      applicable = true;
      Q b = bound(p);
      d->bound = p.sign == 1 ? down(b) : up(-b);
      d->ready = std::isfinite(d->bound) && !SCIPisInfinity(scip, std::abs(d->bound));
   }
   catch (const Refuse &e)
   {
      SCIPdebugMsg(scip, "fractional refusal at line %d\n", e.line);
   }
   catch (const std::exception &e)
   {
      SCIPdebugMsg(scip, "fractional exception: %s\n", e.what());
   }
   d->seconds = std::chrono::duration<double>(Clock::now() - start).count();
   d->visits = work.visits;
   SCIPinfoMessage(scip, nullptr, "[feature] name=fractional-homogenization applicable=%d acted=0 seconds=%.6f\n",
                   applicable ? 1 : 0, d->seconds);
   return SCIP_OKAY;
}
// A later incumbent below the installed paid bound contradicts its
// allowances: report a contract failure.
static SCIP_RETCODE audit(SCIP *scip, Data *d, SCIP_SOL *sol)
{
   if (!d->acted || sol == nullptr)
      return SCIP_OKAY;
   double original = SCIPgetSolOrigObj(scip, sol);
   double transformed = SCIPgetSolTransObj(scip, sol);
   bool below = !std::isfinite(transformed) || transformed < d->transformed || !std::isfinite(original);
   try
   {
      below = below || int(SCIPgetObjsense(scip)) * q(original) < d->minimized;
   }
   catch (...)
   {
      below = true; // cannot certify the comparison
   }
   if (!below)
      return SCIP_OKAY;
   ++d->failures;
   SCIPwarningMessage(scip,
                      "fractional-homogenization: later incumbent crosses the published bound "
                      "(transformed %.17g vs %.17g, original %.17g vs %.17g)\n",
                      transformed, d->transformed, original, d->bound);
   SCIPinfoMessage(scip, nullptr, "[fractional-homogenization] contract_failures=%d later_incumbent=1\n",
                   d->failures);
   d->acted = false;
   SCIPmarkBoundAuditFailed(scip);
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXEC(publish)
{
   auto *d = reinterpret_cast<Data *>(SCIPeventhdlrGetData(eventhdlr));
   if (SCIPeventGetType(event) & SCIP_EVENTTYPE_SOLFOUND)
      return audit(scip, d, SCIPeventGetSol(event));
   if (!d->enabled || !d->ready || d->published || SCIPgetDepth(scip) != 0)
      return SCIP_OKAY;
   auto start = Clock::now();
   assert(SCIPgetStage(scip) == SCIP_STAGE_SOLVING);
   d->published = true;
   // NODEFOCUSED precedes SCIP's copy of the domain (pseudo-objective)
   // bound into the node. Compare both, in transformed minimization units.
   double current = std::max(SCIPgetLocalLowerbound(scip), SCIPgetPseudoObjval(scip));
   double internal = 0;
   bool transported = false, covered = false, compatible = false;
   try
   {
      // d->bound is outward in original units, so objsense * d->bound is a
      // valid exact lower bound in original minimized units.
      d->minimized = Q(int(SCIPgetObjsense(scip))) * q(d->bound);
      transported = SCIPpaidBoundTransport(scip, d->minimized, &internal);
      if (transported && SCIPisGT(scip, internal, current))
      {
         covered = storedSolutionsCovered(scip, d);
         compatible = covered && SCIPpaidBoundIncumbentsCompatible(scip, internal, d->minimized);
      }
   }
   catch (...)
   {
      transported = false; // refuse; nothing was installed
   }
   if (!transported)
      SCIPinfoMessage(scip, nullptr, "fractional bound refused: no outward transformed bound\n");
   else if (SCIPisGT(scip, internal, current))
   {
      if (!covered)
         SCIPinfoMessage(scip, nullptr, "fractional bound refused: changed tolerances or uncovered stored solution\n");
      else if (!compatible)
         SCIPinfoMessage(scip, nullptr,
                         "fractional bound refused: original-unit bound %.17g crosses a stored incumbent\n",
                         d->bound);
      else if (!SCIPaddAdoptionCheck(scip, adoption, d))
         SCIPinfoMessage(scip, nullptr, "fractional bound refused: cannot enforce adoption check\n");
      else
      {
         // Keep this tree: a restart would pass the bound through SCIP's
         // ordinary floating-point objective conversions.
         scip->fractionalboundactive = TRUE;
         d->acted = true;
         d->transformed = internal;
         SCIP_CALL(SCIPupdateNodeLowerbound(scip, SCIPgetCurrentNode(scip), internal));
      }
   }
   SCIPinfoMessage(scip, nullptr, "fractional certified original bound=%.17g visits=%ld used=%d\n", d->bound,
                   d->visits, d->acted ? 1 : 0);
   double seconds = std::chrono::duration<double>(Clock::now() - start).count();
   SCIPinfoMessage(scip, nullptr,
                   "[feature] name=fractional-homogenization applicable=1 acted=%d seconds=%.6f\n",
                   d->acted ? 1 : 0, seconds);
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINITSOL(startEvents)
{
   auto *d = reinterpret_cast<Data *>(SCIPeventhdlrGetData(eventhdlr));
   if (!d->enabled || !d->ready)
      return SCIP_OKAY;
   // Audit later incumbents while the bound is in use.
   d->audited = true;
   SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_SOLFOUND, eventhdlr, nullptr, nullptr));
   if (d->published)
      return SCIP_OKAY;
   d->caught = true;
   SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, nullptr));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXITSOL(stopEvents)
{
   auto *d = reinterpret_cast<Data *>(SCIPeventhdlrGetData(eventhdlr));
   scip->fractionalboundactive = FALSE;
   d->acted = false;
   if (d->audited)
   {
      d->audited = false;
      SCIP_CALL(SCIPdropEvent(scip, SCIP_EVENTTYPE_SOLFOUND, eventhdlr, nullptr, -1));
   }
   if (!d->caught)
      return SCIP_OKAY;
   d->caught = false;
   SCIP_CALL(SCIPdropEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, -1));
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLFREE(destroy)
{
   delete reinterpret_cast<Data *>(SCIPpresolGetData(presol));
   SCIPpresolSetData(presol, nullptr);
   return SCIP_OKAY;
}
} // namespace
extern "C" SCIP_RETCODE SCIPincludePresolFractional(SCIP *scip)
{
   auto *d = new Data;
   SCIP_PRESOL *p = nullptr;
   SCIP_EVENTHDLR *h = nullptr;
   SCIP_CALL(SCIPincludePresolBasic(scip, &p, "fractional", "certified common-denominator root bound", 1000001, 0,
                                    SCIP_PRESOLTIMING_FAST, execute, reinterpret_cast<SCIP_PRESOLDATA *>(d)));
   SCIP_CALL(SCIPsetPresolFree(scip, p, destroy));
   SCIP_CALL(SCIPsetPresolInit(scip, p, reset));
   SCIP_CALL(SCIPsetPresolExit(scip, p, release));
   SCIP_CALL(SCIPsetPresolInitpre(scip, p, prepare));
   SCIP_CALL(SCIPincludeEventhdlrBasic(scip, &h, "fractional-root", "publish certified original-space root bound",
                                       publish, reinterpret_cast<SCIP_EVENTHDLRDATA *>(d)));
   SCIP_CALL(SCIPsetEventhdlrInitsol(scip, h, startEvents));
   SCIP_CALL(SCIPsetEventhdlrExitsol(scip, h, stopEvents));
   SCIP_CALL(SCIPaddBoolParam(scip, "presolving/fractional/enabled",
                              "compute a certified common-denominator root bound", &d->enabled, FALSE, TRUE,
                              nullptr, nullptr));
   return SCIP_OKAY;
}
