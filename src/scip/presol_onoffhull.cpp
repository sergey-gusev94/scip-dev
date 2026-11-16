/* Copyright (c) 2026. Licensed under the Apache License, Version 2.0.
 * Source-preserving on/off hull supports and linear-block compaction. */
#include "scip/presol_onoffhull.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_pow.h"
#include "scip/expr_product.h"
#include "scip/expr_sum.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "scip/onoffhull_math.hpp"
#include "scip/pub_cons.h"
#include "scip/pub_expr.h"
#include "scip/pub_misc.h"
#include "scip/pub_var.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <cfenv>
#include <cfloat>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <memory>
#include <set>
#if defined(__GLIBC__)
#include <gnu/libc-version.h>
#endif
using namespace onoffhull;
namespace
{
constexpr const char *NAME = "onoffhull";
using Clock = std::chrono::steady_clock;
struct Linear
{
   SCIP_CONS *cons;
   Poly a;
   double lhs, rhs;
   SCIP_Bool initial, separate;
};
struct Link
{
   int y = -1;
   Q lo = 0, hi = 0;
   int low = -1, high = -1;
   bool lower = false, upper = false;
};
struct Block
{
   int partition = -1;
   std::vector<int> agg;
   std::map<int, int> copyx, copyy;
   std::vector<int> terms;
   std::vector<int> ys;
};
struct LessRF
{
   bool operator()(const RF &a, const RF &b) const
   {
      return a.power != b.power ? a.power < b.power : a.num < b.num;
   }
};
struct Form
{
   RF r;
   std::map<RF, RF, LessRF> logs;
};
struct FCand
{
   SCIP_CONS *cons;
   int y;
   Q alpha, beta;
};
struct Data
{
   SCIP_Bool enabled = FALSE;
   std::vector<SCIP_VAR *> vars;
   std::vector<Linear> rows;
   std::vector<Block> blocks;
   std::vector<SCIP_CONS *> captured;
   std::vector<SCIP_CONS *> added;
   std::string prefix;
   std::vector<FCand> f;
   std::map<int, Link> links;
   std::map<std::string, int> refusals;
   std::set<SCIP_CONS *> disabledf;
   std::vector<Interval> box;
   long visits = 0, serial = 0, node = -1;
   size_t cursor = 0;
   int passes = 0, rootrun = -1, capturerun = -1;
   bool applicable = false, acted = false, capturedfirst = false;
   bool live = false, relativefixed = false;
   double certtol = 0;
   double seconds = 0, fseconds = 0;
   Clock::time_point deadline;
   void charge(size_t n = 1)
   {
      if (n > static_cast<size_t>(std::max(0L, 250000L - visits)))
      {
         visits = 250001;
         throw Refusal("work-limit");
      }
      visits += n;
      if (Clock::now() > deadline)
         throw Refusal("work-limit");
   }
};
struct Scope
{
   Data *d;
   Clock::time_point start;
   explicit Scope(Data *p) : d(p), start(Clock::now()) {}
   ~Scope() { d->seconds += std::chrono::duration<double>(Clock::now() - start).count(); }
};
static Data *data(SCIP_PRESOL *p) { return reinterpret_cast<Data *>(SCIPpresolGetData(p)); }
static void recordcontext(SCIP *scip, Data *d)
{
   d->certtol = d->live ? std::min(d->certtol, SCIPfeastol(scip)) : SCIPfeastol(scip);
   d->live = true;
}
static SCIP_RETCODE clearcontext(SCIP *scip, Data *d)
{
   if (d->relativefixed)
      SCIP_CALL(SCIPunfixParam(scip, "constraints/linear/checkrelmaxabs"));
   d->relativefixed = false;
   d->live = false;
   d->certtol = 0;
   return SCIP_OKAY;
}
static bool activevar(SCIP_VAR *v)
{
   auto s = SCIPvarGetStatus(v);
   return s == SCIP_VARSTATUS_COLUMN || s == SCIP_VARSTATUS_LOOSE;
}
static bool selector(SCIP_VAR *v)
{
   /* Implied integrality on CONTINUOUS variables is not checked by SCIP. */
   SCIP_VARTYPE type = SCIPvarGetType(v);
   return (type == SCIP_VARTYPE_BINARY || type == SCIP_VARTYPE_INTEGER) && SCIPvarIsBinary(v);
}
static bool linearcons(SCIP_CONS *c)
{
   return std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(c)), "linear") == 0;
}
static int vid(Data *d, SCIP_VAR *v)
{
   int i = SCIPvarGetIndex(v);
   if (i < 0 || i > 250000)
      throw Refusal("variable-index");
   if (static_cast<int>(d->vars.size()) <= i)
   {
      d->charge(i + 1 - d->vars.size());
      d->vars.resize(i + 1, nullptr);
   }
   if (d->vars[i] && d->vars[i] != v)
      throw Refusal("column-identity");
   d->vars[i] = v;
   return i;
}
static Poly affine(SCIP *scip, Data *d, SCIP_EXPR *e, int depth = 0)
{
   d->charge();
   if (depth > 64)
      throw Refusal("expression-depth");
   if (SCIPisExprValue(scip, e))
      return constant(exact(SCIPgetValueExprValue(e)));
   if (SCIPisExprVar(scip, e))
      return variable(vid(d, SCIPgetVarExprVar(e)));
   if (SCIPisExprSum(scip, e))
   {
      Poly p = constant(exact(SCIPgetConstantExprSum(e)));
      for (int j = 0; j < SCIPexprGetNChildren(e); ++j)
         add(p, affine(scip, d, SCIPexprGetChildren(e)[j], depth + 1), exact(SCIPgetCoefsExprSum(e)[j]));
      return p;
   }
   if (SCIPisExprProduct(scip, e))
   {
      Poly p = constant(exact(SCIPgetCoefExprProduct(e)));
      for (int j = 0; j < SCIPexprGetNChildren(e); ++j)
      {
         p = mul(p, affine(scip, d, SCIPexprGetChildren(e)[j], depth + 1));
         for (const auto &z : p)
            if (z.first.size() > 1)
               throw Refusal("not-affine");
      }
      return p;
   }
   throw Refusal("not-affine");
}
static bool scaleof(SCIP *scip, Data *d, SCIP_EXPR *e, int &y, Q &alpha, Q &beta)
{
   try
   {
      Poly p = affine(scip, d, e);
      y = -1;
      alpha = coeff(p, {});
      beta = 0;
      for (auto &z : p)
         if (!z.first.empty())
         {
            if (z.first.size() != 1 || y >= 0)
               return false;
            y = z.first[0];
            beta = z.second;
         }
      return y >= 0 && selector(d->vars[y]) && beta != 0 && alpha > 0 && alpha + beta > 0;
   }
   catch (const Refusal &)
   {
      return false;
   }
}
static bool findscale(SCIP *scip, Data *d, SCIP_EXPR *e, int &y, Q &a, Q &b, int depth = 0)
{
   d->charge();
   if (depth > 64)
      return false;
   if (SCIPisExprPower(scip, e) && SCIPgetExponentExprPow(e) == -1.0 &&
       scaleof(scip, d, SCIPexprGetChildren(e)[0], y, a, b))
      return true;
   for (int j = 0; j < SCIPexprGetNChildren(e); ++j)
      if (findscale(scip, d, SCIPexprGetChildren(e)[j], y, a, b, depth + 1))
         return true;
   return false;
}
static Form sum(Form a, const Form &b, const Algebra &alg)
{
   a.r = alg.sum(a.r, b.r);
   for (const auto &p : b.logs)
      a.logs[p.first] = alg.sum(a.logs[p.first], p.second);
   return a;
}
static Form product(const Form &a, const Form &b, const Algebra &alg)
{
   if (!a.logs.empty() && !b.logs.empty())
      throw Refusal("log-product");
   Form r;
   r.r = alg.product(a.r, b.r);
   for (const auto &p : a.logs)
      r.logs[p.first] = alg.product(p.second, b.r);
   for (const auto &p : b.logs)
      r.logs[p.first] = alg.product(p.second, a.r);
   return r;
}
static Form collect(SCIP *scip, Data *d, SCIP_EXPR *e, const Algebra &alg, int depth = 0)
{
   d->charge();
   if (depth > 64)
      throw Refusal("expression-depth");
   if (SCIPisExprValue(scip, e))
      return {{constant(exact(SCIPgetValueExprValue(e))), 0}, {}};
   if (SCIPisExprVar(scip, e))
      return {{variable(vid(d, SCIPgetVarExprVar(e))), 0}, {}};
   if (SCIPisExprSum(scip, e))
   {
      Form r{{constant(exact(SCIPgetConstantExprSum(e))), 0}, {}};
      for (int j = 0; j < SCIPexprGetNChildren(e); ++j)
      {
         Form c = collect(scip, d, SCIPexprGetChildren(e)[j], alg, depth + 1);
         Form w{{constant(exact(SCIPgetCoefsExprSum(e)[j])), 0}, {}};
         r = sum(r, product(c, w, alg), alg);
      }
      return r;
   }
   if (SCIPisExprProduct(scip, e))
   {
      Form r{{constant(exact(SCIPgetCoefExprProduct(e))), 0}, {}};
      for (int j = 0; j < SCIPexprGetNChildren(e); ++j)
         r = product(r, collect(scip, d, SCIPexprGetChildren(e)[j], alg, depth + 1), alg);
      return r;
   }
   if (SCIPisExprPower(scip, e))
   {
      double p = SCIPgetExponentExprPow(e);
      if (p <= -1.0 && p >= -4.0 && p == std::floor(p))
      {
         if (affine(scip, d, SCIPexprGetChildren(e)[0]) != alg.t)
            throw Refusal("different-scale");
         return {{constant(1), static_cast<int>(-p)}, {}};
      }
      if (p >= 0.0 && p <= 4.0 && p == std::floor(p))
      {
         Form a = collect(scip, d, SCIPexprGetChildren(e)[0], alg, depth + 1), r{{constant(1), 0}, {}};
         for (int k = 0; k < p; ++k)
            r = product(r, a, alg);
         return r;
      }
      throw Refusal("power");
   }
   if (std::strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(e)), "log") == 0)
   {
      Form a = collect(scip, d, SCIPexprGetChildren(e)[0], alg, depth + 1);
      if (!a.logs.empty())
         throw Refusal("nested-log");
      Form r;
      r.logs[alg.reduce(a.r)] = {constant(1), 0};
      return r;
   }
   throw Refusal("operator");
}
static Q magnitude(Interval a) { return std::max(abs(a.lo), abs(a.hi)); }
static Interval exprange(SCIP *scip, Data *d, SCIP_EXPR *e, Q &error, int depth = 0)
{
   d->charge();
   if (depth > 64)
      throw Refusal("expression-depth");
   Interval r{0, 0};
   Q eps = Q(1) / (Z(1) << 48);
   if (SCIPisExprVar(scip, e))
   {
      Interval v = d->box.at(vid(d, SCIPgetVarExprVar(e)));
      if (v.lo > v.hi)
         throw Refusal("unbounded-context");
      return v;
   }
   if (SCIPisExprValue(scip, e))
   {
      Q q = exact(SCIPgetValueExprValue(e));
      return {q, q};
   }
   if (SCIPisExprSum(scip, e))
   {
      r = {exact(SCIPgetConstantExprSum(e)), exact(SCIPgetConstantExprSum(e))};
      for (int j = 0; j < SCIPexprGetNChildren(e); ++j)
      {
         Q c = exact(SCIPgetCoefsExprSum(e)[j]), er = 0;
         Interval a = exprange(scip, d, SCIPexprGetChildren(e)[j], er, depth + 1);
         r = plus(r, times({c, c}, a));
         error += abs(c) * er + eps * (magnitude(r) + abs(c) * magnitude(a));
      }
   }
   else if (SCIPisExprProduct(scip, e))
   {
      Q c = exact(SCIPgetCoefExprProduct(e));
      r = {c, c};
      for (int j = 0; j < SCIPexprGetNChildren(e); ++j)
      {
         Q er = 0;
         Interval a = exprange(scip, d, SCIPexprGetChildren(e)[j], er, depth + 1);
         error = error * magnitude(a) + er * magnitude(r) + error * er;
         r = times(r, a);
         error += eps * magnitude(r);
      }
   }
   else if (SCIPisExprPower(scip, e))
   {
      Q er = 0;
      Interval a = exprange(scip, d, SCIPexprGetChildren(e)[0], er, depth + 1);
      double p = SCIPgetExponentExprPow(e);
      if (p >= 0 && p <= 4 && p == std::floor(p))
      {
         r = {1, 1};
         Q m = magnitude(a), lo = 1, hi = 1;
         for (int k = 0; k < p; ++k)
         {
            r = times(r, a);
            lo *= m;
            hi *= m + er;
         }
         error = hi - lo + eps * (hi + 1);
      }
      else if (p <= -1 && p >= -4 && p == std::floor(p))
      {
         if (a.lo <= er)
            throw Refusal("inverse-domain");
         r = {1, 1};
         Q lo = 1, hi = 1;
         for (int k = 0; k < -p; ++k)
         {
            r = times(r, {Q(1) / a.hi, Q(1) / a.lo});
            lo /= a.lo;
            hi /= a.lo - er;
         }
         error = hi - lo + eps * (hi + 1);
      }
      else
         throw Refusal("power-error");
   }
   else if (std::strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(e)), "log") == 0)
   {
      Q er = 0;
      Interval a = exprange(scip, d, SCIPexprGetChildren(e)[0], er, depth + 1);
      if (a.lo <= er)
         throw Refusal("log-domain");
      r = {logarithm(a.lo).lo, logarithm(a.hi).hi};
      error = er / (a.lo - er) + eps * std::max(Q(1), magnitude(r));
   }
   else
      throw Refusal("operator-error");
   error *= 1 + eps;
   error += Q(1) / (Z(1) << 800);
   if (magnitude(r) > Q(1e18) || error > Q(1e12))
      throw Refusal("activity");
   return r;
}
static bool librarysupported()
{
#if defined(__GLIBC__) && defined(__x86_64__) && !defined(__FAST_MATH__)
   // glibc 2.34/2.39 dbl-64 e_log.c documents <0.521 ulp, e_pow.c
   // documents 0.54 ulp. 2^-48 covers these and arithmetic rounding.
   // Source: https://sourceware.org/git/glibc.git (release tags, dbl-64).
   if (std::fegetround() != FE_TONEAREST || DBL_MANT_DIG != 53)
      return false;
   const char *v = gnu_get_libc_version();
   return !strcmp(v, "2.34") || !strcmp(v, "2.39");
#else
   return false;
#endif
}
static void buildbox(SCIP *scip, Data *d)
{
   Q tau = exact(SCIPfeastol(scip));
   if (tau <= 0 || tau >= Q(1, 100))
      throw Refusal("tolerance");
   Q theta = tau / (1 - tau);
   d->charge(d->vars.size());
   d->box.assign(d->vars.size(), {1, 0});
   for (size_t i = 0; i < d->vars.size(); ++i)
   {
      d->charge();
      if (d->vars[i])
      {
         SCIP_VAR *v = d->vars[i];
         if (!activevar(v))
            continue;
         double lb = SCIPvarGetLbGlobal(v), ub = SCIPvarGetUbGlobal(v);
         if (SCIPisInfinity(scip, -lb) || SCIPisInfinity(scip, ub))
            continue;
         Q l = exact(lb), u = exact(ub);
         d->box[i] = {l - theta * std::max(Q(1), Q(abs(l))), u + theta * std::max(Q(1), Q(abs(u)))};
      }
   }
}
static Poly plane(SCIP *scip, Data *d, const FCand &c, SCIP_SOL *sol, Q &slack)
{
   if (!SCIPconsIsActive(c.cons) || !SCIPconsIsChecked(c.cons) || SCIPconsIsModifiable(c.cons) ||
       strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(c.cons)), "nonlinear"))
      throw Refusal("source-handler");
   int y = -1;
   Q a, b;
   SCIP_EXPR *expr = SCIPgetExprNonlinear(c.cons);
   if (!findscale(scip, d, expr, y, a, b))
      throw Refusal("current-scale");
   Algebra alg(y, a, b);
   Form f = collect(scip, d, expr, alg);
   buildbox(scip, d);
   for (auto &z : f.r.num)
      for (int i : z.first)
         if (!activevar(d->vars[i]))
            throw Refusal("aggregation");
   auto tbox = range(alg.t, d->box);
   if (tbox.lo <= 0)
      throw Refusal("scale-domain");
   double t = down(a + b * exact(SCIPgetSolVal(scip, sol, d->vars[y])));
   if (t <= 0)
      throw Refusal("anchor-scale");
   Poly out;
   Q h = 0;
   RF rest = f.r;
   bool nonlinear = false;
   // A box-paid non-perspective residual is mathematically valid, but its
   // numerically weak rows exposed wrong global conclusions in the native
   // hull-plus-compact regression. Admit only an exact perspective identity.
   if (rest.power > 1)
      throw Refusal("noncanonical-perspective-residual");
   Poly p;
   if (rest.power == 1)
   {
      auto qr = divide(rest.num, y, a, b);
      p = qr.first;
      rest.num = qr.second;
      for (auto it = rest.num.begin(); it != rest.num.end();)
      {
         if (it->first.size() == 2 && it->first[0] == it->first[1] && it->first[0] != y && it->second > 0)
         {
            int i = it->first[0];
            Q q = it->second, w = exact(SCIPgetSolVal(scip, sol, d->vars[i]) / t);
            add(out, variable(i), 2 * q * w);
            h -= q * w * w;
            it = rest.num.erase(it);
            nonlinear = true;
         }
         else
            ++it;
      }
   }
   else
   {
      p = rest.num;
      rest.num.clear();
   }
   for (auto it = p.begin(); it != p.end();)
   {
      if (it->first.size() <= 1)
      {
         add(out, {{it->first, it->second}});
         it = p.erase(it);
      }
      else
         ++it;
   }
   if (!p.empty() || !rest.num.empty())
      throw Refusal("noncanonical-perspective-residual");
   for (auto &atom : f.logs)
   {
      const RF &arg = atom.first;
      RF wcoef = alg.reduce(atom.second);
      if (arg.power != 1 || wcoef.power != 0)
         throw Refusal("log-form");
      Q aa = coeff(arg.num, {y}) / b;
      if (aa <= 0 || coeff(arg.num, {}) != aa * a)
         throw Refusal("log-affine");
      Poly n = arg.num;
      add(n, alg.t, -aa);
      if (n.size() != 1 || n.begin()->first.size() != 1)
         throw Refusal("log-argument");
      int i = n.begin()->first[0];
      if (i == y)
         throw Refusal("log-coordinate");
      Q k = n.begin()->second;
      Q cc = -coeff(wcoef.num, {y}) / b;
      if (cc <= 0)
         throw Refusal("log-sign");
      Poly residue = wcoef.num;
      add(residue, alg.t, cc);
      if (!residue.empty())
         throw Refusal("nonperspective-log-coefficient");
      Interval ar = range(arg, alg, d->box);
      if (ar.lo <= 0)
         throw Refusal("log-domain");
      Q w = exact(SCIPgetSolVal(scip, sol, d->vars[i]) / t), u = aa + k * w;
      if (u <= 0)
         w = 0;
      u = aa + k * w;
      Q slope = -cc * k / u;
      add(out, variable(i), slope);
      h += -cc * logarithm(u).hi - slope * w;
      nonlinear = true;
   }
   if (!nonlinear)
      throw Refusal("no-perspective-curvature");
   add(out, alg.t, h);
   Q err = 0;
   exprange(scip, d, expr, err);
   slack = exact(SCIPfeastol(scip)) + err;
   // This support is for the final stored expression, so no original-expression
   // tolerance or final original-check warning is used as an acceptance premise.
   return out;
}
static Linear readlinear(SCIP *scip, Data *d, SCIP_CONS *c)
{
   if (!linearcons(c) || SCIPconsIsModifiable(c) || !SCIPconsIsChecked(c))
      throw Refusal("linear-handler");
   Linear r{c,
            {},
            SCIPgetLhsLinear(scip, c),
            SCIPgetRhsLinear(scip, c),
            SCIPconsIsInitial(c),
            SCIPconsIsSeparated(c)};
   int n = SCIPgetNVarsLinear(scip, c);
   SCIP_VAR **vs = SCIPgetVarsLinear(scip, c);
   double *as = SCIPgetValsLinear(scip, c);
   for (int j = 0; j < n; ++j)
   {
      d->charge();
      int i = vid(d, vs[j]);
      if (r.a.count({i}))
         throw Refusal("repeated-column");
      r.a[{i}] = exact(as[j]);
   }
   return r;
}
static bool finiteeq(SCIP *scip, const Linear &r, double rhs)
{
   return !SCIPisInfinity(scip, abs(r.lhs)) && !SCIPisInfinity(scip, abs(r.rhs)) && r.lhs == rhs &&
          r.rhs == rhs;
}
static void capture(SCIP *scip, Data *d)
{
   bool hasbinary = false;
   for (int i = 0; i < SCIPgetNVars(scip); ++i)
   {
      d->charge();
      hasbinary = hasbinary || selector(SCIPgetVars(scip)[i]);
   }
   if (!hasbinary)
   {
      d->capturedfirst = true;
      return;
   }
   d->rows.clear();
   d->blocks.clear();
   d->links.clear();
   d->f.clear();
   SCIP_CONS **cs = SCIPgetConss(scip);
   int nc = SCIPgetNConss(scip);
   std::vector<int> parts;
   for (int k = 0;; ++k)
   {
      d->prefix = "onoffhull_" + std::to_string(k) + "_";
      bool used = false;
      for (int c = 0; c < nc; ++c)
      {
         d->charge();
         if (!strncmp(SCIPconsGetName(cs[c]), d->prefix.c_str(), d->prefix.size()))
            used = true;
      }
      if (!used)
         break;
   }
   for (int c = 0; c < nc; ++c)
   {
      d->charge();
      if (!SCIPconsIsChecked(cs[c]) || SCIPconsIsModifiable(cs[c]))
         continue;
      if (linearcons(cs[c]))
      {
         try
         {
            Linear r = readlinear(scip, d, cs[c]);
            int ri = d->rows.size();
            d->rows.push_back(r);
            if (finiteeq(scip, r, 1) && r.a.size() >= 2)
            {
               bool ok = true;
               for (auto &z : r.a)
               {
                  d->charge();
                  ok &= z.second == 1 && selector(d->vars[z.first[0]]);
               }
               if (ok)
                  parts.push_back(ri);
            }
         }
         catch (const Refusal &)
         {
         }
      }
      else if (!strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cs[c])), "nonlinear") &&
               !SCIPisInfinity(scip, SCIPgetRhsNonlinear(cs[c])) &&
               SCIPisInfinity(scip, -SCIPgetLhsNonlinear(cs[c])))
      {
         int y = -1;
         Q a, b;
         try
         {
            if (findscale(scip, d, SCIPgetExprNonlinear(cs[c]), y, a, b))
            {
               d->f.push_back({cs[c], y, a, b});
               SCIPcaptureCons(scip, cs[c]);
               d->captured.push_back(cs[c]);
            }
         }
         catch (const Refusal &)
         {
         }
      }
   }
   for (size_t r = 0; r < d->rows.size(); ++r)
   {
      d->charge();
      const Linear &row = d->rows[r];
      if (row.a.size() != 2)
         continue;
      for (auto &v : row.a)
      {
         int x = v.first[0], y = -1;
         Q c;
         for (auto &o : row.a)
            if (o.first != v.first)
            {
               y = o.first[0];
               c = o.second;
            }
         if (selector(d->vars[x]) || !selector(d->vars[y]))
            continue;
         for (int side = 0; side < 2; ++side)
         {
            double bound = side == 0 ? row.rhs : row.lhs;
            if (bound != 0)
               continue;
            Q a = v.second * (side == 0 ? 1 : -1), cap = -c / v.second;
            Link &link = d->links[x];
            if (link.y >= 0 && link.y != y)
            {
               link.y = -2;
               continue;
            }
            if (link.y == -2)
               continue;
            link.y = y;
            if (a > 0)
            {
               if (!link.upper || cap < link.hi)
               {
                  link.hi = cap;
                  link.high = r;
               }
               link.upper = true;
            }
            else
            {
               if (!link.lower || cap > link.lo)
               {
                  link.lo = cap;
                  link.low = r;
               }
               link.lower = true;
            }
         }
      }
   }
   for (auto it = d->links.begin(); it != d->links.end();)
   {
      d->charge();
      auto &l = it->second;
      SCIP_VAR *v = d->vars[it->first];
      if (!l.lower && SCIPvarGetLbGlobal(v) == 0)
      {
         l.lower = true;
         l.lo = 0;
      }
      if (!l.upper && SCIPvarGetUbGlobal(v) == 0)
      {
         l.upper = true;
         l.hi = 0;
      }
      if (l.y < 0 || !l.upper || !l.lower || l.lo > 0 || l.hi < 0)
         it = d->links.erase(it);
      else
         ++it;
   }
   for (int pr : parts)
   {
      d->charge();
      Block block;
      block.partition = pr;
      std::set<int> ys;
      for (auto &z : d->rows[pr].a)
      {
         d->charge();
         ys.insert(z.first[0]);
         block.ys.push_back(z.first[0]);
      }
      for (size_t r = 0; r < d->rows.size(); ++r)
      {
         d->charge();
         const Linear &row = d->rows[r];
         if (!finiteeq(scip, row, 0) || row.a.size() < 3)
            continue;
         for (auto &orig : row.a)
         {
            d->charge(row.a.size());
            if (orig.second != 1 && orig.second != -1)
               continue;
            int x = orig.first[0];
            bool ok = true;
            std::set<int> owners;
            for (auto &z : row.a)
               if (z.first != orig.first)
               {
                  auto it = d->links.find(z.first[0]);
                  if (z.second != -orig.second || it == d->links.end() || !ys.count(it->second.y) ||
                      !owners.insert(it->second.y).second)
                  {
                     ok = false;
                     break;
                  }
               }
            if (!ok)
               continue;
            block.agg.push_back(r);
            for (auto &z : row.a)
               if (z.first != orig.first)
               {
                  int v = z.first[0];
                  if (block.copyx.count(v))
                  {
                     ok = false;
                     break;
                  }
                  block.copyx[v] = x;
                  block.copyy[v] = d->links.at(v).y;
               }
            if (!ok)
               throw Refusal("copy-overlap");
            break;
         }
      }
      if (block.agg.empty())
         continue;
      std::set<int> coordinates;
      for (const auto &z : block.copyx)
         coordinates.insert(z.second);
      if (coordinates.size() != block.agg.size())
         continue;
      bool disjoint = true;
      for (const auto &z : block.copyx)
      {
         d->charge();
         disjoint &= !coordinates.count(z.first);
      }
      if (!disjoint)
         continue;
      bool ok = true;
      std::set<int> special(block.agg.begin(), block.agg.end());
      special.insert(pr);
      for (auto &c : block.copyx)
      {
         d->charge();
         const Link &l = d->links.at(c.first);
         if (l.low >= 0)
            special.insert(l.low);
         if (l.high >= 0)
            special.insert(l.high);
         if (SCIPvarGetObj(d->vars[c.first]) != 0 ||
             SCIPvarGetType(d->vars[c.first]) != SCIP_VARTYPE_CONTINUOUS)
            ok = false;
      }
      for (size_t r = 0; r < d->rows.size() && ok; ++r)
         if (!special.count(r))
         {
            d->charge(1 + d->rows[r].a.size());
            const Linear &row = d->rows[r];
            std::set<int> own;
            bool touches = false;
            for (auto &z : row.a)
               if (block.copyx.count(z.first[0]))
               {
                  touches = true;
                  own.insert(block.copyy.at(z.first[0]));
               }
            if (!touches)
               continue;
            if (own.size() != 1 || !((row.rhs == 0 && SCIPisInfinity(scip, -row.lhs)) ||
                                     (row.lhs == 0 && SCIPisInfinity(scip, row.rhs))))
            {
               ok = false;
               break;
            }
            int y = *own.begin();
            for (auto &z : row.a)
               if (z.first[0] != y && (!block.copyx.count(z.first[0]) || block.copyy.at(z.first[0]) != y))
               {
                  ok = false;
                  break;
               }
            if (ok)
               block.terms.push_back(r);
         }
      // Nonlinear incidence must not cross private copies. Scan only candidate blocks.
      for (int c = 0; c < nc && ok; ++c)
         if (!linearcons(cs[c]))
         {
            d->charge();
            SCIP_Bool success = FALSE;
            int n = 0;
            SCIP_RETCODE ret = SCIPgetConsNVars(scip, cs[c], &n, &success);
            if (ret != SCIP_OKAY || !success)
            {
               ok = false;
               break;
            }
            if (n < 0 || n > 250000)
            {
               ok = false;
               break;
            }
            d->charge(n);
            std::vector<SCIP_VAR *> vv(n);
            ret = SCIPgetConsVars(scip, cs[c], vv.data(), n, &success);
            if (ret != SCIP_OKAY || !success)
            {
               ok = false;
               break;
            }
            for (auto *v : vv)
            {
               d->charge();
               if (!v || block.copyx.count(SCIPvarGetIndex(v)))
                  ok = false;
            }
         }
      if (ok && !block.terms.empty())
      {
         d->blocks.push_back(block);
         std::set<int> keep = special;
         keep.insert(block.terms.begin(), block.terms.end());
         for (int r : keep)
         {
            SCIPcaptureCons(scip, d->rows[r].cons);
            d->captured.push_back(d->rows[r].cons);
         }
      }
   }
   d->capturedfirst = true;
   SCIPinfoMessage(scip, nullptr, "[onoffhull-capture] linear-blocks=%zu perspective-rows=%zu\n",
                   d->blocks.size(), d->f.size());
}
static Q linearallowance(SCIP *scip, Data *d, int index)
{
   const Linear &old = d->rows.at(index);
   if (!SCIPconsIsActive(old.cons) || !linearcons(old.cons))
      throw Refusal("upgraded-or-deleted-source");
   Linear now = readlinear(scip, d, old.cons);
   Q factor = 0;
   for (auto &z : old.a)
   {
      if (!activevar(d->vars[z.first[0]]))
         throw Refusal("aggregated-source");
      auto it = now.a.find(z.first);
      if (it == now.a.end())
         throw Refusal("rewritten-source");
      Q f = it->second / z.second;
      if (factor == 0)
         factor = f;
      if (f != factor || f <= 0)
         throw Refusal("non-scaling-map");
   }
   if (now.a.size() != old.a.size() || factor == 0)
      throw Refusal("rewritten-source");
   bool relevantupper = !SCIPisInfinity(scip, old.rhs), relevantlower = !SCIPisInfinity(scip, -old.lhs);
   if (relevantupper && (SCIPisInfinity(scip, now.rhs) || exact(now.rhs) / factor > exact(old.rhs)))
      throw Refusal("weakened-side");
   if (relevantlower && (SCIPisInfinity(scip, -now.lhs) || exact(now.lhs) / factor < exact(old.lhs)))
      throw Refusal("weakened-side");
   Q tau = exact(SCIPfeastol(scip)), side = 1;
   if (relevantupper)
      side = std::max(side, Q(abs(exact(now.rhs))));
   if (relevantlower)
      side = std::max(side, Q(abs(exact(now.lhs))));
   Q activity = magnitude(range(now.a, d->box)); // Add absolute entries, not canceled activity.
   activity = 0;
   for (auto &z : now.a)
      activity += abs(z.second) * magnitude(d->box.at(z.first[0]));
   Q er = Q(now.a.size() + 4) / (Z(1) << 50) * (activity + 1);
   return (tau * side / (1 - tau) + er) / factor;
}
struct Ready
{
   std::vector<SCIP_VAR *> vars;
   std::vector<double> vals;
   double rhs;
};
static Ready prepareconstraint(SCIP *scip, Data *d, Poly p, Q rhs)
{
   Q largest = 1;
   for (auto &z : p)
      largest = std::max(largest, Q(abs(z.second)));
   int exp;
   std::frexp(up(largest), &exp);
   Q scaleq = Q(1) / (Z(1) << std::max(0, exp));
   p = scale(p, scaleq);
   rhs *= scaleq;
   Ready r;
   Q peak = 0;
   for (const auto &z : p)
      peak = std::max(peak, Q(abs(z.second)));
   SCIP_Real ratio = 1e4;
   if (SCIPgetRealParam(scip, "separating/maxcoefratio", &ratio) != SCIP_OKAY)
      throw Refusal("coefficient-policy");
   Q threshold = peak / exact(std::min(ratio, 1e4));
   for (auto &z : p)
   {
      if (z.first.size() != 1)
         throw Refusal("nonlinear-compact");
      int i = z.first[0];
      double a = down(z.second);
      if (SCIPisZero(scip, a) || abs(z.second) < threshold)
         a = 0;
      rhs += abs(exact(a) - z.second) * magnitude(d->box.at(i));
      if (a != 0)
      {
         r.vars.push_back(d->vars[i]);
         r.vals.push_back(a);
      }
   }
   Q activity = 0;
   for (size_t j = 0; j < r.vars.size(); ++j)
      activity += abs(exact(r.vals[j])) * magnitude(d->box.at(SCIPvarGetIndex(r.vars[j])));
   rhs += Q(r.vars.size() + 4) / (Z(1) << 50) * (activity + abs(rhs) + 1);
   r.rhs = up(rhs);
   return r;
}
static SCIP_RETCODE addconstraint(SCIP *scip, Data *d, const Ready &r)
{
   char name[80];
   std::snprintf(name, sizeof name, "%sH_%ld", d->prefix.c_str(), ++d->serial);
   SCIP_CONS *c = nullptr;
   SCIP_CALL(SCIPcreateConsLinear(scip, &c, name, r.vars.size(), const_cast<SCIP_VAR **>(r.vars.data()),
                                  const_cast<double *>(r.vals.data()), -SCIPinfinity(scip), r.rhs, TRUE, TRUE,
                                  FALSE, FALSE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE));
   SCIP_CALL(SCIPaddCons(scip, c));
   recordcontext(scip, d);
   d->added.push_back(c);
   d->acted = true;
   return SCIP_OKAY;
}
static SCIP_RETCODE publishH(SCIP *scip, Data *d, const Block &block, int bi,
                            const std::multimap<std::string, std::string> &finalhandlers)
{
   std::string refusal;
   int upgraded = 0, aggregated = 0, changed = 0, multicopy = 0, multix = 0, rewritteny = 0;
   int varbound = 0, setppc = 0, otherreplacement = 0, missing = 0;
   try
   {
      d->charge(block.agg.size() + block.terms.size() + block.copyx.size() + block.ys.size());
      std::set<int> sources(block.agg.begin(), block.agg.end());
      sources.insert(block.terms.begin(), block.terms.end());
      sources.insert(block.partition);
      for (const auto &z : block.copyx)
      {
         const auto &l = d->links.at(z.first);
         if (l.low >= 0)
            sources.insert(l.low);
         if (l.high >= 0)
            sources.insert(l.high);
      }
      for (int r : sources)
         if (!SCIPconsIsActive(d->rows[r].cons) || !linearcons(d->rows[r].cons))
         {
            ++upgraded;
            auto range = finalhandlers.equal_range(SCIPconsGetName(d->rows[r].cons));
            if (range.first == range.second)
               ++missing;
            for (auto it = range.first; it != range.second; ++it)
               if (it->second == "varbound")
                  ++varbound;
               else if (it->second == "setppc")
                  ++setppc;
               else
                  ++otherreplacement;
         }
      for (const auto &z : block.copyx)
         if (!activevar(d->vars[z.first]) || !activevar(d->vars[z.second]))
            ++aggregated;
      std::set<int> coordinates;
      for (const auto &z : block.copyx)
      {
         coordinates.insert(z.second);
         if (SCIPvarGetStatus(d->vars[z.first]) == SCIP_VARSTATUS_MULTAGGR)
            ++multicopy;
      }
      for (int x : coordinates)
         if (SCIPvarGetStatus(d->vars[x]) == SCIP_VARSTATUS_MULTAGGR)
            ++multix;
      for (int y : block.ys)
         if (!activevar(d->vars[y]))
            ++rewritteny;
      for (int r : block.terms)
         if (SCIPconsIsActive(d->rows[r].cons) && linearcons(d->rows[r].cons))
            try
            {
               Linear now = readlinear(scip, d, d->rows[r].cons);
               if (now.a != d->rows[r].a)
                  ++changed;
            }
            catch (const Refusal &)
            {
               ++changed;
            }
      for (int y : block.ys)
      {
         d->charge();
         if (!selector(d->vars[y]))
            throw Refusal("selector-type");
      }
      if (block.ys.size() * SCIPfeastol(scip) >= 0.1)
         throw Refusal("partition-tolerance");
      std::set<int> xs;
      for (auto &z : block.copyx)
         xs.insert(z.second);
      for (auto &z : block.copyx)
         if (!activevar(d->vars[z.first]) || !activevar(d->vars[z.second]) ||
             !activevar(d->vars[block.copyy.at(z.first)]))
            throw Refusal("aggregated-copy-or-aggregate");
      buildbox(scip, d);
      Q eta = exact(SCIPfeastol(scip));
      std::map<int, Q> allowances;
      for (int r : block.agg)
         allowances[r] = linearallowance(scip, d, r);
      for (int r : block.terms)
         allowances[r] = linearallowance(scip, d, r);
      Q partdelta = linearallowance(scip, d, block.partition);
      if (block.ys.size() * eta + partdelta >= 1)
         throw Refusal("partition-tolerance");
      std::map<int, Q> delta, btol;
      for (auto &z : block.copyx)
      {
         d->charge();
         const Link &l = d->links.at(z.first);
         Q e = 0;
         if (l.low >= 0)
            e = std::max(e, Q(linearallowance(scip, d, l.low) / abs(coeff(d->rows[l.low].a, {z.first}))));
         if (l.high >= 0)
            e = std::max(e, Q(linearallowance(scip, d, l.high) / abs(coeff(d->rows[l.high].a, {z.first}))));
         delta[z.first] = e;
         Q mag = std::max(Q(abs(exact(SCIPvarGetLbGlobal(d->vars[z.first])))),
                          Q(abs(exact(SCIPvarGetUbGlobal(d->vars[z.first])))));
         btol[z.first] = eta * std::max(Q(1), mag) / (1 - eta);
      }
      std::map<int, std::map<int, Interval>> boxes;
      for (int y : block.ys)
         for (int x : xs)
         {
            d->charge(block.copyx.size() + 1);
            Interval b{0, 0};
            for (auto &v : block.copyx)
               if (v.second == x && block.copyy.at(v.first) == y)
               {
                  const Link &l = d->links.at(v.first);
                  b = {std::max(l.lo, exact(SCIPvarGetLbGlobal(d->vars[v.first]))),
                       std::min(l.hi, exact(SCIPvarGetUbGlobal(d->vars[v.first])))};
               }
            b.lo = std::max(b.lo, exact(SCIPvarGetLbGlobal(d->vars[x])));
            b.hi = std::min(b.hi, exact(SCIPvarGetUbGlobal(d->vars[x])));
            if (b.lo > b.hi)
               throw Refusal("empty-term-box");
            boxes[y][x] = b;
         }
      // Construct every row before publication; all mappings must pass first.
      std::vector<std::pair<Poly, Q>> pending;
      for (int r : block.terms)
      {
         d->charge(1 + d->rows[r].a.size());
         const Linear &row = d->rows[r];
         Q sign = row.rhs == 0 ? 1 : -1;
         int owner = -1;
         Poly f;
         for (auto &z : row.a)
         {
            int v = z.first[0];
            if (block.copyx.count(v))
            {
               add(f, variable(block.copyx.at(v)), sign * z.second);
               owner = block.copyy.at(v);
            }
            else
               add(f, constant(sign * z.second));
         }
         if (owner < 0)
            throw Refusal("term-owner");
         std::map<int, Q> Ms;
         Q maxMsum = 0;
         for (int y : block.ys)
            if (y != owner)
            {
               d->charge(1 + f.size());
               Q M = coeff(f, {});
               for (auto &z : f)
                  if (!z.first.empty())
                  {
                     auto b = boxes[y][z.first[0]];
                     M += z.second * (z.second > 0 ? b.hi : b.lo);
                  }
               Ms[y] = M;
               maxMsum += abs(M);
            }
         Q G = 0;
         for (int y : block.ys)
         {
            d->charge();
            Q g = eta * maxMsum;
            if (y == owner)
               g += allowances[r] + eta * abs(coeff(row.a, {owner}));
            for (int ai : block.agg)
            {
               d->charge(1 + d->rows[ai].a.size() + block.copyx.size());
               const Linear &ar = d->rows[ai];
               int x = -1;
               for (auto &z : ar.a)
                  if (xs.count(z.first[0]))
                     x = z.first[0];
               if (x < 0)
                  throw Refusal("aggregate-map");
               Q e = allowances[ai], actdist = 0;
               for (auto &v : block.copyx)
                  if (v.second == x)
                  {
                     const Link &l = d->links.at(v.first);
                     Q vdist = eta * std::max(Q(abs(l.lo)), Q(abs(l.hi))) + delta.at(v.first);
                     if (block.copyy.at(v.first) != y)
                        e += vdist;
                     else
                        actdist = vdist + btol.at(v.first);
                  }
               Q dist = e;
               if (y != owner)
               {
                  Q mag = std::max(Q(abs(exact(SCIPvarGetLbGlobal(d->vars[x])))),
                                   Q(abs(exact(SCIPvarGetUbGlobal(d->vars[x])))));
                  dist = std::max(Q(e + actdist), Q(eta * std::max(Q(1), mag) / (1 - eta)));
               }
               g += abs(coeff(f, {x})) * dist;
            }
            G = std::max(G, g);
         }
         Poly p = f;
         Q rhs = -coeff(p, {}) + G;
         p.erase(Mon{});
         for (auto &m : Ms)
            add(p, variable(m.first), -m.second);
         pending.push_back({p, rhs});
      }
      std::vector<Ready> ready;
      for (auto &p : pending)
         ready.push_back(prepareconstraint(scip, d, p.first, p.second));
      // Prepay the atomic publication: no budget refusal after flags change.
      d->charge(block.terms.size() + ready.size());
      for (const auto &r : ready)
         d->charge(r.vars.size());
      d->applicable = true;
      if (!SCIPisParamFixed(scip, "constraints/linear/checkrelmaxabs"))
      {
         SCIP_CALL(SCIPfixParam(scip, "constraints/linear/checkrelmaxabs"));
         d->relativefixed = true;
      }
      for (auto &r : ready)
         SCIP_CALL(addconstraint(scip, d, r));
      for (int r : block.terms)
      {
         SCIP_CALL(SCIPsetConsInitial(scip, d->rows[r].cons, FALSE));
         SCIP_CALL(SCIPsetConsSeparated(scip, d->rows[r].cons, FALSE));
      }
   }
   catch (const Refusal &e)
   {
      refusal = e.what();
   }
   SCIPinfoMessage(scip, nullptr,
                   "[onoffhull-block] block=%d partition=%s admitted=%d inactive-sources=%d "
                   "replacement-varbound=%d replacement-setppc=%d replacement-other=%d deleted-or-renamed=%d "
                   "aggregated=%d multi-copies=%d multi-aggregates=%d rewritten-selectors=%d changed-terms=%d reason=%s\n",
                   bi, SCIPconsGetName(d->rows[block.partition].cons), refusal.empty(), upgraded,
                   varbound, setppc, otherreplacement, missing, aggregated, multicopy, multix, rewritteny, changed,
                   refusal.empty() ? "linear" : refusal.c_str());
   return SCIP_OKAY;
}
static SCIP_RETCODE cleanup(SCIP *scip, Data *d)
{
   // This is called only from first restarted PRESOLVING, never EXITPRESOLVE.
   SCIP_CONS **cs = SCIPgetConss(scip);
   std::vector<SCIP_CONS *> del;
   for (int i = 0; i < SCIPgetNConss(scip); ++i)
      if (!d->prefix.empty() && !strncmp(SCIPconsGetName(cs[i]), d->prefix.c_str(), d->prefix.size()))
         del.push_back(cs[i]);
   for (auto *c : del)
      SCIP_CALL(SCIPdelCons(scip, c));
   std::set<int> terms;
   for (const auto &b : d->blocks)
      terms.insert(b.terms.begin(), b.terms.end());
   for (int ri : terms)
   {
      auto &row = d->rows[ri];
      if (SCIPconsIsActive(row.cons) && linearcons(row.cons))
      {
         SCIP_CALL(SCIPsetConsInitial(scip, row.cons, row.initial));
         SCIP_CALL(SCIPsetConsSeparated(scip, row.cons, row.separate));
      }
   }
   for (auto *c : d->added)
      SCIP_CALL(SCIPreleaseCons(scip, &c));
   d->added.clear();
   d->disabledf.clear();
   SCIP_CALL(clearcontext(scip, d));
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLEXEC(exec)
{
   Data *d = data(presol);
   *result = SCIP_DIDNOTRUN;
   if (!d->enabled && d->capturerun < 0)
      return SCIP_OKAY;
   Scope clock(d);
   d->deadline = Clock::now() + std::chrono::milliseconds(100);
   if (d->capturerun == SCIPgetNRuns(scip))
      return SCIP_OKAY;
   if (d->capturerun >= 0)
   {
      SCIP_CALL(cleanup(scip, d));
      d->capturerun = SCIPgetNRuns(scip);
      return SCIP_OKAY;
   }
   d->capturerun = SCIPgetNRuns(scip);
   d->visits = 0;
   try
   {
      capture(scip, d);
   }
   catch (const Refusal &e)
   {
      SCIPinfoMessage(scip, nullptr, "[onoffhull-capture] refusal=%s\n", e.what());
   }
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXEC(eventexec)
{
   Data *d = reinterpret_cast<Data *>(SCIPeventhdlrGetData(eventhdlr));
   if (!d->enabled || !d->capturedfirst || SCIPgetDepth(scip) != 0 || d->rootrun == SCIPgetNRuns(scip))
      return SCIP_OKAY;
   Scope clock(d);
   d->rootrun = SCIPgetNRuns(scip);
   d->deadline = Clock::now() + std::chrono::milliseconds(100);
   d->visits = 0;
   SCIP_Bool rel = FALSE;
   SCIPgetBoolParam(scip, "constraints/linear/checkrelmaxabs", &rel);
   if (rel)
      return SCIP_OKAY;
   // NODEFOCUSED precedes INITLP, after final EXITPRE/INITSOL rewrites.
   try
   {
      std::multimap<std::string, std::string> finalhandlers;
      if (!d->blocks.empty())
         for (int i = 0; i < SCIPgetNConss(scip); ++i)
         {
            d->charge();
            SCIP_CONS *cons = SCIPgetConss(scip)[i];
            finalhandlers.emplace(SCIPconsGetName(cons), SCIPconshdlrGetName(SCIPconsGetHdlr(cons)));
         }
      for (size_t b = 0; b < d->blocks.size(); ++b)
         SCIP_CALL(publishH(scip, d, d->blocks[b], b, finalhandlers));
   }
   catch (const Refusal &e)
   {
      ++d->refusals[e.what()];
   }
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT(eventinit)
{
   SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, nullptr));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(eventexit)
{
   SCIP_CALL(SCIPdropEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, -1));
   return SCIP_OKAY;
}
static SCIP_DECL_SEPAEXECLP(sepaexec)
{
   Data *d = reinterpret_cast<Data *>(SCIPsepaGetData(sepa));
   *result = SCIP_DIDNOTRUN;
   if (!d->enabled || !d->capturedfirst || !librarysupported() || d->f.empty() || d->fseconds >= 0.5)
      return SCIP_OKAY;
   auto fstart = Clock::now();
   Scope clock(d);
   SCIP_Longint node = SCIPnodeGetNumber(SCIPgetCurrentNode(scip));
   if (d->node != node)
   {
      d->node = node;
      d->passes = 0;
   }
   if (d->passes >= (SCIPgetDepth(scip) == 0 ? 64 : 2))
      return SCIP_OKAY;
   d->deadline = Clock::now() + std::chrono::milliseconds(100);
   d->visits = 0;
   int submitted = 0;
   for (size_t examined = 0; examined < d->f.size(); ++examined)
   {
      FCand &c = d->f[d->cursor];
      d->cursor = (d->cursor + 1) % d->f.size();
      if (d->disabledf.count(c.cons))
         continue;
      struct RowOwner
      {
         SCIP *scip;
         SCIP_ROW *row = nullptr;
         ~RowOwner()
         {
            if (row)
               SCIPreleaseRow(scip, &row);
         }
      } owner{scip};
      try
      {
         Q slack;
         Poly p = plane(scip, d, c, nullptr, slack);
         Q rhs = exact(SCIPgetRhsNonlinear(c.cons)) + slack - coeff(p, {});
         p.erase(Mon{});
         d->charge(3 * p.size() + 1);
         Q largest = 1;
         for (auto &z : p)
            largest = std::max(largest, Q(abs(z.second)));
         int e;
         std::frexp(up(largest), &e);
         Q sq = Q(1) / (Z(1) << std::max(0, e));
         p = scale(p, sq);
         rhs *= sq;
         SCIP_Real ratio = 1e4;
         SCIP_CALL(SCIPgetRealParam(scip, "separating/maxcoefratio", &ratio));
         Q peak = 0;
         for (const auto &z : p)
            peak = std::max(peak, Q(abs(z.second)));
         Q threshold = peak / exact(std::min(ratio, 1e4));
         char name[80];
         std::snprintf(name, sizeof name, "%sF_%ld", d->prefix.c_str(), ++d->serial);
         SCIP_ROW *&row = owner.row;
         SCIP_CALL(SCIPcreateEmptyRowSepa(scip, &row, sepa, name, -SCIPinfinity(scip), up(rhs), FALSE, FALSE,
                                          TRUE));
         SCIP_CALL(SCIPcacheRowExtensions(scip, row));
         for (auto &z : p)
         {
            d->charge();
            if (z.first.size() != 1)
               throw Refusal("support-degree");
            if (abs(z.second) >= threshold)
               SCIP_CALL(SCIPaddVarToRow(scip, row, d->vars[z.first[0]], down(z.second)));
         }
         SCIP_CALL(SCIPflushRowExtensions(scip, row));
         // Certify the final stored column vector, including dropped coefficients.
         Poly actual;
         SCIP_COL **cols = SCIProwGetCols(row);
         double *vals = SCIProwGetVals(row);
         for (int j = 0; j < SCIProwGetNNonz(row); ++j)
         {
            d->charge();
            add(actual, variable(vid(d, SCIPcolGetVar(cols[j]))), exact(vals[j]));
         }
         add(actual, p, -1);
         rhs += magnitude(range(actual, d->box));
         rhs -= exact(SCIProwGetConstant(row));
         Q activity = abs(exact(SCIProwGetConstant(row)));
         for (int j = 0; j < SCIProwGetNNonz(row); ++j)
         {
            d->charge();
            activity += abs(exact(vals[j])) * magnitude(d->box.at(SCIPvarGetIndex(SCIPcolGetVar(cols[j]))));
         }
         rhs += Q(SCIProwGetNNonz(row) + 4) / (Z(1) << 50) * (activity + abs(rhs) + 1);
         SCIP_CALL(SCIPchgRowRhs(scip, row, up(rhs)));
         d->applicable = true;
         if (SCIPisCutEfficacious(scip, nullptr, row))
         {
            SCIP_Bool infeasible = FALSE;
            SCIP_CALL(SCIPaddRow(scip, row, FALSE, &infeasible));
            recordcontext(scip, d);
            d->acted = true;
            ++submitted;
            *result = infeasible ? SCIP_CUTOFF : SCIP_SEPARATED;
         }
         SCIP_CALL(SCIPreleaseRow(scip, &row));
         if (submitted >= 512 || *result == SCIP_CUTOFF)
            break;
      }
      catch (const Refusal &e)
      {
         ++d->refusals[e.what()];
         if (std::strcmp(e.what(), "work-limit"))
            d->disabledf.insert(c.cons);
      }
      if (d->visits > 250000 || Clock::now() > d->deadline)
         break;
   }
   d->fseconds += std::chrono::duration<double>(Clock::now() - fstart).count();
   if (submitted)
      ++d->passes;
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLINIT(init)
{
   Data *d = data(presol);
   d->seconds = 0;
   d->fseconds = 0;
   d->applicable = false;
   d->acted = false;
   d->refusals.clear();
   d->disabledf.clear();
   d->node = -1;
   d->cursor = 0;
   d->passes = 0;
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLEXIT(exit)
{
   Data *d = data(presol);
   SCIP_CALL(clearcontext(scip, d));
   if (d->enabled)
      SCIPinfoMessage(scip, nullptr, "[feature] name=onoffhull applicable=%d acted=%d seconds=%.9f\n",
                      d->applicable, d->acted, d->seconds);
   if (d->enabled)
      for (const auto &r : d->refusals)
         SCIPinfoMessage(scip, nullptr, "[onoffhull-refusal] reason=%s count=%d\n", r.first.c_str(),
                         r.second);
   for (auto *c : d->captured)
      SCIP_CALL(SCIPreleaseCons(scip, &c));
   d->captured.clear();
   for (auto *c : d->added)
      SCIP_CALL(SCIPreleaseCons(scip, &c));
   d->added.clear();
   d->vars.clear();
   d->rows.clear();
   d->blocks.clear();
   d->f.clear();
   d->links.clear();
   d->box.clear();
   d->capturedfirst = false;
   d->capturerun = -1;
   d->rootrun = -1;
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLFREE(freeplugin)
{
   delete data(presol);
   return SCIP_OKAY;
}
} // namespace
extern "C" SCIP_Bool SCIPonoffHullAllowsFeastol(SCIP *scip, SCIP_Real feastol)
{
   SCIP_PRESOL *p = SCIPfindPresol(scip, NAME);
   if (p == nullptr)
      return TRUE;
   Data *d = data(p);
   return !d->live || feastol <= d->certtol;
}
extern "C" SCIP_RETCODE SCIPincludePresolOnOffHull(SCIP *scip)
{
   auto *d = new Data;
   SCIP_PRESOL *p = nullptr;
   SCIP_SEPA *sep = nullptr;
   SCIP_EVENTHDLR *event = nullptr;
   SCIP_CALL(SCIPincludePresolBasic(scip, &p, NAME, "source-preserving on/off hull forms", 10000000, -1,
                                    SCIP_PRESOLTIMING_FAST, exec, reinterpret_cast<SCIP_PRESOLDATA *>(d)));
   SCIP_CALL(SCIPsetPresolFree(scip, p, freeplugin));
   SCIP_CALL(SCIPsetPresolInit(scip, p, init));
   SCIP_CALL(SCIPsetPresolExit(scip, p, exit));
   SCIP_CALL(SCIPincludeSepaBasic(scip, &sep, NAME, "verified whole-perspective supports", 100, 1, 1.0, FALSE,
                                  FALSE, sepaexec, nullptr, reinterpret_cast<SCIP_SEPADATA *>(d)));
   SCIP_CALL(SCIPincludeEventhdlrBasic(scip, &event, NAME, "publish on/off relaxation before initial root LP",
                                       eventexec, reinterpret_cast<SCIP_EVENTHDLRDATA *>(d)));
   SCIP_CALL(SCIPsetEventhdlrInit(scip, event, eventinit));
   SCIP_CALL(SCIPsetEventhdlrExit(scip, event, eventexit));
   SCIP_CALL(SCIPaddBoolParam(scip, "presolving/onoffhull/enabled",
                              "enable source-preserving on/off hull supports and linear compaction",
                              &d->enabled, FALSE, FALSE, nullptr, nullptr));
   return SCIP_OKAY;
}
