/* Copyright (c) 2026. Licensed under the Apache License, Version 2.0.
 * Source-preserving supports for written on/off perspectives. */
#include "scip/presol_onoffhull.h"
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
};
struct Data : Work
{
   SCIP_Bool enabled = FALSE;
   std::vector<SCIP_VAR *> vars;
   std::string prefix;
   std::vector<FCand> f;
   std::map<std::string, int> refusals;
   std::set<SCIP_CONS *> disabledf;
   std::vector<Interval> box;
   long serial = 0, node = -1;
   size_t capturework = 0, rootwork = 0, treework = 0;
   long rootcalls = 0, treecalls = 0, rootcuts = 0, treecuts = 0;
   size_t cursor = 0;
   int passes = 0, capturerun = -1;
   bool applicable = false, acted = false, capturedfirst = false;
   bool live = false;
   double certtol = 0;
   double seconds = 0;
   bool fixedcheckfactor = false;
};
struct Scope
{
   Data *d;
   Clock::time_point start;
   size_t *work;
   explicit Scope(Data *p, size_t *w) : d(p), start(Clock::now()), work(w)
   {
      d->visits = 0;
      d->exhausted = false;
      d->deadline = start + std::chrono::seconds(10); // emergency backstop, not admission
   }
   ~Scope()
   {
      *work += d->visits;
      d->seconds += std::chrono::duration<double>(Clock::now() - start).count();
   }
};
static Data *data(SCIP_PRESOL *p) { return reinterpret_cast<Data *>(SCIPpresolGetData(p)); }
static SCIP_RETCODE recordcontext(SCIP *scip, Data *d)
{
   // The original-space checker temporarily changes feastol. Refuse nonunit
   // check factors before producing cuts, and keep that setting while live.
   if (!SCIPparamIsFixed(SCIPgetParam(scip, "numerics/checkfeastolfac")))
   {
      SCIP_CALL(SCIPfixParam(scip, "numerics/checkfeastolfac"));
      d->fixedcheckfactor = true;
   }
   d->certtol = d->live ? std::min(d->certtol, SCIPfeastol(scip)) : SCIPfeastol(scip);
   d->live = true;
   return SCIP_OKAY;
}
static SCIP_RETCODE clearcontext(SCIP *scip, Data *d)
{
   if (d->fixedcheckfactor)
   {
      SCIP_CALL(SCIPunfixParam(scip, "numerics/checkfeastolfac"));
      d->fixedcheckfactor = false;
   }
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
         add(p, affine(scip, d, SCIPexprGetChildren(e)[j], depth + 1), exact(SCIPgetCoefsExprSum(e)[j]), d);
      return p;
   }
   if (SCIPisExprProduct(scip, e))
   {
      Poly p = constant(exact(SCIPgetCoefExprProduct(e)));
      for (int j = 0; j < SCIPexprGetNChildren(e); ++j)
      {
         p = mul(p, affine(scip, d, SCIPexprGetChildren(e)[j], depth + 1), d);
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
      r = {logarithm(a.lo, d).lo, logarithm(a.hi, d).hi};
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
   double rhs = SCIPgetRhsNonlinear(c.cons);
   if (!std::isfinite(rhs) || SCIPisInfinity(scip, rhs) ||
       !SCIPisInfinity(scip, -SCIPgetLhsNonlinear(c.cons)))
      throw Refusal("current-row-side");
   int y = -1;
   Q a, b;
   SCIP_EXPR *expr = SCIPgetExprNonlinear(c.cons);
   if (!findscale(scip, d, expr, y, a, b))
      throw Refusal("current-scale");
   Algebra alg(y, a, b, d);
   Form f = collect(scip, d, expr, alg);
   buildbox(scip, d);
   for (auto &z : f.r.num)
      for (int i : z.first)
         if (!activevar(d->vars[i]))
            throw Refusal("aggregation");
   auto tbox = range(alg.t, d->box, d);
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
      auto qr = divide(rest.num, y, a, b, d);
      p = qr.first;
      rest.num = qr.second;
      for (auto it = rest.num.begin(); it != rest.num.end();)
      {
         if (it->first.size() == 2 && it->first[0] == it->first[1] && it->first[0] != y && it->second > 0)
         {
            int i = it->first[0];
            Q q = it->second, w = exact(SCIPgetSolVal(scip, sol, d->vars[i]) / t);
            add(out, variable(i), 2 * q * w, d);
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
         add(out, {{it->first, it->second}}, 1, d);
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
      add(n, alg.t, -aa, d);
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
      add(residue, alg.t, cc, d);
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
      add(out, variable(i), slope, d);
      h += -cc * logarithm(u, d).hi - slope * w;
      nonlinear = true;
   }
   if (!nonlinear)
      throw Refusal("no-perspective-curvature");
   add(out, alg.t, h, d);
   Q err = 0;
   exprange(scip, d, expr, err);
   slack = exact(SCIPfeastol(scip)) + err;
   // This support is for the final stored expression, so no original-expression
   // tolerance or final original-check warning is used as an acceptance premise.
   return out;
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
   SCIP_CONS **cs = SCIPgetConss(scip);
   int nc = SCIPgetNConss(scip);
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
      if (!SCIPconsIsChecked(cs[c]) || SCIPconsIsModifiable(cs[c]) ||
          strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cs[c])), "nonlinear") ||
          SCIPisInfinity(scip, SCIPgetRhsNonlinear(cs[c])) ||
          !SCIPisInfinity(scip, -SCIPgetLhsNonlinear(cs[c])))
         continue;
      int y = -1;
      Q a, b;
      try
      {
         if (findscale(scip, d, SCIPgetExprNonlinear(cs[c]), y, a, b))
         {
            d->f.push_back({cs[c]});
            SCIPcaptureCons(scip, cs[c]);
         }
      }
      catch (const Refusal &)
      {
      }
   }
   d->capturedfirst = true;
   SCIPinfoMessage(scip, nullptr, "[onoffhull-capture] perspective-rows=%zu\n", d->f.size());
}
static SCIP_RETCODE cleanup(SCIP *scip, Data *d)
{
   // This is called only from first restarted PRESOLVING, never EXITPRESOLVE.
   for (int i = SCIPgetNConss(scip) - 1; i >= 0; --i)
   {
      SCIP_CONS **cs = SCIPgetConss(scip);
      if (!d->prefix.empty() && !strncmp(SCIPconsGetName(cs[i]), d->prefix.c_str(), d->prefix.size()))
         SCIP_CALL(SCIPdelCons(scip, cs[i]));
   }
   d->disabledf.clear();
   d->node = -1;
   d->passes = 0;
   SCIP_CALL(clearcontext(scip, d));
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLEXEC(exec) try
{
   Data *d = data(presol);
   *result = SCIP_DIDNOTRUN;
   if (!d->enabled && d->capturerun < 0)
      return SCIP_OKAY;
   if (d->capturerun == SCIPgetNRuns(scip))
      return SCIP_OKAY;
   if (d->capturerun >= 0)
   {
      SCIP_CALL(cleanup(scip, d));
      d->capturerun = SCIPgetNRuns(scip);
      return SCIP_OKAY;
   }
   d->capturerun = SCIPgetNRuns(scip);
   SCIP_Real checkfactor;
   SCIP_CALL(SCIPgetRealParam(scip, "numerics/checkfeastolfac", &checkfactor));
   if (checkfactor != 1.0)
   {
      SCIPinfoMessage(scip, nullptr, "[onoffhull-capture] refusal=check-feasibility-factor\n");
      return SCIP_OKAY;
   }
   Scope clock(d, &d->capturework);
   try
   {
      capture(scip, d);
   }
   catch (const std::exception &e)
   {
      SCIPinfoMessage(scip, nullptr, "[onoffhull-capture] refusal=%s\n", e.what());
   }
   catch (...)
   {
      SCIPinfoMessage(scip, nullptr, "[onoffhull-capture] refusal=unknown-exception\n");
   }
   return SCIP_OKAY;
}
catch (...)
{
   SCIPinfoMessage(scip, nullptr, "[onoffhull-capture] refusal=exception\n");
   return SCIP_OKAY;
}
static SCIP_DECL_SEPAEXECLP(sepaexec) try
{
   Data *d = reinterpret_cast<Data *>(SCIPsepaGetData(sepa));
   *result = SCIP_DIDNOTRUN;
   if (!d->enabled || !d->capturedfirst || !librarysupported() || d->f.empty())
      return SCIP_OKAY;
   SCIP_Real checkfactor;
   SCIP_CALL(SCIPgetRealParam(scip, "numerics/checkfeastolfac", &checkfactor));
   if (checkfactor != 1.0)
      return SCIP_OKAY;
   SCIP_Longint node = SCIPnodeGetNumber(SCIPgetCurrentNode(scip));
   if (d->node != node)
   {
      d->node = node;
      d->passes = 0;
   }
   if (d->passes >= (SCIPgetDepth(scip) == 0 ? 64 : 2))
      return SCIP_OKAY;
   ++d->passes;
   bool root = SCIPgetDepth(scip) == 0;
   ++(root ? d->rootcalls : d->treecalls);
   Scope clock(d, root ? &d->rootwork : &d->treework);
   int submitted = 0;
   for (size_t examined = 0; examined < d->f.size(); ++examined)
   {
      d->charge(); // include disabled-candidate scans in the same callback quota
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
         p = scale(p, sq, d);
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
            add(actual, variable(vid(d, SCIPcolGetVar(cols[j]))), exact(vals[j]), d);
         }
         add(actual, p, -1, d);
         rhs += magnitude(range(actual, d->box, d));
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
            SCIP_CALL(recordcontext(scip, d));
            SCIP_CALL(SCIPaddRow(scip, row, FALSE, &infeasible));
            ++(root ? d->rootcuts : d->treecuts);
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
         if (std::strcmp(e.what(), "work-limit") && std::strcmp(e.what(), "wall-backstop"))
            d->disabledf.insert(c.cons);
      }
      catch (const std::exception &e)
      {
         SCIPinfoMessage(scip, nullptr, "[onoffhull-refusal] exception=%s\n", e.what());
         break;
      }
      catch (...)
      {
         SCIPinfoMessage(scip, nullptr, "[onoffhull-refusal] exception=unknown\n");
         break;
      }
      if (d->exhausted || d->visits >= d->limit || Clock::now() > d->deadline)
         break;
   }
   return SCIP_OKAY;
}
catch (...)
{
   SCIPinfoMessage(scip, nullptr, "[onoffhull-refusal] exception=callback\n");
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLINIT(init)
{
   Data *d = data(presol);
   d->seconds = 0;
   d->capturework = d->rootwork = d->treework = 0;
   d->rootcalls = d->treecalls = d->rootcuts = d->treecuts = 0;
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
      SCIPinfoMessage(scip, nullptr, "[onoffhull-work] capture=%zu root=%zu tree=%zu root-calls=%ld tree-calls=%ld root-cuts=%ld tree-cuts=%ld\n",
                      d->capturework, d->rootwork, d->treework, d->rootcalls, d->treecalls,
                      d->rootcuts, d->treecuts);
   if (d->enabled)
      for (const auto &r : d->refusals)
         SCIPinfoMessage(scip, nullptr, "[onoffhull-refusal] reason=%s count=%d\n", r.first.c_str(),
                         r.second);
   for (auto &c : d->f)
      SCIP_CALL(SCIPreleaseCons(scip, &c.cons));
   d->vars.clear();
   d->f.clear();
   d->box.clear();
   d->capturedfirst = false;
   d->capturerun = -1;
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
   SCIP_CALL(SCIPincludePresolBasic(scip, &p, NAME, "capture written on/off perspectives", 10000000, -1,
                                    SCIP_PRESOLTIMING_FAST, exec, reinterpret_cast<SCIP_PRESOLDATA *>(d)));
   SCIP_CALL(SCIPsetPresolFree(scip, p, freeplugin));
   SCIP_CALL(SCIPsetPresolInit(scip, p, init));
   SCIP_CALL(SCIPsetPresolExit(scip, p, exit));
   SCIP_CALL(SCIPincludeSepaBasic(scip, &sep, NAME, "verified whole-perspective supports", 100, 1, 1.0, FALSE,
                                  FALSE, sepaexec, nullptr, reinterpret_cast<SCIP_SEPADATA *>(d)));
   SCIP_CALL(SCIPaddBoolParam(scip, "presolving/onoffhull/enabled",
                              "enable verified supports for written on/off perspectives",
                              &d->enabled, FALSE, FALSE, nullptr, nullptr));
   return SCIP_OKAY;
}
