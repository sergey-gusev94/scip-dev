/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#include "scip/presol_logspace.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_exp.h"
#include "scip/expr_pow.h"
#include "scip/expr_product.h"
#include "scip/expr_sum.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "scip/scipdefplugins.h"
#include "scip/solution_adoption.h"
#include "lowdim/interval.hpp"
#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <cfenv>
#include <cfloat>
#include <climits>
#include <cmath>
#include <cstdio>
#include <limits>
#if defined(__GLIBC__) && defined(__x86_64__)
#include <dlfcn.h>
#include <gnu/libc-version.h>
#include <xmmintrin.h>
#endif
#include <cstring>
#include <map>
#include <new>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using Q = boost::multiprecision::cpp_rational;
using Key = std::map<int, Q>;
using Poly = std::map<Key, Q>;
struct Refuse {};
struct LSRow {
  Poly p;
  bool equality;
  bool linear;
  double side;
};
struct LSCode {
  int target;
  std::vector<int> bits;
  std::vector<Q> weights;
  Q offset;
  std::vector<std::pair<Q, int>> values;
  double radius;
};
namespace {
// The data type has a name of its own: a second C++ definition of
// SCIP_PresolData in the program would break the one-definition rule.
struct LogspaceData {
  SCIP_Bool enabled = TRUE;
  bool done = false;
  double feastol = 0.0;
  SCIP_Bool allowrelmaxabs = FALSE;
  std::vector<SCIP_VAR *> physical, logs, owned;
  struct Table {
    std::vector<SCIP_VAR *> weights;
    std::vector<SCIP_VAR *> bits;
    std::vector<int> masks;
    std::vector<int> sourcebits;
    int target;
  };
  std::vector<Table> tables;
};
LogspaceData *logspaceData(SCIP_PRESOL *presol) {
  return reinterpret_cast<LogspaceData *>(SCIPpresolGetData(presol));
}
struct Plan {
  SCIP *scip;
  int work = 0, visits = 0;
  double tol;
  SCIP_Bool relmaxabs = FALSE;
  std::vector<SCIP_VAR *> vars;
  std::map<SCIP_VAR *, int> index;
  std::vector<double> low, high, ulo, uhi;
  std::vector<LSRow> rows;
  std::vector<Poly> intermediates;
  Q epsilon;
  std::set<int> logged, rawcurved;
  std::vector<LSCode> codes;
  bool monotone = true;
  explicit Plan(SCIP *s) : scip(s), tol(SCIPfeastol(s)) {}
  void tick(int n = 1) {
    work += n;
    if (work > 2000000 || SCIPisStopped(scip))
      throw Refuse();
  }
  Q guard(Q v) {
    tick();
    auto n = numerator(v);
    if (n < 0)
      n = -n;
    if ((n != 0 && boost::multiprecision::msb(n) > 4095) ||
        boost::multiprecision::msb(denominator(v)) > 4095)
      throw Refuse();
    return v;
  }
  void add(Poly &p, const Key &k, const Q &c) {
    tick(1 + int(k.size()));
    if (p.count(k) && p[k] * c < 0)
      throw Refuse();
    p[k] = guard(p[k] + c);
    if (p[k] == 0)
      p.erase(k);
    if (p.size() > 512)
      throw Refuse();
  }
  Poly plus(Poly a, const Poly &b, Q scale = 1) {
    Poly weighted;
    for (auto &t : b) {
      Q value = guard(t.second * scale);
      add(weighted, t.first, value);
      add(a, t.first, value);
    }
    // A sum's scalar weighting is a source multiplication too. Its underflow
    // can otherwise be amplified by another stored scale higher in the tree.
    intermediates.push_back(std::move(weighted));
    return a;
  }
  Poly times(const Poly &a, const Poly &b) {
    if (a.size() != 1 || b.size() != 1)
      throw Refuse();
    Poly out;
    for (auto &t : a)
      for (auto &u : b) {
        tick(int(t.first.size() + u.first.size()));
        Key k = t.first;
        for (auto &e : u.first) {
          if ((k[e.first] > 0 && e.second < 0) ||
              (k[e.first] < 0 && e.second > 0))
            rawcurved.insert(e.first);
          k[e.first] = guard(k[e.first] + e.second);
          if (k[e.first] == 0)
            k.erase(e.first);
        }
        add(out, k, guard(t.second * u.second));
      }
    intermediates.push_back(out);
    return out;
  }
  Poly parse(SCIP_EXPR *e, int depth = 0) {
    tick();
    if (++visits > 200000 || depth > 64)
      throw Refuse();
    if (SCIPisExprValue(scip, e))
      return {{Key{}, Q(SCIPgetValueExprValue(e))}};
    if (SCIPisExprVar(scip, e)) {
      auto it = index.find(SCIPgetVarExprVar(e));
      if (it == index.end())
        throw Refuse();
      return {{Key{{it->second, Q(1)}}, Q(1)}};
    }
    int n = SCIPexprGetNChildren(e);
    auto ch = SCIPexprGetChildren(e);
    if (SCIPisExprSum(scip, e)) {
      Poly p;
      add(p, {}, Q(SCIPgetConstantExprSum(e)));
      for (int j = 0; j < n; ++j)
        p = plus(p, parse(ch[j], depth + 1), Q(SCIPgetCoefsExprSum(e)[j]));
      return p;
    }
    if (SCIPisExprProduct(scip, e)) {
      Poly p{{Key{}, Q(SCIPgetCoefExprProduct(e))}};
      for (int j = 0; j < n; ++j)
        p = times(p, parse(ch[j], depth + 1));
      return p;
    }
    if (SCIPisExprPower(scip, e)) {
      if (!SCIPisExprVar(scip, ch[0]) && !SCIPisExprValue(scip, ch[0]))
        throw Refuse();
      Poly a = parse(ch[0], depth + 1);
      Q power(SCIPgetExponentExprPow(e));
      if (a.size() != 1)
        throw Refuse();
      auto term = *a.begin();
      Q c = term.second;
      if (c != 1) {
        if (denominator(power) != 1 || power < -8 || power > 8 || c == 0)
          throw Refuse();
        int k = power.convert_to<int>();
        Q base = c;
        c = 1;
        for (int j = 0; j < std::abs(k); ++j)
          c = guard(c * base);
        if (k < 0)
          c = guard(1 / c);
      }
      Key key;
      for (auto &v : term.first) {
        Q exponent = guard(v.second * power);
        if (exponent != 0)
          key[v.first] = exponent;
      }
      Poly result{{key, c}};
      intermediates.push_back(result);
      return result;
    }
    throw Refuse();
  }
};
bool nonlinear(const Key &k) {
  return k.size() > 1 || (k.size() == 1 && k.begin()->second != 1);
}
double down(const Q &v) {
  double a = v.convert_to<double>();
  if (!std::isfinite(a))
    throw Refuse();
  if (Q(a) > v)
    a = std::nextafter(a, -INFINITY);
  return a;
}
double up(const Q &v) {
  double a = v.convert_to<double>();
  if (!std::isfinite(a))
    throw Refuse();
  if (Q(a) < v)
    a = std::nextafter(a, INFINITY);
  return a;
}
// exp and log come from the series of lowdim/interval.hpp, whose explicit
// tails make them enclosures without any premise on libm accuracy. They need
// IEEE binary64 with nearest rounding and gradual underflow (checkPlatform).
template <class F> lowdim::I certified(F f) {
  try {
    lowdim::I v = f();
    if (!v.finite())
      throw Refuse();
    return v;
  } catch (const lowdim::Refused &) {
    throw Refuse();
  } catch (const lowdim::Interrupted &) {
    throw Refuse();
  }
}
// Premises: (1) IEEE binary64 with nearest rounding and gradual underflow, in
// both the x87/C environment and the SSE control register (MXCSR rounding,
// FTZ and DAZ bits), which the series enclosures need; (2) SCIP evaluates the
// source's powers (integer and fractional exponents) with libm pow, and the
// source allowance assumes that within four ulps: the stock pow of x86-64
// glibc 2.34--2.39, which documents a worst-case error of 0.54 ulp
// (sysdeps/ieee754/dbl-64/e_pow.c), the same named premise as trim-loss-cells
// and neighborhood-tours. The resolved pow must come from glibc's libm, so an
// interposed pow refuses. Elsewhere refuse.
void checkPlatform() {
#if defined(__GLIBC__) && defined(__x86_64__) && !defined(__FAST_MATH__)
  unsigned major = 0, minor = 0;
  if (std::sscanf(gnu_get_libc_version(), "%u.%u", &major, &minor) != 2 || major != 2 || minor < 34 ||
      minor > 39)
    throw Refuse();
  if (!std::numeric_limits<double>::is_iec559 || std::numeric_limits<double>::digits != 53 ||
      FLT_EVAL_METHOD != 0 || std::fegetround() != FE_TONEAREST || (_mm_getcsr() & 0xE040) != 0)
    throw Refuse();
  volatile double tiny = std::numeric_limits<double>::denorm_min();
  if (tiny * 2 == 0 || tiny / tiny != 1)
    throw Refuse();
  double (*volatile nativepow)(double, double) = ::pow;
  Dl_info info;
  const char *file = nullptr;
  if (dladdr(reinterpret_cast<void *>(nativepow), &info) == 0 || (file = info.dli_fname) == nullptr)
    throw Refuse();
  const char *base = std::strrchr(file, '/');
  if (std::strcmp(base ? base + 1 : file, "libm.so.6") != 0)
    throw Refuse();
#else
  throw Refuse();
#endif
}
std::pair<double, double> logq(SCIP *, const Q &q) {
  if (q <= 0)
    throw Refuse();
  double lo = down(q), hi = up(q);
  if (!(lo > 0))
    throw Refuse();
  lowdim::I a = certified([&] { return lowdim::log_point(lo); });
  lowdim::I b = certified([&] { return lowdim::log_point(hi); });
  return {a.l, b.h};
}
double expdown(SCIP *, double x) {
  double v = certified([&] { return lowdim::exp_point(x); }).l;
  if (!(v > 0))
    throw Refuse();
  return v;
}
double expup(double x) {
  return certified([&] { return lowdim::exp_point(x); }).h;
}
Q boxlog(Plan &p, const Key &k, Q c) {
  Q v(logq(p.scip, c).first);
  for (auto &t : k) {
    double b = t.second > 0 ? p.low[t.first] : p.high[t.first];
    if (!std::isfinite(b))
      throw Refuse();
    auto a = logq(p.scip, Q(b));
    v += t.second * Q(t.second > 0 ? a.first : a.second);
  }
  return v;
}
double minimum(Plan &p, const Key &k, Q c) {
  try {
    return expdown(p.scip, down(boxlog(p, k, c)));
  } catch (Refuse &) {
    return 0;
  }
}
void read(Plan &p) {
  if (SCIPgetObjsense(p.scip) != SCIP_OBJSENSE_MINIMIZE)
    throw Refuse();
  int nv = SCIPgetNOrigVars(p.scip), nr = SCIPgetNOrigConss(p.scip);
  if (nv > 4096 || nr > 8192 || nv == 0)
    throw Refuse();
  p.vars.assign(SCIPgetOrigVars(p.scip), SCIPgetOrigVars(p.scip) + nv);
  p.low.resize(nv);
  p.high.resize(nv);
  p.ulo.resize(nv);
  p.uhi.resize(nv);
  Q tau(p.tol);
  if (tau <= 0 || tau >= Q(1) / 100)
    throw Refuse();
  for (int j = 0; j < nv; ++j) {
    p.index[p.vars[j]] = j;
    double a = SCIPvarGetLbOriginal(p.vars[j]),
           b = SCIPvarGetUbOriginal(p.vars[j]);
    p.low[j] =
        SCIPisInfinity(p.scip, -a)
            ? -INFINITY
            : down(Q(a) - tau * std::max(Q(1), Q(std::abs(a))) / (1 - tau));
    p.high[j] =
        SCIPisInfinity(p.scip, b)
            ? INFINITY
            : up(Q(b) + tau * std::max(Q(1), Q(std::abs(b))) / (1 - tau));
  }
  for (int r = 0; r < nr; ++r) {
    auto cons = SCIPgetOrigConss(p.scip)[r];
    if (!SCIPconsIsChecked(cons) || SCIPconsIsModifiable(cons))
      throw Refuse();
    std::string kind = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
    Poly poly;
    double lo, hi;
    bool linear = kind == "linear";
    if (linear) {
      int n = SCIPgetNVarsLinear(p.scip, cons);
      auto vv = SCIPgetVarsLinear(p.scip, cons);
      auto cc = SCIPgetValsLinear(p.scip, cons);
      for (int j = 0; j < n; ++j) {
        auto it = p.index.find(vv[j]);
        if (it == p.index.end())
          throw Refuse();
        // The source checker sums stored entries, including duplicate columns.
        // Do not replace that evaluation by an exact collected coefficient.
        if (poly.count(Key{{it->second, 1}}))
          throw Refuse();
        p.add(poly, {{it->second, 1}}, Q(cc[j]));
      }
      lo = SCIPgetLhsLinear(p.scip, cons);
      hi = SCIPgetRhsLinear(p.scip, cons);
    } else if (kind == "nonlinear") {
      poly = p.parse(SCIPgetExprNonlinear(cons));
      lo = SCIPgetLhsNonlinear(cons);
      hi = SCIPgetRhsNonlinear(cons);
    } else
      throw Refuse();
    if (lo == hi && !SCIPisInfinity(p.scip, std::abs(lo))) {
      p.add(poly, {}, -Q(lo));
      p.rows.push_back({poly, true, linear, lo});
    } else {
      if (!SCIPisInfinity(p.scip, hi)) {
        Poly q = poly;
        p.add(q, {}, -Q(hi));
        p.rows.push_back({q, false, linear, hi});
      }
      if (!SCIPisInfinity(p.scip, -lo)) {
        Poly q;
        for (auto &t : poly)
          p.add(q, t.first, -t.second);
        p.add(q, {}, Q(lo));
        p.rows.push_back({q, false, linear, -lo});
      }
    }
  }
  for (auto &r : p.rows)
    for (auto &t : r.p)
      if (nonlinear(t.first))
        for (auto &e : t.first)
          p.logged.insert(e.first);
  // Normalization must not erase a source domain or its underflow checks.
  // Opposing powers can cancel even when their original evaluation loses
  // information before a later scale recovers a finite value.
  p.logged.insert(p.rawcurved.begin(), p.rawcurved.end());
  for (auto &poly : p.intermediates)
    for (auto &t : poly) {
      p.tick(1 + int(t.first.size()));
      if (nonlinear(t.first))
        for (auto &e : t.first)
          p.logged.insert(e.first);
    }
  if (p.logged.empty())
    throw Refuse();
  // Bounded accepted-set propagation of two-term zero-side affine implications.
  for (int pass = 0; pass < 8; ++pass)
    for (auto &r : p.rows)
      if (r.linear && r.p.size() == 2 && !r.p.count(Key{})) {
        std::vector<Poly> dirs{r.p};
        if (r.equality) {
          Poly q;
          for (auto &t : r.p)
            q[t.first] = -t.second;
          dirs.push_back(q);
        }
        for (auto &q : dirs) {
          auto a = q.begin(), b = std::next(a);
          if (a->second < 0)
            std::swap(a, b);
          if (a->second <= 0 || b->second >= 0 || nonlinear(a->first) ||
              nonlinear(b->first))
            continue;
          int i = a->first.begin()->first, j = b->first.begin()->first;
          if (p.low[i] <= 0)
            continue;
          Q eps = Q(64) * DBL_EPSILON + (p.relmaxabs ? Q(p.tol) : Q(0));
          Q val = ((1 - eps) * a->second * Q(p.low[i]) - Q(p.tol)) /
                  ((1 + eps) * (-b->second));
          p.low[j] = std::max(p.low[j], down(val));
        }
      }
  std::vector<int> occ(nv);
  for (auto &r : p.rows)
    for (auto &t : r.p)
      for (auto &e : t.first)
        ++occ[e.first];
  for (auto &r : p.rows)
    if (r.equality && r.linear) {
      std::vector<int> target, bits;
      bool ok = true;
      for (auto &t : r.p)
        if (!t.first.empty()) {
          if (nonlinear(t.first)) {
            ok = false;
            break;
          }
          int j = t.first.begin()->first;
          if (p.logged.count(j))
            target.push_back(j);
          else if (SCIPvarGetType(p.vars[j]) == SCIP_VARTYPE_BINARY &&
                   occ[j] == 1 && SCIPvarGetObj(p.vars[j]) == 0)
            bits.push_back(j);
          else
            ok = false;
        }
      if (!ok || target.size() != 1 || bits.empty() || bits.size() > 12)
        continue;
      int j = target[0];
      Q cj = r.p.at(Key{{j, 1}});
      LSCode code;
      code.target = j;
      code.bits = bits;
      code.offset = -r.p[{}] / cj;
      Q sum = 0;
      for (int bit : bits) {
        Q a = -r.p.at(Key{{bit, 1}}) / cj;
        code.weights.push_back(a);
        sum += abs(a);
      }
      // Decoder acceptance includes coefficient-weighted evaluation error.
      // Solve its unknown |count| contribution before building log tubes.
      Q beta = Q(128) * DBL_EPSILON + (p.relmaxabs ? Q(p.tol) : Q(0));
      Q scale = abs(code.offset) + (1 + Q(p.tol)) * sum;
      Q T = Q(p.tol) / (1 - Q(p.tol)) *
            std::max(Q(1), Q(abs(code.offset * cj))) / abs(cj);
      Q radius = (T + 2 * beta * scale) / (1 - beta) + Q(p.tol) * sum;
      code.radius = up(radius);
      for (int mask = 0; mask < (1 << bits.size()); ++mask) {
        p.tick(int(bits.size()));
        Q value = code.offset;
        for (unsigned h = 0; h < bits.size(); ++h)
          if (mask & (1 << h))
            value += code.weights[h];
        if (value + Q(code.radius) < Q(p.low[j]) ||
            (std::isfinite(p.high[j]) && value - Q(code.radius) > Q(p.high[j])))
          continue;
        if (value - Q(code.radius) <= 0)
          throw Refuse();
        code.values.push_back({value, mask});
      }
      if (code.values.empty() || code.values.size() > 256)
        throw Refuse();
      p.codes.push_back(code);
    }
  // Close affine ratio rows under positive coordinates; no name-based matching.
  for (int pass = 0; pass < nv; ++pass) {
    p.tick(nv);
    bool changed = false;
    for (auto &r : p.rows) {
      bool touches = false;
      int negative = 0;
      for (auto &t : r.p) {
        negative += t.second < 0;
        for (auto &e : t.first)
          touches |= p.logged.count(e.first) != 0;
      }
      if (!touches || negative != 1 || (r.equality && r.p.size() != 2))
        continue;
      bool outside = false, positiveinside = true;
      for (auto &t : r.p)
        if (!t.first.empty()) {
          bool inside = true;
          for (auto &e : t.first)
            inside &= p.logged.count(e.first) != 0;
          if (!inside)
            outside = true;
          else if (t.second < 0)
            positiveinside = false;
        }
      if (outside && !positiveinside)
        for (auto &t : r.p)
          for (auto &e : t.first)
            if (p.low[e.first] > 0 && !p.logged.count(e.first)) {
              p.logged.insert(e.first);
              changed = true;
            }
    }
    if (!changed)
      break;
  }
  int entries = 0;
  for (auto &c : p.codes)
    entries += c.values.size();
  for (int j : p.logged) {
    if (p.low[j] <= 0)
      throw Refuse();
    p.ulo[j] = logq(p.scip, Q(p.low[j])).first;
    p.uhi[j] =
        std::isfinite(p.high[j]) ? logq(p.scip, Q(p.high[j])).second : INFINITY;
  }
  // Require a genuine multivariate term; leave ordinary separable models alone.
  bool useful = false;
  for (auto &r : p.rows)
    for (auto &t : r.p)
      useful |= t.first.size() > 1;
  if (!useful)
    throw Refuse();
  // Determine whether integer log tables are needed (monotone replacement
  // signs).
  for (auto &r : p.rows) {
    bool decoder = false;
    for (auto &c : p.codes)
      if (r.equality && r.linear && r.p.count(Key{{c.target, 1}}))
        decoder = true;
    if (decoder)
      continue;
    Key diff;
    int npos = 0, nneg = 0;
    for (auto &t : r.p) {
      bool in = true;
      for (auto &e : t.first)
        in &= p.logged.count(e.first) != 0;
      if (!in)
        continue;
      if (t.second > 0)
        ++npos;
      else
        ++nneg;
      for (auto &e : t.first)
        diff[e.first] += (t.second > 0 ? 1 : -1) * e.second;
    }
    if (npos == 1 && nneg == 1) {
      for (auto &e : diff)
        if (e.second > 0 || (r.equality && e.second != 0))
          p.monotone = false;
    } else {
      for (auto &t : r.p)
        if (t.second > 0 && nonlinear(t.first))
          for (auto &e : t.first)
            if (e.second > 0)
              p.monotone = false;
    }
  }
  if (!p.codes.empty())
    p.monotone = false;
  if (!p.monotone)
    for (int j : p.logged)
      if (SCIPvarGetType(p.vars[j]) == SCIP_VARTYPE_INTEGER) {
        if (!std::isfinite(p.high[j]) || p.high[j] > INT_MAX - 1 ||
            p.high[j] - p.low[j] > 255)
          throw Refuse();
        entries += int(std::floor(p.high[j] + p.tol) -
                       std::ceil(p.low[j] - p.tol) + 1);
      }
  if (entries > 4096)
    throw Refuse();
  p.epsilon = Q(p.visits + 8 * nv + 8 * nr + 1) * Q(std::ldexp(1.0, -40));
  if (p.epsilon > Q(1) / 1000)
    throw Refuse();
  for (auto &poly : p.intermediates)
    for (auto &term : poly) {
      p.tick(1 + int(term.first.size()));
      bool in = true;
      for (auto &e : term.first)
        in &= p.logged.count(e.first) != 0;
      if (!in || term.second == 0)
        continue;
      Q lower(logq(p.scip, abs(term.second)).first);
      for (auto &e : term.first) {
        if (p.low[e.first] <= 0)
          throw Refuse();
        Q lb;
        if (e.second > 0)
          lb = Q(logq(p.scip, Q(p.low[e.first])).first);
        else if (std::isfinite(p.high[e.first]))
          lb = Q(logq(p.scip, Q(p.high[e.first])).second);
        else
          lb = Q(1024) * Q(logq(p.scip, Q(2)).second);
        lower += e.second * lb;
      }
      if (lower < -714)
        throw Refuse();
    }

  for (auto &c : p.codes)
    for (auto &v : c.values) {
      logq(p.scip, v.first - Q(c.radius));
      logq(p.scip, v.first + Q(c.radius));
    }
  if (!p.monotone)
    for (int j : p.logged)
      if (SCIPvarGetType(p.vars[j]) == SCIP_VARTYPE_INTEGER) {
        int l = int(std::ceil(p.low[j] - p.tol)),
            h = int(std::floor(p.high[j] + p.tol));
        if (l <= 0 || h < l)
          throw Refuse();
        logq(p.scip, Q(l) - Q(p.tol));
        logq(p.scip, Q(h) + Q(p.tol));
      }
}
struct Affine {
  std::map<int, double> coef;
  double constant;
};
Affine affine(Plan &p, const Key &k, Q c, bool lower) {
  auto lc = logq(p.scip, c);
  Q constant(lower ? lc.first : lc.second), err = 0;
  Affine a;
  Q gamma = Q(32 + 4 * k.size()) * DBL_EPSILON;
  for (auto &e : k) {
    double v = e.second.convert_to<double>();
    if (!std::isfinite(v) || SCIPisInfinity(p.scip, std::abs(v)))
      throw Refuse();
    Q width = std::max(Q(1), Q(abs(Q(p.ulo[e.first]))));
    width = std::max(width, std::isfinite(p.uhi[e.first])
                                ? Q(abs(Q(p.uhi[e.first])))
                                : Q(745));
    err += gamma * abs(Q(v)) * width;
    Q error = abs(Q(v) - e.second);
    if (error != 0) {
      if (!std::isfinite(p.ulo[e.first]) || !std::isfinite(p.uhi[e.first]))
        throw Refuse();
      err += error * std::max(abs(Q(p.ulo[e.first])), abs(Q(p.uhi[e.first])));
    }
    a.coef[e.first] = v;
  }
  a.constant = lower ? down(constant - err) : up(constant + err);
  return a;
}
struct RowPlan {
  std::vector<Affine> terms;
  std::map<int, double> physical;
  double rhs;
  bool exponential;
};
std::pair<Q, Q> sourceAllowance(Plan &p, const LSRow &row) {
  Q beta = p.epsilon, allowance = Q(p.tol);
  if (row.linear) {
    if (p.relmaxabs)
      beta += Q(p.tol);
    allowance = Q(p.tol) / (1 - Q(p.tol)) *
                std::max(Q(1), Q(abs(Q(row.side))));
  }
  return {beta, allowance};
}
std::vector<RowPlan> prepare(Plan &p) {
  std::vector<RowPlan> out;
  for (auto &row : p.rows) {
    bool decoder = false;
    for (auto &c : p.codes)
      if (row.equality && row.linear && row.p.count(Key{{c.target, 1}}))
        decoder = true;
    if (decoder)
      continue;
    std::vector<Poly> dirs{row.p};
    if (row.equality) {
      Poly q;
      for (auto &t : row.p)
        q[t.first] = -t.second;
      dirs.push_back(q);
    }
    for (auto &q : dirs) {
      std::vector<std::pair<Key, Q>> pos, neg;
      std::map<int, double> physical;
      for (auto &t : q) {
        bool in = true;
        for (auto &e : t.first)
          in &= p.logged.count(e.first) != 0;
        if (!in) {
          if (nonlinear(t.first))
            throw Refuse();
          physical[t.first.begin()->first] = t.second.convert_to<double>();
          if (!std::isfinite(physical[t.first.begin()->first]) ||
              Q(physical[t.first.begin()->first]) != t.second)
            throw Refuse();
        } else {
          if (t.second > 0)
            pos.push_back(t);
          else
            neg.push_back({t.first, -t.second});
        }
      }
      if (pos.empty() && neg.empty())
        continue;
      // Positive exponentials plus physical affine terms (the real objective
      // carrier).
      if (neg.empty() && !physical.empty()) {
        RowPlan rp;
        rp.physical = physical;
        rp.exponential = true;
        auto allowed = sourceAllowance(p, row);
        Q eps = allowed.first, allowance = allowed.second;
        if (eps >= Q(1) / 2)
          throw Refuse();
        // Rescale the containing row so no negative physical coefficient is
        // enlarged: its product stays finite at finite accepted endpoints.
        Q scale = (1 - 2 * eps) / (1 + eps);
        Q lower = 0;
        int nnegative = 0;
        for (auto &t : physical)
          nnegative += t.second < 0;
        if (nnegative != 1)
          throw Refuse();
        for (auto &t : pos) {
          double m = minimum(p, t.first, t.second);
          lower += Q(m);
          if (!nonlinear(t.first) && !t.first.empty())
            rp.physical[t.first.begin()->first] +=
                t.second.convert_to<double>();
          else
            rp.terms.push_back(
                affine(p, t.first, t.second * (1 - eps) * scale, true));
        }
        for (auto &t : physical)
          if (t.second < 0 && p.low[t.first] <= 0) {
            if (SCIPvarGetObj(p.vars[t.first]) <= 0 ||
                (1 - eps) * lower <= allowance)
              throw Refuse();
          } else if (p.low[t.first] < 0)
            throw Refuse();
        for (auto &t : rp.physical)
          t.second = t.second < 0
                         ? down(Q(t.second) * (1 + eps) * scale)
                         : down(Q(t.second) * (1 - eps) * scale);
        rp.rhs = up(allowance * scale);
        out.push_back(rp);
        continue;
      }
      if (!physical.empty() || neg.size() != 1 || pos.empty()) {
        if (row.equality || pos.empty())
          continue;
        throw Refuse();
      }
      auto &anchor = neg[0];
      double mb = minimum(p, anchor.first, anchor.second), pb = 0;
      for (auto &t : pos)
        pb = down(Q(pb) + Q(minimum(p, t.first, t.second)));
      auto allowed = sourceAllowance(p, row);
      Q beta = allowed.first, allowance = allowed.second;
      if (beta >= Q(1) / 2)
        throw Refuse();
      double d = std::max(
          mb, down(((1 - beta) * Q(pb) - allowance) / (1 + beta)));
      if (d <= 0)
        throw Refuse();
      double eta = logq(p.scip,
                       (1 + beta) / (1 - beta) +
                           allowance / ((1 - beta) * Q(d)))
                       .second;
      RowPlan rp;
      rp.exponential = pos.size() > 1;
      rp.rhs = rp.exponential ? expup(eta) : eta;
      for (auto &t : pos) {
        Key diff = t.first;
        for (auto &e : anchor.first) {
          diff[e.first] -= e.second;
          if (diff[e.first] == 0)
            diff.erase(e.first);
        }
        auto a = affine(p, diff, 1, true);
        auto cp = logq(p.scip, t.second), cm = logq(p.scip, anchor.second);
        a.constant = down(Q(a.constant) + Q(cp.first) - Q(cm.second));
        rp.terms.push_back(a);
      }
      out.push_back(rp);
    }
  }
  if (out.empty())
    throw Refuse();
  return out;
}
#define LS_CALL(x)                                                             \
  do {                                                                         \
    SCIP_RETCODE rc = (x);                                                     \
    if (rc != SCIP_OKAY)                                                       \
      throw rc;                                                                \
  } while (0)
SCIP_VAR *variable(SCIP *s, LogspaceData *d, const std::string &name,
                   double lo, double hi, SCIP_VARTYPE type) {
  SCIP_VAR *v = nullptr;
  LS_CALL(SCIPcreateVarBasic(
      s, &v, (name + "_" + std::to_string(d->owned.size())).c_str(), lo, hi, 0,
      type));
  LS_CALL(SCIPaddVar(s, v));
  LS_CALL(SCIPmarkDoNotAggrVar(s, v));
  LS_CALL(SCIPmarkDoNotMultaggrVar(s, v));
  d->owned.push_back(v);
  return v;
}
void linear(SCIP *s, const std::string &name,
            const std::vector<SCIP_VAR *> &vars,
            const std::vector<double> &input, double lo, double hi) {
  std::vector<double> coef = input;
  double largest = 0;
  for (double value : coef)
    largest = std::max(largest, std::abs(value));
  if (largest == 0)
    return;
  int exponent;
  (void)std::frexp(largest, &exponent);
  double scale = std::ldexp(1.0, 1 - exponent);
  if (!std::isfinite(scale) || scale == 0)
    return;
  auto scaled = [scale](double &value) {
    Q exact = Q(value) * Q(scale);
    double result = exact.convert_to<double>();
    if (!std::isfinite(result) || Q(result) != exact)
      return false;
    value = result;
    return true;
  };
  for (double &value : coef)
    if (!scaled(value))
      return;
  if ((!SCIPisInfinity(s, -lo) && !scaled(lo)) ||
      (!SCIPisInfinity(s, hi) && !scaled(hi)))
    return;
  // Exact power-of-two scaling keeps the largest coefficient in [1,2).
  // The rows are nonmodifiable; the stored-row check below still applies.
  SCIP_CONS *c = nullptr;
  LS_CALL(SCIPcreateConsLinear(
      s, &c, name.c_str(), int(vars.size()),
      const_cast<SCIP_VAR **>(vars.data()), const_cast<double *>(coef.data()),
      lo, hi, TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE));
  // SCIP may drop epsilon-small coefficients or compress a fixed variable.
  // Verify the STORED row before activation. An altered row is omitted;
  // retaining the requested formula in our buffers is not a validity proof for
  // that row.
  std::map<SCIP_VAR *, Q> requested, stored;
  for (unsigned i = 0; i < vars.size(); ++i)
    requested[vars[i]] += Q(coef[i]);
  for (auto it = requested.begin(); it != requested.end();) {
    if (it->second == 0)
      it = requested.erase(it);
    else
      ++it;
  }
  int count = SCIPgetNVarsLinear(s, c);
  auto cv = SCIPgetVarsLinear(s, c);
  auto ca = SCIPgetValsLinear(s, c);
  for (int i = 0; i < count; ++i)
    stored[cv[i]] += Q(ca[i]);
  if (requested != stored || SCIPgetLhsLinear(s, c) != lo ||
      SCIPgetRhsLinear(s, c) != hi) {
    SCIPinfoMessage(s, nullptr, "logspace: omitted changed stored row <%s>\n",
                    name.c_str());
    LS_CALL(SCIPreleaseCons(s, &c));
    return;
  }
  LS_CALL(SCIPaddCons(s, c));
  LS_CALL(SCIPreleaseCons(s, &c));
}
SCIP_EXPR *linexpr(SCIP *s, const std::vector<SCIP_VAR *> &vars,
                   const std::vector<double> &coef, double c) {
  std::vector<SCIP_EXPR *> ee;
  for (auto v : vars) {
    SCIP_EXPR *e = nullptr;
    LS_CALL(SCIPcreateExprVar(s, &e, v, nullptr, nullptr));
    ee.push_back(e);
  }
  SCIP_EXPR *e = nullptr;
  LS_CALL(SCIPcreateExprSum(s, &e, int(ee.size()), ee.data(),
                            const_cast<double *>(coef.data()), c, nullptr,
                            nullptr));
  for (auto z : ee)
    LS_CALL(SCIPreleaseExpr(s, &z));
  return e;
}
void nonlin(SCIP *s, const std::string &name, SCIP_EXPR *e, double rhs) {
  SCIP_CONS *c = nullptr;
  LS_CALL(SCIPcreateConsBasicNonlinear(s, &c, name.c_str(), e, -SCIPinfinity(s),
                                       rhs));
  LS_CALL(SCIPaddCons(s, c));
  LS_CALL(SCIPreleaseCons(s, &c));
  LS_CALL(SCIPreleaseExpr(s, &e));
}
void emit(Plan &p, const std::vector<RowPlan> &rows, LogspaceData *d) {
  SCIP *s = p.scip;
  int n = p.vars.size();
  d->logs.resize(n, nullptr);
  // prepare() has enclosed every log endpoint and directed conversion used
  // below. After the first object is added, emit must not throw Refuse; API
  // failures propagate as SCIP_RETCODE rather than reporting a clean refusal.
  for (int j : p.logged) {
    auto u = variable(s, d, "logspace_u_" + std::to_string(j), p.ulo[j],
                      std::isfinite(p.uhi[j]) ? p.uhi[j] : SCIPinfinity(s),
                      SCIP_VARTYPE_CONTINUOUS);
    d->logs[j] = u;
    SCIP_EXPR *a = linexpr(s, {u}, {1}, -32768 * DBL_EPSILON);
    SCIP_EXPR *e = nullptr;
    LS_CALL(SCIPcreateExprExp(s, &e, a, nullptr, nullptr));
    LS_CALL(SCIPreleaseExpr(s, &a));
    SCIP_EXPR *x =
        linexpr(s, {d->physical[j]}, {-1}, 0);
    SCIP_EXPR *children[] = {e, x};
    double coeff[] = {1, 1};
    SCIP_EXPR *root = nullptr;
    LS_CALL(
        SCIPcreateExprSum(s, &root, 2, children, coeff, 0, nullptr, nullptr));
    LS_CALL(SCIPreleaseExpr(s, &e));
    LS_CALL(SCIPreleaseExpr(s, &x));
    nonlin(s, "logspace_link_" + std::to_string(j), root, 0);
  }
  int rno = 0;
  for (auto &r : rows) {
    std::vector<SCIP_EXPR *> terms;
    std::vector<SCIP_VAR *> vv;
    std::vector<double> cc;
    if (!r.exponential) {
      auto a = r.terms[0];
      for (auto &e : a.coef) {
        vv.push_back(d->logs[e.first]);
        cc.push_back(e.second);
      }
      linear(s, "logspace_row_" + std::to_string(rno++), vv, cc,
             -SCIPinfinity(s), up(Q(r.rhs) - Q(a.constant)));
    } else {
      for (auto &a : r.terms) {
        vv.clear();
        cc.clear();
        for (auto &e : a.coef) {
          vv.push_back(d->logs[e.first]);
          cc.push_back(e.second);
        }
        auto aff = linexpr(s, vv, cc, a.constant);
        SCIP_EXPR *e = nullptr;
        LS_CALL(SCIPcreateExprExp(s, &e, aff, nullptr, nullptr));
        LS_CALL(SCIPreleaseExpr(s, &aff));
        terms.push_back(e);
      }
      if (!r.physical.empty()) {
        vv.clear();
        cc.clear();
        for (auto &e : r.physical) {
          vv.push_back(d->physical[e.first]);
          cc.push_back(e.second);
        }
        terms.push_back(linexpr(s, vv, cc, 0));
      }
      std::vector<double> ones(terms.size(), 1);
      SCIP_EXPR *e = nullptr;
      LS_CALL(SCIPcreateExprSum(s, &e, int(terms.size()), terms.data(),
                                ones.data(), 0, nullptr, nullptr));
      for (auto z : terms)
        LS_CALL(SCIPreleaseExpr(s, &z));
      nonlin(s, "logspace_row_" + std::to_string(rno++), e, r.rhs);
    }
  }
  // Nonmonotone integer graphs: original bits stay physical, interpreted bits
  // get tubes.
  if (!p.monotone) {
    for (auto code : p.codes) {
      LogspaceData::Table t;
      t.target = code.target;
      t.sourcebits = code.bits;
      for (int bit : code.bits) {
        auto k = variable(s, d, "logspace_bit_" + std::to_string(bit), 0, 1,
                          SCIP_VARTYPE_BINARY);
        t.bits.push_back(k);
        linear(s, "logspace_bit_tube", {d->physical[bit], k}, {1, -1}, -p.tol,
               p.tol);
      }
      for (auto &value : code.values) {
        t.weights.push_back(
            variable(s, d, "logspace_weight", 0, 1, SCIP_VARTYPE_CONTINUOUS));
        t.masks.push_back(value.second);
      }
      std::vector<double> ones(t.weights.size(), 1);
      linear(s, "logspace_onehot", t.weights, ones, 1, 1);
      for (unsigned h = 0; h < t.bits.size(); ++h) {
        auto v = t.weights;
        std::vector<double> c;
        for (int mask : t.masks)
          c.push_back((mask >> h) & 1);
        v.push_back(t.bits[h]);
        c.push_back(-1);
        linear(s, "logspace_marginal", v, c, 0, 0);
      }
      auto v = t.weights;
      std::vector<double> lo, hi;
      for (auto value : code.values) {
        lo.push_back(logq(s, value.first - Q(code.radius)).first);
        hi.push_back(logq(s, value.first + Q(code.radius)).second);
      }
      v.push_back(d->logs[code.target]);
      lo.push_back(-1);
      hi.push_back(-1);
      linear(s, "logspace_table_lo", v, lo, -SCIPinfinity(s), 0);
      linear(s, "logspace_table_hi", v, hi, 0, SCIPinfinity(s));
      d->tables.push_back(t);
    }
    for (int j : p.logged)
      if (SCIPvarGetType(p.vars[j]) == SCIP_VARTYPE_INTEGER) {
        LogspaceData::Table t;
        t.target = j;
        int l = int(std::ceil(p.low[j] - p.tol)),
            h = int(std::floor(p.high[j] + p.tol));
        for (int k = l; k <= h; ++k) {
          t.weights.push_back(
              variable(s, d, "logspace_integer", 0, 1, SCIP_VARTYPE_BINARY));
          t.masks.push_back(k);
        }
        std::vector<double> one(t.weights.size(), 1);
        linear(s, "logspace_integer_onehot", t.weights, one, 1, 1);
        auto physical = t.weights;
        std::vector<double> decoded;
        for (int k : t.masks)
          decoded.push_back(k);
        physical.push_back(d->physical[j]);
        decoded.push_back(-1);
        linear(s, "logspace_integer_tube", physical, decoded, -p.tol, p.tol);
        auto v = t.weights;
        std::vector<double> lower, upper;
        for (int k : t.masks) {
          lower.push_back(logq(s, Q(k) - Q(p.tol)).first);
          upper.push_back(logq(s, Q(k) + Q(p.tol)).second);
        }
        v.push_back(d->logs[j]);
        lower.push_back(-1);
        upper.push_back(-1);
        linear(s, "logspace_integer_lo", v, lower, -SCIPinfinity(s), 0);
        linear(s, "logspace_integer_hi", v, upper, 0, SCIPinfinity(s));
        d->tables.push_back(t);
      }
  }
}
SCIP_Bool adoption(SCIP *scip, SCIP_SOL *sol, void *ptr) {
  const auto *d = static_cast<const LogspaceData *>(ptr);
  return SCIPadoptionAcceptedByOriginal(scip, sol, d->feastol, d->allowrelmaxabs);
}
static SCIP_DECL_PRESOLEXEC(exec) {
  auto d = logspaceData(presol);
  *result = SCIP_DIDNOTRUN;
  if (!d->enabled || d->done || SCIPisExact(scip))
    return SCIP_OKAY;
  d->done = true;
  double start = SCIPgetSolvingTime(scip);
  bool matched = false, acted = false;
  try {
    if (SCIPisReoptEnabled(scip))
      throw Refuse();
    checkPlatform();
    Plan p(scip);
    SCIP_CALL(SCIPgetBoolParam(scip, "constraints/linear/checkrelmaxabs",
                             &p.relmaxabs));
    read(p);
    auto rows = prepare(p);
    matched = true;
    // Validate every original -> transformed map before adding any object.
    std::vector<SCIP_VAR *> physical;
    physical.reserve(p.vars.size());
    for (auto v : p.vars) {
      SCIP_VAR *t = nullptr;
      SCIP_CALL(SCIPgetTransformedVar(scip, v, &t));
      if (SCIPvarGetStatus(t) != SCIP_VARSTATUS_LOOSE &&
          SCIPvarGetStatus(t) != SCIP_VARSTATUS_COLUMN)
        throw Refuse();
      physical.push_back(t);
    }
    d->feastol = p.tol;
    d->allowrelmaxabs = p.relmaxabs;
    if (!SCIPadoptionPremisesHold(scip, d->feastol, d->allowrelmaxabs))
      throw Refuse();
    for (int i = 0; i < SCIPgetNSols(scip); ++i)
      if (!adoption(scip, SCIPgetSols(scip)[i], d))
        throw Refuse();
    // Install before subsequent presolve uses the rows. Early registration
    // disables symmetry detection and component decomposition.
    int before = SCIPgetNConss(scip);
    if (!SCIPaddAdoptionCheck(scip, adoption, d))
      throw Refuse();
    d->physical = std::move(physical);
    emit(p, rows, d);
    acted = true;
    *result = SCIP_SUCCESS;
    *naddconss += SCIPgetNConss(scip) - before;
  } catch (Refuse &) {
  } catch (SCIP_RETCODE rc) {
    return rc;
  }
  SCIPinfoMessage(
      scip, nullptr,
      "[feature] name=logspace applicable=%d acted=%d seconds=%.9f\n", matched,
      acted, std::max(0.0, SCIPgetSolvingTime(scip) - start));
  return SCIP_OKAY;
}
static SCIP_DECL_PRESOLEXIT(exitpresol) {
  auto d = logspaceData(presol);
  SCIPremoveAdoptionCheck(scip, adoption, d);
  for (auto &v : d->owned)
    SCIP_CALL(SCIPreleaseVar(scip, &v));
  d->owned.clear();
  d->physical.clear();
  d->logs.clear();
  d->tables.clear();
  d->done = false;
  return SCIP_OKAY;
}
static SCIP_DECL_PRESOLFREE(freepresol) {
  delete logspaceData(presol);
  SCIPpresolSetData(presol, nullptr);
  return SCIP_OKAY;
}
} // namespace
extern "C" SCIP_RETCODE SCIPincludePresolLogspace(SCIP *scip) {
  SCIP_PRESOL *presol = nullptr;
  auto d = new LogspaceData();
  SCIP_CALL(SCIPincludePresolBasic(
      scip, &presol, "logspace", "additive positive-monomial log relaxation",
      10000000, -1, SCIP_PRESOLTIMING_FAST, exec,
      reinterpret_cast<SCIP_PRESOLDATA *>(d)));
  SCIP_CALL(SCIPsetPresolFree(scip, presol, freepresol));
  SCIP_CALL(SCIPsetPresolExit(scip, presol, exitpresol));
  SCIP_CALL(SCIPaddBoolParam(scip, "presolving/logspace/enabled",
                             "add positive-domain log relaxation", &d->enabled,
                             FALSE, TRUE, nullptr, nullptr));
  return SCIP_OKAY;
}
static SCIP_RETCODE setOwned(SCIP *scip, SCIP_SOL *sol, SCIP_VAR *var,
                             double value,
                             const std::set<SCIP_VAR *> &physicalReps) {
  // Keep values that SCIP fixed or used to compute a physical coordinate.
  if (SCIPvarGetStatus(var) == SCIP_VARSTATUS_FIXED || physicalReps.count(var))
    return SCIP_OKAY;
  value = std::max(SCIPvarGetLbGlobal(var),
                   std::min(SCIPvarGetUbGlobal(var), value));
  return SCIPsetSolVal(scip, sol, var, value);
}
static bool activeOrFixed(SCIP_VAR *physical) {
  auto status = SCIPvarGetStatus(physical);
  return status == SCIP_VARSTATUS_COLUMN || status == SCIP_VARSTATUS_LOOSE ||
         status == SCIP_VARSTATUS_FIXED;
}

static std::set<SCIP_VAR *> physicalRepresentatives(const LogspaceData &d) {
  // An auxiliary may represent a physical column from a different table or
  // even one without a log. Follow each inactive physical column to its
  // live representatives before changing any solution value.
  std::vector<SCIP_VAR *> pending;
  for (auto v : d.physical)
    if (!activeOrFixed(v))
      pending.push_back(v);
  std::set<SCIP_VAR *> seen;
  std::set<SCIP_VAR *> representatives;
  while (!pending.empty()) {
    auto v = pending.back();
    pending.pop_back();
    if (!seen.insert(v).second)
      continue;
    switch (SCIPvarGetStatus(v)) {
    case SCIP_VARSTATUS_AGGREGATED:
      pending.push_back(SCIPvarGetAggrVar(v));
      break;
    case SCIP_VARSTATUS_MULTAGGR: {
      auto vars = SCIPvarGetMultaggrVars(v);
      int count = SCIPvarGetMultaggrNVars(v);
      for (int j = 0; j < count; ++j)
        pending.push_back(vars[j]);
      break;
    }
    case SCIP_VARSTATUS_NEGATED:
      pending.push_back(SCIPvarGetNegationVar(v));
      break;
    case SCIP_VARSTATUS_LOOSE:
    case SCIP_VARSTATUS_COLUMN:
      representatives.insert(v);
      break;
    case SCIP_VARSTATUS_FIXED:
      break;
    default:
      return {d.owned.begin(), d.owned.end()};
    }
  }
  return representatives;
}

extern "C" SCIP_RETCODE SCIPcompleteSolLogspace(SCIP *scip, SCIP_SOL *sol) {
  auto presol = SCIPfindPresol(scip, "logspace");
  if (!presol)
    return SCIP_OKAY;
  auto d = logspaceData(presol);
  if (d->logs.empty() || SCIPsolIsOriginal(sol) ||
      SCIPsolIsPartial(sol))
    return SCIP_OKAY;
  std::set<SCIP_VAR *> physicalReps;
  try {
    physicalReps = physicalRepresentatives(*d);
  } catch (const std::bad_alloc &) {
    return SCIP_NOMEMORY;
  }
  // Original-space candidates are checked against original
  // variables/constraints only. Transformed candidates need the feature-owned
  // columns, even if a heuristic omitted them.
  auto origin = SCIPsolGetOrigin(sol);
  if (origin != SCIP_SOLORIGIN_ZERO && origin != SCIP_SOLORIGIN_UNKNOWN) {
    auto stage = SCIPgetStage(scip);
    // The public unlink API excludes these stages. Unlinked solutions can
    // still receive auxiliary values; leave a linked candidate to its normal
    // checker when no supported public unlink operation is available.
    if (stage == SCIP_STAGE_INITPRESOLVE || stage == SCIP_STAGE_EXITPRESOLVE)
      return SCIP_OKAY;
    SCIP_CALL(SCIPunlinkSol(scip, sol));
  }
  for (unsigned j = 0; j < d->logs.size(); ++j)
    if (d->logs[j]) {
      double x = SCIPgetSolVal(scip, sol, d->physical[j]);
      if (x <= 0 || !std::isfinite(x) || x == SCIP_UNKNOWN)
        return SCIP_OKAY;
      double u = std::log(x);
      for (int k = 0; k < 8; ++k)
        u = std::nextafter(u, -INFINITY);
      SCIP_CALL(setOwned(scip, sol, d->logs[j], u, physicalReps));
    }
  for (auto &t : d->tables) {
    int mask = 0;
    if (!t.sourcebits.empty()) {
      for (unsigned h = 0; h < t.sourcebits.size(); ++h) {
        int bit = int(
            std::round(SCIPgetSolVal(scip, sol, d->physical[t.sourcebits[h]])));
        mask |= (bit != 0) << h;
        SCIP_CALL(setOwned(scip, sol, t.bits[h], bit, physicalReps));
      }
    } else
      mask = int(std::round(SCIPgetSolVal(scip, sol, d->physical[t.target])));
    for (unsigned h = 0; h < t.weights.size(); ++h)
      SCIP_CALL(setOwned(scip, sol, t.weights[h], t.masks[h] == mask ? 1 : 0,
                         physicalReps));
  }
  return SCIP_OKAY;
}
