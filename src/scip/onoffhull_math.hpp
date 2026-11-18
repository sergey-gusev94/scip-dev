/* Copyright (c) 2026. Licensed under the Apache License, Version 2.0.
 * Small exact polynomial/positive-affine-denominator algebra for on/off rows.
 * Every stored double is interpreted as its exact dyadic value. */
#ifndef SCIP_ONOFFHULL_MATH_HPP
#define SCIP_ONOFFHULL_MATH_HPP
#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <cmath>
#include <chrono>
#include <cfenv>
#include <cfloat>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#if defined(__x86_64__)
#include <xmmintrin.h>
#endif
namespace onoffhull
{
inline bool floatingenvironment()
{
#if defined(__x86_64__) && !defined(__FAST_MATH__)
   return DBL_MANT_DIG == 53 && FLT_EVAL_METHOD == 0 &&
          std::fegetround() == FE_TONEAREST && (_mm_getcsr() & 0x8040) == 0;
#else
   return false;
#endif
}
using Q = boost::multiprecision::cpp_rational;
using Z = boost::multiprecision::cpp_int;
using Mon = std::vector<int>;
using Poly = std::map<Mon, Q>;
struct Refusal : std::runtime_error
{
   explicit Refusal(const std::string &s) : std::runtime_error(s) {}
};
// One unit per visited node, sparse coefficient, product pair or series step.
// The callback quota is one 512-by-512 sparse row-emission batch. Each node
// receives its own quota; root work cannot consume the tree's allowance.
constexpr size_t MAX_TERMS = 512;
constexpr size_t CALLBACK_WORK = MAX_TERMS * MAX_TERMS;
struct Work
{
   size_t visits = 0;
   size_t limit = CALLBACK_WORK;
   bool exhausted = false;
   std::chrono::steady_clock::time_point deadline = std::chrono::steady_clock::time_point::max();
   void charge(size_t n = 1)
   {
      if (n > limit - visits)
      {
         exhausted = true;
         throw Refusal("work-limit");
      }
      visits += n;
      if (std::chrono::steady_clock::now() > deadline)
         throw Refusal("wall-backstop");
   }
};
inline void charge(Work *work, size_t n = 1) { if (work) work->charge(n); }
inline Q exact(double x)
{
   if (!std::isfinite(x))
      throw Refusal("nonfinite");
   if (x == 0)
      return 0;
   int e;
   double f = std::frexp(x, &e);
   Z n = static_cast<long long>(std::ldexp(f, 53));
   Q q(n);
   e -= 53;
   if (e >= 0)
      q *= Z(1) << e;
   else
      q /= Z(1) << (-e);
   return q;
}
inline void check(const Q &q)
{
   if ((q != 0 && (boost::multiprecision::msb(abs(numerator(q))) > 4096 ||
                   boost::multiprecision::msb(denominator(q)) > 4096)))
      throw Refusal("coefficient-bits");
}
inline void add(Poly &a, const Poly &b, Q factor = 1, Work *work = nullptr)
{
   charge(work, b.size());
   for (const auto &p : b)
   {
      Q &z = a[p.first];
      z += factor * p.second;
      check(z);
      if (z == 0)
         a.erase(p.first);
   }
   if (a.size() > 512)
      throw Refusal("polynomial-size");
}
inline Poly constant(Q x) { return x == 0 ? Poly{} : Poly{{{}, x}}; }
inline Poly variable(int x) { return {{{x}, Q(1)}}; }
inline Poly mul(const Poly &a, const Poly &b, Work *work = nullptr)
{
   if (a.size() * b.size() > 4096)
      throw Refusal("polynomial-work");
   charge(work, a.size() * b.size());
   Poly c;
   for (const auto &x : a)
      for (const auto &y : b)
      {
         Mon m = x.first;
         m.insert(m.end(), y.first.begin(), y.first.end());
         if (m.size() > 6)
            throw Refusal("polynomial-degree");
         std::sort(m.begin(), m.end());
         Q &z = c[m];
         z += x.second * y.second;
         check(z);
         if (z == 0)
            c.erase(m);
      }
   if (c.size() > 512)
      throw Refusal("polynomial-size");
   return c;
}
inline Q coeff(const Poly &p, const Mon &m)
{
   auto it = p.find(m);
   return it == p.end() ? Q(0) : it->second;
}
inline Poly scale(const Poly &source, const Q &a, Work *work = nullptr)
{
   charge(work, 2 * source.size());
   Poly p = source;
   for (auto &z : p)
   {
      z.second *= a;
      check(z.second);
   }
   if (a == 0)
      p.clear();
   return p;
}
// Divide a polynomial by alpha+beta*y, regarding the other variables as coefficients.
inline std::pair<Poly, Poly> divide(const Poly &source, int y, const Q &alpha, const Q &beta, Work *work = nullptr)
{
   charge(work, source.size());
   Poly p = source;
   Poly quot;
   while (true)
   {
      charge(work, p.size());
      auto best = p.end();
      int degree = 0;
      for (auto it = p.begin(); it != p.end(); ++it)
      {
         int d = std::count(it->first.begin(), it->first.end(), y);
         if (d > degree)
         {
            degree = d;
            best = it;
         }
      }
      if (best == p.end())
         break;
      Mon m = best->first;
      m.erase(std::find(m.begin(), m.end(), y));
      Q c = best->second / beta;
      add(quot, {{m, c}}, 1, work);
      add(p, mul({{m, c}}, {{{}, alpha}, {{y}, beta}}, work), -1, work);
   }
   return {std::move(quot), std::move(p)};
}
struct RF
{
   Poly num;
   int power = 0;
};
struct Algebra
{
   int y;
   Q alpha, beta;
   Poly t;
   Work *work;
   Algebra(int yy, Q a, Q b, Work *w = nullptr) : y(yy), alpha(a), beta(b), t{{{}, a}, {{yy}, b}}, work(w) {}
   RF reduce(RF r) const
   {
      if (r.num.empty())
      {
         r.power = 0;
         return r;
      }
      while (r.power > 0)
      {
         auto qr = divide(r.num, y, alpha, beta, work);
         if (!qr.second.empty())
            break;
         r.num = std::move(qr.first);
         --r.power;
      }
      return r;
   }
   RF sum(RF a, RF b) const
   {
      while (a.power < b.power)
      {
         a.num = mul(a.num, t, work);
         ++a.power;
      }
      while (b.power < a.power)
      {
         b.num = mul(b.num, t, work);
         ++b.power;
      }
      add(a.num, b.num, 1, work);
      return reduce(std::move(a));
   }
   RF product(const RF &a, const RF &b) const
   {
      if (a.power + b.power > 4)
         throw Refusal("denominator-degree");
      return reduce({mul(a.num, b.num, work), a.power + b.power});
   }
};
// Rational-plus-log forms share the callback token with their polynomial
// algebra. Comparisons are charged before std::map walks sparse RF keys.
struct LessRF
{
   Work *work;
   bool operator()(const RF &a, const RF &b) const
   {
      charge(work, 1 + a.num.size() + b.num.size());
      return a.power != b.power ? a.power < b.power : a.num < b.num;
   }
};
struct Form
{
   RF r;
   std::map<RF, RF, LessRF> logs;
   explicit Form(Work *work) : logs(LessRF{work}) {}
   Form(RF &&value, Work *work) : r(std::move(value)), logs(LessRF{work}) {}
   Form(const Form &) = delete;
   Form &operator=(const Form &) = delete;
   Form(Form &&) = default;
   Form &operator=(Form &&) = default;
};
inline void addlog(Form &a, const RF &argument, const RF &coefficient, const Algebra &alg)
{
   charge(alg.work);
   auto it = a.logs.find(argument);
   if (it == a.logs.end())
   {
      if (a.logs.size() >= MAX_TERMS)
         throw Refusal("log-size");
      // Prepay the node and both sparse RF copies, including their eventual
      // destruction. A comparator can still refuse before insertion commits.
      charge(alg.work, 2 * (1 + argument.num.size() + coefficient.num.size()));
      a.logs.emplace(argument, coefficient);
   }
   else
   {
      // Algebra::sum takes RF values: reserve those copies before calling it.
      charge(alg.work, it->second.num.size() + coefficient.num.size());
      it->second = alg.sum(it->second, coefficient);
   }
}
inline void sum(Form &a, const Form &b, const Algebra &alg)
{
   charge(alg.work, a.r.num.size() + b.r.num.size() + b.logs.size());
   a.r = alg.sum(a.r, b.r);
   for (const auto &p : b.logs)
      addlog(a, p.first, p.second, alg);
}
inline Form product(const Form &a, const Form &b, const Algebra &alg)
{
   if (!a.logs.empty() && !b.logs.empty())
      throw Refusal("log-product");
   Form r(alg.work);
   r.r = alg.product(a.r, b.r);
   charge(alg.work, a.logs.size() + b.logs.size());
   for (const auto &p : a.logs)
      addlog(r, p.first, alg.product(p.second, b.r), alg);
   for (const auto &p : b.logs)
      addlog(r, p.first, alg.product(p.second, a.r), alg);
   return r;
}
struct Interval
{
   Q lo, hi;
};
// Evaluation-error propagation for one binary64 primitive. Absolute
// underflow error must enter before later operands can amplify it.
inline Q sumerror(const Q &ea, const Q &eb, const Q &summagnitude)
{
   Q error = ea + eb;
   return error + Q(1, Z(1) << 48) * (summagnitude + error) + Q(1, Z(1) << 1074);
}
inline Q producterror(const Q &a, const Q &ea, const Q &b, const Q &eb,
                      const Q &productmagnitude)
{
   Q error = a * eb + b * ea + ea * eb;
   return error + Q(1, Z(1) << 48) * (productmagnitude + error) + Q(1, Z(1) << 1074);
}
inline Interval plus(Interval a, Interval b) { return {a.lo + b.lo, a.hi + b.hi}; }
inline Interval times(Interval a, Interval b)
{
   Q p[4] = {a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi};
   return {*std::min_element(p, p + 4), *std::max_element(p, p + 4)};
}
inline Interval range(const Poly &p, const std::vector<Interval> &box, Work *work = nullptr)
{
   Interval r{0, 0};
   for (const auto &term : p)
   {
      charge(work, 1 + term.first.size());
      Interval a{term.second, term.second};
      for (int i : term.first)
      {
         if (box.at(i).lo > box.at(i).hi)
            throw Refusal("unbounded-context");
         a = times(a, box.at(i));
      }
      r = plus(r, a);
   }
   return r;
}
inline Interval range(const RF &r, const Algebra &alg, const std::vector<Interval> &box)
{
   Interval a = range(r.num, box, alg.work), t = range(alg.t, box, alg.work);
   if (t.lo <= 0)
      throw Refusal("scale-domain");
   for (int i = 0; i < r.power; ++i)
      a = times(a, {Q(1) / t.hi, Q(1) / t.lo});
   return a;
}
// Rational log enclosure: range reduction and the atanh series, including its tail.
inline Interval logunit(Q u, Work *work = nullptr)
{
   if (u < 1 || u > 2)
      throw Refusal("log-reduction");
   const Z S = Z(1) << 160;
   Q z = (u - 1) / (u + 1);
   Z zl = (numerator(z) * S) / denominator(z);
   Z zh = zl + (Q(zl) / Q(S) < z ? 1 : 0);
   auto lower = [&](const Z &a, const Z &b) -> Z { return (a * b) / S; };
   auto upper = [&](const Z &a, const Z &b) -> Z { return (a * b + S - 1) / S; };
   Z z2l = lower(zl, zl), z2h = upper(zh, zh), pl = zl, ph = zh, sl = 0, sh = 0;
   for (int j = 0; j < 64; ++j)
   {
      charge(work);
      int d = 2 * j + 1;
      sl += pl / d;
      sh += (ph + d - 1) / d;
      pl = lower(pl, z2l);
      ph = upper(ph, z2h);
   }
   Z threepow = 1;
   for (int j = 0; j < 129; ++j)
   {
      charge(work);
      threepow *= 3;
   }
   Q tail = Q(9) / (Q(4) * 129 * Q(threepow));
   return {Q(2 * sl) / Q(S), Q(2 * sh) / Q(S) + tail};
}
inline Interval logarithm(Q x, Work *work = nullptr)
{
   if (x <= 0)
      throw Refusal("log-domain");
   int k = 0;
   while (x < 1)
   {
      charge(work);
      x *= 2;
      if (--k < -1024)
         throw Refusal("log-range");
   }
   while (x >= 2)
   {
      charge(work);
      x /= 2;
      if (++k > 1024)
         throw Refusal("log-range");
   }
   Interval u = logunit(x, work);
   charge(work, 64 + 129); // conservatively charge the cached log(2) enclosure too
   static const Interval two = logunit(Q(2));
   return k >= 0 ? Interval{u.lo + k * two.lo, u.hi + k * two.hi}
                 : Interval{u.lo + k * two.hi, u.hi + k * two.lo};
}
inline double down(const Q &x)
{
   double d = x.convert_to<double>();
   if (!std::isfinite(d))
      throw Refusal("conversion");
   if (exact(d) > x)
      d = std::nextafter(d, -INFINITY);
   return d;
}
inline double up(const Q &x)
{
   double d = x.convert_to<double>();
   if (!std::isfinite(d))
      throw Refusal("conversion");
   if (exact(d) < x)
      d = std::nextafter(d, INFINITY);
   return d;
}
inline Q absolutethreshold(const Q &tau)
{
   // fl(activity-side) <= tau: pay the subtraction's rounding and underflow.
   return (tau + Q(1, Z(1) << 1074)) / (1 - Q(1, Z(1) << 48));
}
inline Q boundtheta(const Q &tau)
{
   // SCIPrelDiff subtracts and divides by max(1, |x|, |b|). Cover both
   // primitive roundings before applying the exact relative-check lemma.
   Q unit = Q(1, Z(1) << 48), tiny = Q(1, Z(1) << 1074);
   Q effective = (tau + 4 * tiny) / ((1 - unit) * (1 - unit));
   if (effective <= 0 || effective >= Q(1, 100))
      throw Refusal("tolerance");
   return effective / (1 - effective);
}
} // namespace onoffhull
#endif
