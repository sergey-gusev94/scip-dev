/* Exact lower certificates for exclusive-region distance models.
 * Internal arithmetic only: no SCIP Rational/GMP dependency. */
#ifndef SCIP_EXCLUSIVE_REGIONS_HPP
#define SCIP_EXCLUSIVE_REGIONS_HPP
#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <chrono>
#include <cmath>
#include <functional>
#include <map>
#include <queue>
#include <set>
#include <stdexcept>
#include <vector>

namespace exclusive_regions
{
using Int = boost::multiprecision::cpp_int;
using Q = boost::multiprecision::cpp_rational;
struct Refusal : std::runtime_error
{
   explicit Refusal(const char *s) : std::runtime_error(s) {}
};
inline Q absq(Q x) { return x < 0 ? -x : x; }
inline Q maxq(Q a, Q b) { return a > b ? a : b; }
inline Q minq(Q a, Q b) { return a < b ? a : b; }
inline Q number(double x)
{
   if (!std::isfinite(x))
      throw Refusal("nonfinite coefficient");
   return Q(x);
}
inline void check(const Q &q)
{
   Int n = numerator(q);
   if (n < 0)
      n = -n;
   if ((n != 0 ? boost::multiprecision::msb(n) + 1 : 0) + boost::multiprecision::msb(denominator(q)) + 1 >
       4096)
      throw Refusal("coefficient size");
}
inline Int floorint(const Q &q)
{
   Int n = numerator(q), d = denominator(q), v = n / d;
   if (n < 0 && n % d != 0)
      --v;
   return v;
}
inline Q gridlo(const Q &q) { return Q(floorint(q * Q(Int(1) << 128))) / Q(Int(1) << 128); }
inline Q gridhi(const Q &q) { return -gridlo(-q); }
inline Q sqrtup(const Q &q)
{
   if (q < 0)
      throw Refusal("negative radicand");
   if (q == 0)
      return Q(0);
   Int n = (numerator(q) << 256) / denominator(q);
   Int k = sqrt(n);
   return Q(k + 1) / Q(Int(1) << 128);
}
inline double down(const Q &q)
{
   double x = q.convert_to<double>();
   if (!std::isfinite(x))
      throw Refusal("bound overflow");
   return std::nextafter(x, -INFINITY);
}
inline Q relative_allowance(const Q &side, const Q &epsilon)
{
   if (epsilon <= 0 || epsilon >= Q(1) / 4)
      throw Refusal("feasibility tolerance");
   const Q u = Q(1) / Q(Int(1) << 50), tiny = Q(1) / Q(Int(1) << 128);
   // Native relative comparison rounds its residual and its division by
   // max(1,|activity|,|side|). Eliminate the unknown activity from both errors.
   Q effective = (epsilon + tiny) / (1 - u), p = absq(side);
   return (effective * maxq(Q(1), p) + 2 * u * p + tiny) / (1 - effective - u);
}
struct Work
{
   std::chrono::steady_clock::time_point end;
   size_t count = 0, limit;
   explicit Work(double seconds, size_t units = 1000000)
       : end(std::chrono::steady_clock::now() +
             std::chrono::duration_cast<std::chrono::steady_clock::duration>(
                 std::chrono::duration<double>(seconds))),
         limit(units)
   {
   }
   void poll(size_t amount = 1)
   {
      count += amount;
      if (count > limit || (count % 64 < amount && std::chrono::steady_clock::now() >= end))
         throw Refusal("work/deadline");
   }
};
struct I
{
   Q lo, hi;
   I() : lo(0), hi(0) {}
   explicit I(Q x) : lo(x), hi(x) {}
   I(Q a, Q b) : lo(a), hi(b)
   {
      if (a > b)
         throw Refusal("empty interval");
   }
   Q magnitude() const { return maxq(absq(lo), absq(hi)); }
};
inline I operator+(const I &a, const I &b) { return I(gridlo(a.lo + b.lo), gridhi(a.hi + b.hi)); }
inline I operator-(const I &a) { return I(-a.hi, -a.lo); }
inline I operator-(const I &a, const I &b) { return a + -b; }
inline I operator*(const I &a, const I &b)
{
   Q x = a.lo * b.lo, y = a.lo * b.hi, z = a.hi * b.lo, t = a.hi * b.hi;
   return I(gridlo(minq(minq(x, y), minq(z, t))), gridhi(maxq(maxq(x, y), maxq(z, t))));
}
inline I inverse(const I &a)
{
   if (a.lo <= 0 && a.hi >= 0)
      throw Refusal("denominator crosses zero");
   return I(gridlo(Q(1) / a.hi), gridhi(Q(1) / a.lo));
}
inline I operator/(const I &a, const I &b) { return a * inverse(b); }
struct Jet
{
   I value, derivative;
   Q error;
};
inline Jet add(const Jet &a, const Jet &b)
{
   Q u = Q(1) / Q(Int(1) << 50), tiny = Q(1) / Q(Int(1) << 1074);
   return {a.value + b.value, a.derivative + b.derivative,
           gridhi(a.error + b.error + u * (a.value.magnitude() + b.value.magnitude() + a.error + b.error) +
                  tiny)};
}
inline Jet multiply(const Jet &a, const Jet &b)
{
   Q u = Q(1) / Q(Int(1) << 50), tiny = Q(1) / Q(Int(1) << 1074);
   Q e = a.value.magnitude() * b.error + b.value.magnitude() * a.error + a.error * b.error +
         u * (a.value.magnitude() + a.error) * (b.value.magnitude() + b.error) + tiny;
   return {a.value * b.value, a.derivative * b.value + a.value * b.derivative, gridhi(e)};
}
inline Jet reciprocal(const Jet &a)
{
   I value = inverse(a.value);
   Q minimum = minq(absq(a.value.lo), absq(a.value.hi));
   if (minimum <= a.error)
      throw Refusal("denominator rounding");
   Q u = Q(1) / Q(Int(1) << 50), tiny = Q(1) / Q(Int(1) << 1074);
   Q e = a.error / (minimum * (minimum - a.error)) + u / (minimum - a.error) + tiny;
   return {value, -a.derivative * value * value, gridhi(e)};
}
struct Node
{
   char kind = 'k';
   Q value = 0;
   int variable = -1, exponent = 0;
   std::vector<int> children;
   std::vector<Q> coefficients;
};
using Monomial = std::vector<int>;
using Poly = std::map<Monomial, Q>;
inline void term(Poly &p, const Monomial &k, const Q &value, Work &w)
{
   w.poll();
   Q v = p[k] + value;
   check(v);
   if (v == 0)
      p.erase(k);
   else
      p[k] = v;
}
inline Poly product(const Poly &a, const Poly &b, Work &w)
{
   Poly out;
   for (const auto &x : a)
      for (const auto &y : b)
      {
         Monomial k = x.first;
         k.insert(k.end(), y.first.begin(), y.first.end());
         if (k.size() > 2)
            throw Refusal("polynomial degree");
         std::sort(k.begin(), k.end());
         term(out, k, x.second * y.second, w);
      }
   return out;
}
inline Poly expand(const std::vector<Node> &nodes, int index, int selector, Work &w, int depth = 0)
{
   w.poll();
   if (depth > 128)
      throw Refusal("expression depth");
   const Node &n = nodes[index];
   if (n.kind == 'k')
      return n.value == 0 ? Poly{} : Poly{{{}, n.value}};
   if (n.kind == 'v')
      return n.variable == selector ? Poly{{{}, Q(1)}} : Poly{{{n.variable}, Q(1)}};
   std::vector<Poly> children;
   for (int child : n.children)
      children.push_back(expand(nodes, child, selector, w, depth + 1));
   if (n.kind == '+')
   {
      Poly out;
      if (n.value != 0)
         out[{}] = n.value;
      for (size_t i = 0; i < children.size(); ++i)
         for (const auto &t : children[i])
            term(out, t.first, n.coefficients[i] * t.second, w);
      return out;
   }
   if (n.kind == '*')
   {
      Poly out{{{}, n.value}};
      for (const auto &child : children)
         out = product(out, child, w);
      return out;
   }
   if (n.kind == '^')
   {
      const Poly &base = children[0];
      if (n.exponent == 2)
         return product(base, base, w);
      if (base.size() != 1 || !base.begin()->first.empty() || base.begin()->second == 0)
         throw Refusal("nonconstant denominator slice");
      Q v = Q(1) / base.begin()->second;
      if (n.exponent == -2)
         v *= v;
      else if (n.exponent != -1)
         throw Refusal("power");
      check(v);
      return Poly{{{}, v}};
   }
   throw Refusal("expression");
}
inline Jet evaluate(const std::vector<Node> &nodes, int index, int selector, const std::vector<I> &box,
                    Work &w, int depth = 0)
{
   w.poll();
   if (depth > 128)
      throw Refusal("expression depth");
   const Node &n = nodes[index];
   if (n.kind == 'k')
      return {I(n.value), I(Q(0)), Q(0)};
   if (n.kind == 'v')
      return {box[n.variable], I(Q(n.variable == selector ? 1 : 0)), Q(0)};
   std::vector<Jet> children;
   for (int child : n.children)
      children.push_back(evaluate(nodes, child, selector, box, w, depth + 1));
   Jet out{I(n.value), I(Q(0)), Q(0)};
   if (n.kind == '+')
   {
      for (size_t i = 0; i < children.size(); ++i)
      {
         w.poll();
         out = add(out, multiply({I(n.coefficients[i]), I(Q(0)), Q(0)}, children[i]));
      }
   }
   else if (n.kind == '*')
   {
      for (const Jet &child : children)
      {
         w.poll();
         out = multiply(out, child);
      }
   }
   else if (n.kind == '^')
   {
      out = children[0];
      if (n.exponent < 0)
         out = reciprocal(out);
      if (n.exponent == 2 || n.exponent == -2)
         out = multiply(out, out);
      else if (n.exponent != -1)
         throw Refusal("power");
   }
   else
      throw Refusal("expression");
   if (out.value.magnitude() + out.error > Q(1e300))
      throw Refusal("evaluation overflow");
   check(out.error);
   return out;
}
struct Ball
{
   std::vector<Q> center;
   Q radius;
};
/* The returned floor is certified exactly. If direction is given, it receives
 * the checked dual vector s with |s_k| <= w_k, or zero when the floor is zero. */
inline Q pairfloor(const Ball &a, const Ball &b, const std::vector<Q> &weights, Work &w,
                   std::vector<Q> *direction = nullptr)
{
   size_t d = weights.size();
   if (a.center.size() != d || b.center.size() != d)
      throw Refusal("dimension");
   if (d == 0 || a.radius < 0 || b.radius < 0)
      throw Refusal("ball domain");
   Q R = a.radius + b.radius, norm2 = 0;
   std::vector<Q> z(d), s(d);
   for (size_t k = 0; k < d; ++k)
   {
      w.poll();
      if (weights[k] <= 0)
         throw Refusal("weight");
      z[k] = a.center[k] - b.center[k];
      norm2 += z[k] * z[k];
   }
   if (direction)
      direction->assign(d, Q(0));
   if (norm2 <= R * R)
      return Q(0);
   double lo = 0, hi = 0;
   for (size_t k = 0; k < d; ++k)
   {
      w.poll();
      hi = std::max(hi, absq(z[k]).convert_to<double>() / weights[k].convert_to<double>());
   }
   if (R != 0)
      for (int i = 0; i < 64; ++i)
      {
         double mid = (lo + hi) / 2, save = 0;
         for (size_t k = 0; k < d; ++k)
         {
            w.poll();
            double v = std::min(absq(z[k]).convert_to<double>(), mid * weights[k].convert_to<double>());
            save += v * v;
         }
         if (save < (R * R).convert_to<double>())
            lo = mid;
         else
            hi = mid;
      }
   Q dot = 0, sq = 0;
   for (size_t k = 0; k < d; ++k)
   {
      w.poll();
      if (R == 0)
         s[k] = z[k] < 0 ? -weights[k] : z[k] > 0 ? weights[k] : Q(0);
      else
      {
         double v = std::min(weights[k].convert_to<double>(), absq(z[k]).convert_to<double>() / hi);
         s[k] = number(std::copysign(v, z[k].convert_to<double>()));
         s[k] = maxq(-weights[k], minq(weights[k], s[k]));
      }
      dot += s[k] * z[k];
      sq += s[k] * s[k];
   }
   Q result = dot - R * sqrtup(sq);
   if (result <= 0)
      return Q(0);
   if (direction)
      *direction = s;
   return result;
}
/* Joint floor J_S(s) = -sum_a H_a(-g_a) for balls, g_a = sum_{b>a} s_ab - sum_{b<a} s_ba.
 * Each edge vector is clipped into the dual box, so any proposal certifies a lower
 * bound on min sum_{a<b} phi(x_a - x_b) over x_a in ball a. edges[a][b], a < b. */
inline Q jointfloor(const std::vector<Ball> &balls, const std::vector<Q> &weights,
                    const std::vector<std::vector<std::vector<double>>> &edges, Work &w)
{
   size_t n = balls.size(), d = weights.size();
   std::vector<std::vector<Q>> g(n, std::vector<Q>(d, Q(0)));
   for (size_t a = 0; a < n; ++a)
      for (size_t b = a + 1; b < n; ++b)
         for (size_t k = 0; k < d; ++k)
         {
            w.poll();
            Q v = maxq(-weights[k], minq(weights[k], number(edges[a][b][k])));
            g[a][k] += v;
            g[b][k] -= v;
         }
   Q result = 0;
   for (size_t a = 0; a < n; ++a)
   {
      Q dot = 0, sq = 0;
      for (size_t k = 0; k < d; ++k)
      {
         w.poll();
         dot += balls[a].center[k] * g[a][k];
         sq += g[a][k] * g[a][k];
      }
      result += dot - balls[a].radius * sqrtup(sq);
      check(result);
   }
   return result;
}
/* Propose joint multipliers by projected supergradient steps from the pair vectors,
 * with a Polyak step towards the value of the averaged minimizers. Floating point
 * only proposes; jointfloor certifies the best iterate. */
inline Q jointrefine(const std::vector<Ball> &balls, const std::vector<Q> &weights,
                     const std::vector<std::vector<std::vector<double>>> &start, int iterations, Work &w)
{
   size_t n = balls.size(), d = weights.size();
   std::vector<double> wt(d), r(n);
   std::vector<std::vector<double>> c(n, std::vector<double>(d));
   for (size_t k = 0; k < d; ++k)
      wt[k] = weights[k].convert_to<double>();
   for (size_t a = 0; a < n; ++a)
   {
      r[a] = balls[a].radius.convert_to<double>();
      for (size_t k = 0; k < d; ++k)
         c[a][k] = balls[a].center[k].convert_to<double>();
   }
   auto s = start, best = start;
   double bestvalue = -INFINITY;
   std::vector<std::vector<double>> average = c, points(n, std::vector<double>(d)), g(n, std::vector<double>(d));
   for (int it = 0; it < iterations; ++it)
   {
      w.poll(n * n * d);
      for (auto &row : g)
         std::fill(row.begin(), row.end(), 0.0);
      for (size_t a = 0; a < n; ++a)
         for (size_t b = a + 1; b < n; ++b)
            for (size_t k = 0; k < d; ++k)
            {
               g[a][k] += s[a][b][k];
               g[b][k] -= s[a][b][k];
            }
      double value = 0;
      for (size_t a = 0; a < n; ++a)
      {
         double norm = 0, dot = 0;
         for (size_t k = 0; k < d; ++k)
         {
            norm += g[a][k] * g[a][k];
            dot += g[a][k] * c[a][k];
         }
         norm = std::sqrt(norm);
         value += dot - r[a] * norm;
         for (size_t k = 0; k < d; ++k)
            points[a][k] = c[a][k] - r[a] * g[a][k] / std::max(norm, 1e-300);
      }
      if (std::isfinite(value) && value > bestvalue)
      {
         best = s;
         bestvalue = value;
      }
      double upper = 0, norm2 = 0;
      for (size_t a = 0; a < n; ++a)
         for (size_t k = 0; k < d; ++k)
            average[a][k] += (points[a][k] - average[a][k]) / (it + 1);
      for (size_t a = 0; a < n; ++a)
         for (size_t b = a + 1; b < n; ++b)
            for (size_t k = 0; k < d; ++k)
            {
               upper += wt[k] * std::abs(average[a][k] - average[b][k]);
               double step = points[a][k] - points[b][k];
               norm2 += step * step;
            }
      if (!std::isfinite(upper) || !std::isfinite(norm2) || norm2 == 0)
         break;
      double step = std::max(0.0, upper - value) / norm2;
      if (!std::isfinite(step))
         break;
      for (size_t a = 0; a < n; ++a)
         for (size_t b = a + 1; b < n; ++b)
            for (size_t k = 0; k < d; ++k)
               s[a][b][k] = std::min(wt[k], std::max(-wt[k], s[a][b][k] + step * (points[a][k] - points[b][k])));
   }
   return jointfloor(balls, weights, best, w);
}
struct Cover
{
   Q floor;
   int expansions, leaves;
   bool complete;
};
/* An optional leaf certificate L_T, valid for the occupied set T in ascending
 * region order, raises a leaf record to max(F(T), L_T). Any Refusal it throws
 * stops the search with that leaf still in the cover. */
using Leaf = std::function<Q(const std::vector<int> &)>;
inline Cover subsetfloor(const std::vector<std::vector<Q>> &costs, int count, Work &w, const Leaf &leaf = nullptr,
                         int maxexpansions = 10000)
{
   int K = static_cast<int>(costs.size());
   if (count < 2 || K < count)
      throw Refusal("empty grid");
   const Int scale = Int(1) << 40;
   std::vector<std::vector<Int>> q(K, std::vector<Int>(K));
   for (int a = 0; a < K; ++a)
      for (int b = 0; b < K; ++b)
      {
         w.poll();
         q[a][b] = floorint(costs[a][b] * Q(scale));
         if (q[a][b] < 0)
            throw Refusal("negative pair floor");
      }
   struct State
   {
      Int key, value;
      std::vector<int> selected, eligible;
   };
   struct Compare
   {
      bool operator()(const State &a, const State &b) const { return a.key > b.key; }
   };
   auto key = [&](const std::vector<int> &T, const std::vector<int> &R, const Int &F)
   {
      int m = count - static_cast<int>(T.size());
      if (m == 0)
         return Int(2 * F);
      if (static_cast<int>(R.size()) < m)
         throw Refusal("empty completion");
      std::vector<Int> values;
      for (int a : R)
      {
         w.poll();
         Int v = 0;
         for (int b : T)
         {
            w.poll();
            v += 2 * q[a][b];
         }
         std::vector<Int> neighbors;
         for (int b : R)
         {
            w.poll();
            if (a != b)
               neighbors.push_back(q[a][b]);
         }
         auto less = [&](const Int &a, const Int &b)
         {
            w.poll();
            return a < b;
         };
         std::sort(neighbors.begin(), neighbors.end(), less);
         for (int j = 0; j < m - 1; ++j)
         {
            w.poll();
            v += neighbors[j];
         }
         values.push_back(v);
      }
      std::sort(values.begin(), values.end(),
                [&](const Int &a, const Int &b)
                {
                   w.poll();
                   return a < b;
                });
      Int result = 2 * F;
      for (int j = 0; j < m; ++j)
      {
         w.poll();
         result += values[j];
      }
      return result;
   };
   State root;
   root.value = 0;
   for (int a = 0; a < K; ++a)
      root.eligible.push_back(a);
   root.key = key(root.selected, root.eligible, root.value);
   std::priority_queue<State, std::vector<State>, Compare> open;
   open.push(root);
   bool havebest = false, havepending = false;
   Int best = 0;
   State pending;
   int expansions = 0, leaves = 0;
   bool complete = false;
   try
   {
      while (!open.empty() && expansions < maxexpansions)
      {
         w.poll();
         if (havebest && open.top().key >= best)
         {
            complete = true;
            break;
         }
         pending = open.top();
         open.pop();
         havepending = true;
         if (static_cast<int>(pending.selected.size()) == count)
         {
            Int value = 2 * pending.value;
            if (leaf)
            {
               Int certified = floorint(leaf(pending.selected) * Q(2 * scale));
               if (certified > value)
                  value = certified;
            }
            ++leaves;
            if (!havebest || value < best)
               best = value;
            havebest = true;
            havepending = false;
            continue;
         }
         int m = count - static_cast<int>(pending.selected.size());
         if (open.size() + pending.eligible.size() - m + 1 > 4096)
            break;
         std::vector<State> children;
         for (size_t i = 0; i + m <= pending.eligible.size(); ++i)
         {
            w.poll();
            State child;
            int a = pending.eligible[i];
            child.selected = pending.selected;
            child.selected.push_back(a);
            child.eligible.assign(pending.eligible.begin() + i + 1, pending.eligible.end());
            child.value = pending.value;
            for (int b : pending.selected)
            {
               w.poll();
               child.value += q[a][b];
            }
            child.key = key(child.selected, child.eligible, child.value);
            children.push_back(child);
         }
         for (const State &child : children)
         {
            w.poll();
            open.push(child);
         }
         havepending = false;
         ++expansions;
      }
      complete = complete || (open.empty() && !havepending);
   }
   catch (const Refusal &)
   { /* All interrupted work retains pending coverage. */
   }
   if (!havebest && !havepending && open.empty())
      throw Refusal("empty cover");
   Int bound = havebest ? best : havepending ? pending.key : open.top().key;
   if (havepending && pending.key < bound)
      bound = pending.key;
   if (!open.empty() && open.top().key < bound)
      bound = open.top().key;
   return {Q(bound) / Q(2 * scale), expansions, leaves, complete};
}
} // namespace exclusive_regions
#endif
