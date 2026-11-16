/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
/* Private, solver-independent exact certificate machinery for fixed-separation layouts. */
#ifndef SCIP_RECTANGLE_LAYOUTS_HPP
#define SCIP_RECTANGLE_LAYOUTS_HPP
#include <algorithm>
#include <array>
#include <boost/multiprecision/cpp_int.hpp>
#include <chrono>
#include <cmath>
#include <functional>
#include <limits>
#include <queue>
#include <stdexcept>
#include <vector>

namespace rectanglelayouts
{
using Q = boost::multiprecision::cpp_rational;
struct Refusal
{
};
inline double finite(const Q &q)
{
   double x = q.convert_to<double>();
   if (!std::isfinite(x))
      throw Refusal();
   return x;
}
inline double down(const Q &q)
{
   double x = finite(q);
   if (Q(x) > q)
      x = std::nextafter(x, -INFINITY);
   return x;
}
inline double up(const Q &q)
{
   double x = finite(q);
   if (Q(x) < q)
      x = std::nextafter(x, INFINITY);
   return x;
}
inline bool precisionGap(const Q &lower, const Q &upper, double epsilon)
{
   return std::isfinite(epsilon) && epsilon >= 0 && upper >= lower &&
          upper - lower <= Q(std::min(epsilon, 1e-9));
}
inline bool incumbentBelow(const Q &lower, const Q &incumbent, double epsilon)
{
   return incumbent < lower && !precisionGap(incumbent, lower, epsilon);
}
struct Row
{
   int s, t;
   double d;
};
struct Edge
{
   int i, j;
   double w;
};
struct Problem
{
   int n = 0;
   double constant = 0;
   std::vector<double> lo, hi, c, e;
   std::vector<Edge> edges;
   std::vector<std::array<Row, 4>> groups;
};
struct Budget
{
   using Clock = std::chrono::steady_clock;
   Clock::time_point deadline;
   int qps = 0, updates = 0, exactops = 0;
   std::function<bool()> stopped;
   explicit Budget(double seconds = 1.0)
       : deadline(Clock::now() +
                  std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(seconds)))
   {
   }
   void check()
   {
      if (Clock::now() >= deadline || (stopped && stopped()))
         throw Refusal();
   }
   void update()
   {
      if (++updates > 1000000)
         throw Refusal();
      if ((updates & 127) == 0)
         check();
   }
   void exact(const Q &q)
   {
      if (++exactops > 1000000)
         throw Refusal();
      auto a = numerator(q);
      if (a < 0)
         a = -a;
      if ((a != 0 && boost::multiprecision::msb(a) > 8192) ||
          boost::multiprecision::msb(denominator(q)) > 8192)
         throw Refusal();
      if ((exactops & 127) == 0)
         check();
   }
};
inline Q value(const Problem &p, const std::vector<Q> &x)
{
   Q v(p.constant);
   for (int i = 0; i < p.n; ++i)
      v += Q(p.c[i]) * x[i] * x[i] + Q(p.e[i]) * x[i];
   for (const auto &e : p.edges)
   {
      Q d = x[e.i] - x[e.j];
      v += Q(e.w) * (d < 0 ? -d : d);
   }
   return v;
}
inline bool feasible(const Problem &p, const std::vector<Row> &rows, const std::vector<Q> &x)
{
   for (int i = 0; i < p.n; ++i)
      if (x[i] < Q(p.lo[i]) || x[i] > Q(p.hi[i]))
         return false;
   for (const auto &r : rows)
      if (x[r.t] - x[r.s] < Q(r.d))
         return false;
   return true;
}
/* Synchronous longest paths: a positive cycle is checked exactly, not in a tolerance. */
inline bool empty(const Problem &p, const std::vector<Row> &rows, Budget &budget)
{
   std::vector<Row> arcs(rows);
   for (int i = 0; i < p.n; ++i)
   {
      arcs.push_back({p.n, i, p.lo[i]});
      arcs.push_back({i, p.n, -p.hi[i]});
   }
   std::vector<Q> dist(p.n + 1, 0), next;
   for (int k = 0; k <= p.n; ++k)
   {
      next = dist;
      bool changed = false;
      for (const auto &r : arcs)
      {
         Q d = dist[r.s] + Q(r.d);
         budget.exact(d);
         if (d > next[r.t])
         {
            next[r.t] = d;
            changed = true;
         }
      }
      if (!changed)
         return false;
      dist.swap(next);
   }
   return true;
}
struct Convex
{
   std::vector<double> tau, mu, x;
   Q lower = 0;
   bool impossible = false;
};
inline Q dual(const Problem &p, const std::vector<Row> &rows, const Convex &a, Budget &budget)
{
   std::vector<Q> b(p.n);
   Q result(p.constant);
   for (size_t k = 0; k < p.edges.size(); ++k)
   {
      const auto &e = p.edges[k];
      double t = std::max(-e.w, std::min(e.w, a.tau[k]));
      if (!std::isfinite(t))
         throw Refusal();
      b[e.i] += Q(t);
      b[e.j] -= Q(t);
   }
   for (size_t k = 0; k < rows.size(); ++k)
   {
      const auto &r = rows[k];
      double m = std::max(0.0, a.mu[k]);
      if (!std::isfinite(m))
         throw Refusal();
      b[r.s] += Q(m);
      b[r.t] -= Q(m);
      result += Q(m) * Q(r.d);
   }
   for (int i = 0; i < p.n; ++i)
   {
      Q c(p.c[i]), e = Q(p.e[i]) + b[i], z = -e / (2 * c);
      z = std::max(Q(p.lo[i]), std::min(Q(p.hi[i]), z));
      result += c * z * z + e * z;
      budget.exact(result);
   }
   return result;
}
inline Convex solve(const Problem &p, const std::vector<Row> &rows, const Convex *parent, Budget &budget,
                    int sweeps = 32)
{
   budget.check();
   if (p.edges.size() > 240 || rows.size() > 240 || ++budget.qps > 512)
      throw Refusal();
   Convex a;
   if (empty(p, rows, budget))
   {
      a.impossible = true;
      return a;
   }
   a.tau = parent ? parent->tau : std::vector<double>(p.edges.size(), 0);
   a.mu = parent ? parent->mu : std::vector<double>();
   a.mu.resize(rows.size(), 0);
   a.x.resize(p.n);
   std::vector<double> b(p.n, 0);
   for (size_t k = 0; k < p.edges.size(); ++k)
   {
      const auto &e = p.edges[k];
      b[e.i] += a.tau[k];
      b[e.j] -= a.tau[k];
   }
   for (size_t k = 0; k < rows.size(); ++k)
   {
      const auto &r = rows[k];
      b[r.s] += a.mu[k];
      b[r.t] -= a.mu[k];
   }
   auto z = [&](int i, double bi)
   { return std::max(p.lo[i], std::min(p.hi[i], -(p.e[i] + bi) / (2 * p.c[i]))); };
   /* The derivative is nonincreasing piecewise affine. Its four clipping
    * breakpoints suffice; no optimizer result is trusted by dual(). */
   auto maximize = [&](int i, int j, double bi, double bj, double d, double low, double high)
   {
      budget.update();
      std::vector<double> ts{low};
      if (std::isfinite(high))
         ts.push_back(high);
      for (double t : {-2 * p.c[i] * p.lo[i] - p.e[i] - bi, -2 * p.c[i] * p.hi[i] - p.e[i] - bi,
                       2 * p.c[j] * p.lo[j] + p.e[j] + bj, 2 * p.c[j] * p.hi[j] + p.e[j] + bj})
         if (std::isfinite(t) && t >= low && t <= high)
            ts.push_back(t);
      std::sort(ts.begin(), ts.end());
      auto deriv = [&](double t) { return z(i, bi + t) - z(j, bj - t) + d; };
      if (deriv(low) <= 0)
         return low;
      for (size_t k = 1; k < ts.size(); ++k)
      {
         double l = ts[k - 1], h = ts[k], dl = deriv(l), dh = deriv(h);
         if (dh <= 0)
         {
            if (dl == dh)
               return l;
            return std::max(l, std::min(h, l + (h - l) * dl / (dl - dh)));
         }
      }
      if (std::isfinite(high))
         return high;
      /* A strict positive final derivative would mean an infeasible single
       * difference row. The exact graph test already excluded that case. */
      if (deriv(ts.back()) > 1e-10)
         throw Refusal();
      return ts.back();
   };
   for (int sweep = 0; sweep < sweeps; ++sweep)
   {
      for (size_t k = 0; k < p.edges.size(); ++k)
      {
         const auto &e = p.edges[k];
         double bi = b[e.i] - a.tau[k], bj = b[e.j] + a.tau[k];
         double t = maximize(e.i, e.j, bi, bj, 0, -e.w, e.w);
         a.tau[k] = t;
         b[e.i] = bi + t;
         b[e.j] = bj - t;
      }
      for (size_t k = 0; k < rows.size(); ++k)
      {
         const auto &r = rows[k];
         double bi = b[r.s] - a.mu[k], bj = b[r.t] + a.mu[k];
         double t = maximize(r.s, r.t, bi, bj, r.d, 0, INFINITY);
         a.mu[k] = t;
         b[r.s] = bi + t;
         b[r.t] = bj - t;
      }
   }
   for (int i = 0; i < p.n; ++i)
      a.x[i] = z(i, b[i]);
   a.lower = dual(p, rows, a, budget);
   return a;
}
/* Exact feasibility of stationarity is a small capacitated transshipment
 * problem. Lower-bounded tie flows encode [-w,w]; separation and bound flows
 * are nonnegative. The max-flow result is independently checked by dual(). */
struct Flow
{
   struct Arc
   {
      int to, rev;
      Q cap;
   };
   std::vector<std::vector<Arc>> g;
   explicit Flow(int n) : g(n) {}
   int add(int i, int j, const Q &cap)
   {
      int k = int(g[i].size()), r = int(g[j].size());
      g[i].push_back({j, r, cap});
      g[j].push_back({i, k, 0});
      return k;
   }
   Q send(int v, int t, Q f, std::vector<bool> &seen, Budget &budget)
   {
      if (v == t)
         return f;
      seen[v] = true;
      for (auto &a : g[v])
         if (a.cap > 0 && !seen[a.to])
         {
            Q got = send(a.to, t, std::min(f, a.cap), seen, budget);
            if (got > 0)
            {
               a.cap -= got;
               g[a.to][a.rev].cap += got;
               budget.exact(a.cap);
               return got;
            }
         }
      return 0;
   }
   bool run(int s, int t, Q needed, Budget &budget)
   {
      for (int k = 0; needed > 0 && k < 32768; ++k)
      {
         std::vector<bool> seen(g.size(), false);
         Q got = send(s, t, needed, seen, budget);
         if (got == 0)
            return false;
         needed -= got;
         budget.exact(needed);
      }
      return needed == 0;
   }
};
struct Polished
{
   std::vector<Q> point;
   Q optimum = 0;
   bool valid = false;
   std::vector<int> component;
   std::vector<Q> offset;
};
inline Polished polish(const Problem &p, const std::vector<Row> &rows, const std::vector<double> &proposal,
                       Budget &budget)
{
   for (double tol : {1e-4, 1e-6, 1e-8})
   {
      budget.check();
      int root = p.n;
      std::vector<int> par(p.n + 1);
      std::vector<Q> off(p.n + 1, 0);
      for (int i = 0; i <= p.n; ++i)
         par[i] = i;
      std::function<int(int)> find = [&](int i)
      {
         if (par[i] == i)
            return i;
         int old = par[i];
         par[i] = find(old);
         off[i] += off[old];
         return par[i];
      };
      bool consistent = true;
      auto join = [&](int i, int j, Q d)
      {
         int a = find(i), b = find(j);
         Q shift = d + off[i] - off[j];
         if (a == b)
         {
            if (shift != 0)
               consistent = false;
            return;
         }
         par[b] = a;
         off[b] = shift;
      };
      for (int i = 0; i < p.n; ++i)
      {
         if (std::abs(proposal[i] - p.lo[i]) < tol)
            join(root, i, Q(p.lo[i]));
         if (std::abs(proposal[i] - p.hi[i]) < tol)
            join(root, i, Q(p.hi[i]));
      }
      for (const auto &r : rows)
         if (std::abs(proposal[r.t] - proposal[r.s] - r.d) < tol)
            join(r.s, r.t, Q(r.d));
      for (const auto &e : p.edges)
         if (std::abs(proposal[e.i] - proposal[e.j]) < tol)
            join(e.i, e.j, 0);
      if (!consistent)
         continue;
      std::vector<Q> cc(p.n + 1), ee(p.n + 1), base(p.n + 1), x(p.n);
      for (int i = 0; i <= p.n; ++i)
         find(i);
      for (int i = 0; i < p.n; ++i)
      {
         cc[par[i]] += Q(p.c[i]);
         ee[par[i]] += 2 * Q(p.c[i]) * off[i] + Q(p.e[i]);
      }
      for (const auto &e : p.edges)
         if (par[e.i] != par[e.j])
         {
            Q t = proposal[e.i] > proposal[e.j] ? Q(e.w) : Q(-e.w);
            ee[par[e.i]] += t;
            ee[par[e.j]] -= t;
         }
      for (int i = 0; i <= p.n; ++i)
         if (par[i] == i)
            base[i] = i == par[root] ? -off[root] : (cc[i] > 0 ? Q(-ee[i] / (2 * cc[i])) : Q(0));
      for (int i = 0; i < p.n; ++i)
         x[i] = base[par[i]] + off[i];
      if (!feasible(p, rows, x))
         continue;
      std::vector<Q> h(p.n + 1), net(p.n + 1);
      for (int i = 0; i < p.n; ++i)
         h[i] = 2 * Q(p.c[i]) * x[i] + Q(p.e[i]);
      Q cap = 1;
      for (const auto &e : p.edges)
         cap += 2 * Q(e.w);
      for (int i = 0; i < p.n; ++i)
      {
         Q a = h[i];
         cap += a < 0 ? -a : a;
      }
      Flow f(p.n + 3);
      int src = p.n + 1, sink = p.n + 2;
      struct Handle
      {
         int s, k, t;
         Q low, capacity;
         int kind, index;
      };
      std::vector<Handle> handles;
      auto arc = [&](int s, int t, Q low, Q high, int kind, int index)
      {
         int k = f.add(s, t, high - low);
         net[s] += low;
         net[t] -= low;
         handles.push_back({s, k, t, low, high - low, kind, index});
      };
      std::vector<Q> tau(p.edges.size()), mu(rows.size(), 0);
      for (size_t k = 0; k < p.edges.size(); ++k)
      {
         const auto &e = p.edges[k];
         if (x[e.i] == x[e.j])
            arc(e.i, e.j, Q(-e.w), Q(e.w), 0, int(k));
         else
         {
            tau[k] = x[e.i] > x[e.j] ? Q(e.w) : Q(-e.w);
            h[e.i] += tau[k];
            h[e.j] -= tau[k];
         }
      }
      for (size_t k = 0; k < rows.size(); ++k)
      {
         const auto &r = rows[k];
         if (x[r.t] - x[r.s] == Q(r.d))
            arc(r.s, r.t, 0, cap, 1, int(k));
      }
      for (int i = 0; i < p.n; ++i)
      {
         if (x[i] == Q(p.lo[i]))
            arc(root, i, 0, cap, 2, i);
         if (x[i] == Q(p.hi[i]))
            arc(i, root, 0, cap, 2, i);
         h[root] -= h[i];
      }
      Q demand = 0;
      for (int i = 0; i <= p.n; ++i)
      {
         Q need = -h[i] - net[i];
         if (need > 0)
         {
            f.add(src, i, need);
            demand += need;
         }
         else if (need < 0)
            f.add(i, sink, -need);
      }
      if (!f.run(src, sink, demand, budget))
         continue;
      for (const auto &a : handles)
      {
         Q v = a.low + a.capacity - f.g[a.s][a.k].cap;
         if (a.kind == 0)
            tau[a.index] = v;
         else if (a.kind == 1)
            mu[a.index] = v;
      }
      /* Exact scalar minimization is the final authority, including all ties
       * and bounds. Do not trust the flow algorithm or active-set proposal. */
      std::vector<Q> b(p.n);
      Q lower(p.constant);
      for (size_t k = 0; k < p.edges.size(); ++k)
      {
         const auto &e = p.edges[k];
         if (tau[k] < Q(-e.w) || tau[k] > Q(e.w))
            throw Refusal();
         b[e.i] += tau[k];
         b[e.j] -= tau[k];
      }
      for (size_t k = 0; k < rows.size(); ++k)
      {
         const auto &r = rows[k];
         if (mu[k] < 0)
            throw Refusal();
         b[r.s] += mu[k];
         b[r.t] -= mu[k];
         lower += mu[k] * Q(r.d);
      }
      for (int i = 0; i < p.n; ++i)
      {
         Q z = -(Q(p.e[i]) + b[i]) / (2 * Q(p.c[i]));
         z = std::max(Q(p.lo[i]), std::min(Q(p.hi[i]), z));
         lower += Q(p.c[i]) * z * z + (Q(p.e[i]) + b[i]) * z;
         budget.exact(lower);
      }
      Q objective = value(p, x);
      if (lower != objective)
         continue;
      return {x, objective, true, par, off};
   }
   return {};
}
inline std::vector<double> rounded(const Problem &p, const std::vector<Row> &rows, const Polished &a)
{
   std::vector<double> x(p.n);
   for (int r = 0; r <= p.n; ++r)
   {
      bool has = false;
      double mag = 1;
      Q base;
      for (int i = 0; i < p.n; ++i)
         if (a.component[i] == r)
         {
            has = true;
            mag = std::max(mag, std::abs(finite(a.point[i])));
            base = a.point[i] - a.offset[i];
         }
      if (!has)
         continue;
      int exponent = std::ilogb(mag) - 50;
      double step = std::ldexp(1.0, exponent);
      Q t(std::nearbyint(finite(base) / step) * step);
      /* Fixed-bound components have their value anchored by vertex n. */
      if (a.component[p.n] == r)
         t = -a.offset[p.n];
      for (int i = 0; i < p.n; ++i)
         if (a.component[i] == r)
         {
            Q z = t + a.offset[i];
            x[i] = finite(z);
            if (Q(x[i]) != z)
               throw Refusal();
         }
   }
   std::vector<Q> q;
   for (double d : x)
      q.emplace_back(d);
   if (!feasible(p, rows, q))
      throw Refusal();
   return x;
}
struct Answer
{
   bool complete = false, haspoint = false;
   Q lower = 0, objective = 0;
   std::vector<double> point;
   int maps = 0, qps = 0;
};
inline Answer search(const Problem &p, Budget &budget)
{
   struct Node
   {
      std::vector<int> map;
      std::vector<Row> rows;
      Convex state;
      Q lower;
      int serial;
   };
   struct Compare
   {
      bool operator()(const Node &a, const Node &b) const
      {
         return a.lower == b.lower ? a.serial > b.serial : a.lower > b.lower;
      }
   };
   std::priority_queue<Node, std::vector<Node>, Compare> open;
   Answer out;
   Q upper;
   bool have = false;
   std::vector<Q> terminal;
   int serial = 0;
   Node current;
   bool active = false;
   try
   {
      current.map.resize(p.groups.size(), -1);
      current.state = solve(p, {}, nullptr, budget, 32);
      if (current.state.impossible)
         return out;
      current.lower = current.state.lower;
      current.serial = serial++;
      open.push(current);
      out.lower = current.lower;
      while (!open.empty())
      {
         budget.check();
         current = open.top();
         open.pop();
         active = true;
         if (have && current.lower >= upper)
         {
            active = false;
            continue;
         }
         if (++out.maps > 4096)
            throw Refusal();
         int branch = -1;
         double worst = 0;
         for (size_t g = 0; g < p.groups.size(); ++g)
            if (current.map[g] < 0)
            {
               double overlap = INFINITY;
               for (const auto &r : p.groups[g])
                  overlap = std::min(overlap, r.d - current.state.x[r.t] + current.state.x[r.s]);
               if (overlap > worst + 1e-8)
               {
                  worst = overlap;
                  branch = int(g);
               }
            }
         if (branch < 0)
         {
            auto leaf = polish(p, current.rows, current.state.x, budget);
            if (!leaf.valid)
            {
               current.state = solve(p, current.rows, &current.state, budget, 128);
               current.lower = std::max(current.lower, current.state.lower);
               leaf = polish(p, current.rows, current.state.x, budget);
            }
            if (leaf.valid)
            {
               std::vector<Row> all = current.rows;
               bool layout = true;
               for (const auto &g : p.groups)
               {
                  bool ok = false;
                  for (const auto &r : g)
                     if (leaf.point[r.t] - leaf.point[r.s] >= Q(r.d))
                     {
                        all.push_back(r);
                        ok = true;
                        break;
                     }
                  if (!ok)
                  {
                     layout = false;
                     break;
                  }
               }
               if (layout)
               {
                  auto x = rounded(p, all, leaf);
                  std::vector<Q> q;
                  for (double d : x)
                     q.emplace_back(d);
                  Q v = value(p, q);
                  if (!have || v < upper)
                  {
                     have = true;
                     upper = v;
                     out.point = x;
                     out.objective = v;
                     out.haspoint = true;
                  }
                  terminal.push_back(leaf.optimum);
                  active = false;
                  continue;
               }
            }
            for (size_t g = 0; g < p.groups.size(); ++g)
               if (current.map[g] < 0)
               {
                  branch = int(g);
                  break;
               }
            if (branch < 0)
            {
               terminal.push_back(current.lower);
               active = false;
               continue;
            }
         }
         /* Keep parent active until all four covering children are inserted.
          * On interruption its bound covers every uncreated child. */
         for (int k = 0; k < 4; ++k)
         {
            Node child;
            child.map = current.map;
            child.map[branch] = k;
            child.rows = current.rows;
            child.rows.push_back(p.groups[branch][k]);
            if (k >= 2)
            {
               auto a = p.groups[branch][0], b = p.groups[branch][1];
               a.d = -a.d;
               b.d = -b.d;
               child.rows.push_back(a);
               child.rows.push_back(b);
            }
            child.state = solve(p, child.rows, &current.state, budget, 8);
            if (child.state.impossible)
               continue;
            child.lower = std::max(current.lower, child.state.lower);
            child.serial = serial++;
            if (!have || child.lower < upper)
               open.push(std::move(child));
         }
         active = false;
      }
      out.complete = have;
   }
   catch (const Refusal &)
   {
   }
   bool bound = false;
   Q lower;
   auto include = [&](const Q &v)
   {
      if (!bound || v < lower)
      {
         lower = v;
         bound = true;
      }
   };
   if (have)
      include(upper);
   if (active)
      include(current.lower);
   while (!open.empty())
   {
      include(open.top().lower);
      open.pop();
   }
   for (const auto &v : terminal)
      include(v);
   if (bound)
      out.lower = lower;
   else
      out.complete = false;
   out.qps = budget.qps;
   return out;
}
} // namespace rectanglelayouts
#endif
