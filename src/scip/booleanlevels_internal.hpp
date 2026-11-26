/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#ifndef SCIP_BOOLEANLEVELS_INTERNAL_HPP
#define SCIP_BOOLEANLEVELS_INTERNAL_HPP
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <functional>
#include <limits>
#include <numeric>
#include <queue>
#include <stdexcept>
#include <vector>

namespace scip_booleanlevels
{
struct Refusal : std::runtime_error
{
   using std::runtime_error::runtime_error;
};
struct Edge
{
   int u, v;
   int64_t cost;
};
struct Problem
{
   std::vector<int64_t> fields;
   std::vector<Edge> edges;
};
/* Storage caps of the level search. The default is 1 GiB. The optional large cap
 * is 2000 MiB, one eighth of a 16000 MB memory limit without rounding to a power of
 * two. The metadata reserve stays 64 MiB under both caps. */
constexpr uint64_t defaultLevelBytes = uint64_t(1) << 30;
constexpr uint64_t largeLevelBytes = uint64_t(2000) << 20;
struct Limits
{
   uint64_t bytes = defaultLevelBytes;
   uint64_t metadata = uint64_t(1) << 26;
   uint64_t detection = 2000000;
   double seconds = 300;
};
struct Profile
{
   unsigned width = 0;
   uint64_t trace = 0, visits = 0;
};
struct Result
{
   int64_t value;
   std::vector<unsigned char> point;
   unsigned width;
   bool flip;
   uint64_t bytes;
};
using Graph = std::vector<std::vector<int>>;
inline uint64_t power(unsigned n)
{
   if (n >= 60)
      throw Refusal("table dimension");
   return uint64_t(1) << n;
}
inline void charge(uint64_t &left, uint64_t n = 1)
{
   if (n > left)
      throw Refusal("detector budget");
   left -= n;
}
inline std::vector<int> distances(const Graph &g, const std::vector<int> &seeds, uint64_t &budget)
{
   std::vector<int> d(g.size(), -1);
   std::queue<int> q;
   for (int v : seeds)
   {
      d[v] = 0;
      q.push(v);
   }
   while (!q.empty())
   {
      int v = q.front();
      q.pop();
      for (int u : g[v])
      {
         charge(budget);
         if (d[u] < 0)
         {
            d[u] = d[v] + 1;
            q.push(u);
         }
      }
   }
   return d;
}
inline std::vector<std::vector<int>> levels(const Graph &g, uint64_t &budget)
{
   if (g.size() < 2)
      throw Refusal("no interaction");
   size_t degree = g[0].size();
   for (auto &a : g)
      degree = std::min(degree, a.size());
   std::vector<int> ends;
   for (size_t i = 0; i < g.size(); ++i)
      if (g[i].size() == degree)
         ends.push_back(int(i));
   auto d = distances(g, {ends[0]}, budget);
   if (std::find(d.begin(), d.end(), -1) != d.end())
      throw Refusal("disconnected");
   int far = ends[0];
   for (int v : ends)
      if (d[v] > d[far])
         far = v;
   auto e = distances(g, {far}, budget);
   std::vector<int> seeds;
   for (int v : ends)
      if (d[v] < e[v])
         seeds.push_back(v);
   if (seeds.empty())
      seeds.push_back(ends[0]);
   auto layer = distances(g, seeds, budget);
   std::vector<std::vector<int>> result(*std::max_element(layer.begin(), layer.end()) + 1);
   for (size_t i = 0; i < g.size(); ++i)
   {
      result[layer[i]].push_back(int(i));
      int before = 0, after = 0;
      for (int j : g[i])
      {
         charge(budget);
         if (std::abs(layer[i] - layer[j]) != 1)
            throw Refusal("internal or skipping edge");
         if (layer[j] < layer[i])
            ++before;
         else
            ++after;
      }
      if (before > 2 || after > 2)
         throw Refusal("thick slot");
   }
   return result;
}
inline std::vector<int> closing(const Graph &g, const std::vector<std::vector<int>> &layers,
                                uint64_t &budget)
{
   std::vector<int> order = layers[0];
   for (size_t t = 1; t < layers.size(); ++t)
   {
      charge(budget, g.size() * 3);
      std::vector<unsigned char> side(g.size(), 0), seen(g.size(), 0);
      for (int v : layers[t - 1])
         side[v] = 1;
      for (int v : layers[t])
         side[v] = 2;
      Graph slot(g.size());
      for (size_t v = 0; v < g.size(); ++v)
         if (side[v])
            for (int u : g[v])
            {
               charge(budget);
               if (side[u] && side[u] != side[v])
                  slot[v].push_back(u);
            }
      struct Component
      {
         int surplus, first;
         std::vector<int> vertices;
      };
      std::vector<Component> comps;
      for (size_t root = 0; root < g.size(); ++root)
         if (side[root] && !seen[root])
         {
            Component c{0, int(root), {}};
            std::vector<int> todo{int(root)};
            seen[root] = 1;
            for (size_t j = 0; j < todo.size(); ++j)
            {
               int v = todo[j];
               c.vertices.push_back(v);
               c.surplus += side[v] == 2 ? 1 : -1;
               for (int u : slot[v])
                  if (!seen[u])
                  {
                     seen[u] = 1;
                     todo.push_back(u);
                  }
            }
            comps.push_back(std::move(c));
         }
      std::sort(
          comps.begin(), comps.end(), [](const Component &a, const Component &b)
          { return std::make_pair(a.surplus, a.first) < std::make_pair(b.surplus, b.first); });
      std::fill(seen.begin(), seen.end(), 0);
      for (auto &c : comps)
      {
         int start = -1;
         for (int v : c.vertices)
            if (slot[v].size() < 2 && side[v] == 1 && (start < 0 || v < start))
               start = v;
         if (start < 0)
            for (int v : c.vertices)
               if (slot[v].size() < 2 && (start < 0 || v < start))
                  start = v;
         if (start < 0)
            start = *std::min_element(c.vertices.begin(), c.vertices.end());
         int v = start;
         while (v >= 0 && !seen[v])
         {
            seen[v] = 1;
            if (side[v] == 2)
               order.push_back(v);
            int next = -1;
            for (int u : slot[v])
               if (!seen[u] && (next < 0 || u < next))
                  next = u;
            v = next;
         }
      }
   }
   if (order.size() != g.size())
      throw Refusal("order coverage");
   return order;
}
inline Profile profile(const Graph &g, const std::vector<int> &order, uint64_t &budget)
{
   const int n = int(g.size());
   std::vector<int> pos(n, -1), last(n), active;
   for (int i = 0; i < n; ++i)
   {
      int v = order.at(i);
      if (v < 0 || v >= n || pos[v] >= 0)
         throw Refusal("order permutation");
      pos[v] = i;
   }
   for (int v = 0; v < n; ++v)
   {
      last[v] = pos[v];
      for (int u : g[v])
         last[v] = std::max(last[v], pos[u]);
   }
   Profile p;
   for (int i = 0; i < n; ++i)
   {
      active.push_back(order[i]);
      unsigned dim = unsigned(active.size());
      uint64_t f = power(dim);
      charge(budget, active.size());
      active.erase(
          std::remove_if(active.begin(), active.end(), [&](int v) { return last[v] <= i; }),
          active.end());
      p.width = std::max(p.width, unsigned(active.size()));
      uint64_t bits = f - power(unsigned(active.size()));
      if (p.trace > std::numeric_limits<uint64_t>::max() - bits ||
          p.visits > std::numeric_limits<uint64_t>::max() - f)
         throw Refusal("count overflow");
      p.trace += bits;
      p.visits += f;
   }
   if (p.visits != 2 * p.trace)
      throw Refusal("profile identity");
   return p;
}
inline uint64_t readbits(const std::vector<uint64_t> &bits, uint64_t offset, unsigned count)
{
   if (!count)
      return 0;
   unsigned shift = unsigned(offset % 64);
   uint64_t v = bits.at(offset / 64) >> shift;
   if (shift + count > 64)
      v |= bits.at(offset / 64 + 1) << (64 - shift);
   return v & (power(count) - 1);
}
inline void writebits(std::vector<uint64_t> &bits, uint64_t offset, unsigned count, uint64_t value)
{
   if (!count)
      return;
   unsigned shift = unsigned(offset % 64);
   uint64_t mask = power(count) - 1;
   bits.at(offset / 64) = (bits.at(offset / 64) & ~(mask << shift)) | ((value & mask) << shift);
   if (shift + count > 64)
   {
      unsigned rest = shift + count - 64;
      uint64_t m = power(rest) - 1;
      bits.at(offset / 64 + 1) = (bits.at(offset / 64 + 1) & ~m) | ((value >> (64 - shift)) & m);
   }
}
inline uint64_t canonical(uint64_t bits, unsigned n, bool flip)
{
   if (!n)
      return 0;
   if (!flip)
      return bits;
   uint64_t mask = power(n - 1) - 1;
   return (bits & mask) ^ ((bits >> (n - 1)) ? mask : 0);
}
struct Progress
{
   std::chrono::steady_clock::time_point began;
   double seconds;
   const std::function<bool()> &stop;
   bool check()
   {
      double elapsed =
          std::chrono::duration<double>(std::chrono::steady_clock::now() - began).count();
      if (stop() || elapsed >= seconds)
         return false;
      return true;
   }
};

struct Trace
{
   std::vector<int> kept, left;
   uint64_t offset;
   unsigned count;
};
template <class Cost>
inline std::pair<int64_t, std::vector<unsigned char>>
pass(const Problem &p, const Graph &g, const std::vector<int> &order, bool flip, int scale,
     bool gauge, bool recover, Progress &progress, uint64_t tracebound, unsigned width)
{
   const int n = int(g.size());
   std::vector<int> position(n), last(n), active;
   for (int i = 0; i < n; ++i)
      position[order[i]] = i;
   struct Term
   {
      int vertex;
      int64_t cost;
   };
   std::vector<std::vector<Term>> incoming(n);
   int64_t range = 0;
   for (auto h : p.fields)
      range += std::abs(h) * scale;
   for (auto &e : p.edges)
   {
      range += std::abs(e.cost) * scale;
      int earlier = position[e.u] < position[e.v] ? e.u : e.v, later = earlier == e.u ? e.v : e.u;
      int sign = gauge && ((e.u == 0) != (e.v == 0)) ? -1 : 1;
      incoming[later].push_back({earlier, e.cost * scale * sign});
   }
   for (int v = 0; v < n; ++v)
   {
      last[v] = position[v];
      for (int u : g[v])
         last[v] = std::max(last[v], position[u]);
   }
   const uint64_t maxsize = power(width - (flip ? 1 : 0));
   std::vector<Cost> old(maxsize), next(maxsize);
   old[0] = 0;
   std::vector<uint64_t> bits(recover ? (tracebound + 63) / 64 : 0, 0);
   std::vector<Trace> traces;
   uint64_t offset = 0;
   for (int step = 0; step < n; ++step)
   {
      if (!progress.check())
         throw Refusal("deadline or throughput projection");
      int v = order[step];
      unsigned previous = unsigned(active.size());
      std::vector<int> ext = active;
      ext.push_back(v);
      std::vector<int> kept, left;
      std::vector<unsigned> tokeep(ext.size()), toleft(ext.size());
      for (unsigned i = 0; i < ext.size(); ++i)
         if (last[ext[i]] > step)
         {
            tokeep[i] = unsigned(kept.size());
            kept.push_back(ext[i]);
         }
         else
         {
            toleft[i] = unsigned(left.size());
            left.push_back(ext[i]);
         }
      const unsigned nk = unsigned(kept.size()), nl = unsigned(left.size()),
                     count = nk ? nl : nl - unsigned(flip);
      const uint64_t size = nk ? power(nk - unsigned(flip)) : 1;
      std::fill(next.begin(), next.begin() + size, Cost(range));
      if (recover)
      {
         uint64_t need = size * count;
         if (need > tracebound - offset)
            throw Refusal("trace budget");
         traces.push_back({kept, left, offset, count});
      }
      std::vector<uint64_t> keepbit(ext.size(), 0), leftbit(ext.size(), 0);
      for (unsigned i = 0; i < ext.size(); ++i)
         if (last[ext[i]] > step)
            keepbit[i] = power(tokeep[i]);
         else
            leftbit[i] = power(toleft[i]);
      std::vector<std::pair<unsigned, int64_t>> terms;
      for (auto &term : incoming[v])
      {
         auto it = std::find(active.begin(), active.end(), term.vertex);
         if (it == active.end())
            throw Refusal("missing live scope");
         terms.push_back({unsigned(it - active.begin()), term.cost});
      }
      int64_t field = p.fields[v] * scale * (gauge && v == 0 ? -1 : 1);
      const uint64_t visits = power(unsigned(ext.size()) - unsigned(flip)),
                     oldmask = power(previous) - 1;
      uint64_t gray = 0, keep = 0, leave = 0;
      for (uint64_t j = 0; j < visits; ++j)
      {
         if (j)
         {
            unsigned changed = unsigned(__builtin_ctzll(j));
            gray ^= power(changed);
            keep ^= keepbit[changed];
            leave ^= leftbit[changed];
         }
         if ((j & 4095) == 0)
         {
            if (!progress.check())
               throw Refusal("deadline or throughput projection");
         }
         int64_t sign = (gray >> previous) & 1 ? 1 : -1;
         int64_t local = field * sign;
         for (auto &term : terms)
            local += term.second * sign * (((gray >> term.first) & 1) ? 1 : -1);
         int64_t value = int64_t(old[canonical(gray & oldmask, previous, flip)]) + local;
         if (value < -range || value > range)
            throw Refusal("cost range");
         uint64_t index = canonical(keep, nk, flip);
         uint64_t choice = leave;
         if (flip && nk && (keep >> (nk - 1)))
            choice ^= power(nl) - 1;
         if (value < int64_t(next[index]) ||
             (recover && value == int64_t(next[index]) &&
              choice < readbits(bits, offset + index * count, count)))
         {
            next[index] = Cost(value);
            if (recover)
               writebits(bits, offset + index * count, count, choice);
         }
      }
      if (recover)
         offset += size * count;
      old.swap(next);
      active = std::move(kept);
   }
   std::vector<unsigned char> point(n, 0);
   if (recover)
      for (auto it = traces.rbegin(); it != traces.rend(); ++it)
      {
         uint64_t state = 0;
         for (unsigned j = 0; j < it->kept.size(); ++j)
            state |= uint64_t(point[it->kept[j]]) << j;
         bool invert = flip && !it->kept.empty() && (state >> (it->kept.size() - 1));
         uint64_t choice = readbits(
             bits, it->offset + canonical(state, unsigned(it->kept.size()), flip) * it->count,
             it->count);
         if (invert)
            choice ^= power(unsigned(it->left.size())) - 1;
         for (unsigned j = 0; j < it->left.size(); ++j)
            point[it->left[j]] = unsigned((choice >> j) & 1);
      }
   return {int64_t(old[0]), std::move(point)};
}
/* Static admission: the storage of a search with table entries of `entry` bytes,
 * or a refusal when storage or work (l1 + l2 trace visits) exceeds the cap. */
inline uint64_t admit(unsigned entry, unsigned width, bool flip, uint64_t l1, uint64_t l2,
                      const Limits &limits)
{
   uint64_t memory =
       2 * entry * power(width - unsigned(flip)) + (l1 + 63) / 64 * 8 + limits.metadata;
   if (limits.metadata >= limits.bytes || memory > limits.bytes ||
       l1 + l2 > 8 * (limits.bytes - limits.metadata))
      throw Refusal("memory or work budget");
   return memory;
}
inline Result minimize(const Problem &p, const std::function<bool()> &stop,
                       const Limits &limits = Limits(), bool *admitted = nullptr)
{
   auto began = std::chrono::steady_clock::now();
   auto stopped = [&]()
   {
      return stop() ||
             std::chrono::duration<double>(std::chrono::steady_clock::now() - began).count() >=
                 limits.seconds;
   };
   const size_t n = p.fields.size();
   if (n < 2 || n > 40000 || p.edges.empty() || p.edges.size() > 40000)
      throw Refusal("source size");
   uint64_t budget = limits.detection;
   Graph g(n);
   int64_t range = 0;
   bool flip = true;
   for (auto h : p.fields)
   {
      if (h == std::numeric_limits<int64_t>::min() || std::abs(h) > INT32_MAX / 3)
         throw Refusal("field range");
      range += std::abs(h);
      flip = flip && h == 0;
   }
   std::vector<std::pair<int, int>> scopes;
   for (auto &e : p.edges)
   {
      charge(budget);
      if (e.u < 0 || e.v <= e.u || size_t(e.v) >= n || !e.cost ||
          e.cost == std::numeric_limits<int64_t>::min() || std::abs(e.cost) > INT32_MAX / 3)
         throw Refusal("edge scope or range");
      scopes.push_back({e.u, e.v});
      g[e.u].push_back(e.v);
      g[e.v].push_back(e.u);
      range += std::abs(e.cost);
   }
   std::sort(scopes.begin(), scopes.end());
   if (std::adjacent_find(scopes.begin(), scopes.end()) != scopes.end())
      throw Refusal("duplicate edge");
   if (range > INT32_MAX / 3)
      throw Refusal("table range");
   for (auto &a : g)
      std::sort(a.begin(), a.end());
   auto partition = levels(g, budget);
   auto order = closing(g, partition, budget);
   std::reverse(partition.begin(), partition.end());
   auto reverse = closing(g, partition, budget);
   Profile first = profile(g, order, budget), second = profile(g, reverse, budget);
   unsigned width = std::max(first.width, second.width);
   if (width >= 30)
      throw Refusal("width budget");
   uint64_t l1 = flip ? (first.trace - 1) / 2 : first.trace,
            l2 = flip ? (second.trace - 1) / 2 : second.trace;
   unsigned bytes = 3 * range <= INT16_MAX ? 2 : 4;
   uint64_t memory = admit(bytes, width, flip, l1, l2, limits);
   if (admitted)
      *admitted = true;
   if (stopped())
      throw Refusal("deadline");
   // Admission is determined above by integer work and storage. Elapsed
   // throughput never changes it; the clock only aborts incomplete work.
   Progress progress{began, limits.seconds, stop};
   auto value = bytes == 2 ? pass<int16_t>(p, g, order, flip, 1, false, true, progress, l1, width)
                           : pass<int32_t>(p, g, order, flip, 1, false, true, progress, l1, width);
   auto verify = bytes == 2
                     ? pass<int16_t>(p, g, reverse, flip, 3, true, false, progress, 0, width)
                     : pass<int32_t>(p, g, reverse, flip, 3, true, false, progress, 0, width);
   if (verify.first != 3 * value.first)
      throw Refusal("second pass mismatch");
   int64_t actual = 0;
   for (size_t i = 0; i < n; ++i)
      actual += p.fields[i] * (value.second[i] ? 1 : -1);
   for (auto &e : p.edges)
      actual += e.cost * (value.second[e.u] ? 1 : -1) * (value.second[e.v] ? 1 : -1);
   if (actual != value.first || stopped())
      throw Refusal("attainer mismatch or deadline");
   return {value.first, std::move(value.second), first.width, flip, memory};
}
} // namespace scip_booleanlevels
#endif
