/* Exact station-pattern certificates. SPDX-License-Identifier: Apache-2.0 */
#ifndef SCIP_SHARED_SERVICE_MODELS_HPP
#define SCIP_SHARED_SERVICE_MODELS_HPP
#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <chrono>
#include <cmath>
#include <functional>
#include <iterator>
#include <limits>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

namespace service_models {
using Q = boost::multiprecision::cpp_rational;
using Z = boost::multiprecision::cpp_int;
struct Refuse : std::runtime_error {
   using std::runtime_error::runtime_error;
};
inline void require(bool b, const char *why) {
   if (!b)
      throw Refuse(why);
}
inline double asDouble(const Q &q) {
   double d = q.convert_to<double>();
   require(std::isfinite(d), "conversion");
   return d;
}
inline double down(const Q &q) {
   double d = asDouble(q);
   if (Q(d) > q)
      d = std::nextafter(d, -INFINITY);
   require(std::isfinite(d) && Q(d) <= q, "outward-conversion");
   return d;
}
inline Z gcd(Z a, Z b) {
   if (a < 0)
      a = -a;
   while (b != 0) {
      Z r = a % b;
      a = b;
      b = r;
   }
   return a;
}
inline Z lcm(const Z &a, const Z &b) { return a / gcd(a, b) * b; }
struct Work {
   std::chrono::steady_clock::time_point end;
   long long nodes = 0, limit = 2000000;
   long long setup = 0, setupLimit = 2000000;
   // The work budget (presolving/sharedservicemodels/workbudget): `end` is only the solve's
   // time limit, retained patterns count by their own storage, the proposal pool's best
   // cover seeds the upper bound, and cover nodes also pay for the candidates they scan.
   bool sized = false;
   size_t bytes = 0;
   void charge(size_t count = 1) {
      require(count <= (size_t)setupLimit && setup <= setupLimit - (long long)count,
              "setup-budget");
      setup += count;
      check();
   }
   void tick(long long count = 1) {
      long long before = nodes;
      nodes += count;
      if (nodes > limit)
         throw Refuse("node-budget");
      if (((before ^ nodes) & ~127LL) != 0 && std::chrono::steady_clock::now() >= end)
         throw Refuse("deadline");
   }
   void check() {
      if (std::chrono::steady_clock::now() >= end)
         throw Refuse("deadline");
   }
};
struct Mode {
   Q K, b, c, alpha, M, upper;
   int y = -1, t = -1;
};
struct Station {
   Q F, lo, hi;
   bool finitehi = false;
   int service = -1;
   std::vector<Q> d, a;
   std::vector<int> z;
   std::vector<Mode> modes;
};
struct Model {
   int items = 0;
   Q offset = 0;
   std::vector<Station> stations;
};
struct Pattern {
   int station = 0, mode = -1;
   std::vector<int> items;
   Q cost;
   bool operator<(const Pattern &p) const {
      if (station != p.station)
         return station < p.station;
      if (mode != p.mode)
         return mode < p.mode;
      return items < p.items;
   }
};
inline Q load(const Station &s, const std::vector<int> &items) {
   Q d = 0;
   for (int i : items)
      d += s.d[i];
   return d;
}
inline bool value(const Station &s, int mode, const std::vector<int> &items, Q &cost) {
   cost = 0;
   for (int i : items)
      cost += s.a[i];
   if (mode < 0) {
      if (!items.empty())
         return false;
      cost += s.F * s.lo;
      return true;
   }
   const auto &m = s.modes[mode];
   Q D = load(s, items), C = m.K * m.alpha;
   if (D >= C || D > m.K * m.M || D > m.K * m.upper)
      return false;
   Q service = std::max(s.lo, Q(m.c * D / (C - D)));
   if (s.finitehi && service > s.hi)
      return false;
   cost += m.b + s.F * service;
   return true;
}
// A fixed envelope covers simultaneous pattern copies, reduced costs, set
// nodes and item incidence. Reserve the other half for source data/supports.
inline void retention(size_t count, int items) {
   size_t per = 4 * (4096 + sizeof(int) * (size_t)items);
   require(count <= 100000 && count <= (128 * 1024 * 1024) / per, "retention-budget");
}
inline Pattern pattern(const Model &m, int j, int k, std::vector<int> items) {
   std::sort(items.begin(), items.end());
   Pattern p{j, k, items, 0};
   require(value(m.stations[j], k, items, p.cost), "infeasible-pattern");
   Z num = numerator(p.cost);
   if (num < 0)
      num = -num;
   require((num == 0 || boost::multiprecision::msb(num) < 8192) &&
               boost::multiprecision::msb(denominator(p.cost)) < 8192,
           "pattern-bits");
   return p;
}
// The work budget counts each retained pattern by its own storage instead of
// the fixed 4 KiB per copy of retention(): the item list and the two cost
// integers, at most 1 KiB each by pattern(), plus allocation overhead. Four
// copies of everything retained must still fit the same 128 MiB half envelope.
inline size_t footprint(const Pattern &p) {
   auto bytes = [](Z z) {
      if (z < 0)
         z = -z;
      return z == 0 ? size_t(0) : (size_t)boost::multiprecision::msb(z) / 8 + 1;
   };
   return sizeof(Pattern) + sizeof(int) * p.items.size() + bytes(numerator(p.cost)) +
          bytes(denominator(p.cost)) + 64;
}
// Check the storage of `count` retained patterns, the last of which is `added`.
inline void retain(Work &work, size_t count, int items, const Pattern &added) {
   if (!work.sized) {
      retention(count, items);
      return;
   }
   require(count <= 100000, "retention-budget");
   work.bytes += footprint(added);
   require(4 * work.bytes <= 128 * 1024 * 1024, "retention-budget");
}
inline Q reduced(const Pattern &p, const std::vector<Q> &prices) {
   Q q = p.cost;
   for (int i : p.items)
      q -= prices[i];
   return q;
}
inline std::vector<Pattern> greedy(const Model &m, Work &work) {
   std::vector<Pattern> answer;
   for (int j = 0; j < (int)m.stations.size(); ++j)
      answer.push_back(pattern(m, j, -1, {}));
   std::vector<int> order(m.items);
   std::iota(order.begin(), order.end(), 0);
   std::sort(order.begin(), order.end(),
             [&](int a, int b) { return m.stations[0].d[a] > m.stations[0].d[b]; });
   for (int i : order) {
      bool found = false;
      Q best;
      Pattern take;
      for (int j = 0; j < (int)m.stations.size(); ++j) {
         auto items = answer[j].items;
         items.push_back(i);
         for (int k = 0; k < (int)m.stations[j].modes.size(); ++k) {
            work.tick();
            Q c;
            if (!value(m.stations[j], k, items, c))
               continue;
            Q delta = c - answer[j].cost;
            if (!found || delta < best) {
               found = true;
               best = delta;
               take = pattern(m, j, k, items);
            }
         }
      }
      require(found, "greedy-cover");
      answer[take.station] = take;
   }
   return answer;
}

// Proposals are deliberately separate from exact pruning. A floating LP or
// fill never establishes a lower bound or removes a feasible configuration.
inline Pattern propose(const Model &model, int j, const std::vector<double> &pi, Work &work) {
   const auto &s = model.stations[j];
   Pattern best = pattern(model, j, -1, {});
   double incumbent = asDouble(best.cost);
   for (int mode = 0; mode < (int)s.modes.size(); ++mode) {
      const auto &m = s.modes[mode];
      int n = model.items;
      work.charge((size_t)n * 72 + 32);
      double C = asDouble(m.K * m.alpha), F = asDouble(s.F * m.c), b = asDouble(m.b),
             floor = asDouble(s.F * s.lo);
      std::vector<int> order(n);
      std::iota(order.begin(), order.end(), 0);
      std::sort(order.begin(), order.end(), [&](int a, int b) {
         return (asDouble(s.a[a]) - pi[a]) / asDouble(s.d[a]) <
                (asDouble(s.a[b]) - pi[b]) / asDouble(s.d[b]);
      });
      const int H = 24;
      std::vector<double> slope(H), constant(H), suffix((n + 1) * H, 0);
      for (int h = 0; h < H; ++h) {
         double x = C * (1 - std::pow(.5, h / 4.));
         double g = F * C / ((C - x) * (C - x)), v = F * x / (C - x);
         if (v < floor) {
            v = floor;
            g = 0;
         }
         slope[h] = g;
         constant[h] = v - g * x;
         for (int k = n - 1; k >= 0; --k) {
            int i = order[k];
            suffix[k * H + h] = suffix[(k + 1) * H + h] +
                                std::min(0., asDouble(s.a[i]) - pi[i] + g * asDouble(s.d[i]));
         }
      }
      std::vector<int> chosen;
      std::function<void(int, double, double)> walk = [&](int k, double D, double q) {
         work.tick();
         if (D >= C)
            return;
         double bound = -INFINITY;
         for (int h = 0; h < H; ++h)
            bound = std::max(bound, b + q + constant[h] + slope[h] * D + suffix[k * H + h]);
         if (bound > incumbent + 1e-7)
            return;
         if (k == n) {
            Q c;
            if (value(s, mode, chosen, c)) {
               double v = asDouble(c);
               for (int i : chosen)
                  v -= pi[i];
               if (v < incumbent) {
                  incumbent = v;
                  best = pattern(model, j, mode, chosen);
               }
            }
            return;
         }
         int i = order[k];
         chosen.push_back(i);
         walk(k + 1, D + asDouble(s.d[i]), q + asDouble(s.a[i]) - pi[i]);
         chosen.pop_back();
         walk(k + 1, D, q);
      };
      walk(0, 0, 0);
   }
   return best;
}

struct Support {
   Z denominator, constant;
   std::vector<Z> terms, suffix;
};
inline Support support(const Station &s, const Mode &m, const std::vector<Q> &pi,
                       const std::vector<int> &order, const Q &x, Work &work) {
   work.charge(3 * order.size() + 4);
   Q C = m.K * m.alpha;
   require(x >= 0 && x < C, "anchor");
   Q g = s.F * m.c * C / ((C - x) * (C - x));
   Q v = s.F * m.c * x / (C - x);
   if (v < s.F * s.lo) {
      v = s.F * s.lo;
      g = 0;
   }
   Q a = m.b + v - g * x;
   std::vector<Q> terms;
   Z den = denominator(a);
   for (int i : order) {
      work.charge();
      terms.push_back(s.a[i] - pi[i] + g * s.d[i]);
      den = lcm(den, denominator(terms.back()));
   }
   require(boost::multiprecision::msb(den) < 4096, "support-bits");
   Support result;
   result.denominator = den;
   result.constant = numerator(a) * (den / denominator(a));
   for (const Q &t : terms) {
      work.charge();
      result.terms.push_back(numerator(t) * (den / denominator(t)));
   }
   work.charge(terms.size() + 1);
   result.suffix.assign(terms.size() + 1, 0);
   for (int k = (int)terms.size() - 1; k >= 0; --k) {
      work.charge();
      result.suffix[k] = result.suffix[k + 1] + std::min(Z(0), result.terms[k]);
   }
   return result;
}
// Complete exact pricing/listing. Every prune is an integer comparison of a
// rational support with the exact threshold. Loads and all leaf costs are exact.
inline Q exactPrice(const Model &model, int j, const std::vector<Q> &pi, Work &work,
                    const Q *threshold = nullptr, std::vector<Pattern> *list = nullptr) {
   const auto &s = model.stations[j];
   Q best = s.F * s.lo;
   if (list && best < *threshold)
      list->push_back(pattern(model, j, -1, {}));
   for (int mode = 0; mode < (int)s.modes.size(); ++mode) {
      const auto &m = s.modes[mode];
      int n = model.items;
      work.charge((size_t)n * 72 + 32);
      work.check();
      require((size_t)n * 24 * 2 * 544 < 256 * 1024 * 1024, "storage-budget");
      Q C = m.K * m.alpha;
      std::vector<int> order(n);
      std::iota(order.begin(), order.end(), 0);
      std::sort(order.begin(), order.end(), [&](int a, int b) {
         return (s.a[a] - pi[a]) * s.d[b] < (s.a[b] - pi[b]) * s.d[a];
      });
      std::vector<Support> supports;
      for (int h = 0; h < 24; ++h) {
         work.check();
         double x = asDouble(C) * (1 - std::pow(.5, h / 4.));
         if (Q(x) < C)
            supports.push_back(support(s, m, pi, order, Q(x), work));
      }
      Z loadDen = denominator(C);
      for (const Q &d : s.d) {
         work.charge();
         loadDen = lcm(loadDen, denominator(d));
      }
      std::vector<Z> weights;
      for (int i : order) {
         work.charge();
         weights.push_back(numerator(s.d[i]) * (loadDen / denominator(s.d[i])));
      }
      Z capacity = numerator(C) * (loadDen / denominator(C));
      std::vector<Z> selected(supports.size(), 0);
      std::vector<int> chosen;
      std::function<void(int, const Z &)> walk = [&](int k, const Z &D) {
         work.tick();
         if (D >= capacity)
            return;
         const Q &limit = threshold ? *threshold : best;
         for (size_t h = 0; h < supports.size(); ++h) {
            auto &t = supports[h];
            Z b = t.constant + selected[h] + t.suffix[k];
            if (b * denominator(limit) >= numerator(limit) * t.denominator)
               return;
         }
         if (k == n) {
            Q c;
            if (!value(s, mode, chosen, c))
               return;
            for (int i : chosen)
               c -= pi[i];
            if (list && c < *threshold) {
               list->push_back(pattern(model, j, mode, chosen));
               retain(work, list->size(), model.items, list->back());
            }
            if (c < best)
               best = c;
            return;
         }
         chosen.push_back(order[k]);
         for (size_t h = 0; h < supports.size(); ++h)
            selected[h] += supports[h].terms[k];
         walk(k + 1, D + weights[k]);
         for (size_t h = 0; h < supports.size(); ++h)
            selected[h] -= supports[h].terms[k];
         chosen.pop_back();
         walk(k + 1, D);
      };
      walk(0, Z(0));
   }
   return best;
}

// Propagate coordinates common to every remaining station configuration.
// This restricts only the private, complete threshold lists, never native
// variables. Each removal preserves every exact cover of those lists.
inline bool restrictCommon(std::vector<Pattern> &pool, int stations, int items, Work &work) {
   for (;;) {
      std::vector<std::vector<int>> byStation(stations);
      for (int k = 0; k < (int)pool.size(); ++k)
         byStation[pool[k].station].push_back(k);
      std::vector<int> owner(items, -1);
      for (int j = 0; j < stations; ++j) {
         if (byStation[j].empty())
            return false;
         auto common = pool[byStation[j][0]].items;
         for (int k : byStation[j]) {
            work.tick();
            std::vector<int> next;
            std::set_intersection(common.begin(), common.end(), pool[k].items.begin(),
                                  pool[k].items.end(), std::back_inserter(next));
            common = std::move(next);
         }
         for (int i : common) {
            if (owner[i] != -1 && owner[i] != j)
               return false;
            owner[i] = j;
         }
      }
      auto last = std::remove_if(pool.begin(), pool.end(), [&](const Pattern &p) {
         work.tick();
         for (int i : p.items)
            if (owner[i] != -1 && owner[i] != p.station)
               return true;
         return false;
      });
      if (last == pool.end())
         return true;
      pool.erase(last, pool.end());
   }
}

struct Certificate {
   Q optimum;
   std::vector<Pattern> winner;
   long long nodes = 0;
};
// Least-excess exact cover of all items by at most one pattern per station,
// completed by the cheapest item-free pattern of every unused station. `extra`
// is each pattern's excess over its station's least reduced cost and `lower`
// the matching Lagrangian value, so a choice costs `lower` plus its excesses.
// Lowers `upper` and replaces `winner` for every cheaper choice found. Stops
// early once the node count reaches `stop`, keeping the cheapest choice found.
inline void bestCover(const Model &model, const std::vector<Pattern> &pool,
                      const std::vector<Q> &extra, const Q &lower, Q &upper,
                      std::vector<Pattern> &winner, Work &work, long long stop) {
   std::vector<std::vector<int>> containing(model.items), empty(model.stations.size());
   for (int k = 0; k < (int)pool.size(); ++k) {
      auto &p = pool[k];
      if (p.items.empty())
         empty[p.station].push_back(k);
      for (int i : p.items)
         containing[i].push_back(k);
   }
   std::vector<bool> used(model.stations.size(), false), covered(model.items, false);
   std::vector<int> selected;
   bool stopped = false;
   std::function<void(const Q &, int)> cover = [&](const Q &e, int count) {
      if (work.nodes >= stop) {
         stopped = true;
         return;
      }
      work.tick();
      if (lower + e >= upper)
         return;
      if (count == model.items) {
         Q total = lower + e;
         auto picks = selected;
         for (int j = 0; j < (int)used.size(); ++j)
            if (!used[j]) {
               if (empty[j].empty())
                  return;
               int k = *std::min_element(empty[j].begin(), empty[j].end(),
                                         [&](int a, int b) { return extra[a] < extra[b]; });
               total += extra[k];
               picks.push_back(k);
            }
         if (total < upper) {
            upper = total;
            winner.clear();
            for (int k : picks)
               winner.push_back(pool[k]);
         }
         return;
      }
      std::vector<int> options;
      bool first = true;
      long long scanned = 0;
      for (int i = 0; i < model.items; ++i)
         if (!covered[i]) {
            std::vector<int> candidates;
            scanned += containing[i].size();
            for (int k : containing[i]) {
               auto &p = pool[k];
               if (used[p.station])
                  continue;
               bool ok = true;
               for (int t : p.items)
                  if (covered[t]) {
                     ok = false;
                     break;
                  }
               if (ok)
                  candidates.push_back(k);
            }
            if (candidates.empty()) {
               if (work.sized)
                  work.tick(scanned / 64);
               return;
            }
            if (first || candidates.size() < options.size()) {
               first = false;
               options = std::move(candidates);
            }
         }
      // Under the work budget a node also pays for the candidates it scans, so
      // the node limit bounds the cover search however large the lists are. A
      // dead end above pays for its scan before returning.
      if (work.sized)
         work.tick(scanned / 64);
      std::sort(options.begin(), options.end(), [&](int a, int b) { return extra[a] < extra[b]; });
      for (int k : options) {
         auto &p = pool[k];
         used[p.station] = true;
         for (int i : p.items)
            covered[i] = true;
         selected.push_back(k);
         cover(Q(e + extra[k]), count + p.items.size());
         selected.pop_back();
         for (int i : p.items)
            covered[i] = false;
         used[p.station] = false;
         if (stopped)
            return;
      }
   };
   cover(Q(0), 0);
}
// Work-budget start: the best choice among the proposal patterns, priced
// exactly at the final item prices, within a slice of the node budget. The
// cheapest choice found, if cheaper, replaces the start choice. It only lowers
// the upper bound that sets the list thresholds; it never proves anything.
inline void poolCover(const Model &model, const std::set<Pattern> &unique,
                      const std::vector<Q> &prices, Q &upper, std::vector<Pattern> &winner,
                      Work &work) {
   std::vector<Pattern> pool(unique.begin(), unique.end());
   work.charge(pool.size() * (size_t)(model.items + 1));
   std::vector<Q> reduce, mu(model.stations.size());
   std::vector<bool> seen(model.stations.size(), false);
   for (auto &p : pool) {
      reduce.push_back(reduced(p, prices));
      if (!seen[p.station] || reduce.back() < mu[p.station]) {
         seen[p.station] = true;
         mu[p.station] = reduce.back();
      }
   }
   Q lower = model.offset;
   for (const Q &p : prices)
      lower += p;
   for (int j = 0; j < (int)model.stations.size(); ++j) {
      if (!seen[j])
         return;
      lower += mu[j];
   }
   std::vector<Q> extra;
   for (size_t k = 0; k < pool.size(); ++k)
      extra.push_back(reduce[k] - mu[pool[k].station]);
   bestCover(model, pool, extra, lower, upper, winner, work,
             std::min(work.limit, work.nodes + work.limit / 20));
}
using LP = std::function<std::vector<double>(const std::vector<Pattern> &)>;
inline Certificate solve(const Model &model, const LP &lp, Work &work) {
   require(model.items > 0 && !model.stations.empty(), "empty-model");
   require(model.items <= 1024, "search-stack-budget");
   work.charge(model.stations.size() * (size_t)(model.items + 1));
   auto winner = greedy(model, work);
   Q upper = model.offset;
   for (auto &p : winner)
      upper += p.cost;
   std::set<Pattern> unique;
   auto keep = [&](const Pattern &p) {
      if (unique.insert(p).second && work.sized)
         retain(work, unique.size(), model.items, p);
   };
   for (auto &p : winner)
      keep(p);
   for (int j = 0; j < (int)model.stations.size(); ++j) {
      work.check();
      keep(pattern(model, j, -1, {}));
      for (int i = 0; i < model.items; ++i)
         for (int k = 0; k < (int)model.stations[j].modes.size(); ++k) {
            work.check();
            Q c;
            if (value(model.stations[j], k, {i}, c)) {
               if (!work.sized)
                  retention(unique.size() + 1, model.items);
               keep(pattern(model, j, k, {i}));
            }
         }
   }
   std::vector<double> proposed;
   for (int pass = 0; pass < 128; ++pass) {
      work.check();
      // Proposals stop at three quarters of the node budget, and under the work
      // budget also of the setup budget, leaving the rest to the exact phase.
      if ((work.nodes >= work.limit / 4 * 3 ||
           (work.sized && work.setup >= work.setupLimit / 4 * 3)) &&
          !proposed.empty())
         break;
      work.charge(unique.size() * (size_t)(model.items + 1));
      std::vector<Pattern> pool(unique.begin(), unique.end());
      proposed = lp(pool);
      require(proposed.size() == (size_t)model.items, "lp-prices");
      size_t old = unique.size();
      for (int j = 0; j < (int)model.stations.size(); ++j)
         keep(propose(model, j, proposed, work));
      if (!work.sized)
         retention(unique.size(), model.items);
      if (unique.size() == old)
         break;
   }
   std::vector<Q> prices;
   for (double v : proposed) {
      require(std::isfinite(v), "price");
      prices.emplace_back(v);
   }
   if (work.sized) {
      poolCover(model, unique, prices, upper, winner, work);
      // The proposal set is dead from here; release it so that the declared
      // pattern count bounds the patterns that are live at once.
      std::set<Pattern>().swap(unique);
   }
   std::vector<Q> mu;
   Q lower = model.offset;
   for (const Q &p : prices)
      lower += p;
   for (int j = 0; j < (int)model.stations.size(); ++j) {
      mu.push_back(exactPrice(model, j, prices, work));
      lower += mu.back();
   }
   require(lower <= upper, "price-check");
   std::vector<Pattern> pool;
   for (int j = 0; j < (int)model.stations.size(); ++j) {
      Q threshold = upper - lower + mu[j];
      exactPrice(model, j, prices, work, &threshold, &pool);
   }
   // Include the incumbent on ties; threshold lists cover every strict improvement.
   work.charge((pool.size() + winner.size()) * (size_t)(model.items + 1));
   if (work.sized) {
      // The start choice can repeat listed patterns; a repeat would double the
      // cover search's branches without adding a choice.
      for (auto &p : winner)
         retain(work, pool.size() + winner.size(), model.items, p);
      pool.insert(pool.end(), winner.begin(), winner.end());
      std::sort(pool.begin(), pool.end());
      pool.erase(std::unique(pool.begin(), pool.end(),
                             [](const Pattern &a, const Pattern &b) { return !(a < b || b < a); }),
                 pool.end());
   } else {
      retention(pool.size() + winner.size() + unique.size(), model.items);
      pool.insert(pool.end(), winner.begin(), winner.end());
   }
   if (!restrictCommon(pool, model.stations.size(), model.items, work))
      return {upper, winner, work.nodes};
   std::vector<Q> extra;
   for (auto &p : pool) {
      Q e = reduced(p, prices) - mu[p.station];
      require(e >= 0, "price-certificate");
      extra.push_back(e);
   }
   bestCover(model, pool, extra, lower, upper, winner, work, std::numeric_limits<long long>::max());
   return {upper, winner, work.nodes};
}
inline bool precision(const Q &witness, const Q &transported, double epsilon) {
   return epsilon > 0 && witness - transported <= std::min(Q(epsilon), Q(1) / 1000000000);
}
inline bool publicationReady(const Q &witness, const Q &transported, double epsilon,
                             bool nativecloses) {
   return nativecloses && precision(witness, transported, epsilon);
}
inline bool incumbentPermits(const Q &incumbent, const Q &exact, double epsilon) {
   return incumbent >= exact - std::min(Q(epsilon), Q(1) / 1000000000);
}
} // namespace service_models
#endif
