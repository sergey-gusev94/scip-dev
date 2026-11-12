/* Copyright (c) 2026. Licensed under the Apache License, Version 2.0. */
#ifndef SCIP_PARTITION_CERTIFICATE_HPP
#define SCIP_PARTITION_CERTIFICATE_HPP
#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <boost/rational.hpp>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <functional>
#include <map>
#include <limits>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

namespace partitionpatterns {
using Big = boost::multiprecision::cpp_int;
using Q = boost::rational<Big>;
using I = __int128_t;
using Mask = uint64_t;
static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits == 53,
              "partition certificates require IEEE binary64");
static_assert(sizeof(I) == 16 && sizeof(Mask) == 8, "partition certificate integer widths");
using Key = std::vector<int>;
using Poly = std::map<Key, Q>;
struct Refusal : std::runtime_error {
   explicit Refusal(const char *s) : std::runtime_error(s) {}
};
inline Q absq(Q a) { return a < 0 ? -a : a; }
inline Q checked(Q a) {
   if ((a.numerator() != 0 && boost::multiprecision::msb(abs(a.numerator())) >= 125) ||
       boost::multiprecision::msb(a.denominator()) >= 125)
      throw Refusal("coefficient range");
   return a;
}
inline Q exact(double v) {
   if (!std::isfinite(v))
      throw Refusal("nonfinite coefficient");
   if (v == 0)
      return Q(0);
   int e;
   double m = std::frexp(v, &e);
   Big a = static_cast<int64_t>(std::ldexp(m, 53));
   return checked(e >= 53 ? Q(a << (e - 53)) : Q(a, Big(1) << (53 - e)));
}
inline double number(const Q &q) {
   return q.numerator().convert_to<double>() / q.denominator().convert_to<double>();
}
inline double down(const Q &q) {
   double v = number(q);
   if (!std::isfinite(v))
      throw Refusal("bound range");
   while (exact(v) > q)
      v = std::nextafter(v, -INFINITY);
   return v;
}
inline Big floorq(Q q) {
   Big a = q.numerator() / q.denominator();
   if (q.numerator() < 0 && q.numerator() % q.denominator() != 0)
      --a;
   return a;
}
inline I integer(const Big &a) {
   if (a != 0 && boost::multiprecision::msb(abs(a)) >= 126)
      throw Refusal("integer range");
   return a.convert_to<I>();
}
inline Big gcd(Big a, Big b) {
   a = abs(a);
   b = abs(b);
   while (b != 0) {
      Big r = a % b;
      a = b;
      b = r;
   }
   return a;
}
inline Big lcm(Big a, Big b) { return a / gcd(a, b) * b; }
inline I add(I a, I b) {
   I r;
   if (__builtin_add_overflow(a, b, &r))
      throw Refusal("integer overflow");
   return r;
}
inline I sub(I a, I b) {
   I r;
   if (__builtin_sub_overflow(a, b, &r))
      throw Refusal("integer overflow");
   return r;
}
inline I mul(I a, I b) {
   I r;
   if (__builtin_mul_overflow(a, b, &r))
      throw Refusal("integer overflow");
   return r;
}
inline I floorDiv(I a, I b) {
   I r = a / b;
   if (a < 0 && a % b)
      --r;
   return r;
}
inline int first(Mask b) { return __builtin_ctzll(b); }
inline int size(Mask b) { return __builtin_popcountll(b); }
struct Budget {
   std::chrono::steady_clock::time_point start = std::chrono::steady_clock::now();
   double seconds;
   uint64_t work = 0;
   explicit Budget(double s) : seconds(s) {}
   double elapsed() const {
      return std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
   }
   void check() const {
      if (elapsed() >= seconds)
         throw Refusal("deadline");
   }
   void tick(uint64_t n = 1) {
      work += n;
      if (work > 200000)
         throw Refusal("capture budget");
      check();
   }
};
inline void term(Poly &p, Key k, Q c) {
   std::sort(k.begin(), k.end());
   k.erase(std::unique(k.begin(), k.end()), k.end());
   p[k] = checked(p[k] + c);
   if (p[k] == 0)
      p.erase(k);
}
inline Poly product(const Poly &a, const Poly &b, Budget &budget, int carrier = -1) {
   Poly p;
   for (const auto &x : a)
      for (const auto &y : b) {
         budget.tick();
         Key k = x.first;
         k.insert(k.end(), y.first.begin(), y.first.end());
         if (k.size() > 2)
            throw Refusal("degree");
         if (carrier >= 0 && std::count(k.begin(), k.end(), carrier) > 1)
            throw Refusal("nonlinear carrier");
         term(p, k, checked(x.second * y.second));
      }
   return p;
}
inline Poly substitute(const Poly &a, const std::map<int, Poly> &maps) {
   Poly p;
   for (const auto &t : a) {
      Poly v{{{}, t.second}};
      for (int i : t.first) {
         Poly next;
         auto found = maps.find(i);
         if (found == maps.end())
            throw Refusal("substitution ownership");
         for (const auto &x : v)
            for (const auto &y : found->second) {
               Key k = x.first;
               k.insert(k.end(), y.first.begin(), y.first.end());
               term(next, k, checked(x.second * y.second));
            }
         v = std::move(next);
      }
      for (const auto &x : v)
         term(p, x.first, x.second);
   }
   return p;
}
inline Q value(const Poly &p, const std::vector<Q> &x) {
   Q v(0);
   for (const auto &t : p) {
      Q c = t.second;
      for (int i : t.first)
         c *= x.at(i);
      v += c;
   }
   return checked(v);
}
struct Row {
   Poly p;
   Q finalmargin{0}, pubmargin{0};
};
struct Quadratic {
   I constant = 0;
   std::vector<I> a;
   std::vector<std::vector<I>> q;
   bool operator==(const Quadratic &b) const { return a == b.a && q == b.q; }
   I eval(Mask mask) const {
      I v = constant;
      for (Mask b = mask; b; b &= b - 1) {
         int i = first(b);
         v = add(v, a[i]);
         for (Mask c = mask & ((Mask(1) << i) - 1); c; c &= c - 1)
            v = add(v, q[i][first(c)]);
      }
      return v;
   }
};
inline Quadratic scaled(const Poly &p, int n, const Big &den) {
   Quadratic g;
   g.a.resize(n);
   g.q.assign(n, std::vector<I>(n));
   for (const auto &t : p) {
      Q v = t.second * Q(den);
      if (v.denominator() != 1)
         throw Refusal("row scale");
      I c = integer(v.numerator());
      if (t.first.empty())
         g.constant = c;
      else if (t.first.size() == 1)
         g.a.at(t.first[0]) = c;
      else if (t.first.size() == 2)
         g.q.at(t.first[0]).at(t.first[1]) = g.q.at(t.first[1]).at(t.first[0]) = c;
      else
         throw Refusal("cubic part objective");
   }
   return g;
}
inline Big denominator(const Poly &p) {
   Big d = 1;
   for (const auto &t : p) {
      d = lcm(d, t.second.denominator());
      if (boost::multiprecision::msb(d) > 124)
         throw Refusal("row scale range");
   }
   return d;
}
struct GroupRow {
   Mask owner;
   Quadratic g;
   I finalmargin, pubmargin;
};
struct Group {
   std::vector<int> reverse;
   std::vector<Mask> support;
   Mask fixed = 0, extra = 0;
   Poly cost;
   std::vector<std::tuple<Mask, Poly, Q, Q>> rows;
   bool omit = false;
};
struct Structure {
   int n = 0;
   char kind = 0;
   Q offset{0};
   std::vector<Group> groups;
   std::map<int, std::pair<int, int>> ends;
   bool publication = true;
};
inline std::set<int> variables(const Poly &p) {
   std::set<int> r;
   for (const auto &t : p)
      for (int v : t.first)
         r.insert(v);
   return r;
}
inline Poly negate(Poly p) {
   for (auto &t : p)
      t.second = -t.second;
   return p;
}
inline Structure recognize(int nv, Poly obj, const std::vector<Row> &rows, Budget &budget,
                           bool scanonly = false) {
   Structure st;
   auto constant = obj.find({});
   if (constant != obj.end()) {
      st.offset = constant->second;
      obj.erase(constant);
   }
   int n = static_cast<int>(std::sqrt(2. * nv)) + 1;
   std::map<std::set<int>, std::map<int, std::vector<int>>> triangles;
   if (n >= 3 && n <= 63 && n * (n - 1) / 2 == nv) {
      for (int j = 0; j < (int)rows.size(); ++j) {
         if (j % 256 == 0)
            budget.check();
         const auto &p = rows[j].p;
         if (p.size() != 3)
            continue;
         std::set<int> v;
         int plus = -1, minus = 0;
         bool valid = true;
         for (const auto &t : p) {
            if (t.first.size() != 1) {
               valid = false;
               break;
            }
            v.insert(t.first[0]);
            if (t.second == 1)
               plus = t.first[0];
            else if (t.second == -1)
               ++minus;
            else
               valid = false;
         }
         if (valid && minus == 2 && plus >= 0)
            triangles[v][plus].push_back(j);
      }
      std::vector<std::set<int>> triples;
      for (const auto &t : triangles)
         if (t.second.size() == 3)
            triples.push_back(t.first);
      if (triples.size() == size_t(n * (n - 1) * (n - 2) / 6)) {
         std::vector<std::set<int>> adj(nv);
         for (const auto &t : triples)
            for (int a : t)
               for (int b : t)
                  if (a != b)
                     adj[a].insert(b);
         std::set<std::set<int>> stars;
         if (n >= 5) {
            for (const auto &t : triples)
               for (int a : t)
                  for (int b : t)
                     if (a < b) {
                        budget.check();
                        std::set<int> s{a, b};
                        for (int v : adj[a])
                           if (adj[b].count(v) && !t.count(v))
                              s.insert(v);
                        bool valid = s.size() == size_t(n - 1);
                        for (int u : s)
                           for (int v : s)
                              if (u != v && !adj[u].count(v))
                                 valid = false;
                        if (valid)
                           stars.insert(s);
                     }
         }
         std::map<int, std::pair<int, int>> ends;
         if (n >= 5 && stars.size() == size_t(n)) {
            std::vector<std::vector<int>> owners(nv);
            int u = 0;
            for (const auto &s : stars) {
               for (int v : s)
                  owners[v].push_back(u);
               ++u;
            }
            bool valid = true;
            for (int v = 0; v < nv; ++v) {
               if (owners[v].size() != 2) {
                  valid = false;
                  break;
               }
               ends[v] = {owners[v][0], owners[v][1]};
            }
            if (!valid)
               ends.clear();
         } else if (n < 5) {
            std::vector<std::pair<int, int>> edges;
            for (int a = 0; a < n; ++a)
               for (int b = a + 1; b < n; ++b)
                  edges.emplace_back(a, b);
            std::vector<int> perm(nv);
            std::iota(perm.begin(), perm.end(), 0);
            do {
               std::set<std::set<int>> implied;
               for (int a = 0; a < n; ++a)
                  for (int b = a + 1; b < n; ++b)
                     for (int c = b + 1; c < n; ++c) {
                        std::set<int> t;
                        for (int v = 0; v < nv; ++v) {
                           auto e = edges[v];
                           if ((e.first == a || e.first == b || e.first == c) &&
                               (e.second == a || e.second == b || e.second == c))
                              t.insert(perm[v]);
                        }
                        implied.insert(t);
                     }
               if (implied == std::set<std::set<int>>(triples.begin(), triples.end())) {
                  for (int v = 0; v < nv; ++v)
                     ends[perm[v]] = edges[v];
                  break;
               }
            } while (std::next_permutation(perm.begin(), perm.end()));
         }
         if (ends.size() == size_t(nv)) {
            std::map<std::pair<int, int>, int> edge;
            for (const auto &e : ends)
               edge[e.second] = e.first;
            std::set<int> structural;
            bool valid = edge.size() == size_t(nv);
            for (int a = 0; a < n; ++a)
               for (int b = a + 1; b < n; ++b)
                  for (int c = b + 1; c < n; ++c) {
                     std::set<int> t{edge[{a, b}], edge[{a, c}], edge[{b, c}]};
                     auto it = triangles.find(t);
                     if (it == triangles.end() || it->second.size() != 3) {
                        valid = false;
                        break;
                     }
                     for (const auto &j : it->second)
                        for (int index : j.second)
                           structural.insert(index);
                  }
            Group g;
            g.reverse.resize(n);
            std::iota(g.reverse.begin(), g.reverse.end(), 0);
            for (int u = 0; u < n; ++u)
               g.support.push_back(Mask(1) << u);
            g.omit = true;
            for (int j : structural) {
               if (!scanonly && rows[j].finalmargin >= 1)
                  throw Refusal("ambiguous triangle");
               st.publication &= rows[j].pubmargin < 1;
            }
            for (int j = 0; j < (int)rows.size() && valid; ++j) {
               if (structural.count(j))
                  continue;
               std::set<int> centres;
               for (int u = 0; u < n; ++u)
                  centres.insert(u);
               for (int v : variables(rows[j].p))
                  for (auto it = centres.begin(); it != centres.end();) {
                     auto e = ends.at(v);
                     if (*it != e.first && *it != e.second)
                        it = centres.erase(it);
                     else
                        ++it;
                  }
               if (centres.empty()) {
                  valid = false;
                  break;
               }
               int u = *centres.begin();
               std::map<int, Poly> maps;
               for (const auto &e : ends)
                  if (u == e.second.first || u == e.second.second) {
                     int v = u == e.second.first ? e.second.second : e.second.first;
                     maps[e.first] = {{{}, Q(1)}, {{v}, Q(-1)}};
                  }
               g.rows.emplace_back(Mask(1) << u, substitute(rows[j].p, maps), rows[j].finalmargin,
                                   rows[j].pubmargin);
            }
            for (const auto &t : obj) {
               if (!valid)
                  break;
               if (t.first.size() == 1) {
                  auto e = ends.at(t.first[0]);
                  term(g.cost, {e.first}, t.second / 2);
                  term(g.cost, {e.second}, t.second / 2);
                  term(g.cost, {e.first, e.second}, -t.second);
               } else {
                  std::set<int> cs{ends.at(t.first[0]).first, ends.at(t.first[0]).second};
                  for (int v : t.first)
                     for (auto it = cs.begin(); it != cs.end();) {
                        auto e = ends.at(v);
                        if (*it != e.first && *it != e.second)
                           it = cs.erase(it);
                        else
                           ++it;
                     }
                  if (cs.empty()) {
                     valid = false;
                     break;
                  }
                  int u = *cs.begin();
                  std::map<int, Poly> maps;
                  for (int v : t.first) {
                     auto e = ends.at(v);
                     maps[v] = {{{}, Q(1)}, {{u == e.first ? e.second : e.first}, Q(-1)}};
                  }
                  Poly part = substitute(Poly{t}, maps);
                  for (const auto &x : part) {
                     Key key = x.first;
                     key.push_back(u);
                     term(g.cost, key, x.second);
                  }
               }
            }
            if (valid) {
               st.n = n;
               st.kind = 'P';
               st.ends = ends;
               st.groups.push_back(std::move(g));
               return st;
            }
         }
      }
   }
   // Private components after removing complete unit linking equalities.
   std::vector<std::set<int>> links;
   std::set<int> used;
   std::map<Poly, int> opposites;
   for (int j = 0; j < (int)rows.size(); ++j) {
      budget.tick();
      opposites.emplace(rows[j].p, j);
   }
   for (int j = 0; j < (int)rows.size(); ++j) {
      if (j % 256 == 0)
         budget.check();
      const auto &p = rows[j].p;
      auto c = p.find({});
      if (c == p.end() || c->second != -1)
         continue;
      bool valid = true;
      for (const auto &t : p)
         if (!t.first.empty() && (t.first.size() != 1 || t.second != 1))
            valid = false;
      if (!valid)
         continue;
      auto opposite = opposites.find(negate(p));
      if (opposite != opposites.end()) {
         links.push_back(variables(p));
         used.insert(j);
         used.insert(opposite->second);
      }
   }
   if (links.empty())
      throw Refusal("no partition representation");
   for (int j : used) {
      if (!scanonly && rows[j].finalmargin >= 1)
         throw Refusal("ambiguous linking row");
      st.publication &= rows[j].pubmargin < 1;
   }
   std::vector<int> parent(nv);
   std::iota(parent.begin(), parent.end(), 0);
   std::function<int(int)> find = [&](int i) { return parent[i] == i ? i : parent[i] = find(parent[i]); };
   auto join = [&](const std::set<int> &vs) {
      if (!vs.empty())
         for (int v : vs)
            parent[find(v)] = find(*vs.begin());
   };
   for (int j = 0; j < (int)rows.size(); ++j)
      if (!used.count(j))
         join(variables(rows[j].p));
   for (const auto &t : obj)
      join(std::set<int>(t.first.begin(), t.first.end()));
   std::map<int, std::vector<int>> blocks;
   for (int v = 0; v < nv; ++v)
      blocks[find(v)].push_back(v);
   st.n = links.size();
   if (st.n > 63)
      throw Refusal("ground set storage");
   for (const auto &block : blocks) {
      budget.check();
      Group g;
      g.reverse = block.second;
      std::set<int> vs(g.reverse.begin(), g.reverse.end());
      std::vector<int> privateRows;
      for (int j = 0; j < (int)rows.size(); ++j)
         if (!used.count(j)) {
            auto rv = variables(rows[j].p);
            if (rv.empty()) {
               if (rows[j].p.count({}) && rows[j].p.at({}) > 0)
                  throw Refusal("constant contradiction");
            } else if (vs.count(*rv.begin()))
               privateRows.push_back(j);
         }
      if (vs.size() > 1 && privateRows.empty())
         throw Refusal("row-free block");
      for (const auto &r : links) {
         int hits = 0;
         for (int v : r)
            hits += vs.count(v);
         if (hits > 1)
            throw Refusal("link meets block twice");
      }
      int sw = -1;
      for (int v : g.reverse) {
         bool linked = false;
         for (const auto &r : links)
            linked |= r.count(v);
         if (!linked)
            continue;
         bool valid = true;
         for (int w : g.reverse)
            if (w != v) {
               Poly desired{{{w}, Q(1)}, {{v}, Q(-1)}};
               bool found = false;
               for (int j : privateRows)
                  if (rows[j].p == desired) {
                     found = true;
                     if (!scanonly && rows[j].finalmargin >= 1)
                        throw Refusal("ambiguous switch");
                     st.publication &= rows[j].pubmargin < 1;
                  }
               valid &= found;
            }
         for (int j : privateRows) {
            auto c = rows[j].p.find({});
            if (c != rows[j].p.end() && c->second > 0)
               valid = false;
         }
         if (valid) {
            sw = v;
            break;
         }
      }
      if (sw >= 0) {
         g.reverse.erase(std::find(g.reverse.begin(), g.reverse.end(), sw));
         g.reverse.insert(g.reverse.begin(), sw);
         g.fixed = 1;
         g.omit = true;
      } else {
         if (st.n >= 63)
            throw Refusal("ground set storage");
         g.extra = Mask(1) << st.n++;
      }
      std::map<int, Poly> maps;
      for (int i = 0; i < (int)g.reverse.size(); ++i) {
         int v = g.reverse[i];
         maps[v] = {{{i}, Q(1)}};
         Mask support = 0;
         for (int j = 0; j < (int)links.size(); ++j)
            if (links[j].count(v))
               support |= Mask(1) << j;
         g.support.push_back(support);
      }
      for (int j : privateRows)
         g.rows.emplace_back(0, substitute(rows[j].p, maps), rows[j].finalmargin, rows[j].pubmargin);
      Poly cost;
      for (const auto &t : obj)
         if (vs.count(t.first[0]))
            cost.insert(t);
      g.cost = substitute(cost, maps);
      st.groups.push_back(std::move(g));
   }
   if (st.n == 0 || st.n > 63)
      throw Refusal("ground set storage");
   st.kind = 'E';
   return st;
}

struct Column {
   Mask cover, pattern;
   I cost;
   int group;
};
struct Proof {
   bool complete = false;
   bool target = false;
   I bound = 0;
   std::vector<size_t> winner;
};
class Pool {
   Budget &budget;
   int n;
   std::vector<Column> columns;
   uint64_t memberships = 0;

 public:
   bool finalok = true, pubok = true;
   uint64_t children = 0, updates = 0, searchscans = 0;
   double enumseconds = 0, searchseconds = 0;
   Pool(Budget &b, int count) : budget(b), n(count) {
      if (n < 1 || n > 63)
         throw Refusal("ground set storage");
   }
   const std::vector<Column> &data() const { return columns; }
   uint64_t storageBytes() const {
      return budget.work * 512 + 8 * 1024 * 1024 + columns.capacity() * sizeof(Column) +
          columns.size() * 80 + memberships * sizeof(size_t);
   }
   void generate(const Structure &st, const Big &costden) {
      double t = budget.elapsed();
      // Source trees, exact maps, and recognition copies are retained during enumeration.
      const uint64_t retained = budget.work * 512 + 8 * 1024 * 1024;
      uint64_t preparation = 0;
      auto charge = [&](uint64_t work) {
         if (work > 100000000 - preparation)
            throw Refusal("preparation work");
         preparation += work;
         budget.check();
      };
      for (int group = 0; group < (int)st.groups.size(); ++group) {
         const Group &source = st.groups[group];
         int k = source.support.size();
         if (k > 63)
            throw Refusal("group storage");
         charge(1);
         // Worst case: every row is distinct. Include vector capacity growth,
         // the temporary matrix and all recursive copies of increments/values.
         uint64_t densebytes = (source.rows.size() + 2) *
             (512 + uint64_t(k + 2) * uint64_t(k + 2) * sizeof(I) * 4);
         if (retained + densebytes + columns.capacity() * sizeof(Column) > 256 * 1024 * 1024)
            throw Refusal("preparation storage");
         Poly quadratic;
         std::vector<std::pair<Mask, I>> cubics;
         for (const auto &t : source.cost) {
            if (t.first.size() <= 2)
               quadratic.insert(t);
            else if (t.first.size() == 3) {
               Mask mask = 0;
               for (int v : t.first)
                  mask |= Mask(1) << v;
               Q coefficient = t.second * Q(costden);
               if (coefficient.denominator() != 1)
                  throw Refusal("cost scale");
               cubics.emplace_back(mask, integer(coefficient.numerator()));
            } else
               throw Refusal("cost degree");
         }
         Quadratic obj = scaled(quadratic, k, costden);
         std::vector<Quadratic> templates;
         std::vector<bool> monotone;
         struct R {
            Mask owner;
            I c;
            size_t t;
            I af, ap;
         };
         std::vector<R> rows;
         for (const auto &row : source.rows) {
            charge(uint64_t(k + 1) * (k + 1) + std::get<1>(row).size() * 16);
            const Poly &p = std::get<1>(row);
            Big den = denominator(p);
            Quadratic g = scaled(p, k, den);
            I c = g.constant;
            g.constant = 0;
            size_t index = 0;
            for (; index < templates.size(); ++index) {
               charge(uint64_t(k + 1) * (k + 1));
               if (g == templates[index])
                  break;
            }
            if (index == templates.size()) {
               bool mono = true;
               for (int i = 0; i < k; ++i)
                  if (!(source.fixed >> i & 1)) {
                     I v = g.a[i];
                     for (int j = 0; j < k; ++j)
                        v = add(v, (source.fixed >> j & 1) ? g.q[i][j] : std::min<I>(0, g.q[i][j]));
                     mono &= v >= 0;
                  }
               templates.push_back(g);
               monotone.push_back(mono);
            }
            rows.push_back({std::get<0>(row), c, index, integer(floorq(std::get<2>(row) * Q(den))),
                            integer(floorq(std::get<3>(row) * Q(den)))});
         }
         std::vector<I> values;
         std::vector<std::vector<I>> inc;
         for (const auto &g : templates) {
            charge(uint64_t(k + 1) * (k + 1));
            values.push_back(g.eval(source.fixed));
            auto v = g.a;
            for (int i = 0; i < k; ++i)
               for (int j = 0; j < k; ++j)
                  if (source.fixed >> j & 1)
                     v[i] = add(v[i], g.q[i][j]);
            inc.push_back(v);
         }
         std::function<void(Mask, int, const std::vector<I> &, const std::vector<std::vector<I>> &)> visit;
         visit = [&](Mask mask, int start, const std::vector<I> &vals,
                     const std::vector<std::vector<I>> &increments) {
            if (++children > 10000000)
               throw Refusal("enumeration children");
            if (children % 256 == 0)
               budget.check();
            auto lower = vals;
            for (size_t t = 0; t < templates.size(); ++t)
               if (!monotone[t])
                  for (int i = start; i < k; ++i)
                     if (!(source.fixed >> i & 1)) {
                        I v = increments[t][i];
                        for (int j = start; j < k; ++j)
                           if (i != j && !(source.fixed >> j & 1)) {
                              v = add(v, std::min<I>(0, templates[t].q[i][j]));
                              ++updates;
                           }
                        lower[t] = add(lower[t], std::min<I>(0, v));
                     }
            bool excluded = false, cf = false, cp = false, feasible = true, pf = false, pp = false;
            for (const auto &r : rows)
               if ((mask & r.owner) == r.owner) {
                  I value = add(vals[r.t], r.c), lo = add(lower[r.t], r.c);
                  if (value > 0) {
                     feasible = false;
                     pf |= value > r.af;
                     pp |= value > r.ap;
                  }
                  if (lo > 0) {
                     excluded = true;
                     cf |= lo > r.af;
                     cp |= lo > r.ap;
                  }
               }
            if (excluded) {
               finalok &= cf;
               pubok &= cp;
               return;
            }
            if (!feasible) {
               finalok &= pf;
               pubok &= pp;
            }
            if (feasible && (!source.omit || mask)) {
               Mask cover = source.extra;
               for (int i = 0; i < k; ++i)
                  if (mask >> i & 1) {
                     if (cover & source.support[i])
                        throw Refusal("duplicate cover");
                     cover |= source.support[i];
                  }
               if (cover) {
                  memberships += size(cover);
                  if (columns.size() >= 2000000 || memberships > 16000000)
                     throw Refusal("pool storage");
                  I cost = obj.eval(mask);
                  for (const auto &cubic : cubics) {
                     if (++updates > 100000000)
                        throw Refusal("coefficient updates");
                     if ((mask & cubic.first) == cubic.first)
                        cost = add(cost, cubic.second);
                  }
                  uint64_t capacity = columns.size() == columns.capacity()
                      ? std::max<size_t>(1, columns.capacity() * 2) : columns.capacity();
                  // Include the later search/ascent vectors and cover memberships.
                  if (retained + densebytes + capacity * sizeof(Column) +
                      (columns.size() + 1) * 80 + memberships * sizeof(size_t) > 256 * 1024 * 1024)
                     throw Refusal("private storage");
                  columns.push_back({cover, mask, cost, group});
               }
            }
            for (int i = start; i < k; ++i)
               if (!(source.fixed >> i & 1)) {
                  auto nv = vals;
                  auto ni = increments;
                  for (size_t t = 0; t < templates.size(); ++t) {
                     nv[t] = add(nv[t], increments[t][i]);
                     for (int j = i + 1; j < k; ++j) {
                        ni[t][j] = add(ni[t][j], templates[t].q[i][j]);
                        ++updates;
                     }
                  }
                  if (updates > 100000000)
                     throw Refusal("coefficient updates");
                  visit(mask | (Mask(1) << i), i + 1, nv, ni);
               }
         };
         visit(source.fixed, 0, values, inc);
      }
      enumseconds = budget.elapsed() - t;
      if (!finalok)
         throw Refusal("ambiguous final exclusion");
   }
   std::vector<I> ascent(double seconds) {
      double end = std::min(budget.seconds, budget.elapsed() + seconds);
      std::vector<double> pi(n), bestpi(n);
      double best = -INFINITY, upper = INFINITY, alpha = 2;
      int stale = 0;
      Mask all = (Mask(1) << n) - 1;
      for (int it = 0; it < 1000 && budget.elapsed() < end; ++it) {
         std::vector<double> minima(n, INFINITY), shares;
         std::vector<size_t> arg(n);
         shares.reserve(columns.size());
         bool expired = false;
         for (size_t j = 0; j < columns.size(); ++j) {
            if (j % 4096 == 0 && budget.elapsed() >= end) {
               expired = true;
               break;
            }
            const auto &c = columns[j];
            double r = static_cast<double>(c.cost);
            for (Mask b = c.cover; b; b &= b - 1)
               r -= pi[first(b)];
            double share = r / size(c.cover);
            shares.push_back(share);
            for (Mask b = c.cover; b; b &= b - 1) {
               int e = first(b);
               if (share < minima[e]) {
                  minima[e] = share;
                  arg[e] = j;
               }
            }
         }
         if (expired)
            break;
         for (double v : minima)
            if (!std::isfinite(v))
               throw Refusal("uncovered element");
         if (it % 20 == 0) {
            std::vector<size_t> order(columns.size());
            std::iota(order.begin(), order.end(), 0);
            std::sort(order.begin(), order.end(), [&](size_t a, size_t b) { return shares[a] < shares[b]; });
            Mask covered = 0;
            double v = 0;
            for (size_t j : order) {
               const auto &c = columns[j];
               if (!(covered & c.cover)) {
                  covered |= c.cover;
                  v += static_cast<double>(c.cost);
               }
               if (covered == all) {
                  upper = std::min(upper, v);
                  break;
               }
            }
         }
         double lower =
             std::accumulate(pi.begin(), pi.end(), 0.) + std::accumulate(minima.begin(), minima.end(), 0.);
         if (lower > best) {
            best = lower;
            bestpi = pi;
            stale = 0;
         } else
            ++stale;
         std::vector<double> gradient(n, 1);
         for (size_t j : arg)
            for (Mask b = columns[j].cover; b; b &= b - 1)
               gradient[first(b)] -= 1. / size(columns[j].cover);
         double norm = 0;
         for (double v : gradient)
            norm += v * v;
         if (norm < 1e-20 || (std::isfinite(upper) && upper <= lower))
            break;
         double step = std::isfinite(upper) ? alpha * (upper - lower) / norm : 1. / (it + 1);
         for (int e = 0; e < n; ++e) {
            pi[e] += step * gradient[e];
            if (!std::isfinite(pi[e]) || std::abs(pi[e]) > std::ldexp(1., 90))
               goto done;
         }
         if (stale >= 30) {
            alpha *= .5;
            stale = 0;
         }
      }
   done:
      std::vector<I> result;
      for (double v : bestpi)
         result.push_back(static_cast<I>(std::round(v)));
      return result;
   }
   Proof prove(std::vector<std::vector<I>> proposals, uint64_t limit = 200000000) {
      double t = budget.elapsed();
      budget.check();
      proposals.push_back(std::vector<I>(n));
      const I inf = static_cast<I>((__uint128_t(1) << 127) - 1);
      I L = -inf;
      std::vector<I> w(n);
      for (const auto &pi : proposals) {
         if (pi.size() != size_t(n))
            throw Refusal("multipliers");
         std::vector<I> minima(n, inf);
         for (size_t j = 0; j < columns.size(); ++j) {
            if (j % 4096 == 0)
               budget.check();
            const auto &c = columns[j];
            I r = c.cost;
            for (Mask b = c.cover; b; b &= b - 1)
               r = sub(r, pi[first(b)]);
            I share = floorDiv(mul(r, 65536), size(c.cover));
            for (Mask b = c.cover; b; b &= b - 1)
               minima[first(b)] = std::min(minima[first(b)], share);
         }
         I lb = 0;
         std::vector<I> ww(n);
         for (int e = 0; e < n; ++e) {
            if (minima[e] == inf)
               throw Refusal("uncovered element");
            ww[e] = add(mul(pi[e], 65536), minima[e]);
            lb = add(lb, ww[e]);
         }
         if (lb > L) {
            L = lb;
            w = ww;
         }
      }
      std::vector<I> rho;
      std::vector<std::vector<size_t>> lists(n);
      for (size_t j = 0; j < columns.size(); ++j) {
         const auto &c = columns[j];
         I d = mul(c.cost, 65536);
         for (Mask b = c.cover; b; b &= b - 1)
            d = sub(d, w[first(b)]);
         if (d < 0)
            throw Refusal("negative reduced cost");
         rho.push_back(d);
         lists[first(c.cover)].push_back(j);
      }
      for (auto &list : lists)
         std::sort(list.begin(), list.end(), [&](size_t a, size_t b) { return rho[a] < rho[b]; });
      Mask all = (Mask(1) << n) - 1;
      std::vector<size_t> path, win;
      I incumbent = inf;
      std::function<bool(Mask, I, I, I &, std::vector<size_t> &, bool)> dfs;
      dfs = [&](Mask covered, I val, I rem, I &best, std::vector<size_t> &winner, bool firstleaf) {
         if (covered == all) {
            if (val < best) {
               best = val;
               winner = path;
            }
            return true;
         }
         for (size_t j : lists[first(all & ~covered)]) {
            if (++searchscans > limit || (searchscans % 1024 == 0 && budget.elapsed() >= budget.seconds))
               return false;
            if (add(add(val, rem), rho[j]) >= best)
               break;
            const auto &c = columns[j];
            if (covered & c.cover)
               continue;
            I nr = rem;
            for (Mask b = c.cover; b; b &= b - 1)
               nr = sub(nr, w[first(b)]);
            path.push_back(j);
            bool done = dfs(covered | c.cover, add(val, mul(c.cost, 65536)), nr, best, winner, firstleaf);
            path.pop_back();
            if (!done)
               return false;
            if (firstleaf && best != inf)
               return true;
         }
         return true;
      };
      Proof result;
      result.bound = L;
      if (!dfs(0, 0, L, incumbent, win, true) || win.empty())
         goto finished;
      if (incumbent == L) {
         result = {true, false, incumbent, win};
         goto finished;
      }
      {
         I firstinc = incumbent, p5 = 1, p4 = 1;
         for (int round = 0; round < 14; ++round, p5 = mul(p5, 5), p4 = mul(p4, 4)) {
            I den = mul(16, p4);
            I target =
                std::min(incumbent, add(L, floorDiv(add(mul(sub(firstinc, L), p5), sub(den, 1)), den)));
            if (target <= result.bound)
               continue;
            I trial = target;
            std::vector<size_t> trialwin;
            if (!dfs(0, 0, L, trial, trialwin, false))
               goto finished;
            if (!trialwin.empty()) {
               result = {true, false, trial, trialwin};
               goto finished;
            }
            result.bound = target;
            result.target = true;
            if (target == incumbent) {
               result = {true, false, incumbent, win};
               goto finished;
            }
         }
      }
   finished:
      searchseconds = budget.elapsed() - t;
      return result;
   }
};
} // namespace partitionpatterns
#endif
