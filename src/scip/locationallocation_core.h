/* Certified rectilinear location--allocation lower models. Header-only exact
 * checks are intentional: the benchmark builds SCIP without GMP/MPFR. */
#ifndef SCIP_LOCATIONALLOCATION_CORE_H
#define SCIP_LOCATIONALLOCATION_CORE_H
#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <cfenv>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <functional>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
namespace locationallocation
{
using Q = boost::multiprecision::cpp_rational;
using Mon = std::vector<int>;
using Poly = std::map<Mon, Q>;
struct Refuse : std::runtime_error
{
   explicit Refuse (const char *s) : std::runtime_error (s) {}
};
inline void
need (bool b, const char *s = "structure")
{
   if (!b)
      throw Refuse (s);
}
inline double
down (const Q &q)
{
   double x = q.convert_to<double> ();
   need (std::isfinite (x), "range");
   return Q (x) > q ? std::nextafter (x, -INFINITY) : x;
}
inline double
up (const Q &q)
{
   return -down (-q);
}
inline double
upper (double x)
{
   need (std::isfinite (x) && (x == 0 || std::fabs (x) >= std::numeric_limits<double>::min ()), "range");
   return x ? std::nextafter (x, INFINITY) : 0.;
}
inline Q
absq (const Q &q)
{
   return q < 0 ? -q : q;
}
inline void
exact (const Q &q)
{
   need (boost::multiprecision::msb (abs (numerator (q)) + 1) < 4096
             && boost::multiprecision::msb (denominator (q)) < 4096,
         "bits");
}
struct Work
{
   std::chrono::steady_clock::time_point end;
   uint64_t units = 0, cap = 100000;
   explicit Work (double seconds)
       : end (std::chrono::steady_clock::now ()
              + std::chrono::duration_cast<std::chrono::steady_clock::duration> (
                  std::chrono::duration<double> (seconds)))
   {
      need (std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits == 53
                && std::fegetround () == FE_TONEAREST,
            "arithmetic mode");
#ifdef __FAST_MATH__
      throw Refuse ("unsafe reassociation");
#endif
   }
   void
   charge (uint64_t n = 1)
   {
      need (n <= cap && units <= cap - n, "work");
      units += n;
      need (std::chrono::steady_clock::now () < end, "deadline");
   }
   void
   stage (uint64_t n)
   {
      cap = n;
      units = 0;
      charge (0);
   }
};
struct Row
{
   Poly p;
   Q rhs = 0;
   bool eq = false;
   double magnitude = 0, error = 0;
   bool
   affine () const
   {
      for (auto &t : p)
         if (t.first.size () != 1)
            return false;
      return true;
   }
   std::map<int, Q>
   a () const
   {
      need (affine ());
      std::map<int, Q> out;
      for (auto &t : p)
         out[t.first[0]] = t.second;
      return out;
   }
   Row
   reverse () const
   {
      need (eq);
      Row r = *this;
      r.rhs = -rhs;
      for (auto &t : r.p)
         t.second = -t.second;
      return r;
   }
};
struct Data
{
   std::vector<Q> lo, hi;
   std::set<int> binary;
   std::vector<Row> rows;
   std::map<int, Q> objective;
};
inline bool
allvalue (const std::map<int, Q> &a, int value)
{
   if (a.empty ())
      return false;
   for (auto &t : a)
      if (t.second != value)
         return false;
   return true;
}
inline std::set<int>
keys (const std::map<int, Q> &a)
{
   std::set<int> s;
   for (auto &t : a)
      s.insert (t.first);
   return s;
}
inline bool
subset (const std::set<int> &a, const std::set<int> &b)
{
   return std::includes (b.begin (), b.end (), a.begin (), a.end ());
}
struct Cost
{
   int row = -1, o = -1, w = -1, delta = -1;
   Q gamma = 0;
   Mon rest;
};
struct Absolute
{
   int row, y, sign;
   Q point;
};
struct Structure
{
   Data &data;
   Work &work;
   std::vector<Row> rows;
   std::set<int> used, roles, z;
   std::vector<std::vector<int>> b, y;
   std::vector<int> simplex, caprows, weight, chain;
   std::vector<Q> q, gamma, base;
   std::vector<std::vector<Q>> points;
   std::map<int, std::vector<int>> incidence, wrows;
   std::map<int, std::pair<int, int>> cols, links;
   std::map<int, Cost> costs;
   std::map<std::pair<int, int>, std::pair<int, int>> distance;
   std::map<std::tuple<int, int, int>, std::vector<Absolute>> absolute;
   std::vector<std::set<int>> cover;
   std::vector<int> coverrows, implicationrows;
   std::vector<std::pair<int, int>> implications;
   Q capacity = 0;
   int n = 0, K = 0, m = 0;
   bool single = false;
   void
   take (int r)
   {
      need (used.insert (r).second, "reused row");
   }
   void
   role (int v)
   {
      need (roles.insert (v).second, "alias");
   }
   Structure (Data &d, Work &w) : data (d), work (w), rows (d.rows) { recognize (); }
   void
   recognize ()
   {
      auto &d = data;
      for (int r = 0; r < (int)rows.size (); ++r)
         {
            work.charge ();
            auto &row = rows[r];
            if (row.eq && row.rhs < 0)
               row = row.reverse ();
            for (auto &term : row.p)
               for (int v : term.first)
                  incidence[v].push_back (r);
            if (row.eq && row.rhs == 1 && row.affine () && allvalue (row.a (), 1))
               {
                  b.emplace_back ();
                  for (auto &t : row.a ())
                     b.back ().push_back (t.first);
                  simplex.push_back (r);
                  take (r);
               }
         }
      need (!b.empty ());
      n = b.size ();
      K = b[0].size ();
      need (n > 0 && n < 25 && K > 0 && uint64_t (n) * n * (uint64_t (1) << n) < 50000000, "floor work");
      std::set<int> ball;
      for (auto &cs : b)
         {
            need ((int)cs.size () == K);
            for (int v : cs)
               {
                  role (v);
                  ball.insert (v);
                  need (d.lo[v] == 0 && d.hi[v] == 1);
               }
         }
      std::set<int> integerb;
      for (int v : ball)
         if (d.binary.count (v))
            integerb.insert (v);
      need (integerb.empty () || integerb == ball);
      single = integerb == ball;
      for (int r = 0; r < (int)rows.size (); ++r)
         if (!used.count (r) && rows[r].affine () && !rows[r].eq)
            {
               auto a = rows[r].a ();
               bool negative = !a.empty ();
               for (auto &t : a)
                  negative &= t.second < 0;
               if (negative && subset (keys (a), ball))
                  caprows.push_back (r);
            }
      need ((int)caprows.size () == K);
      capacity = -rows[caprows[0]].rhs;
      need (capacity >= 0);
      q.assign (n, -1);
      for (int k = 0; k < K; ++k)
         {
            int r = caprows[k];
            take (r);
            need (-rows[r].rhs == capacity);
            auto a = rows[r].a ();
            need ((int)a.size () == n);
            for (int c = 0; c < n; ++c)
               {
                  std::vector<int> found;
                  for (int v : b[c])
                     if (a.count (v))
                        found.push_back (v);
                  need (found.size () == 1);
                  int v = found[0];
                  cols[v] = { c, k };
                  Q value = -a[v];
                  need (value > 0 && (q[c] < 0 || q[c] == value));
                  q[c] = value;
               }
         }
      std::set<int> carriers;
      for (int r = 0; r < (int)rows.size (); ++r)
         if (!rows[r].affine ())
            {
               Row row = rows[r];
               int negatives = 0;
               for (auto &t : row.p)
                  if (t.first.size () == 1 && t.second == -1)
                     ++negatives;
               if (row.eq && negatives == 1)
                  row = row.reverse ();
               std::map<int, Q> linear;
               for (auto &t : row.p)
                  if (t.first.size () == 1)
                     linear[t.first[0]] = t.second;
               need (row.rhs == 0 && linear.size () == 1 && linear.begin ()->second == 1);
               int o = linear.begin ()->first;
               carriers.insert (o);
               rows[r] = row;
               take (r);
               for (auto &t : row.p)
                  if (t.first.size () > 1)
                     {
                        Mon bs, rest;
                        for (int v : t.first)
                           (ball.count (v) ? bs : rest).push_back (v);
                        need (bs.size () == 1 && t.second < 0);
                        int v = bs[0];
                        need (!costs.count (v));
                        Cost cost;
                        cost.row = r;
                        cost.o = o;
                        cost.rest = rest;
                        cost.gamma = -t.second;
                        costs[v] = cost;
                     }
            }
      need (costs.size () == ball.size ());
      for (auto &cs : b)
         {
            std::set<int> rs, os;
            for (int v : cs)
               {
                  need (costs.count (v));
                  rs.insert (costs[v].row);
                  os.insert (costs[v].o);
               }
            need ((int)rs.size () == (single ? K : 1) && (int)os.size () == (single ? K : 1),
                  "cost encoding");
         }
      need ((int)carriers.size () == n * (single ? K : 1));
      for (int r = 0; r < (int)rows.size (); ++r)
         if (!used.count (r) && rows[r].affine () && !rows[r].eq && rows[r].rhs == 0)
            {
               auto a = rows[r].a ();
               if (a.size () != 2)
                  continue;
               int v = -1, o = -1;
               for (auto &t : a)
                  {
                     if (t.second == 1 && d.objective.count (t.first))
                        v = t.first;
                     if (t.second == -1 && carriers.count (t.first))
                        o = t.first;
                  }
               if (v >= 0 && o >= 0)
                  {
                     need (!links.count (o));
                     links[o] = { v, r };
                     take (r);
                  }
            }
      need (links.size () == carriers.size () && (int)d.objective.size () == n);
      std::set<int> objective;
      for (auto &cs : b)
         {
            std::set<int> vs;
            for (int v : cs)
               {
                  need (links.count (costs[v].o));
                  vs.insert (links[costs[v].o].first);
               }
            need (vs.size () == 1);
            objective.insert (*vs.begin ());
         }
      need (objective == keys (d.objective));
      std::vector<std::set<int>> ysets (K);
      std::vector<std::vector<std::set<int>>> axes (n, std::vector<std::set<int>> (K));
      std::vector<std::map<int, Q>> coordinates (n);
      gamma.assign (n, -1);
      weight.assign (n, -2);
      for (auto &entry : costs)
         {
            int v = entry.first;
            Cost &cost = entry.second;
            int c = cols[v].first, k = cols[v].second;
            std::vector<std::tuple<int, int, Row>> candidates;
            for (int x : cost.rest)
               for (int r : incidence[x])
                  if (!used.count (r) && rows[r].eq && rows[r].rhs == 0 && rows[r].affine ())
                     {
                        Row row = rows[r];
                        auto a = row.a ();
                        if (a[x] == -1)
                           {
                              row = row.reverse ();
                              a = row.a ();
                           }
                        bool match = a[x] == 1 && a.size () >= 2;
                        for (auto &t : a)
                           if (t.first != x)
                              match &= t.second == -1;
                        if (match)
                           candidates.emplace_back (x, r, row);
                     }
            need (candidates.size () == 1);
            int delta, dr;
            Row row;
            std::tie (delta, dr, row) = candidates[0];
            rows[dr] = row;
            take (dr);
            distance[{ c, k }] = { delta, dr };
            role (delta);
            cost.delta = delta;
            need (cost.rest.size () == 1 || cost.rest.size () == 2);
            for (int x : cost.rest)
               if (x != delta)
                  cost.w = x;
            if (gamma[c] >= 0)
               need (gamma[c] == cost.gamma && weight[c] == cost.w);
            gamma[c] = cost.gamma;
            weight[c] = cost.w;
            for (auto &term : row.a ())
               if (term.first != delta)
                  {
                     int t = term.first;
                     role (t);
                     std::vector<Absolute> ars;
                     for (int r : incidence[t])
                        if (!used.count (r) && !rows[r].eq && rows[r].affine ())
                           {
                              auto a = rows[r].a ();
                              if (a.size () != 2 || a[t] != 1)
                                 continue;
                              for (auto &tt : a)
                                 if (tt.first != t && absq (tt.second) == 1)
                                    ars.push_back (
                                        { r, tt.first, tt.second > 0 ? 1 : -1, rows[r].rhs / tt.second });
                           }
                     need (ars.size () == 1 || ars.size () == 2);
                     auto first = ars[0];
                     for (auto &ar : ars)
                        need (ar.y == first.y && ar.point == first.point);
                     need (d.lo[first.y] <= first.point && first.point <= d.hi[first.y]);
                     if (ars.size () == 1)
                        need ((first.sign == -1 && first.point == d.lo[first.y])
                                  || (first.sign == 1 && first.point == d.hi[first.y]),
                              "face");
                     else
                        need (ars[0].sign != ars[1].sign);
                     absolute[{ c, k, t }] = ars;
                     ysets[k].insert (first.y);
                     axes[c][k].insert (first.y);
                     need (coordinates[c].emplace (first.y, first.point).second,
                           "duplicate coordinate role");
                     for (auto &ar : ars)
                        take (ar.row);
                  }
         }
      m = ysets[0].size ();
      need (m > 0);
      for (int c = 0; c < n; ++c)
         for (int k = 0; k < K; ++k)
            need (axes[c][k] == ysets[k], "coordinate incidence");
      y.resize (K);
      for (int k = 0; k < K; ++k)
         {
            need ((int)ysets[k].size () == m);
            y[k] = Mon (ysets[k].begin (), ysets[k].end ());
            auto signature = [&] (int v)
               {
                  std::vector<Q> key = { d.lo[v], d.hi[v] };
                  for (int c = 0; c < n; ++c)
                     key.push_back (coordinates[c].at (v));
                  return key;
               };
            std::sort (y[k].begin (), y[k].end (),
                       [&] (int a, int b) { return signature (a) < signature (b); });
            for (int v : y[k])
               role (v);
            if (k)
               for (int j = 0; j < m; ++j)
                  need (signature (y[k][j]) == signature (y[0][j]), "coordinate copies");
         }
      points.resize (n);
      for (int c = 0; c < n; ++c)
         for (int v : y[0])
            points[c].push_back (coordinates[c].at (v));
      base.resize (n);
      for (int c = 0; c < n; ++c)
         {
            int w = weight[c];
            if (w < 0)
               {
                  base[c] = 1;
                  continue;
               }
            need (!wrows.count (w));
            role (w);
            std::vector<int> rr;
            for (int r : incidence[w])
               if (!used.count (r))
                  {
                     Row row = rows[r];
                     need (row.affine ());
                     auto a = row.a ();
                     if (row.eq && a[w] == -1)
                        {
                           row = row.reverse ();
                           rows[r] = row;
                           a = row.a ();
                        }
                     need (a[w] == 1);
                     for (auto &t : a)
                        if (t.first != w)
                           {
                              need (t.second < 0 && d.binary.count (t.first));
                              z.insert (t.first);
                           }
                     if (row.eq)
                        need (rr.empty () && row.rhs >= 0);
                     else
                        need (row.rhs == 0);
                     rr.push_back (r);
                     take (r);
                  }
            need (!rr.empty ());
            bool equations = false;
            for (int r : rr)
               equations |= rows[r].eq;
            need (!equations || rr.size () == 1);
            base[c] = rows[rr[0]].eq ? rows[rr[0]].rhs : d.lo[w];
            need (base[c] >= 0 && d.lo[w] <= base[c]);
            wrows[w] = rr;
         }
      std::set<int> ys;
      std::map<int, std::pair<int, int>> coordinate;
      for (int k = 0; k < K; ++k)
         for (int j = 0; j < m; ++j)
            {
               ys.insert (y[k][j]);
               coordinate[y[k][j]] = { k, j };
            }
      std::vector<std::pair<int, int>> chains;
      for (int r = 0; r < (int)rows.size (); ++r)
         if (!used.count (r))
            {
               auto &row = rows[r];
               need (row.affine () && !row.eq);
               auto a = row.a ();
               int pos = -1, neg = -1;
               if (a.size () == 2)
                  for (auto &t : a)
                     {
                        if (t.second == 1)
                           pos = t.first;
                        if (t.second == -1)
                           neg = t.first;
                     }
               if (subset (keys (a), ys))
                  {
                     need (row.rhs == 0 && pos >= 0 && neg >= 0);
                     chains.emplace_back (pos, neg);
                  }
               else
                  {
                     need (subset (keys (a), d.binary));
                     for (auto &t : a)
                        z.insert (t.first);
                     if (row.rhs == 1 && allvalue (a, 1))
                        {
                           cover.push_back (keys (a));
                           coverrows.push_back (r);
                        }
                     else
                        {
                           need (row.rhs == 0 && pos >= 0 && neg >= 0);
                           implications.emplace_back (neg, pos);
                           implicationrows.push_back (r);
                        }
                  }
               take (r);
            }
      for (int v : z)
         {
            need (!ball.count (v));
            role (v);
         }
      std::set<int> expected = z;
      if (single)
         expected.insert (ball.begin (), ball.end ());
      need (expected == d.binary);
      chain.resize (K);
      std::iota (chain.begin (), chain.end (), 0);
      if (!chains.empty ())
         {
            need ((int)chains.size () == K - 1);
            std::map<int, int> edges;
            std::set<int> tails;
            int axis = coordinate[chains[0].first].second;
            for (auto t : chains)
               {
                  auto a = coordinate[t.first], b = coordinate[t.second];
                  need (a.second == axis && b.second == axis && !edges.count (a.first)
                        && !tails.count (b.first));
                  edges[a.first] = b.first;
                  tails.insert (b.first);
               }
            Mon heads;
            for (int k = 0; k < K; ++k)
               if (!tails.count (k))
                  heads.push_back (k);
            need (heads.size () == 1);
            chain = { heads[0] };
            while (edges.count (chain.back ()))
               {
                  chain.push_back (edges[chain.back ()]);
                  need ((int)chain.size () <= K);
               }
            need ((int)chain.size () == K);
         }
      std::set<int> finalroles = carriers;
      finalroles.insert (objective.begin (), objective.end ());
      for (int v : finalroles)
         role (v);
      need (roles.size () == d.lo.size () && used.size () == rows.size ());
      for (auto &entry : absolute)
         {
            int c, k, t;
            std::tie (c, k, t) = entry.first;
            need (d.lo[t] == 0);
            if (k)
               {
                  int yy = entry.second[0].y;
                  int axis = std::find (y[k].begin (), y[k].end (), yy) - y[k].begin ();
                  int other = -1;
                  for (auto &e : absolute)
                     if (std::get<0> (e.first) == c && std::get<1> (e.first) == 0
                         && e.second[0].y == y[0][axis])
                        other = std::get<2> (e.first);
                  need (other >= 0 && d.hi[other] == d.hi[t]);
               }
         }
      for (auto &e : distance)
         {
            int c = e.first.first, v = e.second.first;
            need (d.lo[v] == 0 && d.hi[v] == d.hi[distance[{ c, 0 }].first]);
         }
      for (int o : carriers)
         need (d.lo[o] == 0);
      for (int v : objective)
         need (d.lo[v] == 0);
      if (single)
         for (auto &cs : b)
            for (int v : cs)
               {
                  int o = costs[v].o, other = -1;
                  for (int b0 : cs)
                     if (cols[b0].second == 0)
                        other = costs[b0].o;
                  need (d.hi[o] == d.hi[other]);
               }
   }
   std::vector<Q>
   weights (uint64_t p, const std::map<int, uint64_t> &bits) const
   {
      std::vector<Q> out (n);
      for (int c = 0; c < n; ++c)
         {
            int w = weight[c];
            Q value = base[c];
            if (w >= 0)
               {
                  auto rr = wrows.at (w);
                  if (rows[rr[0]].eq)
                     {
                        value = rows[rr[0]].rhs;
                        for (auto &t : rows[rr[0]].a ())
                           if (t.first != w && (p & bits.at (t.first)))
                              value -= t.second;
                     }
                  else
                     for (int r : rr)
                        for (auto &t : rows[r].a ())
                           if (t.first != w && (p & bits.at (t.first)))
                              value = std::max (value, Q (-t.second));
               }
            out[c] = gamma[c] * value;
            exact (out[c]);
         }
      return out;
   }
   std::pair<std::vector<uint64_t>, std::map<int, uint64_t>>
   patterns ()
   {
      need (z.size () < 63, "scenario width");
      std::map<int, uint64_t> bits, closure;
      int i = 0;
      for (int v : z)
         bits[v] = uint64_t (1) << i++;
      closure = bits;
      bool changed = true;
      while (changed)
         {
            changed = false;
            for (auto e : implications)
               {
                  work.charge ();
                  auto a = closure[e.first] | closure[e.second];
                  if (a != closure[e.first])
                     {
                        closure[e.first] = a;
                        changed = true;
                     }
               }
         }
      std::vector<uint64_t> cv;
      for (auto &row : cover)
         {
            uint64_t a = 0;
            for (int v : row)
               a |= bits[v];
            cv.push_back (a);
         }
      std::sort (cv.begin (), cv.end (),
                 [] (uint64_t a, uint64_t b) { return __builtin_popcountll (a) < __builtin_popcountll (b); });
      cv.erase (std::unique (cv.begin (), cv.end ()), cv.end ());
      std::set<uint64_t> seen;
      std::vector<uint64_t> leaves;
      std::function<void (uint64_t)> visit = [&] (uint64_t p)
         {
            work.charge (1 + leaves.size ());
            if (seen.count (p))
               return;
            seen.insert (p);
            need (seen.size () <= 100000, "pattern storage");
            for (auto l : leaves)
               if ((l & p) == l)
                  return;
            uint64_t uncovered = 0;
            for (auto row : cv)
               {
                  work.charge ();
                  if (!(row & p))
                     {
                        uncovered = row;
                        break;
                     }
               }
            if (!uncovered)
               {
                  leaves.erase (std::remove_if (leaves.begin (), leaves.end (),
                                                [&] (uint64_t l) { return (l & p) == p; }),
                                leaves.end ());
                  leaves.push_back (p);
                  return;
               }
            for (auto b : bits)
               if (uncovered & b.second)
                  visit (p | closure[b.first]);
         };
      visit (0);
      need (!leaves.empty ());
      std::sort (leaves.begin (), leaves.end ());
      return { leaves, bits };
   }
};
struct Allowance
{
   Q capacity, error;
};
inline Allowance
allowances (Structure &s, double feastol)
{
   auto &d = s.data;
   need (feastol > 0 && feastol < 1);
   Q tau (feastol);
   auto bt = [&] (const Q &x) -> Q { return tau * std::max (Q (1), absq (x)) / (1 - tau); };
   std::vector<Q> eta;
   for (auto &row : s.rows)
      {
         Q S = std::max (Q (1), absq (row.rhs));
         Q scale = std::max (S, Q (row.magnitude) + Q (row.error));
         eta.push_back ((row.affine () ? tau * scale / (1 - tau) : tau) + Q (row.error));
      }
   Q eps = tau, total = std::accumulate (s.q.begin (), s.q.end (), Q (0)), maxsimplex = 0;
   for (int r : s.simplex)
      {
         need (eta[r] + s.K * eps < 1, "simplex band");
         maxsimplex = std::max (maxsimplex, eta[r]);
      }
   for (int r : s.coverrows)
      need (eta[r] + s.rows[r].p.size () * eps < 1, "scenario band");
   for (int r : s.implicationrows)
      need (eta[r] + 2 * eps < 1, "scenario band");
   Q qb = 0, qs = 0;
   for (int r : s.caprows)
      {
         qb = std::max (qb, Q (s.capacity + eta[r] + eps * total));
         qs = std::max (qs, Q ((s.capacity + eta[r] + bt (0) * total) / (1 - maxsimplex)));
      }
   Q loss = 0;
   for (int c = 0; c < s.n; ++c)
      {
         Q W, Omega, e = 0;
         int w = s.weight[c];
         if (w < 0)
            W = Omega = s.gamma[c];
         else
            {
               auto rr = s.wrows[w];
               if (s.rows[rr[0]].eq)
                  {
                     Q sum = 0;
                     for (auto t : s.rows[rr[0]].a ())
                        if (t.first != w)
                           sum -= t.second;
                     W = s.gamma[c] * (s.base[c] + sum);
                     e = s.gamma[c] * (eta[rr[0]] + eps * sum);
                  }
               else
                  {
                     W = s.base[c];
                     e = bt (d.lo[w]);
                     for (int r : rr)
                        {
                           Q largest = 0;
                           for (auto t : s.rows[r].a ())
                              if (t.first != w)
                                 {
                                    W = std::max (W, Q (-t.second));
                                    largest = std::max (largest, Q (-t.second));
                                 }
                           e = std::max (e, Q (eta[r] + eps * largest));
                        }
                     W *= s.gamma[c];
                     e *= s.gamma[c];
                  }
               Omega = s.gamma[c] * (d.hi[w] + bt (d.hi[w]));
               need (s.gamma[c] * s.base[c] >= e, "weight floor");
            }
         Q D = 0;
         for (int j = 0; j < s.m; ++j)
            {
               int y = s.y[0][j];
               D += std::max (absq (s.points[c][j] - d.lo[y]), absq (s.points[c][j] - d.hi[y]));
            }
         Q maximum = 0;
         for (int b : s.b[c])
            {
               auto cost = s.costs[b];
               int k = s.cols[b].second;
               auto dist = s.distance[{ c, k }];
               Q sigma = eta[dist.second];
               for (auto ar : s.absolute)
                  if (std::get<0> (ar.first) == c && std::get<1> (ar.first) == k)
                     {
                        Q am = bt (0);
                        for (auto row : ar.second)
                           am = std::max (am, eta[row.row]);
                        sigma += am;
                     }
               Q value;
               if (s.single)
                  value = D * (eps * W + e) + Omega * (1 + eps) * sigma + eta[cost.row]
                          + eta[s.links[cost.o].second];
               else
                  {
                     Q es = eta[s.simplex[c]], beta = bt (0), B = 1 + es + s.K * beta, A = 0;
                     for (int kk = 0; kk < s.K; ++kk)
                        {
                           int v = s.distance[{ c, kk }].first;
                           A = std::max (A, absq (d.lo[v] - bt (d.lo[v])));
                           A = std::max (A, absq (d.hi[v] + bt (d.hi[v])));
                        }
                     value = D * (es * W + e) + Omega * (B * sigma + s.K * beta * A) + eta[cost.row]
                             + eta[s.links[cost.o].second];
                  }
               maximum = std::max (maximum, value);
            }
         loss += maximum;
      }
   Q objectiveMagnitude = 0;
   for (auto term : d.objective)
      objectiveMagnitude += absq (term.second)
                            * std::max (absq (d.lo[term.first] - bt (d.lo[term.first])),
                                        absq (d.hi[term.first] + bt (d.hi[term.first])));
   Q objectiveDepth = Q (d.objective.size () + 2) * Q (std::numeric_limits<double>::epsilon ());
   need (objectiveDepth < Q (1, 4), "objective range");
   loss += objectiveDepth / (1 - objectiveDepth) * objectiveMagnitude;
   return { s.single ? qb : qs, loss };
}
inline double
certify (double value, int n, int m, int k)
{
   need (std::isfinite (value) && value >= 0);
   Q f = 1 - Q (2 * (2 * n + m + k + 6), uint64_t (1) << 53);
   return std::max (0., down (Q (value) * f));
}
inline double
lowerPositive (double v)
{
   need (std::isfinite (v) && (v == 0 || v >= std::numeric_limits<double>::min ()), "range");
   return v ? std::nextafter (v, -INFINITY) : 0.;
}
struct Floor
{
   double lower = 0;
   std::vector<Q> loads;
   std::vector<char> allowed;
};
inline std::vector<double>
blockCosts (Structure &s, const std::vector<int> &blocks, const std::vector<Q> &weights)
{
   int n = s.n, m = s.m;
   s.work.charge (uint64_t (m) * n * n * (blocks.size () + 1) + uint64_t (m) * (n + 2) * blocks.size () + n);
   std::vector<double> result (blocks.size (), 0), w (n);
   for (int c = 0; c < n; ++c)
      w[c] = down (weights[c]);
   for (int dim = 0; dim < m; ++dim)
      {
         std::vector<std::vector<double>> terms (n, std::vector<double> (n));
         for (int j = 0; j < n; ++j)
            for (int c = 0; c < n; ++c)
               {
                  double dist = down (absq (s.points[j][dim] - s.points[c][dim]));
                  terms[j][c] = w[c] * dist;
                  need (std::isfinite (terms[j][c])
                            && (terms[j][c] == 0 || terms[j][c] >= std::numeric_limits<double>::min ()),
                        "range");
               }
         for (size_t i = 0; i < blocks.size (); ++i)
            {
               double best = INFINITY;
               for (int j = 0; j < n; ++j)
                  {
                     double val = 0;
                     for (int rest = blocks[i]; rest; rest &= rest - 1)
                        val += terms[j][__builtin_ctz ((unsigned)rest)];
                     best = std::min (best, val);
                  }
               result[i] += best;
            }
      }
   for (double v : result)
      need (std::isfinite (v) && (v == 0 || v >= std::numeric_limits<double>::min ()), "range");
   return result;
}
inline Floor
floor (Structure &s, const Q &capacity)
{
   int n = s.n, k = s.K, m = s.m;
   need (n < 25);
   uint64_t N = uint64_t (1) << n, power3 = 1;
   for (int i = 0; i < n; ++i)
      {
         need (power3 < 50000000);
         power3 *= 3;
      }
   uint64_t C = k >= 2 ? (k - 2) * (power3 - 1) / 2 + N / 2 : 0;
   uint64_t estimate = (2 * n + uint64_t (m) * n * n + m * n + 2 * m + 4) * N + m * n * n + 2 * C;
   need (estimate + s.work.units < 50000000, "floor work");
   need (N * (64 + 16 * n) < 48 * 1024 * 1024, "storage");
   Floor out;
   out.loads.resize (N);
   out.allowed.resize (N);
   for (uint64_t mask = 0; mask < N; ++mask)
      {
         if (mask)
            {
               int c = __builtin_ctzll (mask);
               out.loads[mask] = out.loads[mask & (mask - 1)] + s.q[c];
            }
         out.allowed[mask] = out.loads[mask] <= capacity;
      }
   s.work.charge (N * n);
   std::map<int, uint64_t> bits;
   int pos = 0;
   for (int z : s.z)
      {
         need (pos < 63);
         bits[z] = uint64_t (1) << pos++;
      }
   auto weights = s.weights (0, bits);
   // Positive subset sums for every candidate coordinate; no median selection.
   std::vector<double> costs (N, 0), column (N), minima (N);
   std::vector<double> w (n);
   for (int c = 0; c < n; ++c)
      w[c] = down (weights[c]);
   for (int dim = 0; dim < m; ++dim)
      {
         std::fill (minima.begin (), minima.end (), INFINITY);
         for (int j = 0; j < n; ++j)
            {
               std::vector<double> term (n);
               for (int c = 0; c < n; ++c)
                  {
                     term[c] = w[c] * down (absq (s.points[j][dim] - s.points[c][dim]));
                     need (term[c] == 0 || term[c] >= std::numeric_limits<double>::min (), "underflow");
                  }
               column[0] = 0;
               for (uint64_t mask = 1; mask < N; ++mask)
                  {
                     column[mask] = column[mask & (mask - 1)] + term[__builtin_ctzll (mask)];
                     minima[mask] = std::min (minima[mask], column[mask]);
                  }
               s.work.charge (N * n);
            }
         for (uint64_t mask = 1; mask < N; ++mask)
            costs[mask] += minima[mask];
      }
   if (s.single)
      for (uint64_t mask = 0; mask < N; ++mask)
         if (!out.allowed[mask])
            costs[mask] = INFINITY;
   std::vector<double> prev = costs, cur (N);
   for (int layer = 2; layer <= k; ++layer)
      {
         std::fill (cur.begin (), cur.end (), INFINITY);
         cur[0] = 0;
         uint64_t begin = layer == k ? N - 1 : 1;
         for (uint64_t T = begin; T < N; ++T)
            {
               uint64_t anchor = T & (~T + 1), rest = T ^ anchor, sub = rest, count = 0;
               double value = INFINITY;
               do
                  {
                     uint64_t blk = sub | anchor;
                     value = std::min (value, costs[blk] + prev[T ^ blk]);
                     ++count;
                     if (!sub)
                        break;
                     sub = (sub - 1) & rest;
                  }
               while (true);
               cur[T] = value;
               s.work.charge (2 * count);
            }
         prev.swap (cur);
      }
   out.lower = certify (prev[N - 1], n, m, k);
   return out;
}
struct Search
{
   double lower = 0;
   uint64_t pattern = 0;
   Mon blocks;
   std::map<int, uint64_t> bits;
};
inline Search
partitions (Structure &s, const Floor &base, const Q &capacity)
{
   std::vector<Mon> parts;
   Mon path;
   // Include old and new outer buffers during growth, each inner capacity,
   // and allocator bookkeeping on the benchmark's standard library.
   size_t partbytes = 3 * sizeof (Mon) + 2 * s.K * sizeof (int) + 32;
   std::function<void (int)> visit = [&] (int rem)
      {
         s.work.charge ();
         need (parts.size () + 1 < 16 * 1024 * 1024 / partbytes, "partition storage");
         if (!rem)
            {
               Mon p = path;
               p.resize (s.K, 0);
               parts.push_back (p);
               return;
            }
         int left = s.K - path.size ();
         if (left == 1)
            {
               if (base.allowed[rem])
                  {
                     Mon p = path;
                     p.push_back (rem);
                     parts.push_back (p);
                  }
               return;
            }
         int anchor = rem & -rem;
         for (int sub = rem; sub; sub = (sub - 1) & rem)
            {
               s.work.charge ();
               if ((sub & anchor) && base.allowed[sub] && base.loads[rem ^ sub] <= (left - 1) * capacity)
                  {
                     path.push_back (sub);
                     visit (rem ^ sub);
                     path.pop_back ();
                  }
            }
      };
   visit ((1 << s.n) - 1);
   need (!parts.empty (), "no partitions");
   std::set<int> used;
   for (auto &p : parts)
      used.insert (p.begin (), p.end ());
   Mon blocks (used.begin (), used.end ()), lookup (1 << s.n);
   for (size_t j = 0; j < blocks.size (); ++j)
      lookup[blocks[j]] = j;
   s.work.charge (blocks.size () * s.n + parts.size () * s.K);
   auto patterns = s.patterns ();
   Search out;
   out.bits = patterns.second;
   double best = INFINITY;
   for (uint64_t pattern : patterns.first)
      {
         auto values = blockCosts (s, blocks, s.weights (pattern, out.bits));
         s.work.charge (parts.size () * (2 * s.K + 1));
         for (auto &p : parts)
            {
               double value = 0;
               for (int b : p)
                  value += values[lookup[b]];
               if (value < best)
                  {
                     best = value;
                     out.pattern = pattern;
                     out.blocks = p;
                  }
            }
      }
   out.blocks.erase (std::remove (out.blocks.begin (), out.blocks.end (), 0), out.blocks.end ());
   out.lower = certify (best, s.n, s.m, s.K);
   return out;
}
inline std::pair<std::vector<double>, Q>
witness (Structure &s, const Search &search)
{
   auto &d = s.data;
   auto weights = s.weights (search.pattern, search.bits);
   std::vector<std::pair<std::vector<Q>, int>> locations;
   for (int mask : search.blocks)
      {
         std::vector<Q> loc;
         for (int dim = 0; dim < s.m; ++dim)
            {
               Mon members;
               Q total = 0;
               for (int c = 0; c < s.n; ++c)
                  if (mask >> c & 1)
                     {
                        members.push_back (c);
                        total += weights[c];
                     }
               std::sort (members.begin (), members.end (),
                          [&] (int a, int b) { return s.points[a][dim] < s.points[b][dim]; });
               Q acc = 0;
               for (int c : members)
                  {
                     acc += weights[c];
                     if (2 * acc >= total)
                        {
                           loc.push_back (s.points[c][dim]);
                           break;
                        }
                  }
            }
         locations.push_back ({ loc, mask });
      }
   int axis = 0;
   for (auto &row : s.rows)
      if (row.affine () && !row.eq && row.rhs == 0 && row.a ().size () == 2)
         {
            auto a = row.a ();
            for (int j = 0; j < s.m; ++j)
               {
                  std::set<int> ys;
                  for (int k = 0; k < s.K; ++k)
                     ys.insert (s.y[k][j]);
                  if (subset (keys (a), ys))
                     axis = j;
               }
         }
   std::sort (locations.begin (), locations.end (),
              [&] (const auto &a, const auto &b) { return a.first[axis] > b.first[axis]; });
   while ((int)locations.size () < s.K)
      locations.push_back ({ locations.back ().first, 0 });
   std::vector<Q> x (d.lo.size (), 0);
   for (int z : s.z)
      x[z] = bool (search.pattern & search.bits.at (z));
   for (int c = 0; c < s.n; ++c)
      if (s.weight[c] >= 0)
         x[s.weight[c]] = Q (down (weights[c] / s.gamma[c]));
   for (int pos = 0; pos < s.K; ++pos)
      {
         int k = s.chain[pos];
         for (int j = 0; j < s.m; ++j)
            x[s.y[k][j]] = Q (locations[pos].first[j].convert_to<double> ());
         for (auto b : s.cols)
            if (b.second.second == k)
               x[b.first] = bool (locations[pos].second >> b.second.first & 1);
      }
   for (auto ar : s.absolute)
      {
         int t = std::get<2> (ar.first);
         auto a = ar.second[0];
         x[t] = Q (absq (x[a.y] - a.point).convert_to<double> ());
      }
   for (auto e : s.distance)
      {
         Q value = 0;
         for (auto ar : s.absolute)
            if (std::get<0> (ar.first) == e.first.first && std::get<1> (ar.first) == e.first.second)
               value += x[std::get<2> (ar.first)];
         x[e.second.first] = Q (value.convert_to<double> ());
      }
   for (auto entry : s.costs)
      {
         auto cost = entry.second;
         Q value = s.rows[cost.row].rhs;
         for (auto term : s.rows[cost.row].p)
            if (term.first != Mon{ cost.o })
               {
                  Q t = term.second;
                  for (int v : term.first)
                     t *= x[v];
                  value -= t;
               }
         x[cost.o] = Q (up (value));
      }
   for (auto link : s.links)
      x[link.second.first] = std::max (x[link.second.first], x[link.first]);
   std::vector<double> result;
   for (size_t v = 0; v < x.size (); ++v)
      {
         double value = x[v].convert_to<double> ();
         need (Q (value) == x[v] && d.lo[v] <= x[v] && x[v] <= d.hi[v], "witness bound");
         result.push_back (value);
      }
   for (auto row : d.rows)
      {
         Q value = 0;
         s.work.charge (row.p.size ());
         for (auto term : row.p)
            {
               Q t = term.second;
               for (int v : term.first)
                  t *= x[v];
               value += t;
            }
         need (row.eq ? value == row.rhs : value >= row.rhs, "witness row");
      }
   Q objective = 0;
   for (auto t : d.objective)
      objective += t.second * x[t.first];
   return { result, objective };
}
inline bool
precision (const Q &lower, const Q &value, const Q &eps, const Q *incumbent = nullptr)
{
   return eps > 0 && eps <= Q (1, 1000000000) && value - lower <= eps
          && (!incumbent || *incumbent >= lower - eps);
}
inline double
transportLower (const Q &external, const Q &scale, const Q &offset, const Q &shift)
{
   need (scale > 0, "objective scale");
   return down ((external - offset) / scale - shift);
}
}
#endif
