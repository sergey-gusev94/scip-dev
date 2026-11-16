/* Exact bounded geometry for affine multiple-choice hulls. No SCIP state. */
#ifndef SCIP_OPTION_HULL_HPP
#define SCIP_OPTION_HULL_HPP
#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <cmath>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

namespace optionhull
{
using Q = boost::multiprecision::cpp_rational;
using Z = boost::multiprecision::cpp_int;
using Vec = std::vector<Q>;
using Mat = std::vector<Vec>;
struct Refusal : std::runtime_error
{
   using std::runtime_error::runtime_error;
};
inline Q
absq (const Q &a)
{
   return a < 0 ? -a : a;
}
inline Q
maxq (Q a, Q b)
{
   return a > b ? a : b;
}
inline Q
minq (Q a, Q b)
{
   return a < b ? a : b;
}
struct Work
{
   // Four-period calibration cost 4565662, with the original 4000000/3020000 headroom.
   long left = 6047235;
   bool (*stop) (void *) = nullptr;
   void *stopdata = nullptr;
   bool stopped = false;
   long untilcheck = 0;
   void
   checkpoint ()
   {
      if (stopped || (stop && stop (stopdata)))
      {
         stopped = true;
         throw Refusal ("caller stopped");
      }
   }
   void
   charge (long n = 1)
   {
      if (n < 0 || n > left)
      {
         left = -1;
         throw Refusal ("work limit");
      }
      left -= n;
      if (n >= untilcheck)
      {
         checkpoint ();
         untilcheck = 256;
      }
      else
         untilcheck -= n;
   }
   Q
   number (Q q)
   {
      charge ();
      Z a = numerator (q), b = denominator (q);
      if (a < 0)
         a = -a;
      if ((a != 0 && boost::multiprecision::msb (a) > 4095) || boost::multiprecision::msb (b) > 4095)
         throw Refusal ("bit limit");
      return q;
   }
};
inline Q
exact (double v)
{
   if (!std::isfinite (v))
      throw Refusal ("nonfinite data");
   return Q (v);
}
inline double
up (const Q &v)
{
   double x = v.convert_to<double> ();
   if (!std::isfinite (x))
      throw Refusal ("overflow");
   if (Q (x) < v)
      x = std::nextafter (x, INFINITY);
   if (!std::isfinite (x) || Q (x) < v)
      throw Refusal ("outward conversion");
   return x;
}
inline Q
dot (const Vec &a, const Vec &b, Work &w)
{
   Q q = 0;
   w.charge (a.size ());
   for (size_t i = 0; i < a.size (); ++i)
      q += a[i] * b[i];
   return w.number (q);
}
inline bool
nonzero (const Vec &a)
{
   for (auto &x : a)
      if (x != 0)
         return true;
   return false;
}
inline Vec
neg (Vec a)
{
   for (auto &x : a)
      x = -x;
   return a;
}
inline Vec
norm (Vec a, bool line = false)
{
   for (auto &x : a)
      if (x != 0)
      {
         Q v = line ? x : absq (x);
         for (auto &z : a)
            z /= v;
         return a;
      }
   return {};
}
inline bool
invert (const Mat &m, Mat &inv, Work &w)
{
   int n = m.size ();
   w.charge (2 * n * n + 1);
   Mat a = m;
   for (int i = 0; i < n; ++i)
      for (int j = 0; j < n; ++j)
         a[i].push_back (Q (i == j));
   for (int j = 0; j < n; ++j)
   {
      int p = j;
      while (p < n && a[p][j] == 0)
         ++p;
      if (p == n)
         return false;
      std::swap (a[p], a[j]);
      Q t = a[j][j];
      for (auto &x : a[j])
         x = w.number (x / t);
      for (int i = 0; i < n; ++i)
         if (i != j && a[i][j] != 0)
         {
            t = a[i][j];
            for (int k = 0; k < 2 * n; ++k)
               a[i][k] = w.number (a[i][k] - t * a[j][k]);
         }
   }
   inv.clear ();
   for (auto &row : a)
      inv.emplace_back (row.begin () + n, row.end ());
   return true;
}
inline int
rank (Mat a, Work &w)
{
   w.charge (a.size () + 1);
   if (a.empty ())
      return 0;
   int k = 0, n = a[0].size ();
   for (int j = 0; j < n && k < (int)a.size (); ++j)
   {
      int p = k;
      while (p < (int)a.size () && a[p][j] == 0)
         ++p;
      if (p == (int)a.size ())
         continue;
      std::swap (a[p], a[k]);
      Q t = a[k][j];
      for (auto &x : a[k])
         x = w.number (x / t);
      for (int i = k + 1; i < (int)a.size (); ++i)
         if (a[i][j] != 0)
         {
            t = a[i][j];
            for (int h = j; h < n; ++h)
               a[i][h] = w.number (a[i][h] - t * a[k][h]);
         }
      ++k;
   }
   return k;
}
inline long
choose (int n, int k)
{
   long r = 1;
   for (int i = 1; i <= k; ++i)
   {
      if (r > 50000)
         return 50001;
      r = r * (n - k + i) / i;
   }
   return r;
}
template <class F>
void
combinations (int n, int k, F f)
{
   if (k < 0 || k > n)
      return;
   std::vector<int> ix (k);
   for (int i = 0; i < k; ++i)
      ix[i] = i;
   if (k == 0)
   {
      f (ix);
      return;
   }
   while (true)
   {
      f (ix);
      int j = k - 1;
      while (j >= 0 && ix[j] == n - k + j)
         --j;
      if (j < 0)
         break;
      ++ix[j];
      for (int h = j + 1; h < k; ++h)
         ix[h] = ix[h - 1] + 1;
   }
}
struct Coordinates
{
   Vec x0;
   Mat N;
   std::vector<int> free;
};
inline Coordinates
coordinates (Mat a, Vec b, int n, Work &w)
{
   w.charge (a.size () * (n + 1) + 1);
   for (size_t i = 0; i < a.size (); ++i)
      a[i].push_back (b[i]);
   int k = 0;
   std::vector<int> piv;
   for (int j = 0; j < n && k < (int)a.size (); ++j)
   {
      int p = k;
      while (p < (int)a.size () && a[p][j] == 0)
         ++p;
      if (p == (int)a.size ())
         continue;
      std::swap (a[p], a[k]);
      Q t = a[k][j];
      for (auto &x : a[k])
         x = w.number (x / t);
      for (int i = 0; i < (int)a.size (); ++i)
         if (i != k && a[i][j] != 0)
         {
            t = a[i][j];
            for (int h = 0; h <= n; ++h)
               a[i][h] = w.number (a[i][h] - t * a[k][h]);
         }
      piv.push_back (j);
      ++k;
   }
   for (auto &row : a)
   {
      bool nz = false;
      for (int j = 0; j < n; ++j)
         nz |= row[j] != 0;
      if (!nz && row[n] != 0)
         throw Refusal ("inconsistent equality");
   }
   Coordinates c;
   c.x0 = Vec (n);
   for (int j = 0; j < n; ++j)
      if (std::find (piv.begin (), piv.end (), j) == piv.end ())
         c.free.push_back (j);
   c.N = Mat (n, Vec (c.free.size ()));
   for (size_t j = 0; j < c.free.size (); ++j)
      c.N[c.free[j]][j] = 1;
   for (size_t i = 0; i < piv.size (); ++i)
   {
      c.x0[piv[i]] = a[i][n];
      for (size_t j = 0; j < c.free.size (); ++j)
         c.N[piv[i]][j] = -a[i][c.free[j]];
   }
   return c;
}
inline Mat
vertices (const Mat &A, const Vec &b, int d, Work &w)
{
   std::map<Vec, Q> unique;
   for (size_t i = 0; i < A.size (); ++i)
   {
      w.charge (A[i].size ());
      Q scale = 0;
      for (auto &x : A[i])
         if (x != 0)
         {
            scale = absq (x);
            break;
         }
      if (scale == 0)
      {
         if (b[i] < 0)
            throw Refusal ("empty option");
         continue;
      }
      Vec row = A[i];
      for (auto &x : row)
         x /= scale;
      Q v = b[i] / scale;
      auto it = unique.find (row);
      if (it == unique.end () || v < it->second)
         unique[row] = v;
   }
   Mat a;
   Vec bb;
   for (auto &item : unique)
   {
      a.push_back (item.first);
      bb.push_back (item.second);
   }
   if (d == 0)
      return Mat (1, Vec ());
   if ((int)a.size () < d || choose (a.size (), d) > 50000)
      throw Refusal ("vertex budget");
   std::set<Vec> pp;
   combinations (a.size (), d,
                 [&] (const std::vector<int> &ix)
                 {
                    w.charge ();
                    Mat basis, inv;
                    Vec rhs;
                    for (int i : ix)
                    {
                       basis.push_back (a[i]);
                       rhs.push_back (bb[i]);
                    }
                    if (!invert (basis, inv, w))
                       return;
                    Vec p;
                    for (auto &row : inv)
                       p.push_back (dot (row, rhs, w));
                    for (size_t i = 0; i < a.size (); ++i)
                       if (dot (a[i], p, w) > bb[i])
                          return;
                    pp.insert (p);
                 });
   if (pp.empty ())
      throw Refusal ("no option vertex");
   return Mat (pp.begin (), pp.end ());
}
inline Vec
cross (const Vec &a, const Vec &b)
{
   return { a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0] };
}
// A vertex list alone does not prove compactness. Nonnegative exact duals
// for both signs of every free coordinate rule out every recession ray.
inline void
checkBounded (const Mat &A, const Vec &b, const Mat &points, int d, Work &w)
{
   for (int j = 0; j < d; ++j)
      for (int sign : { 1, -1 })
      {
         Vec n (d);
         n[j] = sign;
         Vec p = points[0];
         Q best = dot (n, p, w);
         for (auto &v : points)
         {
            Q q = dot (n, v, w);
            if (q > best)
            {
               best = q;
               p = v;
            }
         }
         std::vector<int> active;
         for (size_t i = 0; i < A.size (); ++i)
            if (dot (A[i], p, w) == b[i])
               active.push_back (i);
         if (choose (active.size (), d) > 50000)
            throw Refusal ("compactness basis budget");
         bool found = false;
         combinations (active.size (), d,
                       [&] (const std::vector<int> &ix)
                       {
                          w.charge ();
                          if (found)
                             return;
                          Mat transpose (d, Vec (d)), inv;
                          for (int h = 0; h < d; ++h)
                             for (int k = 0; k < d; ++k)
                                transpose[h][k] = A[active[ix[k]]][h];
                          if (!invert (transpose, inv, w))
                             return;
                          Vec lam;
                          for (auto &r : inv)
                          {
                             Q q = dot (r, n, w);
                             if (q < 0)
                                return;
                             lam.push_back (q);
                          }
                          for (int h = 0; h < d; ++h)
                          {
                             Q q = 0;
                             for (int k = 0; k < d; ++k)
                                q += lam[k] * A[active[ix[k]]][h];
                             if (q != n[h])
                                return;
                          }
                          found = true;
                       });
         if (!found)
            throw Refusal ("unbounded nominal option");
      }
}
inline Mat
normals (const std::vector<Mat> &points, int d, Work &w)
{
   std::set<Vec> ds;
   for (auto &pp : points)
   {
      if (choose (pp.size (), 2) > 8192)
         throw Refusal ("vertex pairs");
      combinations (pp.size (), 2,
                    [&] (const std::vector<int> &ix)
                    {
                       w.charge (d);
                       Vec v (d);
                       for (int j = 0; j < d; ++j)
                          v[j] = pp[ix[1]][j] - pp[ix[0]][j];
                       v = norm (v, true);
                       if (!v.empty ())
                          ds.insert (v);
                       if (ds.size () > 128)
                          throw Refusal ("direction budget");
                    });
   }
   Mat D (ds.begin (), ds.end ());
   int r = rank (D, w);
   Mat E (d, Vec (d));
   for (int i = 0; i < d; ++i)
      E[i][i] = 1;
   std::set<Vec> cand (ds);
   for (auto &e : E)
      cand.insert (e);
   if (d == 2)
      for (auto &u : D)
         cand.insert ({ -u[1], u[0] });
   else
   {
      Mat all = D;
      all.insert (all.end (), E.begin (), E.end ());
      combinations (all.size (), 2,
                    [&] (const std::vector<int> &ix)
                    {
                       w.charge (3);
                       Vec c = norm (cross (all[ix[0]], all[ix[1]]), true);
                       if (!c.empty ())
                          cand.insert (c);
                    });
      if (r == 2)
      {
         Vec ww;
         for (size_t i = 0; i < D.size () && ww.empty (); ++i)
            for (size_t j = i + 1; j < D.size (); ++j)
            {
               Vec c = cross (D[i], D[j]);
               if (nonzero (c))
               {
                  ww = c;
                  break;
               }
            }
         for (auto &u : D)
            cand.insert (cross (ww, u));
      }
   }
   std::set<Vec> out;
   for (auto &nn : cand)
      if (nonzero (nn))
         for (int sign : { 1, -1 })
         {
            Vec c = norm (sign == 1 ? nn : neg (nn));
            bool orth = true;
            for (auto &u : D)
               if (dot (c, u, w) != 0)
               {
                  orth = false;
                  break;
               }
            if (orth)
            {
               out.insert (c);
               continue;
            }
            Mat ext = D;
            ext.push_back (c);
            if (rank (ext, w) != r)
               continue;
            Mat faceDirections;
            for (auto &pp : points)
            {
               Q h = dot (c, pp[0], w);
               for (auto &p : pp)
                  h = maxq (h, dot (c, p, w));
               Mat face;
               for (auto &p : pp)
                  if (dot (c, p, w) == h)
                     face.push_back (p);
               for (size_t j = 1; j < face.size (); ++j)
               {
                  Vec v (d);
                  for (int i = 0; i < d; ++i)
                     v[i] = face[j][i] - face[0][i];
                  faceDirections.push_back (v);
               }
            }
            if (rank (faceDirections, w) == r - 1)
               out.insert (c);
         }
   if (out.size () > 256)
      throw Refusal ("normal budget");
   return Mat (out.begin (), out.end ());
}
struct Row
{
   std::map<int, Q> a;
   Q b;
};
struct Bound
{
   Q lo, hi;
   bool lower = false, upper = false, integer = false;
};
struct Component
{
   std::vector<int> B, G;
   bool nulloption;
   Mat normals;
   Coordinates coordinates;
   std::vector<Mat> points;
   Q depth;
   Mat comparison;
};
inline std::vector<Component>
detect (const std::vector<Row> &rows, const std::vector<Bound> &bounds, Work &w)
{
   std::map<int, std::vector<int>> incidence;
   std::map<std::vector<int>, bool> groups;
   std::set<std::pair<std::map<int, Q>, Q>> rowKeys;
   for (size_t j = 0; j < rows.size (); ++j)
   {
      auto &row = rows[j];
      w.charge (2 * row.a.size () + 1);
      rowKeys.insert ({ row.a, row.b });
      for (auto &kv : row.a)
         incidence[kv.first].push_back (j);
      if (row.a.size () < 2 || row.a.size () > 32)
         continue;
      Q c = row.a.begin ()->second;
      bool ok = c > 0 && row.b == c;
      std::vector<int> G;
      for (auto &kv : row.a)
      {
         auto &b = bounds[kv.first];
         ok &= b.integer && b.lower && b.upper && b.lo == 0 && b.hi == 1 && kv.second == c;
         G.push_back (kv.first);
      }
      if (ok)
         groups[G] = false;
   }
   std::vector<Component> result;
   for (auto &gg : groups)
   {
      auto G = gg.first;
      std::set<int> gs (G.begin (), G.end ()), incident, block, opts, pure;
      Q scale = 0;
      for (int i : G)
      {
         w.charge (incidence[i].size ());
         for (int j : incidence[i])
            incident.insert (j);
      }
      bool eq = false;
      for (int j : incident)
      {
         auto &row = rows[j];
         w.charge (3 * row.a.size () + 1);
         bool in = true, all = true;
         Q first = row.a.begin ()->second;
         for (auto &kv : row.a)
         {
            in &= gs.count (kv.first) > 0;
            all &= kv.second == first;
         }
         if (in && all && row.a.size () == G.size () && first < 0 && row.b == first)
            eq = true;
         bool integeroutside = false, continuous = false;
         for (auto &kv : row.a)
         {
            integeroutside |= bounds[kv.first].integer && !gs.count (kv.first);
            continuous |= !bounds[kv.first].integer;
         }
         if (!integeroutside && continuous)
         {
            opts.insert (j);
            for (auto &kv : row.a)
               if (!bounds[kv.first].integer)
                  block.insert (kv.first);
         }
      }
      if (block.empty () || (!eq && G.size () == 32))
         continue;
      for (int v : block)
         for (int j : incidence[v])
         {
            w.charge (rows[j].a.size () + 1);
            bool in = true;
            for (auto &kv : rows[j].a)
               in &= block.count (kv.first) > 0;
            if (in)
               pure.insert (j);
         }
      std::map<int, int> parent;
      for (int v : block)
         parent[v] = v;
      auto root = [&] (int v)
      {
         while (parent[v] != v)
         {
            w.charge ();
            parent[v] = parent[parent[v]];
            v = parent[v];
         }
         return v;
      };
      std::set<int> all = opts;
      all.insert (pure.begin (), pure.end ());
      for (int j : all)
      {
         w.charge (rows[j].a.size () + 1);
         int first = -1;
         for (auto &kv : rows[j].a)
            if (block.count (kv.first))
            {
               if (first < 0)
                  first = kv.first;
               else
                  parent[root (kv.first)] = root (first);
            }
      }
      std::map<int, std::vector<int>> blocks;
      for (int v : block)
         blocks[root (v)].push_back (v);
      for (auto &entry : blocks)
      {
         auto B = entry.second;
         if (B.size () > 8)
            continue;
         int n = B.size ();
         std::set<int> bs (B.begin (), B.end ());
         Mat A, C, eqA;
         Vec b, eqb;
         std::set<int> relevant;
         for (int v : B)
         {
            w.charge (incidence[v].size ());
            for (int j : incidence[v])
               if (all.count (j))
                  relevant.insert (j);
         }
         for (int j : relevant)
         {
            auto &row = rows[j];
            w.charge (row.a.size () + B.size () + G.size () + 1);
            Vec aa, cc;
            for (int v : B)
               aa.push_back (row.a.count (v) ? row.a.at (v) : Q (0));
            for (int v : G)
               cc.push_back (row.a.count (v) ? row.a.at (v) : Q (0));
            A.push_back (aa);
            C.push_back (cc);
            b.push_back (row.b);
            if (!nonzero (cc))
            {
               w.charge (row.a.size () + 1);
               std::map<int, Q> opposite;
               for (auto &kv : row.a)
                  opposite[kv.first] = -kv.second;
               if (rowKeys.count ({ opposite, -row.b }))
               {
                  eqA.push_back (aa);
                  eqb.push_back (row.b);
               }
            }
         }
         for (int i = 0; i < n; ++i)
            for (int sign : { 1, -1 })
            {
               auto &bd = bounds[B[i]];
               if ((sign == 1 && !bd.upper) || (sign == -1 && !bd.lower))
                  continue;
               Vec aa (n);
               aa[i] = sign;
               A.push_back (aa);
               C.emplace_back (G.size ());
               b.push_back (sign == 1 ? bd.hi : Q (-bd.lo));
            }
         Coordinates co = coordinates (eqA, eqb, n, w);
         int d = co.free.size ();
         if (d < 2 || d > 3)
            continue;
         Mat ar;
         Vec br;
         for (size_t j = 0; j < A.size (); ++j)
         {
            Vec aa (d);
            for (int h = 0; h < d; ++h)
            {
               Vec col;
               for (auto &row : co.N)
                  col.push_back (row[h]);
               aa[h] = dot (A[j], col, w);
            }
            ar.push_back (aa);
            br.push_back (b[j] - dot (A[j], co.x0, w));
         }
         int K = G.size () + !eq;
         std::vector<Mat> pp, fp;
         try
         {
            for (int k = 0; k < K; ++k)
            {
               Vec rhs = br;
               if (k < (int)G.size ())
                  for (size_t j = 0; j < rhs.size (); ++j)
                     rhs[j] -= C[j][k];
               Mat pts = vertices (ar, rhs, d, w);
               pp.push_back (pts);
               Mat full;
               for (auto &p : pts)
               {
                  Vec x = co.x0;
                  for (int i = 0; i < n; ++i)
                     x[i] += dot (co.N[i], p, w);
                  full.push_back (x);
               }
               fp.push_back (full);
            }
            Vec firstSide = br;
            for (size_t j = 0; j < firstSide.size (); ++j)
               firstSide[j] -= C[j][0];
            checkBounded (ar, firstSide, pp[0], d, w);
            Mat dirs = normals (pp, d, w), ra = ar;
            Vec rb = br;
            for (size_t j = 0; j < rb.size (); ++j)
            {
               Q sum = 0;
               for (auto &v : C[j])
                  sum += v;
               rb[j] -= sum / K;
            }
            for (int i = 0; i < n; ++i)
            {
               Q lo = 0, hi = 0;
               for (auto &pts : fp)
               {
                  Q l = pts[0][i], u = l;
                  for (auto &p : pts)
                  {
                     l = minq (l, p[i]);
                     u = maxq (u, p[i]);
                  }
                  lo += l / K;
                  hi += u / K;
               }
               ra.push_back (co.N[i]);
               rb.push_back (hi - co.x0[i]);
               ra.push_back (neg (co.N[i]));
               rb.push_back (co.x0[i] - lo);
            }
            Mat rp = vertices (ra, rb, d, w);
            Q depth = 0;
            for (auto &dir : dirs)
            {
               Q rhs = 0, lo = 0, hi = 0;
               bool first = true;
               for (auto &pts : pp)
               {
                  Q h = dot (dir, pts[0], w);
                  for (auto &p : pts)
                  {
                     Q x = dot (dir, p, w);
                     h = maxq (h, x);
                     if (first)
                     {
                        lo = hi = x;
                        first = false;
                     }
                     lo = minq (lo, x);
                     hi = maxq (hi, x);
                  }
                  rhs += h / K;
               }
               Q sup = dot (dir, rp[0], w);
               for (auto &p : rp)
                  sup = maxq (sup, dot (dir, p, w));
               Q gap = sup - rhs;
               if (gap > maxq (Q (1) / 1000000, (hi - lo) / 20))
                  depth = maxq (depth, gap);
            }
            if (depth > 0)
               result.push_back ({ B, G, !eq, dirs, co, fp, depth, rp });
         }
         catch (const Refusal &)
         {
            if (w.left < 0 || w.stopped)
               throw;
         }
      }
   }
   return result;
}
} // namespace optionhull
#endif
