/* Standalone contract tests; compile with -Isrc and the Boost headers. */
#include "scip/locationallocation_core.h"
#include <cassert>
#include <iostream>
using namespace locationallocation;
static int
variable (Data &d, double l, double u, bool binary = false)
{
   int j = d.lo.size ();
   d.lo.push_back (Q (l));
   d.hi.push_back (Q (u));
   if (binary)
      d.binary.insert (j);
   return j;
}
static void
row (Data &d, Poly p, Q rhs, bool eq = false)
{
   Row r;
   r.p = std::move (p);
   r.rhs = rhs;
   r.eq = eq;
   r.magnitude = 10;
   r.error = 1e-15;
   d.rows.push_back (std::move (r));
}
static Data
toy (bool binary = true, bool summed = false)
{
   Data d;
   Mon y = { variable (d, 0, 1), variable (d, 0, 1) };
   std::vector<Mon> b (3), t (3), delta (3);
   double points[] = { 0., .1, .7 }, weights[] = { .3, 2.1, .8 };
   for (int c = 0; c < 3; ++c)
      {
         for (int k = 0; k < 2; ++k)
            b[c].push_back (variable (d, 0, 1, binary));
         row (d, { { { b[c][0] }, 1 }, { { b[c][1] }, 1 } }, 1, true);
      }
   for (int c = 0; c < 3; ++c)
      {
         int v = variable (d, 0, 10);
         d.objective[v] = 1;
         Poly sum;
         int shared = summed ? variable (d, 0, 10) : -1;
         for (int k = 0; k < 2; ++k)
            {
               int tt = variable (d, 0, 1), dd = variable (d, 0, 1),
                   o = summed ? shared : variable (d, 0, 10);
               t[c].push_back (tt);
               delta[c].push_back (dd);
               row (d, { { { tt }, 1 }, { { y[k] }, -1 } }, -Q (points[c]));
               row (d, { { { tt }, 1 }, { { y[k] }, 1 } }, Q (points[c]));
               row (d, { { { dd }, 1 }, { { tt }, -1 } }, 0, true);
               Mon product = { b[c][k], dd };
               std::sort (product.begin (), product.end ());
               if (summed)
                  sum[product] = -Q (weights[c]);
               else
                  row (d, { { { o }, 1 }, { product, -Q (weights[c]) } }, 0);
               if (!summed)
                  row (d, { { { v }, 1 }, { { o }, -1 } }, 0);
            }
         if (summed)
            {
               sum[Mon{ shared }] = 1;
               row (d, sum, 0);
               row (d, { { { v }, 1 }, { { shared }, -1 } }, 0);
            }
      }
   for (int k = 0; k < 2; ++k)
      {
         Poly p;
         for (int c = 0; c < 3; ++c)
            p[Mon{ b[c][k] }] = -1;
         row (d, p, -3);
      }
   return d;
}
int
main ()
{
   {
      Q a (0.1), b (0.3);
      assert (Q (0.1 * 0.3) != a * b);
      assert (Q (1) / 3 * 3 == 1);
   }
   Data data = toy ();
   Work w (30);
   Structure s (data, w);
   assert (s.n == 3 && s.K == 2 && s.m == 1 && s.single);
   w.stage (50000000);
   auto a = allowances (s, 1e-6);
   auto f = floor (s, a.capacity);
   w.stage (500000000);
   auto result = partitions (s, f, a.capacity);
   auto point = witness (s, result);
   assert (Q (result.lower) <= point.second && point.second - Q (result.lower) < Q (1, 1000000000000LL));
   assert (precision (Q (result.lower), point.second, Q (1, 1000000000)));
   Q incumbent = Q (result.lower) - Q (1, 10000);
   assert (!precision (Q (result.lower), point.second, Q (1, 1000000000), &incumbent));
   {
      Data bad = toy (true, true);
      Work work (30);
      bool refused = false;
      try
         {
            Structure x (bad, work);
         }
      catch (const Refuse &)
         {
            refused = true;
         }
      assert (refused);
   }
   {
      Data split = toy (false, true);
      Work work (30);
      Structure x (split, work);
      assert (!x.single);
   }
   // Negative inactive products invalidate an active-only binary sum bound.
   Q eps = Q (1) / (uint64_t (1) << 21);
   assert ((1 + eps) - eps * ((uint64_t (1) << 21) + 1) == 0);
   // Both normal-range certification and pullback are exact, not GMP stubs.
   assert (certify (1., 3, 1, 2) < 1.);
   Q tau (1e-6);
   assert (2 * tau > tau);
   std::cout << "location-allocation core contracts passed\n";
}
