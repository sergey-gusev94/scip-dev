/* Shared small structure for exact-oracle and native acceptance tests. */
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

static Data
differentCustomerAxes ()
{
   Data d;
   Mon b = { variable (d, 0, 1, true), variable (d, 0, 1, true) };
   for (int c = 0; c < 2; ++c)
      {
         int y = variable (d, 0, 5), t = variable (d, 0, 10);
         int delta = variable (d, 0, 10), o = variable (d, 0, 10), v = variable (d, 0, 10);
         d.objective[v] = 1;
         Q point = c ? 3 : 1;
         row (d, { { { b[c] }, 1 } }, 1, true);
         row (d, { { { t }, 1 }, { { y }, -1 } }, -point);
         row (d, { { { t }, 1 }, { { y }, 1 } }, point);
         row (d, { { { delta }, 1 }, { { t }, -1 } }, 0, true);
         row (d, { { { o }, 1 }, { { b[c], delta }, -2 } }, 0);
         row (d, { { { v }, 1 }, { { o }, -1 } }, 0);
      }
   row (d, { { { b[0] }, -1 }, { { b[1] }, -1 } }, -2);
   return d;
}

static Data
scenarioToy ()
{
   Data d = toy ();
   Work work (30);
   Structure original (d, work);
   int z = variable (d, 0, 1, true), implied = variable (d, 0, 1, true);
   for (int c = 0; c < original.n; ++c)
      {
         int w = variable (d, 1, 2);
         row (d, { { { w }, 1 }, { { z }, -1 } }, 1, true);
         for (int b : original.b[c])
            {
               auto &r = d.rows[original.costs[b].row];
               Poly p;
               for (auto term : r.p)
                  {
                     Mon monomial = term.first;
                     if (monomial.size () > 1)
                        monomial.push_back (w);
                     p[monomial] = term.second;
                  }
               r.p = std::move (p);
            }
      }
   row (d, { { { z }, 1 } }, 1);
   row (d, { { { implied }, 1 }, { { z }, -1 } }, 0);
   return d;
}

static Data
malformedCoordinateIncidence (bool duplicate)
{
   Data d = toy ();
   Work work (30);
   Structure original (d, work);
   for (int k = 0; k < original.K; ++k)
      {
         int y = duplicate ? original.y[k][0] : variable (d, 0, 1);
         int t = variable (d, 0, 1);
         row (d, { { { t }, 1 }, { { y }, -1 } }, 0);
         row (d, { { { t }, 1 }, { { y }, 1 } }, 0);
         auto distance = original.distance.at ({ 0, k });
         d.rows[distance.second].p[Mon{ t }] = -1;
         d.hi[distance.first] = 2;
      }
   return d;
}
