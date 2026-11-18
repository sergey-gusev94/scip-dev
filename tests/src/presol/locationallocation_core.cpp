#include "locationallocation_fixture.h"
int
main ()
{
   {
      int original = std::fegetround ();
      assert (std::fesetround (FE_DOWNWARD) == 0);
      bool refused = false;
      try
         {
            Work work (1);
         }
      catch (const Refuse &)
         {
            refused = true;
         }
      assert (refused && std::fegetround () == FE_DOWNWARD);
      assert (std::fesetround (original) == 0);
   }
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
   for (int kind = 0; kind < 3; ++kind)
      {
         auto bad = kind == 2 ? differentCustomerAxes () : malformedCoordinateIncidence (kind == 1);
         Work work (30);
         bool refused = false;
         try
            {
               Structure x (bad, work);
            }
         catch (const Refuse &e)
            {
               assert (std::string (e.what ()) == (kind == 1 ? "duplicate coordinate role" : "coordinate incidence"));
               refused = true;
            }
         assert (refused);
      }
   Q incumbent = Q (result.lower) - Q (1, 10000);
   assert (!precision (Q (result.lower), point.second, Q (1, 1000000000), &incumbent));
   {
      Q m = 1, epsilon (1, 1000000000), feastol (1e-6);
      Q old = m - Q (1, 10000000);
      assert (m - feastol < old && old < m - epsilon);
      assert (!precision (m, m, epsilon, &old));
      Q offset (std::ldexp (1., 50));
      double external = std::nextafter (10., -INFINITY);
      Q exact = Q (external) - offset;
      double nearest = external - offset.convert_to<double> ();
      double outward = transportLower (Q (external), Q (1), offset, Q (0));
      assert (Q (nearest) > exact && Q (outward) <= exact);
      assert (!precision (Q (outward) + offset, Q (10), epsilon));
      // Gcd scaling doubles the source allowance; aggregation residuals count.
      Q x = Q (1, 2) - Q (3, 4) * feastol, y = Q (1, 2);
      Q working = x - y, source = 2 * x - 2 * y;
      assert (source == 2 * working && working >= -feastol && source < -feastol);
      assert (source >= -2 * feastol);
      Q u (1, 4), v (1, 4), residual = -Q (1) / (uint64_t (1) << 40);
      working = u + v - 2 * y + Q (1, 2);
      source = (u + v + residual) - 2 * y + Q (1, 2);
      assert (working == 0 && source - working == residual);
      assert (source >= working - absq (residual));
   }
   for (bool implication : { false, true })
      {
         Data d = scenarioToy ();
         Work work (30);
         Structure scenario (d, work);
         int r = implication ? scenario.implicationrows[0] : scenario.coverrows[0];
         scenario.rows[r].error = 2.;
         bool refused = false;
         try
            {
               allowances (scenario, 1e-6);
            }
         catch (const Refuse &e)
            {
               refused = std::string (e.what ()) == "scenario band";
            }
         assert (refused);
      }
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
   {
      Data zero = toy ();
      Work lookupwork (30);
      Structure original (zero, lookupwork);
      int z = variable (zero, 0, 1, true);
      for (int c = 0; c < original.n; ++c)
         {
            int w = variable (zero, 0, 1);
            row (zero, { { { w }, 1 }, { { z }, -1 } }, 0);
            for (int b : original.b[c])
               {
                  auto cost = original.costs[b];
                  auto &r = zero.rows[cost.row];
                  Poly p;
                  for (auto term : r.p)
                     {
                        Mon monomial = term.first;
                        if (monomial.size () > 1)
                           {
                              monomial.push_back (w);
                              std::sort (monomial.begin (), monomial.end ());
                           }
                        p[monomial] = term.second;
                     }
                  r.p = p;
               }
         }
      row (zero, { { { z }, 1 } }, 1);
      Work work (30);
      Structure s (zero, work);
      bool refused = false;
      try
         {
            allowances (s, 1e-6);
         }
      catch (const Refuse &)
         {
            refused = true;
         }
      assert (refused);
   }
   std::cout << "location-allocation core contracts passed\n";
   return 0;
}
