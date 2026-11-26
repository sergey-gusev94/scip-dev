/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#ifdef NDEBUG
#undef NDEBUG
#endif
#include "scip/booleanlevels_internal.hpp"
#include <cassert>
#include <iostream>
using namespace scip_booleanlevels;
int main()
{
   uint64_t seed = 17;
   for (int n = 2; n <= 12; ++n)
      for (int trial = 0; trial < 30; ++trial)
      {
         Problem p;
         p.fields.resize(n);
         for (int i = 0; i < n; ++i)
         {
            seed = seed * 6364136223846793005ULL + 1;
            if (trial % 2)
               p.fields[i] = int(seed % 7) - 3;
            if (i)
               p.edges.push_back({i - 1, i, int64_t(seed % 5) + 1});
         }
         int64_t expected = INT64_MAX;
         for (unsigned bits = 0; bits < (1u << n); ++bits)
         {
            int64_t value = 0;
            for (int i = 0; i < n; ++i)
               value += p.fields[i] * ((bits >> i) & 1 ? 1 : -1);
            for (auto &e : p.edges)
               value += e.cost * ((bits >> e.u) & 1 ? 1 : -1) * ((bits >> e.v) & 1 ? 1 : -1);
            expected = std::min(expected, value);
         }
         auto r = minimize(p, [] { return false; });
         assert(r.value == expected);
         assert(r.flip == bool(trial % 2 == 0));
      }
   const std::function<bool()> keepGoing = [] { return false; };
   Progress clockOnly{std::chrono::steady_clock::now() - std::chrono::seconds(30), 300, keepGoing};
   assert(clockOnly.check()); // Slow progress is not a throughput admission test.
   clockOnly.seconds = 1;
   assert(!clockOnly.check());
   Problem p{{0, 0}, {{0, 1, 1}}};
   Limits tiny;
   tiny.bytes = 64;
   bool refused = false;
   try
   {
      minimize(p, [] { return false; }, tiny);
   }
   catch (const Refusal &)
   {
      refused = true;
   }
   assert(refused);
   refused = false;
   try
   {
      bool admitted = false;
      try { minimize(p, [] { return true; }, Limits{}, &admitted); }
      catch (const Refusal &) { assert(admitted); throw; }
   }
   catch (const Refusal &)
   {
      refused = true;
   }
   assert(refused);
   p.edges.push_back({0, 1, 2});
   refused = false;
   try
   {
      minimize(p, [] { return false; });
   }
   catch (const Refusal &)
   {
      refused = true;
   }
   assert(refused);
   // Static admission of sporttournament44/46/48 (2-byte entries, flip), with the widths
   // and trace counts the level route computes for them. The large cap admits 46 and
   // only 46; a cap of 2e9 bytes would still refuse it on work.
   auto admits = [](unsigned width, uint64_t l1, uint64_t l2, uint64_t bytes)
   {
      Limits limits;
      limits.bytes = bytes;
      try
      {
         admit(2, width, true, l1, l2, limits);
         return true;
      }
      catch (const Refusal &)
      {
         return false;
      }
   };
   assert(largeLevelBytes == 2097152000ULL && Limits{}.bytes == 1073741824ULL);
   assert(admits(23, 3705667581ULL, 3705667581ULL, defaultLevelBytes));
   assert(admits(23, 3705667581ULL, 3705667581ULL, largeLevelBytes));
   assert(!admits(24, 7793008621ULL, 7792885501ULL, defaultLevelBytes));
   assert(admits(24, 7793008621ULL, 7792885501ULL, largeLevelBytes));
   assert(!admits(24, 7793008621ULL, 7792885501ULL, 2000000000ULL));
   {
      Limits large;
      large.bytes = largeLevelBytes;
      assert(admit(2, 24, true, 7793008621ULL, 7792885501ULL, large) == 1074789376ULL);
   }
   assert(!admits(25, 17775460349ULL, 17775460349ULL, largeLevelBytes));
   std::cout << "330 exhaustive full/flip certificates and refusal boundaries passed\n";
}
