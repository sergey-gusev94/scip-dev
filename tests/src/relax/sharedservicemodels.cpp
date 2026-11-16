/* Exact oracle regressions. SPDX-License-Identifier: Apache-2.0 */
#include "scip/shared_service_models.hpp"
#include <cstdlib>
#include <iostream>
using namespace service_models;
static void check(bool ok) {
   if (!ok)
      std::abort();
}
static Work budget() { return {std::chrono::steady_clock::now() + std::chrono::seconds(5)}; }
int main() {
   for (int power : {-1000, -20, 0, 30, 1000}) {
      Q a = Q(1) / 3 * Q(std::ldexp(1., power));
      check(Q(down(a)) <= a);
      check(Q(down(-a)) <= -a);
   }
   Q m = Q(1LL << 30) + Q(1) / 3;
   check(!precision(m, Q(down(m)), 1e-6)); // equal stored doubles cannot certify the gap
   check(!precision(Q(1) + Q(1) / 100000000000LL, Q(1), 1e-12));
   check(precision(Q(1) + Q(1) / 100000000000LL, Q(1), 1e-9));
   check(!precision(Q(1), Q(1), 0));
   check(!publicationReady(Q(1), Q(1), 1e-9, false));
   check(publicationReady(Q(1), Q(1), 1e-9, true));
   // Both near-integral substitution counterexamples: no binary substitution is
   // performed; a cheaper accepted incumbent must instead veto exact publication.
   for (long long b : {1LL << 20, 1LL << 30}) {
      Q delta = Q(1) / (1LL << 21);
      check(!incumbentPermits(Q(b) * (1 - delta) + Q(1) / 3, Q(b) + Q(1) / 3, 1e-9));
      check(Q(b) - Q(b) * (1 - delta) == (b == (1LL << 20) ? Q(1) / 2 : Q(512)));
   }
   // An incumbent inside feastol but outside the capped objective epsilon
   // vetoes publication. A single ulp above 1e7 can also exceed that cap.
   check(!incumbentPermits(Q(1) - Q(1) / 10000000, Q(1), 1e-9));
   check(!incumbentPermits(Q(1) - Q(1) / 10000000, Q(1), 1e-6));
   Q large = Q(1LL << 30);
   check(!incumbentPermits(large - Q(1) / (1LL << 22), large, 1e-9));
   auto setup = budget();
   setup.charge(2000000);
   bool setuprefused = false;
   try { setup.charge(); } catch (const Refuse &) { setuprefused = true; }
   check(setuprefused);
   Model model;
   model.items = 3;
   for (int j = 0; j < 2; ++j) {
      Station s;
      s.F = 3;
      s.lo = 0;
      s.d = {1, 2, 3};
      s.a = {Q(j), 2, 1};
      s.modes = {{12, Q(j + 1), 1, 1, 1, 1}};
      model.stations.push_back(s);
   }
   // Exhaust setup after the support's term pass, before its integer arrays
   // and suffix table are complete. This is not entry-time exhaustion.
   auto during = budget();
   during.setup = 2000000 - (3 * 3 + 4) - 3;
   bool partialrefused = false;
   try {support(model.stations[0], model.stations[0].modes[0], {4,5,6}, {0,1,2}, Q(0), during);}
   catch(const Refuse&) {partialrefused = true;}
   check(partialrefused && during.setup == 2000000);
   std::vector<Q> prices{4, 5, 6};
   auto work = budget();
   for (int j = 0; j < 2; ++j) {
      Q expected = 0;
      bool first = true;
      for (int bits = 0; bits < 8; ++bits) {
         std::vector<int> items;
         for (int i = 0; i < 3; ++i)
            if (bits & (1 << i))
               items.push_back(i);
         Q c;
         check(value(model.stations[j], 0, items, c));
         for (int i : items)
            c -= prices[i];
         if (first || c < expected) {
            first = false;
            expected = c;
         }
      }
      expected = std::min(expected, Q(0));
      check(exactPrice(model, j, prices, work) == expected);
   }
   // The exact cover proof agrees with independent exhaustive assignment/mode
   // enumeration, including negative empty-open modes.
   model.stations[0].modes.push_back({6, -2, 1, 1, 1, 1});
   Q expected;
   bool first = true;
   for (int bits = 0; bits < 8; ++bits)
      for (int k = -1; k < 2; ++k)
         for (int l = -1; l < 1; ++l) {
            std::vector<int> a, b;
            for (int i = 0; i < 3; ++i)
               ((bits & (1 << i)) ? a : b).push_back(i);
            Q ca, cb;
            if (value(model.stations[0], k, a, ca) && value(model.stations[1], l, b, cb)) {
               Q c = ca + cb;
               if (first || c < expected) {
                  first = false;
                  expected = c;
               }
            }
         }
   auto certificate = solve(
       model, [](const std::vector<Pattern> &) { return std::vector<double>{4, 5, 6}; }, work);
   check(certificate.optimum == expected);
   // Several station patterns remain, but their common coordinates force the
   // same unique cover as exhaustive enumeration, without native fixing.
   std::vector<Pattern> common{
       {0, 0, {0, 1}, 0}, {0, 1, {0, 2}, 0}, {1, 0, {0, 1}, 0}, {1, 1, {2}, 0}};
   int before = 0;
   for (int a = 0; a < 2; ++a)
      for (int b = 2; b < 4; ++b) {
         std::vector<int> count(3, 0);
         for (int i : common[a].items)
            ++count[i];
         for (int i : common[b].items)
            ++count[i];
         before += std::all_of(count.begin(), count.end(), [](int x) { return x == 1; });
      }
   check(before == 1);
   check(restrictCommon(common, 2, 3, work));
   check(common.size() == 2 && common[0].items == std::vector<int>({0, 1}) &&
         common[1].items == std::vector<int>({2}));
   auto expired = budget();
   expired.end = std::chrono::steady_clock::now();
   bool refused = false;
   try {
      solve(
          model, [](const std::vector<Pattern> &) { return std::vector<double>{4, 5, 6}; },
          expired);
   } catch (const Refuse &) {
      refused = true;
   }
   check(refused);
   std::cout << "exact oracle, cover, precision and resource regressions passed\n";
}
