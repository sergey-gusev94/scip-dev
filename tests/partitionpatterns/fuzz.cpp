/* Independent exhaustive oracle for the bounded partition kernel. */
#include "scip/partition_certificate.hpp"
#include <iostream>
#include <random>
using namespace partitionpatterns;
int main() {
   std::mt19937 rng(920517);
   auto draw = [&](int lo, int hi) { return lo + int(rng() % (hi - lo + 1)); };
   int accepted = 0, refusals = 0;
   for (int trial = 0; trial < 6000; ++trial) {
      int n = draw(2, 7);
      Mask all = (Mask(1) << n) - 1;
      Structure st;
      st.n = n;
      Group g;
      g.omit = true;
      for (int i = 0; i < n; ++i) {
         g.reverse.push_back(i);
         g.support.push_back(Mask(1) << i);
      }
      if (draw(0, 3) == 0)
         g.fixed = Mask(1) << draw(0, n - 1);
      for (int r = 0; r < 3; ++r) {
         Poly p;
         term(p, {}, Q(draw(-5, 5), 2));
         for (int i = 0; i < n; ++i) {
            term(p, {i}, Q(draw(-5, 5), 2));
            for (int j = 0; j < i; ++j)
               term(p, {i, j}, Q(draw(-4, 4), 2));
         }
         Q af(draw(0, 4), 2), ap = af + Q(draw(0, 4), 2);
         Mask owner = draw(0, 1) ? Mask(1) << draw(0, n - 1) : 0;
         g.rows.emplace_back(owner, p, af, ap);
      }
      std::set<Mask> expected;
      bool finalok = true, pubok = true;
      for (Mask m = 0; m <= all; ++m)
         if ((m & g.fixed) == g.fixed) {
            std::vector<Q> x(n);
            for (int i = 0; i < n; ++i)
               x[i] = Q((m >> i) & 1);
            bool feasible = true, cf = false, cp = false;
            for (const auto &r : g.rows)
               if ((m & std::get<0>(r)) == std::get<0>(r)) {
                  Q v = value(std::get<1>(r), x);
                  feasible &= v <= 0;
                  cf |= v > std::get<2>(r);
                  cp |= v > std::get<3>(r);
               }
            if (!feasible) {
               finalok &= cf;
               pubok &= cp;
            } else if (m)
               expected.insert(m);
         }
      st.groups = {g};
      Budget b(20);
      Pool pool(b, n);
      bool refused = false;
      try {
         pool.generate(st, Big(1));
      } catch (const Refusal &e) {
         if (std::string(e.what()) != "ambiguous final exclusion")
            throw;
         refused = true;
      }
      // Ambiguity is reported only after complete enumeration, so the pool
      // must match brute force even when its final certificate refuses.
      std::set<Mask> actual;
      for (const auto &c : pool.data())
         actual.insert(c.pattern);
      if (actual != expected || pool.finalok == refused || (!refused && !finalok) ||
          (pool.pubok && !pubok))
         return 1;
      if (refused)
         ++refusals;
      else
         ++accepted;
      // A separate unrestricted pool tests every proof, including interruption.
      g.rows.clear();
      g.fixed = 0;
      term(g.cost, {}, Q(draw(-5, 5)));
      for (int i = 0; i < n; ++i) {
         term(g.cost, {i}, Q(draw(-5, 5)));
         for (int j = 0; j < i; ++j)
            term(g.cost, {i, j}, Q(draw(-4, 4)));
      }
      if (n >= 3)
         term(g.cost, {0, 1, 2}, Q(draw(-7, 7)));
      st.groups = {g};
      Budget pb(20);
      Pool proofpool(pb, n);
      proofpool.generate(st, Big(1));
      for (const auto &c : proofpool.data()) {
         std::vector<Q> x(n);
         for (int i = 0; i < n; ++i)
            x[i] = Q((c.pattern >> i) & 1);
         if (Q(Big(c.cost)) != value(g.cost, x))
            return 4;
      }
      std::vector<I> dp(all + 1, I(1) << 100);
      dp[0] = 0;
      for (Mask mask = 1; mask <= all; ++mask)
         for (const auto &c : proofpool.data())
            if ((c.cover & mask) == c.cover)
               dp[mask] = std::min(dp[mask], dp[mask ^ c.cover] + c.cost);
      std::vector<I> pi(n);
      for (auto &v : pi)
         v = draw(-20, 20);
      auto p = proofpool.prove({pi}, draw(0, 300));
      if (p.bound > dp[all] * 65536 || (p.complete && p.bound != dp[all] * 65536) ||
          (!p.complete && !p.winner.empty()))
         return 2;
      auto full = proofpool.prove({pi});
      if (!full.complete || full.bound != dp[all] * 65536)
         return 3;
   }
   if (accepted == 0 || refusals == 0)
      return 5;
   std::cout << "6000 exhaustive pool/margin/cover trials passed: " << accepted << " accepted, "
             << refusals << " ambiguous refusals\n";
}
