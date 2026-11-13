/* Independent, deterministic exact oracles for the certificate contract. */
#include <random>
static Q evaluate(const Poly &p, const std::vector<Q> &x) {
   Q value = 0;
   for (const auto &term : p.terms) {
      Q v = term.second;
      for (int j : term.first)
         v *= x[j];
      value += v;
   }
   return value;
}
static std::vector<Q> inverseSolve(std::vector<std::vector<Q>> a, std::vector<Q> rhs) {
   for (size_t j = 0; j < a.size(); ++j) {
      size_t pivot = j;
      while (a[pivot][j] == 0)
         ++pivot;
      std::swap(a[pivot], a[j]);
      std::swap(rhs[pivot], rhs[j]);
      Q scale = a[j][j];
      for (auto &v : a[j])
         v /= scale;
      rhs[j] /= scale;
      for (size_t i = 0; i < a.size(); ++i)
         if (i != j) {
            scale = a[i][j];
            for (size_t k = 0; k < a.size(); ++k)
               a[i][k] -= scale * a[j][k];
            rhs[i] -= scale * rhs[j];
         }
   }
   return rhs;
}
static void exactProposalTests() {
   for (Q scale : {Q(1), Q(1 << 24), Q(1) / (1 << 20)}) {
      Source s;
      s.lower = {-3, -3};
      s.upper = {3, 3};
      s.haslo = {true, true};
      s.hashi = {true, true};
      Work w;
      s.objective = constant(Q(3) / 8);
      for (auto t : std::vector<std::pair<Key, Q>>{
               {{0, 0}, 3 * scale}, {{0, 1}, 2}, {{1, 1}, 7 / scale}, {{0}, 1}, {{1}, -2}}) {
         s.objective.terms[t.first] = t.second;
         s.objective.absolute[t.first] = absq(t.second);
      }
      Row row;
      row.p = sum(variable(0), variable(1), Q(-1) / 2, w);
      row.haslo = true;
      row.lo = Q(5) / 4;
      s.rows.push_back(row);
      Engine e(s);
      e.setup(dyadic(1e-6), dyadic(1e-6));
      std::vector<double> weights(e.sides.size(), 0);
      weights[0] = 0.375;
      std::vector<Q> p = e.b;
      Q k = e.c;
      for (size_t j = 0; j < weights.size(); ++j) {
         k += dyadic(weights[j]) * e.sides[j].rhs;
         for (size_t i = 0; i < p.size(); ++i)
            p[i] -= dyadic(weights[j]) * e.sides[j].a[i];
      }
      std::vector<Q> rhs;
      for (const Q &v : p)
         rhs.push_back(-v / 2);
      auto center = inverseSolve(e.q, rhs);
      Q minimum = k;
      for (size_t i = 0; i < p.size(); ++i)
         minimum += p[i] * center[i] / 2;
      auto cert = e.certify(weights);
      require(cert.phi <= minimum, "residual correction exceeds independent exact minimum");
      for (size_t i = 0; i < p.size(); ++i)
         require(dyadic(cert.h[i].lo) <= center[i] && center[i] <= dyadic(cert.h[i].hi),
                 "exact center not enclosed");
   }
}
static void bruteForceTests() {
   std::mt19937 rng(70319);
   auto draw = [&](int lo, int hi) { return lo + int(rng() % unsigned(hi - lo + 1)); };
   unsigned completed = 0;
   const Q tolerance = dyadic(1e-6), tau = dyadic(0.999e-6);
   for (int trial = 0; trial < 300; ++trial) {
      int n = 1 + trial % 3;
      Source s;
      Work w;
      s.lower.assign(n, -1);
      s.upper.assign(n, 2);
      s.haslo.assign(n, true);
      s.hashi.assign(n, true);
      bool wide = trial % 12 == 3;
      if (wide)
         s.upper[0] = 16384; // Exhaust the wide one-coordinate box.
      if (trial % 12 == 1 || trial % 12 == 2) {
         s.upper[n - 1] = 1 << 20;
         Row cap;
         cap.p = variable(n - 1);
         cap.hashi = true;
         cap.hi = 2;
         s.rows.push_back(cap); // Wide outer box, narrow independently checked row.
      }
      s.objective = constant(0);
      for (int i = 0; i < n; ++i) {
         s.objective = sum(s.objective, product(variable(i), variable(i), w), Q(1) / 4, w);
         Poly form = constant(Q(draw(-6, 6)) / 4);
         for (int j = 0; j < n; ++j)
            form = sum(form, variable(j), Q(draw(-2, 2)), w);
         s.objective = sum(s.objective, product(form, form, w), 1, w);
      }
      Row row;
      row.p = constant(0);
      Q side = 0;
      for (int j = 0; j < n; ++j) {
         int a = draw(1, 2) * (draw(0, 1) ? 1 : -1);
         row.p = sum(row.p, variable(j), Q(a), w);
         side += a * draw(-1, 2);
      }
      side += draw(-1, 1) * dyadic(0.5e-6);
      row.haslo = trial % 2 == 0;
      row.hashi = !row.haslo;
      if (trial % 8 == 0)
         row.haslo = row.hashi = true;
      row.lo = row.hi = side;
      row.relative = trial % 3 == 0;
      s.rows.push_back(row);
      if (trial % 5 == 0) {
         Row quadratic;
         quadratic.p = constant(0);
         quadratic.hashi = true;
         quadratic.hi = Q(n) + dyadic(.5e-6);
         for (int j = 0; j < n; ++j)
            quadratic.p = sum(quadratic.p, product(variable(j), variable(j), w), 1, w);
         s.rows.push_back(quadratic);
      }
      // Infinite uppers boxed by a positive row, with a negative lower shift.
      if (trial % 6 == 0) {
         Row budget;
         budget.p = constant(0);
         budget.hashi = true;
         budget.hi = 2;
         for (int j = 0; j < n; ++j)
            budget.p = sum(budget.p, variable(j), 1, w);
         s.rows.push_back(budget);
         s.hashi.assign(n, false);
      }
      Engine e(s);
      e.setup(tolerance, tolerance);
      e.rootbudget();
      e.run();
      bool hasExact = false, hasAccepted = false;
      Q exact, accepted;
      int upper = wide ? 16384 : trial % 6 == 0 ? n + 1 : 2;
      std::vector<Q> point(n), near(n);
      std::vector<long long> tuple(n);
      std::function<void(int)> enumerate = [&](int j) {
         if (j < n) {
            for (int v = -1; v <= upper; ++v) {
               point[j] = v;
               tuple[j] = v;
               enumerate(j + 1);
            }
            return;
         }
         bool feasible = true;
         for (const Row &r : s.rows) {
            Q v = evaluate(r.p, point);
            feasible &= (!r.haslo || v >= r.lo) && (!r.hashi || v <= r.hi);
         }
         if (feasible) {
            Q v = evaluate(s.objective, point);
            if (!hasExact || v < exact)
               exact = v;
            hasExact = true;
         }
         std::function<void(int)> displace = [&](int k) {
            if (k < n) {
               for (int d = -1; d <= 1; ++d) {
                  near[k] = point[k] + d * tau;
                  displace(k + 1);
               }
               return;
            }
            bool okay = true;
            for (int i = 0; i < n; ++i)
               okay &= near[i] >= -1 - tolerance && (!s.hashi[i] || near[i] <= s.upper[i] + tolerance);
            for (const Row &r : s.rows) {
               Q v = evaluate(r.p, near), size = 1;
               if (r.haslo)
                  size = std::max(size, absq(r.lo));
               if (r.hashi)
                  size = std::max(size, absq(r.hi));
               Q eta = r.relative ? tolerance * size : tolerance;
               okay &= (!r.haslo || v >= r.lo - eta) && (!r.hashi || v <= r.hi + eta);
            }
            if (okay) {
               Q v = evaluate(s.objective, near) - tau;
               if (!hasAccepted || v < accepted)
                  accepted = v;
               hasAccepted = true;
            }
         };
         displace(0);
      };
      enumerate(0);
      if (e.hasbound && hasExact)
         require(e.exactbound <= exact, "bound excludes exact brute-force optimum");
      if (e.hasbound && hasAccepted)
         require(e.bound <= accepted, "bound excludes accepted near-integer point");
      if (e.haswinner)
         require(hasExact && e.winnervalue == exact, "winner is not the exact optimum");
      if (e.finished)
         ++completed;
   }
   require(completed >= 100, "random oracle did not exercise enough completed searches");
}
