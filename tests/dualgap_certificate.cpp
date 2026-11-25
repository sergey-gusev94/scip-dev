// The cutoff regression inspects private search state of one leaf.
#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <functional>
#include <limits>
#include <map>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <cstdlib>
#include <iostream>
#define private public
#include "scip/dual_gap_certificate.hpp"
#undef private

using namespace dualgap;
static void require(bool value, const char *message) {
   if (!value) {
      std::cerr << message << '\n';
      std::exit(1);
   }
}
static Source quadratic(Q center, Q lower = 0, Q upper = 3) {
   Work w;
   Source s;
   s.lower = {lower};
   s.upper = {upper};
   s.haslo = {true};
   s.hashi = {true};
   auto p = sum(variable(0), constant(-center), Q(1), w);
   s.objective = product(p, p, w);
   return s;
}
template <class F> static void refusal(F f) {
   bool refused = false;
   try {
      f();
   } catch (const Refuse &) {
      refused = true;
   }
   require(refused, "required refusal missing");
}
#include "dualgap_bruteforce.hpp"
// An exactly feasible leaf below the cutoff must never raise it, although the
// outward enclosure of its value can lie above the cutoff.
static void cutoffNeverRises() {
   Q center = dyadic(0.1);
   Engine e(quadratic(center, 0, 3));
   e.setup(dyadic(1e-6), dyadic(1e-6));
   e.rootbudget();
   e.beginround();
   Q value = center * center;
   Arithmetic iv{e.w};
   Q upper = dyadic(iv.enc(value).hi);
   require(upper > value, "fixture value is representable");
   Q cutoff = (value + upper) / 2;
   e.finalT = cutoff;
   e.x = {0};
   e.leaf();
   require(e.survivors.size() == 1 && e.survivors[0].exact, "fixture leaf did not survive");
   require(e.finalT <= cutoff, "an exact leaf raised the search cutoff");
}
int main() {
   cutoffNeverRises();
   for (Q width : {Q(16384), Q(1 << 20), Q(1LL << 30)}) {
      Engine largeBox(quadratic(Q(1) / 4, 0, width));
      largeBox.setup(dyadic(1e-6), dyadic(1e-6));
      largeBox.rootbudget();
      largeBox.run();
      require(largeBox.hasbound && largeBox.exactbound <= Q(1) / 16 && largeBox.haswinner &&
                  largeBox.winnervalue == Q(1) / 16,
              "large-box rounding dropped the exact optimum");
   }
   exactProposalTests();
   bruteForceTests();
   require(dyadic(0.1) == Q(3602879701896397LL) / Q(Z(1) << 55), "binary64 capture is not exact");
   Q large = Z(1) << 120;
   require(Q(large + 1) - large == 1 && Q(1) / 3 * 3 == 1, "exact arithmetic unavailable with GMP off");
   Work work;
   Arithmetic iv{work};
   I third = iv.enc(Q(1) / 3);
   require(dyadic(third.lo) <= Q(1) / 3 && dyadic(third.hi) >= Q(1) / 3, "outward conversion");
   refusal([&]() { iv.mul({INFINITY, INFINITY}, {0, 0}); });
   refusal([&]() { iv.add({NAN, NAN}, {0, 0}); });
   refusal([&]() { iv.div({1, 1}, {-1, 1}); });
   refusal([&]() { work.op('*', Q(Z(1) << 4097), Q(1)); });
   Work small;
   small.exactlimit = 1;
   refusal([&]() { small.op('+', Q(1), Q(1)); });
   Work narrow;
   narrow.floatlimit = 1;
   Arithmetic ni{narrow};
   refusal([&]() { ni.add({1, 1}, {2, 2}); });
   for (int center = -2; center <= 2; ++center) {
      Engine e(quadratic(Q(center) + Q(1) / 4, -3, 3));
      e.setup(dyadic(1e-6), dyadic(1e-6));
      e.rootbudget();
      e.run();
      require(e.finished && e.haswinner, "small certificate did not finish");
      Q exact = Q(1) / 16;
      require(e.winnervalue == exact && e.bound <= exact && e.exactbound == exact,
              "brute-force integer optimum");
   }
   Engine band(quadratic(1));
   Row row;
   row.p = variable(0);
   row.haslo = true;
   row.lo = Q(1) + dyadic(5e-7);
   band.s.rows.push_back(row);
   band.setup(dyadic(1e-6), dyadic(1e-6));
   band.rootbudget();
   band.run();
   require(band.counters.ambiguous > 0 && !band.haswinner && band.bound <= 0,
           "tolerance-band tuple must block exact completion");
   // A near-integral point uses both the native row allowance and movement
   // from its rounded tuple. Either missing term excludes this accepted point.
   for (bool lower : {false, true}) {
      Source source = quadratic(Q(5) / 4);
      Work work;
      Row premise;
      premise.p = sum(constant(0), variable(0), Q(8), work);
      premise.haslo = lower;
      premise.hashi = !lower;
      Q movement = dyadic(0.999e-6);
      Q side = Q(8) + (lower ? Q(9) * movement : Q(-9) * movement);
      premise.lo = premise.hi = side;
      source.rows.push_back(premise);
      Engine accepted(source);
      accepted.setup(dyadic(1e-6), dyadic(1e-6));
      accepted.rootbudget();
      accepted.run();
      Q y = Q(1) + (lower ? movement : -movement);
      Q objective = (y - Q(5) / 4) * (y - Q(5) / 4) - movement;
      require(accepted.hasbound && accepted.bound <= objective,
              "row allowance excludes accepted near-integer epigraph point");
   }
   {
      Source source = quadratic(Q(1) / 4);
      Work work;
      Row premise;
      premise.p = sum(constant(0), variable(0), dyadic(1e-6), work);
      premise.haslo = true;
      premise.lo = dyadic(1.999e-6);
      source.rows.push_back(premise);
      Engine accepted(source);
      accepted.setup(dyadic(1e-6), dyadic(1e-6));
      accepted.rootbudget();
      accepted.run();
      // x=1 meets the original small-coefficient row within native tolerance.
      // Its positive source multiplier makes the signed eta correction matter.
      require(accepted.hasbound && accepted.bound <= Q(9) / 16 - dyadic(.999e-6),
              "dual row allowance excludes an accepted point");
   }
   {
      Engine sized(quadratic(Q(1000), Q(999), Q(1001)));
      sized.setup(dyadic(1e-6), dyadic(1e-6));
      Q ulp = dyadic(std::nextafter(1001., INFINITY) - 1001.);
      require(sized.integralityRadius() >= dyadic(1e-6) + ulp,
              "integrality radius omitted the value-sized rounding allowance");
   }
   Engine ties(quadratic(Q(1) / 2, 0, 1));
   ties.setup(dyadic(1e-6), dyadic(1e-6));
   ties.rootbudget();
   ties.run();
   require(ties.counters.ties, "equal optima must block fixing");
   Engine nearTies(quadratic(Q(1) / 2 + dyadic(1e-7), 0, 1));
   nearTies.setup(dyadic(1e-6), dyadic(1e-6));
   nearTies.rootbudget();
   nearTies.run();
   require(nearTies.haswinner && nearTies.counters.ties &&
               (Q(1) / 2 + dyadic(1e-7)) * (Q(1) / 2 + dyadic(1e-7)) != nearTies.winnervalue,
           "unequal survivors inside the objective allowance must block fixing");
   Engine relativeBound(quadratic(999999, 1000000, 1000003));
   relativeBound.setup(dyadic(1e-6), dyadic(1e-6));
   relativeBound.rootbudget();
   relativeBound.run();
   // Native relative bound acceptance admits integer 999999 at lb=1000000.
   require(relativeBound.hasbound && relativeBound.bound <= -dyadic(.999e-6),
           "relative bound allowance excludes an accepted integer");
   Engine resumed(quadratic(Q(5) / 4)), whole(quadratic(Q(5) / 4));
   resumed.setup(dyadic(1e-6), dyadic(1e-6));
   whole.setup(dyadic(1e-6), dyadic(1e-6));
   resumed.rootbudget();
   whole.rootbudget();
   resumed.w.valuelimit = 1;
   resumed.run();
   require(!resumed.finished, "root cap ignored");
   resumed.deferredbudget();
   resumed.run();
   whole.run();
   require(resumed.finished && resumed.winner == whole.winner && resumed.bound == whole.bound &&
               resumed.w.values == whole.w.values,
           "resumption skipped or replayed values");
   auto bad = quadratic(0);
   bad.objective.terms[{0, 0}] = -1;
   Engine indefinite(bad);
   refusal([&]() { indefinite.setup(dyadic(1e-6), dyadic(1e-6)); });
   auto free = quadratic(0);
   free.haslo = {false};
   Engine unbounded(free);
   refusal([&]() { unbounded.setup(dyadic(1e-6), dyadic(1e-6)); });
   std::cout << "dualgap exactness, enumeration, band, ties, limits and resumption passed\n";
}
