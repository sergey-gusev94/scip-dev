/* Standalone: c++ -std=c++14 -I src -I <boost> this-file -o test && ./test */
#include "scip/mixfix_certificate.hpp"
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <cassert>
#include <iostream>
using namespace mixfix;
static Row row(Poly terms, bool equality, Q side = 0) {
   Row r;
   r.terms = terms;
   r.hasupper = true;
   r.upper = side;
   r.haslower = equality;
   r.lower = side;
   r.error = Q(1) / 10000;
   return r;
}
static Problem toy(bool mismatch, bool matchingfirst) {
   // f, S, x, y, z, inventory
   Problem p;
   p.lower.assign(6, 0);
   p.upper.assign(6, 1);
   p.boxlower.assign(6, -Q(1) / 5000);
   p.boxupper.assign(6, 1 + Q(1) / 5000);
   p.binary = {3, 4};
   p.delta = Q(1) / 100000;
   p.rows.push_back(row({{{1}, 1}, {{0}, -1}}, true));
   p.rows.push_back(row({{{1, 2}, 1}, {{0}, -Q(3) / 10}}, true));
   Row chosen = row({{{1}, 1}, {{3}, -1}}, false), specified = row({{{1}, 1}, {{4}, -20000}}, false);
   if (mismatch) {
      p.rows.push_back(matchingfirst ? specified : chosen);
      p.rows.push_back(matchingfirst ? chosen : specified);
   } else
      p.rows.push_back(row({{{1}, 1}, {{4}, -1}}, false));
   p.rows.push_back(row({{{2}, 1}, {{4}, Q(4) / 5}}, false, 1));
   return p;
}
int main() {
   int checks = 0;
   {
      Problem p = toy(true, false);
      Budget b;
      auto c = Certifier(p, b).run();
      assert(c.caps.empty());
      ++checks;
   }
   {
      Problem p = toy(true, true);
      Budget b;
      auto c = Certifier(p, b).run();
      assert(c.caps.count(1));
      assert(c.caps[1] >= Q(1) / 100);
      checks += 2;
   }
   {
      Problem p = toy(false, false);
      Budget b;
      auto c = Certifier(p, b).run();
      assert(c.caps[1] >= Q(1) / 1000000);
      assert(c.caps[1] < 1);
      checks += 2;
   }
   {
      Problem p = toy(false, false);
      p.rows.push_back(row({{{5}, 1}, {{1}, -1}}, true, -Q(1) / 10));
      Budget b;
      auto c = Certifier(p, b).run();
      assert(c.infeasible);
      assert(c.demand > c.capacity);
      checks += 2;
   }
   {
      Problem p = toy(false, false);
      p.rows.push_back(row({{{5}, 1}, {{1}, -1}, {{0}, -1}}, true, -Q(1) / 10));
      Budget b;
      auto c = Certifier(p, b).run();
      assert(!c.infeasible);
      ++checks;
   }
   {
      Problem p = toy(false, false);
      Budget b;
      b.remaining = 0;
      bool refused = false;
      try {
         Certifier(p, b).run();
      } catch (const Refusal &) {
         refused = true;
      }
      assert(refused);
      ++checks;
   }
   {
      Problem p = toy(false, false);
      p.lower[2] = -1;
      p.boxlower[2] = -1 - Q(1) / 5000;
      p.rows[1].terms[{0}] = Q(3) / 10;
      p.rows.back().terms[{2}] = -1;
      Budget b;
      auto c = Certifier(p, b).run();
      assert(c.caps.count(1));
      ++checks;
   }
   {
      Problem p = toy(false, false);
      p.rows[1].terms.erase(Term{0});
      Budget b;
      auto c = Certifier(p, b).run();
      assert(c.caps.empty());
      ++checks;
   }
   std::cout << checks << " mixing certificate assertions passed\n";
}
