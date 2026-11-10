/* Standalone: c++ -std=c++14 -I src tests/src/presol/pedigreelift_test.cpp -o
 * ... */
#include "scip/pedigreelift.hpp"
#undef NDEBUG
#include <cassert>
#include <iostream>
using namespace pedigreelift;
static std::map<Pair, Q> family() {
  return {{{0, 0}, Q(1)},
          {{1, 1}, Q(1)},
          {{2, 2}, Q(1)},
          {{0, 2}, Q(1)},
          {{1, 2}, Q(1)}};
}
static bool refuses(std::map<Pair, Q> p, Q b, Q e = Q(1, 1000000)) {
  try {
    Budget w(10);
    certify(p, {true, true, true}, b, e, e, Q(0), w);
    return false;
  } catch (const Refuse &) {
    return true;
  }
}
int main() {
  Q e(1, 1000000);
  Budget w(10);
  auto l = certify(family(), {true, true, true}, Q(1), e, e, Q(0), w);
  assert(l.delta == 28 * e);
  for (int bits = 0; bits < 8; ++bits) {
    std::vector<Q> x(5);
    for (int i = 0; i < 3; ++i)
      x[i] = (bits >> i) & 1;
    for (int f = 0; f < 2; ++f) {
      Q best = -100;
      for (auto &r : l.rows)
        if (r.a.count(f + 3) && r.a.at(f + 3) == -1) {
          Q v = -r.side;
          for (auto a : r.a)
            if (a.first != f + 3)
              v += a.second * x[a.first];
          best = std::max(best, v);
        }
      x[f + 3] = best;
    }
    Q value = 0;
    for (auto a : l.rows.back().a)
      value += a.second * x[a.first];
    Q q = 0;
    for (auto a : family())
      q += a.second * x[a.first.first] * x[a.first.second];
    assert(value == 4 * q);
    assert((value <= l.side) == (q <= 1));
  }
  std::vector<Q> y{1 + e, -e, 0, 4 + 8 * e, -4 * e};
  for (size_t i = 0; i < l.rows.size(); ++i) {
    Q v = 0;
    for (auto a : l.rows[i].a)
      v += a.second * y[a.first];
    assert(v <= (i + 1 == l.rows.size() ? l.side : Q(l.rows[i].side)));
  }
  assert(refuses(family(), Q(1) - Q(1, 100000000000LL)));
  auto p = family();
  p[{0, 1}] = Q(1, 100);
  assert(refuses(p, Q(1)));
  p = family();
  p[{1, 1}] = 2;
  assert(refuses(p, Q(1)));
  p = family();
  p[{0, 1}] = 1;
  assert(refuses(p, Q(1))); // quarter grid alone is not a certificate
  assert(refuses(family(), Q(1), Q(1, 10)));
  assert(upper(Q(1, 10)) >= 0.1);
  assert(rational(upper(Q(1, 10))) >= Q(1, 10));
  try {
    Budget z(0);
    certify(family(), {true, true, true}, 1, e, e, 0, z);
    assert(false);
  } catch (const Refuse &) {
  }
  std::cout << "pedigreelift certificate and numerical tests passed\n";
}
