#include "scip/chordal_shor.hpp"
#include <iostream>
using namespace chordalshor;
int main() {
  if (exact(0.) != 0 || exact(-0.) != 0 || R(1) - R(1) != 0)
    return 12;
  Poly zero;
  zero[{}] = exact(0.);
  clean(zero);
  if (!zero.empty())
    return 13;
  if (exact(.1) + exact(.2) - exact(.3) != R(1) / (cpp_int(1) << 55))
    return 1;
  if (exact(std::numeric_limits<double>::denorm_min()) !=
      R(1) / (cpp_int(1) << 1074))
    return 2;
  if (R(1) / 3 * 3 != 1)
    return 3;
  if ((R(cpp_int(1) << 200) + 1) == R(cpp_int(1) << 200))
    return 4;
  if (squaredEnd(R(-2), R(1), R(1), true))
    return 5;
  if (!squaredEnd(R(0), R(1), R(1), true))
    return 6;
  if (down(-R(1) / (cpp_int(1) << 2000)) !=
      -std::numeric_limits<double>::denorm_min())
    return 7;
  bool refused = false;
  try {
    down(-R(cpp_int(1) << 2000));
  } catch (const Refusal &) {
    refused = true;
  }
  if (!refused)
    return 8;
  Model m;
  m.nvars = 0;
  m.norms = {{{0}, {2}}};
  m.buses = {{0, 1}};
  m.order = {0};
  m.supports = {{0}};
  m.cliques = {{0}};
  Row upper;
  upper.side = 1;
  upper.matrix[{0, 0}] = upper.matrix[{1, 1}] = 1;
  Row lower;
  lower.side = -R(101) / 100;
  lower.matrix[{0, 0}] = lower.matrix[{1, 1}] = -1;
  m.rows = {upper, lower};
  Budget budget(10);
  auto certificate = check(m, {1, 1}, {0}, budget, true, {}, m.norms,
                           {R(1) / 10000, R(1) / 10000});
  if (certificate.value <= 0)
    return 9;
  m.rows[1].side = -1;
  Budget feasible(10);
  auto near = check(m, {1, 1}, {0}, feasible, true, {}, m.norms,
                    {R(1) / 10000, R(1) / 10000});
  if (near.value > 0)
    return 10;
  m.rows[1].side = -1 - R(5) / 10000000;
  Budget tolerance(10);
  auto accepted = check(m, {1, 1}, {0}, tolerance, true, {}, m.norms,
                        {R(1) / 10000, R(1) / 10000});
  if (accepted.value > 0)
    return 11;
  m.rows[1].side = -1;
  Budget exactzero(10);
  auto zeroCertificate =
      check(m, {1, 1}, {0}, exactzero, true, {}, m.norms, {0, 0});
  if (zeroCertificate.value != 0)
    return 14;
  std::cout << "exactness, signed KKT, rounding, infeasibility and "
               "accepted-boundary contracts passed\n";
}
