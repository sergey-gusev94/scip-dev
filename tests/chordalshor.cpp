#include "scip/chordal_shor.hpp"
#include <iostream>
using namespace chordalshor;
static void kernels() {
  auto must = [](bool v) {
    if (!v)
      throw std::runtime_error("kernel regression");
  };
  Model m;
  m.nvars = 1;
  m.bounds.resize(1);
  m.objective = {{{0, 0}, 3}, {{0}, 1}, {{}, 2}};
  Budget b(10);
  auto c = check(m, {}, {}, b, false, m.bounds, {}, {});
  must(c.value <= R(23) / 12 &&
       c.value > R(23) / 12 - R(1) / (cpp_int(1) << 40));
  m.bounds[0] = {{true, 1}, {true, 2}};
  Budget bb(10);
  must(check(m, {}, {}, bb, false, m.bounds, {}, {}).value == 6);
  Model p;
  p.norms = {{{1}, {1}}, {{1}, {1}}};
  p.order = {0, 1};
  p.cliques = {{0, 1}};
  p.supports = {{0, 1}, {1}};
  Row row;
  row.equality = true;
  row.matrix = {{{0, 0}, 2}, {{1, 1}, 2},        {{2, 2}, 3},
                {{3, 3}, 3}, {{0, 2}, R(1) / 4}, {{1, 3}, R(1) / 4}};
  p.rows = {row};
  double t = 1e-9, a = std::sqrt(.25 + t), z = .25 / a,
         d = std::sqrt(.25 + t - z * z);
  R r0 = R(1) / 4 + exact(t) - exact(a) * exact(a),
    r1 = R(1) / 4 - exact(a) * exact(z);
  R r2 = R(1) / 4 + exact(t) - exact(z) * exact(z) - exact(d) * exact(d);
  R expected = R(9) / 2 - 2 * exact(t) - absr(r0) - 2 * absr(r1) - absr(r2);
  Budget cb(10);
  c = check(p, {1}, {R(7) / 4, R(11) / 4}, cb, true, {}, p.norms, {0});
  must(r1 != 0 && c.value == expected && c.value < R(9) / 2 &&
       c.value > R(9) / 2 - R(1) / 1000000);
  row.matrix.clear();
  row.equality = false;
  row.side = 1;
  p.rows = {row};
  Budget db(10), eb(10);
  must(check(p, {-1}, {0, 0}, db, true, {}, p.norms, {0}).value ==
       check(p, {0}, {0, 0}, eb, true, {}, p.norms, {0}).value);
  // All linear contributors enter recovery of an unbounded coordinate.
  p.nvars = 1;
  p.bounds.resize(1);
  p.objective = {{{0}, 1}};
  Row link;
  link.equality = true;
  link.network = {{{0}, 2}};
  link.matrix = {{{0, 2}, -R(1) / 2}, {{1, 3}, -R(1) / 2}};
  Row other;
  other.equality = true;
  other.network = {{{0}, 3}};
  p.rows = {link, other};
  Budget freeCoordinate(10);
  auto recovered = check(p, {0, 1}, {-1, -1}, freeCoordinate, false, p.bounds,
                         p.norms, {0, 0});
  must(recovered.value <= -2 && recovered.value > -R(2001) / 1000);
  Model equality;
  other.network.clear();
  other.side = -1;
  equality.rows = {other};
  Budget negativeEquality(10);
  must(check(equality, {-1}, {}, negativeEquality, true, {}, {}, {2}).value ==
       -3);
  m.bounds[0] = {};
  m.objective = {{{0}, 1}};
  bool refused = false;
  try {
    Budget x(10);
    check(m, {}, {}, x, false, m.bounds, {}, {});
  } catch (const Refusal &) {
    refused = true;
  }
  must(refused);
  m.objective = {{{0, 0}, -1}};
  refused = false;
  try {
    Budget x(10);
    check(m, {}, {}, x, false, m.bounds, {}, {});
  } catch (const Refusal &) {
    refused = true;
  }
  must(refused);
}
int main() {
  kernels();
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
  // At the zero-norm feasible boundary, the exact margin is zero even with
  // the factor recipe's conservative shift. Equality must not prove infeasible.
  m.norms[0] = {0, 0};
  m.rows[0].side = m.rows[1].side = 0;
  Budget exactzero(10);
  auto zeroCertificate =
      check(m, {1, 1}, {0}, exactzero, true, {}, m.norms, {0, 0});
  if (zeroCertificate.value != 0)
    return 14;
  std::cout << "exactness, signed KKT, rounding, infeasibility and "
               "accepted-boundary contracts passed\n";
}
