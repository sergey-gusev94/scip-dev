/* Standalone exact certificate test: c++ -std=c++14 -I src this.cpp -o TEST. */
#include "scip/pedigreedeep.hpp"
#undef NDEBUG
#include <cassert>
#include <iostream>
using namespace pedigreedeep;
static Source family(Q scale) {
  std::vector<std::array<int, 2>> parents{
      {{-1, -1}}, {{-1, -1}}, {{0, 1}}, {{0, 2}}, {{1, 2}}, {{3, 4}}, {{2, 5}}};
  Source s;
  s.n = 7;
  s.a.assign(49, 0);
  s.selected = {false, false, true, false, false, true, true};
  s.side = 3;
  std::vector<std::vector<Q>> a(7, std::vector<Q>(7));
  for (int i = 0; i < 7; ++i) {
    auto p = parents[i];
    for (int j = 0; j < i; ++j)
      a[i][j] = a[j][i] = p[0] < 0 ? Q(0) : (a[p[0]][j] + a[p[1]][j]) / 2;
    a[i][i] = p[0] < 0 ? Q(1) : Q(1) + a[p[0]][p[1]] / 2;
  }
  for (int i = 0; i < 7; ++i)
    for (int j = 0; j < 7; ++j)
      s.a[i * 7 + j] = upper(scale * a[i][j]);
  return s;
}
template <class F> static void refuses(const char *reason, F action) {
  bool caught = false;
  std::string actual = "no refusal";
  try { action(); }
  catch (const Refuse &e) { actual = e.what(); caught = actual == reason; }
  if (!caught) std::cerr << "expected: " << reason << "; actual: " << actual << '\n';
  assert(caught);
}
static void negativeGuards() {
  refuses("deep coefficient denominator", [] { scaled(std::ldexp(1., -200)); });
  refuses("unsupported native arithmetic or tolerance", [] {
    rowAllowance(1, 1, Q(1, 100), 1);
  });
  auto attempt = [](Source s, const char *reason) {
    refuses(reason, [&] { Budget b; recognize(s, rational(1e-6), b); });
  };
  auto s = family(1);
  refuses("deep staged-storage ceiling", [&] {
    Budget b; b.terms = maxbytes / 24; recognize(s, rational(1e-6), b);
  });
  auto bad = s; bad.a[0] = 0;
  attempt(bad, "deep explicit positive diagonal");
  bad = s; bad.a[1] = -.25;
  attempt(bad, "deep nonnegative quadratic");
  bad = s; bad.a[1] = .25;
  attempt(bad, "deep nonnegative quadratic");
  bad = s; bad.a[1] = bad.a[7] = 1e12;
  attempt(bad, "deep grid arithmetic");
  bad = s;
  for (int i = 0; i < 7; ++i)
    for (int j = 0; j < 7; ++j) bad.a[i * 7 + j] = i == j;
  attempt(bad, "deep diagonal-only row");
  bad = s; bad.a[1] = bad.a[7] = 1e9 / grid;
  attempt(bad, "deep fingerprint arithmetic");
  refuses("deep parent-pair ceiling", [&] {
    Budget b; b.pairs = 2000000; recognize(s, rational(1e-6), b);
  });
  bad = s; bad.a[1] = bad.a[7] = .125;
  attempt(bad, "deep incomplete parent proposal");
  // Verification is independent of a proposal. A correct source with a
  // wrong all-founder proposal must reach the complete entrywise check.
  Factor f; f.n = 7; f.parents.assign(7, {{-1, -1}});
  std::vector<std::int32_t> k(49);
  for (int i = 0; i < 49; ++i) k[i] = static_cast<int>(s.a[i] * grid);
  refuses("deep exact factor residual", [&] { Budget b; verifyFactor(k, 1, f, b); });
  f.n = 3; f.parents = {{{-1, -1}}, {{-1, -1}}, {{0, 1}}};
  k = {4096, 0, 2048, 0, 4096, 2048, 2048, 2048, 2048};
  refuses("deep nonpositive innovation", [&] { Budget b; verifyFactor(k, 1, f, b); });
  f.n = 14; f.parents.assign(14, {{-1, -1}}); f.order.clear();
  for (int i = 0; i < 14; ++i) {
    f.order.push_back(i);
    if (i > 1) f.parents[i] = {{0, i - 1}};
  }
  refuses("deep aggregate denominator ceiling", [&] { Budget b; aggregateWeights(f, b); });
  f.n = 1; f.parents = {{{0, 0}}}; f.order = {0, 0};
  refuses("deep aggregate range", [&] { Budget b; aggregateWeights(f, b); });
  attempt(family(rational(std::nextafter(std::ldexp(1., -97), INFINITY))),
          "deep normalized coefficient denominator");
  Form full; full.nonzeros = maxnonzeros;
  Row row; row.coefficients = {{0, Q(1)}};
  refuses("deep emitted-row/nonzero ceiling", [&] { append(full, row); });
  Source many; many.n = 2001; many.selected.assign(many.n, true);
  f.n = many.n; f.height.assign(f.n, 2); f.unit.assign(f.n, -1);
  refuses("deep mandatory rows exceed ceiling", [&] {
    Budget b; initialForm(many, f, rational(1e-6), 0, b);
  });
  Form seed; seed.n = 1; seed.y = {0}; seed.w = {1}; seed.cells = {2};
  seed.retained.resize(1); seed.rows.resize(maxrows);
  f.n = 1; f.diagonal = {1}; f.denominators = {1};
  refuses("deep mandatory chord ceiling", [&] { seedChords(seed, f); });
  Budget budget;
  auto remaining = std::chrono::duration<double>(budget.deadline - std::chrono::steady_clock::now()).count();
  assert(remaining > 100 && remaining <= clockBackstop);
  budget.work = 128000000;
  bool limited = false;
  try { budget.charge(); } catch (const Limit &) { limited = true; }
  assert(limited);
}
int main() {
  negativeGuards();
  {
    auto original = family(1);
    Source permuted = original;
    std::vector<int> p{6, 1, 4, 0, 5, 2, 3};
    for (int i = 0; i < 7; ++i) {
      permuted.selected[i] = original.selected[p[i]];
      for (int j = 0; j < 7; ++j)
        permuted.a[i * 7 + j] = original.at(p[i], p[j]);
    }
    Budget b(10);
    auto f = recognize(permuted, rational(1e-6), b);
    for (int i = 0; i < 7; ++i)
      for (int j = 0; j < 7; ++j) {
        Q value = 0;
        for (int k = 0; k < 7; ++k)
          value += f.diagonal[k] * Q(f.weight(i, k) * f.weight(j, k),
                                     denominator * denominator);
        assert(value == rational(permuted.at(i, j)));
      }
    original.a[6 * 7] = original.a[6] =
        original.at(6, 0) + Q(37, grid).numerator().convert_to<double>() / grid;
    original.a[6 * 7 + 1] = original.a[1 * 7 + 6] =
        original.at(6, 1) - 1. / grid;
    bool refused = false;
    try {
      recognize(original, rational(1e-6), b);
    } catch (const Refuse &) {
      refused = true;
    }
    assert(refused);
  }
  for (Q scale : {Q(1, 8), Q(1), Q(7)}) {
    Source exact = family(scale), s = exact;
    s.a[2 * 7 + 5] += 1e-7;
    s.a[5 * 7 + 2] = s.a[2 * 7 + 5];
    s.a[5 * 7 + 6] -= 1e-7;
    s.a[6 * 7 + 5] = s.a[5 * 7 + 6];
    Q e = rational(1e-6);
    Budget budget(10);
    auto f = recognize(s, e, budget);
    for (int i = 0; i < 7; ++i)
      for (int j = 0; j < 7; ++j) {
        Q a = 0;
        for (int k = 0; k < 7; ++k)
          a += f.diagonal[k] *
               Q(f.weight(i, k) * f.weight(j, k), denominator * denominator);
        assert(a == rational(exact.at(i, j)));
      }
    for (int bits = 0; bits < 8; ++bits) {
      std::vector<Q> r(7), x(7), yr(7), yx(7);
      r[2] = (bits & 1) != 0;
      r[5] = (bits & 2) != 0;
      r[6] = (bits & 4) != 0;
      for (int i = 0; i < 7; ++i)
        if (s.selected[i])
          x[i] = r[i] + (i % 2 ? e : -e);
      Q stored = 0, lattice = 0;
      for (int i = 0; i < 7; ++i)
        for (int j = 0; j < 7; ++j)
          stored += rational(s.at(i, j)) * r[i] * r[j];
      for (int k = 0; k < 7; ++k) {
        for (int i = 0; i < 7; ++i) {
          yr[k] += Q(f.weight(i, k), denominator) * r[i];
          yx[k] += Q(f.weight(i, k), denominator) * x[i];
        }
        lattice += f.diagonal[k] * yr[k] * yr[k];
      }
      assert(lattice <= stored + f.epsilon);
      Q gamma = std::max(Q(0), stored - s.side);
      auto form = initialForm(s, f, e, gamma, budget);
      for (int k = 0; k < 7; ++k)
        if (form.y[k] >= 0)
          for (int j = 0; j < form.cells[k]; ++j)
            assert(chord(form, f, k, j));
      std::vector<Q> extension = x;
      extension.resize(7 + form.lb.size());
      for (int k = 0; k < 7; ++k)
        if (form.y[k] >= 0) {
          extension[form.y[k]] = yx[k];
          Q value = 0;
          int d = f.denominators[k];
          for (int j = 0; j < form.cells[k]; ++j)
            value = std::max(value, Q(f.diagonal[k] * (Q(2 * j + 1, d) * yx[k] -
                                                       Q(j * (j + 1), d * d))));
          extension[form.w[k]] = value;
        }
      for (std::size_t i = 0; i < form.lb.size(); ++i) {
        assert(rational(form.lb[i]) <= extension[7 + i]);
        assert(extension[7 + i] <= rational(form.ub[i]));
      }
      for (const auto &row : form.rows) {
        Q value = 0;
        for (const auto &a : row.coefficients)
          value += a.second * extension[a.first];
        if (row.lower)
          assert(value >= row.lhs);
        if (row.upper)
          assert(value <= row.rhs);
      }
    }
  }
  Form full;
  full.rows.resize(maxrows);
  bool refused = false;
  try {
    append(full, Row());
  } catch (const Refuse &) {
    refused = true;
  }
  assert(refused && full.rows.size() == maxrows);
  // The next optional chord stops cleanly; it does not emit row 6001.
  auto s = family(1);
  Budget b(10);
  auto f = recognize(s, rational(1e-6), b);
  auto form = initialForm(s, f, rational(1e-6), 0, b);
  int k = 0;
  while (form.y[k] < 0)
    ++k;
  form.retained[k].clear();
  form.rows.resize(maxrows);
  assert(!chord(form, f, k, 0) && form.rows.size() == maxrows);
  assert(Q(Int(1) << 100, Int(1) << 101) == Q(1, 2));
  std::cout << "PASS exact factor, signed perturbation, full-range allowance, "
               "row ceiling\n";
}
