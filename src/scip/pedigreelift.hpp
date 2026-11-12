/* Certified two-generation integer-square lifting. No solver state in this
 * file. */
#ifndef SCIP_PEDIGREELIFT_HPP
#define SCIP_PEDIGREELIFT_HPP
#include <boost/multiprecision/cpp_int.hpp>
#include <boost/rational.hpp>
#include <chrono>
#include <cmath>
#include <map>
#include <stdexcept>
#include <vector>
namespace pedigreelift {
using Int = boost::multiprecision::cpp_int;
using Q = boost::rational<Int>;
struct Refuse : std::exception {};
inline Q checked(Q v) {
  if (boost::multiprecision::msb(abs(v.numerator()) + 1) > 255 ||
      boost::multiprecision::msb(v.denominator()) > 255)
    throw Refuse();
  return v;
}
inline Q rational(double v) {
  if (!std::isfinite(v))
    throw Refuse();
  int e;
  double f = std::frexp(v, &e);
  Int m = static_cast<long long>(std::ldexp(f, 53));
  return checked(e >= 53 ? Q(m << (e - 53)) : Q(m, Int(1) << (53 - e)));
}
inline double upper(Q q) {
  double d =
      q.numerator().convert_to<double>() / q.denominator().convert_to<double>();
  if (!std::isfinite(d))
    throw Refuse();
  while (rational(d) < q)
    d = std::nextafter(d, INFINITY);
  return d;
}
struct Budget {
  long work = 0;
  long capturevisits = 0;
  long terms = 0;
  std::chrono::steady_clock::time_point deadline;
  explicit Budget(double seconds)
      : deadline(std::chrono::steady_clock::now() +
                 std::chrono::milliseconds(
                     (long)(1000 * std::min(60., std::max(0., seconds))))) {}
  void charge(long n = 1) {
    work += n;
    if (work > 20000000 || std::chrono::steady_clock::now() > deadline)
      throw Refuse();
  }
};
using Pair = std::pair<int, int>;
inline Pair pair(int a, int b) { return std::minmax(a, b); }
struct Row {
  std::map<int, int> a;
  Q side;
  bool equality = false;
};
struct Lift {
  std::vector<Row> rows;
  std::vector<double> lo, hi;
  std::map<int, std::vector<int>> counts;
  Q side, delta;
  std::vector<int> parents;
};
// Keep the exported budget strictly below the next even lattice level.
inline Q budgetSide(Q grid, Q delta) {
  if (delta >= 2)
    throw Refuse();
  return checked(grid + delta);
}
/* Input coefficients are polynomial coefficients (off diagonal twice A_ij).
 * Every input variable has an explicit square; selected says binary vs fixed
 * zero. beta bounds captured floating evaluator error in original row units. */
inline Lift certify(const std::map<Pair, Q> &poly,
                    const std::vector<bool> &selected, Q rhs, Q e, Q tau,
                    Q beta, Budget &budget) {
  int n = (int)selected.size();
  if (n == 0 || poly.size() > 100000)
    throw Refuse();
  Q scale = poly.at({0, 0});
  if (scale <= 0)
    throw Refuse();
  std::vector<std::map<int, int>> a(n);
  bool cross = false;
  for (int i = 0; i < n; ++i) {
    auto it = poly.find({i, i});
    if (it == poly.end() || it->second != scale)
      throw Refuse();
  }
  for (auto &v : poly) {
    budget.charge();
    int i = v.first.first, j = v.first.second;
    Q t = checked(v.second / scale * (i == j ? 4 : 2));
    if (t.denominator() != 1 || t < 0 || t > 4)
      throw Refuse();
    int z = t.numerator().convert_to<int>();
    if (z) {
      a[i][j] = z;
      a[j][i] = z;
      if (i != j)
        cross = true;
    }
  }
  if (!cross)
    throw Refuse();
  auto at = [&](int i, int j) {
    auto p = a[i].find(j);
    return p == a[i].end() ? 0 : p->second;
  };
  std::vector<Pair> parents(n, {-1, -1});
  for (int i = 0; i < n; ++i) {
    std::vector<int> h;
    for (auto v : a[i])
      if (v.first != i && v.second == 2)
        h.push_back(v.first);
    for (size_t p = 0; p < h.size(); ++p)
      for (size_t q = p + 1; q < h.size(); ++q) {
        budget.charge();
        int u = h[p], v = h[q];
        if (at(u, v))
          continue;
        bool ok = true;
        for (int j = 0; j < n; ++j) {
          budget.charge();
          if (j != i && 2 * at(i, j) != at(u, j) + at(v, j)) {
            ok = false;
            break;
          }
        }
        if (ok) {
          if (parents[i].first != -1)
            throw Refuse();
          parents[i] = {u, v};
        }
      }
  }
  std::vector<std::vector<int>> kids(n);
  for (int i = 0; i < n; ++i)
    if (parents[i].first >= 0) {
      auto p = parents[i];
      if (parents[p.first].first >= 0 || parents[p.second].first >= 0)
        throw Refuse();
      if (selected[i]) {
        kids[p.first].push_back(i);
        kids[p.second].push_back(i);
      }
    }
  std::map<Pair, int> gram;
  std::vector<int> parity(n, 0);
  for (int f = 0; f < n; ++f)
    if (parents[f].first < 0) {
      std::vector<std::pair<int, int>> es;
      if (selected[f])
        es.push_back({f, 2});
      for (int c : kids[f])
        es.push_back({c, 1});
      for (auto v : es)
        parity[v.first] += v.second;
      for (size_t i = 0; i < es.size(); ++i)
        for (size_t j = i; j < es.size(); ++j) {
          budget.charge();
          gram[pair(es[i].first, es[j].first)] += es[i].second * es[j].second;
        }
    }
  for (int i = 0; i < n; ++i)
    if (selected[i]) {
      if (parity[i] % 2)
        throw Refuse();
      if (parents[i].first >= 0)
        gram[{i, i}] += 2;
    }
  /* Comparing sparse maps includes all zero entries, without a dense
   * allocation. */
  std::map<Pair, int> expected;
  for (int i = 0; i < n; ++i)
    if (selected[i])
      for (auto v : a[i])
        if (v.first >= i && selected[v.first])
          expected[{i, v.first}] = v.second;
  if (gram != expected)
    throw Refuse();
  Q b = checked(rhs / scale);
  Q b2 = checked(2 * b);
  Int floor = b2.numerator() / b2.denominator();
  if (b2.numerator() < 0 && b2.denominator() * floor != b2.numerator())
    --floor;
  Q B = 2 * floor;
  Q sumall = 0, sumsel = 0;
  for (int i = 0; i < n; ++i)
    for (auto v : a[i]) {
      sumall += v.second;
      if (selected[v.first])
        sumsel += v.second;
    }
  Q R = checked(2 * e * sumsel + e * e * sumall + 4 * (tau + beta) / scale);
  if (!(R < B + 2 - 4 * b))
    throw Refuse();
  Lift out;
  out.parents.resize(n);
  out.delta = 0;
  Row br;
  br.side = 0;
  for (int i = 0; i < n; ++i) {
    out.parents[i] = parents[i].first;
    if (selected[i] && parents[i].first >= 0) {
      br.a[i] += 2;
      out.delta += 2 * e;
    }
  }
  long nonzeros = 0;
  for (int f = 0; f < n; ++f)
    if (parents[f].first < 0) {
      int k = (int)kids[f].size();
      if (!k) {
        if (selected[f]) {
          br.a[f] += 4;
          out.delta += 4 * e;
        }
        continue;
      }
      if (k > 5997)
        throw Refuse();
      std::vector<std::tuple<int, int, int>> facets;
      if (selected[f]) {
        facets.push_back({4, 1, 0});
        if (k > 1)
          for (int t = 1; t <= k; ++t)
            facets.push_back({4 * t + 2, 2 * t + 1, t * (t + 1)});
        facets.push_back({4 * k + 4, 2 * k + 3, k * (k + 3)});
      } else
        for (int t = 0; t < k; ++t)
          facets.push_back({0, 2 * t + 1, t * (t + 1)});
      bool countcolumn = k >= 2;
      long links = countcolumn ? k + 1 : 0;
      if (out.rows.size() + facets.size() + (countcolumn ? 1 : 0) >= 6000 ||
          nonzeros + links + (long)facets.size() * (countcolumn ? 3 : k + 2) > 1000000)
        throw Refuse();
      int count = -1;
      if (countcolumn) {
        // T=sum x_c/2 is continuous: its half-integer binary values prevent
        // integrality inference from the defining equation. Preserve the
        // enlarged box and protect this column against substitution in SCIP.
        count = n + (int)out.lo.size();
        out.lo.push_back(-upper(Q(k)*e/2));
        out.hi.push_back(upper(Q(k)*(1+e)/2));
        out.counts[count] = kids[f];
        Row link; link.side = 0; link.equality = true; link.a[count] = 2;
        for (int c : kids[f]) link.a[c] = -1;
        out.rows.push_back(link);
        nonzeros += links;
      }
      int s = n + (int)out.lo.size();
      br.a[s] = 1;
      int lip = 0;
      Q low = -e * (4 + k), high = 0;
      for (auto v : facets) {
        int alpha = std::get<0>(v), gamma = std::get<1>(v), nu = std::get<2>(v);
        Row row;
        row.a[s] = -1;
        if (alpha)
          row.a[f] = alpha;
        if (countcolumn) row.a[count] = 2*gamma;
        else for (int c : kids[f]) row.a[c] = gamma;
        row.side = nu;
        nonzeros += row.a.size();
        if (nonzeros > 1000000 || out.rows.size() >= 5999)
          throw Refuse();
        out.rows.push_back(row);
        lip = std::max(lip, alpha + gamma * k);
        low = std::max(low, -Q(nu) - e * (alpha + gamma * k));
        high =
            std::max(high, Q(alpha + gamma * k - nu) + e * (alpha + gamma * k));
      }
      out.delta += e * lip;
      out.lo.push_back(-upper(-low));
      out.hi.push_back(upper(high));
    }
  out.side = budgetSide(B, out.delta);
  nonzeros += br.a.size();
  if (nonzeros > 1000000)
    throw Refuse();
  out.rows.push_back(br);
  return out;
}
} // namespace pedigreelift
#endif
