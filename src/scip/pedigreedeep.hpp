/* Rounded deep-pedigree certificate and sparse lattice rows. No solver state.
 */
#ifndef SCIP_PEDIGREEDEEP_HPP
#define SCIP_PEDIGREEDEEP_HPP
#include "scip/pedigreelift.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <limits>
#include <numeric>
#include <set>
#include <string>
#include <utility>
namespace pedigreedeep {
using pedigreelift::checked;
using pedigreelift::Int;
using pedigreelift::Q;
using pedigreelift::rational;
using pedigreelift::upper;
struct Refuse : std::runtime_error {
  explicit Refuse(const char *s) : std::runtime_error(s) {}
};
// Resource exhaustion is not a local mismatch. Inner recognition fallbacks
// catch Refuse; this separate type must escape to the admission boundary.
struct Limit : std::runtime_error {
  explicit Limit(const char *s) : std::runtime_error(s) {}
};
constexpr int grid = 4096;
constexpr int denominator = 1024;
constexpr int maxrows = 6000;
constexpr int maxbackendrows = 8192;
constexpr int maxnonzeros = 1000000;
constexpr std::size_t maxbytes = 128ULL * 1024 * 1024;
constexpr double clockBackstop = 120;
struct Budget {
  std::uint64_t work = 0, visits = 0, terms = 0, pairs = 0;
  std::chrono::steady_clock::time_point deadline;
  explicit Budget(double seconds = clockBackstop) { resume(seconds); }
  void resume(double seconds) {
    deadline = std::chrono::steady_clock::now() +
               std::chrono::milliseconds(static_cast<long long>(
                   1000 * std::max(0., std::min(clockBackstop, seconds))));
  }
  void charge(std::uint64_t n = 1) {
    work += n;
    if (work > 128000000 || std::chrono::steady_clock::now() > deadline)
      throw Limit("deep work or construction deadline");
  }
  void visit() {
    if (++visits > 8000000)
      throw Limit("deep expression-visit ceiling");
    if (visits % 256 == 1)
      charge(256);
  }
};
inline double lower(Q v) { return -upper(-v); }
inline Int scaled(double value) {
  if (value == 0)
    return 0;
  int e;
  double f = std::frexp(value, &e);
  long long m = static_cast<long long>(std::ldexp(f, 53));
  int shift = 160 + e - 53;
  if (shift < 0)
    throw Refuse("deep coefficient denominator");
  return Int(m) << shift;
}
inline Q dyadicUpper(Q v) { return rational(upper(checked(v))); }
/** Bounds source-unit acceptance after a checked row scale. norm includes
 * every finite-box term and fixed-substitution offset. Unit binary aliases
 * cannot increase its coefficient/constant L1 norm. */
inline Q rowAllowance(Q side, Q norm, Q epsilon, std::uint64_t operations) {
  Q nu = Q(operations + 16, Int(1) << 52);
  if (nu >= Q(1, 2) || epsilon < 0 || epsilon >= Q(1, 100))
    throw Refuse("unsupported native arithmetic or tolerance");
  Q magnitude = std::max(Q(1), std::max(abs(side), norm));
  return dyadicUpper(epsilon * magnitude / (1 - epsilon) +
                     nu / (1 - nu) * magnitude +
                     Q(operations + 16, Int(1) << 100));
}
struct Source {
  int n = 0;
  std::vector<double> a;
  std::vector<bool> selected;
  Q side;
  double at(int i, int j) const {
    return a[static_cast<std::size_t>(i) * n + j];
  }
};
struct Factor {
  int n = 0;
  std::vector<std::array<int, 2>> parents;
  std::vector<int> order;
  std::vector<std::uint16_t> weights;
  std::vector<Q> diagonal, height;
  std::vector<int> denominators, unit;
  Q epsilon = 0, delta = 0;
  int weight(int i, int k) const {
    return weights[static_cast<std::size_t>(i) * n + k];
  }
};
// Independently authorize the proposed factor; proposal success is not a proof.
inline void verifyFactor(const std::vector<std::int32_t> &k, double scale,
                          Factor &out, Budget &budget) {
  const int n = out.n;
  auto at = [&](int i, int j) -> std::int64_t {
    return k[static_cast<std::size_t>(i) * n + j];
  };
  Q lambda = rational(scale);
  std::vector<int> suffix(n + 1, 0);
  for (int i = n - 1; i >= 0; --i)
    suffix[i] = suffix[i + 1] + (out.parents[i][0] >= 0 ? 3 : 1);
  // The checked symmetric source and identical grid rounding prove symmetry.
  out.diagonal.resize(n);
  std::vector<std::int64_t> row(n);
  for (int i = 0; i < n; ++i) {
    auto p = out.parents[i];
    budget.charge((p[0] >= 0 ? 3 : 1) * n + suffix[i]);
    for (int j = 0; j < n; ++j)
      row[j] = 2 * at(i, j) - (p[0] >= 0 ? at(p[0], j) + at(p[1], j) : 0);
    for (int j = i; j < n; ++j) {
      auto q = out.parents[j];
      auto entry = 2 * row[j] - (q[0] >= 0 ? row[q[0]] + row[q[1]] : 0);
      if (j == i) {
        if (entry <= 0)
          throw Refuse("deep nonpositive innovation");
        out.diagonal[i] = checked(lambda * entry / (4 * grid));
      } else if (entry != 0)
        throw Refuse("deep exact factor residual");
    }
  }
}
inline void aggregateWeights(Factor &out, Budget &budget) {
  const int n = out.n;
  budget.charge(static_cast<std::uint64_t>(n) * n);
  out.weights.assign(static_cast<std::size_t>(n) * n, 0);
  for (int i : out.order) {
    budget.charge(n);
    auto p = out.parents[i];
    for (int j = 0; j < n; ++j) {
      int sum = p[0] >= 0 ? out.weight(p[0], j) + out.weight(p[1], j) : 0;
      if (sum % 2)
        throw Refuse("deep aggregate denominator ceiling");
      int value = (i == j ? denominator : 0) + sum / 2;
      if (value > denominator)
        throw Refuse("deep aggregate range");
      out.weights[static_cast<std::size_t>(i) * n + j] =
          static_cast<std::uint16_t>(value);
    }
  }
}
inline Factor recognize(const Source &s, Q e, Budget &budget) {
  const int n = s.n;
  if (n <= 0 || s.a.size() != static_cast<std::size_t>(n) * n ||
      s.selected.size() != static_cast<std::size_t>(n) ||
      static_cast<std::size_t>(n) * n * 24 + budget.terms * 24 > maxbytes)
    throw Refuse("deep staged-storage ceiling");
  double scale = std::numeric_limits<double>::infinity();
  bool cross = false;
  for (int i = 0; i < n; ++i) {
    if (!(s.at(i, i) > 0))
      throw Refuse("deep explicit positive diagonal");
    scale = std::min(scale, s.at(i, i));
  }
  budget.charge(static_cast<std::uint64_t>(n) * n);
  std::vector<std::int32_t> k(static_cast<std::size_t>(n) * n);
  std::int64_t largest = 0;
  for (int i = 0; i < n; ++i) {
    budget.charge(n);
    for (int j = 0; j < n; ++j) {
      double value = s.at(i, j);
      if (!std::isfinite(value) || value < 0 || (j < i && value != s.at(j, i)))
        throw Refuse("deep nonnegative quadratic");
      double proposal = std::nearbyint(value / scale * grid);
      if (!std::isfinite(proposal) ||
          proposal > std::numeric_limits<std::int32_t>::max())
        throw Refuse("deep grid arithmetic");
      k[static_cast<std::size_t>(i) * n + j] =
          static_cast<std::int32_t>(proposal);
      largest = std::max(largest, static_cast<std::int64_t>(proposal));
      cross |= i != j && value != 0;
    }
  }
  if (!cross)
    throw Refuse("deep diagonal-only row");
  const std::int64_t prime = 2147483647;
  if (largest >
      std::numeric_limits<std::int64_t>::max() / prime / std::max(n, 8))
    throw Refuse("deep fingerprint arithmetic");
  auto at = [&](int i, int j) -> std::int64_t {
    return k[static_cast<std::size_t>(i) * n + j];
  };
  std::vector<std::int64_t> weight(n), hash(n, 0);
  std::vector<std::vector<int>> candidates(n);
  weight[0] = 1;
  for (int j = 1; j < n; ++j)
    weight[j] = weight[j - 1] * 37 % prime;
  for (int i = 0; i < n; ++i) {
    budget.charge(n);
    for (int j = 0; j < n; ++j) {
      hash[i] = (hash[i] + at(i, j) * weight[j]) % prime;
      if (i != j && 2 * at(i, j) >= at(j, j))
        candidates[i].push_back(j);
    }
  }
  Factor out;
  out.n = n;
  out.parents.assign(n, {{-1, -1}});
  std::vector<bool> alive(n, true), queued(n, true);
  std::deque<int> queue;
  for (int i = 0; i < n; ++i)
    queue.push_back(i);
  while (!queue.empty()) {
    int i = queue.front();
    queue.pop_front();
    queued[i] = false;
    if (!alive[i])
      continue;
    budget.charge(n);
    bool isolated = at(i, i) == grid;
    for (int j = 0; j < n && isolated; ++j)
      if (alive[j] && j != i && at(i, j) != 0)
        isolated = false;
    std::array<int, 2> found{{-1, -1}};
    bool leaf = isolated;
    const auto &h = candidates[i];
    for (std::size_t p = 0; p < h.size() && !leaf; ++p)
      if (alive[h[p]])
        for (std::size_t q = p + 1; q < h.size(); ++q)
          if (alive[h[q]]) {
            budget.charge();
            if (++budget.pairs > 2000000)
              throw Refuse("deep parent-pair ceiling");
            int a = h[p], b = h[q];
            if (at(a, b) != 2 * (at(i, i) - grid))
              continue;
            std::int64_t residual = 2 * at(i, i) - at(a, i) - at(b, i);
            if ((2 * hash[i] - hash[a] - hash[b] - residual * weight[i]) %
                    prime !=
                0)
              continue;
            bool valid = true;
            budget.charge(n);
            for (int j = 0; j < n; ++j)
              if (alive[j] && j != i && 2 * at(i, j) != at(a, j) + at(b, j)) {
                valid = false;
                break;
              }
            if (valid) {
              found = {{a, b}};
              leaf = true;
              break;
            }
          }
    if (!leaf)
      continue;
    out.parents[i] = found;
    out.order.push_back(i);
    alive[i] = false;
    budget.charge(n);
    for (int j = 0; j < n; ++j) {
      hash[j] = (hash[j] - at(j, i) * weight[i]) % prime;
      if (hash[j] < 0)
        hash[j] += prime;
    }
    for (int p : found)
      if (p >= 0 && !queued[p]) {
        queue.push_back(p);
        queued[p] = true;
      }
  }
  if (static_cast<int>(out.order.size()) != n)
    throw Refuse("deep incomplete parent proposal");
  std::reverse(out.order.begin(), out.order.end());
  verifyFactor(k, scale, out, budget);
  aggregateWeights(out, budget);
  out.height.resize(n);
  out.denominators.resize(n);
  out.unit.assign(n, -1);
  for (int j = 0; j < n; ++j) {
    budget.charge(n);
    int sum = 0, g = denominator, nonzero = 0, last = -1;
    for (int i = 0; i < n; ++i)
      if (s.selected[i]) {
        int a = out.weight(i, j);
        sum += a;
        int u = g, v = a;
        while (v) {
          int rem = u % v;
          u = v;
          v = rem;
        }
        g = u;
        if (a) {
          ++nonzero;
          last = i;
        }
      }
    out.height[j] = Q(sum, denominator);
    out.denominators[j] = denominator / g;
    if (nonzero == 1 && out.weight(last, j) == denominator)
      out.unit[j] = last;
    if (sum) {
      if (out.unit[j] >= 0)
        out.delta += out.diagonal[j] * e;
      else {
        int end =
            (out.height[j] * out.denominators[j]).numerator().convert_to<int>();
        Q slope = out.diagonal[j] * Q(2 * end - 1, out.denominators[j]);
        out.delta += slope * out.height[j] * e;
      }
    }
  }
  Int lambda160 = scaled(scale);
  if (lambda160 % grid != 0)
    throw Refuse("deep normalized coefficient denominator");
  lambda160 /= grid;
  Int epsilon = 0;
  for (int i = 0; i < n; ++i)
    if (s.selected[i]) {
      budget.charge(n);
      for (int j = i; j < n; ++j)
        if (s.selected[j]) {
          Int error = lambda160 * at(i, j) - scaled(s.at(i, j));
          if (error > 0)
            epsilon += error * (i == j ? 1 : 2);
        }
    }
  out.epsilon = checked(Q(epsilon, Int(1) << 160));
  out.delta = checked(out.delta);
  return out;
}
struct Row {
  std::vector<std::pair<int, Q>> coefficients;
  Q lhs, rhs;
  bool lower = false, upper = true;
};
struct Form {
  int n = 0;
  std::vector<double> lb, ub;
  std::vector<Row> rows;
  std::vector<int> y, w, cells;
  std::vector<std::set<int>> retained;
  int nonzeros = 0;
};
inline void append(Form &form, Row row) {
  if (form.rows.size() >= maxrows ||
      form.nonzeros + static_cast<int>(row.coefficients.size()) > maxnonzeros)
    throw Refuse("deep emitted-row/nonzero ceiling");
  form.nonzeros += static_cast<int>(row.coefficients.size());
  form.rows.push_back(std::move(row));
}
inline bool chord(Form &form, const Factor &f, int k, int j) {
  if (form.retained[k].count(j))
    return true;
  if (form.rows.size() >= maxrows || form.nonzeros + 2 > maxnonzeros)
    return false;
  int d = f.denominators[k];
  Row r;
  r.coefficients = {{form.y[k], f.diagonal[k] * Q(2 * j + 1, d)},
                    {form.w[k], Q(-1)}};
  r.rhs = f.diagonal[k] * Q(Int(j) * (j + 1), Int(d) * d);
  append(form, std::move(r));
  form.retained[k].insert(j);
  return true;
}
inline void seedChords(Form &form, const Factor &f) {
  for (int k = 0; k < form.n; ++k)
    if (form.y[k] >= 0) {
      if (!chord(form, f, k, 0) || !chord(form, f, k, form.cells[k] - 1))
        throw Refuse("deep mandatory chord ceiling");
    }
}
inline Form initialForm(const Source &s, const Factor &f, Q e, Q gamma,
                        Budget &budget) {
  Form form;
  form.n = s.n;
  int n = s.n;
  budget.charge(10ULL * n);
  form.y.assign(n, -1);
  form.w.assign(n, -1);
  form.cells.assign(n, 0);
  form.retained.resize(n);
  int active = 0;
  for (int k = 0; k < n; ++k)
    if (f.height[k] > 0 && f.unit[k] < 0)
      ++active;
  if (3 * active + 1 > maxrows)
    throw Refuse("deep mandatory rows exceed ceiling");
  for (int k : f.order)
    if (f.height[k] > 0 && f.unit[k] < 0) {
      budget.charge();
      Q eta = f.height[k] * e;
      int end = (f.height[k] * f.denominators[k]).numerator().convert_to<int>();
      form.y[k] = n + static_cast<int>(form.lb.size());
      form.lb.push_back(lower(-eta));
      form.ub.push_back(upper(f.height[k] + eta));
      form.w[k] = n + static_cast<int>(form.lb.size());
      form.lb.push_back(0);
      Q slope = f.diagonal[k] * Q(2 * end - 1, f.denominators[k]);
      form.ub.push_back(
          upper(f.diagonal[k] * f.height[k] * f.height[k] + slope * eta));
      form.cells[k] = end;
    }
  std::vector<std::vector<int>> children(n);
  for (int c = 0; c < n; ++c)
    for (int p : f.parents[c])
      if (p >= 0)
        children[p].push_back(c);
  for (int k : f.order)
    if (form.y[k] >= 0) {
      budget.charge(children[k].size() + 1);
      Row r;
      r.lower = true;
      r.lhs = 0;
      r.rhs = 0;
      r.coefficients.push_back({form.y[k], Q(2)});
      if (s.selected[k])
        r.coefficients.push_back({k, Q(-2)});
      for (int c : children[k]) {
        int column = form.y[c] >= 0 ? form.y[c] : f.unit[c];
        if (column >= 0)
          r.coefficients.push_back({column, Q(-1)});
      }
      append(form, std::move(r));
    }
  Row br;
  br.rhs = checked(s.side + f.epsilon + gamma + f.delta);
  for (int k = 0; k < n; ++k) {
    if (form.w[k] >= 0)
      br.coefficients.push_back({form.w[k], Q(1)});
    else if (f.unit[k] >= 0)
      br.coefficients.push_back({f.unit[k], f.diagonal[k]});
  }
  append(form, std::move(br));
  seedChords(form, f);
  return form;
}
} // namespace pedigreedeep
#endif
