/* Exact certificate kernel for relax_chordalshor (Apache-2.0). */
#ifndef SCIP_CHORDAL_SHOR_HPP
#define SCIP_CHORDAL_SHOR_HPP
#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>
namespace chordalshor {
using boost::multiprecision::cpp_int;
using boost::multiprecision::cpp_rational;
using R = cpp_rational;
using Key = std::vector<int>;
using Poly = std::map<Key, R>;
using IJ = std::pair<int, int>;
using Matrix = std::map<IJ, R>;
struct Refusal : std::runtime_error {
  explicit Refusal(const char *s) : std::runtime_error(s) {}
};
inline R exact(double x) {
  if (!std::isfinite(x))
    throw Refusal("nonfinite proposal");
  if (x == 0.)
    return R(0);
  std::uint64_t bits;
  std::memcpy(&bits, &x, 8);
  unsigned e = (bits >> 52) & 2047;
  cpp_int m = bits & ((std::uint64_t(1) << 52) - 1);
  if (e)
    m += cpp_int(1) << 52;
  int shift = e ? int(e) - 1075 : -1074;
  R value = m;
  if (shift >= 0)
    value *= cpp_int(1) << shift;
  else
    value /= cpp_int(1) << (-shift);
  return bits >> 63 ? -value : value;
}
inline double down(const R &value) {
  double out = value.convert_to<double>();
  if (out == -std::numeric_limits<double>::infinity())
    throw Refusal("negative overflow");
  if (out == std::numeric_limits<double>::infinity())
    out = std::numeric_limits<double>::max();
  while (exact(out) > value)
    out = std::nextafter(out, -std::numeric_limits<double>::infinity());
  if (!std::isfinite(out))
    throw Refusal("negative overflow");
  return out;
}
inline R absr(const R &x) { return x < 0 ? -x : x; }
inline IJ ij(int i, int j) { return {std::min(i, j), std::max(i, j)}; }
struct Budget {
  long work = 2000000;
  std::chrono::steady_clock::time_point end;
  explicit Budget(double seconds)
      : end(std::chrono::steady_clock::now() +
            std::chrono::duration_cast<std::chrono::steady_clock::duration>(
                std::chrono::duration<double>(seconds))) {}
  void take(long n = 1) {
    work -= n;
    if (work < 0 || std::chrono::steady_clock::now() >= end)
      throw Refusal("work/time grant");
  }
  void rational(const R &q) {
    take();
    auto n = numerator(q);
    if (n < 0)
      n = -n;
    auto d = denominator(q);
    if (n == 0 && q != 0)
      throw Refusal("noncanonical rational zero");
    if ((n != 0 && boost::multiprecision::msb(n) >= 16384) ||
        boost::multiprecision::msb(d) >= 16384)
      throw Refusal("rational size");
  }
  double left() const {
    return std::max(0., std::chrono::duration<double>(
                            end - std::chrono::steady_clock::now())
                            .count());
  }
};
inline void clean(Poly &p) {
  for (auto it = p.begin(); it != p.end();)
    if (it->second == 0)
      it = p.erase(it);
    else
      ++it;
}
inline void add(Poly &p, const Poly &a, const R &scale, Budget &budget) {
  budget.take(p.size() + a.size());
  for (auto &t : a) {
    p[t.first] += scale * t.second;
    budget.rational(p[t.first]);
  }
  clean(p);
}
inline Poly times(const Poly &a, const Poly &b, Budget &budget) {
  budget.take(a.size() * b.size());
  Poly p;
  for (auto &x : a)
    for (auto &y : b) {
      Key k = x.first;
      k.insert(k.end(), y.first.begin(), y.first.end());
      std::sort(k.begin(), k.end());
      if (k.size() > 3)
        throw Refusal("degree");
      p[k] += x.second * y.second;
      budget.rational(p[k]);
    }
  if (p.size() > 32768)
    throw Refusal("row expansion");
  clean(p);
  return p;
}
struct Bound {
  bool finite = false;
  R value = 0;
};
struct Interval {
  Bound lo, hi;
};
struct Row {
  Poly network;
  Matrix matrix;
  R side = 0;
  bool equality = false;
  int source = -1;
  int sign = 1;
};
struct Model {
  int nvars = 0;
  std::vector<Row> rows;
  Poly objective;
  std::vector<Interval> bounds;
  std::vector<std::pair<R, R>> norms;
  std::set<int> voltage, angles;
  std::vector<std::pair<int, int>> buses;
  std::map<int, int> beta;
  bool polar = false;
  std::vector<std::vector<int>> cliques, supports;
  std::vector<int> order;
};
inline Poly network(const Model &model, const std::vector<R> &lambda,
                    bool feasibility, Budget &budget) {
  Poly p = feasibility ? Poly{} : model.objective;
  for (std::size_t i = 0; i < lambda.size(); ++i) {
    add(p, model.rows[i].network, lambda[i], budget);
    p[Key{}] -= lambda[i] * model.rows[i].side;
    budget.rational(p[Key{}]);
  }
  return p;
}
inline R minimum(const Poly &p, const std::vector<Interval> &bounds,
                 const Model &model, Budget &budget) {
  auto get = [&](Key k) {
    auto it = p.find(k);
    return it == p.end() ? R(0) : it->second;
  };
  R total = get({});
  cpp_int grid = cpp_int(1) << 40;
  for (int a = 0; a < model.nvars; ++a) {
    if (model.voltage.count(a) || model.angles.count(a))
      continue;
    R q = get({a, a}), c = get({a}), term = 0;
    auto &box = bounds[a];
    if (q < 0)
      throw Refusal("negative total curvature");
    if (q != 0) {
      R x = -c / (2 * q);
      if (box.lo.finite && x < box.lo.value)
        x = box.lo.value;
      if (box.hi.finite && x > box.hi.value)
        x = box.hi.value;
      term = q * x * x + c * x;
    } else if (c != 0) {
      auto &end = c > 0 ? box.lo : box.hi;
      if (!end.finite)
        throw Refusal("unbounded network infimum");
      term = c * end.value;
    }
    budget.rational(term);
    R scaled = term * grid;
    cpp_int num = numerator(scaled), den = denominator(scaled),
            floor = num / den;
    if (num < 0 && num % den != 0)
      --floor;
    if (floor != 0)
      total += R(floor) / grid;
    budget.rational(total);
  }
  return total;
}
struct Certificate {
  R value;
  double bound;
};
inline Certificate check(const Model &model, std::vector<R> lambda,
                         const std::vector<R> &diagonal, Budget &budget,
                         bool feasibility, const std::vector<Interval> &bounds,
                         const std::vector<std::pair<R, R>> &norms,
                         const std::vector<R> &allowances) {
  if (lambda.size() != model.rows.size() || diagonal.size() != norms.size() ||
      allowances.size() != lambda.size())
    throw Refusal("proposal shape");
  for (std::size_t i = 0; i < lambda.size(); ++i)
    if (!model.rows[i].equality && lambda[i] < 0)
      lambda[i] = 0;
  // General checker recovery also covers exact-domain calls with free
  // coordinates. The native accepted-point adapter supplies finite boxes.
  Poly p = network(model, lambda, feasibility, budget);
  for (int a = 0; a < model.nvars; ++a) {
    if (model.voltage.count(a) || model.angles.count(a))
      continue;
    if (p[{a, a}] == 0 && p[{a}] != 0 &&
        (!bounds[a].lo.finite || !bounds[a].hi.finite)) {
      bool done = false;
      for (std::size_t i = 0; i < lambda.size(); ++i) {
        auto &row = model.rows[i];
        auto it = row.network.find({a});
        if (it == row.network.end() || it->second == 0)
          continue;
        bool sole = row.network.size() == 1;
        bool epigraph = !row.equality && it->second < 0 && !bounds[a].hi.finite;
        if (epigraph) {
          for (std::size_t j = 0; j < lambda.size(); ++j)
            if (j != i)
              for (auto &t : model.rows[j].network)
                if (std::find(t.first.begin(), t.first.end(), a) !=
                    t.first.end())
                  epigraph = false;
        }
        if ((row.equality && sole) || epigraph) {
          R candidate = lambda[i] - p[{a}] / it->second;
          if (!row.equality && candidate < 0)
            continue;
          lambda[i] = candidate;
          p = network(model, lambda, feasibility, budget);
          done = true;
          break;
        }
      }
      if (!done)
        throw Refusal("uncancelled network slope");
    }
  }
  p = network(model, lambda, feasibility, budget);
  R phi = minimum(p, bounds, model, budget);
  Matrix matrix;
  for (std::size_t k = 0; k < lambda.size(); ++k)
    for (auto &term : model.rows[k].matrix) {
      budget.take();
      matrix[term.first] += lambda[k] * term.second;
      budget.rational(matrix[term.first]);
    }
  int n = norms.size();
  for (int k = 0; k < n; ++k)
    for (int t = 0; t < 2; ++t)
      matrix[{2 * k + t, 2 * k + t}] -= diagonal[k];
  std::map<IJ, double> numeric;
  double shift = 1e-9;
  for (auto &term : matrix) {
    double v = term.second.convert_to<double>();
    if (!std::isfinite(v))
      throw Refusal("numeric matrix");
    numeric[term.first] = v;
    shift = std::max(shift, std::abs(v) * 1e-12);
  }
  std::vector<int> position(n);
  for (int k = 0; k < n; ++k)
    position[model.order[k]] = k;
  std::vector<std::map<int, double>> columns;
  bool success = false;
  for (int attempt = 0; attempt < 48 && !success; ++attempt) {
    auto work = numeric;
    for (int i = 0; i < 2 * n; ++i)
      work[{i, i}] += shift;
    columns.clear();
    success = true;
    for (int k = 0; k < n && success; ++k) {
      int bus = model.order[k];
      for (int t = 0; t < 2; ++t) {
        int pivot = 2 * bus + t;
        std::vector<int> support;
        for (int j : model.supports[k])
          for (int u = 0; u < 2; ++u)
            if (position[j] > k || (j == bus && u >= t))
              support.push_back(2 * j + u);
        budget.take(support.size() * support.size());
        double d = work[{pivot, pivot}];
        if (!std::isfinite(d) || d <= 0) {
          success = false;
          break;
        }
        double root = std::sqrt(d);
        std::map<int, double> col;
        for (int i : support) {
          double v = i == pivot ? root : work[ij(i, pivot)] / root;
          if (!std::isfinite(v)) {
            success = false;
            break;
          }
          col[i] = v;
        }
        if (!success)
          break;
        columns.push_back(col);
        for (int i : support)
          for (int j : support)
            if (i <= j && i != pivot && j != pivot)
              work[{i, j}] -= col[i] * col[j];
      }
    }
    if (!success)
      shift *= 2;
  }
  if (!success)
    throw Refusal("factor proposal");
  R t = exact(shift);
  Matrix residual = matrix;
  for (int i = 0; i < 2 * n; ++i)
    residual[{i, i}] += t;
  for (auto &col : columns) {
    budget.take(col.size() * col.size());
    for (auto &a : col)
      for (auto &b : col)
        if (a.first <= b.first) {
          auto key = IJ{a.first, b.first};
          residual[key] -= exact(a.second) * exact(b.second);
          budget.rational(residual[key]);
        }
  }
  std::map<IJ, int> home;
  for (std::size_t c = 0; c < model.cliques.size(); ++c) {
    auto &clique = model.cliques[c];
    budget.take(clique.size() * clique.size());
    for (int i : clique)
      for (int j : clique)
        if (i <= j)
          home.emplace(IJ{i, j}, c);
  }
  std::vector<std::map<int, R>> sums(model.cliques.size());
  for (auto &term : residual) {
    auto h = home.find(ij(term.first.first / 2, term.first.second / 2));
    if (h == home.end())
      throw Refusal("residual pattern");
    auto &sum = sums[h->second];
    sum[term.first.first] += absr(term.second);
    if (term.first.first != term.first.second)
      sum[term.first.second] += absr(term.second);
    budget.take();
  }
  R value = phi;
  budget.take(n * sums.size());
  for (int i = 0; i < n; ++i) {
    R g = 0;
    for (auto &sum : sums) {
      auto a = sum.find(2 * i), b = sum.find(2 * i + 1);
      g += std::max(a == sum.end() ? R(0) : a->second,
                    b == sum.end() ? R(0) : b->second);
    }
    R delta = diagonal[i] - t - g;
    value += std::min(R(delta * norms[i].first), R(delta * norms[i].second));
    budget.rational(value);
  }
  for (std::size_t i = 0; i < lambda.size(); ++i) {
    if (allowances[i] < 0)
      throw Refusal("negative allowance");
    value -= absr(lambda[i]) * allowances[i];
    budget.rational(value);
  }
  budget.take();
  return {value, down(value)};
}
inline void chordalize(Model &model, Budget &budget) {
  int n = model.norms.size();
  std::map<int, std::set<int>> graph;
  for (int i = 0; i < n; ++i)
    graph[i];
  for (auto &row : model.rows)
    for (auto &term : row.matrix) {
      int i = term.first.first / 2, j = term.first.second / 2;
      if (i != j) {
        graph[i].insert(j);
        graph[j].insert(i);
      }
    }
  while (!graph.empty()) {
    budget.take(graph.size());
    auto best = graph.begin();
    for (auto it = graph.begin(); it != graph.end(); ++it)
      if (it->second.size() < best->second.size())
        best = it;
    int i = best->first;
    auto nb = best->second;
    model.order.push_back(i);
    auto support = nb;
    support.insert(i);
    model.supports.emplace_back(support.begin(), support.end());
    graph.erase(best);
    budget.take(nb.size() * nb.size());
    for (int j : nb) {
      graph[j].erase(i);
      for (int k : nb)
        if (j != k)
          graph[j].insert(k);
    }
  }
  for (auto &a : model.supports) {
    bool contained = false;
    budget.take(model.supports.size());
    for (auto &b : model.supports)
      if (a.size() < b.size() &&
          std::includes(b.begin(), b.end(), a.begin(), a.end())) {
        contained = true;
        break;
      }
    if (!contained)
      model.cliques.push_back(a);
  }
}
inline bool squaredEnd(const R &lo, const R &hi, const R &point, bool upper) {
  R lower = lo <= 0 && hi >= 0 ? R(0) : std::min(R(lo * lo), R(hi * hi));
  R high = std::max(R(lo * lo), R(hi * hi));
  return point * point == (upper ? high : lower);
}
} // namespace chordalshor
#endif
