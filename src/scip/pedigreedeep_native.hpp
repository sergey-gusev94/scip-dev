/* Acceptance certificate for the final checked native rows. */
#ifndef SCIP_PEDIGREEDEEP_NATIVE_HPP
#define SCIP_PEDIGREEDEEP_NATIVE_HPP
#include "scip/cons_and.h"
#include "scip/cons_knapsack.h"
#include "scip/cons_linear.h"
#include "scip/cons_logicor.h"
#include "scip/cons_setppc.h"
#include "scip/cons_varbound.h"
#include "scip/pedigreedeep.hpp"
#include "scip/scip.h"
#include <cstring>
#include <functional>
#include <unordered_map>
#include <unordered_set>
namespace pedigreedeep {
struct Axis {
  int index = -1, sign = 0, constant = 0;
};
struct Leaf {
  SCIP_VAR *var = nullptr;
  int sign = 1, constant = 0;
};
inline Leaf leaf(SCIP_VAR *v) {
  Leaf out;
  out.var = v;
  for (int depth = 0; depth < 64; ++depth) {
    if (!out.var)
      throw Refuse("missing native variable incidence");
    auto status = SCIPvarGetStatus(out.var);
    if (status == SCIP_VARSTATUS_ORIGINAL)
      out.var = SCIPvarGetTransVar(out.var);
    else if (status == SCIP_VARSTATUS_NEGATED) {
      double b = SCIPvarGetNegationConstant(out.var);
      if (b != 1)
        throw Refuse("unsupported negated binary offset");
      out.constant += out.sign;
      out.sign = -out.sign;
      out.var = SCIPvarGetNegationVar(out.var);
    } else if (status == SCIP_VARSTATUS_AGGREGATED) {
      double a = SCIPvarGetAggrScalar(out.var),
             b = SCIPvarGetAggrConstant(out.var);
      if ((a != 1 && a != -1) || (b != 0 && b != 1))
        throw Refuse("unsupported binary aggregation");
      out.constant += out.sign * static_cast<int>(b);
      out.sign *= static_cast<int>(a);
      out.var = SCIPvarGetAggrVar(out.var);
    } else if (status == SCIP_VARSTATUS_FIXED ||
               ((status == SCIP_VARSTATUS_COLUMN ||
                 status == SCIP_VARSTATUS_LOOSE) &&
                SCIPvarGetLbGlobal(out.var) == SCIPvarGetUbGlobal(out.var))) {
      double b = SCIPvarGetLbGlobal(out.var);
      if (b != 0 && b != 1)
        throw Refuse("unsupported fixed binary value");
      out.constant += out.sign * static_cast<int>(b);
      out.sign = 0;
      out.var = nullptr;
      if (out.constant != 0 && out.constant != 1)
        throw Refuse("binary identity constant");
      return out;
    } else if (status == SCIP_VARSTATUS_COLUMN ||
               status == SCIP_VARSTATUS_LOOSE) {
      if (SCIPvarGetType(out.var) != SCIP_VARTYPE_BINARY &&
          SCIPvarGetType(out.var) != SCIP_VARTYPE_INTEGER)
        throw Refuse("unsupported native binary type");
      if (SCIPvarGetLbGlobal(out.var) < 0 || SCIPvarGetUbGlobal(out.var) > 1)
        throw Refuse("unsupported native binary box");
      if (!((out.sign == 1 && out.constant == 0) ||
            (out.sign == -1 && out.constant == 1)))
        throw Refuse("unsupported binary identity");
      return out;
    } else
      throw Refuse("unsupported native binary alias");
  }
  throw Refuse("binary alias depth");
}
class Axes {
  std::unordered_map<SCIP_VAR *, std::pair<int, Leaf>> representatives;

public:
  std::vector<Axis> original;
  std::vector<SCIP_VAR *> basis;
  explicit Axes(const std::vector<SCIP_VAR *> &vars) {
    for (int i = 0; i < static_cast<int>(vars.size()); ++i) {
      Leaf x = leaf(vars[i]);
      if (x.var) {
        auto it = representatives.find(x.var);
        if (it == representatives.end() ||
            (it->second.second.sign < 0 && x.sign > 0))
          representatives[x.var] = {i, x};
      }
    }
    basis.assign(vars.size(), nullptr);
    for (const auto &entry : representatives) {
      if (entry.second.second.sign != 1 || entry.second.second.constant != 0)
        throw Refuse("no positive source representative for native binary");
      basis[entry.second.first] = entry.first;
    }
    for (auto v : vars)
      original.push_back(get(v));
  }
  Axis get(SCIP_VAR *v) const {
    Leaf x = leaf(v);
    if (!x.var)
      return {-1, 0, x.constant};
    auto it = representatives.find(x.var);
    if (it == representatives.end())
      throw Refuse("native column has no source binary identity");
    const auto &r = it->second;
    int sign = x.sign * r.second.sign;
    int constant = x.constant - sign * r.second.constant;
    if (!((sign == 1 && constant == 0) || (sign == -1 && constant == 1)))
      throw Refuse("non-Boolean source identity");
    return {r.first, sign, constant};
  }
};
struct NativeRow {
  SCIP_CONS *cons = nullptr;
  std::vector<SCIP_VAR *> vars;
  std::vector<double> values;
  double lhs = 0, rhs = 0;
};
inline void nativeCount(int count, int limit) {
  if (count < 0 || count > std::min(maxnonzeros, limit))
    throw Refuse("native row staging ceiling");
}
inline void checkColumns(const std::vector<SCIP_VAR *> &columns) {
  std::vector<SCIP_VAR *> sorted = columns;
  if (std::find(sorted.begin(), sorted.end(), nullptr) != sorted.end())
    throw Refuse("missing native row column");
  std::sort(sorted.begin(), sorted.end());
  if (std::adjacent_find(sorted.begin(), sorted.end()) != sorted.end())
    throw Refuse("repeated native row column");
}
inline NativeRow readRow(SCIP *scip, SCIP_CONS *cons, int limit = maxnonzeros,
                         Budget *budget = nullptr) {
  if (!cons || !SCIPconsIsActive(cons) || !SCIPconsIsChecked(cons) ||
      !SCIPconsIsEnforced(cons) || SCIPconsIsLocal(cons) ||
      SCIPconsIsModifiable(cons))
    throw Refuse("inactive or unsupported native premise");
  NativeRow row;
  row.cons = cons;
  auto count = [&](int n) {
    nativeCount(n, limit);
    if (n == 0)
      throw Refuse("empty native premise");
    // Copy, canonical-column validation, and the bounded sort workspace.
    if (budget)
      budget->charge(static_cast<std::uint64_t>(n) *
                     (4 + static_cast<int>(std::ceil(std::log2(n + 1.)))));
  };
  const char *name = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
  if (std::strcmp(name, "linear") == 0) {
    int n = SCIPgetNVarsLinear(scip, cons);
    count(n);
    row.vars.assign(SCIPgetVarsLinear(scip, cons),
                    SCIPgetVarsLinear(scip, cons) + n);
    row.values.assign(SCIPgetValsLinear(scip, cons),
                      SCIPgetValsLinear(scip, cons) + n);
    row.lhs = SCIPgetLhsLinear(scip, cons);
    row.rhs = SCIPgetRhsLinear(scip, cons);
  } else if (std::strcmp(name, "varbound") == 0) {
    count(2);
    row.vars = {SCIPgetVarVarbound(scip, cons),
                SCIPgetVbdvarVarbound(scip, cons)};
    row.values = {1., SCIPgetVbdcoefVarbound(scip, cons)};
    row.lhs = SCIPgetLhsVarbound(scip, cons);
    row.rhs = SCIPgetRhsVarbound(scip, cons);
  } else if (std::strcmp(name, "setppc") == 0) {
    int n = SCIPgetNVarsSetppc(scip, cons);
    count(n);
    row.vars.assign(SCIPgetVarsSetppc(scip, cons),
                    SCIPgetVarsSetppc(scip, cons) + n);
    row.values.assign(n, 1.);
    auto type = SCIPgetTypeSetppc(scip, cons);
    row.lhs = type == SCIP_SETPPCTYPE_PACKING ? -SCIPinfinity(scip) : 1.;
    row.rhs = type == SCIP_SETPPCTYPE_COVERING ? SCIPinfinity(scip) : 1.;
  } else if (std::strcmp(name, "logicor") == 0) {
    int n = SCIPgetNVarsLogicor(scip, cons);
    count(n);
    row.vars.assign(SCIPgetVarsLogicor(scip, cons),
                    SCIPgetVarsLogicor(scip, cons) + n);
    row.values.assign(n, 1.);
    row.lhs = 1.;
    row.rhs = SCIPinfinity(scip);
  } else if (std::strcmp(name, "knapsack") == 0) {
    int n = SCIPgetNVarsKnapsack(scip, cons);
    count(n);
    row.vars.assign(SCIPgetVarsKnapsack(scip, cons),
                    SCIPgetVarsKnapsack(scip, cons) + n);
    for (int j = 0; j < n; ++j) {
      if (budget && j % 256 == 0)
        budget->charge();
      auto w = SCIPgetWeightsKnapsack(scip, cons)[j];
      if (w > (1LL << 53) || w < -(1LL << 53))
        throw Refuse("knapsack coefficient range");
      row.values.push_back(static_cast<double>(w));
    }
    auto c = SCIPgetCapacityKnapsack(scip, cons);
    if (c > (1LL << 53) || c < -(1LL << 53))
      throw Refuse("knapsack side range");
    row.lhs = -SCIPinfinity(scip);
    row.rhs = static_cast<double>(c);
  } else
    throw Refuse("unsupported native row handler");
  checkColumns(row.vars);
  return row;
}
inline Q nativeSlack(SCIP *scip, const NativeRow &row, bool lower, Q e,
                     Budget &budget) {
  double side = lower ? row.lhs : row.rhs;
  if (SCIPisInfinity(scip, std::abs(side)))
    throw Refuse("infinite native side");
  double magnitude = 0, cleanup = 0;
  Q offset = 0;
  for (std::size_t i = 0; i < row.vars.size(); ++i) {
    budget.charge();
    double c = row.values[i], lo = SCIPvarGetLbGlobal(row.vars[i]),
           hi = SCIPvarGetUbGlobal(row.vars[i]);
    double b = std::max(std::abs(lo), std::abs(hi));
    if (!std::isfinite(c) || SCIPisInfinity(scip, b))
      throw Refuse("unbounded native row evaluator");
    b = upper(rational(b) + e * std::max(Q(1), rational(b)) +
              Q(1, Int(1) << 40));
    if (c != 0)
      magnitude = std::nextafter(
          magnitude + std::nextafter(std::abs(c) * b, INFINITY), INFINITY);
    if (SCIPvarGetStatus(row.vars[i]) == SCIP_VARSTATUS_NEGATED)
      offset +=
          abs(rational(c) * rational(SCIPvarGetNegationConstant(row.vars[i])));
    else if (SCIPvarGetStatus(row.vars[i]) == SCIP_VARSTATUS_FIXED)
      offset += abs(rational(c) * rational(lo));
    else if (SCIPvarGetStatus(row.vars[i]) == SCIP_VARSTATUS_AGGREGATED ||
             SCIPvarGetStatus(row.vars[i]) == SCIP_VARSTATUS_MULTAGGR)
      throw Refuse("native row has an unresolved stored alias");
    double cleaned = SCIPisZero(scip, c)
                         ? 0
                         : (SCIPisIntegral(scip, c) ? SCIPround(scip, c) : c);
    if (c != cleaned)
      cleanup = std::nextafter(
          cleanup + std::nextafter(std::abs(c - cleaned) * b, INFINITY),
          INFINITY);
  }
  Q nu = Q(32 * row.vars.size() + 256, Int(1) << 52);
  if (nu >= Q(1, 2))
    throw Refuse("native evaluator arithmetic budget");
  Q error = nu / (1 - nu) * (rational(magnitude) + abs(rational(side))) +
            Q(16 * row.vars.size() + 256, Int(1) << 100);
  Q slack = e * std::max(Q(1), Q(abs(rational(side)) + offset)) / (1 - e) +
            error + rational(cleanup);
  // Both handlers can stop at a satisfied prefix. The omitted literals may
  // each be negative within their native bound tolerance.
  const char *kind = SCIPconshdlrGetName(SCIPconsGetHdlr(row.cons));
  if (lower && (!std::strcmp(kind, "logicor") ||
                (!std::strcmp(kind, "setppc") &&
                 SCIPgetTypeSetppc(scip, row.cons) == SCIP_SETPPCTYPE_COVERING)))
    slack += row.vars.size() * e;
  return dyadicUpper(slack);
}
inline double downAdd(double a, double b) {
  if (a == 0)
    return b;
  if (b == 0)
    return a;
  if (a == -b)
    return 0;
  double v = std::nextafter(a + b, -INFINITY);
  if (!std::isfinite(v))
    throw Refuse("native polynomial overflow");
  return v;
}
class Difference {
  int n;
  std::vector<double> linear, cross;
  double constant = 0;

public:
  explicit Difference(int count)
      : n(count), linear(count, 0),
        cross(static_cast<std::size_t>(count) * (count + 1) / 2, 0) {}
  void term(int i, int j, double c) {
    if (!std::isfinite(c))
      throw Refuse("nonfinite native coefficient");
    if (i < 0 && j < 0)
      constant = downAdd(constant, c);
    else if (i < 0 || j < 0 || i == j) {
      int k = i < 0 ? j : i;
      linear[k] = downAdd(linear[k], c);
    } else {
      if (i > j)
        std::swap(i, j);
      auto index = static_cast<std::size_t>(j) * (j + 1) / 2 + i;
      cross[index] = downAdd(cross[index], c);
    }
  }
  void product(double c, Axis a, Axis b) {
    if (a.constant && b.constant)
      term(-1, -1, c * a.constant * b.constant);
    if (a.index >= 0 && b.constant)
      term(a.index, -1, c * a.sign * b.constant);
    if (b.index >= 0 && a.constant)
      term(b.index, -1, c * b.sign * a.constant);
    if (a.index >= 0 && b.index >= 0)
      term(a.index, b.index, c * a.sign * b.sign);
  }
  void product(Q c, Axis a, Axis b) {
    // Each expansion coefficient is rounded down separately; negative signs
    // must be applied before that rounding.
    if (a.constant && b.constant)
      term(-1, -1, lower(c * a.constant * b.constant));
    if (a.index >= 0 && b.constant)
      term(a.index, -1, lower(c * a.sign * b.constant));
    if (b.index >= 0 && a.constant)
      term(b.index, -1, lower(c * b.sign * a.constant));
    if (a.index >= 0 && b.index >= 0)
      term(a.index, b.index, lower(c * a.sign * b.sign));
  }
  Q residual(Budget &budget, std::size_t staged = 0) const {
    // Allocate positive Boolean linear mass to negative products. A product
    // demand can be paid by either endpoint because r_i*r_j <= r_i,r_j.
    // Exact max flow avoids an order-dependent loss from greedy allocation.
    struct Demand {
      int a, b;
      Int value;
    };
    std::vector<Demand> demands;
    auto flowWord = [](Int value) -> Int {
      if (value != 0 && boost::multiprecision::msb(value) >= 256)
        throw Refuse("native flow integer range");
      return value;
    };
    auto debt = [&](double value) -> Int {
      if (value >= 0)
        return 0;
      return flowWord(scaled(std::max(-value, std::ldexp(1., -100))));
    };
    budget.charge(n);
    Int unpaid = debt(constant), total = 0;
    std::vector<Int> capacity(n);
    for (int i = 0; i < n; ++i) {
      if (linear[i] >= std::ldexp(1., -100))
        capacity[i] = flowWord(scaled(linear[i]));
      else
        unpaid += debt(linear[i]);
    }
    for (int j = 0; j < n; ++j) {
      budget.charge(n);
      for (int i = 0; i < j; ++i) {
        Int value = debt(cross[static_cast<std::size_t>(j) * (j + 1) / 2 + i]);
        if (value == 0)
          continue;
        if (std::max(staged, static_cast<std::size_t>(n) * n * 12 + n * 256) +
                (demands.size() + 1) * 768 >
            maxbytes)
          throw Limit("native residual-flow storage ceiling");
        total = flowWord(total + value);
        demands.push_back({i, j, std::move(value)});
      }
    }
    struct Edge {
      int target, reverse;
      Int capacity;
    };
    demands.shrink_to_fit();
    int first = 1 + n, sink = first + static_cast<int>(demands.size());
    budget.charge(4ULL * (sink + 1) + 8ULL * demands.size());
    std::vector<std::vector<Edge>> graph(sink + 1);
    // Exact reserves and 256-bit capacities keep 768 bytes per demand
    // conservative, including cpp_int heap payloads and graph workspace.
    graph[0].reserve(demands.size());
    graph[sink].reserve(n);
    std::vector<int> degrees(n, 1);
    for (const auto &d : demands) {
      ++degrees[d.a];
      ++degrees[d.b];
    }
    for (int i = 0; i < n; ++i)
      graph[i + 1].reserve(degrees[i]);
    for (int i = first; i < sink; ++i)
      graph[i].reserve(3);
    auto add = [&](int a, int b, const Int &c) {
      int ar = static_cast<int>(graph[a].size()),
          br = static_cast<int>(graph[b].size());
      graph[a].push_back({b, br, c});
      graph[b].push_back({a, ar, 0});
    };
    for (int i = 0; i < n; ++i)
      if (capacity[i] > 0)
        add(i + 1, sink, capacity[i]);
    for (std::size_t j = 0; j < demands.size(); ++j) {
      budget.charge();
      auto &d = demands[j];
      int node = first + static_cast<int>(j);
      add(0, node, d.value);
      add(node, d.a + 1, d.value);
      add(node, d.b + 1, d.value);
    }
    std::vector<int> level(sink + 1), next(sink + 1);
    std::function<Int(int, const Int &)> send =
        [&](int v, const Int &available) -> Int {
      if (v == sink)
        return available;
      for (int &k = next[v]; k < static_cast<int>(graph[v].size()); ++k) {
        budget.charge();
        auto &edge = graph[v][k];
        if (edge.capacity <= 0 || level[edge.target] != level[v] + 1)
          continue;
        Int amount = send(edge.target, std::min(available, edge.capacity));
        if (amount > 0) {
          edge.capacity -= amount;
          graph[edge.target][edge.reverse].capacity += amount;
          return amount;
        }
      }
      return 0;
    };
    Int flow = 0;
    while (flow < total) {
      budget.charge(2ULL * (sink + 1));
      std::fill(level.begin(), level.end(), -1);
      level[0] = 0;
      std::deque<int> queue{0};
      while (!queue.empty()) {
        int v = queue.front();
        queue.pop_front();
        for (const auto &edge : graph[v]) {
          budget.charge();
          if (edge.capacity > 0 && level[edge.target] < 0) {
            level[edge.target] = level[v] + 1;
            queue.push_back(edge.target);
          }
        }
      }
      if (level[sink] < 0)
        break;
      std::fill(next.begin(), next.end(), 0);
      while (flow < total) {
        Int amount = send(0, total - flow);
        if (amount == 0)
          break;
        flow += amount;
      }
    }
    return checked(Q(unpaid + total - flow, Int(1) << 160));
  }
};
struct And {
  Axis a, b;
};
struct NativeCertificate {
  Q gamma = 0, residual = 0;
  std::vector<Row> affine;
  std::vector<Axis> axes;
  std::vector<SCIP_VAR *> basis;
  int ands = 0, glovers = 0;
};
struct LoadCandidate {
  SCIP_CONS *row = nullptr;
  double coefficient = 0;
};
struct LoadRows {
  std::vector<LoadCandidate> lower, upper;
  std::vector<SCIP_CONS *> bound;
};
inline NativeCertificate nativeCertificate(SCIP *scip, const Source &source,
                                           const std::vector<SCIP_VAR *> &vars,
                                           const std::string &name, Q e,
                                           Budget &budget) {
  if (source.n <= 0 || vars.size() != static_cast<std::size_t>(source.n) ||
      source.selected.size() != vars.size() ||
      source.a.size() != vars.size() * vars.size())
    throw Refuse("missing source/native layout");
  budget.charge(vars.size() * 4);
  SCIP_Bool check = FALSE, relmax = FALSE;
  SCIP_CALL_ABORT(SCIPgetBoolParam(scip, "lp/checkprimfeas", &check));
  SCIP_CALL_ABORT(
      SCIPgetBoolParam(scip, "constraints/linear/checkrelmaxabs", &relmax));
  if (!check || relmax || sizeof(double) != 8 ||
      !std::numeric_limits<double>::is_iec559)
    throw Refuse("unsupported native acceptance profile");
  Axes axes(vars);
  NativeCertificate result;
  result.axes = axes.original;
  result.basis = axes.basis;
  auto quota = readRow(scip, SCIPfindCons(scip, name.c_str()), maxnonzeros, &budget);
  if (SCIPisInfinity(scip, std::abs(quota.rhs)) || source.side <= 0)
    throw Refuse("native upper budget required");
  // Upgraded linear equalities can remain active until linear EXITPRE, then
  // disappear in favour of another handler's differently scaled check.
  if (!std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(quota.cons)),
                   "linear") &&
      quota.lhs == quota.rhs)
    throw Refuse("pending linear-equality provenance");
  std::size_t staged = static_cast<std::size_t>(source.n) * source.n * 16 +
                       source.n * 1024ULL + quota.vars.size() * 512ULL;
  // A useful premise contains source axes (including negations) and one load
  // column. Larger optional rows are omitted, not allocated without a bound.
  int workspace =
      std::max(static_cast<int>(quota.vars.size()), 2 * source.n + 1);
  staged += 32ULL * workspace;
  if (staged > maxbytes)
    throw Limit("native proof staging ceiling");
  std::unordered_set<SCIP_VAR *> quotaColumns(quota.vars.begin(),
                                              quota.vars.end());
  Q scale = rational(quota.rhs) / source.side;
  if (scale <= 0)
    scale = 1;
  scale = checked(scale);
  budget.charge(static_cast<std::uint64_t>(source.n) * (source.n + 1) / 2);
  Difference difference(source.n);
  for (int i = 0; i < source.n; ++i)
    if (source.selected[i]) {
      budget.charge(source.n);
      for (int j = i; j < source.n; ++j)
        if (source.selected[j] && source.at(i, j) != 0)
          difference.product(-source.at(i, j) * (i == j ? 1 : 2),
                             axes.original[i], axes.original[j]);
    }
  std::unordered_map<SCIP_VAR *, And> ands;
  SCIP_CONSHDLR *handler = SCIPfindConshdlr(scip, "and");
  if (handler)
    for (int i = 0; i < SCIPconshdlrGetNConss(handler); ++i) {
      budget.charge();
      SCIP_CONS *c = SCIPconshdlrGetConss(handler)[i];
      if (!SCIPconsIsActive(c) || !SCIPconsIsChecked(c) ||
          !SCIPconsIsEnforced(c) || SCIPconsIsLocal(c) ||
          SCIPconsIsModifiable(c) || SCIPgetNVarsAnd(scip, c) != 2)
        continue;
      if (!quotaColumns.count(SCIPgetResultantAnd(scip, c)))
        continue;
      try {
        auto x = SCIPgetVarsAnd(scip, c);
        ands.emplace(SCIPgetResultantAnd(scip, c),
                     And{axes.get(x[0]), axes.get(x[1])});
      } catch (const Refuse &) {
      }
    }
  std::unordered_map<SCIP_VAR *, LoadRows> loads;
  for (const char *kind : {"linear", "varbound"}) {
    handler = SCIPfindConshdlr(scip, kind);
    if (!handler)
      continue;
    for (int k = 0; k < SCIPconshdlrGetNConss(handler); ++k) {
      SCIP_CONS *c = SCIPconshdlrGetConss(handler)[k];
      budget.charge();
      if (c == quota.cons || !SCIPconsIsActive(c) || !SCIPconsIsChecked(c))
        continue;
      try {
        NativeRow r = readRow(scip, c, workspace, &budget);
        if (!std::strcmp(kind, "linear") && r.lhs == r.rhs)
          continue;
        budget.charge(r.vars.size() + 1);
        SCIP_VAR *w = nullptr;
        double cw = 0;
        bool multiple = false;
        for (std::size_t i = 0; i < r.vars.size(); ++i)
          if (SCIPvarGetType(r.vars[i]) == SCIP_VARTYPE_CONTINUOUS &&
              SCIPvarGetLbGlobal(r.vars[i]) != SCIPvarGetUbGlobal(r.vars[i])) {
            if (w) {
              multiple = true;
              break;
            }
            w = r.vars[i];
            cw = r.values[i];
          }
        if (!w || multiple || cw == 0 || !quotaColumns.count(w))
          continue;
        if (staged + 128 > maxbytes)
          throw Limit("native link staging ceiling");
        staged += 128;
        double lo = cw < 0 ? r.lhs : r.rhs, hi = cw < 0 ? r.rhs : r.lhs;
        if (!SCIPisInfinity(scip, std::abs(lo)))
          loads[w].lower.push_back({c, cw});
        if (!SCIPisInfinity(scip, std::abs(hi)))
          loads[w].upper.push_back({c, cw});
        if (std::strcmp(kind, "varbound") == 0 &&
            SCIPgetVarVarbound(scip, c) == w &&
            !SCIPisInfinity(scip, std::abs(r.rhs)))
          loads[w].bound.push_back(c);
      } catch (const Refuse &) {
      }
    }
  }
  Q payment = nativeSlack(scip, quota, false, e, budget) / scale;
  for (std::size_t col = 0; col < quota.vars.size(); ++col) {
    budget.charge();
    auto v = quota.vars[col];
    Q coefficient = rational(quota.values[col]) / scale;
    try {
      auto a = axes.get(v);
      if (scale == 1)
        difference.product(quota.values[col], a, Axis{-1, 0, 1});
      else
        difference.product(coefficient, a, Axis{-1, 0, 1});
      payment += abs(coefficient) * e;
      continue;
    } catch (const Refuse &) {
    }
    auto ai = ands.find(v);
    if (ai != ands.end()) {
      if (scale == 1)
        difference.product(quota.values[col], ai->second.a, ai->second.b);
      else
        difference.product(coefficient, ai->second.a, ai->second.b);
      payment += abs(coefficient) * 4 * e;
      ++result.ands;
      continue;
    }
    bool found = false;
    auto li = loads.find(v);
    if (li != loads.end() && SCIPvarGetLbGlobal(v) >= 0) {
      const auto &record = li->second;
      for (auto bc : record.bound) {
        budget.charge();
        if (found)
          break;
        auto br = readRow(scip, bc, workspace, &budget);
        auto factorvar = SCIPgetVbdvarVarbound(scip, bc);
        double c = SCIPgetVbdcoefVarbound(scip, bc);
        if (c == 0)
          continue;
        try {
          Axis factor = axes.get(factorvar);
          Q U = abs(rational(c)), offset = rational(br.rhs);
          if (c > 0) {
            factor.constant = 1 - factor.constant;
            factor.sign = -factor.sign;
            offset -= U;
          }
          Q tau0 =
              nativeSlack(scip, br, false, e, budget) + std::max(Q(0), offset);
          for (auto low : record.lower) {
            budget.charge();
            if (found)
              break;
            if (low.row == bc)
              continue;
            NativeRow lr = readRow(scip, low.row, workspace, &budget);
            Q mul = -Q(1) / rational(low.coefficient);
            Q lowSide = rational(low.coefficient < 0 ? lr.lhs : lr.rhs) * mul;
            std::map<SCIP_VAR *, Q> raw;
            std::vector<std::pair<Axis, Q>> load;
            Q norm = 0;
            bool supported = true;
            for (std::size_t j = 0; j < lr.vars.size(); ++j)
              if (lr.vars[j] != v) {
                try {
                  Axis a = axes.get(lr.vars[j]);
                  Q q = rational(lr.values[j]) * mul;
                  load.push_back({a, q});
                  raw[lr.vars[j]] += q;
                  norm += abs(q);
                } catch (const Refuse &) {
                  supported = false;
                  break;
                }
              }
            if (!supported)
              continue;
            Q taul = nativeSlack(scip, lr, low.coefficient < 0, e, budget) /
                     abs(rational(low.coefficient));
            for (auto up : record.upper) {
              budget.charge();
              if (up.row == bc || up.row == low.row)
                continue;
              NativeRow ur = readRow(scip, up.row, workspace, &budget);
              Q umul = -Q(1) / rational(up.coefficient);
              Q upSide = rational(up.coefficient < 0 ? ur.rhs : ur.lhs) * umul;
              std::map<SCIP_VAR *, Q> discrepancy = raw;
              discrepancy[factorvar] += c < 0 ? U : -U;
              Q constant = -lowSide + (c < 0 ? Q(0) : U) - U + upSide;
              bool valid = true;
              for (std::size_t j = 0; j < ur.vars.size(); ++j)
                if (ur.vars[j] != v) {
                  try {
                    (void)axes.get(ur.vars[j]);
                    discrepancy[ur.vars[j]] -= rational(ur.values[j]) * umul;
                  } catch (const Refuse &) {
                    valid = false;
                    break;
                  }
                }
              if (!valid)
                continue;
              Q mismatch = abs(constant);
              for (const auto &t : discrepancy)
                mismatch += abs(t.second) * (1 + e);
              Q tauu = nativeSlack(scip, ur, up.coefficient > 0, e, budget) /
                           abs(rational(up.coefficient)) +
                       mismatch;
              Q delta0 = std::max(U * e + tau0, e);
              Q delta1 = std::max(taul, U * e + tauu) + norm * e;
              difference.product(coefficient * (-lowSide), factor,
                                 Axis{-1, 0, 1});
              for (const auto &t : load)
                difference.product(coefficient * t.second, factor, t.first);
              payment += abs(coefficient) * std::max(delta0, delta1);
              ++result.glovers;
              found = true;
              break;
            }
          }
        } catch (const Refuse &) {
        }
      }
    }
    if (!found) {
      double bound =
          coefficient >= 0 ? SCIPvarGetLbGlobal(v) : SCIPvarGetUbGlobal(v);
      if (SCIPisInfinity(scip, std::abs(bound)))
        throw Refuse("unbounded missing native semantic");
      difference.product(coefficient * rational(bound), Axis{-1, 0, 1},
                         Axis{-1, 0, 1});
      payment += abs(coefficient) * e * std::max(Q(1), abs(rational(bound)));
    }
    payment = dyadicUpper(payment);
  }
  result.residual = difference.residual(budget, staged);
  result.gamma =
      dyadicUpper(std::max(Q(0), rational(quota.rhs) / scale - source.side +
                                     payment + result.residual));
  // Copied integer premises are exact at rounded selections only after this
  // actual checked-row margin proof. Others are omitted from the private LP.
  for (const char *kind :
       {"linear", "varbound", "setppc", "knapsack", "logicor"}) {
    handler = SCIPfindConshdlr(scip, kind);
    if (!handler)
      continue;
    for (int k = 0; k < SCIPconshdlrGetNConss(handler); ++k) {
      auto c = SCIPconshdlrGetConss(handler)[k];
      budget.charge();
      if (c == quota.cons)
        continue;
      if (result.affine.size() >= maxbackendrows)
        throw Refuse("native affine staging ceiling");
      try {
        auto r = readRow(scip, c, workspace, &budget);
        std::map<int, Q> coefficients;
        Q constant = 0, norm = 0;
        for (std::size_t j = 0; j < r.vars.size(); ++j) {
          Axis a = axes.get(r.vars[j]);
          Q q = rational(r.values[j]);
          constant += q * a.constant;
          if (a.index >= 0)
            coefficients[a.index] += q * a.sign;
          norm += abs(q);
        }
        bool integral = true;
        for (const auto &a : coefficients)
          integral &= a.second.denominator() == 1;
        if (!integral)
          continue;
        Row row;
        if (!SCIPisInfinity(scip, -r.lhs)) {
          row.lhs = rational(r.lhs) - constant;
          if (row.lhs.denominator() != 1 ||
              nativeSlack(scip, r, true, e, budget) + norm * e >= 1)
            continue;
          row.lower = true;
        }
        if (!SCIPisInfinity(scip, r.rhs)) {
          row.rhs = rational(r.rhs) - constant;
          if (row.rhs.denominator() != 1 ||
              nativeSlack(scip, r, false, e, budget) + norm * e >= 1)
            continue;
          row.upper = true;
        } else
          row.upper = false;
        if (!row.lower && !row.upper)
          continue;
        row.coefficients.reserve(coefficients.size());
        for (auto a : coefficients)
          if (a.second != 0)
            row.coefficients.push_back(a);
        if (!row.coefficients.empty()) {
          std::size_t bytes = 512 + row.coefficients.capacity() * 128;
          if (staged + bytes > maxbytes)
            throw Limit("native affine staging ceiling");
          staged += bytes;
          result.affine.push_back(std::move(row));
        }
        if (result.affine.size() >= maxbackendrows)
          throw Refuse("native affine staging ceiling");
      } catch (const Refuse &) {
      }
    }
  }
  // Captured aliases are identities, not approximate copied premises.
  for (int i = 0; i < source.n; ++i) {
    if (!source.selected[i])
      continue; // already fixed to zero in the private box
    Axis a = axes.original[i];
    if (a.index == i && a.sign == 1 && a.constant == 0)
      continue;
    Row row;
    row.lower = true;
    row.lhs = row.rhs = a.constant;
    row.coefficients.push_back({i, Q(1)});
    if (a.index >= 0)
      row.coefficients.push_back({a.index, Q(-a.sign)});
    result.affine.push_back(std::move(row));
  }
  return result;
}
} // namespace pedigreedeep
#endif
