/* Certified original-domain chordal Shor root bounds (Apache-2.0). */
#include "scip/relax_chordalshor.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_varidx.h"
#include "scip/pub_expr.h"
#include "scip/scip_expr.h"
#include "scip/scip_nlpi.h"
#include "scip/scip_event.h"
#include "scip/pub_event.h"
#include "scip/scip_tree.h"
#include <memory>
#include <string>
#include <unordered_map>
// Exact arithmetic is required; missing Boost is a build error.
#include "scip/chordal_shor.hpp"
#include <cfenv>
#ifdef __GLIBC__
#include <gnu/libc-version.h>
#endif
using namespace chordalshor;
namespace {
struct Trig {
  bool sine;
  std::map<int, int> angles;
};
struct Source {
  Poly polynomial;
  SCIP_EXPR *expression = nullptr;
  std::vector<int> linearindices;
  std::vector<double> linearvalues;
  Interval sides;
  bool linear = false;
};
struct Original {
  Model model;
  std::vector<SCIP_VAR *> variables;
  std::unordered_map<SCIP_VAR *, int> index;
  std::vector<Source> sources;
  std::vector<Trig> trig;
  std::vector<std::vector<int>> normsource;
  std::vector<Interval> declared;
  R originaloffset = 0;
  int sense = 1;
  ~Original() = default;
};
inline Bound endpoint(SCIP *scip, double x) {
  Bound b;
  if (!SCIPisInfinity(scip, std::abs(x))) {
    b.finite = true;
    b.value = exact(x);
  }
  return b;
}
inline std::string kind(SCIP_EXPR *expr) {
  return SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
}
Poly expand(SCIP *scip, SCIP_EXPR *root, Original &original, Budget &budget,
            std::map<SCIP_EXPR *, Poly> &memo) {
  std::vector<std::pair<SCIP_EXPR *, bool>> stack{{root, false}};
  while (!stack.empty()) {
    auto item = stack.back();
    stack.pop_back();
    SCIP_EXPR *expr = item.first;
    if (memo.count(expr))
      continue;
    budget.take();
    int nc = SCIPexprGetNChildren(expr);
    auto children = SCIPexprGetChildren(expr);
    std::string type = kind(expr);
    if (!item.second && nc) {
      budget.take(nc);
      stack.emplace_back(expr, true);
      for (int i = 0; i < nc; ++i)
        stack.emplace_back(children[i], false);
      continue;
    }
    Poly p;
    if (SCIPisExprVar(scip, expr)) {
      auto it = original.index.find(SCIPgetVarExprVar(expr));
      if (it == original.index.end())
        throw Refusal("unknown original variable");
      p[{it->second}] = 1;
    } else if (SCIPisExprValue(scip, expr))
      p[{}] = exact(SCIPgetValueExprValue(expr));
    else if (SCIPisExprSum(scip, expr)) {
      p[{}] = exact(SCIPgetConstantExprSum(expr));
      auto coefs = SCIPgetCoefsExprSum(expr);
      for (int i = 0; i < nc; ++i)
        add(p, memo.at(children[i]), exact(coefs[i]), budget);
    } else if (SCIPisExprProduct(scip, expr)) {
      p[{}] = exact(SCIPgetCoefExprProduct(expr));
      for (int i = 0; i < nc; ++i)
        p = times(p, memo.at(children[i]), budget);
    } else if (SCIPisExprPower(scip, expr) &&
               SCIPgetExponentExprPow(expr) == 2.)
      p = times(memo.at(children[0]), memo.at(children[0]), budget);
    else if ((type == "sin" || type == "cos") && nc == 1) {
      Trig trig{type == "sin", {}};
      Poly arg = memo.at(children[0]);
      clean(arg);
      if (arg.size() != 2)
        throw Refusal("trig argument");
      std::multiset<int> signs;
      for (auto &term : arg) {
        if (term.first.size() != 1 || term.first[0] < 0 ||
            (term.second != 1 && term.second != -1))
          throw Refusal("phase shift or trig argument");
        int s = term.second.convert_to<int>();
        trig.angles[term.first[0]] = s;
        signs.insert(s);
      }
      if (signs != std::multiset<int>{-1, 1})
        throw Refusal("trig orientation");
      int token = -1;
      bool found = false;
      for (std::size_t k = 0; k < original.trig.size(); ++k)
        if (original.trig[k].sine == trig.sine &&
            original.trig[k].angles == trig.angles) {
          token = -1 - int(k);
          found = true;
          break;
        }
      if (!found) {
        token = -1 - int(original.trig.size());
        original.trig.push_back(trig);
      }
      p[{token}] = 1;
    } else
      throw Refusal("expression grammar");
    clean(p);
    memo.emplace(expr, std::move(p));
  }
  budget.take(memo.at(root).size());
  return memo.at(root);
}
void capture(SCIP *scip, Original &original, Budget &budget) {
  auto &model = original.model;
  model.nvars = SCIPgetNOrigVars(scip);
  auto vars = SCIPgetOrigVars(scip);
  if (model.nvars == 0 || SCIPgetOrigObjscale(scip) != 1.)
    throw Refusal("objective representation");
  original.sense = int(SCIPgetObjsense(scip));
  original.originaloffset = exact(SCIPgetOrigObjoffset(scip));
  model.objective[{}] = original.sense * original.originaloffset;
  for (int i = 0; i < model.nvars; ++i) {
    budget.take();
    if (SCIPvarGetType(vars[i]) != SCIP_VARTYPE_CONTINUOUS)
      throw Refusal("discrete variable");
    original.variables.push_back(vars[i]);
    original.index[vars[i]] = i;
    Interval b{endpoint(scip, SCIPvarGetLbOriginal(vars[i])),
               endpoint(scip, SCIPvarGetUbOriginal(vars[i]))};
    model.bounds.push_back(b);
    original.declared.push_back(b);
    R obj = original.sense * exact(SCIPvarGetObj(vars[i]));
    if (obj != 0)
      model.objective[{i}] = obj;
  }
  std::map<SCIP_EXPR *, Poly> memo;
  auto conss = SCIPgetOrigConss(scip);
  int nconss = SCIPgetNOrigConss(scip);
  if (nconss == 0)
    throw Refusal("no rows");
  for (int k = 0; k < nconss; ++k) {
    budget.take();
    Source row;
    auto cons = conss[k];
    if (!SCIPconsIsChecked(cons) || !SCIPconsIsEnforced(cons) ||
        SCIPconsIsLocal(cons) || SCIPconsIsModifiable(cons) ||
        SCIPconsIsDynamic(cons) || SCIPconsIsRemovable(cons))
      throw Refusal("unsupported constraint flags");
    std::string handler = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
    if (handler == "linear") {
      row.linear = true;
      row.sides = {endpoint(scip, SCIPgetLhsLinear(scip, cons)),
                   endpoint(scip, SCIPgetRhsLinear(scip, cons))};
      auto cols = SCIPgetVarsLinear(scip, cons);
      auto vals = SCIPgetValsLinear(scip, cons);
      int n = SCIPgetNVarsLinear(scip, cons);
      std::set<int> seen;
      for (int j = 0; j < n; ++j) {
        budget.take();
        auto it = original.index.find(cols[j]);
        if (it == original.index.end() || !seen.insert(it->second).second)
          throw Refusal("linear variable or repeated column");
        row.linearindices.push_back(it->second);
        row.linearvalues.push_back(vals[j]);
        row.polynomial[{it->second}] = exact(vals[j]);
      }
    } else if (handler == "nonlinear") {
      row.expression = SCIPgetExprNonlinear(cons);
      row.sides = {endpoint(scip, SCIPgetLhsNonlinear(cons)),
                   endpoint(scip, SCIPgetRhsNonlinear(cons))};
      row.polynomial = expand(scip, row.expression, original, budget, memo);
    } else
      throw Refusal("constraint handler");
    if (row.sides.lo.finite || row.sides.hi.finite)
      original.sources.push_back(std::move(row));
  }
}
void recognize(Original &original, Budget &budget) {
  auto &model = original.model;
  std::map<int, std::set<int>> candidates;
  std::vector<std::pair<std::vector<int>, int>> terms;
  for (auto &source : original.sources)
    for (auto &term : source.polynomial) {
      std::vector<int> aa;
      int token = 0;
      for (int a : term.first)
        if (a < 0) {
          if (token)
            throw Refusal("multiple trig atoms");
          token = a;
        } else
          aa.push_back(a);
      if (token) {
        if (aa.size() != 2 || aa[0] == aa[1])
          throw Refusal("trig product");
        auto &trig = original.trig[-token - 1];
        std::set<int> aset;
        for (auto &a : trig.angles)
          aset.insert(a.first);
        for (int a : aa) {
          if (!candidates.count(a))
            candidates[a] = aset;
          else {
            std::set<int> intersection;
            std::set_intersection(
                candidates[a].begin(), candidates[a].end(), aset.begin(),
                aset.end(), std::inserter(intersection, intersection.end()));
            candidates[a] = intersection;
          }
        }
        terms.emplace_back(aa, token);
      }
    }
  model.polar = !terms.empty();
  std::map<int, int> coordinate;
  if (model.polar) {
    bool changed = true;
    while (changed) {
      changed = false;
      budget.take(terms.size());
      for (auto &term : terms) {
        int a = term.first[0], b = term.first[1];
        if (candidates[a].size() == 1 && candidates[b].size() > 1)
          changed |= candidates[b].erase(*candidates[a].begin()) > 0;
        if (candidates[b].size() == 1 && candidates[a].size() > 1)
          changed |= candidates[a].erase(*candidates[b].begin()) > 0;
      }
    }
    for (auto &entry : candidates) {
      if (entry.second.size() != 1)
        throw Refusal("ambiguous angle map");
      int a = entry.first, angle = *entry.second.begin();
      if (model.angles.count(angle) || candidates.count(angle))
        throw Refusal("noninjective angle map");
      coordinate[a] = model.buses.size();
      model.buses.emplace_back(a, -1);
      model.voltage.insert(a);
      model.angles.insert(angle);
      model.beta[a] = angle;
    }
  } else {
    std::set<int> cross;
    for (auto &row : original.sources)
      for (auto &term : row.polynomial)
        if (term.first.size() == 2 && term.first[0] != term.first[1])
          for (int a : term.first)
            cross.insert(a);
    std::set<IJ> pairs;
    for (auto &row : original.sources) {
      std::vector<std::pair<int, R>> squares;
      bool valid = true;
      for (auto &term : row.polynomial)
        if (!term.first.empty()) {
          if (term.first.size() != 2 || term.first[0] != term.first[1] ||
              !cross.count(term.first[0])) {
            valid = false;
            break;
          }
          squares.emplace_back(term.first[0], term.second);
        }
      if (valid && squares.size() == 2 &&
          squares[0].second == squares[1].second && squares[0].second > 0)
        pairs.insert(ij(squares[0].first, squares[1].first));
    }
    for (auto pair : pairs) {
      int n = model.buses.size();
      if (coordinate.count(pair.first) || coordinate.count(pair.second))
        throw Refusal("overlapping norm pairs");
      coordinate[pair.first] = 2 * n;
      coordinate[pair.second] = 2 * n + 1;
      model.buses.push_back(pair);
      model.voltage.insert(pair.first);
      model.voltage.insert(pair.second);
    }
    for (int a : cross)
      if (!coordinate.count(a))
        throw Refusal("quadratic coverage");
  }
  if (model.buses.empty())
    throw Refusal("no buses");
  std::vector<Bound> normlo(model.buses.size()), normhi(model.buses.size());
  for (auto &b : normlo) {
    b.finite = true;
    b.value = 0;
  }
  original.normsource.resize(model.buses.size());
  std::set<int> singles;
  for (std::size_t k = 0; k < original.sources.size(); ++k) {
    auto &raw = original.sources[k];
    Poly p = raw.polynomial;
    R constant = p[{}];
    p.erase(std::vector<int>{});
    if (p.size() != 1)
      continue;
    auto &term = *p.begin();
    if (term.first.size() != 1 || term.first[0] < 0)
      continue;
    int a = term.first[0];
    R coef = term.second;
    if (coef == 0)
      continue;
    Interval sides = raw.sides;
    Bound lo = sides.lo, hi = sides.hi;
    if (lo.finite)
      lo.value = (lo.value - constant) / coef;
    if (hi.finite)
      hi.value = (hi.value - constant) / coef;
    if (coef < 0)
      std::swap(lo, hi);
    auto &box = model.bounds[a];
    if (lo.finite && (!box.lo.finite || lo.value > box.lo.value))
      box.lo = lo;
    if (hi.finite && (!box.hi.finite || hi.value < box.hi.value))
      box.hi = hi;
    singles.insert(k);
    if (model.polar && model.voltage.count(a))
      original.normsource[coordinate[a]].push_back(k);
  }
  if (model.polar)
    for (auto &item : coordinate) {
      auto &box = model.bounds[item.first];
      if (!box.lo.finite || !box.hi.finite || box.lo.value > box.hi.value)
        throw Refusal("finite magnitude ends");
      R l = box.lo.value, h = box.hi.value;
      normlo[item.second].value =
          l <= 0 && h >= 0 ? R(0) : std::min(R(l * l), R(h * h));
      normhi[item.second] = {true, std::max(R(l * l), R(h * h))};
    }
  bool edge = false;
  for (std::size_t rid = 0; rid < original.sources.size(); ++rid) {
    if (singles.count(rid))
      continue;
    auto &source = original.sources[rid];
    Matrix matrix;
    Poly network;
    bool purelinear = true;
    auto put = [&](int i, int j, const R &v) {
      matrix[ij(i, j)] += v / (i == j ? 1 : 2);
    };
    for (auto &term : source.polynomial) {
      auto &key = term.first;
      R value = term.second;
      int token = 0;
      std::vector<int> aa;
      for (int a : key)
        if (a < 0)
          token = a;
        else
          aa.push_back(a);
      bool hasvoltage = false, hasangle = false;
      for (int a : aa) {
        hasvoltage |= model.voltage.count(a) > 0;
        hasangle |= model.angles.count(a) > 0;
      }
      if (token) {
        auto &trig = original.trig[-token - 1];
        int a = aa[0], b = aa[1], i = coordinate[a], j = coordinate[b];
        if (!trig.angles.count(model.beta[a]) ||
            !trig.angles.count(model.beta[b]))
          throw Refusal("inconsistent angle map");
        if (!trig.sine) {
          put(2 * i, 2 * j, value);
          put(2 * i + 1, 2 * j + 1, value);
        } else {
          int sign = trig.angles.at(model.beta[a]);
          put(2 * i + 1, 2 * j, sign * value);
          put(2 * i, 2 * j + 1, -sign * value);
        }
        purelinear = false;
      } else if (hasvoltage) {
        if (key.size() == 1) {
          network[key] = value;
          continue;
        }
        if (key.size() != 2 || !model.voltage.count(key[0]) ||
            !model.voltage.count(key[1]))
          throw Refusal("voltage degree");
        if (model.polar) {
          if (key[0] != key[1])
            throw Refusal("unrecognized polar term");
          int i = coordinate[key[0]];
          put(2 * i, 2 * i, value);
          put(2 * i + 1, 2 * i + 1, value);
        } else
          put(coordinate[key[0]], coordinate[key[1]], value);
        purelinear = false;
      } else {
        if (key.size() > 2 || (key.size() == 2 && key[0] != key[1]))
          throw Refusal("network separability");
        network[key] = value;
        if (!key.empty() && !hasangle)
          purelinear = false;
      }
    }
    if (purelinear)
      continue;
    for (auto it = matrix.begin(); it != matrix.end();)
      if (it->second == 0)
        it = matrix.erase(it);
      else
        ++it;
    bool norm = network.empty() || (network.size() == 1 && network.count({}));
    if (!model.polar && norm && matrix.size() == 2) {
      auto a = matrix.begin(), b = std::next(a);
      if (a->first.first == a->first.second &&
          b->first.first == b->first.second &&
          a->first.first / 2 == b->first.first / 2 && a->second == b->second &&
          a->second > 0) {
        int i = a->first.first / 2;
        R coef = a->second, c = network[{}];
        if (source.sides.lo.finite) {
          R v = (source.sides.lo.value - c) / coef;
          if (v > normlo[i].value)
            normlo[i].value = v;
        }
        if (source.sides.hi.finite) {
          R v = (source.sides.hi.value - c) / coef;
          if (!normhi[i].finite || v < normhi[i].value)
            normhi[i] = {true, v};
        }
        original.normsource[i].push_back(rid);
        continue;
      }
    }
    for (auto &term : network)
      for (int a : term.first)
        if (model.voltage.count(a) || model.angles.count(a))
          throw Refusal("mixed or voltage-linear row");
    if (!model.polar) {
      auto get = [&](int i, int j) {
        auto it = matrix.find(ij(i, j));
        return it == matrix.end() ? R(0) : it->second;
      };
      for (auto &term : matrix) {
        int i = term.first.first / 2, j = term.first.second / 2;
        if (get(2 * i, 2 * j) != get(2 * i + 1, 2 * j + 1) ||
            get(2 * i, 2 * j + 1) != -get(2 * i + 1, 2 * j))
          throw Refusal("Hermitian identity");
      }
    }
    for (auto &term : matrix)
      if (term.first.first / 2 != term.first.second / 2)
        edge = true;
    R constant = network[{}];
    network.erase(std::vector<int>{});
    bool equality = source.sides.lo.finite && source.sides.hi.finite &&
                    source.sides.lo.value == source.sides.hi.value;
    auto append = [&](int sign, const R &side, bool eq) {
      Row row;
      row.source = rid;
      row.sign = sign;
      row.equality = eq;
      row.side = sign * (side - constant);
      for (auto &term : network) {
        if (term.first.size() == 2 && (eq || sign * term.second < 0))
          throw Refusal("network curvature");
        row.network[term.first] = sign * term.second;
      }
      for (auto &term : matrix)
        row.matrix[term.first] = sign * term.second;
      model.rows.push_back(std::move(row));
    };
    if (equality)
      append(1, source.sides.hi.value, true);
    else {
      if (source.sides.hi.finite)
        append(1, source.sides.hi.value, false);
      if (source.sides.lo.finite)
        append(-1, source.sides.lo.value, false);
    }
  }
  if (!edge)
    throw Refusal("no two-bus term");
  for (std::size_t i = 0; i < normlo.size(); ++i) {
    if (!normhi[i].finite || normhi[i].value < normlo[i].value ||
        normlo[i].value < 0)
      throw Refusal("norm interval");
    model.norms.emplace_back(normlo[i].value, normhi[i].value);
  }
  for (auto &term : model.objective)
    for (int a : term.first)
      if (model.voltage.count(a) || model.angles.count(a))
        throw Refusal("network objective");
  chordalize(model, budget);
}
struct Affine {
  double a = 0, b = 0;
};
inline double up(double x) {
  if (!std::isfinite(x) || x < 0)
    throw Refusal("acceptance arithmetic");
  return x == 0 ? 0
                : std::nextafter(x, std::numeric_limits<double>::infinity());
}
inline double positiveProduct(double a, double b) {
  if (!a || !b)
    return 0;
  double v = a * b;
  if (!std::isfinite(v))
    throw Refusal("acceptance overflow");
  return std::nextafter(v, std::numeric_limits<double>::infinity());
}
inline Affine plus(Affine x, Affine y) {
  return {up(x.a + y.a), up(x.b + y.b)};
}
inline Affine scale(Affine x, double y) {
  return {positiveProduct(x.a, y), positiveProduct(x.b, y)};
}
inline Affine product(Affine x, Affine y) {
  if (x.a && y.a)
    throw Refusal("acceptance bootstrap degree");
  return {up(positiveProduct(x.a, y.b) + positiveProduct(y.a, x.b)),
          positiveProduct(x.b, y.b)};
}
inline double upper(const R &r) {
  double out = r.convert_to<double>();
  if (!std::isfinite(out) || out < 0)
    throw Refusal("acceptance endpoint");
  return std::nextafter(out, std::numeric_limits<double>::infinity());
}
struct Major {
  Affine value, error, terms;
};
inline Affine rounding(Affine x) {
  return plus(
      scale(x, std::nextafter(std::ldexp(1., -53) / (1 - std::ldexp(1., -53)),
                              1.)),
      {0, std::numeric_limits<double>::denorm_min()});
}
inline Major addMajor(Major x, Major y) {
  Major z;
  z.value = plus(x.value, y.value);
  z.error = plus(plus(x.error, y.error), rounding(z.value));
  z.value = plus(z.value, rounding(z.value));
  z.terms = plus(x.terms, y.terms);
  z.terms = plus(z.terms, rounding(z.terms));
  return z;
}
inline Major multiplyMajor(Major x, Major y) {
  Major z;
  z.value = product(x.value, y.value);
  z.error = plus(plus(product(x.error, y.value), product(x.value, y.error)),
                 rounding(z.value));
  z.terms = plus(product(x.terms, y.value), product(x.value, y.terms));
  z.terms = plus(z.terms, rounding(z.terms));
  z.value = plus(z.value, rounding(z.value));
  return z;
}
// Scalar double sin/cos have a 1-ULP entry in the x86_64 libm-test-ulps
// tables for release/2.34/master and release/2.39/master. Four times that
// observed figure is the coordinator's premise, not an accuracy proof.
inline int trigUlpLimit(const std::string &version) {
  return version == "2.34" || version == "2.39" ? 4 : 0;
}
inline bool trigPremise() {
#if defined(__GLIBC__) && defined(__x86_64__)
  return trigUlpLimit(gnu_get_libc_version()) != 0 &&
         std::fegetround() == FE_TONEAREST;
#else
  return false;
#endif
}
Major majorantExpr(SCIP *scip, SCIP_EXPR *root, const Original &original,
                   const std::vector<Interval> &bounds, int unknown,
                   Budget &budget) {
  std::map<SCIP_EXPR *, Major> memo;
  std::vector<std::pair<SCIP_EXPR *, bool>> stack{{root, false}};
  while (!stack.empty()) {
    auto item = stack.back();
    stack.pop_back();
    auto expr = item.first;
    if (memo.count(expr))
      continue;
    budget.take();
    int nc = SCIPexprGetNChildren(expr);
    auto ch = SCIPexprGetChildren(expr);
    if (!item.second && nc) {
      budget.take(nc);
      stack.emplace_back(expr, true);
      for (int i = 0; i < nc; ++i)
        stack.emplace_back(ch[i], false);
      continue;
    }
    Major value;
    std::string type = kind(expr);
    if (SCIPisExprVar(scip, expr)) {
      int a = original.index.at(SCIPgetVarExprVar(expr));
      Affine m;
      if (a == unknown)
        m.a = 1;
      else {
        auto &b = bounds[a];
        if (!b.lo.finite || !b.hi.finite)
          throw Refusal("acceptance domain");
        m.b = upper(std::max(absr(b.lo.value), absr(b.hi.value)));
      }
      value.value = m;
      value.terms = m;
    } else if (SCIPisExprValue(scip, expr))
      value.value.b = std::abs(SCIPgetValueExprValue(expr));
    else if (SCIPisExprSum(scip, expr)) {
      value.value.b = std::abs(SCIPgetConstantExprSum(expr));
      auto coefs = SCIPgetCoefsExprSum(expr);
      for (int k = 0; k < nc; ++k) {
        Major coefficient;
        coefficient.value.b = std::abs(coefs[k]);
        value = addMajor(value, multiplyMajor(coefficient, memo.at(ch[k])));
      }
    } else if (SCIPisExprProduct(scip, expr)) {
      value.value.b = std::abs(SCIPgetCoefExprProduct(expr));
      for (int k = 0; k < nc; ++k)
        value = multiplyMajor(value, memo.at(ch[k]));
    } else if (SCIPisExprPower(scip, expr) &&
               SCIPgetExponentExprPow(expr) == 2.) {
      // SCIP evaluates squares through libm pow. A one-ULP premise on the
      // supported runtimes is enclosed by two outward rounding charges.
      if (!trigPremise())
        throw Refusal("native pow premise");
      value = multiplyMajor(memo.at(ch[0]), memo.at(ch[0]));
      value.error = plus(value.error, rounding(value.value));
    }
    else if (type == "sin" || type == "cos") {
      if (!trigPremise())
        throw Refusal("native libm premise");
      auto x = memo.at(ch[0]);
      double e = std::ldexp(4., -52);
      value.value.b = up(1 + e);
      value.error = plus(x.error, {0, e});
      value.terms = scale(x.terms, value.value.b);
      value.terms = plus(value.terms, rounding(value.terms));
    } else
      throw Refusal("acceptance expression");
    memo[expr] = value;
  }
  auto result = memo.at(root);
  result.terms = scale(result.terms, 2.);
  double size = 1;
  for (auto &b : bounds)
    if (b.lo.finite && b.hi.finite)
      size = up(size + upper(std::max(absr(b.lo.value), absr(b.hi.value))));
  double tiny = up(8000000. * std::numeric_limits<double>::denorm_min());
  result.terms =
      plus(result.terms, scale({unknown >= 0 ? 1. : 0., size}, tiny));
  result.error = plus(result.error, {0, tiny});
  return result;
}
Major majorantSource(SCIP *scip, const Source &source, const Original &original,
                     const std::vector<Interval> &bounds, int unknown,
                     Budget &budget) {
  if (!source.linear)
    return majorantExpr(scip, source.expression, original, bounds, unknown,
                        budget);
  Major sum;
  for (std::size_t k = 0; k < source.linearindices.size(); ++k) {
    int a = source.linearindices[k];
    Affine m;
    if (a == unknown)
      m.a = 1;
    else {
      if (!bounds[a].lo.finite || !bounds[a].hi.finite)
        throw Refusal("linear acceptance domain");
      m.b = upper(std::max(absr(bounds[a].lo.value), absr(bounds[a].hi.value)));
    }
    Major var;
    var.value = m;
    var.terms = m;
    Major coef;
    coef.value.b = std::abs(source.linearvalues[k]);
    sum = addMajor(sum, multiplyMajor(var, coef));
    budget.take();
  }
  sum.terms = scale(sum.terms, 2.);
  return sum;
}
Affine allowance(SCIP *scip, const Source &source, const Original &original,
                 const std::vector<Interval> &bounds, int unknown,
                 Budget &budget) {
  auto m = majorantSource(scip, source, original, bounds, unknown, budget);
  // Includes absolute and relative tests, SCIPisGT comparison slack and the
  // term-magnitude mode, with outward arithmetic. Unsupported handlers refused.
  double tau = up(SCIPfeastol(scip) + SCIPepsilon(scip) + std::ldexp(1., -40));
  if (!(tau > 0 && tau < .01))
    throw Refusal("native tolerance");
  R nativeSide = 0;
  if (source.sides.lo.finite)
    nativeSide = std::max(nativeSide, absr(source.sides.lo.value));
  if (source.sides.hi.finite)
    nativeSide = std::max(nativeSide, absr(source.sides.hi.value));
  double rho = up(tau / (1 - tau));
  Affine threshold = {0, up(rho * std::max(1., upper(nativeSide)))};
  threshold = plus(threshold, scale(m.terms, rho));
  threshold = plus(threshold, m.error);
  threshold = plus(threshold, rounding(threshold));
  return threshold;
}
bool literalNorm(SCIP *scip, SCIP_EXPR *root, const Original &original, IJ pair,
                 Budget &budget) {
  std::map<SCIP_EXPR *, bool> memo;
  std::vector<std::pair<SCIP_EXPR *, bool>> pending{{root, false}};
  while (!pending.empty()) {
    auto item = pending.back();
    pending.pop_back();
    auto expr = item.first;
    if (memo.count(expr))
      continue;
    budget.take();
    int nc = SCIPexprGetNChildren(expr);
    auto ch = SCIPexprGetChildren(expr);
    if (nc && !item.second) {
      budget.take(nc);
      pending.emplace_back(expr, true);
      for (int k = 0; k < nc; ++k)
        pending.emplace_back(ch[k], false);
      continue;
    }
    bool valid = SCIPisExprValue(scip, expr);
    if (SCIPisExprPower(scip, expr) && SCIPgetExponentExprPow(expr) == 2. &&
        SCIPisExprVar(scip, ch[0])) {
      int a = original.index.at(SCIPgetVarExprVar(ch[0]));
      valid = a == pair.first || a == pair.second;
    } else if (SCIPisExprSum(scip, expr)) {
      valid = true;
      auto c = SCIPgetCoefsExprSum(expr);
      for (int k = 0; k < nc; ++k)
        valid &= memo.at(ch[k]) && (c[k] >= 0 || SCIPisExprValue(scip, ch[k]));
    } else if (SCIPisExprProduct(scip, expr) &&
               SCIPgetCoefExprProduct(expr) > 0) {
      std::vector<SCIP_EXPR *> nonconstant;
      R coefficient = exact(SCIPgetCoefExprProduct(expr));
      bool exactconstants = true;
      for (int k = 0; k < nc; ++k) {
        if (SCIPisExprValue(scip, ch[k])) {
          double c = SCIPgetValueExprValue(ch[k]);
          if (c < 0) {
            exactconstants = false;
            break;
          }
          coefficient *= exact(c);
          double rounded = coefficient.convert_to<double>();
          // A rounded coefficient-only product could lose the norm's leading
          // term before the variable is read (in particular by underflow).
          exactconstants &=
              std::isfinite(rounded) && exact(rounded) == coefficient;
        } else
          nonconstant.push_back(ch[k]);
      }
      if (exactconstants) {
        if (nonconstant.size() == 1)
          valid = memo.at(nonconstant[0]);
        else if (nonconstant.size() == 2 &&
                 SCIPisExprVar(scip, nonconstant[0]) &&
                 SCIPisExprVar(scip, nonconstant[1]) &&
                 SCIPgetVarExprVar(nonconstant[0]) ==
                     SCIPgetVarExprVar(nonconstant[1])) {
          int a = original.index.at(SCIPgetVarExprVar(nonconstant[0]));
          valid = a == pair.first || a == pair.second;
        } else
          valid = nonconstant.empty();
      }
    }
    memo[expr] = valid;
  }
  return memo.at(root);
}

struct Domain {
  std::vector<Interval> bounds;
  std::vector<std::pair<R, R>> norms;
  std::vector<R> errors;
  int epigraph = -1;
  R objectivecap = 0;
};
Domain acceptance(SCIP *scip, const Original &original, Budget &budget) {
  if (std::fegetround() != FE_TONEAREST)
    throw Refusal("native rounding premise");
  auto &model = original.model;
  Domain domain;
  domain.bounds = original.declared;
  double tau = up(SCIPfeastol(scip) + SCIPepsilon(scip) + std::ldexp(1., -40));
  for (auto &b : domain.bounds) {
    if (b.lo.finite)
      b.lo.value -=
          exact(tau) * std::max(R(1), absr(b.lo.value)) / (1 - exact(tau));
    if (b.hi.finite)
      b.hi.value +=
          exact(tau) * std::max(R(1), absr(b.hi.value)) / (1 - exact(tau));
  }
  for (std::size_t rid = 0; rid < original.sources.size(); ++rid) {
    auto &raw = original.sources[rid];
    Poly p = raw.polynomial;
    R c = p[{}];
    p.erase(std::vector<int>{});
    if (p.size() != 1 || p.begin()->first.size() != 1 ||
        p.begin()->first[0] < 0)
      continue;
    int a = p.begin()->first[0];
    R coef = p.begin()->second;
    if (coef == 0)
      continue;
    R maxside = 0;
    if (raw.sides.lo.finite)
      maxside = std::max(maxside, absr(raw.sides.lo.value - c));
    if (raw.sides.hi.finite)
      maxside = std::max(maxside, absr(raw.sides.hi.value - c));
    auto e = allowance(scip, raw, original, domain.bounds, a, budget);
    R slope = exact(e.a), base = exact(e.b);
    if (slope >= absr(coef))
      throw Refusal("singleton coercivity");
    R err = slope * (maxside + base) / (absr(coef) - slope) + base;
    Bound lo = raw.sides.lo, hi = raw.sides.hi;
    if (lo.finite)
      lo.value = (lo.value - c - err) / coef;
    if (hi.finite)
      hi.value = (hi.value - c + err) / coef;
    if (coef < 0)
      std::swap(lo, hi);
    auto &b = domain.bounds[a];
    if (lo.finite && (!b.lo.finite || lo.value > b.lo.value))
      b.lo = lo;
    if (hi.finite && (!b.hi.finite || hi.value < b.hi.value))
      b.hi = hi;
  }
  if (model.polar) {
    for (auto pair : model.buses) {
      auto &b = domain.bounds[pair.first];
      if (!b.lo.finite || !b.hi.finite)
        throw Refusal("magnitude acceptance ends");
      R l = b.lo.value, h = b.hi.value;
      domain.norms.emplace_back(l <= 0 && h >= 0 ? R(0)
                                                 : std::min(R(l * l), R(h * h)),
                                std::max(R(l * l), R(h * h)));
    }
  } else {
    double unit = std::ldexp(1., -53);
    R gamma = exact(
        up(8000000. * unit / (1 - 8000000. * unit) + 4 * tau / (1 - tau)));
    for (std::size_t i = 0; i < model.norms.size(); ++i) {
      auto pair = model.buses[i];
      R h = model.norms[i].second;
      R error = 0;
      bool found = false;
      for (int rid : original.normsource[i]) {
        auto &raw = original.sources[rid];
        if (!raw.sides.hi.finite)
          continue;
        if (raw.linear ||
            !literalNorm(scip, raw.expression, original, pair, budget))
          throw Refusal("nonliteral norm bootstrap");
        auto zero = domain.bounds;
        zero[pair.first] = {{true, 0}, {true, 0}};
        zero[pair.second] = {{true, 0}, {true, 0}};
        auto m = allowance(scip, raw, original, zero, -1, budget);
        R coef = 0;
        for (auto &t : raw.polynomial)
          if (t.first.size() == 2) {
            coef = t.second;
            break;
          }
        if (coef <= 0)
          throw Refusal("norm coefficient");
        error = std::max(error, R(exact(m.b) / coef));
        found = true;
      }
      if (!found)
        throw Refusal("norm acceptance premise");
      R hp = (h + error) / (1 - gamma);
      double root = std::sqrt(hp.convert_to<double>());
      R q = exact(root);
      while (q * q < hp) {
        root = std::nextafter(root, std::numeric_limits<double>::infinity());
        q = exact(root);
      }
      for (int a : {pair.first, pair.second}) {
        auto &b = domain.bounds[a];
        if (!b.lo.finite || b.lo.value < -q)
          b.lo = {true, -q};
        if (!b.hi.finite || b.hi.value > q)
          b.hi = {true, q};
      }
      R lp = model.norms[i].first;
      for (int rid : original.normsource[i]) {
        auto &raw = original.sources[rid];
        if (!raw.sides.lo.finite)
          continue;
        auto e = allowance(scip, raw, original, domain.bounds, -1, budget);
        R coef = 0;
        for (auto &t : raw.polynomial)
          if (t.first.size() == 2) {
            coef = t.second;
            break;
          }
        lp = std::min(lp, std::max(R(0), R(model.norms[i].first -
                                           exact(e.b) / absr(coef))));
      }
      domain.norms.emplace_back(lp, hp);
    }
  }
  // Paired angle-difference sides plus the reference provide finite absolute
  // angles. Each unknown coordinate is bounded by solving an affine inequality.
  using AngleKey = std::vector<std::pair<int, R>>;
  struct AngleBand {
    Interval sides;
    std::vector<int> sources;
  };
  std::map<AngleKey, AngleBand> angleBands;
  for (std::size_t rid = 0; rid < original.sources.size(); ++rid) {
    auto &raw = original.sources[rid];
    Poly p = raw.polynomial;
    R constant = p[{}];
    p.erase(Key{});
    clean(p);
    if (p.size() != 2)
      continue;
    bool angle = true;
    for (auto &t : p)
      angle &= t.first.size() == 1 && model.angles.count(t.first[0]);
    if (!angle)
      continue;
    R scale = p.begin()->second;
    if (scale == 0)
      continue;
    AngleKey key;
    for (auto &t : p)
      key.emplace_back(t.first[0], t.second / scale);
    Bound lo = raw.sides.lo, hi = raw.sides.hi;
    if (lo.finite)
      lo.value = (lo.value - constant) / scale;
    if (hi.finite)
      hi.value = (hi.value - constant) / scale;
    if (scale < 0)
      std::swap(lo, hi);
    auto &band = angleBands[key];
    if (lo.finite && (!band.sides.lo.finite || lo.value > band.sides.lo.value))
      band.sides.lo = lo;
    if (hi.finite && (!band.sides.hi.finite || hi.value < band.sides.hi.value))
      band.sides.hi = hi;
    band.sources.push_back(rid);
    budget.take();
  }
  bool progress = true;
  while (progress) {
    progress = false;
    for (auto &entry : angleBands) {
      auto &key = entry.first;
      auto &band = entry.second;
      if (!band.sides.lo.finite || !band.sides.hi.finite)
        continue;
      for (auto &term : key) {
        int a = term.first;
        auto &box = domain.bounds[a];
        if (box.lo.finite && box.hi.finite)
          continue;
        auto &other = key[key[0].first == a ? 1 : 0];
        auto &ob = domain.bounds[other.first];
        if (!ob.lo.finite || !ob.hi.finite)
          continue;
        R slope = 0, base = 0;
        for (int rid : band.sources) {
          auto &raw = original.sources[rid];
          auto e =
              allowance(scip, raw, original, domain.bounds, a, budget);
          R scale = absr(raw.polynomial.at(Key{a}) / term.second);
          slope = std::max(slope, R(exact(e.a) / scale));
          base = std::max(base, R(exact(e.b) / scale));
        }
        if (slope >= absr(term.second))
          throw Refusal("angle coercivity");
        R side = std::max(absr(band.sides.lo.value), absr(band.sides.hi.value));
        R mx = (side +
                absr(other.second) *
                    std::max(absr(ob.lo.value), absr(ob.hi.value)) +
                base) /
               (absr(term.second) - slope);
        box = {{true, -mx}, {true, mx}};
        progress = true;
      }
    }
  }
  for (auto &row : model.rows) {
    if (!row.equality || row.matrix.empty() || row.network.size() != 1)
      continue;
    auto &term = *row.network.begin();
    if (term.first.size() != 1)
      continue;
    int a = term.first[0];
    auto &b = domain.bounds[a];
    if (b.lo.finite && b.hi.finite)
      continue;
    R bound = absr(row.side);
    for (auto &item : row.matrix) {
      int i = item.first.first, j = item.first.second;
      bound += absr(item.second) * (i == j ? 1 : 2) *
               (domain.norms[i / 2].second + domain.norms[j / 2].second) / 2;
    }
    auto e = allowance(scip, original.sources[row.source], original,
                       domain.bounds, a, budget);
    R slope = exact(e.a), base = exact(e.b);
    if (slope >= absr(term.second))
      throw Refusal("flow coercivity");
    R mx = (bound + base) / (absr(term.second) - slope);
    b = {{true, -mx}, {true, mx}};
  }
  // Localize a single objective epigraph only for lower-bound delivery. Beyond
  // this sublevel the objective is already >= objectivecap. For f=0 the row's
  // multiplier is forced to zero and no upper bound on t is used.
  int epivar = -1;
  R objectivecoef = 0;
  int objectivecount = 0;
  for (auto &t : model.objective)
    if (!t.first.empty()) {
      ++objectivecount;
      if (t.first.size() == 1) {
        epivar = t.first[0];
        objectivecoef = t.second;
      }
    }
  if (objectivecount == 1 && epivar >= 0 && !domain.bounds[epivar].hi.finite &&
      objectivecoef > 0) {
    for (std::size_t k = 0; k < model.rows.size(); ++k) {
      auto &row = model.rows[k];
      auto it = row.network.find({epivar});
      if (row.equality || !row.matrix.empty() || it == row.network.end() ||
          it->second >= 0)
        continue;
      bool sole = true;
      for (std::size_t j = 0; j < model.rows.size(); ++j)
        if (j != k)
          for (auto &t : model.rows[j].network)
            if (std::find(t.first.begin(), t.first.end(), epivar) !=
                t.first.end())
              sole = false;
      if (!sole)
        continue;
      R other = absr(row.side) + 1;
      for (auto &term : row.network) {
        if (term.first == Key{epivar})
          continue;
        R v = absr(term.second);
        for (int a : term.first) {
          auto &b = domain.bounds[a];
          if (!b.lo.finite || !b.hi.finite)
            throw Refusal("epigraph domain");
          v *= std::max(absr(b.lo.value), absr(b.hi.value));
        }
        other += v;
      }
      R high = other / absr(it->second);
      auto e = allowance(scip, original.sources[row.source], original,
                         domain.bounds, epivar, budget);
      if (exact(e.a) >= absr(it->second))
        throw Refusal("epigraph coercivity");
      R low = -(other + exact(e.b)) / (absr(it->second) - exact(e.a));
      domain.bounds[epivar] = {{true, low}, {true, high}};
      domain.epigraph = k;
      auto c = model.objective.find({});
      domain.objectivecap = objectivecoef * high +
                            (c == model.objective.end() ? R(0) : c->second);
      break;
    }
  }
  for (auto &b : domain.bounds)
    if (!b.lo.finite || !b.hi.finite || b.lo.value > b.hi.value)
      throw Refusal("acceptance domain not bounded");
  for (auto &row : model.rows) {
    auto e = allowance(scip, original.sources[row.source], original,
                       domain.bounds, -1, budget);
    if (e.a)
      throw Refusal("unbounded allowance");
    domain.errors.push_back(exact(e.b));
  }
  return domain;
}
struct Mapper {
  Original *original;
  Budget *budget;
};
SCIP_DECL_EXPR_MAPEXPR(mapOriginal) {
  (void)sourcescip;
  (void)ownercreate;
  (void)ownercreatedata;
  *targetexpr = nullptr;
  auto map = static_cast<Mapper *>(mapexprdata);
  try {
    map->budget->take();
  } catch (const Refusal &) {
    return SCIP_INVALIDDATA;
  }
  if (SCIPisExprVar(targetscip, sourceexpr)) {
    auto it = map->original->index.find(SCIPgetVarExprVar(sourceexpr));
    if (it == map->original->index.end())
      return SCIP_INVALIDDATA;
    return SCIPcreateExprVaridx(targetscip, targetexpr, it->second, nullptr,
                                nullptr);
  }
  return SCIP_OKAY;
}
struct Proposal {
  std::vector<R> lambda, diagonal;
  std::vector<double> point;
};
Proposal produce(SCIP *scip, Original &original, Budget &budget) {
  if (SCIPgetNNlpis(scip) == 0)
    throw Refusal("no NLPI");
  auto nlpi = SCIPgetNlpis(scip)[0];
  SCIP_NLPIPROBLEM *problem = nullptr;
  std::vector<SCIP_EXPR *> copies;
  struct Cleanup {
    SCIP *scip;
    SCIP_NLPI *nlpi;
    SCIP_NLPIPROBLEM *&problem;
    std::vector<SCIP_EXPR *> &copies;
    ~Cleanup() {
      if (problem)
        (void)SCIPfreeNlpiProblem(scip, nlpi, &problem);
      for (auto &e : copies)
        if (e)
          (void)SCIPreleaseExpr(scip, &e);
    }
  } cleanup{scip, nlpi, problem, copies};
  auto require = [](SCIP_RETCODE code) {
    if (code != SCIP_OKAY)
      throw Refusal("native NLPI proposal");
  };
  require(SCIPcreateNlpiProblem(scip, nlpi, &problem, "chordal-shor-original"));
  int nv = original.model.nvars;
  std::vector<double> lb(nv), ub(nv), x(nv, 0.);
  std::vector<const char *> names(nv);
  for (int i = 0; i < nv; ++i) {
    budget.take();
    auto &box = original.declared[i];
    lb[i] =
        box.lo.finite ? box.lo.value.convert_to<double>() : -SCIPinfinity(scip);
    ub[i] =
        box.hi.finite ? box.hi.value.convert_to<double>() : SCIPinfinity(scip);
    names[i] = SCIPvarGetName(original.variables[i]);
    if (box.lo.finite && box.hi.finite)
      x[i] = .5 * lb[i] + .5 * ub[i];
  }
  for (std::size_t i = 0; i < original.model.buses.size(); ++i) {
    auto pair = original.model.buses[i];
    if (original.model.polar) {
      auto b = original.model.bounds[pair.first];
      x[pair.first] = std::min(std::max(1., b.lo.value.convert_to<double>()),
                               b.hi.value.convert_to<double>());
    } else {
      x[pair.first] = std::sqrt(
          ((original.model.norms[i].first + original.model.norms[i].second) / 2)
              .convert_to<double>());
      x[pair.second] = 0.;
    }
  }
  require(SCIPaddNlpiVars(scip, nlpi, problem, nv, lb.data(), ub.data(),
                          names.data()));
  Mapper mapper{&original, &budget};
  for (auto &source : original.sources) {
    budget.take();
    SCIP_EXPR *expr = nullptr;
    if (source.expression)
      require(SCIPduplicateExpr(scip, source.expression, &expr, mapOriginal,
                                &mapper, nullptr, nullptr));
    copies.push_back(expr);
    double lhs = source.sides.lo.finite
                     ? source.sides.lo.value.convert_to<double>()
                     : -SCIPinfinity(scip);
    double rhs = source.sides.hi.finite
                     ? source.sides.hi.value.convert_to<double>()
                     : SCIPinfinity(scip);
    int size = source.linearindices.size();
    int *indices = size ? source.linearindices.data() : nullptr;
    double *values = size ? source.linearvalues.data() : nullptr;
    require(SCIPaddNlpiConstraints(scip, nlpi, problem, 1, &lhs, &rhs, &size,
                                   &indices, &values, &expr, nullptr));
  }
  std::vector<int> oi;
  std::vector<double> ov;
  double offset = 0;
  for (auto &term : original.model.objective) {
    if (term.first.empty())
      offset = term.second.convert_to<double>();
    else {
      if (term.first.size() != 1)
        throw Refusal("NLPI objective");
      oi.push_back(term.first[0]);
      ov.push_back(term.second.convert_to<double>());
    }
  }
  require(SCIPsetNlpiObjective(scip, nlpi, problem, oi.size(), oi.data(),
                               ov.data(), nullptr, offset));
  require(SCIPsetNlpiInitialGuess(scip, nlpi, problem, x.data(), nullptr,
                                  nullptr, nullptr));
  SCIP_NLPPARAM param{SCIP_REAL_MIN,
                      1e-10,
                      1e-10,
                      0.,
                      SCIP_REAL_MAX,
                      150,
                      0,
                      SCIP_NLPPARAM_FASTFAIL_OFF,
                      FALSE,
                      FALSE,
                      "chordalshor"};
  param.timelimit = budget.left() * .65;
  if (param.timelimit <= 0)
    throw Refusal("NLP deadline");
  require(SCIPsolveNlpiParam(scip, nlpi, problem, param));
  budget.take();
  double *primal = nullptr;
  double *dual = nullptr;
  double *lowdual = nullptr;
  double *highdual = nullptr;
  require(SCIPgetNlpiSolution(scip, nlpi, problem, &primal, &dual, &lowdual,
                              &highdual, nullptr));
  if (!dual)
    throw Refusal("missing NLP multipliers");
  Proposal proposal;
  for (auto &row : original.model.rows)
    proposal.lambda.push_back(row.sign * exact(dual[row.source]));
  for (std::size_t i = 0; i < original.model.norms.size(); ++i) {
    R total = 0;
    if (original.model.polar) {
      int a = original.model.buses[i].first;
      if (primal && std::isfinite(primal[a]) && primal[a] > 0 &&
          original.model.bounds[a].lo.value >= 0) {
        R v = exact(primal[a]);
        for (int rid : original.normsource[i]) {
          auto it = original.sources[rid].polynomial.find({a});
          if (it != original.sources[rid].polynomial.end())
            total += exact(dual[rid]) * it->second / (2 * v);
        }
        if (lowdual && highdual)
          total += (exact(highdual[a]) - exact(lowdual[a])) / (2 * v);
      }
    } else {
      int a = original.model.buses[i].first;
      for (int rid : original.normsource[i]) {
        auto it = original.sources[rid].polynomial.find({a, a});
        if (it != original.sources[rid].polynomial.end())
          total += exact(dual[rid]) * it->second;
      }
    }
    proposal.diagonal.push_back(-total);
  }
  if (primal) {
    bool finite = true;
    for (int i = 0; i < nv; ++i)
      finite &= std::isfinite(primal[i]);
    if (finite)
      proposal.point.assign(primal, primal + nv);
  }
  return proposal;
}
bool feasibleWitness(SCIP *scip, const Original &original,
                     const std::vector<double> &point) {
  if (SCIPgetBestSol(scip) != nullptr)
    return true;
  if (point.size() != original.variables.size())
    return false;
  SCIP_SOL *sol = nullptr;
  SCIP_Bool feasible = FALSE;
  if (SCIPcreateOrigSol(scip, &sol, nullptr) != SCIP_OKAY)
    return true; // fail closed
  bool valid = true;
  for (std::size_t i = 0; i < point.size(); ++i)
    if (SCIPsetSolVal(scip, sol, original.variables[i], point[i]) != SCIP_OKAY)
      valid = false;
  if (valid && SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE,
                            &feasible) != SCIP_OKAY)
    feasible = TRUE;
  (void)SCIPfreeSol(scip, &sol);
  return feasible;
}
struct Plugin {
  SCIP_Bool enabled = FALSE;
  std::unique_ptr<Original> original;
  std::unique_ptr<Proposal> proposal;
  SCIP_EVENTHDLR *incumbent = nullptr;
  int filterpos = -1, originalfreq = 0, attempts = 0;
  bool retry_pending = false;
  SCIP_Longint lastnode = -1;
  bool applicable = false, acted = false, printed = false, attempted = false;
  double seconds = 0, grant = 0, reportedseconds = 0;
  long work = 2000000;
  std::string refusal;
};
void marker(SCIP *scip, Plugin &data) {
  if (data.enabled && !data.printed) {
    SCIPinfoMessage(
        scip, nullptr,
        "[feature] name=chordalshor applicable=%d acted=%d seconds=%.9f\n",
        int(data.applicable), int(data.acted),
        std::max(0., data.seconds - data.reportedseconds));
    if (!data.refusal.empty())
      SCIPinfoMessage(scip, nullptr, "[chordalshor] refused: %s\n",
                      data.refusal.c_str());
    data.printed = true;
    data.reportedseconds = data.seconds;
  }
}
// Only admitted models retain this one-shot event. The ordinary schedule is
// unchanged until the first incumbent asks for the single later-node retry.
SCIP_RETCODE stopRetry(SCIP *scip, Plugin &data) {
  if (data.filterpos >= 0) {
    SCIP_CALL(SCIPdropEvent(scip, SCIP_EVENTTYPE_BESTSOLFOUND, data.incumbent,
                           nullptr, data.filterpos));
    data.filterpos = -1;
  }
  if (data.retry_pending) {
    if (!SCIPisParamFixed(scip, "relaxing/chordalshor/freq"))
      SCIP_CALL(SCIPsetIntParam(scip, "relaxing/chordalshor/freq",
                                data.originalfreq));
    data.retry_pending = false;
  }
  return SCIP_OKAY;
}
SCIP_DECL_EVENTEXEC(firstIncumbent) {
  auto data = reinterpret_cast<Plugin *>(SCIPeventhdlrGetData(eventhdlr));
  auto start = std::chrono::steady_clock::now();
  SCIP_CALL(stopRetry(scip, *data));
  if (data->attempts == 1 && data->original && data->proposal &&
      data->work > 0 && data->seconds < data->grant &&
      !SCIPisParamFixed(scip, "relaxing/chordalshor/freq")) {
    SCIP_CALL(SCIPsetIntParam(scip, "relaxing/chordalshor/freq", 1));
    data->retry_pending = true;
  } else {
    data->proposal.reset();
    data->original.reset();
  }
  data->seconds += std::chrono::duration<double>(
      std::chrono::steady_clock::now() - start).count();
  data->printed = false;
  return SCIP_OKAY;
}
SCIP_DECL_RELAXINIT(initChordal) {
  auto data = reinterpret_cast<Plugin *>(SCIPrelaxGetData(relax));
  if (!data->enabled)
    return SCIP_OKAY;
  data->original.reset(new Original);
  data->applicable = data->acted = data->printed = data->attempted = false;
  data->seconds = data->reportedseconds = 0;
  data->attempts = 0;
  data->lastnode = -1;
  data->retry_pending = false;
  data->proposal.reset();
  SCIP_CALL(SCIPgetIntParam(scip, "relaxing/chordalshor/freq",
                            &data->originalfreq));
  data->refusal.clear();
  data->work = 2000000;
  double limit = SCIPinfinity(scip);
  SCIP_CALL(SCIPgetRealParam(scip, "limits/time", &limit));
  data->grant =
      std::min(5., .1 * std::max(0., limit - SCIPgetSolvingTime(scip)));
  auto start = std::chrono::steady_clock::now();
  Budget budget(data->grant);
  try {
    if (exact(0.) != 0 || exact(-0.) != 0 ||
        exact(.1) + exact(.2) - exact(.3) != R(1) / (cpp_int(1) << 55) ||
        R(1) / 3 * 3 != 1)
      throw Refusal("exact arithmetic self-test");
    capture(scip, *data->original, budget);
    recognize(*data->original, budget);
    data->applicable = true;
    data->work = 2000000;
  } catch (const Refusal &e) {
    data->refusal = e.what();
  } catch (const std::exception &) {
    data->refusal = "capture failed";
  }
  if (!data->applicable)
    data->original.reset();
  data->seconds +=
      std::chrono::duration<double>(std::chrono::steady_clock::now() - start)
          .count();
  return SCIP_OKAY;
}
SCIP_DECL_RELAXEXEC(execChordal) {
  auto data = reinterpret_cast<Plugin *>(SCIPrelaxGetData(relax));
  *result = SCIP_DIDNOTRUN;
  if (!data->enabled || SCIPinProbing(scip) || data->attempts >= 2)
    return SCIP_OKAY;
  const auto node = SCIPgetNTotalNodes(scip);
  if (data->attempted) {
    if (!data->retry_pending || node == data->lastnode ||
        SCIPgetBestSol(scip) == nullptr)
      return SCIP_OKAY;
    SCIP_CALL(stopRetry(scip, *data));
  } else if (SCIPgetDepth(scip) != 0)
    return SCIP_OKAY;
  data->attempted = true;
  data->lastnode = node;
  ++data->attempts;
  data->printed = false;
  if (!data->applicable || !data->original) {
    marker(scip, *data);
    return SCIP_OKAY;
  }
  auto start = std::chrono::steady_clock::now();
  double limit = SCIPinfinity(scip);
  SCIP_CALL(SCIPgetRealParam(scip, "limits/time", &limit));
  Budget budget(std::min(data->grant - data->seconds,
                         .1 * std::max(0., limit - SCIPgetSolvingTime(scip))));
  budget.work = data->work;
  bool finitecutoff = !SCIPisInfinity(scip, std::abs(SCIPgetCutoffbound(scip)));
  bool retryable = false;
  try {
    budget.take(0);
    auto &original = *data->original;
    // Keep cheap acceptance refusals ahead of the NLP when a finite cutoff
    // already permits the objective check. Only the infinite-cutoff case
    // needs the producer first, so a feasible witness can avoid this work.
    std::unique_ptr<Domain> accepted;
    if (finitecutoff)
      accepted.reset(new Domain(acceptance(scip, original, budget)));
    // The untrusted original-domain proposal is reusable: only the independent
    // checker and the current cutoff decide whether a later attempt can act.
    if (!data->proposal)
      data->proposal.reset(new Proposal(produce(scip, original, budget)));
    auto &proposal = *data->proposal;
    bool witness = feasibleWitness(scip, original, proposal.point);
    if (!finitecutoff && witness) {
      data->refusal = "feasible NLP witness with infinite cutoff";
      retryable = true;
    } else {
      if (!accepted)
        accepted.reset(new Domain(acceptance(scip, original, budget)));
      auto &domain = *accepted;
      retryable = true;
      // Defensive: the feasibility proof never needs the objective epigraph.
      // Its zero multiplier also makes zeroing its allowance equivalent.
      auto flambda = proposal.lambda;
      auto ferrors = domain.errors;
      if (domain.epigraph >= 0) {
        flambda[domain.epigraph] = 0;
        ferrors[domain.epigraph] = 0;
      }
      if (!witness && SCIPisInfinity(scip, std::abs(SCIPgetObjlimit(scip)))) {
        try {
          auto cert = check(original.model, flambda, proposal.diagonal, budget,
                            true, domain.bounds, domain.norms, ferrors);
          if (cert.value > 0 && SCIPgetBestSol(scip) == nullptr &&
              !feasibleWitness(scip, original, proposal.point)) {
            SCIPinfoMessage(
                scip, nullptr,
                "[chordalshor] exact accepted-point infeasibility margin=%s\n",
                cert.value.str().c_str());
            *result = SCIP_CUTOFF;
            data->acted = true;
          } else if (cert.value > 0) {
            SCIPinfoMessage(scip, nullptr,
                            "[chordalshor] positive infeasibility proposal "
                            "conflicts with a feasible witness; vetoed\n");
          }
        } catch (const Refusal &e) {
          data->refusal = e.what();
        }
      }
      // With an infinite cutoff this work cannot cause a cutoff, so omit it.
      if (*result != SCIP_CUTOFF && finitecutoff) {
        auto cert = check(original.model, proposal.lambda, proposal.diagonal,
                          budget, false, domain.bounds, domain.norms, domain.errors);
        R value = cert.value;
        // Defensive cap: redundant on a nonempty accepted epigraph domain;
        // on an empty domain every objective lower bound is valid.
        if (domain.epigraph >= 0)
          value = std::min(value, domain.objectivecap);
        R internal = (value - original.sense * original.originaloffset) /
                         exact(SCIPgetTransObjscale(scip)) -
                     exact(SCIPgetTransObjoffset(scip));
        double bound = down(internal);
        double cutoff = SCIPgetCutoffbound(scip);
        SCIPinfoMessage(scip, nullptr,
                        "[chordalshor] finite attempt=%d bound=%.17g cutoff=%.17g\n",
                        data->attempts, bound, cutoff);
        if (!SCIPisInfinity(scip, std::abs(bound)) && bound >= cutoff) {
          // This is a GLOBAL original-domain proof. Mark the whole root
          // subtree; returning CUTOFF alone would cut only this later node.
          SCIP_CALL(SCIPcutoffNode(scip, SCIPgetRootNode(scip)));
          *result = SCIP_CUTOFF;
          data->acted = true;
        } else {
          data->refusal = "checked bound does not reach cutoff";
        }
      }
    }
  } catch (const Refusal &e) {
    data->refusal = e.what();
    retryable = false;
  } catch (const std::exception &) {
    data->refusal = "proposal/check exception";
    retryable = false;
  }
  double before = data->seconds;
  data->seconds = before + std::chrono::duration<double>(
      std::chrono::steady_clock::now() - start).count();
  data->work = budget.work;
  SCIPinfoMessage(scip, nullptr,
                  "[chordalshor] attempt=%d node=%" SCIP_LONGINT_FORMAT
                  " finitecutoff=%d workleft=%ld\n",
                  data->attempts, node, int(finitecutoff), data->work);
  bool keep = retryable && data->attempts == 1 && !finitecutoff && !data->acted &&
      data->proposal && data->work > 0 && data->seconds < data->grant &&
      !SCIPisParamFixed(scip, "relaxing/chordalshor/freq");
  if (keep) {
    if (SCIPgetBestSol(scip) != nullptr) {
      SCIP_CALL(SCIPsetIntParam(scip, "relaxing/chordalshor/freq", 1));
      data->retry_pending = true;
    } else {
      SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_BESTSOLFOUND, data->incumbent,
                               nullptr, &data->filterpos));
    }
  } else {
    data->proposal.reset();
    data->original.reset();
  }
  data->seconds = before + std::chrono::duration<double>(
      std::chrono::steady_clock::now() - start).count();
  marker(scip, *data);
  return SCIP_OKAY;
}
SCIP_DECL_RELAXEXITSOL(exitSolveChordal) {
  auto data = reinterpret_cast<Plugin *>(SCIPrelaxGetData(relax));
  if (data->original || data->proposal || data->filterpos >= 0 || data->retry_pending) {
    auto start = std::chrono::steady_clock::now();
    SCIP_CALL(stopRetry(scip, *data));
    data->proposal.reset();
    data->original.reset();
    data->seconds += std::chrono::duration<double>(
        std::chrono::steady_clock::now() - start).count();
    data->printed = false;
  }
  marker(scip, *data);
  return SCIP_OKAY;
}
SCIP_DECL_RELAXEXIT(exitChordal) {
  auto data = reinterpret_cast<Plugin *>(SCIPrelaxGetData(relax));
  SCIP_CALL(stopRetry(scip, *data));
  marker(scip, *data);
  data->proposal.reset();
  data->original.reset();
  return SCIP_OKAY;
}
SCIP_DECL_RELAXFREE(freeChordal) {
  (void)scip;
  delete reinterpret_cast<Plugin *>(SCIPrelaxGetData(relax));
  SCIPrelaxSetData(relax, nullptr);
  return SCIP_OKAY;
}
} // namespace
extern "C" SCIP_RETCODE SCIPincludeRelaxChordalShor(SCIP *scip) {
  SCIP_RELAX *relax = nullptr;
  auto data = new Plugin;
  SCIP_CALL(SCIPincludeRelaxBasic(
      scip, &relax, "chordalshor",
      "exact original-domain chordal Shor certificate", 0, 0, execChordal,
      reinterpret_cast<SCIP_RELAXDATA *>(data)));
  SCIP_CALL(SCIPincludeEventhdlrBasic(scip, &data->incumbent,
      "chordalshor-incumbent", "one bounded Shor retry after first incumbent",
      firstIncumbent, reinterpret_cast<SCIP_EVENTHDLRDATA *>(data)));
  SCIP_CALL(SCIPsetRelaxInit(scip, relax, initChordal));
  SCIP_CALL(SCIPsetRelaxExit(scip, relax, exitChordal));
  SCIP_CALL(SCIPsetRelaxExitsol(scip, relax, exitSolveChordal));
  SCIP_CALL(SCIPsetRelaxFree(scip, relax, freeChordal));
  SCIP_CALL(
      SCIPaddBoolParam(scip, "relaxing/chordalshor/enabled",
                       "enable the exact original-domain Shor certificate with one incumbent retry",
                       &data->enabled, FALSE, FALSE, nullptr, nullptr));
  return SCIP_OKAY;
}
