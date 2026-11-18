/* Independent certificates for integer convex quadratics. No GMP dependency. */
#ifndef SCIP_DUAL_GAP_CERTIFICATE_HPP
#define SCIP_DUAL_GAP_CERTIFICATE_HPP

#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <functional>
#include <limits>
#include <map>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace dualgap {
using Z = boost::multiprecision::cpp_int;
using Q = boost::multiprecision::cpp_rational;
using Key = std::vector<int>;
using Terms = std::map<Key, Q>;
struct Refuse : std::runtime_error {
   explicit Refuse(const char *s) : std::runtime_error(s) {}
};
inline unsigned bits(const Z &a) {
   Z b = a < 0 ? -a : a;
   return b == 0 ? 1 : boost::multiprecision::msb(b) + 1;
}
inline unsigned bits(const Q &a) { return std::max(bits(numerator(a)), bits(denominator(a))); }
inline Q absq(const Q &a) { return a < 0 ? -a : a; }
inline Z floorq(const Q &a) {
   Z quotient = numerator(a) / denominator(a);
   if (a < 0 && numerator(a) % denominator(a) != 0)
      --quotient;
   return quotient;
}
inline Z ceilq(const Q &a) { return -floorq(Q(-a)); }
inline Q dyadic(double v) {
   if (!std::isfinite(v))
      throw Refuse("nonfinite data");
   uint64_t raw;
   std::memcpy(&raw, &v, sizeof raw);
   int exponent = int((raw >> 52) & 2047);
   uint64_t mantissa = raw & ((uint64_t(1) << 52) - 1);
   if (exponent)
      mantissa |= uint64_t(1) << 52;
   int shift = exponent ? exponent - 1075 : -1074;
   Q q = mantissa;
   if (shift >= 0)
      q *= Z(1) << shift;
   else
      q /= Z(1) << (-shift);
   return raw >> 63 ? -q : q;
}
struct Work {
   uint64_t exact = 0, floating = 0, exactlimit = 8000000, floatlimit = 4000000, values = 0,
            valuelimit = 50000, visits = 0;
   std::function<bool()> stopped;
   void fp(uint64_t n = 1) {
      if (stopped && (floating / 128 != (floating + n) / 128) && stopped())
         throw Refuse("solve deadline");
      if (floating > floatlimit || n > floatlimit - floating)
         throw Refuse("interval work");
      floating += n;
   }
   void charge(const Q &a, const Q &b = Q(0)) {
      unsigned aa = bits(a), bb = bits(b);
      uint64_t s = 1 + (aa + 63) / 64 + (bb + 63) / 64, c = 64 + s * s;
      if (stopped && stopped())
         throw Refuse("solve deadline");
      if (std::max(aa, bb) > 4096 || exact > exactlimit || c > exactlimit - exact)
         throw Refuse("exact work or bits");
      exact += c;
   }
   Q op(char kind, const Q &a, const Q &b) {
      charge(a, b);
      Q r;
      switch (kind) {
      case '+':
         r = a + b;
         break;
      case '-':
         r = a - b;
         break;
      case '*':
         r = a * b;
         break;
      default:
         if (b == 0)
            throw Refuse("zero divisor");
         r = a / b;
      }
      if (bits(r) > 4096)
         throw Refuse("result bits");
      return r;
   }
   Q from(double v) {
      fp();
      Q q = dyadic(v);
      charge(q);
      return q;
   }
};
struct I {
   double lo, hi;
};
struct Arithmetic {
   Work &w;
   I checked(double a, double b) {
      w.fp(2);
      if (!std::isfinite(a) || !std::isfinite(b) || a > b)
         throw Refuse("nonfinite interval");
      return {a, b};
   }
   I enc(const Q &q) {
      w.charge(q);
      w.fp(3);
      double v = q.convert_to<double>();
      return checked(std::nextafter(v, -INFINITY), std::nextafter(v, INFINITY));
   }
   I add(I a, I b) {
      w.fp(4);
      return checked(std::nextafter(a.lo + b.lo, -INFINITY), std::nextafter(a.hi + b.hi, INFINITY));
   }
   I sub(I a, I b) {
      w.fp(2);
      return add(a, {-b.hi, -b.lo});
   }
   I mul(I a, I b) {
      w.fp(12);
      double v[4] = {a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi};
      for (double x : v)
         if (!std::isfinite(x))
            throw Refuse("nonfinite product");
      return checked(std::nextafter(*std::min_element(v, v + 4), -INFINITY),
                     std::nextafter(*std::max_element(v, v + 4), INFINITY));
   }
   I div(I a, I b) {
      w.fp(15);
      if (b.lo <= 0 && b.hi >= 0)
         throw Refuse("interval zero divisor");
      double v[4] = {a.lo / b.lo, a.lo / b.hi, a.hi / b.lo, a.hi / b.hi};
      for (double x : v)
         if (!std::isfinite(x))
            throw Refuse("nonfinite quotient");
      return checked(std::nextafter(*std::min_element(v, v + 4), -INFINITY),
                     std::nextafter(*std::max_element(v, v + 4), INFINITY));
   }
   I square(I a) {
      w.fp(9);
      double x = a.lo * a.lo, y = a.hi * a.hi;
      if (!std::isfinite(x) || !std::isfinite(y))
         throw Refuse("nonfinite square");
      return checked(a.lo <= 0 && a.hi >= 0 ? 0 : std::max(0., std::nextafter(std::min(x, y), -INFINITY)),
                     std::nextafter(std::max(x, y), INFINITY));
   }
};
struct Graph {
   char op;
   Q value;
   int index = -1;
   std::shared_ptr<Graph> a, b;
   unsigned depth = 1;
};
inline std::shared_ptr<Graph> node(char op, Q value = 0, int index = -1, std::shared_ptr<Graph> a = {},
                                   std::shared_ptr<Graph> b = {}) {
   unsigned depth = 1 + std::max(a ? a->depth : 0, b ? b->depth : 0);
   if (depth > 4096)
      throw Refuse("graph depth");
   return std::make_shared<Graph>(Graph{op, value, index, a, b, depth});
}
inline std::pair<double, double> grapherror(const std::shared_ptr<Graph> &g, const std::vector<Q> &magnitudes,
                                            Work &w) {
   Arithmetic iv{w};
   if (!g)
      return {0, 0};
   std::vector<std::pair<const Graph *, bool>> stack{{g.get(), false}};
   std::vector<std::pair<double, double>> values;
   auto add = [&](double x, double y) { return iv.add({x, x}, {y, y}).hi; };
   auto mul = [&](double x, double y) { return iv.mul({x, x}, {y, y}).hi; };
   while (!stack.empty()) {
      auto cur = stack.back();
      stack.pop_back();
      auto node = cur.first;
      w.fp();
      if (node->op == 'c') {
         values.push_back({iv.enc(absq(node->value)).hi, 0});
         continue;
      }
      if (node->op == 'v') {
         values.push_back({node->index < int(magnitudes.size()) ? iv.enc(magnitudes[node->index]).hi : 0, 0});
         continue;
      }
      if (!cur.second) {
         stack.push_back({node, true});
         stack.push_back({node->b.get(), false});
         stack.push_back({node->a.get(), false});
         continue;
      }
      auto b = values.back();
      values.pop_back();
      auto a = values.back();
      values.pop_back();
      double magnitude, error, rounding = std::ldexp(1., -51);
      if (node->op == '+') {
         magnitude = add(a.first, b.first);
         error = add(add(a.second, b.second), mul(rounding, add(magnitude, add(a.second, b.second))));
      } else {
         magnitude = mul(a.first, b.first);
         error = add(add(mul(a.first, b.second), mul(b.first, a.second)), mul(a.second, b.second));
         error = add(error, mul(rounding, mul(add(a.first, a.second), add(b.first, b.second))));
      }
      values.push_back({magnitude, add(error, std::numeric_limits<double>::denorm_min())});
   }
   return values.at(0);
}
struct Poly {
   Terms terms, absolute;
   unsigned operations = 0;
   std::shared_ptr<Graph> graph;
   Q carrierabsolute = 1;
   Q coefficient(const Key &k) const {
      auto i = terms.find(k);
      return i == terms.end() ? Q(0) : i->second;
   }
   Q evaluate(const std::vector<long long> &x, Work &w) const {
      Q value = 0;
      for (const auto &item : terms) {
         w.fp(item.first.size());
         bool zero = false;
         for (int j : item.first)
            zero |= x[j] == 0;
         if (zero)
            continue;
         Q t = item.second;
         for (int j : item.first)
            t = w.op('*', t, Q(x[j]));
         value = w.op('+', value, t);
      }
      return value;
   }
   Q error(const std::vector<Q> &magnitudes, Work &w) const {
      if (graph)
         return w.from(grapherror(graph, magnitudes, w).second);
      Q value = 0;
      for (const auto &item : absolute) {
         Q t = item.second;
         for (int j : item.first)
            t = w.op('*', t, magnitudes[j]);
         value = w.op('+', value, t);
      }
      Q mu = Q(operations + 2) / (Z(1) << 53);
      if (mu >= 1)
         throw Refuse("graph error");
      return w.op('*', w.op('/', mu, Q(1) - mu), value);
   }
};
inline Poly constant(Q v) {
   Poly p;
   p.terms[{}] = v;
   p.absolute[{}] = absq(v);
   p.graph = node('c', v);
   return p;
}
inline Poly variable(int j) {
   Poly p;
   p.terms[{j}] = 1;
   p.absolute[{j}] = 1;
   p.graph = node('v', 0, j);
   return p;
}
inline Poly sum(Poly a, const Poly &b, const Q &scale, Work &w) {
   a.graph = node('+', 0, -1, a.graph, node('*', 0, -1, node('c', scale), b.graph));
   for (const auto &t : b.terms)
      a.terms[t.first] = w.op('+', a.terms[t.first], w.op('*', scale, t.second));
   for (const auto &t : b.absolute)
      a.absolute[t.first] = w.op('+', a.absolute[t.first], w.op('*', absq(scale), t.second));
   a.operations += b.operations + 2;
   return a;
}
inline Poly product(const Poly &a, const Poly &b, Work &w) {
   Poly p;
   p.graph = node('*', 0, -1, a.graph, b.graph);
   for (int mode = 0; mode < 2; ++mode) {
      const auto &aa = mode ? a.absolute : a.terms;
      const auto &bb = mode ? b.absolute : b.terms;
      auto &dest = mode ? p.absolute : p.terms;
      for (const auto &x : aa)
         for (const auto &y : bb) {
            Key k = x.first;
            k.insert(k.end(), y.first.begin(), y.first.end());
            std::sort(k.begin(), k.end());
            if (k.size() > 2)
               throw Refuse("degree");
            dest[k] = w.op('+', dest[k], w.op('*', x.second, y.second));
         }
   }
   p.operations = a.operations + b.operations + 2;
   return p;
}
struct Row {
   Poly p;
   bool haslo = false, hashi = false, relative = false;
   Q lo = 0, hi = 0;
};
struct Source {
   Poly objective;
   std::vector<Row> rows;
   std::vector<Q> lower, upper;
   std::vector<bool> haslo, hashi;
   bool carrier = true;
};
struct Side {
   std::vector<Q> a;
   Q rhs;
   int kind, index;
}; // kind 0: row, 1: lower bound, 2: upper bound
struct Proposal {
   Q phi, constant;
   std::vector<Q> weights;
   std::vector<I> h, di;
   std::vector<std::vector<I>> mi;
};
struct Counters {
   uint64_t completed = 0, published = 0, incumbents = 0, fixingattempts = 0, fixings = 0, ambiguous = 0,
            lpattempts = 0, lpcertified = 0, lpfallback = 0, lpselected = 0;
   long long discoverynode = -1, submissionnode = -1, fixingnode = -1;
   bool applicable = false, ties = false;
};

class Engine {
 public:
   Source s;
   Work w;
   Counters counters;
   std::string reason;
   std::vector<std::pair<std::string, uint64_t>> stages;
   bool hasbound = false, haswinner = false, roundactive = false, finished = false, refresh = false;
   Q bound = 0, exactbound = 0, winnervalue = 0;
   std::vector<long long> winner;
   std::vector<std::vector<Q>> q, m;
   std::vector<Q> b, d, eta, Ylo, Yhi;
   Q c, objectiveerror, Etau, unconstrained;
   std::vector<long long> lo, hi, x;
   std::vector<Side> sides;
   Proposal certificate;
   explicit Engine(Source source) : s(std::move(source)) {}
   void factor() {
      auto a = q;
      int n = q.size();
      m.assign(n, std::vector<Q>(n));
      d.resize(n);
      for (int k = n - 1; k >= 0; --k) {
         w.charge(a[k][k]);
         if (a[k][k] <= 0)
            throw Refuse("nonpositive pivot");
         d[k] = a[k][k];
         m[k][k] = 1;
         for (int j = 0; j < k; ++j)
            m[k][j] = w.op('/', a[k][j], d[k]);
         for (int i = 0; i < k; ++i)
            for (int j = 0; j <= i; ++j)
               a[i][j] = a[j][i] = w.op('-', a[i][j], w.op('*', m[k][i], a[k][j]));
      }
   }
   std::vector<double> solvefloat(std::vector<double> rhs) {
      int n = q.size();
      for (int i = n - 1; i >= 0; --i)
         for (int j = i + 1; j < n; ++j) {
            w.fp(5);
            I v = certificate.mi[j][i];
            rhs[i] -= (v.lo / 2 + v.hi / 2) * rhs[j];
         }
      for (int i = 0; i < n; ++i) {
         w.fp(3);
         I v = certificate.di[i];
         rhs[i] /= (v.lo / 2 + v.hi / 2);
      }
      for (int i = 0; i < n; ++i)
         for (int j = 0; j < i; ++j) {
            w.fp(5);
            I v = certificate.mi[i][j];
            rhs[i] -= (v.lo / 2 + v.hi / 2) * rhs[j];
         }
      return rhs;
   }
   std::vector<double> qp() {
      int n = q.size();
      auto asdouble = [&](const Q &v) {
         w.charge(v);
         w.fp();
         return v.convert_to<double>();
      };
      std::vector<double> start(n);
      for (int j = 0; j < n; ++j) {
         w.fp();
         start[j] = -asdouble(b[j]) / 2;
      }
      auto h = solvefloat(start);
      std::vector<std::vector<double>> directions, normals;
      std::vector<double> diagonal, right;
      for (const auto &side : sides) {
         std::vector<double> a(n), half(n);
         // Box normals are constructed unit vectors, not converted rationals.
         if (side.kind == 0) {
            for (int j = 0; j < n; ++j)
               a[j] = asdouble(side.a[j]);
         } else
            a[side.index] = side.kind == 1 ? 1. : -1.;
         for (int j = 0; j < n; ++j) {
            w.fp();
            half[j] = a[j] / 2;
         }
         auto v = solvefloat(half);
         double dd = 0;
         for (int j = 0; j < n; ++j) {
            w.fp(2);
            dd += a[j] * v[j];
         }
         if (!std::isfinite(dd) || dd <= 0)
            throw Refuse("QP direction");
         normals.push_back(a);
         right.push_back(asdouble(side.rhs));
         directions.push_back(v);
         diagonal.push_back(dd);
      }
      std::vector<double> weights(sides.size());
      for (int sweep = 0; sweep < 512; ++sweep) {
         if (w.floating + sides.size() * (6 * n + 12) > w.floatlimit - 1000000)
            break;
         double largest = 0;
         for (size_t i = 0; i < sides.size(); ++i) {
            w.fp(6 * n + 12);
            double activity = 0;
            for (int j = 0; j < n; ++j)
               activity += normals[i][j] * h[j];
            double delta = std::max(0., weights[i] + (right[i] - activity) / diagonal[i]) - weights[i];
            if (!std::isfinite(delta))
               throw Refuse("QP nonfinite");
            weights[i] += delta;
            largest = std::max(largest, std::abs(delta));
            for (int j = 0; j < n; ++j)
               h[j] += delta * directions[i][j];
         }
         if (largest <= 1e-13)
            break;
      }
      return weights;
   }
   Proposal certify(const std::vector<double> &weights) {
      int n = q.size();
      Arithmetic iv{w};
      Proposal out;
      auto p = b;
      Q k = c;
      for (size_t i = 0; i < weights.size(); ++i) {
         Q weight = w.from(std::max(0., weights[i]));
         out.weights.push_back(weight);
         if (weight == 0)
            continue;
         if (sides[i].rhs != 0)
            k = w.op('+', k, w.op('*', weight, sides[i].rhs));
         for (int j = 0; j < n; ++j)
            if (sides[i].a[j] != 0)
               p[j] = w.op('-', p[j], w.op('*', weight, sides[i].a[j]));
      }
      out.mi = certificate.mi;
      out.di = certificate.di;
      std::vector<double> rhs(n);
      for (int i = 0; i < n; ++i) {
         w.fp(2);
         w.charge(p[i]);
         rhs[i] = -p[i].convert_to<double>() / 2;
      }
      auto approximate = solvefloat(rhs);
      std::vector<Q> t(n), qt(n), residual(n);
      for (int i = 0; i < n; ++i) {
         w.fp(5);
         if (!std::isfinite(approximate[i]) || std::abs(approximate[i]) > std::ldexp(1., 52))
            throw Refuse("center range");
         t[i] = w.from(std::ldexp(std::nearbyint(std::ldexp(approximate[i], 40)), -40));
      }
      for (int i = 0; i < n; ++i) {
         for (int j = 0; j < n; ++j)
            qt[i] = w.op('+', qt[i], w.op('*', q[i][j], t[j]));
         residual[i] = w.op('+', w.op('*', Q(2), qt[i]), p[i]);
      }
      Q value = k;
      for (int i = 0; i < n; ++i)
         value = w.op('+', value, w.op('*', t[i], w.op('+', qt[i], p[i])));
      std::vector<I> z(n), v(n);
      for (int i = n - 1; i >= 0; --i) {
         z[i] = iv.enc(residual[i]);
         for (int j = i + 1; j < n; ++j)
            z[i] = iv.sub(z[i], iv.mul(out.mi[j][i], z[j]));
      }
      I correction{0, 0};
      for (int i = 0; i < n; ++i)
         correction = iv.add(correction, iv.div(iv.square(z[i]), out.di[i]));
      correction = iv.div(correction, {4, 4});
      out.phi = w.op('-', value, w.from(correction.hi));
      out.constant = k;
      for (int i = 0; i < n; ++i) {
         v[i] = iv.div(z[i], out.di[i]);
         for (int j = 0; j < i; ++j)
            v[i] = iv.sub(v[i], iv.mul(out.mi[i][j], v[j]));
         out.h.push_back(iv.sub(iv.enc(t[i]), iv.div(v[i], {2, 2})));
      }
      return out;
   }
   Q allowance(const Row &row, const std::vector<Q> &magnitudes, const std::vector<Q> &rounded, Q tol,
               Q tau) {
      // An absolute check compares the binary64 difference of activity and
      // side with the tolerance. A difference d > 0 with fl(d) <= tol has
      // d <= tol / (1 - 2^-53) <= tol * (1 + 2^-52); underflow cannot matter
      // because tol exceeds the smallest normal number.
      Q error = row.p.error(magnitudes, w), shift = 0,
        native = w.op('*', tol, Q(1) + Q(1) / (Z(1) << 52));
      if (row.relative) {
         Q size = 1;
         if (row.haslo)
            size = std::max(size, absq(row.lo));
         if (row.hashi)
            size = std::max(size, absq(row.hi));
         Q gamma2 = (Q(2) / (Z(1) << 53)) / (Q(1) - Q(2) / (Z(1) << 53));
         Q t = tol / (Q(1) - gamma2);
         native = w.op('/', w.op('*', t, size), Q(1) - t);
      }
      for (auto &item : row.p.terms) {
         Q part = 0;
         const Key &key = item.first;
         if (key.size() == 1)
            part = tau;
         if (key.size() == 2)
            part =
                w.op('+', w.op('*', tau, w.op('+', rounded[key[0]], rounded[key[1]])), w.op('*', tau, tau));
         shift = w.op('+', shift, w.op('*', absq(item.second), part));
      }
      return w.op('+', native, w.op('+', error, shift));
   }
   void setup(Q tol, Q tau) {
      stages.push_back({"capture", w.exact});
      int n = s.lower.size();
      q.assign(n, std::vector<Q>(n));
      b.resize(n);
      c = s.objective.coefficient({});
      for (auto &item : s.objective.terms) {
         auto key = item.first;
         if (key.size() == 1)
            b[key[0]] = item.second;
         if (key.size() == 2) {
            int i = key[0], j = key[1];
            q[i][j] = q[j][i] = i == j ? item.second : w.op('/', item.second, Q(2));
         }
      }
      // Outward binary64 pivots reject definite failures before exact LDL.
      // An interval touching zero is inconclusive and uses the exact budget.
      {
         Arithmetic screen{w};
         std::vector<std::vector<I>> a(n, std::vector<I>(n));
         for (int i = 0; i < n; ++i)
            for (int j = 0; j <= i; ++j)
               a[i][j] = a[j][i] = screen.enc(q[i][j]);
         for (int k = n - 1; k >= 0; --k) {
            if (a[k][k].hi <= 0)
               throw Refuse("nonpositive interval pivot");
            if (a[k][k].lo <= 0)
               break;
            for (int i = 0; i < k; ++i)
               for (int j = 0; j <= i; ++j)
                  a[i][j] = a[j][i] = screen.sub(a[i][j], screen.div(screen.mul(a[k][i], a[k][j]), a[k][k]));
         }
      }
      factor();
      stages.push_back({"factor", w.exact});
      Arithmetic iv{w};
      certificate.mi.resize(n);
      for (int i = 0; i < n; ++i)
         for (int j = 0; j < i; ++j)
            certificate.mi[i].push_back(iv.enc(m[i][j]));
      for (auto &v : d)
         certificate.di.push_back(iv.enc(v));
      Ylo.resize(n);
      Yhi.resize(n);
      auto finite = s.hashi;
      Q gamma2 = (Q(2) / (Z(1) << 53)) / (Q(1) - Q(2) / (Z(1) << 53));
      Q bt = tol / (Q(1) - gamma2);
      Q boundtol = bt / (1 - bt);
      for (int j = 0; j < n; ++j) {
         if (!s.haslo[j])
            throw Refuse("finite lower bound");
         Q size = std::max(Q(1), absq(s.lower[j]));
         Ylo[j] = w.op('-', s.lower[j], w.op('*', boundtol, size));
         if (finite[j])
            Yhi[j] = w.op('+', s.upper[j], w.op('*', boundtol, std::max(Q(1), absq(s.upper[j]))));
      }
      for (const auto &row : s.rows) {
         if (!row.hashi)
            continue;
         bool affine = true;
         for (auto &t : row.p.absolute)
            affine &= t.first.size() < 2;
         if (!affine)
            continue;
         std::vector<Q> a(n);
         bool positive = true;
         Q ratio = 0, negative = 0;
         for (int j = 0; j < n; ++j) {
            a[j] = row.p.coefficient({j});
            if (a[j] <= 0) {
               positive = false;
               break;
            }
            auto it = row.p.absolute.find({j});
            Q ua = it == row.p.absolute.end() ? Q(0) : it->second;
            ratio = std::max(ratio, Q(ua / a[j]));
            negative = w.op('+', negative, w.op('*', a[j], std::max(Q(0), Q(-Ylo[j]))));
         }
         if (!positive)
            continue;
         Q gamma = Q(row.p.operations + 2) / (Z(1) << 53), gain = w.op('*', gamma, ratio);
         if (gain >= Q(1) / 2)
            continue;
         Q native = row.relative ? w.op('*', boundtol, std::max(Q(1), absq(row.hi)))
                                 : w.op('*', tol, Q(1) + Q(1) / (Z(1) << 52));
         Q rhs = w.op('+', w.op('-', row.hi, row.p.coefficient({})), native);
         auto it = row.p.absolute.find({});
         if (it != row.p.absolute.end())
            rhs = w.op('+', rhs, w.op('*', gamma, it->second));
         rhs = w.op('+', rhs, row.p.error(std::vector<Q>(n), w));
         rhs = w.op('/', w.op('+', rhs, w.op('*', w.op('*', Q(2), gain), negative)), Q(1) - gain);
         for (int j = 0; j < n; ++j) {
            Q cap = w.op('/', w.op('+', rhs, negative), a[j]);
            if (!finite[j] || cap < Yhi[j]) {
               finite[j] = true;
               Yhi[j] = cap;
            }
         }
      }
      lo.resize(n);
      hi.resize(n);
      std::vector<Q> magnitude(n), rounded(n);
      for (int j = 0; j < n; ++j) {
         if (!finite[j])
            throw Refuse("finite outer box");
         Arithmetic iv{w};
         Ylo[j] = w.from(iv.enc(Ylo[j]).lo);
         Yhi[j] = w.from(iv.enc(Yhi[j]).hi);
      }
      // SCIP's rounded y + feastol integrality test can include an extra ulp
      // at the value's magnitude. The finite outer box bounds that magnitude.
      Q ulp = 0;
      for (int j = 0; j < n; ++j) {
         double boxsize = std::max(std::abs(Ylo[j].convert_to<double>()),
                                     std::abs(Yhi[j].convert_to<double>()));
         double step = std::nextafter(boxsize, INFINITY) - boxsize;
         ulp = std::max(ulp, w.from(step));
      }
      tau = w.op('+', w.op('*', tau, Q(1) + Q(1) / (Z(1) << 50)), ulp);
      for (int j = 0; j < n; ++j) {
         w.fp(6);
         double ll = std::ceil((Ylo[j] - tau).convert_to<double>()),
                uu = std::floor((Yhi[j] + tau).convert_to<double>());
         if (!std::isfinite(ll) || !std::isfinite(uu) || ll > uu ||
             std::max(std::abs(ll), std::abs(uu)) > std::ldexp(1., 50))
            throw Refuse("integer box");
         w.charge(Ylo[j] - tau);
         w.charge(Yhi[j] + tau);
         lo[j] = ceilq(Q(Ylo[j] - tau)).convert_to<long long>();
         hi[j] = floorq(Q(Yhi[j] + tau)).convert_to<long long>();
         magnitude[j] = std::max(absq(Ylo[j]), absq(Yhi[j]));
         rounded[j] = std::max(absq(Q(lo[j])), absq(Q(hi[j])));
      }
      stages.push_back({"box", w.exact});
      for (size_t k = 0; k < s.rows.size(); ++k) {
         const Row &row = s.rows[k];
         eta.push_back(allowance(row, magnitude, rounded, tol, tau));
         bool affine = true;
         for (auto &t : row.p.absolute)
            affine &= t.first.size() < 2;
         if (!affine)
            continue;
         std::vector<Q> a(n);
         for (int j = 0; j < n; ++j)
            a[j] = row.p.coefficient({j});
         Q constant = row.p.coefficient({});
         if (row.haslo)
            sides.push_back({a, w.op('-', row.lo, constant), 0, (int)k});
         if (row.hashi) {
            for (auto &v : a)
               v = -v;
            sides.push_back({a, w.op('-', constant, row.hi), 0, (int)k});
         }
      }
      for (int j = 0; j < n; ++j) {
         std::vector<Q> a(n);
         a[j] = 1;
         sides.push_back({a, Q(lo[j]), 1, j});
         a[j] = -1;
         sides.push_back({a, Q(-hi[j]), 2, j});
      }
      stages.push_back({"allowances", w.exact});
      auto weights = qp();
      stages.push_back({"qp", w.exact});
      certificate = certify(weights);
      stages.push_back({"certificate", w.exact});
      bool zero = std::all_of(b.begin(), b.end(), [](const Q &a) { return a == 0; });
      unconstrained = zero ? c : certify({}).phi;
      objectiveerror = s.objective.error(magnitude, w);
      Etau = 0;
      for (auto &row : q)
         for (auto &a : row)
            Etau = w.op('+', Etau, w.op('*', absq(a), w.op('*', tau, tau)));
      stages.push_back({"errors", w.exact});
      this->tol = tol;
      this->tau = tau;
      prepare();
      stages.push_back({"prepared", w.exact});
      counters.applicable = true;
   }
   void rootbudget() {
      w.exactlimit = w.exact + 2000000;
      w.floatlimit = w.floating + 8000000;
      w.valuelimit = 50000;
   }
   void deferredbudget() {
      w.exactlimit = w.exact + 8000000;
      w.floatlimit = w.floating + 32000000;
      w.valuelimit = w.values + 200000;
   }
   void run() {
      reason.clear();
      try {
         while (!finished)
            advance();
      } catch (const Refuse &e) {
         reason = e.what();
      }
   }
   const Q &finalcutoff() const { return finalT; }
   const Q &integralityRadius() const { return tau; }
   Q adjusted(const Proposal &proposal) {
      Q p = proposal.phi;
      for (size_t i = 0; i < sides.size(); ++i)
         if (sides[i].kind == 0)
            p = w.op('-', p, w.op('*', proposal.weights[i], eta[sides[i].index]));
      return p;
   }
   void select(Proposal proposal) {
      Q candidate = adjusted(proposal), old = adjusted(certificate);
      w.charge(candidate, old);
      if (candidate > old) {
         certificate = std::move(proposal);
         refresh = true;
         ++counters.lpselected;
      }
   }

 private:
   struct Frame {
      int index;
      I cost, hc, vertex;
      double middle = 0;
      long long left = 0, right = 0;
      bool ready = false, liveleft = false, liveright = false;
   };
   struct Leaf {
      Q value;
      std::vector<long long> tuple;
      bool exact;
   };
   std::vector<Frame> stack;
   std::vector<Leaf> survivors;
   std::vector<I> mh, pl, pu;
   std::vector<std::pair<Key, I>> objectiveinterval;
   std::vector<std::vector<std::pair<Key, I>>> rowinterval;
   Q phi, g, T, finalT, delta, tol, tau;
   I radius;
   size_t survivorbytes = 0;
   unsigned round = 0;
   void prepare() {
      Arithmetic iv{w};
      int n = q.size();
      phi = certificate.phi;
      std::vector<Q> lower(n), upper(n);
      for (size_t k = 0; k < sides.size(); ++k) {
         const auto &side = sides[k];
         const auto &weight = certificate.weights[k];
         if (side.kind == 0)
            phi = w.op('-', phi, w.op('*', weight, eta[side.index]));
         if (side.kind == 1)
            lower[side.index] = weight;
         if (side.kind == 2)
            upper[side.index] = weight;
      }
      for (int i = 0; i < n; ++i) {
         I v = certificate.h[i];
         for (int j = 0; j < i; ++j)
            v = iv.add(v, iv.mul(certificate.mi[i][j], certificate.h[j]));
         mh.push_back(v);
         pl.push_back(iv.enc(lower[i]));
         pu.push_back(iv.enc(upper[i]));
      }
      for (auto &t : s.objective.terms)
         objectiveinterval.push_back({t.first, iv.enc(t.second)});
      for (auto &row : s.rows) {
         std::vector<std::pair<Key, I>> vals;
         for (auto &t : row.p.terms)
            vals.push_back({t.first, iv.enc(t.second)});
         rowinterval.push_back(std::move(vals));
      }
      g = w.op('/', *std::min_element(d.begin(), d.end()), Q(4));
      x.resize(n);
   }
   I evalinterval(const std::vector<std::pair<Key, I>> &terms) {
      Arithmetic iv{w};
      I value{0, 0};
      for (auto &t : terms) {
         w.fp(t.first.size());
         bool zero = false;
         for (int j : t.first)
            zero |= x[j] == 0;
         if (zero)
            continue;
         I v = t.second;
         for (int j : t.first)
            v = iv.mul(v, {double(x[j]), double(x[j])});
         value = iv.add(value, v);
      }
      return value;
   }
   void beginround() {
      Arithmetic iv{w};
      T = w.op('+', phi, w.op('*', g, Q(Z(1) << round)));
      finalT = T;
      Q beta = s.objective.carrierabsolute * Q(s.objective.operations + 2) / (Z(1) << 53),
        Zmax = std::max(absq(T), Q(std::max(Q(0), Q(tol + objectiveerror - unconstrained)) / (Q(1) - beta)));
      Q error = w.op('+', tol, w.op('+', objectiveerror, w.op('*', beta, Zmax)));
      Q sq = w.op('*', std::max(Q(0), Q(T + error - unconstrained)), Etau);
      w.fp(4);
      Q root = w.from(std::nextafter(std::sqrt(std::max(0., iv.enc(sq).hi)), INFINITY));
      delta = w.op('+', error, w.op('+', w.op('*', Q(2), root), Etau));
      radius = iv.enc(w.op('-', w.op('+', T, delta), phi));
      survivors.clear();
      survivorbytes = 0;
      stack.push_back(Frame{0, {0, 0}, {0, 0}, {0, 0}});
      roundactive = true;
   }
   void leaf() {
      Arithmetic iv{w};
      if (evalinterval(objectiveinterval).lo > iv.enc(w.op('+', finalT, delta)).hi)
         return;
      for (size_t k = 0; k < s.rows.size(); ++k) {
         I activity = evalinterval(rowinterval[k]);
         auto &row = s.rows[k];
         if (row.haslo && activity.hi < iv.enc(row.lo - eta[k]).lo)
            return;
         if (row.hashi && activity.lo > iv.enc(row.hi + eta[k]).hi)
            return;
      }
      Q value = s.objective.evaluate(x, w);
      w.charge(value, w.op('+', finalT, delta));
      if (value > finalT + delta)
         return;
      bool exact = true;
      for (size_t j = 0; j < x.size(); ++j) {
         if (s.haslo[j]) {
            w.charge(Q(x[j]), s.lower[j]);
            exact &= Q(x[j]) >= s.lower[j];
         }
         if (s.hashi[j]) {
            w.charge(Q(x[j]), s.upper[j]);
            exact &= Q(x[j]) <= s.upper[j];
         }
      }
      for (size_t k = 0; k < s.rows.size(); ++k) {
         auto &row = s.rows[k];
         Q activity = row.p.evaluate(x, w);
         if (row.haslo) {
            w.charge(activity, row.lo);
            if (activity < row.lo - eta[k])
               return;
            exact &= activity >= row.lo;
         }
         if (row.hashi) {
            w.charge(activity, row.hi);
            if (activity > row.hi + eta[k])
               return;
            exact &= activity <= row.hi;
         }
      }
      bool shrink = exact && value < finalT;
      Q newT = finalT;
      I newradius = radius;
      if (shrink) {
         // The outward enclosure of the leaf value can lie above the current
         // cutoff. Never raise it: prefixes pruned under the current cutoff
         // stay pruned, so a larger final cutoff would claim uncovered points.
         newT = w.from(iv.enc(value).hi);
         w.charge(newT, finalT);
         if (newT > finalT)
            newT = finalT;
         newradius = iv.enc(w.op('-', w.op('+', newT, delta), phi));
      }
      // Reserve 32 MiB for retained leaves, including vector capacity and
      // maximum-size rational allocations. Other proof state is source-capped.
      size_t leafbytes = 2304 + 16 * x.size();
      if (survivorbytes + leafbytes > 32 * 1024 * 1024)
         throw Refuse("proof leaf storage");
      // Commit only after every potentially interrupted arithmetic operation.
      survivorbytes += leafbytes;
      survivors.push_back({value, x, exact});
      if (!exact)
         ++counters.ambiguous;
      if (shrink) {
         finalT = newT;
         radius = newradius;
      }
   }
   void endround() {
      bool any = false;
      Q V;
      Q cutoff = w.op('+', finalT, delta);
      for (auto &v : survivors) {
         w.charge(v.value, cutoff);
         if (any)
            w.charge(v.value, V);
         if (v.value < cutoff && (!any || v.value < V)) {
            any = true;
            V = v.value;
         }
      }
      Q newbound = any ? std::min(finalT, Q(V - delta)) : finalT,
        newexact = any ? std::min(finalT, V) : finalT;
      if (hasbound) {
         w.charge(bound, newbound);
         w.charge(exactbound, newexact);
         newbound = std::max(bound, newbound);
         newexact = std::max(exactbound, newexact);
      }
      ++counters.completed;
      hasbound = true;
      bound = newbound;
      exactbound = newexact;
      roundactive = false;
      if (any) {
         std::vector<long long> first;
         bool seen = false;
         for (auto &v : survivors)
            if (v.value <= finalT + delta) {
               if (seen && first != v.tuple)
                  counters.ties = true;
               else {
                  first = v.tuple;
                  seen = true;
               }
               if (v.exact && v.value == V) {
                  winner = v.tuple;
                  winnervalue = v.value;
                  haswinner = true;
               }
            }
         finished = true;
      } else if (++round >= 64) {
         finished = true;
         reason = "round limit";
      }
   }
   void advance() {
      if (refresh) {
         mh.clear();
         pl.clear();
         pu.clear();
         objectiveinterval.clear();
         rowinterval.clear();
         prepare();
         refresh = false;
      }
      if (!roundactive) {
         beginround();
         return;
      }
      if (stack.empty()) {
         endround();
         return;
      }
      Arithmetic iv{w};
      auto &f = stack.back();
      int i = f.index, n = q.size();
      if (i == n) {
         leaf();
         stack.pop_back();
         return;
      }
      if (!f.ready) {
         I center = mh[i];
         for (int j = 0; j < i; ++j)
            center = iv.sub(center, iv.mul(certificate.mi[i][j], {double(x[j]), double(x[j])}));
         I vertex = iv.sub(center, iv.div(iv.sub(pl[i], pu[i]), iv.mul({2, 2}, certificate.di[i])));
         w.fp(4);
         double mid = (vertex.lo + vertex.hi) / 2;
         if (!std::isfinite(mid) || std::abs(mid) > std::ldexp(1., 51))
            throw Refuse("vertex range");
         long long left = std::min(hi[i], (long long)std::floor(mid)), right = std::max(lo[i], left + 1);
         f.hc = center;
         f.vertex = vertex;
         f.middle = mid;
         f.left = left;
         f.right = right;
         f.liveleft = left >= lo[i];
         f.liveright = right <= hi[i];
         f.ready = true;
         return;
      }
      if (!f.liveleft && !f.liveright) {
         stack.pop_back();
         return;
      }
      if (w.values >= w.valuelimit)
         throw Refuse("values");
      w.fp(5);
      bool left = f.liveleft && (!f.liveright || f.middle - f.left <= f.right - f.middle);
      long long v = left ? f.left : f.right;
      I vf{double(v), double(v)};
      I term = iv.add(iv.mul(certificate.di[i], iv.square(iv.sub(vf, f.hc))),
                      iv.add(iv.mul(pl[i], {double(v - lo[i]), double(v - lo[i])}),
                             iv.mul(pu[i], {double(hi[i] - v), double(hi[i] - v)})));
      I cost = iv.add(f.cost, term);
      bool fail = cost.lo > radius.hi;
      if (!fail && cost.hi > radius.lo)
         throw Refuse("uncertain prefix");
      ++w.values;
      if (left) {
         --f.left;
         f.liveleft = f.left >= lo[i];
         if (fail && v < f.vertex.lo)
            f.liveleft = false;
      } else {
         ++f.right;
         f.liveright = f.right <= hi[i];
         if (fail && v > f.vertex.hi)
            f.liveright = false;
      }
      if (!fail) {
         x[i] = v;
         stack.push_back(Frame{i + 1, cost, {0, 0}, {0, 0}});
      }
   }
};
} // namespace dualgap
#endif
