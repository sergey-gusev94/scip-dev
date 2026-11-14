/* Internal, bounded rational certificate for nuclear reload rows.
 * Proposals are untrusted; the final signed-knapsack inequality is authoritative. */
#ifndef SCIP_NUCLEAR_CERTIFICATE_HPP
#define SCIP_NUCLEAR_CERTIFICATE_HPP
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <limits>
#include <map>
#include <stdexcept>
#include <vector>
namespace nuclear
{
using Q = boost::multiprecision::cpp_rational;
using Int = boost::multiprecision::cpp_int;
using Key = std::pair<int, int>;
using Poly = std::map<Key, Q>;
using Vec = std::vector<Q>;
struct Refuse : std::runtime_error
{
   explicit Refuse(const char *s) : std::runtime_error(s)
   {
   }
};
inline void require(bool ok, const char *why)
{
   if (!ok)
      throw Refuse(why);
}
inline Q absq(const Q &x)
{
   return x < 0 ? -x : x;
}
inline Q maxq(const Q &a, const Q &b)
{
   return a > b ? a : b;
}
inline Q minq(const Q &a, const Q &b)
{
   return a < b ? a : b;
}
inline Q number(double x)
{
   require(std::isfinite(x), "nonfinite coefficient");
   uint64_t bits;
   std::memcpy(&bits, &x, 8);
   uint64_t m = bits & UINT64_C(0xfffffffffffff);
   int e = int((bits >> 52) & 2047);
   if (e)
      m |= UINT64_C(0x10000000000000);
   if (m == 0)
      return Q(0);
   int shift = e ? e - 1075 : -1074;
   Q r{Int(m)};
   if (shift >= 0)
      r *= Int(1) << shift;
   else
      r /= Int(1) << (-shift);
   return bits >> 63 ? -r : r;
}
inline Q up(const Q &x)
{
   double d = x.convert_to<double>();
   require(std::isfinite(d) && std::fabs(d) <= 1e20, "bound magnitude");
   for (int k = 0; number(d) < x; k++)
   {
      require(k < 8, "outward conversion");
      d = std::nextafter(d, std::numeric_limits<double>::infinity());
   }
   return number(d);
}
inline Q down(const Q &x)
{
   return -up(-x);
}
inline Key linear(int i)
{
   return {i, -1};
}
inline Key product(int i, int j)
{
   return i < j ? Key{i, j} : Key{j, i};
}
inline int degree(Key k)
{
   return k.first < 0 ? 0 : k.second < 0 ? 1 : 2;
}
inline bool dyadic(const Q &x)
{
   Int d = denominator(x);
   return (d & (d - 1)) == 0;
}
inline Q checked(const Q &x)
{
   Int n = numerator(x);
   if (n < 0)
      n = -n;
   Int d = denominator(x);
   require((n == 0 || boost::multiprecision::msb(n) < 4096) && boost::multiprecision::msb(d) < 4096,
           "rational size");
   return x;
}
struct Work
{
   uint64_t used = 0, visits = 0;
   uint64_t expansionused = 0;
   double (*clock)(void *) = nullptr;
   void *owner = nullptr;
   double deadline = 0;
   void charge(uint64_t n = 1)
   {
      require(n <= 200000000 - used, "work limit");
      used += n;
      require(!clock || clock(owner) < deadline, "deadline");
   }
   void expansion(uint64_t n = 1)
   {
      require(n <= 32000000 - expansionused, "expansion work limit");
      expansionused += n;
      charge(n);
   }
};
inline void add(Poly &p, Key k, const Q &value, Work &work)
{
   work.expansion();
   work.charge();
   if (value == 0)
      return;
   auto it = p.find(k);
   if (it == p.end())
      p.emplace(k, checked(value));
   else
   {
      it->second = checked(it->second + value);
      if (it->second == 0)
         p.erase(it);
   }
   require(p.size() <= 1024, "polynomial width");
}
inline void merge(Poly &out, const Poly &in, const Q &scale, Work &work)
{
   for (auto &t : in)
   {
      work.expansion();
      add(out, t.first, t.second * scale, work);
   }
}
inline Poly multiply(const Poly &a, const Poly &b, Work &work)
{
   Poly out;
   for (auto &x : a)
      for (auto &y : b)
      {
         work.expansion();
         work.charge();
         std::vector<int> v;
         for (Key k : {x.first, y.first})
         {
            if (k.first >= 0)
               v.push_back(k.first);
            if (k.second >= 0)
               v.push_back(k.second);
         }
         require(v.size() <= 2, "polynomial degree");
         Key k = v.empty() ? Key{-1, -1} : v.size() == 1 ? linear(v[0]) : product(v[0], v[1]);
         add(out, k, x.second * y.second, work);
      }
   return out;
}
struct Row
{
   Poly terms;
   Q rhs = 0, eps = 0, tau = 0;
   bool equality = false;
   int count = 0;
   Q amp = 1;
   bool islinear = false;
   std::pair<Q, Q> band(const Q &scale) const
   {
      require(scale != 0, "row scale");
      return {up(eps / absq(scale)), tau};
   }
   Poly scaled(Key key, const Q &target = Q(1)) const
   {
      auto found = terms.find(key);
      require(found != terms.end() && found->second != 0, "missing pivot");
      Poly out;
      for (auto &t : terms)
      {
         Q c = checked(t.second * target / found->second);
         require(dyadic(c), "nondyadic normalized coefficient");
         out.emplace(t.first, c);
      }
      return out;
   }
};
inline Int gcdint(Int a, Int b)
{
   if (a < 0)
      a = -a;
   if (b < 0)
      b = -b;
   while (b != 0)
   {
      Int c = a % b;
      a = b;
      b = c;
   }
   return a;
}
inline Q spacing(const Vec &values)
{
   Int den = 1;
   for (const Q &v : values)
   {
      Int d = denominator(v);
      den = den / gcdint(den, d) * d;
      require(boost::multiprecision::msb(den) < 4096, "lattice size");
   }
   Int common = 0;
   for (const Q &v : values)
      common = gcdint(common, numerator(v) * (den / denominator(v)));
   return Q(common) / den;
}
struct Profile
{
   Q threshold, unit = Q(1) / (Int(1) << 53);
   Q floor(const Q &bound) const
   {
      return down(bound - threshold * maxq(Q(1), absq(bound)) / (1 - threshold));
   }
   Q integral() const
   {
      return up(threshold + 8 * unit);
   }
   void allowance(Row &row, const Poly &major, const Q &side) const
   {
      int ops = 64 * (row.count + 1);
      Q g = up(Q(ops) * unit / (1 - Q(ops) * unit));
      require(Q(ops) * unit < Q(1) / 8, "operation count");
      Q omega = up(Q(ops) * row.amp / (Int(1) << 45));
      Q aa = threshold, bb = 0;
      if (row.islinear)
      {
         aa = up(threshold * (1 + absq(side) + 2 * omega));
         bb = up(2 * threshold * (1 + g));
      }
      Q factor = 1;
      for (auto &t : major)
         if (degree(t.first))
         {
            auto i = row.terms.find(t.first);
            require(i != row.terms.end() && i->second != 0, "uncancelled support");
            factor = maxq(factor, t.second / absq(i->second));
         }
      auto it = major.find({-1, -1});
      Q constant = it == major.end() ? Q(0) : maxq(Q(0), it->second - factor * absq(row.rhs));
      row.eps = up(aa + omega + (bb + g) * constant);
      row.tau = up((bb + g) * factor);
      require(row.tau < 1, "row tolerance");
   }
};
struct Data
{
   int n = 0, nt = 0, target = -1, kind = 0, depth = 1;
   Q fresh = 0;
   std::vector<double> lower;
   std::vector<std::vector<int>> chains, flux, selectors;
   std::vector<Vec> weights, cap, rates;
   std::vector<std::vector<Row *>> peaks, burns;
   std::vector<Row *> norm, eigen, reload, node_rows, selector_rows;
   std::vector<std::map<int, Q>> matrix;
   std::map<int, Q> distance, negative;
   std::map<int, Row *> averages;
   std::map<int, std::vector<int>> average_selectors;
   struct Amount
   {
      int selector, variable;
      Row *row;
   };
   std::vector<std::vector<Amount>> amounts;
   std::vector<int> fresh_selectors, donors;
};
inline Vec supportPoint(const Vec &h, const Vec &w, const Vec &lo, const Vec &hi, const Q &nlo, const Q &nhi,
                        Work &work)
{
   const int n = int(h.size());
   work.charge(8 * n);
   Q base = 0, capacity = 0;
   for (int i = 0; i < n; i++)
   {
      require(w[i] > 0 && lo[i] <= hi[i], "power box");
      base += w[i] * lo[i];
      capacity += w[i] * (hi[i] - lo[i]);
   }
   Q need = maxq(0, nlo - base), room = minq(capacity, nhi - base);
   require(room >= need && room >= 0, "empty power set");
   std::vector<int> order(n);
   for (int i = 0; i < n; i++)
      order[i] = i;
   std::sort(order.begin(), order.end(),
             [&](int i, int j)
             {
                work.charge();
                return h[i] * w[j] > h[j] * w[i];
             });
   Vec p = lo;
   Q used = 0;
   for (int i : order)
   {
      Q take = minq(w[i] * (hi[i] - lo[i]), maxq(0, (h[i] > 0 ? room : need) - used));
      p[i] += take / w[i];
      used += take;
   }
   require(used >= need, "insufficient power mass");
   return p;
}
inline Q dot(const Vec &a, const Vec &b)
{
   Q sum = 0;
   for (size_t i = 0; i < a.size(); i++)
      sum += a[i] * b[i];
   return checked(sum);
}
struct Certificate
{
   Data &data;
   Work &work;
   Vec lo, hi, e, s;
   Q nlo, nhi, fuel;
   Certificate(Data &d, Work &wk) : data(d), work(wk)
   {
   }
   std::pair<Q, Vec> maximize(const Vec &h)
   {
      Vec p = supportPoint(h, data.weights.back(), lo, hi, nlo, nhi, work);
      return {dot(h, p), p};
   }
   Q vectorBound(const Vec &y)
   {
      int n = data.n;
      work.charge(n * n);
      require(std::all_of(y.begin(), y.end(), [](const Q &v) { return v >= 0; }), "negative multiplier");
      Vec neg = y;
      for (Q &x : neg)
         x = -x;
      Q debit = dot(y, s), reserve = -maximize(neg).first - debit;
      require(reserve > 0, "denominator reserve");
      Vec a(n, Q(0));
      for (int i = 0; i < n; i++)
         for (auto &g : data.matrix[i])
            a[g.first] += fuel * y[i] * g.second;
      Q error = fuel * dot(y, e), bound = 0;
      for (int step = 0; step < 128; step++)
      {
         Vec h(n);
         for (int j = 0; j < n; j++)
            h[j] = a[j] - bound * y[j];
         auto optimum = maximize(h);
         Q residual = optimum.first + error + bound * debit;
         if (residual <= 0)
            return up(bound);
         Q den = dot(y, optimum.second) - debit;
         require(den > 0, "denominator");
         Q next = up((dot(a, optimum.second) + error) / den);
         require(next > bound, "fixed-vector convergence");
         bound = next;
      }
      throw Refuse("fixed-vector budget");
   }
};
struct BoundResult
{
   Q bound = 0, fuel = 0, floor = 0, condition = 0;
};
inline void prepare(Data &d, const Profile &profile, Work &work, Certificate &cert, BoundResult &result)
{
   int n = d.n, nt = d.nt;
   Q K = d.fresh;
   std::vector<Vec> lows(nt), ups(nt), powers(nt);
   std::vector<std::pair<Q, Q>> normalization;
   for (int t = 0; t < nt; t++)
   {
      work.charge(20 * n);
      auto nb = d.norm[t]->band(d.norm[t]->rhs);
      normalization.push_back(nb);
      Q en = nb.first, tn = nb.second;
      require(tn < 1, "normalization tolerance");
      Q positive = 0;
      for (int i = 0; i < n; i++)
      {
         Row &r = *d.peaks[t][i];
         auto b = r.band(r.terms.begin()->second);
         require(b.second < 1, "peaking tolerance");
         Q cap = up(((1 + b.second) * d.cap[t][i] + b.first) / (1 - b.second));
         ups[t].push_back(cap);
         positive += d.weights[t][i] * maxq(0, cap);
      }
      Q negative = up(maxq(0, ((1 + tn) * positive - 1 + en + tn) / (1 - tn)));
      for (int i = 0; i < n; i++)
      {
         Q low = down(-negative / d.weights[t][i]);
         lows[t].push_back(low);
         powers[t].push_back(maxq(absq(low), absq(ups[t][i])));
      }
   }
   Q dk = 0, dp = 0;
   for (const auto &c : d.chains)
      for (int k : c)
         dk = maxq(dk, -profile.floor(number(d.lower[k])));
   for (const auto &ps : d.flux)
      for (int p : ps)
         dp = maxq(dp, -profile.floor(number(d.lower[p])));
   Q q = 1, debit = 0, anchor = maxq(K, dk);
   for (int t = 0; t < nt - 1; t++)
   {
      Q qt = 1, et = 0;
      for (int i = 0; i < n; i++)
      {
         Row &r = *d.burns[t][i];
         auto b = r.band(r.terms.at(linear(d.chains[i][t + 1])));
         Q eb = b.first, tb = b.second, a = d.rates[t][i], p = powers[t][i];
         require(tb < 1, "burn tolerance");
         qt = maxq(qt, up((1 + tb + a * dp) / (1 - tb)));
         et = maxq(et, up((eb + tb * a * p) / (1 - tb)));
         anchor = maxq(anchor, up((a * (-lows[t][i]) + eb + tb * (dk + a * p)) / (1 - tb)));
      }
      q = up(qt * q);
      debit = up(qt * debit + et);
   }
   std::vector<std::pair<Q, Q>> reload;
   for (int i = 0; i < n; i++)
      reload.push_back(d.reload[i]->band(d.reload[i]->terms.at(linear(d.chains[i][0]))));
   for (Row *r : d.selector_rows)
   {
      require(r->rhs != 0, "selector row side");
      auto band = r->band(r->rhs);
      Q error = band.first, terms = 1;
      Vec coefficients{Q(1)};
      for (auto &t : r->terms)
      {
         require(degree(t.first) == 1, "selector row degree");
         Q c = t.second / r->rhs, rho = d.distance.at(t.first.first);
         coefficients.push_back(c);
         terms += absq(c) * (1 + rho);
         error += absq(c) * rho;
      }
      error += band.second * terms;
      require(error < spacing(coefficients), "selector lattice margin");
   }
   Q fuel = 0, floor = 0, condition = 0;
   if (d.kind == 1)
   {
      Q ar = 0, br = 0, aa = 0, ba = 0;
      for (int i = 0; i < n; i++)
      {
         Q er = reload[i].first, tr = reload[i].second, leak = 0;
         require(tr < 1, "reload tolerance");
         for (int y : d.selectors[i])
            leak += d.distance.at(y);
         ar = maxq(ar, up(er / (1 - tr)));
         br = maxq(br, up((2 * tr + (1 + tr) * leak) / (1 - tr)));
      }
      for (auto &entry : d.averages)
      {
         Row &r = *entry.second;
         auto b = r.band(r.terms.at(linear(entry.first)));
         Q ea = b.first, ta = b.second, leak = 0;
         require(ta < 1, "average tolerance");
         for (int i = 0; i < n; i++)
            leak += d.weights.back()[i] * d.distance.at(d.average_selectors.at(entry.first)[i]);
         aa = maxq(aa, up(ea / (1 - ta)));
         ba = maxq(ba, up((2 * ta + (1 + ta) * leak) / (1 - ta)));
      }
      Q mult = up(q * (1 + br)), off = up(q * ar + debit), edge0 = up(q * ar + debit + aa + ba * off),
        edge1 = up(q * br + ba * mult), series = 0, power = 1;
      for (int t = 0; t < d.depth - 1; t++)
      {
         series = up(series + power);
         power = up(power * q);
      }
      condition = up(series * edge1);
      require(condition < 1, "F1 smallness");
      Q oldcap = up((power * anchor + series * edge0) / (1 - condition));
      fuel = up(mult * oldcap + off);
      Q dr = up(ar + br * oldcap), da = up(aa + ba * fuel), loss = 0;
      for (int t = 0; t < nt - 1; t++)
      {
         Q step = 0;
         for (int i = 0; i < n; i++)
         {
            Row &r = *d.burns[t][i];
            auto b = r.band(r.terms.at(linear(d.chains[i][t + 1])));
            Q a = d.rates[t][i];
            step = maxq(step, up(a * ups[t][i] + b.first + b.second * (2 * fuel + a * powers[t][i])));
         }
         loss = up(loss + step);
      }
      floor = down(K - d.depth * (dr + loss) - (d.depth - 1) * da);
      Q declared = profile.floor(number(d.lower[d.chains[0][0]]));
      for (auto &chain : d.chains)
         for (int k : chain)
            declared = minq(declared, profile.floor(number(d.lower[k])));
      floor = maxq(floor, declared);
   }
   else if (d.kind == 2)
   {
      floor = profile.floor(number(d.lower[d.chains[0][0]]));
      for (auto &chain : d.chains)
         for (int k : chain)
            floor = minq(floor, profile.floor(number(d.lower[k])));
      require(floor > 0, "F2 fuel floor");
      std::vector<std::vector<std::pair<Q, Q>>> partial(n);
      for (int i = 0; i < n; i++)
      {
         Q qq = 1, ee = 0;
         partial[i].push_back({qq, ee});
         for (int t = 0; t < nt - 1; t++)
         {
            Row &r = *d.burns[t][i];
            auto b = r.band(r.terms.at(linear(d.chains[i][t + 1])));
            Q a = d.rates[t][i];
            Q factor = up((1 + b.second - a * profile.floor(number(d.lower[d.flux[t][i]]))) / (1 - b.second));
            require(factor >= 0, "F2 burn factor");
            ee = up(factor * ee + (b.first + b.second * a * powers[t][i]) / (1 - b.second));
            qq = up(factor * qq);
            partial[i].push_back({qq, ee});
         }
      }
      Q q2 = 0, e2 = 0;
      for (int j : d.donors)
      {
         q2 = maxq(q2, partial[j].back().first);
         e2 = maxq(e2, partial[j].back().second);
      }
      Q gg = 0, hh = 0;
      for (int i = 0; i < n; i++)
      {
         auto nb = d.node_rows[i]->band(d.node_rows[i]->rhs);
         Q distance = 0, negative = 0, aliasdifference = 0;
         for (int y : d.selectors[i])
         {
            distance += d.distance.at(y);
            negative += d.negative.at(y);
            aliasdifference += 2 * maxq(0, d.distance.at(y) - profile.integral());
         }
         Q mass = minq(1 + distance,
                       up((1 + nb.first + nb.second + 2 * negative) / (1 - nb.second) + aliasdifference));
         Q er = reload[i].first, tr = reload[i].second;
         gg = maxq(gg, up((1 + tr) * mass / (1 - tr)));
         hh = maxq(hh, up(er / (1 - tr)));
      }
      condition = up(gg * q2);
      require(condition < 1, "F2 contraction");
      Q initial = maxq(up(gg * K + hh), up((gg * e2 + hh) / (1 - condition)));
      for (auto &trajectory : partial)
         for (auto &pair : trajectory)
            fuel = maxq(fuel, up(pair.first * initial + pair.second));
   }
   else
   {
      Q initial = 0;
      for (int i = 0; i < n; i++)
      {
         Q chi = 1, errors = 0, negative = 0;
         int f = d.fresh_selectors[i];
         for (auto &amount : d.amounts[i])
         {
            Row &r = *amount.row;
            auto b = r.band(r.terms.at(linear(amount.variable)));
            require(b.second < 1, "amount tolerance");
            chi = maxq(chi, up((1 + b.second) / (1 - b.second)));
            errors += up((K * (1 + b.second) * d.distance.at(amount.selector) + b.first) / (1 - b.second));
            negative += maxq(0, -profile.floor(number(d.lower[amount.variable])));
         }
         Q total = up(K * chi + K * d.distance.at(f) + errors), er = reload[i].first, tr = reload[i].second;
         initial = maxq(initial,
                        up(((1 + tr) * total + er + 2 * tr * (K * d.negative.at(f) + negative)) / (1 - tr)));
      }
      fuel = up(q * maxq(anchor, initial) + debit);
      floor = profile.floor(number(d.lower[d.chains[0][0]]));
      for (auto &chain : d.chains)
         for (int k : chain)
            floor = minq(floor, profile.floor(number(d.lower[k])));
   }
   require(floor > 0 && fuel >= 0, "positive fuel envelope");
   cert.fuel = fuel;
   cert.hi = ups.back();
   Vec pmax;
   for (int i = 0; i < n; i++)
   {
      cert.lo.push_back(maxq(lows.back()[i], down(-fuel * dp)));
      pmax.push_back(maxq(absq(cert.lo.back()), absq(cert.hi[i])));
   }
   Q eta = up(normalization.back().first + normalization.back().second * (1 + dot(d.weights.back(), pmax)));
   cert.nlo = down(1 - eta);
   cert.nhi = up(1 + eta);
   for (int i = 0; i < n; i++)
   {
      Row &r = *d.eigen[i];
      auto b = r.band(r.terms.at(product(d.target, d.flux.back()[i])));
      Q column = 0;
      for (auto &g : d.matrix[i])
         column += g.second * pmax[g.first];
      cert.e.push_back(up(b.first + b.second * column));
      Q e1 = up(b.second * maxq(dp, absq(cert.hi[i]) / floor));
      cert.s.push_back((fuel + dk) * dp + fuel * e1);
   }
   result.fuel = fuel;
   result.floor = floor;
   result.condition = condition;
}
} // namespace nuclear
#endif
