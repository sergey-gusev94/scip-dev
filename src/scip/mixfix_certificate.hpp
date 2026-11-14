/* Original-space mixing certificates. No continuous zero substitution. */
#ifndef SCIP_MIXFIX_CERTIFICATE_HPP
#define SCIP_MIXFIX_CERTIFICATE_HPP
#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <chrono>
#include <cmath>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <sstream>
#include <tuple>
#include <vector>
namespace mixfix {
using Q = boost::multiprecision::cpp_rational;
using I = boost::multiprecision::cpp_int;
using Term = std::vector<int>;
using Poly = std::map<Term, Q>;
using Coef = std::map<int, Q>;
struct Refusal : std::runtime_error {
   explicit Refusal(const char *s) : std::runtime_error(s) {}
};
inline Q absq(const Q &q) { return q < 0 ? Q(-q) : q; }
inline Q positive(const Q &q) { return q > 0 ? q : Q(0); }
inline Q maxq(const Q &a, const Q &b) { return a > b ? a : b; }
inline Q minq(const Q &a, const Q &b) { return a < b ? a : b; }
struct Budget {
   long remaining = 1L << 22;
   std::chrono::steady_clock::time_point deadline = std::chrono::steady_clock::time_point::max();
   void charge(long n = 1) {
      remaining -= n;
      if (remaining < 0 || std::chrono::steady_clock::now() >= deadline)
         throw Refusal("work limit");
   }
   void add(Q &total, const Q &value) {
      check(total);
      check(value);
      total += value;
      check(total);
   }
   void check(const Q &q) {
      charge();
      I n = numerator(q);
      if (n < 0)
         n = -n;
      if ((n != 0 && boost::multiprecision::msb(n) > 4095) ||
          boost::multiprecision::msb(denominator(q)) > 4095)
         throw Refusal("rational operand limit");
   }
};
struct Row {
   Poly terms;
   Q lower, upper, error;
   bool haslower = false, hasupper = false;
   bool affine() const {
      for (const auto &t : terms)
         if (t.first.size() > 1)
            return false;
      return true;
   }
   bool equality() const { return haslower && hasupper && lower == upper; }
   Q constant() const {
      auto it = terms.find({});
      return it == terms.end() ? Q(0) : it->second;
   }
   Coef linear() const {
      Coef c;
      for (const auto &t : terms)
         if (t.first.size() == 1)
            c[t.first[0]] = t.second;
      return c;
   }
};
struct Problem {
   std::vector<Row> rows;
   std::vector<Q> lower, upper, boxlower, boxupper;
   std::set<int> binary;
   Q delta;
};
struct Gate {
   int literal, row;
   Q capacity, scale;
};
struct Spec {
   int quality, row;
   Q a, b, side;
};
struct Group {
   int source = -1;
   Q factor = 0, constant = 0, gamma = 0;
   Coef members;
};
struct Record {
   int quality, stock, mass, volume;
   Q stockcoef, scale, beta;
   std::vector<Group> groups;
   std::map<int, std::pair<Q, Q>> witnesses;
};
struct Result {
   Coef caps;
   bool infeasible = false;
   Q capacity, demand;
   int records = 0;
   std::string audit;
   std::set<int> auditrows, auditcolumns;
};
class Certifier {
   friend struct CertificateChecks;
   std::ostringstream inventoryaudit;
   std::set<int> inventoryrows;
   Problem &p;
   Budget &work;
   std::map<int, Gate> gates;
   std::map<int, std::vector<Spec>> specs;
   std::map<std::set<int>, int> packing;
   std::map<int, std::set<int>> equalities;
   std::vector<Record> records;
   std::map<int, std::vector<int>> byquality;
   std::vector<Q> slack;
   std::map<std::tuple<int, Q, int>, Q> deficits;
   Q off(int j) {
      if (p.upper[j] == 0)
         return positive(p.boxupper[j]);
      auto it = gates.find(j);
      if (it == gates.end())
         throw Refusal("ungated member");
      const auto &g = it->second;
      return g.capacity * p.delta + p.rows[g.row].error / g.scale;
   }
   std::pair<Q, Q> range(const Group &g, const std::vector<Q> &lo, const std::vector<Q> &hi) {
      work.check(g.factor);
      if (g.source < 0)
         return {g.factor, g.factor};
      Q a = g.factor * lo[g.source], b = g.factor * hi[g.source];
      work.check(a);work.check(b);
      return {minq(a, b), maxq(a, b)};
   }
   bool match(int ri, int x, int stock, Q stockcoef, int sign, int ei, Record &r) {
      const auto &mass = p.rows[ri];
      const auto &volume = p.rows[ei];
      work.charge(4 * volume.terms.size() + 3 * mass.terms.size());
      Coef ec = volume.linear();
      if (ec.count(x))
         return false;
      Q scale = stockcoef / ec[stock];
      Coef weights;
      for (const auto &a : ec)
         if (a.first != stock) {
            if (p.lower[a.first] < 0)
               return false;
            weights[a.first] = -scale * a.second;
         }
      std::map<std::pair<int, Q>, Group> groups;
      std::set<Term> assigned;
      std::map<int, std::vector<std::pair<Term, Q>>> incidence;
      int nrhs = 0;
      for (const auto &t : mass.terms)
         if (!t.first.empty() && std::find(t.first.begin(), t.first.end(), x) == t.first.end()) {
            ++nrhs;
            for (int j : t.first)
               if (weights.count(j))
                  incidence[j].push_back({t.first, -sign * t.second});
         }
      for (const auto &w : weights) {
         work.charge(1 + incidence[w.first].size());
         const auto &occ = incidence[w.first];
         if (occ.size() > 1)
            return false;
         int source = -1;
         Q factor = 0;
         if (!occ.empty()) {
            const auto &term = occ[0].first;
            assigned.insert(term);
            if (term.size() == 2) {
               if (term[0] == term[1])
                  return false;
               source = term[0] == w.first ? term[1] : term[0];
               if (ec.count(source))
                  return false;
            }
            factor = occ[0].second / w.second;
         }
         auto &g = groups[{source, factor}];
         g.source = source;
         g.factor = factor;
         g.members[w.first] = w.second;
      }
      if ((int)assigned.size() != nrhs)
         return false;
      Q vc = scale * (volume.lower - volume.constant()), mc = sign * (mass.lower - mass.constant());
      if (vc == 0 && mc != 0)
         return false;
      if (vc != 0) {
         Q factor = mc / vc;
         auto &g = groups[{-1, factor}];
         g.source = -1;
         g.factor = factor;
         g.constant = vc;
      }
      int negative = -1;
      int idx = 0;
      for (const auto &item : groups) {
         work.charge(item.second.members.size() * 3);
         const auto &g = item.second;
         if (g.constant < 0)
            return false;
         bool neg = false;
         for (const auto &a : g.members)
            neg |= a.second < 0;
         if (neg) {
            if (negative >= 0)
               return false;
            negative = idx;
         }
         r.groups.push_back(g);
         ++idx;
      }
      if (negative >= 0) {
         for (int k = 0; k < (int)r.groups.size(); ++k)
            if (k != negative && r.groups[k].constant != 0)
               return false;
         for (const auto &a : r.groups[negative].members)
            if (a.second < 0)
               for (int k = 0; k < (int)r.groups.size(); ++k)
                  if (k != negative)
                     for (const auto &b : r.groups[k].members)
                        if (b.second > 0) {
                           work.charge();
                           if (p.upper[a.first] == 0 || p.upper[b.first] == 0)
                              continue;
                           if (!gates.count(a.first) || !gates.count(b.first))
                              return false;
                           std::set<int> pair = {gates.at(a.first).literal, gates.at(b.first).literal};
                           if (pair.size() != 2 || !packing.count(pair) ||
                               p.rows[packing.at(pair)].error + 2 * p.delta >= 1)
                              return false;
                        }
      }
      r.quality = x;
      r.stock = stock;
      r.stockcoef = stockcoef;
      r.mass = ri;
      r.volume = ei;
      r.scale = scale;
      r.beta = stockcoef * slack[stock];
      for (int k = 0; k < (int)r.groups.size(); ++k) {
         auto &g = r.groups[k];
         work.charge(g.members.size());
         Q base = 0;
         for (const auto &a : g.members)
            if (a.second > 0)
               work.add(base, Q(a.second * slack[a.first]));
         if (k != negative)
            g.gamma = base;
         else {
            Q a = base, b = absq(scale) * volume.error + r.beta;
            try {
               for (const auto &other : r.groups) work.charge(other.members.size());
               for (const auto &c : g.members)
                  if (c.second < 0)
                     work.add(a, Q(-c.second * off(c.first)));
               for (int l = 0; l < (int)r.groups.size(); ++l)
                  if (l != k)
                     for (const auto &c : r.groups[l].members)
                        if (c.second > 0)
                           work.add(b, Q(c.second * off(c.first)));
            } catch (const Refusal &) {
               return false;
            }
            g.gamma = maxq(a, b);
         }
      }
      work.check(r.beta);
      for (const auto &group : r.groups) {
         work.check(group.factor);work.check(group.constant);work.check(group.gamma);
         for (const auto &a : group.members) work.check(a.second);
      }
      r.witnesses[stock] = {1 / stockcoef, 0};
      return true;
   }
   void index() {
      for (int i = 0; i < (int)p.rows.size(); ++i) {
         const auto &row = p.rows[i];
         work.charge(row.terms.size());
         if (!row.affine())
            continue;
         Coef co = row.linear();
         if (row.equality())
            for (const auto &a : co)
               equalities[a.first].insert(i);
         for (int sign : {1, -1}) {
            if (sign == 1 ? !row.hasupper : !row.haslower)
               continue;
            Q side = sign * (sign == 1 ? row.upper : row.lower) - sign * row.constant();
            if (co.size() != 2)
               continue;
            std::set<int> pair;
            bool pack = side == 1;
            for (const auto &a : co) {
               pair.insert(a.first);
               pack = pack && p.binary.count(a.first) && sign * a.second == 1;
            }
            if (pack)
               packing.emplace(pair, i);
            for (const auto &a : co)
               if (p.binary.count(a.first)) {
                  auto it = co.begin();
                  if (it->first == a.first)
                     ++it;
                  int z = a.first, w = it->first;
                  Q ac = sign * it->second, bc = sign * a.second;
                  if (ac > 0 && bc < 0 && side == 0 && p.lower[w] >= 0)
                     gates.emplace(w, Gate{z, i, -bc / ac, absq(ac)});
                  if (!p.binary.count(w))
                     specs[z].push_back({w, i, ac, bc, side});
               }
         }
      }
   }
   void recognize() {
      for (int ri = 0; ri < (int)p.rows.size(); ++ri) {
         const auto &row = p.rows[ri];
         if (!row.equality() || row.affine())
            continue;
         std::set<int> qualities;
         for (const auto &t : row.terms)
            if (t.first.size() == 2)
               qualities.insert(t.first.begin(), t.first.end());
         for (int x : qualities) {
            work.charge(row.terms.size());
            Coef stock;
            bool bad = row.terms.count({x});
            for (const auto &t : row.terms)
               if (t.first.size() == 2 && std::find(t.first.begin(), t.first.end(), x) != t.first.end()) {
                  int j = t.first[0] == x ? t.first[1] : t.first[0];
                  stock[j] += t.second;
                  if (j == x)
                     bad = true;
               }
            // The native adapter supports one stock carrier per conditional event.
            if (bad || stock.size() != 1)
               continue;
            int j = stock.begin()->first;
            if (p.lower[j] < 0)
               continue;
            Q coef = stock.begin()->second;
            int sign = coef > 0 ? 1 : -1;
            for (int ei : equalities[j]) {
               work.charge();
               Record r;
               if (match(ri, x, j, absq(coef), sign, ei, r)) {
                  byquality[x].push_back(records.size());
                  records.push_back(r);
               }
            }
         }
      }
      std::map<int, std::vector<const Group *>> sourcegroups;
      for (const auto &r : records)
         for (const auto &g : r.groups)
            if (g.source >= 0 && g.constant == 0)
               sourcegroups[g.source].push_back(&g);
      for (auto &r : records) {
         bool changed = true;
         while (changed) {
            changed = false;
            for (const Group *gp : sourcegroups[r.quality]) {
               const auto &g = *gp;
               work.charge(g.members.size());
               bool known = true;
               Q kappa = 0, eta = g.gamma;
               for (const auto &a : g.members)
                  if (a.second > 0) {
                     auto it = r.witnesses.find(a.first);
                     if (it == r.witnesses.end()) {
                        known = false;
                        break;
                     }
                     work.add(kappa, Q(a.second * it->second.first));
                     work.add(eta, Q(a.second * it->second.second));
                  }
               if (!known)
                  continue;
               for (const auto &a : g.members)
                  if (a.second < 0 && !r.witnesses.count(a.first)) {
                     work.charge(g.members.size());
                     Q extra = eta;
                     for (const auto &b : g.members)
                        if (b.second < 0 && b.first != a.first)
                           work.add(extra, Q(-b.second * slack[b.first]));
                     work.check(kappa / -a.second);work.check(extra / -a.second);
                     r.witnesses[a.first] = {kappa / -a.second, extra / -a.second};
                     changed = true;
                  }
            }
         }
      }
   }
   std::vector<std::pair<Q, Q>> hulls() {
      std::vector<std::pair<Q, Q>> h;
      for (const auto &r : records)
         h.push_back({p.lower[r.quality], p.upper[r.quality]});
      for (int sweep = 0; sweep < 100; ++sweep) {
         work.charge(h.size());
         auto next = h;
         for (int k = 0; k < (int)records.size(); ++k) {
            const auto &r = records[k];
            bool first = true;
            Q low = 0, high = 0;
            for (const auto &g : r.groups) {
               work.charge(g.members.size());
               bool live = g.constant != 0;
               for (const auto &a : g.members)
                  live = live || (a.second > 0 && p.upper[a.first] > 0);
               if (!live)
                  continue;
               auto bounds = range(g, p.lower, p.upper);
               if (g.source >= 0) {
                  Q lo = p.lower[g.source], hi = p.upper[g.source];
                  for (int parent : byquality[g.source]) {
                     work.charge(g.members.size() + 1);
                     bool known = true;
                     for (const auto &a : g.members)
                        if (a.second > 0 && !records[parent].witnesses.count(a.first))
                           known = false;
                     if (known) {
                        lo = maxq(lo, h[parent].first);
                        hi = minq(hi, h[parent].second);
                     }
                  }
                  Q a = g.factor * lo, b = g.factor * hi;
                  work.check(a);work.check(b);
                  bounds = {minq(a, b), maxq(a, b)};
               }
               low = first ? bounds.first : minq(low, bounds.first);
               high = first ? bounds.second : maxq(high, bounds.second);
               first = false;
            }
            if (!first)
               next[k] = {maxq(h[k].first, low), minq(h[k].second, high)};
         }
         for (const auto &bounds : next) {work.check(bounds.first);work.check(bounds.second);}
         if (next == h)
            break;
         h = next;
      }
      return h;
   }
   Q deficit(int k, const Q &h, int sign, const std::set<int> &ancestors = {}) {
      auto key = std::make_tuple(k, h, sign);
      auto found = deficits.find(key);
      if (found != deficits.end())
         return found->second;
      work.charge();
      const auto &r = records[k];
      Q radius = positive(h - minq(Q(sign * p.boxlower[r.quality]), Q(sign * p.boxupper[r.quality])));
      Q box = radius * r.stockcoef * (p.boxupper[r.stock] + slack[r.stock]);
      if (ancestors.count(k) || ancestors.size() >= 64)
         return box;
      work.charge(ancestors.size() + 1);
      auto visiting = ancestors;
      visiting.insert(k);
      Q d = p.rows[r.mass].error + absq(h * r.scale) * p.rows[r.volume].error + radius * r.beta;
      for (const auto &g : r.groups) {
         work.charge(g.members.size());
         auto bounds = range(g, p.boxlower, p.boxupper);
         Q lo = minq(Q(sign * bounds.first), Q(sign * bounds.second)),
           hi = maxq(Q(sign * bounds.first), Q(sign * bounds.second));
         Q rad = positive(h - lo), excess = positive(hi - h), weight = g.constant;
         for (const auto &a : g.members)
            work.add(weight, Q(a.second * (a.second > 0 ? p.boxupper[a.first] : p.boxlower[a.first])));
         Q incoming = rad * positive(weight);
         if (g.source >= 0 && g.factor != 0)
            for (int parent : byquality[g.source]) {
               work.charge(g.members.size() + 1);
               const auto &witnesses = records[parent].witnesses;
               bool known = true;
               Q kap = 0, eta = 0;
               for (const auto &a : g.members)
                  if (a.second > 0) {
                     auto it = witnesses.find(a.first);
                     if (it == witnesses.end()) {
                        known = false;
                        break;
                     }
                     work.add(kap, Q(a.second * it->second.first));
                     work.add(eta, Q(a.second * it->second.second));
                  } else
                     work.add(eta, Q(-a.second * slack[a.first]));
               if (known) {
                  Q factor = sign * g.factor;
                  Q up = deficit(parent, h / absq(factor), factor > 0 ? 1 : -1, visiting);
                  incoming = minq(incoming, Q(absq(factor) * kap * up + rad * eta));
               }
            }
         d += incoming + excess * g.gamma;
         work.check(d);
      }
      d = minq(box, d);
      deficits.emplace(key, d);
      return d;
   }
   Q inventory(const std::set<int> &targets, const Coef &caps, bool &valid) {
      inventoryaudit.str("");
      inventoryrows.clear();
      std::set<int> used, volumes;
      for (const auto &r : records)
         volumes.insert(r.volume);
      Coef co;
      Q side = 0, error = 0;
      for (int i = 0; i < (int)p.rows.size(); ++i) {
         const auto &row = p.rows[i];
         work.charge(row.terms.size());
         if (volumes.count(i) || !row.affine() || !row.equality())
            continue;
         Coef a = row.linear();
         std::set<int> selected;
         work.charge(2 * targets.size() + a.size());
         for (int j : targets)
            if (a.count(j))
               selected.insert(j);
         if (selected.empty())
            continue;
         Q scale = -1 / a[*selected.begin()];
         for (int j : selected)
            if (used.count(j) || scale * a[j] != -1) {
               valid = false;
               return 0;
            }
         used.insert(selected.begin(), selected.end());
         for (const auto &t : a)
            work.add(co[t.first], Q(scale * t.second));
         inventoryrows.insert(i);
         inventoryaudit << "inventory row=" << i << " scale=" << scale << " allowance=" << absq(scale) * row.error << "\n";
         work.add(side, Q(scale * (row.lower - row.constant())));
         work.add(error, Q(absq(scale) * row.error));
      }
      if (used != targets) {
         valid = false;
         return 0;
      }
      Q value = -side - error;
      work.check(value);
      for (const auto &a : co)
         if (!targets.count(a.first)) {
            Q endpoint = p.boxlower[a.first];
            if (a.second < 0) {
               endpoint = p.boxupper[a.first];
               auto it = caps.find(a.first);
               if (it != caps.end())
                  endpoint = minq(endpoint, it->second);
            }
            inventoryaudit << "inventory term=" << a.first << " coefficient=" << a.second << " endpoint=" << endpoint << "\n";
            work.add(value, Q(a.second * endpoint));
         }
      return value;
   }
   struct Target {
      int record, column, sign;
      Q h, top;
   };
   void networks(const std::vector<Target> &targets, Result &result) {
      std::map<int, std::set<int>> edges;
      for (int k = 0; k < (int)records.size(); ++k)
         for (const auto &g : records[k].groups)
            for (int parent : byquality[g.source]) {
               edges[k].insert(parent);
               edges[parent].insert(k);
            }
      std::set<std::tuple<std::set<int>, Q, int>> attempted;
      for (const auto &seed : targets) {
         std::set<int> component = {seed.record};
         std::vector<int> todo = {seed.record};
         while (!todo.empty()) {
            int k = todo.back();
            todo.pop_back();
            work.charge(edges[k].size());
            for (int v : edges[k])
               if (component.insert(v).second)
                  todo.push_back(v);
         }
         work.charge(component.size());
         if (!attempted.emplace(component, seed.h, seed.sign).second)
            continue;
         std::set<int> qualities;
         for (int k : component)
            qualities.insert(records[k].quality);
         if (qualities.size() != component.size())
            continue;
         bool valid = true;
         Q error = 0;
         std::ostringstream audit;
         audit << "component h=" << seed.h << " sigma=" << seed.sign << " records=" << component.size() << "\n";
         std::map<int, Coef> outgoing;
         std::map<int, std::pair<int, Q>> sinks;
         auto radius = [&](int x) {
            return positive(seed.h - minq(Q(seed.sign * p.boxlower[x]), Q(seed.sign * p.boxupper[x])));
         };
         for (int k : component) {
            const auto &r = records[k];
            audit << "record=" << k << " quality=" << r.quality << " stock=" << r.stock << " stockcoef=" << r.stockcoef << " mass=" << r.mass << " volume=" << r.volume << " scale=" << r.scale << " beta=" << r.beta << " mass_error=" << p.rows[r.mass].error << " volume_error=" << absq(seed.h * r.scale) * p.rows[r.volume].error << " beta_error=" << radius(r.quality) * r.beta << "\n";
            error += p.rows[r.mass].error + absq(seed.h * r.scale) * p.rows[r.volume].error +
                     radius(r.quality) * r.beta;
            work.check(error);
            for (const auto &g : r.groups) {
               work.charge(g.members.size());
               auto bounds = range(g, p.boxlower, p.boxupper);
               Q lo = minq(Q(seed.sign * bounds.first), Q(seed.sign * bounds.second)),
                 hi = maxq(Q(seed.sign * bounds.first), Q(seed.sign * bounds.second));
               Q rad = positive(seed.h - lo), excess = positive(hi - seed.h);
               bool internal = qualities.count(g.source);
               if (internal) {
                  if (g.factor != 1 || g.constant != 0) {
                     valid = false;
                     break;
                  }
                  for (const auto &a : g.members)
                     work.add(outgoing[g.source][a.first], a.second);
               } else if (rad > 0) {
                  valid = false;
                  break;
               }
               audit << "group source=" << g.source << " factor=" << g.factor << " constant=" << g.constant << " internal=" << internal << " radius=" << rad << " excess=" << excess << " gamma=" << g.gamma << " error=" << (excess + (internal ? rad : Q(0))) * g.gamma;
               for (const auto &a : g.members) audit << " member=" << a.first << ":" << a.second;
               audit << "\n";
               work.add(error, Q((excess + (internal ? rad : Q(0))) * g.gamma));
            }
            if (!valid)
               break;
         }
         if (!valid)
            continue;
         for (int k : component) {
            const auto &r = records[k];
            Coef rem;
            rem[r.stock] = r.stockcoef;
            for (const auto &a : outgoing[r.quality])
               work.add(rem[a.first], Q(-a.second));
            for (const auto &a : rem)
               if (a.second != 0) {
                  if (a.second < 0 || sinks.count(a.first)) {
                     valid = false;
                     break;
                  }
                  sinks[a.first] = {r.quality, a.second};
                  audit << "sink=" << a.first << " quality=" << r.quality << " coefficient=" << a.second << " slack_error=" << radius(r.quality) * a.second * slack[a.first] << "\n";
                  work.add(error, Q(radius(r.quality) * a.second * slack[a.first]));
               }
         }
         if (!valid)
            continue;
         std::map<int, Q> gaps;
         work.charge(targets.size());
         for (const auto &t : targets)
            if (component.count(t.record) && t.sign == seed.sign && sinks.count(t.column) &&
                sinks[t.column] == std::make_pair(records[t.record].quality, Q(1)) && seed.h > t.top)
               gaps[t.column] = maxq(gaps[t.column], Q(seed.h - t.top));
         if (gaps.empty())
            continue;
         Q gap = gaps.begin()->second, offsum = 0;
         std::set<int> w;
         for (const auto &a : gaps) {
            gap = minq(gap, a.second);
            audit << "delivery=" << a.first << " gap=" << a.second << " e_w=" << off(a.first) << "\n";
            work.add(offsum, off(a.first));
            w.insert(a.first);
         }
         Q upper = error / gap + offsum;
         Q lower = inventory(w, result.caps, valid);
         work.check(upper);work.check(lower);
         if (valid && lower > upper) {
            result.infeasible = true;
            result.capacity = upper;
            result.demand = lower;
            audit << "g=" << gap << " error=" << error << " offsum=" << offsum << " capacity=" << upper << " demand=" << lower << " margin=" << lower - upper << "\n" << inventoryaudit.str();
            // Retain only premises of this certificate, not the entire model.
            auto &rows = result.auditrows;
            auto &columns = result.auditcolumns;
            work.charge(inventoryrows.size() + component.size());
            rows = inventoryrows;
            std::set<int> members;
            for (int k : component) {
               const auto &r = records[k];
               rows.insert(r.mass);
               rows.insert(r.volume);
               columns.insert(r.quality);
               columns.insert(r.stock);
               members.insert(r.stock);
               for (const auto &g : r.groups) {
                  work.charge(g.members.size() + 1);
                  if (g.source >= 0) columns.insert(g.source);
                  for (const auto &a : g.members) members.insert(a.first);
               }
            }
            std::set<int> literals;
            for (int j : members) {
               work.charge();
               columns.insert(j);
               auto g = gates.find(j);
               if (g != gates.end()) {
                  rows.insert(g->second.row);
                  literals.insert(g->second.literal);
               }
            }
            for (const auto &a : gaps) {
               const auto &g = gates.at(a.first);
               work.charge(specs[g.literal].size());
               for (const auto &spec : specs[g.literal]) rows.insert(spec.row);
            }
            for (const auto &pack : packing) {
               work.charge(pack.first.size());
               if (std::all_of(pack.first.begin(), pack.first.end(),
                               [&](int j) { return literals.count(j); })) {
                  rows.insert(pack.second);
                  audit << "packing row=" << pack.second << "\n";
               }
            }
            for (int i : rows) {
               const auto &row = p.rows[i];
               work.charge(row.terms.size());
               audit << "premise row=" << i << " lower=" << row.haslower << ":" << row.lower << " upper=" << row.hasupper << ":" << row.upper << " error=" << row.error;
               for (const auto &t : row.terms) {
                  audit << " term=" << t.second << ":";
                  for (int j : t.first) {
                     columns.insert(j);
                     audit << j << ",";
                  }
               }
               audit << "\n";
            }
            work.charge(columns.size() + members.size());
            for (int j : columns)
               audit << "box column=" << j << " lower=" << p.boxlower[j] << " upper=" << p.boxupper[j] << " delta=" << p.delta << "\n";
            for (int j : members) {
               auto g = gates.find(j);
               if (g != gates.end())
                  audit << "gate column=" << j << " literal=" << g->second.literal << " row=" << g->second.row << " scale=" << g->second.scale << " capacity=" << g->second.capacity << "\n";
            }
            result.audit = audit.str();
            return;
         }
      }
   }

 public:
   Certifier(Problem &problem, Budget &budget) : p(problem), work(budget) {
      for (const Q &lo : p.boxlower)
         slack.push_back(positive(-lo));
   }
   Result run() {
      index();
      recognize();
      auto hull = hulls();
      Result result;
      result.records = records.size();
      std::vector<Target> targets;
      for (int k = 0; k < (int)records.size(); ++k) {
         const auto &r = records[k];
         for (const auto &w : r.witnesses) {
            auto gate = gates.find(w.first);
            if (gate == gates.end())
               continue;
            for (const auto &spec : specs[gate->second.literal]) {
               work.charge();
               if (spec.quality != r.quality)
                  continue;
               Q h = spec.a > 0 ? hull[k].first : Q(-hull[k].second);
               int sign = spec.a > 0 ? 1 : -1;
               Q top = (spec.side - spec.b + absq(spec.b) * p.delta + p.rows[spec.row].error) / absq(spec.a),
                 gap = h - top;
               if (gap <= 0)
                  continue;
               Q cap = maxq(off(w.first), Q(w.second.first * deficit(k, h, sign) / gap + w.second.second));
               work.check(cap);
               if (cap < p.upper[w.first]) {
                  auto it = result.caps.find(w.first);
                  if (it == result.caps.end() || cap < it->second)
                     result.caps[w.first] = cap;
               }
               targets.push_back({k, w.first, sign, h, top});
            }
         }
      }
      networks(targets, result);
      return result;
   }
};
} // namespace mixfix
#endif
