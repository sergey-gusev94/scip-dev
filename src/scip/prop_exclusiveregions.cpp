/* Budgeted root dual progress from exclusive ball regions. */
#include "scip/prop_exclusiveregions.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/cons_setppc.h"
#include "scip/premise_lp.h"
#include "scip/cons_varbound.h"
#include "scip/exclusive_regions.hpp"
#include "scip/pub_expr.h"
#include "scip/scipdefplugins.h"
#include "scip/solution_adoption.h"
#include "scip/fp_environment.hpp"
#include <cstring>
#include <functional>
#include <limits>
#include <unordered_map>
#if defined(__GLIBC__) && defined(__x86_64__)
#include <gnu/libc-version.h>
#endif
using namespace exclusive_regions;
namespace
{
struct Row
{
   std::map<int, Q> a;
   Q lo = 0, hi = 0, allowlo = 0, allowhi = 0;
   bool haslo = false, hashi = false;
};
struct Member
{
   int selector, root;
   std::vector<int> coords;
   Ball ball;
};
struct Link
{
   int selector;
   Q coefficient, allowance;
};
struct Data
{
   SCIP_Bool enabled = TRUE;
   SCIP_Bool joint = FALSE;
   int jointwork = 20000000;
   bool attempted = false, failed = false, caught = false, copied = false;
   bool published = false;
   double floor = 0, internal = 0;
   int failures = 0;
   int savedrestarts = -1;
   bool restrictedrestarts = false;
   bool restrictedepsilon = false;
   SCIP_EVENTHDLR *event = nullptr;
};
inline void require(bool ok, const char *reason)
{
   if (!ok)
      throw Refusal(reason);
}
inline bool grid_binary(SCIP_VAR *v)
{
   SCIP_VARTYPE type = SCIPvarGetType(v);
   return (type == SCIP_VARTYPE_BINARY || type == SCIP_VARTYPE_INTEGER) &&
          SCIPvarGetImplType(v) == SCIP_IMPLINTTYPE_NONE && SCIPvarGetLbGlobal(v) >= 0 &&
          SCIPvarGetUbGlobal(v) <= 1;
}
inline bool platform_ok()
{
#if defined(__GLIBC__) && defined(__x86_64__)
   const char *version = gnu_get_libc_version();
   return (std::strcmp(version, "2.34") == 0 || std::strcmp(version, "2.39") == 0) &&
          scip_fp::binary64Environment();
#else
   return false;
#endif
}
struct Capture
{
   SCIP *scip;
   Work &work;
   std::vector<SCIP_VAR *> variables;
   std::unordered_map<SCIP_VAR *, int> index;
   std::vector<I> box;
   std::vector<Q> objectives, boundlower;
   std::set<int> binaries;
   std::vector<Row> rows;
   std::vector<Node> nodes;
   std::unordered_map<SCIP_EXPR *, int> expressions;
   std::vector<std::pair<int, Q>> nonlinear;
   Q epsilon, eta;
   Capture(SCIP *s, Work &w) : scip(s), work(w), epsilon(number(SCIPfeastol(s))),
                              eta(epsilon + Q(1) / Q(Int(1) << 50))
   {
      require(platform_ok(), "unverified floating evaluation platform");
      require(epsilon > 0 && epsilon < Q(1) / 4, "feasibility tolerance");
      require(SCIPgetNVars(scip) <= 20000 && SCIPgetNConss(scip) <= 20000, "capture size");
      require(SCIPgetObjsense(scip) == SCIP_OBJSENSE_MINIMIZE && SCIPgetNActivePricers(scip) == 0 &&
                  SCIPgetNActiveBenders(scip) == 0 && !SCIPisReoptEnabled(scip),
              "solve semantics");
      int discrete = 0;
      for (int i = 0; i < SCIPgetNVars(scip); ++i)
      {
         work.poll();
         if (grid_binary(SCIPgetVars(scip)[i]))
            ++discrete;
      }
      require(discrete >= 4, "binary grid");
      require(!SCIPisObjIntegral(scip), "objective-integral cutoff rounding");
      for (int i = 0; i < SCIPgetNVars(scip); ++i)
      {
         work.poll();
         SCIP_VAR *v = SCIPgetVars(scip)[i];
         require(SCIPvarGetStatus(v) == SCIP_VARSTATUS_LOOSE || SCIPvarGetStatus(v) == SCIP_VARSTATUS_COLUMN,
                 "inactive source variable");
         double l = SCIPvarGetLbGlobal(v), u = SCIPvarGetUbGlobal(v);
         require(!SCIPisInfinity(scip, -l) && !SCIPisInfinity(scip, u), "finite source bounds");
         require(std::isfinite(l) && std::isfinite(u) && l <= u, "source bounds");
         variables.push_back(v);
         index[v] = i;
         objectives.push_back(number(SCIPvarGetObj(v)));
         Q el = relative_allowance(number(l), epsilon);
         Q eu = relative_allowance(number(u), epsilon);
         boundlower.push_back(el);
         box.emplace_back(number(l) - el, number(u) + eu);
         if (grid_binary(v))
         {
            require(l >= 0 && u <= 1, "binary bounds");
            binaries.insert(i);
            box.back() = I(-eta, 1 + eta);
         }
         else
            require(SCIPvarGetType(v) == SCIP_VARTYPE_CONTINUOUS, "continuous positions and carriers");
      }
      require(!binaries.empty(), "binary grid");
   }
   int var(SCIP_VAR *v)
   {
      auto i = index.find(v);
      require(i != index.end(), "unmapped aggregated variable");
      return i->second;
   }
   int expression(SCIP_EXPR *e, int depth = 0)
   {
      work.poll();
      require(depth < 128, "expression depth");
      auto old = expressions.find(e);
      if (old != expressions.end())
         return old->second;
      Node n;
      const char *kind = SCIPexprhdlrGetName(SCIPexprGetHdlr(e));
      if (std::strcmp(kind, "var") == 0)
      {
         n.kind = 'v';
         n.variable = var(SCIPgetVarExprVar(e));
      }
      else if (std::strcmp(kind, "val") == 0)
      {
         n.kind = 'k';
         n.value = number(SCIPgetValueExprValue(e));
      }
      else
      {
         int count = SCIPexprGetNChildren(e);
         require(count >= 1 && count <= 1024, "expression arity");
         for (int i = 0; i < count; ++i)
            n.children.push_back(expression(SCIPexprGetChildren(e)[i], depth + 1));
         if (std::strcmp(kind, "sum") == 0)
         {
            n.kind = '+';
            n.value = number(SCIPgetConstantExprSum(e));
            for (int i = 0; i < count; ++i)
            {
               work.poll();
               n.coefficients.push_back(number(SCIPgetCoefsExprSum(e)[i]));
            }
         }
         else if (std::strcmp(kind, "prod") == 0)
         {
            n.kind = '*';
            n.value = number(SCIPgetCoefExprProduct(e));
         }
         else if (std::strcmp(kind, "pow") == 0)
         {
            double p = SCIPgetExponentExprPow(e);
            require(p == 2 || p == -1 || p == -2, "integer square/reciprocal only");
            require(count == 1, "power arity");
            n.kind = '^';
            n.exponent = static_cast<int>(p);
         }
         else
            throw Refusal("expression handler");
      }
      require(nodes.size() < 200000, "expression storage");
      int id = static_cast<int>(nodes.size());
      nodes.push_back(n);
      expressions[e] = id;
      return id;
   }
   void coefficient(Row &r, SCIP_VAR *v, double value)
   {
      work.poll();
      int i = var(v);
      require(r.a.find(i) == r.a.end(), "repeated stored linear column");
      if (value != 0)
         r.a[i] = number(value);
   }
   void sides(Row &r, double lo, double hi, int covering = 0)
   {
      require(!std::isnan(lo) && !std::isnan(hi), "nonfinite side");
      Q magnitude = 0, displacement = 0, substitution = 0;
      Q rowepsilon = number(SCIPepsilon(scip));
      for (const auto &t : r.a)
      {
         work.poll();
         Q m = box[t.first].magnitude(), a = absq(t.second);
         magnitude += a * m;
         displacement += a * relative_allowance(m, epsilon);
         // LP construction can substitute the global lower bound of a loose
         // continuous column and drop its small constant contribution.
         if (!SCIPvarIsIntegral(variables[t.first]))
            substitution += rowepsilon * (a + 1);
      }
      Q error = (Q(2 * r.a.size() + 4) / Q(Int(1) << 50)) * magnitude + Q(1) / Q(Int(1) << 128);
      require(magnitude + error < number(SCIPinfinity(scip)), "clipped linear activity");
      auto allowance = [&](const Q &side, const Q &tail) {
         Q checked = relative_allowance(side, epsilon) + tail;
         Q deleted = rowepsilon + relative_allowance(maxq(absq(side), magnitude), epsilon)
                   + displacement;
         return gridhi(maxq(checked, deleted) + error + substitution);
      };
      r.haslo = !SCIPisInfinity(scip, -lo);
      r.hashi = !SCIPisInfinity(scip, hi);
      if (r.haslo)
      {
         r.lo = number(lo);
         r.allowlo = allowance(r.lo, covering * relative_allowance(1, epsilon));
      }
      if (r.hashi)
      {
         r.hi = number(hi);
         r.allowhi = allowance(r.hi, 0);
      }
      require(r.haslo || r.hashi, "finite row side");
   }
   void readrows()
   {
      require(SCIPpremiseLPChecks(scip), "unsupported affine acceptance settings");
      for (int i = 0; i < SCIPgetNConss(scip); ++i)
      {
         work.poll();
         SCIP_CONS *c = SCIPgetConss(scip)[i];
         if (!SCIPconsIsActive(c) || !SCIPconsIsEnabled(c) || !SCIPconsIsChecked(c) || !SCIPconsIsEnforced(c) || SCIPconsIsLocal(c) ||
             SCIPconsIsModifiable(c) || SCIPconsIsDynamic(c) || SCIPconsIsRemovable(c) ||
             SCIPconsIsDeleted(c))
            continue;
         const char *kind = SCIPconshdlrGetName(SCIPconsGetHdlr(c));
         Row r;
         if (std::strcmp(kind, "linear") == 0)
         {
            int n = SCIPgetNVarsLinear(scip, c);
            require(n <= 20000, "row size");
            const auto *values = SCIPgetValsLinear(scip, c);
            if (!SCIPpremiseRowLPStable(scip, n, values))
               continue;
            for (int k = 0; k < n; ++k)
               coefficient(r, SCIPgetVarsLinear(scip, c)[k], values[k]);
            sides(r, SCIPgetLhsLinear(scip, c), SCIPgetRhsLinear(scip, c));
            rows.push_back(r);
         }
         else if (std::strcmp(kind, "setppc") == 0)
         {
            int n = SCIPgetNVarsSetppc(scip, c);
            require(n <= 20000, "row size");
            SCIP_SETPPCTYPE type = SCIPgetTypeSetppc(scip, c);
            if (type != SCIP_SETPPCTYPE_COVERING && SCIPisFeasLE(scip, 1.0 + 2.0 * SCIPfeastol(scip), 1.0))
               continue;
            for (int k = 0; k < n; ++k)
               coefficient(r, SCIPgetVarsSetppc(scip, c)[k], 1);
            sides(r, type == SCIP_SETPPCTYPE_PACKING ? -SCIPinfinity(scip) : 1,
                  type == SCIP_SETPPCTYPE_COVERING ? SCIPinfinity(scip) : 1,
                  type == SCIP_SETPPCTYPE_COVERING ? n : 0);
            rows.push_back(r);
         }
         else if (std::strcmp(kind, "varbound") == 0)
         {
            double value = SCIPgetVbdcoefVarbound(scip, c);
            if (!SCIPpremiseRowLPStable(scip, 1, &value))
               continue;
            coefficient(r, SCIPgetVarVarbound(scip, c), 1);
            coefficient(r, SCIPgetVbdvarVarbound(scip, c), value);
            sides(r, SCIPgetLhsVarbound(scip, c), SCIPgetRhsVarbound(scip, c));
            rows.push_back(r);
         }
         else if (std::strcmp(kind, "nonlinear") == 0)
         {
            int root = expression(SCIPgetExprNonlinear(c));
            double lo = SCIPgetLhsNonlinear(c), hi = SCIPgetRhsNonlinear(c);
            if (!SCIPisInfinity(scip, hi))
               nonlinear.push_back({root, number(hi)});
            if (!SCIPisInfinity(scip, -lo))
            {
               Node negative;
               negative.kind = '+';
               negative.children = {root};
               negative.coefficients = {Q(-1)};
               require(nodes.size() < 200000, "expression storage");
               int negated = static_cast<int>(nodes.size());
               nodes.push_back(negative);
               nonlinear.push_back({negated, -number(lo)});
            }
         }
      }
   }
   std::set<int> vars(int root)
   {
      std::set<int> result;
      std::vector<int> todo{root};
      std::set<int> seen;
      while (!todo.empty())
      {
         work.poll();
         int i = todo.back();
         todo.pop_back();
         if (!seen.insert(i).second)
            continue;
         const Node &n = nodes[i];
         if (n.kind == 'v')
            result.insert(n.variable);
         else
            todo.insert(todo.end(), n.children.begin(), n.children.end());
      }
      return result;
   }
};
struct Gate
{
   Capture &capture;
   std::vector<std::vector<int>> grid, positions;
   std::vector<std::vector<Member>> members;
   std::vector<std::pair<int, std::set<int>>> one, capacity;
   std::map<int, Link> links;
   std::map<int, std::pair<std::set<int>, Q>> aggregates;
   std::vector<Q> weights;
   Q epigraph = 0;
   // Joint stage report: pair and joint cover bounds before allowances.
   bool jointran = false;
   Q pairbound = 0, jointbound = 0;
   Cover jointcover{0, 0, 0, false};
   double jointseconds = 0;
   size_t jointwork = 0;
   explicit Gate(Capture &c) : capture(c) {}
   void linear_structure()
   {
      auto &c = capture;
      // Establish the complete binary grid before discovering any copy maps.
      for (size_t i = 0; i < c.rows.size(); ++i)
      {
         c.work.poll();
         const Row &r = c.rows[i];
         if (r.a.empty())
            continue;
         bool gridrow = true;
         Q a = r.a.begin()->second;
         std::set<int> variables;
         for (const auto &t : r.a)
         {
            c.work.poll();
            if (!c.binaries.count(t.first) || t.second != a)
            {
               gridrow = false;
               break;
            }
            variables.insert(t.first);
         }
         if (gridrow && a != 0)
         {
            if (r.haslo && r.hashi && r.lo == r.hi && r.lo / a == 1)
            {
               require(Q(r.a.size()) * c.eta + maxq(r.allowlo, r.allowhi) / absq(a) < 1, "one-hot rounding");
               one.push_back({static_cast<int>(i), variables});
            }
            else if ((a > 0 && r.hashi && r.hi / a == 1) || (a < 0 && r.haslo && r.lo / a == 1))
            {
               Q allowance = a > 0 ? r.allowhi : r.allowlo;
               require(Q(r.a.size()) * c.eta + allowance / absq(a) < 1, "capacity rounding");
               capacity.push_back({static_cast<int>(i), variables});
            }
         }
      }
      int n = static_cast<int>(one.size()), K = static_cast<int>(capacity.size());
      require(n >= 2 && K >= n, "nonempty exclusive grid");
      auto partition = [&](const std::vector<std::pair<int, std::set<int>>> &rows)
      {
         std::set<int> seen;
         for (const auto &r : rows)
            for (int z : r.second)
            {
               c.work.poll();
               require(seen.insert(z).second, "ambiguous grid");
            }
         c.work.poll(seen.size());
         return seen == c.binaries;
      };
      require(partition(one) && partition(capacity), "complete grid");
      std::map<int, int> region;
      for (int a = 0; a < K; ++a)
      {
         c.work.poll();
         require(static_cast<int>(capacity[a].second.size()) == n, "capacity height");
         for (int z : capacity[a].second)
         {
            c.work.poll();
            region[z] = a;
         }
      }
      for (const auto &o : one)
      {
         c.work.poll();
         require(static_cast<int>(o.second.size()) == K, "one-hot width");
         std::vector<int> row(K, -1);
         for (int z : o.second)
         {
            c.work.poll();
            int a = region.at(z);
            require(row[a] == -1, "grid intersection");
            row[a] = z;
         }
         grid.push_back(row);
      }
      for (const Row &r : c.rows)
      {
         c.work.poll();
         if (r.a.size() == 2)
         {
            int z = -1, v = -1;
            for (const auto &t : r.a)
            {
               c.work.poll();
               (c.binaries.count(t.first) ? z : v) = t.first;
            }
            if (z >= 0 && v >= 0)
            {
               Q av = r.a.at(v), az = r.a.at(z);
               if (av > 0 && az <= 0 && r.hashi && r.hi == 0)
                  links[v] = {z, -az / av, r.allowhi / av};
               else if (av < 0 && az >= 0 && r.haslo && r.lo == 0)
                  links[v] = {z, -az / av, r.allowlo / (-av)};
            }
         }
         if (r.haslo && r.hashi && r.lo == 0 && r.hi == 0 && r.a.size() > 2)
         {
            // A copy sum has one exceptional coefficient and otherwise its
            // negative. Count the two signs once, rather than try every column.
            Q a = r.a.begin()->second;
            int same = 0, opposite = 0, x = -1, y = -1;
            bool valid = true;
            for (const auto &t : r.a)
            {
               c.work.poll();
               if (t.second == a)
               {
                  ++same;
                  x = t.first;
               }
               else if (t.second == -a)
               {
                  ++opposite;
                  y = t.first;
               }
               else
               {
                  valid = false;
                  break;
               }
            }
            int position = same == 1 ? x : opposite == 1 ? y : -1;
            if (valid && position >= 0 && !c.binaries.count(position))
            {
               std::set<int> copies;
               for (const auto &t : r.a)
               {
                  c.work.poll();
                  if (t.first != position)
                     copies.insert(t.first);
               }
               aggregates[position] = {copies, maxq(r.allowlo, r.allowhi) / absq(a)};
            }
         }
      }
   }
   void geometry()
   {
      auto &c = capture;
      std::map<int, Member> found;
      // Different objects often use the same region expression and boxes.
      // Reuse only an exact, variable-renamed expression identity. This saves
      // interval work without assuming object interchangeability or equal data.
      struct Cached
      {
         Ball ball;
         std::vector<int> roles;
      };
      std::map<std::string, Cached> cache;
      for (const auto &entry : c.nonlinear)
      {
         std::set<int> variables = c.vars(entry.first);
         std::vector<int> selectors;
         for (int v : variables)
         {
            c.work.poll();
            if (c.binaries.count(v))
               selectors.push_back(v);
         }
         if (selectors.size() != 1)
            continue;
         int z = selectors[0];
         std::vector<int> continuous;
         std::map<int, int> roles;
         std::string key = entry.second.str() + ":";
         for (int v : variables)
            if (v != z)
            {
               c.work.poll();
               roles[v] = static_cast<int>(continuous.size());
               continuous.push_back(v);
               key += c.box[v].lo.str() + "," + c.box[v].hi.str() + ";";
            }
         std::map<int, std::string> signatures;
         std::function<std::string(int)> signature = [&](int id)
         {
            c.work.poll();
            auto old = signatures.find(id);
            if (old != signatures.end())
               return old->second;
            const Node &node = c.nodes[id];
            std::string s(1, node.kind);
            if (node.kind == 'v')
               s += node.variable == z ? "z" : std::to_string(roles.at(node.variable));
            else
            {
               s += node.value.str() + "," + std::to_string(node.exponent) + ":";
               for (const Q &q : node.coefficients)
               {
                  c.work.poll();
                  s += q.str() + ",";
               }
               for (int child : node.children)
                  s += "(" + signature(child) + ")";
            }
            require(s.size() <= 1000000, "expression identity storage");
            signatures[id] = s;
            return s;
         };
         key += signature(entry.first);
         auto prior = cache.find(key);
         if (prior != cache.end())
         {
            std::vector<int> coords;
            for (int role : prior->second.roles)
            {
               c.work.poll();
               coords.push_back(continuous.at(role));
            }
            require(!found.count(z), "ambiguous membership");
            found[z] = {z, entry.first, coords, prior->second.ball};
            continue;
         }
         Poly p = expand(c.nodes, entry.first, z, c.work);
         p[{}] -= entry.second;
         if (p[{}] == 0)
            p.erase(Monomial{});
         std::map<int, Q> diagonal;
         std::vector<int> coords;
         for (const auto &t : p)
            if ((c.work.poll(), t.first.size() == 2))
            {
               require(t.first[0] == t.first[1], "isotropic slice");
               diagonal[t.first[0]] = t.second;
            }
         // A band contributes both signed sides. Only its convex ball side
         // supplies an outer region; ignoring the other side relaxes the model.
         if (diagonal.empty())
            continue;
         Q scale = diagonal.begin()->second;
         if (scale <= 0)
            continue;
         std::vector<Q> center;
         for (const auto &t : diagonal)
         {
            c.work.poll();
            require(t.second == scale, "isotropic selected slice");
            coords.push_back(t.first);
            center.push_back(-p[{t.first}] / (2 * scale));
         }
         for (const auto &t : p)
         {
            c.work.poll();
            require(t.first.empty() || (t.first.size() == 1 && diagonal.count(t.first[0])) ||
                        t.first.size() == 2,
                    "foreign selected coordinate");
         }
         Q r2 = -p[{}] / scale;
         for (const Q &x : center)
         {
            c.work.poll();
            r2 += x * x;
         }
         require(r2 >= 0, "nonempty selected slice");
         c.work.poll(c.box.size());
         std::vector<I> box = c.box;
         box[z] = I(1 - c.eta, 1 + c.eta);
         Jet eval = evaluate(c.nodes, entry.first, z, box, c.work);
         Q comparison = (eval.value.magnitude() + eval.error + absq(entry.second)) / Q(Int(1) << 50) +
                        Q(1) / Q(Int(1) << 128);
         Q extra = c.epsilon + eval.error + comparison + c.eta * eval.derivative.magnitude();
         Q radius = sqrtup(r2 + extra / scale);
         require(found.find(z) == found.end(), "ambiguous membership");
         found[z] = {z, entry.first, coords, {center, radius}};
         std::vector<int> coordinateRoles;
         for (int v : coords)
         {
            c.work.poll();
            coordinateRoles.push_back(roles.at(v));
         }
         cache[key] = {{center, radius}, coordinateRoles};
      }
      require(found.size() == c.binaries.size(), "complete selected ball grid");
      for (const auto &line : grid)
      {
         std::vector<Member> mm;
         std::vector<int> pp;
         for (int z : line)
         {
            c.work.poll(found.at(z).coords.size() + 1);
            Member m = found.at(z);
            std::vector<int> pos = m.coords;
            bool copies = true;
            for (int v : m.coords)
            {
               c.work.poll();
               copies = copies && links.count(v) && links[v].selector == z;
            }
            if (copies)
            {
               pos.clear();
               for (int v : m.coords)
               {
                  std::vector<int> candidates;
                  for (const auto &a : aggregates)
                  {
                     c.work.poll();
                     if (a.second.first.count(v))
                        candidates.push_back(a.first);
                  }
                  require(candidates.size() == 1, "copy aggregate map");
                  pos.push_back(candidates[0]);
               }
               std::vector<size_t> order;
               for (size_t k = 0; k < pos.size(); ++k)
               {
                  c.work.poll();
                  order.push_back(k);
               }
               std::sort(order.begin(), order.end(),
                         [&](size_t a, size_t b)
                         {
                            c.work.poll();
                            return pos[a] < pos[b];
                         });
               std::vector<int> sortedpos, sortedcoords;
               std::vector<Q> sortedcenter;
               for (size_t k : order)
               {
                  c.work.poll();
                  sortedpos.push_back(pos[k]);
                  sortedcoords.push_back(m.coords[k]);
                  sortedcenter.push_back(m.ball.center[k]);
               }
               pos = sortedpos;
               m.coords = sortedcoords;
               m.ball.center = sortedcenter;
            }
            if (pp.empty())
               pp = pos;
            require(pp == pos, "common object coordinates");
            mm.push_back(m);
         }
         positions.push_back(pp);
         members.push_back(mm);
      }
      std::set<int> unique;
      size_t d = positions[0].size();
      require(d > 0, "positive dimension");
      for (const auto &p : positions)
      {
         require(p.size() == d, "common coordinate dimension");
         for (int v : p)
         {
            c.work.poll();
            require(unique.insert(v).second, "disjoint object positions");
         }
      }
      for (size_t i = 0; i < members.size(); ++i)
         for (Member &m : members[i])
         {
            c.work.poll(m.coords.size() + 1);
            if (m.coords == positions[i])
               continue;
            Q squared = 0;
            for (size_t k = 0; k < d; ++k)
            {
               c.work.poll();
               auto agg = aggregates.find(positions[i][k]);
               require(agg != aggregates.end(), "full hull aggregation");
               std::set<int> expected;
               for (const Member &other : members[i])
               {
                  c.work.poll();
                  expected.insert(other.coords[k]);
               }
               require(agg->second.first == expected, "complete copy aggregation");
               Q leak = agg->second.second;
               for (int v : expected)
                  if (v != m.coords[k])
                  {
                     c.work.poll();
                     require(links.count(v) && links[v].selector >= 0, "off-copy link");
                     require(SCIPvarGetLbGlobal(c.variables[v]) == 0, "off-copy lower link");
                     leak += maxq(links[v].coefficient * c.eta + links[v].allowance, c.boundlower[v]);
                  }
               squared += leak * leak;
            }
            m.ball.radius += sqrtup(squared);
         }
   }
   void objective()
   {
      auto &c = capture;
      int n = static_cast<int>(positions.size()), d = static_cast<int>(positions[0].size());
      std::map<int, std::pair<int, int>> position;
      for (int i = 0; i < n; ++i)
         for (int k = 0; k < d; ++k)
         {
            c.work.poll();
            position[positions[i][k]] = {i, k};
         }
      // Directed order implications include their presolved acceptance cost.
      std::map<std::pair<int, int>, Q> paths;
      for (const Row &r : c.rows)
         if ((c.work.poll(), r.a.size() == 2))
         {
            auto a = r.a.begin(), b = std::next(a);
            if (!position.count(a->first) || !position.count(b->first) || a->second != -b->second)
               continue;
            if (r.hashi)
            {
               int u = a->second > 0 ? a->first : b->first, v = a->second > 0 ? b->first : a->first;
               Q bound = (r.hi + r.allowhi) / absq(a->second);
               auto key = std::make_pair(u, v);
               if (!paths.count(key) || bound < paths[key])
                  paths[key] = bound;
            }
            if (r.haslo)
            {
               int u = a->second < 0 ? a->first : b->first, v = a->second < 0 ? b->first : a->first;
               Q bound = (-r.lo + r.allowlo) / absq(a->second);
               auto key = std::make_pair(u, v);
               if (!paths.count(key) || bound < paths[key])
                  paths[key] = bound;
            }
         }
      for (const auto &k : position)
         for (const auto &i : position)
            for (const auto &j : position)
            {
               c.work.poll();
               auto ik = std::make_pair(i.first, k.first), kj = std::make_pair(k.first, j.first),
                    ij = std::make_pair(i.first, j.first);
               if (paths.count(ik) && paths.count(kj))
               {
                  Q v = paths[ik] + paths[kj];
                  if (!paths.count(ij) || v < paths[ij])
                     paths[ij] = v;
               }
            }
      std::map<std::tuple<int, int, int>, Q> triples;
      for (size_t t = 0; t < c.variables.size(); ++t)
         if ((c.work.poll(), c.objectives[t] != 0))
         {
            require(c.objectives[t] > 0 && !c.binaries.count(static_cast<int>(t)),
                    "positive carrier objective");
            std::map<std::pair<int, int>, Q> signs;
            int oi = -1, oj = -1, coordinate = -1;
            for (const Row &r : c.rows)
               if ((c.work.poll(), r.a.size() == 3) && r.a.count(static_cast<int>(t)))
               {
                  auto side = [&](bool upper)
                  {
                     if ((upper && !r.hashi) || (!upper && !r.haslo))
                        return;
                     Q factor = upper ? Q(1) : Q(-1);
                     Q at = factor * r.a.at(static_cast<int>(t));
                     if (at >= 0)
                        return;
                     int plus = -1, minus = -1;
                     for (const auto &a : r.a)
                        if (a.first != static_cast<int>(t))
                        {
                           Q v = factor * a.second / (-at);
                           if (v == 1)
                              plus = a.first;
                           else if (v == -1)
                              minus = a.first;
                        }
                     if (plus < 0 || minus < 0 || !position.count(plus) || !position.count(minus))
                        return;
                     auto a = position[plus], b = position[minus];
                     if (a.first == b.first || a.second != b.second)
                        return;
                     int i = std::min(a.first, b.first), j = std::max(a.first, b.first);
                     if (oi >= 0)
                        require(oi == i && oj == j && coordinate == a.second, "shared carrier");
                     oi = i;
                     oj = j;
                     coordinate = a.second;
                     Q allowance = (upper ? Q(r.hi + r.allowhi) : Q(-r.lo + r.allowlo)) / (-at);
                     auto key = std::make_pair(plus, minus);
                     if (!signs.count(key) || allowance < signs[key])
                        signs[key] = allowance;
                  };
                  side(true);
                  side(false);
               }
            require(oi >= 0, "carrier epigraph");
            int a = positions[oi][coordinate], b = positions[oj][coordinate];
            Q allowance = 0;
            for (auto sign : {std::make_pair(a, b), std::make_pair(b, a)})
            {
               Q loss;
               if (signs.count(sign))
                  loss = signs[sign];
               else
               {
                  require(SCIPvarGetLbGlobal(c.variables[t]) >= 0, "nonnegative carrier");
                  require(paths.count(sign), "missing epigraph sign");
                  loss = paths[sign] + c.boundlower[t];
               }
               allowance = maxq(allowance, loss);
            }
            epigraph += c.objectives[t] * allowance;
            auto triple = std::make_tuple(oi, oj, coordinate);
            require(!triples.count(triple), "duplicate pair carrier");
            triples[triple] = c.objectives[t];
         }
      require(triples.size() == static_cast<size_t>(n * (n - 1) / 2 * d), "complete objective pair graph");
      for (int k = 0; k < d; ++k)
      {
         auto t = std::make_tuple(0, 1, k);
         require(triples.count(t), "coordinate weights");
         weights.push_back(triples[t]);
      }
      for (const auto &t : triples)
      {
         c.work.poll();
         require(t.second == weights[std::get<2>(t.first)], "uniform pair weights");
      }
   }
   // The joint stage has its own deterministic work budget. Running out of it
   // keeps the cover bound reached so far, and the pair bound is retained.
   static constexpr double jointbackstop = 5.0;
   static constexpr int jointiterations = 64;
   Q floor(bool joint, size_t jointunits)
   {
      linear_structure();
      geometry();
      objective();
      auto &c = capture;
      int K = static_cast<int>(capacity.size());
      require(static_cast<size_t>(K) * K * (64 + 64 * weights.size()) <= 16 * 1024 * 1024, "pair storage");
      std::vector<Ball> balls;
      for (int a = 0; a < K; ++a)
      {
         c.work.poll();
         Ball ball = members[0][a].ball;
         for (size_t i = 1; i < members.size(); ++i)
         {
            Q norm = 0;
            for (size_t k = 0; k < weights.size(); ++k)
            {
               c.work.poll();
               norm += (members[i][a].ball.center[k] - ball.center[k]) *
                       (members[i][a].ball.center[k] - ball.center[k]);
            }
            ball.radius = maxq(ball.radius, members[i][a].ball.radius + sqrtup(norm));
         }
         Q gap = 0;
         for (size_t k = 0; k < weights.size(); ++k)
         {
            c.work.poll();
            Q lo = c.box[positions[0][k]].lo, hi = c.box[positions[0][k]].hi;
            for (const auto &p : positions)
            {
               c.work.poll();
               lo = minq(lo, c.box[p[k]].lo);
               hi = maxq(hi, c.box[p[k]].hi);
            }
            Q z = maxq(lo, minq(hi, ball.center[k]));
            gap += (z - ball.center[k]) * (z - ball.center[k]);
         }
         require(gap <= ball.radius * ball.radius, "empty candidate region");
         balls.push_back(ball);
      }
      std::vector<std::vector<Q>> costs(K, std::vector<Q>(K));
      bool positive = false;
      for (int a = 0; a < K; ++a)
         for (int b = a + 1; b < K; ++b)
         {
            c.work.poll();
            costs[a][b] = costs[b][a] = pairfloor(balls[a], balls[b], weights, c.work);
            positive = positive || costs[a][b] > 0;
         }
      require(positive, "zero pair information");
      int n = static_cast<int>(members.size());
      pairbound = subsetfloor(costs, n, c.work).floor;
      Q bound = pairbound;
      if (joint)
      {
         auto started = std::chrono::steady_clock::now();
         jointran = true;
         Work work(jointbackstop, jointunits);
         size_t d = weights.size();
         std::vector<std::vector<std::vector<double>>> edges;
         Leaf leaf = [&](const std::vector<int> &T)
         {
            std::vector<Ball> chosen;
            std::vector<std::vector<std::vector<double>>> start(T.size(), std::vector<std::vector<double>>(T.size()));
            for (size_t i = 0; i < T.size(); ++i)
            {
               work.poll(d);
               chosen.push_back(balls[T[i]]);
               for (size_t j = i + 1; j < T.size(); ++j)
                  start[i][j] = edges[T[i]][T[j]];
            }
            return jointrefine(chosen, weights, start, jointiterations, work);
         };
         // A refusal or exhausted budget anywhere in the stage leaves the pair
         // bound in place; the pair directions are recomputed on the joint budget.
         try
         {
            edges.assign(K, std::vector<std::vector<double>>(K));
            for (int a = 0; a < K; ++a)
               for (int b = a + 1; b < K; ++b)
               {
                  work.poll();
                  std::vector<Q> s;
                  pairfloor(balls[a], balls[b], weights, work, &s);
                  for (const Q &v : s)
                     edges[a][b].push_back(v.convert_to<double>());
               }
            jointcover = subsetfloor(costs, n, work, leaf);
            jointbound = jointcover.floor;
            bound = maxq(bound, jointbound);
         }
         catch (const Refusal &)
         {
         }
         catch (const std::bad_alloc &)
         {
         }
         jointwork = work.count;
         auto elapsed = std::chrono::steady_clock::now() - started;
         jointseconds = std::chrono::duration<double>(elapsed).count();
         // The joint stage has its own clock; do not charge its time to the outer budget.
         c.work.end += elapsed;
      }
      return bound - epigraph;
   }
};
static SCIP_DECL_EVENTEXEC(eventExecExclusiveRegions)
{
   auto *data = reinterpret_cast<Data *>(SCIPeventhdlrGetData(eventhdlr));
   if (data->published && !data->failed)
   {
      SCIP_SOL *sol = SCIPgetBestSol(scip);
      if (sol && SCIPgetSolOrigObj(scip, sol) < data->floor)
      {
         ++data->failures;
         data->failed = true;
         SCIPwarningMessage(
             scip,
             "exclusive-region-points: later incumbent %.17g below published bound %.17g; contract failure\n",
             SCIPgetSolOrigObj(scip, sol), data->floor);
         SCIPinfoMessage(scip, nullptr, "[exclusive-region-points] contract_failures=%d later_incumbent=1\n",
                         data->failures);
         SCIPmarkBoundAuditFailed(scip);
         return SCIP_OKAY;
      }
      // BESTSOLFOUND runs before the native cutoff bound is changed. A paid
      // bound must never close this gap. Its epsilon remains fixed until teardown.
      if (sol && (SCIPisObjIntegral(scip) || SCIPisGE(scip, data->internal, SCIPgetSolTransObj(scip, sol))))
      {
         data->failed = true;
         SCIPwarningMessage(
             scip, "exclusive-region-points: refusing a paid-bound completion before cutoff update\n");
         SCIPmarkBoundAuditFailed(scip);
         return SCIP_INVALIDDATA;
      }
   }
   return SCIP_OKAY;
}
static SCIP_DECL_PROPINITSOL(propInitsolExclusiveRegions)
{
   auto *data = reinterpret_cast<Data *>(SCIPpropGetData(prop));
   if (SCIPgetNRuns(scip) <= 1)
   {
      data->attempted = false;
      data->failed = false;
      data->published = false;
      data->failures = 0;
   }
   if (data->enabled && !data->copied && SCIPgetSubscipDepth(scip) == 0)
   {
      SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_BESTSOLFOUND, data->event, nullptr, nullptr));
      data->caught = true;
   }
   return SCIP_OKAY;
}
static SCIP_DECL_PROPEXITSOL(propExitsolExclusiveRegions)
{
   auto *data = reinterpret_cast<Data *>(SCIPpropGetData(prop));
   if (data->caught)
   {
      SCIP_CALL(SCIPdropEvent(scip, SCIP_EVENTTYPE_BESTSOLFOUND, data->event, nullptr, -1));
      data->caught = false;
   }
   if (data->restrictedepsilon)
   {
      SCIP_CALL(SCIPunfixParam(scip, "numerics/epsilon"));
      data->restrictedepsilon = false;
   }
   if (data->restrictedrestarts)
   {
      SCIP_CALL(SCIPsetIntParam(scip, "presolving/maxrestarts", data->savedrestarts));
      data->restrictedrestarts = false;
   }
   // A caller can explicitly force a restart despite maxrestarts=0. Never
   // transfer a tolerance-paid certificate into another presolve acceptance set.
   if (restart && data->published)
   {
      SCIPerrorMessage("exclusive-region-points: an explicit restart after publication is unsupported\n");
      return SCIP_INVALIDCALL;
   }
   return SCIP_OKAY;
}
static SCIP_DECL_PROPFREE(propFreeExclusiveRegions)
{
   auto *data = reinterpret_cast<Data *>(SCIPpropGetData(prop));
   SCIPeventhdlrSetData(data->event, nullptr);
   delete data;
   SCIPpropSetData(prop, nullptr);
   return SCIP_OKAY;
}
static SCIP_DECL_PROPCOPY(propCopyExclusiveRegions)
{
   SCIP_CALL(SCIPincludePropExclusiveRegions(scip));
   auto *data = reinterpret_cast<Data *>(SCIPpropGetData(SCIPfindProp(scip, "exclusiveregions")));
   data->copied = true;
   return SCIP_OKAY;
}
static SCIP_DECL_PROPEXEC(propExecExclusiveRegions)
{
   auto *data = reinterpret_cast<Data *>(SCIPpropGetData(prop));
   *result = SCIP_DIDNOTRUN;
   if (!data->enabled || data->attempted || data->failed || data->copied)
      return SCIP_OKAY;
   if (SCIPgetStage(scip) != SCIP_STAGE_SOLVING || SCIPgetDepth(scip) != 0 || SCIPgetSubscipDepth(scip) > 0 ||
       SCIPinProbing(scip) || SCIPisStopped(scip))
      return SCIP_OKAY;
   data->attempted = true;
   auto started = std::chrono::steady_clock::now();
   bool applicable = false, acted = false;
   struct
   {
      bool ran = false, raised = false, complete = false;
      double pair = 0, joint = 0, seconds = 0;
      int leaves = 0, expansions = 0;
      size_t work = 0;
   } joint;
   try
   {
      SCIP_Real limit = 0;
      SCIP_CALL(SCIPgetRealParam(scip, "limits/time", &limit));
      require(limit > 0, "positive solve limit");
      Work work(5.0);
      Capture capture(scip, work);
      capture.readrows();
      Gate gate(capture);
      Q floor = gate.floor(data->joint, static_cast<size_t>(data->jointwork));
      if (gate.jointran)
      {
         joint.ran = true;
         joint.raised = gate.jointbound > gate.pairbound;
         joint.complete = gate.jointcover.complete;
         joint.pair = gate.pairbound.convert_to<double>();
         joint.joint = gate.jointbound.convert_to<double>();
         joint.seconds = gate.jointseconds;
         joint.leaves = gate.jointcover.leaves;
         joint.expansions = gate.jointcover.expansions;
         joint.work = gate.jointwork;
      }
      Q magnitude = 0;
      for (size_t i = 0; i < capture.objectives.size(); ++i)
      {
         work.poll();
         magnitude += absq(capture.objectives[i]) * capture.box[i].magnitude();
      }
      Q operations = 2 * capture.objectives.size() + 8;
      Q roundoff = operations / Q(Int(1) << 50);
      require(roundoff < Q(1) / 4, "objective summation error");
      floor -= roundoff * magnitude / (1 - roundoff) + operations / Q(Int(1) << 1074);
      // Keep a strict margin from native epsilon pruning for every future
      // accepted incumbent, not just the incumbent present at publication.
      floor -= 2 * number(SCIPepsilon(scip));
      require(floor > 0, "positive certificate");
      applicable = true;
      Q external = number(SCIPgetTransObjscale(scip)) * (floor + number(SCIPgetTransObjoffset(scip))) +
                   number(SCIPgetOrigObjoffset(scip));
      double internal = down(floor);
      double reported = SCIPretransformObj(scip, internal);
      for (int i = 0; number(reported) > external && i < 16; ++i)
      {
         internal = std::nextafter(internal, -INFINITY);
         reported = SCIPretransformObj(scip, internal);
      }
      require(number(internal) <= floor && number(reported) <= external, "outward objective conversion");
      require(!SCIPisInfinity(scip, std::abs(internal)) && !SCIPisInfinity(scip, std::abs(reported)),
              "finite native objective bound");
      SCIP_SOL *sol = SCIPgetBestSol(scip);
      require(!sol || reported <= SCIPgetSolOrigObj(scip, sol), "bound exceeds incumbent");
      require(!SCIPisGE(scip, internal, SCIPgetCutoffbound(scip)), "paid bound near cutoff");
      // No external-to-internal round trip: internal is already rounded down.
      if (internal > SCIPgetNodeLowerbound(scip, SCIPgetCurrentNode(scip)))
      {
         // The proof uses this presolved model. Restrict only admitted solves
         // to one tree and restore the caller's setting on exit. Refusals and
         // the disabled path leave every parameter unchanged.
         SCIP_CALL(SCIPgetIntParam(scip, "presolving/maxrestarts", &data->savedrestarts));
         require(data->savedrestarts == 0 || !SCIPisParamFixed(scip, "presolving/maxrestarts"),
                 "fixed restart parameter");
         // Native pruning can run before this propagator or any new incumbent
         // event after an interrupt. Keep the comparison setting fixed for the
         // entire installed-bound lifetime, including interrupted solves.
         if (!SCIPisParamFixed(scip, "numerics/epsilon"))
         {
            require(SCIPfixParam(scip, "numerics/epsilon") == SCIP_OKAY, "cannot fix objective epsilon");
            data->restrictedepsilon = true;
         }
         if (data->savedrestarts != 0)
         {
            SCIP_CALL(SCIPsetIntParam(scip, "presolving/maxrestarts", 0));
            data->restrictedrestarts = true;
         }
         SCIP_CALL(SCIPupdateNodeLowerbound(scip, SCIPgetCurrentNode(scip), internal));
         data->floor = reported;
         data->internal = internal;
         data->published = true;
         acted = true;
         SCIPinfoMessage(scip, nullptr, "[exclusive-region-points] published_bound=%.17g transformed=%.17g\n",
                         reported, internal);
      }
   }
   catch (const Refusal &reason)
   {
      SCIPinfoMessage(scip, nullptr, "[exclusive-region-points] refusal=%s\n", reason.what());
   }
   catch (const std::bad_alloc &)
   { /* No model mutation preceded certification. */
   }
   if (joint.ran)
   {
      SCIPinfoMessage(scip, nullptr,
                      "[exclusive-region-points] joint pair_cover=%.17g joint_cover=%.17g leaves=%d "
                      "expansions=%d complete=%d work=%zu\n",
                      joint.pair, joint.joint, joint.leaves, joint.expansions, joint.complete ? 1 : 0, joint.work);
      SCIPinfoMessage(scip, nullptr,
                      "[feature] name=exclusive-region-joint applicable=1 acted=%d seconds=%.9f\n",
                      acted && joint.raised ? 1 : 0, joint.seconds);
   }
   else if (data->joint)
      SCIPinfoMessage(scip, nullptr,
                      "[feature] name=exclusive-region-joint applicable=0 acted=0 seconds=0.000000000\n");
   double seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - started).count();
   SCIPinfoMessage(scip, nullptr,
                   "[feature] name=exclusive-region-points applicable=%d acted=%d seconds=%.9f\n",
                   applicable ? 1 : 0, acted ? 1 : 0, seconds);
   return SCIP_OKAY;
}
} // namespace
extern "C" SCIP_RETCODE SCIPincludePropExclusiveRegions(SCIP *scip)
{
   auto *data = new Data;
   SCIP_PROP *prop = nullptr;
   SCIP_CALL(SCIPincludeEventhdlrBasic(scip, &data->event, "exclusiveregions",
                                       "audit later incumbents against a published exclusive-region floor",
                                       eventExecExclusiveRegions,
                                       reinterpret_cast<SCIP_EVENTHDLRDATA *>(data)));
   SCIP_CALL(SCIPincludePropBasic(scip, &prop, "exclusiveregions",
                                  "budgeted pair-floor dual progress on exclusive ball regions", 1000000, 0,
                                  FALSE, SCIP_PROPTIMING_BEFORELP, propExecExclusiveRegions,
                                  reinterpret_cast<SCIP_PROPDATA *>(data)));
   SCIP_CALL(SCIPsetPropFree(scip, prop, propFreeExclusiveRegions));
   SCIP_CALL(SCIPsetPropCopy(scip, prop, propCopyExclusiveRegions));
   SCIP_CALL(SCIPsetPropInitsol(scip, prop, propInitsolExclusiveRegions));
   SCIP_CALL(SCIPsetPropExitsol(scip, prop, propExitsolExclusiveRegions));
   SCIP_CALL(SCIPaddBoolParam(scip, "presolving/exclusiveregions/enabled",
                              "enable budgeted root dual progress from exclusive ball regions",
                              &data->enabled, FALSE, TRUE, nullptr, nullptr));
   SCIP_CALL(SCIPaddBoolParam(scip, "presolving/exclusiveregions/joint",
                              "strengthen occupied-set leaves with joint certificates over all their pairs",
                              &data->joint, FALSE, FALSE, nullptr, nullptr));
   SCIP_CALL(SCIPaddIntParam(scip, "presolving/exclusiveregions/jointwork",
                             "deterministic work-unit limit of the joint stage",
                             &data->jointwork, TRUE, 20000000, 0, std::numeric_limits<int>::max(), nullptr, nullptr));
   return SCIP_OKAY;
}
