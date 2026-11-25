/* Nuclear reload peaking bound: original stored rows, three reload grammars,
 * and containing native acceptance allowances. */
#include "scip/fp_environment.hpp"
#include "scip/presol_nuclear.h"
#include "scip/nuclear_certificate.hpp"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/interrupt.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"
#include "scip/solution_adoption.h"
#include "lpi/lpi.h"
#include <deque>
#include <memory>
#include <set>
#include <string>
#include <unordered_map>
using namespace nuclear;
namespace
{
constexpr int MAXV = 32768, MAXR = 32768;
constexpr int MAXCAPTUREVISITS = 1000000;
constexpr int MAXSCREENWORK = MAXCAPTUREVISITS + MAXR;
struct Expansion
{
   Poly p, major;
   int count = 1;
   Q amp = 1;
};
struct Context
{
   SCIP *scip;
   Work work;
   Profile profile;
   Data data;
   std::vector<Row> rows;
   std::unordered_map<SCIP_VAR *, int> index;
   std::vector<SCIP_VAR *> vars;
   std::vector<bool> binary;
   std::map<int, int> aliases;
   std::map<int, Row *> alias_rows;
   std::set<int> alias_roots;
   std::map<int, std::vector<Row *>> linear_in, all_linear_in;
   std::map<Key, std::vector<Row *>> product_in;
   std::map<int, std::set<Key>> products_of;
   uint64_t terms = 0;
   explicit Context(SCIP *s) : scip(s)
   {
      work.owner = s;
      work.clock = [](void *p)
      {
         SCIP *s = static_cast<SCIP *>(p);
         /* The recognizer runs before the problem is transformed. Upstream SCIPisStopped() then reads the
          * primal and dual bounds of the transformed problem when limits/primal or limits/dual is set, which
          * do not exist yet (a null dereference in release builds), and with a stored solution it calls
          * SCIPgetGap() before the stages that allow it.
          * Until presolving starts, only the interrupt flags are read; the deadline still bounds the work. */
         bool stopped = SCIPgetStage(s) >= SCIP_STAGE_PRESOLVING && SCIPgetStage(s) <= SCIP_STAGE_SOLVED
                            ? SCIPisStopped(s)
                            : SCIPisSolveInterrupted(s) || SCIPinterrupted();
         return stopped ? 1e100 : SCIPgetSolvingTime(s);
      };
      double limit;
      require(SCIPgetRealParam(s, "limits/time", &limit) == SCIP_OKAY, "time limit");
      work.deadline = limit;
      Q factor = 1;
      for (int i = 0; i < 8; i++)
         factor *= 1 - profile.unit;
      profile.threshold = up((number(SCIPfeastol(s)) + number(SCIPepsilon(s)) + number(1e-15)) / factor);
      require(profile.threshold < Q(1) / 8, "feasibility threshold");
   }
   int varid(SCIP_VAR *v)
   {
      auto i = index.find(v);
      require(i != index.end(), "foreign variable");
      return i->second;
   }
   static bool hasVariables(const Poly &p)
   {
      for (auto &t : p)
         if (degree(t.first))
            return true;
      return false;
   }
   void scalar(const Q &x)
   {
      require(x == 0 || (absq(x) >= Q(1) / (Int(1) << 500) && absq(x) <= number(1e20)), "scalar range");
   }
   Expansion expand(SCIP_EXPR *expr, int depth = 0)
   {
      work.charge();
      work.expansion();
      require(depth <= 512 && ++work.visits <= MAXCAPTUREVISITS, "expression depth/visits");
      Expansion out;
      const char *name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
      int n = SCIPexprGetNChildren(expr);
      SCIP_EXPR **children = SCIPexprGetChildren(expr);
      require(n >= 0 && n <= 1024, "expression arity");
      if (!std::strcmp(name, "var"))
      {
         int v = varid(SCIPgetVarExprVar(expr));
         out.p[linear(v)] = 1;
         work.expansion(2);
         out.major = out.p;
      }
      else if (!std::strcmp(name, "val"))
      {
         Q value = number(SCIPgetValueExprValue(expr));
         scalar(value);
         if (value != 0)
         {
            work.expansion(2);
            out.p[{-1, -1}] = value;
            out.major[{-1, -1}] = absq(value);
         }
         out.amp = maxq(1, absq(value));
      }
      else if (!std::strcmp(name, "sum"))
      {
         Q constant = number(SCIPgetConstantExprSum(expr));
         scalar(constant);
         add(out.p, {-1, -1}, constant, work);
         add(out.major, {-1, -1}, absq(constant), work);
         for (int i = 0; i < n; i++)
         {
            Expansion child = expand(children[i], depth + 1);
            work.expansion(2); // scalar conversion and amplification update
            Q coef = number(SCIPgetCoefsExprSum(expr)[i]);
            scalar(coef);
            merge(out.p, child.p, coef, work);
            merge(out.major, child.major, absq(coef), work);
            out.count += child.count + 2;
            out.amp = maxq(out.amp, child.amp * maxq(1, absq(coef)));
         }
      }
      else if (!std::strcmp(name, "prod"))
      {
         Q coefficient = number(SCIPgetCoefExprProduct(expr));
         scalar(coefficient);
         work.expansion(2);
         out.p[{-1, -1}] = coefficient;
         out.major[{-1, -1}] = absq(coefficient);
         out.amp = maxq(1, absq(coefficient));
         for (int i = 0; i < n; i++)
         {
            Expansion child = expand(children[i], depth + 1);
            if (hasVariables(out.p) && hasVariables(child.p))
               require(out.p.size() == 1 && child.p.size() == 1, "product of sums");
            out.p = multiply(out.p, child.p, work);
            out.major = multiply(out.major, child.major, work);
            out.count += child.count + 2;
            out.amp *= child.amp;
            if (!hasVariables(out.p))
            {
               Q c = out.p.empty() ? Q(0) : out.p.begin()->second;
               scalar(c);
               require(number(c.convert_to<double>()) == c, "inexact constant program");
            }
         }
      }
      else
         throw Refuse("unsupported expression");
      if (!hasVariables(out.p))
      {
         Q c = out.p.empty() ? Q(0) : out.p.begin()->second;
         scalar(c);
         require(number(c.convert_to<double>()) == c, "inexact constant program");
      }
      work.expansion(out.p.size() + out.major.size());
      static const Q minimum = Q(1) / (Int(1) << 500);
      for (auto &term : out.major)
         require(term.second == 0 || term.second >= minimum, "tiny scalar monomial");
      require(out.amp <= Q(1e20), "scalar amplification");
      return out;
   }
   template <class T> static T unique(const std::vector<T> &v)
   {
      require(v.size() == 1, "ambiguous/missing witness");
      return v.front();
   }
   Poly normalized(const Row &r)
   {
      require(r.rhs != 0, "normalization side");
      Poly p;
      for (auto &t : r.terms)
      {
         Q c = checked(t.second / r.rhs);
         require(dyadic(c), "nondyadic normalization");
         p.emplace(t.first, c);
      }
      return p;
   }
   Row *exactRow(const Poly &wanted)
   {
      require(!wanted.empty(), "empty witness");
      Key first = wanted.begin()->first;
      const auto &candidates = degree(first) == 1 ? linear_in[first.first] : product_in[first];
      std::vector<Row *> found;
      for (Row *r : candidates)
      {
         work.charge(r->terms.size());
         if (!r->equality || r->rhs == 0 || r->terms.size() != wanted.size())
            continue;
         bool same = true;
         for (auto &t : wanted)
         {
            auto i = r->terms.find(t.first);
            if (i == r->terms.end() || i->second != t.second * r->rhs)
            {
               same = false;
               break;
            }
         }
         if (same)
            found.push_back(r);
      }
      return unique(found);
   }
   void nonselector(int v)
   {
      require(!aliases.count(v) && !alias_roots.count(v), "selector alias in nonselector role");
   }
   void physical(int v)
   {
      nonselector(v);
      require(v >= 0 && v < int(vars.size()) && std::isfinite(data.lower[v]) && data.lower[v] >= 0 &&
                  !SCIPisInfinity(scip, data.lower[v]),
              "physical domain");
   }
   void screenBilinearEquality(SCIP_CONS **constraints, int nr)
   {
      // Every supported formulation needs bilinear burn/eigen equalities.
      // Reject affine-equality epigraph models before exact row expansion.
      // Independent limits cover the full capture's visit allowance; they
      // debit neither its work allowance nor its acceptance expression count.
      int remaining = MAXSCREENWORK;
      std::set<SCIP_EXPR *> seen;
      std::deque<SCIP_EXPR *> pending;
      int references = 0;
      auto push = [&](SCIP_EXPR *expr)
      {
         // Every inspected reference would cause an uncached expand() call.
         require(++references <= MAXCAPTUREVISITS, "bilinear screen references");
         if (references % 1024 == 0 && work.clock)
            require(work.clock(work.owner) < work.deadline, "deadline");
         if (seen.insert(expr).second)
         {
            require(seen.size() <= MAXCAPTUREVISITS, "bilinear screen visits");
            pending.push_back(expr);
         }
      };
      for (int i = 0; i < nr; ++i)
      {
         require(--remaining >= 0, "bilinear screen budget");
         SCIP_CONS *cons = constraints[i];
         if (std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)), "nonlinear"))
            continue;
         double lhs = SCIPgetLhsNonlinear(cons), rhs = SCIPgetRhsNonlinear(cons);
         if (lhs != rhs || !std::isfinite(lhs) || SCIPisInfinity(scip, std::fabs(lhs)))
            continue;
         push(SCIPgetExprNonlinear(cons));
      }
      // Breadth first across rows: unrelated deep rows do not starve a
      // bilinear row that appears later in the stored model. Distinct queued
      // nodes are a subset of the full capture's expression visits.
      while (!pending.empty())
      {
         require(--remaining >= 0, "bilinear screen budget");
         SCIP_EXPR *expr = pending.front();
         pending.pop_front();
         if (!std::strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(expr)), "prod") &&
             SCIPexprGetNChildren(expr) >= 2)
            return;
         int n = SCIPexprGetNChildren(expr);
         require(n >= 0 && n <= 1024, "bilinear screen arity");
         SCIP_EXPR **children = SCIPexprGetChildren(expr);
         for (int j = 0; j < n; ++j)
            push(children[j]);
      }
      throw Refuse("no bilinear equality");
   }
   void acquire()
   {
      require(SCIPgetNActivePricers(scip) == 0, "active pricing");
      int nv = SCIPgetNOrigVars(scip), nr = SCIPgetNOrigConss(scip);
      require(nv > 0 && nv <= MAXV && nr > 0 && nr <= MAXR, "dimensions");
      require(SCIPgetObjsense(scip) == SCIP_OBJSENSE_MINIMIZE && SCIPgetOrigObjoffset(scip) == 0 &&
                  SCIPgetOrigObjscale(scip) == 1,
              "objective");
      SCIP_VAR **original = SCIPgetOrigVars(scip);
      vars.assign(original, original + nv);
      data.lower.resize(nv);
      binary.resize(nv);
      rows.reserve(nr);
      for (int i = 0; i < nv; i++)
      {
         work.charge();
         require(SCIPvarIsOriginal(vars[i]), "original variable");
         index[vars[i]] = i;
         data.lower[i] = SCIPvarGetLbOriginal(vars[i]);
         double ub = SCIPvarGetUbOriginal(vars[i]);
         binary[i] = (SCIPvarGetType(vars[i]) == SCIP_VARTYPE_BINARY ||
                      SCIPvarGetType(vars[i]) == SCIP_VARTYPE_INTEGER) &&
                     data.lower[i] == 0 && ub == 1;
         double obj = SCIPvarGetObj(vars[i]);
         if (obj != 0)
         {
            require(obj == -1 && data.target < 0, "single negative objective");
            data.target = i;
         }
      }
      require(data.target >= 0, "objective carrier");
      // Capture every original row after the objective and dimension screens.
      SCIP_CONS **constraints = SCIPgetOrigConss(scip);
      screenBilinearEquality(constraints, nr);
      for (int i = 0; i < nr; i++)
      {
         SCIP_CONS *cons = constraints[i];
         work.charge();
         require(SCIPconsIsOriginal(cons) && SCIPconsIsGlobal(cons) && SCIPconsIsInProb(cons) &&
                     SCIPconsIsEnforced(cons) && SCIPconsIsChecked(cons) && !SCIPconsIsModifiable(cons),
                 "constraint authority");
         const char *name = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
         Expansion ex;
         double lo, hi;
         bool islinear = false;
         if (!std::strcmp(name, "linear"))
         {
            islinear = true;
            int n = SCIPgetNVarsLinear(scip, cons);
            require(n <= 1024, "linear arity");
            SCIP_VAR **vs = SCIPgetVarsLinear(scip, cons);
            SCIP_Real *cs = SCIPgetValsLinear(scip, cons);
            for (int j = 0; j < n; j++)
            {
               Q c = number(cs[j]);
               scalar(c);
               add(ex.p, linear(varid(vs[j])), c, work);
               add(ex.major, linear(varid(vs[j])), absq(c), work);
               ex.count += 3;
               ex.amp = maxq(ex.amp, absq(c));
            }
            lo = SCIPgetLhsLinear(scip, cons);
            hi = SCIPgetRhsLinear(scip, cons);
         }
         else if (!std::strcmp(name, "nonlinear"))
         {
            ex = expand(SCIPgetExprNonlinear(cons));
            lo = SCIPgetLhsNonlinear(cons);
            hi = SCIPgetRhsNonlinear(cons);
         }
         else
            throw Refuse("unsupported constraint");
         require(std::isfinite(lo) && std::isfinite(hi) && lo <= hi, "row sides");
         bool equality = lo == hi;
         require(equality || SCIPisInfinity(scip, -lo) || SCIPisInfinity(scip, hi), "ranged row");
         bool flip = !equality && SCIPisInfinity(scip, hi);
         double side = flip ? lo : hi;
         require(!SCIPisInfinity(scip, std::fabs(side)), "infinite witness side");
         Q constant = 0;
         auto ct = ex.p.find({-1, -1});
         if (ct != ex.p.end())
         {
            constant = ct->second;
            ex.p.erase(ct);
         }
         Row row;
         row.terms = std::move(ex.p);
         row.rhs = number(side) - constant;
         row.equality = equality;
         row.count = ex.count + 1;
         row.amp = ex.amp;
         row.islinear = islinear;
         if (flip)
         {
            for (auto &t : row.terms)
               t.second = -t.second;
            row.rhs = -row.rhs;
         }
         add(ex.major, {-1, -1}, absq(number(side)), work);
         work.expansion(ex.major.size());
         profile.allowance(row, ex.major, number(side));
         terms += row.terms.size() + ex.major.size();
         require(terms <= 500000 && terms * 256 + uint64_t(nv) * 512 <= 128 * 1024 * 1024, "capture memory");
         rows.push_back(std::move(row));
      }
      std::set<Row *> alias_set;
      for (Row &row : rows)
      {
         if (!row.equality || row.rhs != 0 || row.terms.size() != 2)
            continue;
         auto a = row.terms.begin(), b = std::next(a);
         if (degree(a->first) != 1 || degree(b->first) != 1 || a->second != -b->second)
            continue;
         int x = a->first.first, y = b->first.first;
         if (binary[x] == binary[y])
            continue;
         if (binary[x])
            std::swap(x, y);
         require(!aliases.count(x), "ambiguous alias");
         aliases[x] = y;
         alias_rows[x] = &row;
         alias_set.insert(&row);
      }
      Q integral = profile.integral(), negative = -profile.floor(Q(0)), binary_upper = 1 + negative;
      require(integral < Q(1) / 2 && binary_upper < Q(3) / 2, "binary tolerance");
      for (int i = 0; i < nv; i++)
         if (binary[i])
         {
            data.distance[i] = integral;
            data.negative[i] = negative;
         }
      for (auto &alias : aliases)
      {
         alias_roots.insert(alias.second);
         Row &r = *alias_rows.at(alias.first);
         auto b = r.band(r.terms.at(linear(alias.first)));
         Q err = up((b.first + 2 * b.second * binary_upper) / (1 - b.second));
         data.distance[alias.second] = maxq(data.distance[alias.second], up(integral + err));
         data.negative[alias.second] = maxq(data.negative[alias.second], up(negative + err));
      }
      for (Row &row : rows)
      {
         if (alias_set.count(&row))
            continue;
         Poly canonical;
         for (auto &t : row.terms)
         {
            Key k = t.first;
            if (k.first >= 0 && aliases.count(k.first))
               k.first = aliases[k.first];
            if (k.second >= 0 && aliases.count(k.second))
               k.second = aliases[k.second];
            if (k.second >= 0)
               k = product(k.first, k.second);
            require(!canonical.count(k), "repeated selector occurrence");
            canonical[k] = t.second;
         }
         row.terms = std::move(canonical);
         for (auto &t : row.terms)
         {
            work.charge();
            if (degree(t.first) == 1)
            {
               all_linear_in[t.first.first].push_back(&row);
               if (row.equality)
                  linear_in[t.first.first].push_back(&row);
            }
            else if (degree(t.first) == 2)
            {
               product_in[t.first].push_back(&row);
               products_of[t.first.first].insert(t.first);
               products_of[t.first.second].insert(t.first);
            }
         }
      }
   }
   void recognize()
   {
      struct Burn
      {
         int sink, flux;
         Q rate;
         Row *row;
      };
      std::map<int, Burn> burn;
      std::set<int> incoming;
      for (Row &row : rows)
      {
         work.charge();
         if (!row.equality || row.rhs != 0 || row.terms.size() != 3)
            continue;
         std::vector<int> ls;
         std::vector<Key> pairs;
         for (auto &t : row.terms)
         {
            if (degree(t.first) == 1)
               ls.push_back(t.first.first);
            else if (degree(t.first) == 2 && t.first.first != t.first.second)
               pairs.push_back(t.first);
         }
         if (ls.size() != 2 || pairs.size() != 1)
            continue;
         Key pair = pairs[0];
         std::vector<int> source;
         for (int i : ls)
            if (i == pair.first || i == pair.second)
               source.push_back(i);
         if (source.size() != 1)
            continue;
         int from = source[0], to = ls[0] == from ? ls[1] : ls[0],
             phi = pair.first == from ? pair.second : pair.first;
         Poly p = row.scaled(linear(to));
         if (p[linear(from)] != -1 || p[pair] <= 0)
            continue;
         require(!burn.count(from) && !incoming.count(to), "ambiguous burn");
         burn[from] = {to, phi, p[pair], &row};
         incoming.insert(to);
      }
      std::vector<int> heads;
      for (auto &b : burn)
         if (!incoming.count(b.first))
            heads.push_back(b.first);
      require(heads.size() >= 2, "burn chains");
      std::set<int> claimed;
      for (int h : heads)
      {
         std::vector<int> chain{h};
         while (burn.count(chain.back()))
         {
            work.charge();
            chain.push_back(burn.at(chain.back()).sink);
            require(chain.size() <= vars.size(), "burn cycle");
         }
         data.chains.push_back(chain);
      }
      data.n = int(heads.size());
      data.nt = int(data.chains.front().size());
      int n = data.n, nt = data.nt;
      for (auto &chain : data.chains)
      {
         require(chain.size() == size_t(nt), "unequal chains");
         for (int k : chain)
            require(claimed.insert(k).second, "shared fuel");
      }
      require(burn.size() == size_t(n * (nt - 1)) && !claimed.count(data.target),
              "complete chains/objective role");
      claimed.insert(data.target);
      std::vector<std::vector<int>> states(nt, std::vector<int>(n));
      for (int t = 0; t < nt; t++)
         for (int i = 0; i < n; i++)
            states[t][i] = data.chains[i][t];
      for (int t = 0; t < nt; t++)
      {
         std::vector<int> flux;
         std::vector<Row *> peak;
         Vec caps;
         for (int i = 0; i < n; i++)
         {
            int k = states[t][i];
            struct Found
            {
               int phi;
               Row *row;
               Q cap;
            };
            std::vector<Found> matches;
            for (Key pair : products_of[k])
            {
               if (pair.first == pair.second)
                  continue;
               for (Row *r : product_in[pair])
               {
                  if (!r->equality && r->terms.size() == 1 && r->terms.at(pair) > 0)
                     matches.push_back(
                         {pair.first == k ? pair.second : pair.first, r, r->rhs / r->terms.at(pair)});
               }
            }
            Found found = unique(matches);
            require(found.cap >= 0 && dyadic(found.cap) && claimed.insert(found.phi).second,
                    "physical flux ownership");
            physical(k);
            physical(found.phi);
            if (t < nt - 1)
               require(burn.at(k).flux == found.phi, "burn flux");
            flux.push_back(found.phi);
            peak.push_back(found.row);
            caps.push_back(found.cap);
         }
         Poly wanted;
         for (int i = 0; i < n; i++)
            wanted[product(states[t][i], flux[i])] = 1;
         std::vector<Row *> matches;
         for (Row *r : product_in[wanted.begin()->first])
         {
            if (!r->equality || r->rhs == 0 || r->terms.size() != size_t(n))
               continue;
            bool same = true;
            for (auto &term : r->terms)
               if (!wanted.count(term.first))
               {
                  same = false;
                  break;
               }
            if (same)
               matches.push_back(r);
         }
         Row *norm = unique(matches);
         Poly normalized_row = normalized(*norm);
         Vec weights;
         for (int i = 0; i < n; i++)
         {
            Q w = normalized_row.at(product(states[t][i], flux[i]));
            require(w > 0, "normalization weights");
            weights.push_back(w);
         }
         data.flux.push_back(flux);
         data.peaks.push_back(peak);
         data.cap.push_back(caps);
         data.weights.push_back(weights);
         data.norm.push_back(norm);
      }
      physical(data.target);
      std::map<Key, int> power;
      std::map<int, int> terminals;
      for (int i = 0; i < n; i++)
      {
         power[product(states.back()[i], data.flux.back()[i])] = i;
         terminals[states.back()[i]] = i;
      }
      for (int i = 0; i < n; i++)
      {
         Key key = product(data.target, data.flux.back()[i]);
         std::vector<Row *> matches;
         for (Row *r : product_in[key])
         {
            if (!r->equality || r->rhs != 0)
               continue;
            bool good = true;
            for (auto &t : r->terms)
               if (t.first != key && !power.count(t.first))
               {
                  good = false;
                  break;
               }
            if (good)
               matches.push_back(r);
         }
         Row *r = unique(matches);
         Poly coeff = r->scaled(key, Q(-1));
         std::map<int, Q> g;
         for (auto &t : coeff)
            if (t.first != key)
            {
               require(t.second >= 0, "matrix sign");
               g[power.at(t.first)] = t.second;
            }
         data.eigen.push_back(r);
         data.matrix.push_back(g);
      }
      std::set<int> kinds, donors;
      std::vector<size_t> fresh_counts;
      std::vector<std::map<int, int>> assignments;
      for (int i = 0; i < n; i++)
      {
         int start = data.chains[i][0];
         std::vector<std::pair<Row *, Poly>> matches;
         for (Row *r : linear_in[start])
         {
            if (r->rhs != 0 || r->terms.size() < 2)
               continue;
            Poly p = r->scaled(linear(start));
            bool good = true, fresh = false;
            for (auto &t : p)
               if (t.first != linear(start))
               {
                  if (t.second >= 0)
                  {
                     good = false;
                     break;
                  }
                  if (degree(t.first) == 1 && binary[t.first.first])
                     fresh = true;
                  if (degree(t.first) == 2 && int(binary[t.first.first]) + int(binary[t.first.second]) != 1)
                  {
                     good = false;
                     break;
                  }
               }
            if (good && fresh)
               matches.push_back({r, p});
         }
         auto chosen = unique(matches);
         Row *reload = chosen.first;
         Poly p = chosen.second;
         std::vector<std::pair<int, Q>> fresh;
         Poly old;
         for (auto &t : p)
            if (t.first != linear(start))
            {
               if (degree(t.first) == 1 && binary[t.first.first])
                  fresh.push_back({t.first.first, -t.second});
               else
                  old[t.first] = -t.second;
            }
         require(!fresh.empty(), "fresh selector");
         Q K = fresh.front().second;
         require(K > 0 && (data.fresh == 0 || data.fresh == K), "common fresh value");
         for (auto &f : fresh)
            require(f.second == K, "fresh coefficient");
         data.fresh = K;
         std::vector<int> selectors;
         for (auto &f : fresh)
            selectors.push_back(f.first);
         std::map<int, int> own;
         std::vector<Data::Amount> amounts;
         bool quadratic = true, linear = true;
         for (auto &t : old)
         {
            quadratic &= degree(t.first) == 2;
            linear &= degree(t.first) == 1;
            require(t.second == 1, "reload unit coefficient");
         }
         int kind = 0;
         if (quadratic)
         {
            for (auto &t : old)
            {
               int y = binary[t.first.first] ? t.first.first : t.first.second,
                   other = t.first.first == y ? t.first.second : t.first.first;
               require(std::find(selectors.begin(), selectors.end(), y) == selectors.end() && !own.count(y),
                       "repeated reload selector");
               own[y] = other;
            }
            bool copies = !own.empty();
            for (auto &t : own)
               copies &= terminals.count(t.second) > 0;
            kind = own.empty() ? 0 : copies ? 2 : 1;
            for (auto &t : own)
            {
               selectors.push_back(t.first);
               if (kind == 2)
                  donors.insert(terminals.at(t.second));
            }
         }
         else if (linear)
         {
            kind = 3;
            require(fresh.size() == 1, "fresh amount selector");
            for (auto &t : old)
            {
               int z = t.first.first;
               physical(z);
               std::vector<Data::Amount> found;
               for (Row *r : all_linear_in[z])
               {
                  if (r->equality || r->rhs != 0 || r->terms.size() != 2 ||
                      r->terms.at(nuclear::linear(z)) <= 0)
                     continue;
                  for (auto &term : r->terms)
                     if (term.first != nuclear::linear(z) && degree(term.first) == 1 &&
                         binary[term.first.first] && -term.second / r->terms.at(nuclear::linear(z)) == K)
                        found.push_back({term.first.first, z, r});
               }
               auto amount = unique(found);
               require(std::find(selectors.begin(), selectors.end(), amount.selector) == selectors.end(),
                       "reused amount selector");
               selectors.push_back(amount.selector);
               amounts.push_back(amount);
            }
         }
         else
            throw Refuse("reload grammar");
         for (int y : selectors)
            require(claimed.insert(y).second, "selector ownership");
         Poly node;
         for (int y : selectors)
            node[nuclear::linear(y)] = 1;
         Row *node_row = exactRow(node);
         if (kind)
            kinds.insert(kind);
         data.reload.push_back(reload);
         data.selectors.push_back(selectors);
         data.node_rows.push_back(node_row);
         data.selector_rows.push_back(node_row);
         fresh_counts.push_back(fresh.size());
         data.fresh_selectors.push_back(fresh.front().first);
         assignments.push_back(own);
         data.amounts.push_back(amounts);
      }
      require(kinds.size() <= 1, "mixed reload grammars");
      data.kind = kinds.empty() ? 3 : *kinds.begin();
      if (data.kind == 3)
         for (size_t count : fresh_counts)
            require(count == 1, "one fresh selector per F3 node");
      data.donors.assign(donors.begin(), donors.end());
      if (data.kind == 1)
      {
         std::map<int, int> owner, role, group_of;
         std::vector<std::vector<int>> groups;
         std::vector<int> roles;
         for (int i = 0; i < n; i++)
            for (int y : data.selectors[i])
            {
               owner[y] = i;
               auto t = assignments[i].find(y);
               role[y] = t == assignments[i].end() ? -1 : t->second;
            }
         for (Row &r : rows)
         {
            if (!r.equality || r.rhs == 0 || r.terms.size() != size_t(n))
               continue;
            bool good = true;
            std::set<int> seen, types;
            std::vector<int> ys;
            for (auto &t : r.terms)
            {
               if (degree(t.first) != 1 || !owner.count(t.first.first))
               {
                  good = false;
                  break;
               }
               int y = t.first.first;
               seen.insert(owner.at(y));
               types.insert(role.at(y));
               ys.push_back(y);
            }
            if (!good || seen.size() != size_t(n) || types.size() != 1)
               continue;
            Poly pp = normalized(r);
            for (int y : ys)
               if (pp.at(nuclear::linear(y)) != data.weights.back()[owner.at(y)])
                  good = false;
            if (!good)
               continue;
            std::vector<int> by_node(n);
            for (int y : ys)
            {
               require(!group_of.count(y), "ambiguous type");
               group_of[y] = int(groups.size());
               by_node[owner.at(y)] = y;
            }
            groups.push_back(by_node);
            roles.push_back(*types.begin());
            data.selector_rows.push_back(&r);
         }
         require(group_of.size() == owner.size(), "complete types");
         std::set<int> kappas;
         std::map<int, int> pred;
         for (int h = 0; h < int(roles.size()); h++)
         {
            int kappa = roles[h];
            if (kappa < 0)
               continue;
            nonselector(kappa);
            require(kappas.insert(kappa).second && claimed.insert(kappa).second, "average ownership");
            std::vector<std::pair<Row *, int>> found;
            for (Row *r : linear_in[kappa])
            {
               if (r->rhs != 0 || r->terms.size() != size_t(n + 1))
                  continue;
               Poly pp = r->scaled(nuclear::linear(kappa));
               bool good = true;
               std::set<int> sources, seen;
               for (auto &t : pp)
               {
                  if (t.first == nuclear::linear(kappa))
                     continue;
                  if (degree(t.first) != 2)
                  {
                     good = false;
                     break;
                  }
                  int y = -1, z = -1;
                  if (owner.count(t.first.first))
                  {
                     y = t.first.first;
                     z = t.first.second;
                  }
                  if (owner.count(t.first.second))
                  {
                     if (y >= 0)
                     {
                        good = false;
                        break;
                     }
                     y = t.first.second;
                     z = t.first.first;
                  }
                  if (y < 0 || !terminals.count(z))
                  {
                     good = false;
                     break;
                  }
                  int i = owner.at(y);
                  if (terminals.at(z) != i || !seen.insert(i).second || t.second != -data.weights.back()[i])
                  {
                     good = false;
                     break;
                  }
                  sources.insert(group_of.at(y));
               }
               if (good && sources.size() == 1)
                  found.push_back({r, *sources.begin()});
            }
            auto selected = unique(found);
            data.averages[kappa] = selected.first;
            data.average_selectors[kappa] = groups[selected.second];
            pred[h] = selected.second;
         }
         for (auto &edge : pred)
         {
            int h = edge.first, depth = 1;
            std::set<int> seen;
            while (pred.count(h))
            {
               work.charge();
               require(seen.insert(h).second, "predecessor cycle");
               h = pred.at(h);
               depth++;
            }
            data.depth = std::max(data.depth, depth);
         }
      }
      for (int t = 0; t < nt - 1; t++)
      {
         Vec rates;
         std::vector<Row *> rows;
         for (auto &c : data.chains)
         {
            rates.push_back(burn.at(c[t]).rate);
            rows.push_back(burn.at(c[t]).row);
         }
         data.rates.push_back(rates);
         data.burns.push_back(rows);
      }
   }
};

Q proposedBound(Context &ctx, Certificate &cert)
{
   int n = ctx.data.n;
   std::vector<double> y(n, 1.0 / n);
   for (int t = 0; t < 256; t++)
   {
      ctx.work.charge(n * n);
      std::vector<double> next = y;
      for (int i = 0; i < n; i++)
         for (auto &g : ctx.data.matrix[i])
            next[g.first] += y[i] * g.second.convert_to<double>();
      double sum = 0;
      for (double v : next)
         sum += v;
      require(std::isfinite(sum) && sum > 0, "vector proposal");
      for (double &v : next)
         v /= sum;
      y = std::move(next);
   }
   Vec perron;
   for (double v : y)
      perron.push_back(number(v));
   bool haveP = false, haveW = false;
   Q pb = 0, wb = 0;
   try
   {
      pb = cert.vectorBound(perron);
      haveP = true;
   }
   catch (const Refuse &)
   {
   }
   try
   {
      wb = cert.vectorBound(ctx.data.weights.back());
      haveW = true;
   }
   catch (const Refuse &)
   {
   }
   require(haveP || haveW, "no vector certificate");
   Q best = haveP && haveW ? minq(pb, wb) : haveP ? pb : wb;
   if (!haveW || (haveP && wb >= pb))
      return best;
   try
   {
      // Optional LP supports signed lower endpoints and both normalization sides.
      SCIP_LPI *lpi = nullptr;
      require(SCIPlpiCreate(&lpi, SCIPgetMessagehdlr(ctx.scip), "nuclear multiplier proposal",
                            SCIP_OBJSEN_MINIMIZE) == SCIP_OKAY,
              "LPI allocation");
      struct FreeLpi
      {
         SCIP_LPI **p;
         ~FreeLpi()
         {
            if (*p)
               SCIPlpiFree(p);
         }
      } cleanup{&lpi};
      double stop = ctx.work.deadline, left = 0,
             right = best.convert_to<double>();
      int nv = 2 * n + 2, nr = n + 4;
      double inf = SCIPlpiInfinity(lpi);
      for (int step = 0; step < 32 && SCIPgetSolvingTime(ctx.scip) < stop; step++)
      {
         ctx.work.charge(n * n);
         double trial = (left + right) / 2;
         std::vector<double> obj(nv, 0), lb(nv, 0), ub(nv, inf), lhs(nr, -inf), rhs(nr, 0);
         lb[n] = lb[nv - 1] = -inf;
         for (int j = 0; j < n; j++)
            lb[j] = 1e-9;
         std::vector<std::vector<double>> a(nr, std::vector<double>(nv, 0));
         double base = dot(ctx.data.weights.back(), cert.lo).convert_to<double>();
         for (int j = 0; j < n; j++)
         {
            for (int i = 0; i < n; i++)
            {
               auto g = ctx.data.matrix[i].find(j);
               a[j][i] = (g == ctx.data.matrix[i].end()
                              ? 0
                              : cert.fuel.convert_to<double>() * g->second.convert_to<double>()) -
                         (i == j ? trial : 0);
            }
            a[j][n] = -ctx.data.weights.back()[j].convert_to<double>();
            a[j][n + 1 + j] = -1;
            a[n + 2][n + 1 + j] = (cert.hi[j] - cert.lo[j]).convert_to<double>();
            a[n + 3][j] = 1;
         }
         a[n][n] = cert.nlo.convert_to<double>() - base;
         a[n][nv - 1] = -1;
         a[n + 1][n] = cert.nhi.convert_to<double>() - base;
         a[n + 1][nv - 1] = -1;
         a[n + 2][nv - 1] = 1;
         for (int i = 0; i < n; i++)
         {
            double c = cert.fuel.convert_to<double>() * cert.e[i].convert_to<double>() +
                       trial * cert.s[i].convert_to<double>();
            for (int j = 0; j < n; j++)
               c += a[j][i] * cert.lo[j].convert_to<double>();
            a[n + 2][i] = c;
         }
         lhs[n + 3] = rhs[n + 3] = 1;
         std::vector<int> beg(nv), ind;
         std::vector<double> val;
         for (int j = 0; j < nv; j++)
         {
            beg[j] = int(ind.size());
            for (int i = 0; i < nr; i++)
               if (a[i][j] != 0)
               {
                  ind.push_back(i);
                  val.push_back(a[i][j]);
               }
         }
         if (SCIPlpiLoadColLP(lpi, SCIP_OBJSEN_MINIMIZE, nv, obj.data(), lb.data(), ub.data(), nullptr, nr,
                              lhs.data(), rhs.data(), nullptr, int(ind.size()), beg.data(), ind.data(),
                              val.data()) != SCIP_OKAY)
            break;
         SCIPlpiSetIntpar(lpi, SCIP_LPPAR_THREADS, 1);
         SCIPlpiSetIntpar(lpi, SCIP_LPPAR_LPITLIM, 10000);
         SCIPlpiSetRealpar(lpi, SCIP_LPPAR_LPTILIM, std::max(.001, stop - SCIPgetSolvingTime(ctx.scip)));
         if (SCIPlpiSolveDual(lpi) != SCIP_OKAY || !SCIPlpiIsPrimalFeasible(lpi))
         {
            left = trial;
            continue;
         }
         std::vector<double> solution(nv);
         if (SCIPlpiGetSol(lpi, nullptr, solution.data(), nullptr, nullptr, nullptr) != SCIP_OKAY)
            break;
         try
         {
            Vec proposal;
            for (int j = 0; j < n; j++)
               proposal.push_back(number(solution[j]));
            Q bound = cert.vectorBound(proposal);
            best = minq(best, bound);
            right = std::min(trial, bound.convert_to<double>());
         }
         catch (const Refuse &)
         {
            left = trial;
         }
      }
   }
   catch (const Refuse &)
   {
   }
   catch (const std::bad_alloc &)
   {
   }
   return best;
}
// The data type has a name of its own: a second C++ definition of
// SCIP_PresolData in the program would break the one-definition rule.
struct NuclearData
{
   SCIP_Bool enabled;
   SCIP_VAR *orig;
   SCIP_VAR *trans;
   double cap;
   double paidfeastol;
   // Audit of later solutions against an installed cap. A solution checked
   // in original space is not checked against the tightened transformed bound.
   SCIP_VAR *audit;
   double auditcap;
   bool caught;
};
NuclearData *nuclearData(SCIP_PRESOL *presol)
{
   return reinterpret_cast<NuclearData *>(SCIPpresolGetData(presol));
}
} // namespace

static SCIP_Bool adoptNuclear(SCIP *scip, SCIP_SOL *sol, void *data)
{
   return SCIPadoptionAcceptedByOriginal(scip, sol, static_cast<NuclearData *>(data)->paidfeastol, FALSE);
}
static SCIP_RETCODE releaseAudit(SCIP *scip, NuclearData *d)
{
   if (d->audit)
   {
      SCIP_CALL(SCIPreleaseVar(scip, &d->audit));
   }
   return SCIP_OKAY;
}
static SCIP_RETCODE releaseNuclear(SCIP *scip, NuclearData *d)
{
   if (d->trans)
   {
      SCIP_CALL(SCIPreleaseVar(scip, &d->trans));
   }
   if (d->orig)
   {
      SCIP_CALL(SCIPreleaseVar(scip, &d->orig));
   }
   return SCIP_OKAY;
}
SCIP_RETCODE SCIPnuclearRecognize(SCIP *scip, SCIP_VAR **target, SCIP_Real *cap)
{
   *target = nullptr;
   *cap = 0;
   if (SCIPgetStage(scip) != SCIP_STAGE_PROBLEM || SCIPgetSubscipDepth(scip) > 0)
      return SCIP_OKAY;
   double start = SCIPgetSolvingTime(scip);
   bool matched = false;
   std::string reason = "platform";
   try
   {
#ifdef __FAST_MATH__
      throw Refuse("fast math");
#endif
      require(scip_fp::binary64Environment(),
              "rounding platform");
      require(!SCIPisReoptEnabled(scip), "reoptimization");
      volatile double tiny = std::numeric_limits<double>::denorm_min(),
                      normal = std::numeric_limits<double>::min();
      require(tiny * 2 != 0 && tiny / tiny == 1 && normal / 2 != 0, "gradual underflow");
      double memory;
      require(SCIPgetRealParam(scip, "limits/memory", &memory) == SCIP_OKAY &&
                  memory * 1048576.0 > SCIPgetMemUsed(scip) + 128 * 1024 * 1024,
              "memory limit");
      Context ctx(scip);
      ctx.acquire();
      ctx.recognize();
      Certificate certificate(ctx.data, ctx.work);
      BoundResult result;
      prepare(ctx.data, ctx.profile, ctx.work, certificate, result);
      result.bound = proposedBound(ctx, certificate);
      require(result.bound >= 0 && result.bound <= Q(1e20), "publication magnitude");
      *cap = result.bound.convert_to<double>();
      require(number(*cap) >= result.bound, "publication rounding");
      *target = ctx.vars[ctx.data.target];
      matched = true;
      SCIPverbMessage(scip, SCIP_VERBLEVEL_HIGH, nullptr,
                      "nuclear source MATCH: formulation=F%d nodes=%d times=%d cap=%.17g fuel=%.17g "
                      "floor=%.17g condition=%.17g work=%llu expansion=%llu\n",
                      ctx.data.kind, ctx.data.n, ctx.data.nt, *cap, result.fuel.convert_to<double>(),
                      result.floor.convert_to<double>(), result.condition.convert_to<double>(),
                      static_cast<unsigned long long>(ctx.work.used),
                      static_cast<unsigned long long>(ctx.work.expansionused));
   }
   catch (const Refuse &e)
   {
      reason = e.what();
   }
   catch (const std::bad_alloc &)
   {
      reason = "allocation";
   }
   catch (const std::overflow_error &)
   {
      reason = "arithmetic overflow";
   }
   catch (const std::exception &e)
   {
      reason = std::string("unexpected exception: ") + e.what();
   }
   if (!matched)
      SCIPverbMessage(scip, SCIP_VERBLEVEL_HIGH, nullptr, "nuclear source REFUSE: %s\n", reason.c_str());
   SCIPinfoMessage(scip, nullptr, "[feature] name=nuclear applicable=%d acted=0 seconds=%.9f\n",
                   matched ? 1 : 0, std::max(0., SCIPgetSolvingTime(scip) - start));
   return SCIP_OKAY;
}
SCIP_RETCODE SCIPnuclearArm(SCIP *scip, SCIP_VAR *orig, SCIP_Real cap, SCIP_Real paidfeastol)
{
   SCIP_PRESOL *p = SCIPfindPresol(scip, "nuclear");
   if (!p)
      return SCIP_OKAY;
   auto *d = nuclearData(p);
   SCIP_CALL(releaseNuclear(scip, d));
   if (!orig)
      return SCIP_OKAY;
   SCIP_VAR *trans = nullptr;
   SCIP_CALL(SCIPgetTransformedVar(scip, orig, &trans));
   if (!trans)
      return SCIP_OKAY;
   SCIP_CALL(SCIPcaptureVar(scip, orig));
   d->orig = orig;
   SCIP_CALL(SCIPcaptureVar(scip, trans));
   d->trans = trans;
   d->cap = cap;
   d->paidfeastol = paidfeastol;
   return SCIP_OKAY;
}
SCIP_Bool SCIPnuclearEnabled(SCIP *scip)
{
   SCIP_PRESOL *p = SCIPfindPresol(scip, "nuclear");
   return p && nuclearData(p)->enabled;
}
static SCIP_DECL_PRESOLEXIT(exitNuclear)
{
   auto *d = nuclearData(presol);
   SCIPremoveAdoptionCheck(scip, adoptNuclear, d);
   SCIP_CALL(releaseAudit(scip, d));
   return releaseNuclear(scip, d);
}
static SCIP_DECL_PRESOLFREE(freeNuclear)
{
   auto *d = nuclearData(presol);
   SCIP_CALL(releaseAudit(scip, d));
   SCIP_CALL(releaseNuclear(scip, d));
   SCIPfreeBlockMemory(scip, &d);
   SCIPpresolSetData(presol, nullptr);
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLCOPY(copyNuclear)
{
   return SCIPincludePresolNuclear(scip);
}
static bool canInstallNuclear(SCIP *scip, NuclearData *d)
{
   const double lb = SCIPvarGetLbGlobal(d->trans), ub = SCIPvarGetUbGlobal(d->trans);
   // Do not infer a cutoff across another bound's acceptance band.
   if (d->cap < lb)
      return false;
   if (SCIPadjustedVarUb(scip, d->trans, d->cap) != d->cap)
   {
      SCIPverbMessage(scip, SCIP_VERBLEVEL_HIGH, nullptr, "nuclear bound REFUSE: integral carrier\n");
      return false;
   }
   if (SCIPisEQ(scip, ub, d->cap) || !SCIPisUbBetter(scip, d->cap, lb, ub))
      return false;
   if (!SCIPadoptionPremisesHold(scip, d->paidfeastol, FALSE))
   {
      SCIPverbMessage(scip, SCIP_VERBLEVEL_HIGH, nullptr, "nuclear bound REFUSE: changed tolerances\n");
      return false;
   }
   // Earlier solutions predate the adoption check and must pass it too.
   for (int i = 0; i < SCIPgetNSols(scip); ++i)
   {
      SCIP_SOL *sol = SCIPgetSols(scip)[i];
      double value = SCIPgetSolVal(scip, sol, d->orig);
      if (!std::isfinite(value) || value > d->cap || !adoptNuclear(scip, sol, d))
      {
         SCIPverbMessage(scip, SCIP_VERBLEVEL_HIGH, nullptr,
                         "nuclear bound REFUSE: stored solution fails original checks or exceeds cap %.17g\n",
                         d->cap);
         return false;
      }
   }
   return true;
}
static SCIP_DECL_PRESOLEXEC(execNuclear)
{
   auto *d = nuclearData(presol);
   *result = SCIP_DIDNOTRUN;
   if (!d->trans)
      return SCIP_OKAY;
   double start = SCIPgetSolvingTime(scip);
   bool acted = false;
   if (d->enabled && !SCIPisStopped(scip) && SCIPgetStage(scip) == SCIP_STAGE_PRESOLVING &&
       SCIPvarIsActive(d->trans) && SCIPvarIsTransformedOrigvar(d->trans))
   {
      SCIP_VAR *back = d->trans;
      SCIP_Real a = 1, b = 0;
      SCIP_CALL(SCIPvarGetOrigvarSum(&back, &a, &b));
      if (back == d->orig && a == 1 && b == 0)
      {
         *result = SCIP_DIDNOTFIND;
         if (canInstallNuclear(scip, d))
         {
            if (!SCIPaddAdoptionCheck(scip, adoptNuclear, d))
               SCIPverbMessage(scip, SCIP_VERBLEVEL_HIGH, nullptr, "nuclear bound REFUSE: no adoption check\n");
            else
            {
               SCIP_Bool infeasible = FALSE, tightened = FALSE;
               SCIP_CALL(SCIPtightenVarUbGlobal(scip, d->trans, d->cap, FALSE, &infeasible, &tightened));
               acted = tightened || infeasible;
               if (infeasible)
                  *result = SCIP_CUTOFF;
               else if (tightened)
               {
                  ++*nchgbds;
                  *result = SCIP_SUCCESS;
                  SCIP_CALL(SCIPcaptureVar(scip, d->orig));
                  d->audit = d->orig;
                  d->auditcap = d->cap;
                  SCIP_EVENTHDLR *h = SCIPfindEventhdlr(scip, "nuclear-audit");
                  SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_SOLFOUND, h, nullptr, nullptr));
                  d->caught = true;
               }
               if (!acted)
                  SCIPremoveAdoptionCheck(scip, adoptNuclear, d);
            }
         }
      }
   }
   SCIPinfoMessage(scip, nullptr, "[feature] name=nuclear applicable=1 acted=%d seconds=%.9f\n",
                   acted ? 1 : 0, std::max(0., SCIPgetSolvingTime(scip) - start));
   return releaseNuclear(scip, d);
}
// A later solution above the installed cap contradicts its allowances:
// report a contract failure and stop.
static SCIP_DECL_EVENTEXEC(auditNuclear)
{
   auto *d = reinterpret_cast<NuclearData *>(SCIPeventhdlrGetData(eventhdlr));
   SCIP_SOL *sol = SCIPeventGetSol(event);
   if (!d->audit || !sol)
      return SCIP_OKAY;
   // Adoption requires the original checks paid for by the certificate.
   // The transformed bound's own tolerance does not enlarge the certified cap.
   double value = SCIPgetSolVal(scip, sol, d->audit);
   if (std::isfinite(value) && value <= d->auditcap)
      return SCIP_OKAY;
   SCIPwarningMessage(scip, "nuclear-root-bounds: later solution with carrier %.17g above published cap %.17g; "
                            "contract failure\n", value, d->auditcap);
   SCIPinfoMessage(scip, nullptr, "[nuclear] contract_failures=1 later_incumbent=1\n");
   SCIPmarkBoundAuditFailed(scip);
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(auditStop)
{
   auto *d = reinterpret_cast<NuclearData *>(SCIPeventhdlrGetData(eventhdlr));
   if (d->caught)
   {
      SCIP_CALL(SCIPdropEvent(scip, SCIP_EVENTTYPE_SOLFOUND, eventhdlr, nullptr, -1));
      d->caught = false;
   }
   return SCIP_OKAY;
}
SCIP_RETCODE SCIPincludePresolNuclear(SCIP *scip)
{
   if (SCIPgetStage(scip) != SCIP_STAGE_INIT && SCIPgetStage(scip) != SCIP_STAGE_PROBLEM)
      return SCIP_INVALIDCALL;
   SCIP_PRESOL *p = nullptr;
   NuclearData *d = nullptr;
   SCIP_CALL(SCIPallocBlockMemory(scip, &d));
   d->enabled = TRUE;
   d->orig = d->trans = d->audit = nullptr;
   d->cap = d->auditcap = 0;
   d->paidfeastol = 0;
   d->caught = false;
   SCIP_RETCODE rc = SCIPincludePresolBasic(scip, &p, "nuclear", "containing nuclear reload peaking cap",
                                            10000000, -1, SCIP_PRESOLTIMING_FAST, execNuclear,
                                            reinterpret_cast<SCIP_PRESOLDATA *>(d));
   if (rc != SCIP_OKAY)
   {
      SCIPfreeBlockMemory(scip, &d);
      return rc;
   }
   SCIP_CALL(SCIPsetPresolFree(scip, p, freeNuclear));
   SCIP_CALL(SCIPsetPresolCopy(scip, p, copyNuclear));
   SCIP_CALL(SCIPsetPresolExit(scip, p, exitNuclear));
   SCIP_EVENTHDLR *h = nullptr;
   SCIP_CALL(SCIPincludeEventhdlrBasic(scip, &h, "nuclear-audit", "audit later solutions against the cap",
                                       auditNuclear, reinterpret_cast<SCIP_EVENTHDLRDATA *>(d)));
   SCIP_CALL(SCIPsetEventhdlrExit(scip, h, auditStop));
   SCIP_CALL(SCIPaddBoolParam(scip, "presolving/nuclear/enabled",
                              "enable containing original nuclear reload peaking bound", &d->enabled, FALSE,
                              TRUE, nullptr, nullptr));
   return SCIP_OKAY;
}
