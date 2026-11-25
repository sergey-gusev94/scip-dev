/* Root station-pattern optimum certificates. SPDX-License-Identifier: Apache-2.0 */
#include "scip/relax_sharedservicemodels.h"
#include "scip/optimum_publication.h"
#include "lpi/lpi.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/cons_setppc.h"
#include "scip/cons_varbound.h"
#include "scip/pub_sol.h"
#include "scip/shared_service_models.hpp"
#include "scip/shared_service_structure.hpp"
#include <memory>
#include <string>
namespace {
using namespace service_models;
using service_structure::binary;
using service_structure::get;
using service_structure::Key;
using service_structure::mon;
using service_structure::Parser;
using service_structure::Poly;
struct Row {
   Poly p, d;
   Q lhs, rhs;
   bool lo = false, hi = false, nonlinear = false;
};
struct Source {
   Model model;
   std::vector<SCIP_VAR *> vars;
   std::vector<Row> rows;
};
Poly affine(SCIP *scip, SCIP_CONS *c, Parser &p, double &lo, double &hi) {
   Poly result;
   const char *h = SCIPconshdlrGetName(SCIPconsGetHdlr(c));
   if (!strcmp(h, "linear")) {
      int n = SCIPgetNVarsLinear(scip, c);
      auto v = SCIPgetVarsLinear(scip, c);
      auto a = SCIPgetValsLinear(scip, c);
      for (int j = 0; j < n; ++j) {
         p.charge();
         require(result.emplace(Key{v[j]}, Q(a[j])).second, "repeated-column");
      }
      lo = SCIPgetLhsLinear(scip, c);
      hi = SCIPgetRhsLinear(scip, c);
   } else if (!strcmp(h, "varbound")) {
      require(SCIPgetVarVarbound(scip, c) != SCIPgetVbdvarVarbound(scip, c), "column-alias");
      result[{SCIPgetVarVarbound(scip, c)}] = 1;
      result[{SCIPgetVbdvarVarbound(scip, c)}] = Q(SCIPgetVbdcoefVarbound(scip, c));
      lo = SCIPgetLhsVarbound(scip, c);
      hi = SCIPgetRhsVarbound(scip, c);
   } else if (!strcmp(h, "setppc")) {
      auto v = SCIPgetVarsSetppc(scip, c);
      for (int j = 0; j < SCIPgetNVarsSetppc(scip, c); ++j) {
         p.charge();
         require(result.emplace(Key{v[j]}, Q(1)).second, "repeated-column");
      }
      auto t = SCIPgetTypeSetppc(scip, c);
      lo = t == SCIP_SETPPCTYPE_PACKING ? -SCIPinfinity(scip) : 1;
      hi = t == SCIP_SETPPCTYPE_COVERING ? SCIPinfinity(scip) : 1;
   } else
      throw Refuse("constraint-handler");
   return result;
}
std::unique_ptr<Source> capture(SCIP *scip, bool workbudget) {
   require(!SCIPisExact(scip) && SCIPgetObjsense(scip) == SCIP_OBJSENSE_MINIMIZE &&
               SCIPgetNActivePricers(scip) == 0,
           "solve-mode");
   require(SCIPgetNOrigBinVars(scip) + SCIPgetNOrigIntVars(scip) > 0, "no-integers");
   auto out = std::make_unique<Source>();
   auto &m = out->model;
   Parser parser;
   // Under the work budget, recognition is bounded by the parser's operation count alone.
   parser.timed = !workbudget;
   parser.deadline = std::chrono::steady_clock::now() + std::chrono::seconds(2);
   int nv = SCIPgetNOrigVars(scip);
   require(nv > 0, "empty");
   auto vs = SCIPgetOrigVars(scip);
   parser.charge(nv); // Pay before allocating the source column tables.
   out->vars.assign(vs, vs + nv);
   std::map<SCIP_VAR *, int> index;
   for (int v = 0; v < nv; ++v) {
      parser.charge();
      index[vs[v]] = v;
      require(std::isfinite(SCIPvarGetObj(vs[v])), "objective");
   }
   auto column = [&](SCIP_VAR *v) {
      auto it = index.find(v);
      require(it != index.end(), "missing-source-column");
      return it->second;
   };
   m.offset = Q(SCIPgetOrigObjoffset(scip));
   auto cs = SCIPgetOrigConss(scip);
   for (int i = 0; i < SCIPgetNOrigConss(scip); ++i) {
      auto c = cs[i];
      parser.charge();
      require(SCIPconsIsChecked(c) && SCIPconsIsEnforced(c) && !SCIPconsIsLocal(c) &&
                  !SCIPconsIsModifiable(c),
              "source-flags");
      Row r;
      double lo, hi;
      if (!strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(c)), "nonlinear")) {
         auto f = parser.expr(scip, SCIPgetExprNonlinear(c));
         r.p = f.n;
         r.d = f.d;
         r.nonlinear = true;
         lo = SCIPgetLhsNonlinear(c);
         hi = SCIPgetRhsNonlinear(c);
         require(parser.positive(r.d), "denominator");
      } else {
         r.p = affine(scip, c, parser, lo, hi);
         r.d = {{{}, Q(1)}};
      }
      r.lo = !SCIPisInfinity(scip, std::abs(lo));
      r.hi = !SCIPisInfinity(scip, std::abs(hi));
      if (r.lo)
         r.lhs = Q(lo);
      if (r.hi)
         r.rhs = Q(hi);
      out->rows.push_back(r);
   }
   struct Link {
      SCIP_VAR *y;
      Q M;
      int row;
   };
   std::map<SCIP_VAR *, Link> links;
   auto isbin = [](SCIP_VAR *v) {
      return binary(v) && SCIPvarGetLbGlobal(v) == 0 && SCIPvarGetUbGlobal(v) == 1;
   };
   for (int i = 0; i < (int)out->rows.size(); ++i) {
      auto &r = out->rows[i];
      parser.charge(1 + r.p.size());
      if (r.nonlinear || r.lo || !r.hi || r.rhs != 0 || r.p.size() != 2)
         continue;
      for (auto &a : r.p)
         if (a.first.size() == 1 && a.second > 0) {
            auto t = a.first[0];
            for (auto &b : r.p)
               if (b.first.size() == 1 && b.second < 0 && isbin(b.first[0]) &&
                   SCIPvarGetType(t) == SCIP_VARTYPE_CONTINUOUS && SCIPvarGetLbGlobal(t) == 0) {
                  require(!links.count(t), "duplicate-link");
                  links[t] = {b.first[0], -b.second / a.second, i};
               }
         }
   }
   struct Candidate {
      SCIP_VAR *s;
      SCIP_VAR *t;
      SCIP_VAR *y;
      Q c, alpha, M;
      int cap, link;
   };
   std::vector<Candidate> modes;
   for (int i = 0; i < (int)out->rows.size(); ++i) {
      auto &r = out->rows[i];
      parser.charge(1 + r.p.size());
      if (!r.nonlinear)
         continue;
      require(r.lo != r.hi, "capacity-side");
      Q side = r.hi ? r.rhs : r.lhs;
      Poly p = parser.add(r.p, parser.scale(r.d, -side));
      if (r.lo)
         p = parser.scale(p, -1);
      bool found = false;
      for (const auto &t : p)
         if (t.first.size() == 2 && t.first[0] != t.first[1] && t.second > 0)
            for (int k = 0; k < 2; ++k) {
               auto s = t.first[k], load = t.first[1 - k];
               if (SCIPvarGetType(s) != SCIP_VARTYPE_CONTINUOUS || SCIPvarGetLbGlobal(s) < 0 ||
                   !links.count(load))
                  continue;
               auto link = links.at(load);
               auto y = link.y;
               Poly on;
               for (const auto &a : p) {
                  Key key;
                  for (auto v : a.first)
                     if (v != y)
                        key.push_back(v);
                  on[key] += a.second;
               }
               for (auto it = on.begin(); it != on.end();)
                  if (it->second == 0)
                     it = on.erase(it);
                  else
                     ++it;
               Q c = get(on, {load}), alpha = -get(on, {s}), q = t.second;
               if (c <= 0 || alpha <= 0)
                  continue;
               Poly active{{mon(s, load), q}, {{load}, c}, {{s}, -alpha}};
               if (on != active)
                  continue;
               Poly f1 = active, f2{{mon(s, load), q}, {{load}, c}, {mon(s, y), -alpha}},
                    f3{{mon(s, load), q}, {mon(load, y), c}, {mon(s, y), -alpha}};
               if (p != f1 && p != f2 && p != f3)
                  continue;
               require(!found, "ambiguous-capacity");
               found = true;
               modes.push_back({s, load, y, c / q, alpha / q, link.M, i, link.row});
            }
      require(found, "capacity-shape");
   }
   require(!modes.empty(), "no-capacity");
   std::set<int> used;
   std::set<SCIP_VAR *> roles;
   std::vector<int> itemrows;
   std::map<SCIP_VAR *, std::vector<Candidate>, service_structure::VarLess> groups;
   for (auto &c : modes) {
      parser.charge();
      groups[c.s].push_back(c);
   }
   std::map<SCIP_VAR *, int> assignment;
   for (int i = 0; i < (int)out->rows.size(); ++i) {
      const auto &r = out->rows[i];
      parser.charge(1 + r.p.size());
      if (r.nonlinear || !r.lo || !r.hi || r.lhs != r.rhs || r.p.empty())
         continue;
      Q a = r.p.begin()->second;
      bool ok = a > 0 && r.rhs == a;
      for (auto &t : r.p)
         ok = ok && t.first.size() == 1 && isbin(t.first[0]) && t.second == a;
      if (ok) {
         int item = m.items++;
         for (auto &t : r.p)
            require(assignment.emplace(t.first[0], item).second, "assignment-overlap");
         itemrows.push_back(i);
         used.insert(i);
      }
   }
   require(m.items > 0, "no-assignment");
   for (auto &entry : groups) {
      parser.charge();
      auto sv = entry.first;
      Station st;
      st.service = column(sv);
      st.F = Q(SCIPvarGetObj(sv));
      st.lo = Q(SCIPvarGetLbGlobal(sv));
      require(st.F > 0 && st.lo >= 0, "service-objective");
      st.finitehi = !SCIPisInfinity(scip, SCIPvarGetUbGlobal(sv));
      if (st.finitehi)
         st.hi = Q(SCIPvarGetUbGlobal(sv));
      require(roles.insert(sv).second, "service-alias");
      std::set<SCIP_VAR *> ys, ts;
      for (auto &c : entry.second) {
         require(roles.insert(c.t).second && roles.insert(c.y).second, "mode-alias");
         ys.insert(c.y);
         ts.insert(c.t);
         require(SCIPvarGetObj(c.t) == 0, "utilization-objective");
         Q upper = c.M;
         if (!SCIPisInfinity(scip, SCIPvarGetUbGlobal(c.t)))
            upper = std::min(upper, Q(SCIPvarGetUbGlobal(c.t)));
         require(upper > 0, "utilization-bound");
         st.modes.push_back(
             {0, Q(SCIPvarGetObj(c.y)), c.c, c.alpha, c.M, upper, column(c.y), column(c.t)});
         used.insert(c.cap);
         used.insert(c.link);
      }
      int pack = -1, loadrow = -1;
      parser.charge(3 * m.items);
      st.d.assign(m.items, 0);
      st.a.assign(m.items, 0);
      st.z.assign(m.items, -1);
      for (int i = 0; i < (int)out->rows.size(); ++i) {
         parser.charge();
         auto &r = out->rows[i];
         parser.charge((int)r.p.size());
         if (r.nonlinear)
            continue;
         if (!r.lo && r.hi && r.p.size() == ys.size()) {
            Q a = r.p.begin()->second;
            bool ok = a > 0 && r.rhs == a;
            for (auto &t : r.p)
               ok = ok && t.first.size() == 1 && ys.count(t.first[0]) && t.second == a;
            if (ok) {
               require(pack < 0, "packing-overlap");
               pack = i;
            }
         }
         if (!r.hi || r.rhs != 0 || (r.lo && r.lhs != 0))
            continue;
         bool ok = true;
         std::set<SCIP_VAR *> seen;
         for (auto &t : r.p) {
            parser.charge();
            if (t.first.size() != 1) {
               ok = false;
               break;
            }
            auto v = t.first[0];
            if (t.second < 0 && ts.count(v))
               seen.insert(v);
            else if (!(t.second > 0 && assignment.count(v)))
               ok = false;
         }
         if (!ok || seen != ts)
            continue;
         require(loadrow < 0, "load-overlap");
         loadrow = i;
         for (auto &t : r.p) {
            auto v = t.first[0];
            if (t.second > 0) {
               int item = assignment.at(v);
               require(st.z[item] < 0, "item-alias");
               st.z[item] = column(v);
               st.d[item] = t.second;
               st.a[item] = Q(SCIPvarGetObj(v));
               require(roles.insert(v).second, "assignment-alias");
            } else
               for (auto &mode : st.modes)
                  if (v == vs[mode.t])
                     mode.K = -t.second;
         }
      }
      require(pack >= 0 && loadrow >= 0, "station-rows");
      for (int z : st.z)
         require(z >= 0, "incomplete-assignment");
      used.insert(pack);
      used.insert(loadrow);
      m.stations.push_back(st);
   }
   for (int item = 0; item < m.items; ++item) {
      const auto &row = out->rows[itemrows[item]].p;
      parser.charge(1 + row.size());
      require(row.size() == m.stations.size(), "assignment-row-identity");
      for (const auto &st : m.stations) {
         parser.charge();
         require(row.count(Key{vs[st.z[item]]}) == 1, "assignment-row-identity");
      }
   }
   require(used.size() == out->rows.size() && roles.size() == out->vars.size(), "ownership");
   return out;
}
std::vector<double> master(SCIP *scip, const Model &model, const std::vector<Pattern> &pool,
                           double seconds, Work &work) {
   work.charge(pool.size());
   SCIP_LPI *lpi = nullptr;
   require(SCIPlpiCreate(&lpi, SCIPgetMessagehdlr(scip), "service-models", SCIP_OBJSEN_MINIMIZE) ==
               SCIP_OKAY,
           "lpi");
   struct Cleanup {
      SCIP_LPI **p;
      ~Cleanup() { SCIPlpiFree(p); }
   } cleanup{&lpi};
   work.charge(model.items + model.stations.size());
   int nr = model.items + model.stations.size();
   std::vector<double> obj, lb, ub, a, sides(nr, 1), dual(nr);
   std::vector<int> beg, ind;
   for (auto &p : pool) {
      work.charge(2 + p.items.size());
      beg.push_back(ind.size());
      obj.push_back(asDouble(p.cost));
      lb.push_back(0);
      ub.push_back(SCIPlpiInfinity(lpi));
      ind.push_back(model.items + p.station);
      a.push_back(1);
      for (int i : p.items) {
         ind.push_back(i);
         a.push_back(1);
      }
   }
   work.check();
   require(SCIPlpiLoadColLP(lpi, SCIP_OBJSEN_MINIMIZE, pool.size(), obj.data(), lb.data(),
                            ub.data(), nullptr, nr, sides.data(), sides.data(), nullptr, ind.size(),
                            beg.data(), ind.data(), a.data()) == SCIP_OKAY,
           "lp-load");
   work.check();
   SCIPlpiSetRealpar(lpi, SCIP_LPPAR_LPTILIM, seconds);
   SCIPlpiSetIntpar(lpi, SCIP_LPPAR_LPINFO, 0);
   int iterations = (int)(work.setupLimit - work.setup);
   require(iterations > 0, "lp-iteration-budget");
   require(SCIPlpiSetIntpar(lpi, SCIP_LPPAR_LPITLIM, iterations) == SCIP_OKAY, "lp-limit");
   auto status = SCIPlpiSolveDual(lpi);
   require(status == SCIP_OKAY, "lp-solve");
   int used = 0;
   require(SCIPlpiGetIterations(lpi, &used) == SCIP_OKAY && used >= 0 && used <= iterations,
           "lp-iteration-count");
   work.charge(used);
   require(work.setup < work.setupLimit && !SCIPlpiIsIterlimExc(lpi), "lp-iteration-budget");
   require(status == SCIP_OKAY && SCIPlpiIsDualFeasible(lpi), "lp-solve");
   require(SCIPlpiGetSol(lpi, nullptr, nullptr, dual.data(), nullptr, nullptr) == SCIP_OKAY,
           "lp-dual");
   dual.resize(model.items);
   return dual;
}
Q evaluate(const Poly &p, const std::map<SCIP_VAR *, Q> &x) {
   Q total = 0;
   for (auto &t : p) {
      Q v = t.second;
      for (auto z : t.first)
         {
            auto it = x.find(z);
            require(it != x.end(), "missing-witness-column");
            v *= it->second;
         }
      total += v;
   }
   return total;
}
std::vector<Q> witness(SCIP *scip, const Source &source, const Certificate &c, Work &work) {
   work.charge(source.vars.size());
   std::vector<Q> x(source.vars.size(), 0);
   for (auto &p : c.winner) {
      work.charge(1 + p.items.size());
      const auto &s = source.model.stations[p.station];
      x[s.service] = s.lo;
      for (int i : p.items)
         x[s.z[i]] = 1;
      if (p.mode >= 0) {
         auto &m = s.modes[p.mode];
         Q D = load(s, p.items);
         x[m.y] = 1;
         x[m.t] = D / m.K;
         x[s.service] = std::max(s.lo, Q(m.c * D / (m.K * m.alpha - D)));
      }
   }
   std::map<SCIP_VAR *, Q> map;
   Q obj = source.model.offset;
   for (size_t j = 0; j < x.size(); ++j) {
      work.charge();
      auto v = source.vars[j];
      map[v] = x[j];
      require(SCIPvarGetType(v) == SCIP_VARTYPE_CONTINUOUS || denominator(x[j]) == 1,
              "witness-integrality");
      require(x[j] >= Q(SCIPvarGetLbOriginal(v)), "witness-bound");
      if (!SCIPisInfinity(scip, SCIPvarGetUbOriginal(v)))
         require(x[j] <= Q(SCIPvarGetUbOriginal(v)), "witness-bound");
      obj += Q(SCIPvarGetObj(v)) * x[j];
   }
   for (auto &r : source.rows) {
      work.charge(1 + 2 * (r.p.size() + r.d.size()));
      Q den = evaluate(r.d, map);
      require(den > 0, "witness-domain");
      Q v = evaluate(r.p, map) / den;
      require((!r.lo || v >= r.lhs) && (!r.hi || v <= r.rhs), "witness-row");
   }
   require(obj == c.optimum, "witness-objective");
   return x;
}
Q internal(SCIP *scip, const Q &v) {
   Q scale(SCIPgetTransObjscale(scip));
   require(scale > 0, "objective-scale");
   return (v - Q(SCIPgetOrigObjoffset(scip))) / scale - Q(SCIPgetTransObjoffset(scip));
}
// The data type has a name of its own: a second C++ definition of
// SCIP_RelaxData in the program would break the one-definition rule.
struct ServiceModelsData {
   SCIP_Bool enabled = TRUE;
   SCIP_Bool workbudget = FALSE;
   bool tried = false;
   double gate = 0;
   std::unique_ptr<Source> source;
};
ServiceModelsData *serviceModelsData(SCIP_RELAX *relax) {
   return reinterpret_cast<ServiceModelsData *>(SCIPrelaxGetData(relax));
}
} // namespace

static SCIP_DECL_RELAXINIT(initServiceModels) {
   auto d = serviceModelsData(relax);
   d->tried = false;
   d->gate = 0;
   d->source.reset();
   if (!d->enabled || SCIPgetSubscipDepth(scip) > 0)
      return SCIP_OKAY;
   auto start = std::chrono::steady_clock::now();
   try {
      d->source = capture(scip, d->workbudget);
   } catch (...) {
   }
   d->gate = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
   return SCIP_OKAY;
}
static SCIP_DECL_RELAXEXIT(exitServiceModels) {
   auto d = serviceModelsData(relax);
   bool applicable = d->source != nullptr;
   auto start = std::chrono::steady_clock::now();
   d->source.reset();
   if (d->enabled && !d->tried && SCIPgetSubscipDepth(scip) == 0)
      SCIPinfoMessage(
          scip, nullptr,
          "[feature] name=shared-service-models applicable=%d acted=0 seconds=%.9f\n", applicable,
          d->gate +
              std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count());
   return SCIP_OKAY;
}

static SCIP_DECL_RELAXFREE(freeServiceModels) {
   delete serviceModelsData(relax);
   SCIPrelaxSetData(relax, nullptr);
   return SCIP_OKAY;
}
static SCIP_DECL_RELAXEXEC(execServiceModels) {
   auto d = serviceModelsData(relax);
   *result = SCIP_DIDNOTRUN;
   if (!d->enabled || d->tried || SCIPgetDepth(scip) != 0 || SCIPgetSubscipDepth(scip) > 0)
      return SCIP_OKAY;
   d->tried = true;
   auto start = std::chrono::steady_clock::now();
   bool acted = false, finished = false;
   bool applicable = d->source != nullptr;
   std::string stop = d->source ? "proof" : "structure";
   long long nodes = 0;
   int guard = 0;
   // Without the work budget, a 2-second cooperative deadline bounds the attempt.
   // With it, only work counters do, and the clock enforces the solve's time limit.
   double deadline = d->workbudget ? 1e20 : std::max(0., 2. - d->gate);
   double time;
   SCIPgetRealParam(scip, "limits/time", &time);
   deadline = std::min(deadline, std::max(0., time - SCIPgetSolvingTime(scip)));
   Work work{start + std::chrono::duration_cast<std::chrono::steady_clock::duration>(
                         std::chrono::duration<double>(std::min(deadline, 1e9)))};
   work.sized = d->workbudget;
   if (work.sized)
      work.setupLimit = 4000000;
   try {
      if (d->source && deadline > 0) {
         auto &s = *d->source;
         Certificate proof = solve(
             s.model,
             [&](const std::vector<Pattern> &p) {
                work.check();
                return master(scip, s.model, p,
                              std::max(.001, std::chrono::duration<double>(
                                                 work.end - std::chrono::steady_clock::now())
                                                 .count()), work);
             },
             work);
         nodes = work.nodes;
         auto x = witness(scip, s, proof, work);
         work.charge(2 * x.size());
         Q bound = internal(scip, proof.optimum);
         double m = std::min(down(bound), SCIPtransformObj(scip, down(proof.optimum)));
         require(std::isfinite(m) && Q(m) <= bound, "objective-lower-enclosure");
         if (!scip_optimum::incumbentsCompatible(scip, m) ||
             (SCIPgetBestSol(scip) &&
              !incumbentPermits(Q(SCIPgetSolTransObj(scip, SCIPgetBestSol(scip))), bound,
                                SCIPepsilon(scip)))) {
            ++guard;
            throw Refuse("incumbent-guard");
         }
         SCIP_SOL *sol = nullptr;
         SCIP_CALL(SCIPcreateOrigSol(scip, &sol, nullptr));
         struct Owned {
            SCIP *s;
            SCIP_SOL **p;
            ~Owned() {
               if (*p != nullptr)
                  SCIPfreeSol(s, p);
            }
         } owned{scip, &sol};
         Q exactRounded = s.model.offset;
         std::vector<double> rounded;
         rounded.reserve(x.size());
         for (size_t j = 0; j < x.size(); ++j) {
            double v = asDouble(x[j]);
            rounded.push_back(v);
            SCIP_CALL(SCIPsetSolVal(scip, sol, s.vars[j], v));
            exactRounded += Q(SCIPvarGetObj(s.vars[j])) * Q(v);
         }
         SCIP_Bool orig = FALSE, stored = FALSE;
         SCIP_CALL(SCIPcheckSolOrig(scip, sol, &orig, FALSE, TRUE));
         require(orig, "native-witness");
         double v = SCIPgetSolTransObj(scip, sol);
         require(std::isfinite(v), "native-objective");
         Q upper = std::max(bound, std::max(internal(scip, exactRounded), Q(v)));
         require(publicationReady(upper, Q(m), SCIPepsilon(scip), SCIPisGE(scip, m, v)),
                 "precision");
         // Check the deadline before the native commit. Once stored, finish
         // the closure checks in this callback without reopening the search.
         work.check();
         // SCIP may canonicalize an original-space insertion, including
         // replacing its allocation. Identify the stored point by its exact
         // submitted original coordinates, then inspect its native objective.
         SCIP_CALL(SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
         acted = stored;
         require(stored, "witness-rejected");
         SCIP_SOL *storedwitness = nullptr;
         for (int k = 0; k < SCIPgetNSols(scip) && storedwitness == nullptr; ++k) {
            auto candidate = SCIPgetSols(scip)[k];
            bool same = true;
            for (size_t j = 0; j < rounded.size() && same; ++j)
               same = SCIPgetSolVal(scip, candidate, s.vars[j]) == rounded[j];
            if (same)
               storedwitness = candidate;
         }
         require(storedwitness != nullptr, "stored-witness-representation");
         SCIP_Bool storedfeasible = FALSE;
         SCIP_CALL(SCIPcheckSolOrig(scip, storedwitness, &storedfeasible, FALSE, TRUE));
         require(storedfeasible, "stored-native-witness");
         require(internal(scip, proof.optimum) == bound, "objective-map-changed");
         v = SCIPgetSolTransObj(scip, storedwitness);
         require(std::isfinite(v), "stored-witness-objective");
         require(SCIPgetBestSol(scip) != nullptr, "witness-rejected");
         double bestvalue = SCIPgetSolTransObj(scip, SCIPgetBestSol(scip));
         require(std::isfinite(bestvalue), "native-incumbent");
         if (!incumbentPermits(Q(bestvalue), bound, SCIPepsilon(scip))) {
            ++guard;
            throw Refuse("incumbent-guard");
         }
         upper = std::max(upper, Q(v));
         require(
             publicationReady(upper, Q(m), SCIPepsilon(scip),
                              SCIPisGE(scip, m, v) && SCIPisGE(scip, m, SCIPgetCutoffbound(scip))),
             "does-not-close");
         // A distinct tolerance-feasible incumbent can lie within epsilon of
         // the optimum. Only the checked witness may close this exact route.
         if (SCIPgetBestSol(scip) != storedwitness) {
            ++guard;
            throw Refuse("witness-not-best");
         }
         // Use main's common exact-optimum guard in both objective spaces (inline, so that the
         // publication tests can observe its native calls).
         // Native original-objective evaluation and retransport rounding must
         // satisfy the same absolute cap as the transformed closing comparison.
         require(scip_optimum::publicationAllowed(scip, m, storedwitness, stored),
                 "publication-contract");
         *lowerbound = m;
         *result = SCIP_SUCCESS;
         acted = true;
         finished = true;
         stop = "closed";
      }
   } catch (const Refuse &e) {
      stop = e.what();
      SCIPinfoMessage(scip, nullptr, "[shared-service-models] refusal=%s\n", stop.c_str());
   } catch (...) {
      stop = "exception";
   }
   nodes = work.nodes;
   d->source.reset(); // Charge the completed plan's cleanup before ordinary search.
   double elapsed =
       d->gate + std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
   SCIPinfoMessage(scip, nullptr,
                   "[feature] name=shared-service-models applicable=%d acted=%d seconds=%.9f\n",
                   applicable, acted, elapsed);
   SCIPinfoMessage(scip, nullptr,
                   "[shared-service-models] nodes=%lld setup=%lld guard_refusals=%d "
                   "exact_finishes=%d deadline=%.6f elapsed=%.9f\n",
                   nodes, work.setup, guard, finished, deadline, elapsed);
   return SCIP_OKAY;
}
SCIP_RETCODE SCIPincludeRelaxSharedservicemodels(SCIP *scip) {
   SCIP_RELAX *r = nullptr;
   auto d = new ServiceModelsData;
   SCIP_CALL(SCIPincludeRelaxBasic(scip, &r, "sharedservicemodels",
                                   "exact station-pattern objective certificates", 1000000, 0,
                                   execServiceModels, reinterpret_cast<SCIP_RELAXDATA *>(d)));
   SCIP_CALL(SCIPsetRelaxInit(scip, r, initServiceModels));
   SCIP_CALL(SCIPsetRelaxExit(scip, r, exitServiceModels));
   SCIP_CALL(SCIPsetRelaxFree(scip, r, freeServiceModels));
   // The switch also controls pre-presolve source capture; the root relaxator
   // consumes that captured model. Keep its declared presolving namespace.
   SCIP_CALL(SCIPaddBoolParam(scip, "presolving/sharedservicemodels/enabled",
                              "enable root station-pattern optimum certificates", &d->enabled,
                              FALSE, TRUE, nullptr, nullptr));
   SCIP_CALL(SCIPaddBoolParam(
       scip, "presolving/sharedservicemodels/workbudget",
       "bind the certificate on work counters instead of a 2-second deadline, count retained "
       "patterns by their storage, and start from the best choice among the proposal patterns",
       &d->workbudget, FALSE, FALSE, nullptr, nullptr));
   return SCIP_OKAY;
}
