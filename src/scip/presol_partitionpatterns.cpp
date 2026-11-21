/* Copyright (c) 2026. Licensed under the Apache License, Version 2.0. */
#include "scip/presol_partitionpatterns.h"
#include "lpi/lpi.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/floor_audit.hpp"
#include "scip/optimum_publication.h"
#include "scip/partition_scip_adapter.hpp"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"
#include "scip/pub_var.h"
#include "scip/struct_scip.h"
#include "scip/struct_set.h"
#include <cstring>
#include <memory>
#include <sstream>
#include <string>
using namespace partitionpatterns;
using namespace partitionpatterns::scipadapter;
struct SCIP_PresolData {
   SCIP_Bool enabled = TRUE;
   int searchlimit = 200000000;
   Plan plan;
   scip_floor::Audit audit{"partitionpatterns"};
};
namespace partitionpatterns {
namespace scipadapter {
constexpr int PRIORITY = 210000000;
Raw capture(SCIP_EXPR *expr, const std::map<SCIP_VAR *, int> &ids, int carrier, Budget &b, int depth = 0) {
   b.tick();
   if (depth > 256)
      throw Refusal("expression depth");
   const char *name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
   Raw r;
   int count = SCIPexprGetNChildren(expr);
   auto children = SCIPexprGetChildren(expr);
   if (!strcmp(name, "val")) {
      Q v = exact(SCIPgetValueExprValue(expr));
      term(r.p, {}, v);
      r.m = r.mb = absq(v);
      return r;
   }
   if (!strcmp(name, "var")) {
      auto it = ids.find(SCIPgetVarExprVar(expr));
      if (it == ids.end())
         throw Refusal("foreign variable");
      term(r.p, {it->second}, Q(1));
      r.m = r.h = 1;
      r.degree = 1;
      if (it->second == carrier)
         r.mt = 1;
      else
         r.mb = 1;
      return r;
   }
   if (!strcmp(name, "sum")) {
      Q constant = exact(SCIPgetConstantExprSum(expr));
      term(r.p, {}, constant);
      r.m = r.mb = absq(constant);
      for (int i = 0; i < count; ++i) {
         Raw c = capture(children[i], ids, carrier, b, depth + 1);
         Q a = exact(SCIPgetCoefsExprSum(expr)[i]);
         for (const auto &t : c.p)
            term(r.p, t.first, checked(a * t.second));
         r.m = checked(r.m + absq(a) * c.m);
         r.mb = checked(r.mb + absq(a) * c.mb);
         r.mt = checked(r.mt + absq(a) * c.mt);
         r.h = checked(r.h + absq(a) * c.h);
         r.visits += c.visits + 1;
         r.degree = std::max(r.degree, c.degree);
      }
      return r;
   }
   if (!strcmp(name, "prod") || !strcmp(name, "pow")) {
      int exponent = 1;
      if (!strcmp(name, "pow")) {
         double e = SCIPgetExponentExprPow(expr);
         if (count != 1 || e != std::floor(e) || e < 0 || e > 2)
            throw Refusal("power");
         exponent = static_cast<int>(e);
      }
      Q factor = !strcmp(name, "prod") ? exact(SCIPgetCoefExprProduct(expr)) : Q(1);
      term(r.p, {}, factor);
      r.m = r.mb = absq(factor);
      for (int i = 0; i < count; ++i) {
         Raw c = capture(children[i], ids, carrier, b, depth + 1);
         int times = !strcmp(name, "prod") ? 1 : exponent;
         for (int j = 0; j < times; ++j) {
            if (r.degree + c.degree > 2 || (r.mt != 0 && c.degree != 0) || (c.mt != 0 && r.degree != 0))
               throw Refusal("degree or carrier product");
            r.p = product(r.p, c.p, b, carrier);
            r.h = checked(r.h * c.m + r.m * c.h);
            r.mt = checked(r.mt * c.mb + r.mb * c.mt);
            r.mb = checked(r.mb * c.mb);
            r.m = checked(r.m * c.m);
            r.degree += c.degree;
         }
         r.visits += c.visits + times + 1;
      }
      return r;
   }
   throw Refusal("expression operator");
}
Q margin(const Raw &raw, const Q &side, const Q &eps) {
   Q eta = eps;
   Q h = raw.h * (1 + eta), m = raw.m * (1 + eta) * (1 + eta);
   Q ku = Q(Big(8 * raw.visits + 64), Big(1) << 53);
   if (ku >= 1)
      throw Refusal("evaluation range");
   Q phi = ku / (1 - ku) * (m + absq(side));
   Q tau = eps * std::max(Q(1), std::max(absq(side), h * (1 + eta))) / (1 - eps);
   return 2 * (tau + phi + eta * h);
}
Source read(SCIP *scip, Budget &budget) {
   Source s;
   s.epsilon = exact(SCIPfeastol(scip));
   if (s.epsilon <= 0 || s.epsilon >= Q(1, 100))
      throw Refusal("feasibility tolerance");
   int nv = SCIPgetNVars(scip);
   if (nv == 0)
      throw Refusal("no variables");
   std::map<SCIP_VAR *, int> ids;
   for (int i = 0; i < nv; ++i) {
      budget.tick();
      SCIP_VAR *v = SCIPgetVars(scip)[i];
      double lo = SCIPvarGetLbGlobal(v), hi = SCIPvarGetUbGlobal(v);
      auto type = SCIPvarGetType(v);
      bool binary = (type == SCIP_VARTYPE_BINARY || type == SCIP_VARTYPE_INTEGER) && (lo == 0 || lo == 1) &&
                    (hi == 0 || hi == 1) && lo <= hi;
      if (!binary) {
         if (s.carrier >= 0 || type != SCIP_VARTYPE_CONTINUOUS || !SCIPisInfinity(scip, -lo) ||
             !SCIPisInfinity(scip, hi))
            throw Refusal("domain");
         s.carrier = i;
      }
      ids[v] = i;
      s.vars.push_back(v);
      s.bounds.emplace_back(binary ? exact(lo) : Q(0), binary ? exact(hi) : Q(0));
      term(s.obj, {i}, exact(SCIPvarGetObj(v)));
   }
   term(s.obj, {}, exact(SCIPgetTransObjoffset(scip)));
   s.binaryobj = s.obj;
   std::map<SCIP_VAR *, int> originalids;
   for (int i = 0; i < SCIPgetNOrigVars(scip); ++i) {
      SCIP_VAR *v = nullptr;
      if (SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[i], &v) != SCIP_OKAY)
         throw Refusal("original variable mapping");
      auto it = ids.find(v);
      if (it == ids.end())
         throw Refusal("original variable mapping");
      SCIP_VAR *original = SCIPgetOrigVars(scip)[i];
      if (it->second != s.carrier) {
         auto type = SCIPvarGetType(original);
         if ((type != SCIP_VARTYPE_BINARY && type != SCIP_VARTYPE_INTEGER) ||
             exact(SCIPvarGetLbOriginal(original)) != s.bounds[it->second].first ||
             exact(SCIPvarGetUbOriginal(original)) != s.bounds[it->second].second)
            throw Refusal("original binary domain");
      }
      Q scale = exact(SCIPgetTransObjscale(scip)) * Q(int(SCIPgetObjsense(scip)));
      if (exact(SCIPvarGetObj(original)) != exact(SCIPvarGetObj(v)) * scale)
         throw Refusal("original objective rounding");
      originalids[original] = it->second;
   }
   std::vector<SourceRow> originalrows;
   for (int pass = 0; pass < 2; ++pass) {
      const auto &mapping = pass == 0 ? originalids : ids;
      for (int j = 0; j < (pass == 0 ? SCIPgetNOrigConss(scip) : SCIPgetNConss(scip)); ++j) {
         budget.tick();
         SCIP_CONS *c = (pass == 0 ? SCIPgetOrigConss(scip) : SCIPgetConss(scip))[j];
         if (pass == 1 && (!SCIPconsIsActive(c) || !SCIPconsIsEnabled(c) || !SCIPconsIsChecked(c) ||
                           !SCIPconsIsEnforced(c) || SCIPconsIsLocal(c) || SCIPconsIsModifiable(c)))
            throw Refusal("constraint flags");
         SourceRow row;
         row.cons = c;
         const char *handler = SCIPconshdlrGetName(SCIPconsGetHdlr(c));
         double lo, hi;
         if (!strcmp(handler, "linear")) {
            lo = SCIPgetLhsLinear(scip, c);
            hi = SCIPgetRhsLinear(scip, c);
            std::set<SCIP_VAR *> seen;
            for (int k = 0; k < SCIPgetNVarsLinear(scip, c); ++k) {
               budget.tick();
               auto v = SCIPgetVarsLinear(scip, c)[k];
               if (!seen.insert(v).second || !mapping.count(v))
                  throw Refusal("repeated or foreign linear column");
               Q a = exact(SCIPgetValsLinear(scip, c)[k]);
               term(row.p, {mapping.at(v)}, a);
               row.raw.m += absq(a);
               row.raw.h += absq(a);
               if (mapping.at(v) == s.carrier)
                  row.raw.mt += absq(a);
               else
                  row.raw.mb += absq(a);
               row.raw.visits += 2;
            }
            row.raw.p = row.p;
         } else if (!strcmp(handler, "nonlinear")) {
            lo = SCIPgetLhsNonlinear(c);
            hi = SCIPgetRhsNonlinear(c);
            row.raw = capture(SCIPgetExprNonlinear(c), mapping, s.carrier, budget);
            row.p = row.raw.p;
         } else
            throw Refusal("constraint handler");
         row.haslo = !SCIPisInfinity(scip, -lo);
         row.hashi = !SCIPisInfinity(scip, hi);
         if (row.haslo)
            row.lo = exact(lo);
         if (row.hashi)
            row.hi = exact(hi);
         if (!row.haslo && !row.hashi)
            throw Refusal("row without finite side");
         if (pass == 0)
            originalrows.push_back(row);
         else
            s.original.push_back(row);
      }
   }
   std::map<Poly, std::vector<Q>> originals;
   std::map<Poly, Raw> rawprograms;
   auto remember = [&](const Poly &p, Raw r, const Q &side) {
      r.h = std::max(r.h, absq(side));
      auto &a = rawprograms[p];
      a.m = std::max(a.m, r.m);
      a.mb = std::max(a.mb, r.mb);
      a.mt = std::max(a.mt, r.mt);
      a.h = std::max(a.h, r.h);
      a.visits = std::max(a.visits, r.visits);
   };
   auto merge = [&](SourceRow &row, const Poly &p) {
      const auto &a = rawprograms.at(p);
      row.raw.m = std::max(row.raw.m, a.m);
      row.raw.mb = std::max(row.raw.mb, a.mb);
      row.raw.mt = std::max(row.raw.mt, a.mt);
      row.raw.h = std::max(row.raw.h, a.h);
      row.raw.visits = std::max(row.raw.visits, a.visits);
   };
   for (const auto &row : originalrows) {
      if (row.hashi) {
         Poly p = row.p;
         term(p, {}, -row.hi);
         originals[p].push_back(margin(row.raw, row.hi, s.epsilon));
         remember(p, row.raw, row.hi);
      }
      if (row.haslo) {
         Poly p = negate(row.p);
         term(p, {}, row.lo);
         originals[p].push_back(margin(row.raw, row.lo, s.epsilon));
         remember(p, row.raw, row.lo);
      }
   }
   for (auto &row : s.original) {
      if (row.hashi) {
         Poly p = row.p;
         term(p, {}, -row.hi);
         if (!originals.count(p) || originals[p].empty())
            throw Refusal("original row identity");
         originals[p].pop_back();
         merge(row, p);
      }
      if (row.haslo) {
         Poly p = negate(row.p);
         term(p, {}, row.lo);
         if (!originals.count(p) || originals[p].empty())
            throw Refusal("original row identity");
         originals[p].pop_back();
         merge(row, p);
      }
   }
   for (const auto &item : originals)
      if (!item.second.empty())
         throw Refusal("uncaptured original row");

   int epi = -1;
   if (s.carrier >= 0) {
      auto it = s.obj.find({s.carrier});
      if (it == s.obj.end() || it->second == 0)
         throw Refusal("carrier objective");
      s.carriercoef = it->second;
      for (const auto &row : s.original)
         if (row.raw.mt != 0 && !row.p.count({s.carrier}))
            throw Refusal("raw carrier cancellation");
      for (int j = 0; j < (int)s.original.size(); ++j)
         for (const auto &t : s.original[j].p)
            if (std::find(t.first.begin(), t.first.end(), s.carrier) != t.first.end()) {
               if (t.first != Key{s.carrier} || (epi >= 0 && epi != j))
                  throw Refusal("carrier ownership");
               epi = j;
            }
      if (epi < 0)
         throw Refusal("carrier row");
      const auto &r = s.original[epi];
      Q a = r.p.at({s.carrier});
      bool equality = r.haslo && r.hashi && r.lo == r.hi;
      Q side;
      if (a * s.carriercoef < 0 && r.hashi && !r.haslo)
         side = r.hi;
      else if (a * s.carriercoef > 0 && r.haslo && !r.hashi)
         side = r.lo;
      else if (equality)
         side = r.lo;
      else
         throw Refusal("carrier direction");
      s.epiraw = r.raw;
      s.episide = side;
      s.epicoef = a;
      s.lift = r.p;
      s.lift.erase({s.carrier});
      term(s.lift, {}, -side);
      for (auto &t : s.lift)
         t.second = checked(-t.second / a);
      s.binaryobj.erase({s.carrier});
      for (const auto &t : s.lift)
         term(s.binaryobj, t.first, checked(s.carriercoef * t.second));
   }
   std::map<int, Poly> maps;
   int at = 0;
   for (int i = 0; i < nv; ++i)
      if (i != s.carrier)
         maps[i] = {{{at++}, Q(1)}};
   for (int j = 0; j < (int)s.original.size(); ++j)
      if (j != epi) {
         const auto &r = s.original[j];
         if (r.hashi) {
            Poly p = r.p;
            term(p, {}, -r.hi);
            Q a = margin(r.raw, r.hi, s.epsilon);
            s.rows.push_back({substitute(p, maps), a, a});
         }
         if (r.haslo) {
            Poly p = negate(r.p);
            term(p, {}, r.lo);
            Q a = margin(r.raw, r.lo, s.epsilon);
            s.rows.push_back({substitute(p, maps), a, a});
         }
      }
   at = 0;
   for (int i = 0; i < nv; ++i)
      if (i != s.carrier) {
         if (s.bounds[i].first == s.bounds[i].second) {
            Q bit = s.bounds[i].first;
            Poly p;
            term(p, {at}, bit == 0 ? Q(1) : Q(-1));
            if (bit != 0)
               term(p, {}, bit);
            Q a = 4 * s.epsilon;
            s.rows.push_back({p, a, a});
         }
         ++at;
      }
   s.binaryobj = substitute(s.binaryobj, maps);
   return s;
}
void supported(SCIP *scip) {
   if (SCIPisExact(scip) || SCIPgetNActivePricers(scip) || SCIPgetNActiveBenders(scip) ||
       SCIPinProbing(scip) || SCIPgetSubscipDepth(scip))
      throw Refusal("unsupported solver mode");
   SCIP_Bool reopt = FALSE;
   SCIPgetBoolParam(scip, "reoptimization/enable", &reopt);
   if (reopt)
      throw Refusal("reoptimization");
   const std::set<std::string> known{"integral", "fixedvar",  "components", "countsols",
                                     "benders",  "benderslp", "exactsol"};
   for (int j = 0; j < SCIPgetNConshdlrs(scip); ++j) {
      auto h = SCIPgetConshdlrs(scip)[j];
      if (!SCIPconshdlrNeedsCons(h) && !known.count(SCIPconshdlrGetName(h)))
         throw Refusal("implicit handler");
   }
   SCIP_Bool counting = FALSE;
   SCIPgetBoolParam(scip, "constraints/countsols/active", &counting);
   if (counting)
      throw Refusal("counting");
}
std::vector<I> lpProposal(SCIP *scip, const Pool &pool, int n, double seconds) {
   uint64_t memberships = 0;
   for (const auto &c : pool.data())
      memberships += size(c.cover);
   if (memberships * 64 + pool.data().size() * 160 > 160 * 1024 * 1024 ||
       pool.storageBytes() + memberships * 64 + pool.data().size() * 160 > 256 * 1024 * 1024)
      return {};
   SCIP_LPI *lpi = nullptr;
   if (SCIPlpiCreate(&lpi, SCIPgetMessagehdlr(scip), "partitionpatterns", SCIP_OBJSEN_MINIMIZE) != SCIP_OKAY)
      return {};
   std::vector<I> answer;
   std::vector<double> obj, lb, ub, vals, sides(n, 1), dual(n);
   std::vector<int> beg, ind;
   for (const auto &c : pool.data()) {
      beg.push_back(ind.size());
      obj.push_back(static_cast<double>(c.cost));
      lb.push_back(0);
      ub.push_back(SCIPlpiInfinity(lpi));
      for (Mask b = c.cover; b; b &= b - 1) {
         ind.push_back(first(b));
         vals.push_back(1);
      }
   }
   SCIP_RETCODE code =
       SCIPlpiLoadColLP(lpi, SCIP_OBJSEN_MINIMIZE, obj.size(), obj.data(), lb.data(), ub.data(), nullptr, n,
                        sides.data(), sides.data(), nullptr, ind.size(), beg.data(), ind.data(), vals.data());
   if (code == SCIP_OKAY)
      code = SCIPlpiSetIntpar(lpi, SCIP_LPPAR_LPINFO, 0);
   if (code == SCIP_OKAY)
      code = SCIPlpiSetRealpar(lpi, SCIP_LPPAR_LPTILIM, seconds);
   if (code == SCIP_OKAY)
      code = SCIPlpiSolveDual(lpi);
   if (code == SCIP_OKAY && SCIPlpiIsDualFeasible(lpi) &&
       SCIPlpiGetSol(lpi, nullptr, nullptr, dual.data(), nullptr, nullptr) == SCIP_OKAY) {
      bool valid = true;
      for (double v : dual) {
         if (!std::isfinite(v) || std::abs(v) > std::ldexp(1., 90)) {
            valid = false;
            break;
         }
         answer.push_back(static_cast<I>(std::round(v)));
      }
      if (!valid)
         answer.clear();
   }
   SCIPlpiFree(&lpi);
   return answer;
}
Q safeBound(const Source &source, Q bound) {
   Q eta = source.epsilon, H(0);
   for (const auto &t : source.binaryobj)
      if (!t.first.empty())
         H += absq(t.second) * Q(Big(t.first.size())) * (t.first.size() == 2 ? 1 + eta : Q(1));
   bound -= eta * H;
   if (source.carrier >= 0) {
      Q M(0);
      for (const auto &t : source.lift)
         M += absq(t.second) * (t.first.size() == 2   ? (1 + eta) * (1 + eta)
                                : t.first.size() == 1 ? 1 + eta
                                                      : Q(1));
      Q ku(Big(8 * source.epiraw.visits + 64), Big(1) << 53);
      if (ku >= 1)
         throw Refusal("epigraph evaluation");
      Q gamma = ku / (1 - ku);
      Q norm = absq(source.epicoef);
      Q tau = eta * std::max(Q(1), std::max(absq(source.episide), source.epiraw.h * (1 + eta) * (1 + eta))) /
              (1 - eta);
      Q alpha = gamma * source.epiraw.mt / norm + eta / (1 - eta);
      Q beta = (tau + gamma * source.epiraw.mb * (1 + eta) * (1 + eta)) / norm;
      if (alpha >= 1)
         throw Refusal("epigraph allowance");
      Q E = (beta + 2 * alpha * M) / (1 - alpha);
      bound -= absq(source.carriercoef) * E;
   }
   Q MB(0);
   for (const auto &t : source.obj)
      if (t.first != Key{source.carrier})
         MB += absq(t.second) * (t.first.empty() ? Q(1) : 1 + eta);
   Q ku(Big(4 * source.vars.size() + 16), Big(1) << 53);
   if (ku >= 1)
      throw Refusal("objective evaluation");
   bound -= ku / (1 - ku) * (absq(bound) + 2 * MB);
   return bound;
}
Q publicationBound(const Source &source, const Pool &pool, const Structure &st, const Q &optimum) {
   if (!pool.pubok || !st.publication)
      throw Refusal("publication ambiguity");
   return safeBound(source, optimum);
}
void marker(SCIP *scip, Plan &p) {
   if (p.printed || !p.enabled || SCIPgetSubscipDepth(scip) > 0)
      return;
   p.printed = true;
   SCIPinfoMessage(scip, nullptr, "[feature] name=partitionpatterns applicable=%d acted=%d seconds=%.9f\n",
                   p.applicable, p.acted, p.seconds);
   SCIPinfoMessage(
       scip, nullptr,
       "[partitionpatterns] outcome=%s columns=%llu scans=%llu enumeration=%.9f search=%.9f reason=%s\n",
       p.outcome.c_str(), (unsigned long long)p.columns, (unsigned long long)p.scans, p.enumeration, p.search,
       p.reason.c_str());
   if (p.acted && (p.outcome == "bound-L" || p.outcome == "bound-target")) {
      std::ostringstream exactvalue;
      exactvalue << p.exactbound;
      SCIPinfoMessage(scip, nullptr, "[partitionpatterns] source_exact=%s safe=%.17g units=transformed\n",
                      exactvalue.str().c_str(), number(p.acceptedbound));
   }
}
SCIP_RETCODE checkWinner(SCIP *scip, const Source &source, const std::vector<Q> &x, const Q &optimum, SCIP_Bool *feasible,
                         SCIP_SOL **output) {
   *feasible = FALSE;
   if (value(source.obj, x) != optimum)
      return SCIP_OKAY;
   for (size_t i = 0; i < x.size(); ++i) {
      if (exact(number(x[i])) != x[i])
         return SCIP_OKAY;
      if (int(i) != source.carrier && (x[i] < source.bounds[i].first || x[i] > source.bounds[i].second))
         return SCIP_OKAY;
   }
   for (const auto &row : source.original) {
      Q v = value(row.p, x);
      if ((row.haslo && v < row.lo) || (row.hashi && v > row.hi))
         return SCIP_OKAY;
   }
   SCIP_CALL(SCIPcreateSol(scip, output, nullptr));
   for (size_t i = 0; i < x.size(); ++i)
      SCIP_CALL(SCIPsetSolVal(scip, *output, source.vars[i], number(x[i])));
   SCIP_CALL(SCIPcheckSolOrig(scip, *output, feasible, FALSE, TRUE));
   if (*feasible)
      SCIP_CALL(SCIPcheckSol(scip, *output, FALSE, TRUE, TRUE, TRUE, TRUE, feasible));
   return SCIP_OKAY;
}
} // namespace scipadapter
} // namespace partitionpatterns
namespace {
SCIP_DECL_PRESOLCOPY(copyPatterns) {
   SCIP_CALL(SCIPincludePresolPartitionpatterns(scip));
   return SCIP_OKAY;
}
SCIP_DECL_PRESOLFREE(freePatterns) {
   delete SCIPpresolGetData(presol);
   SCIPpresolSetData(presol, nullptr);
   return SCIP_OKAY;
}
SCIP_DECL_PRESOLINIT(initPatterns) {
   auto &p = SCIPpresolGetData(presol)->plan;
   p = Plan();
   p.enabled = SCIPpresolGetData(presol)->enabled;
   return SCIP_OKAY;
}
SCIP_DECL_PRESOLINITPRE(initprePatterns) {
   auto *data = SCIPpresolGetData(presol);
   auto &p = data->plan;
   if (!p.enabled || p.attempted)
      return SCIP_OKAY;
   p.attempted = true;
   double limit;
   SCIP_CALL(SCIPgetRealParam(scip, "limits/time", &limit));
   Budget budget(std::min(30., std::max(0., limit - SCIPgetSolvingTime(scip)) / 2));
   p.deadline = budget.start + std::chrono::duration_cast<std::chrono::steady_clock::duration>(
                                   std::chrono::duration<double>(budget.seconds));
   try {
      supported(scip);
      for (int j = 0; j < SCIPgetNPresols(scip); ++j)
         if (scip->set->presols[j] != presol && SCIPpresolGetPriority(scip->set->presols[j]) == PRIORITY)
            throw Refusal("plugin priority collision");
      Source source = read(scip, budget);
      (void)recognize(source.vars.size() - (source.carrier >= 0), source.binaryobj, source.rows, budget, true);
      p.applicable = true;
      Structure st = recognize(source.vars.size() - (source.carrier >= 0), source.binaryobj, source.rows, budget);
      Big den = 1;
      for (const auto &g : st.groups)
         den = lcm(den, denominator(g.cost));
      Pool pool(budget, st.n);
      pool.generate(st, den);
      p.columns = pool.data().size();
      p.enumeration = pool.enumseconds;
      double proposalend = budget.elapsed() + std::max(0., budget.seconds - budget.elapsed()) / 4;
      std::vector<std::vector<I>> proposals;
      auto pi = lpProposal(scip, pool, st.n, std::max(.001, proposalend - budget.elapsed()));
      if (!pi.empty())
         proposals.push_back(pi);
      proposals.push_back(pool.ascent(std::max(0., proposalend - budget.elapsed())));
      Proof proof = pool.prove(proposals, SCIPpresolGetData(presol)->searchlimit);
      p.scans = pool.searchscans;
      p.search = pool.searchseconds;
      Q optimum = st.offset + Q(Big(proof.bound), den * 65536);
      if (proof.complete) {
         std::vector<Q> binary(source.vars.size() - (source.carrier >= 0), Q(0));
         if (st.kind == 'P') {
            std::vector<int> labels(st.n, -1);
            int label = 0;
            for (size_t j : proof.winner) {
               for (Mask b = pool.data()[j].cover; b; b &= b - 1)
                  labels[first(b)] = label;
               ++label;
            }
            for (const auto &e : st.ends)
               binary[e.first] = Q(labels[e.second.first] != labels[e.second.second]);
         } else
            for (size_t j : proof.winner) {
               const auto &c = pool.data()[j];
               const auto &g = st.groups[c.group];
               for (int i = 0; i < (int)g.reverse.size(); ++i)
                  if (c.pattern >> i & 1)
                     binary[g.reverse[i]] = 1;
            }
         std::vector<Q> x(source.vars.size());
         int at = 0;
         for (int i = 0; i < (int)x.size(); ++i)
            if (i != source.carrier)
               x[i] = binary[at++];
         if (source.carrier >= 0)
            x[source.carrier] = value(source.lift, x);
         p.exactbound = optimum;
         SCIP_Bool feasible;
         SCIP_SOL *sol = nullptr;
         SCIP_RETCODE code = checkWinner(scip, source, x, optimum, &feasible, &sol);
         if (sol)
            SCIP_CALL(SCIPfreeSol(scip, &sol));
         SCIP_CALL(code);
         if (!feasible)
            throw Refusal("native winner check");
         budget.check();
         p.source = std::move(source);
         p.winner = std::move(x);
         p.ready = true;
      } else {
         Q rhs = publicationBound(source, pool, st, optimum);
         p.exactbound = optimum;
         double largest = 0;
         for (auto v : source.vars)
            largest = std::max(largest, std::fabs(SCIPvarGetObj(v)));
         int exponent = 0;
         std::frexp(largest, &exponent);
         double scale = std::ldexp(1., -exponent);
         Q side = (rhs - exact(SCIPgetTransObjoffset(scip))) * exact(scale);
         double lower = down(side);
         if (exact(lower) > side)
            throw Refusal("bound rounding");
         p.acceptedbound = exact(lower) / exact(scale) + exact(SCIPgetTransObjoffset(scip));
         std::vector<double> coefs;
         for (auto v : source.vars)
            coefs.push_back(SCIPvarGetObj(v) * scale);
         SCIP_CONS *cons = nullptr;
         SCIP_CALL(SCIPcreateConsLinear(scip, &cons, "partitionpatterns_bound", source.vars.size(),
                                        source.vars.data(), coefs.data(), lower, SCIPinfinity(scip), TRUE,
                                        TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE));
         // SCIP may delete small coefficients while constructing a linear row.
         // Certify the stored row, not merely the proposed coefficients.
         std::map<SCIP_VAR *, double> expected, storedrow;
         for (size_t i = 0; i < coefs.size(); ++i)
            if (SCIPvarGetObj(source.vars[i]) != 0)
               expected[source.vars[i]] = SCIPvarGetObj(source.vars[i]) * scale;
         bool validrow = SCIPgetLhsLinear(scip, cons) == lower &&
             SCIPisInfinity(scip, SCIPgetRhsLinear(scip, cons));
         for (int i = 0; i < SCIPgetNVarsLinear(scip, cons); ++i) {
            auto v = SCIPgetVarsLinear(scip, cons)[i];
            if (storedrow.count(v)) validrow = false;
            storedrow[v] = SCIPgetValsLinear(scip, cons)[i];
         }
         if (!validrow || storedrow != expected) {
            SCIP_CALL(SCIPreleaseCons(scip, &cons));
            throw Refusal("stored bound row changed");
         }
         // A violation by a stored solution would contradict the paid allowance.
         try {
            if (!data->audit.snapshot(scip, cons))
               throw Refusal("floor audit mapping");
            for (int k = 0; k < SCIPgetNSols(scip); ++k)
               if (!data->audit.accepts(scip, SCIPgetSols(scip)[k]))
                  throw Refusal("incumbent below paid bound");
         } catch (...) {
            SCIP_CALL(SCIPreleaseCons(scip, &cons));
            throw;
         }
         SCIP_RETCODE code = SCIPaddCons(scip, cons);
         SCIP_CALL(SCIPreleaseCons(scip, &cons));
         SCIP_CALL(code);
         SCIP_CALL(data->audit.arm(scip));
         p.acted = true;
         p.outcome = proof.target ? "bound-target" : "bound-L";
      }
   } catch (const Refusal &e) {
      p.reason = e.what();
   } catch (const std::bad_alloc &) {
      p.reason = "allocation";
   }
   p.seconds = budget.elapsed();
   return SCIP_OKAY;
}
SCIP_DECL_PRESOLEXEC(execPatterns) {
   *result = SCIP_DIDNOTRUN;
   auto &p = SCIPpresolGetData(presol)->plan;
   if (!p.enabled || !p.ready)
      return SCIP_OKAY;
   *result = SCIP_DIDNOTFIND;
   p.ready = false;
   auto started = std::chrono::steady_clock::now();
   try {
      if (!SCIPallowStrongDualReds(scip) || SCIPisStopped(scip))
         throw Refusal("dual reductions unavailable");
      Budget budget(
          std::max(0., std::chrono::duration<double>(p.deadline - std::chrono::steady_clock::now()).count()));
      Source current = read(scip, budget);
      if (current.vars != p.source.vars || current.obj != p.source.obj || current.bounds != p.source.bounds ||
          current.original.size() != p.source.original.size())
         throw Refusal("changed presolve state");
      for (size_t j = 0; j < current.original.size(); ++j) {
         const auto &a = current.original[j];
         const auto &b = p.source.original[j];
         if (a.cons != b.cons || a.p != b.p || a.haslo != b.haslo || a.hashi != b.hashi || a.lo != b.lo ||
             a.hi != b.hi)
            throw Refusal("changed rows");
      }
      SCIP_Bool feasible;
      SCIP_SOL *sol = nullptr;
      SCIP_RETCODE code = checkWinner(scip, current, p.winner, p.exactbound, &feasible, &sol);
      if (code != SCIP_OKAY) {
         if (sol)
            SCIPfreeSol(scip, &sol);
         return code;
      }
      if (!feasible) {
         if (sol)
            SCIPfreeSol(scip, &sol);
         throw Refusal("changed winner feasibility");
      }
      // Fixing every variable publishes the exact optimum without a tolerance allowance: the exact-optimum
      // exception. No stored solution may lie below it, and the stored witness must be the best solution.
      // exactbound includes the transformed offset; SCIP's transformed solution values exclude it.
      const scip_optimum::Rational minimum = scip_optimum::Rational(p.exactbound.numerator(), p.exactbound.denominator())
         - scip_optimum::Rational(SCIPgetTransObjoffset(scip));
      if (!scip_optimum::incumbentsCompatible(scip, minimum)) {
         SCIP_CALL(SCIPfreeSol(scip, &sol));
         throw Refusal("incumbent below optimum");
      }
      SCIP_Bool stored = FALSE;
      SCIP_RETCODE trycode = SCIPtrySol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored);
      SCIP_SOL *best = trycode == SCIP_OKAY ? scip_optimum::bestWithValues(scip, sol) : nullptr;
      SCIP_CALL(SCIPfreeSol(scip, &sol));
      SCIP_CALL(trycode);
      if (SCIPisStopped(scip) || !scip_optimum::publicationAllowed(scip, minimum, best, best != nullptr))
         throw Refusal("winner publication");
      for (size_t i = 0; i < current.vars.size(); ++i) {
         SCIP_Bool infeasible, fixed;
         SCIP_CALL(SCIPfixVar(scip, current.vars[i], number(p.winner[i]), &infeasible, &fixed));
         if (infeasible) {
            // Preflight checked this fixing. A later internal contradiction is
            // a cutoff, never a partially applied refusal or an error result.
            *result = SCIP_CUTOFF;
            p.acted = true;
            p.outcome = "proof-finish";
            return SCIP_OKAY;
         }
         if (fixed)
            ++*nfixedvars;
      }
      p.acted = true;
      p.outcome = "proof-finish";
      *result = SCIP_SUCCESS;
   } catch (const Refusal &e) {
      p.reason = e.what();
   }
   p.seconds += std::chrono::duration<double>(std::chrono::steady_clock::now() - started).count();
   return SCIP_OKAY;
}
SCIP_DECL_PRESOLEXITPRE(exitprePatterns) {
   marker(scip, SCIPpresolGetData(presol)->plan);
   return SCIP_OKAY;
}
} // namespace
SCIP_RETCODE SCIPincludePresolPartitionpatterns(SCIP *scip) {
   auto *data = new SCIP_PRESOLDATA();
   SCIP_PRESOL *p = nullptr;
   SCIP_CALL(SCIPincludePresolBasic(scip, &p, "partitionpatterns", "certified binary partition patterns",
                                    PRIORITY, 1, SCIP_PRESOLTIMING_FAST, execPatterns, data));
   SCIP_CALL(SCIPsetPresolCopy(scip, p, copyPatterns));
   SCIP_CALL(SCIPsetPresolFree(scip, p, freePatterns));
   SCIP_CALL(SCIPsetPresolInit(scip, p, initPatterns));
   SCIP_CALL(SCIPsetPresolInitpre(scip, p, initprePatterns));
   SCIP_CALL(SCIPsetPresolExitpre(scip, p, exitprePatterns));
   SCIP_CALL(data->audit.include(scip));
   // SCIP parameters use SCIP_Bool storage, which is unsigned int on supported builds.
   SCIP_CALL(SCIPaddBoolParam(scip, "presolving/partitionpatterns/enabled",
                              "enable certified partition pattern proof", &data->enabled, FALSE, TRUE,
                              nullptr, nullptr));
   SCIP_CALL(SCIPaddIntParam(scip, "presolving/partitionpatterns/searchlimit",
                             "maximum scanned cover-search children (bounds only on interruption)",
                             &data->searchlimit, TRUE, 200000000, 0, 200000000, nullptr, nullptr));
   return SCIP_OKAY;
}

SCIP_RETCODE SCIPpartitionpatternsScan(SCIP *scip, SCIP_Bool *applicable) {
   *applicable = FALSE;
   try {
      Budget b(30.);
      Source s = read(scip, b);
      (void)recognize(s.vars.size() - (s.carrier >= 0), s.binaryobj, s.rows, b, true);
      *applicable = TRUE;
   } catch (const Refusal &) {
   } catch (const std::bad_alloc &) {
   }
   return SCIP_OKAY;
}
