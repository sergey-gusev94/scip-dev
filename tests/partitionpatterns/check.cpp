/* Copyright (c) 2026. Licensed under the Apache License, Version 2.0. */
#include "scip/pub_presol.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/set.h"
#include "scip/struct_scip.h"
#ifdef PARTITION_CANDIDATE
#include "scip/cons_linear.h"
#include "scip/partition_scip_adapter.hpp"
#include "scip/presol_partitionpatterns.h"
using namespace partitionpatterns;
using namespace partitionpatterns::scipadapter;
#endif
#include <iostream>
#include <random>
#include <set>
#include <string>
#ifdef PARTITION_CANDIDATE
SCIP_DECL_PRESOLINITPRE(invalidWinner) {
   auto &p = SCIPpresolGetData(SCIPfindPresol(scip, "partitionpatterns"))->plan;
   Budget b(10);
   p.source = read(scip, b);
   p.winner.assign(p.source.vars.size(), Q(0));
   p.winner[0] = 1;
   p.winner[p.source.carrier] = Q(1, 2);
   p.exactbound = value(p.source.obj, p.winner);
   p.ready = true;
   p.deadline = std::chrono::steady_clock::now() + std::chrono::seconds(10);
   return SCIP_OKAY;
}
SCIP_DECL_PRESOLINITPRE(changePremise) {
   SCIP_CONS *original = SCIPgetOrigConss(scip)[0], *transformed = nullptr;
   SCIP_CALL(SCIPgetTransformedCons(scip, original, &transformed));
   SCIP_CALL(SCIPchgRhsLinear(scip, original, .25));
   SCIP_CALL(SCIPchgRhsLinear(scip, transformed, .25));
   return SCIP_OKAY;
}
/* A stored solution at initpre: e0 = suppliedvalue, every other variable zero. A checked one
 * passes SCIP's own check; an unchecked one stands for any stored point below a paid bound. */
static double suppliedvalue = 0;
static bool suppliedchecked = true;
static SCIP_Bool suppliedstored = FALSE;
SCIP_DECL_PRESOLINITPRE(supplyIncumbent) {
   SCIP_VAR *e0 = nullptr;
   SCIP_CALL(SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[0], &e0));
   SCIP_SOL *sol = nullptr;
   SCIP_CALL(SCIPcreateSol(scip, &sol, nullptr));
   SCIP_CALL(SCIPsetSolVal(scip, sol, e0, suppliedvalue));
   if (suppliedchecked)
      SCIP_CALL(SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &suppliedstored));
   else
      SCIP_CALL(SCIPaddSolFree(scip, &sol, &suppliedstored));
   return SCIP_OKAY;
}
#endif
static int assertions = 0;
static void require(bool value) {
   ++assertions;
   if (!value)
      throw std::runtime_error("partition regression failed");
}
static std::vector<std::string> order(SCIP *scip) {
   std::vector<std::string> names;
   auto p = SCIPgetPresols(scip);
   for (int j = 0; j < SCIPgetNPresols(scip); ++j)
      if (std::string(SCIPpresolGetName(p[j])) != "partitionpatterns")
         names.push_back(SCIPpresolGetName(p[j]));
   return names;
}
int main(int argc, char **argv) {
   SCIP *scip = nullptr;
   SCIP_CALL_ABORT(SCIPcreate(&scip));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
   SCIPsetMessagehdlrQuiet(scip, TRUE);
   if (argc > 1 && std::string(argv[1]) == "--scan") {
#ifdef PARTITION_CANDIDATE
      SCIP_CALL_ABORT(SCIPreadProb(scip, argv[2], nullptr));
      SCIP_CALL_ABORT(SCIPtransformProb(scip));
      SCIP_Bool applicable;
      SCIP_CALL_ABORT(SCIPpartitionpatternsScan(scip, &applicable));
      std::cout << "applicable=" << applicable << "\n";
#endif
   } else if (argc > 2 && std::string(argv[1]) == "--fixed-safety") {
#ifdef PARTITION_CANDIDATE
      SCIP_CALL_ABORT(SCIPreadProb(scip, argv[2], nullptr));
      SCIP_CALL_ABORT(SCIPtransformProb(scip));
      Budget b(10);
      auto src = read(scip, b);
      bool found = false;
      for (const auto &r : src.rows)
         if (r.p.size() <= 2 && r.finalmargin == 4 * src.epsilon)
            found = true;
      require(found);
#endif
   } else if (argc > 2 && std::string(argv[1]) == "--source-safety") {
#ifdef PARTITION_CANDIDATE
      SCIP_CALL_ABORT(SCIPreadProb(scip, argv[2], nullptr));
      SCIP_CALL_ABORT(SCIPtransformProb(scip));
      Budget b(10);
      Source source = read(scip, b);
      std::vector<Q> x(source.vars.size());
      x[source.carrier] = Q(1, 2);
      SCIP_Bool feasible;
      SCIP_SOL *sol = nullptr;
      SCIP_CALL_ABORT(checkWinner(scip, source, x, value(source.obj, x) + 1, &feasible, &sol));
      if (sol)
         SCIPfreeSol(scip, &sol);
      require(!feasible);
      auto invalid = source;
      invalid.original[0].p = {{{}, Q(1)}};
      invalid.original[0].hashi = true;
      invalid.original[0].hi = 0;
      SCIP_CALL_ABORT(checkWinner(scip, invalid, x, value(source.obj, x), &feasible, &sol));
      if (sol)
         SCIPfreeSol(scip, &sol);
      require(!feasible);
      SCIP_CALL_ABORT(SCIPchgVarLbGlobal(scip, source.vars[source.carrier], 1));
      SCIP_CALL_ABORT(checkWinner(scip, source, x, value(source.obj, x), &feasible, &sol));
      if (sol)
         SCIPfreeSol(scip, &sol);
      require(!feasible);
      SCIP_CALL_ABORT(SCIPchgVarLbGlobal(scip, source.vars[source.carrier], -SCIPinfinity(scip)));
      SCIP_CONS *extra = nullptr;
      SCIP_VAR *v = source.vars[0];
      double a = 1;
      SCIP_CALL_ABORT(
          SCIPcreateConsBasicLinear(scip, &extra, "extra", 1, &v, &a, -SCIPinfinity(scip), 0));
      SCIP_CALL_ABORT(SCIPaddCons(scip, extra));
      SCIP_CALL_ABORT(SCIPreleaseCons(scip, &extra));
      bool refused = false;
      try {
         Budget c(10);
         (void)read(scip, c);
      } catch (const Refusal &) {
         refused = true;
      }
      require(refused);
#endif
   } else if (argc > 3 && std::string(argv[1]) == "--exec-safety") {
#ifdef PARTITION_CANDIDATE
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "presolving/partitionpatterns/enabled", TRUE));
      const std::string mode = argv[3];
      // Incumbent modes use pair5 with e0 costing 2^24: SCIP accepts e0 = -2^-21, of value -8 < 0.
      const bool incumbent = mode == "incumbent" || mode == "optimal-incumbent" || mode == "paid-incumbent";
      if (mode == "dual")
         SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "misc/allowstrongdualreds", FALSE));
      else {
         SCIP_PRESOL *changer = nullptr;
         SCIP_CALL_ABORT(SCIPincludePresolBasic(scip, &changer, "changer", "test premise mutation",
                                                200000001, 0, SCIP_PRESOLTIMING_FAST, nullptr,
                                                nullptr));
         SCIP_CALL_ABORT(SCIPsetPresolInitpre(
             scip, changer, incumbent ? supplyIncumbent : mode == "invalid" ? invalidWinner : changePremise));
      }
      SCIP_CALL_ABORT(SCIPreadProb(scip, argv[2], nullptr));
      const auto &plan = SCIPpresolGetData(SCIPfindPresol(scip, "partitionpatterns"))->plan;
      if (incumbent) {
         suppliedvalue = mode == "incumbent" ? -std::ldexp(1., -21) : mode == "paid-incumbent" ? -1 : 0;
         suppliedchecked = mode != "paid-incumbent";
         if (mode == "paid-incumbent")
            SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/partitionpatterns/searchlimit", 0));
         SCIP_CALL_ABORT(SCIPchgVarObj(scip, SCIPgetOrigVars(scip)[0], std::ldexp(1., 24)));
         SCIP_CALL_ABORT(SCIPpresolve(scip));
         require(suppliedstored);
         if (mode == "optimal-incumbent")
            require(plan.acted && plan.outcome == "proof-finish");
         else
            require(!plan.acted && plan.reason == (mode == "incumbent" ? "incumbent below optimum"
                                                                         : "incumbent below paid bound"));
      } else {
         SCIP_CALL_ABORT(SCIPsolve(scip));
         require(!plan.acted);
      }
#endif
   } else if (argc > 1 && std::string(argv[1]) == "--selftest") {
#ifdef PARTITION_CANDIDATE
      using namespace partitionpatterns;
      require(Q(1, 3) + Q(1, 6) == Q(1, 2));
      require(exact(0.1) == Q(Big("3602879701896397"), Big("36028797018963968")));
      Q rounding(Big("924469783038570200784205102888070928"),
                 Big("977688836271092461118074721781750604"));
      require(exact(down(rounding)) <= rounding);
      require(exact(down(-rounding)) <= -rounding);
      {
         Source s;
         s.epsilon = Q(1, 1000000);
         s.vars.resize(2);
         s.carrier = 1;
         s.obj = {{{0}, Q(4)}, {{1}, Q(4)}};
         s.binaryobj = {{{0}, Q(4)}};
         s.lift = {{{0}, Q(1)}};
         s.carriercoef = 4;
         s.epicoef = -1;
         s.epiraw.visits = 3;
         s.epiraw.h = 2;
         s.epiraw.mt = 1;
         s.epiraw.mb = 1;
         Q safe = safeBound(s, Q(4));
         require(safe <= 4 * (1 - s.epsilon));
         Budget pb(10);
         Pool pool(pb, 1);
         Structure st;
         pool.pubok = false;
         bool refused = false;
         try {
            (void)publicationBound(s, pool, st, Q(4));
         } catch (const Refusal &) {
            refused = true;
         }
         require(refused);
         pool.pubok = true;
         st.publication = false;
         refused = false;
         try {
            (void)publicationBound(s, pool, st, Q(4));
         } catch (const Refusal &) {
            refused = true;
         }
         require(refused);
         Source linear = s;
         linear.carrier = -1;
         linear.obj = {{{0}, Q(4)}};
         linear.binaryobj = linear.obj;
         Q H = linear.epsilon * 4;
         Q ku(Big(4 * linear.vars.size() + 16), Big(1) << 53);
         require(safeBound(linear, Q(4)) ==
                 Q(4) - H - ku / (1 - ku) * (absq(Q(4) - H) + 8 * (1 + linear.epsilon)));
         Raw raw;
         raw.m = raw.h = 1;
         raw.visits = 2;
         require(margin(raw, Q(0), linear.epsilon) > 4 * linear.epsilon);
      }
      {
         std::vector<Row> triangle;
         for (int i = 0; i < 3; ++i) {
            Poly p;
            for (int j = 0; j < 3; ++j)
               term(p, {j}, Q(i == j ? 1 : -1));
            triangle.push_back({p, Q(0), Q(0)});
         }
         auto refuses = [&](int n, const Poly &obj, const std::vector<Row> &rows) {
            Budget b(10);
            try {
               recognize(n, obj, rows, b);
               return false;
            } catch (const Refusal &) {
               return true;
            }
         };
         Budget b(10);
         require(recognize(3, {}, triangle, b).kind == 'P');
         for (int i = 0; i < 3; ++i) {
            auto rows = triangle;
            rows.erase(rows.begin() + i);
            require(refuses(3, {}, rows));
         }
         auto nonunit = triangle;
         nonunit[0].p[{0}] = 2;
         require(refuses(3, {}, nonunit));
         auto ambiguous = triangle;
         ambiguous[0].finalmargin = 1;
         require(refuses(3, {}, ambiguous));
         std::vector<Row> links = {{{{{0}, Q(1)}, {{1}, Q(1)}, {{}, Q(-1)}}, Q(0), Q(0)},
                                   {{{{0}, Q(-1)}, {{1}, Q(-1)}, {{}, Q(1)}}, Q(0), Q(0)}};
         auto badlink = links;
         badlink[0].finalmargin = 1;
         require(refuses(2, {}, badlink));
         links.push_back({{{{2}, Q(1)}, {{0}, Q(-1)}}, Q(0), Q(0)});
         Budget e(10);
         auto st = recognize(3, {{{2}, Q(-1)}}, links, e);
         require(st.kind == 'E');
         links.back().finalmargin = 1;
         require(refuses(3, {{{2}, Q(-1)}}, links));
      }
      {
         Budget b(10);
         Structure st;
         st.n = 1;
         Group g;
         g.support = {1, 1};
         g.reverse = {0, 1};
         g.omit = true;
         st.groups = {g};
         Pool pool(b, 1);
         bool rejected = false;
         try {
            pool.generate(st, Big(1));
         } catch (const Refusal &) {
            rejected = true;
         }
         require(rejected);
      }
      std::mt19937 rng(7124);
      for (int trial = 0; trial < 35; ++trial) {
         Budget budget(5);
         Structure s;
         s.n = 5;
         Group g;
         for (int i = 0; i < 5; ++i) {
            g.reverse.push_back(i);
            g.support.push_back(Mask(1) << i);
         }
         g.omit = true;
         Poly row;
         term(row, {}, Q(-int(rng() % 5)));
         for (int i = 0; i < 5; ++i) {
            term(row, {i}, Q(int(rng() % 13) - 6));
            for (int j = 0; j < i; ++j)
               term(row, {i, j}, Q(int(rng() % 7) - 3));
         }
         g.rows.emplace_back(0, row, Q(0), Q(0));
         s.groups.push_back(g);
         Pool p(budget, 5);
         p.generate(s, Big(1));
         std::set<Mask> actual, expected;
         for (const auto &c : p.data())
            actual.insert(c.pattern);
         for (Mask mask = 1; mask < 32; ++mask) {
            std::vector<Q> point(5);
            for (int i = 0; i < 5; ++i)
               point[i] = Q((mask >> i) & 1);
            if (value(row, point) <= 0)
               expected.insert(mask);
         }
         require(actual == expected);
      }
      {
         Budget budget(5);
         Structure s;
         s.n = 2;
         Group g;
         g.reverse = {0, 1};
         g.support = {1, 2};
         g.fixed = 1;
         g.omit = true;
         g.rows.emplace_back(0, Poly{{{}, Q(-5)}, {{1}, Q(10)}, {{0, 1}, Q(-9)}}, Q(0), Q(0));
         s.groups.push_back(g);
         Pool p(budget, 2);
         p.generate(s, Big(1));
         require(p.data().size() == 2);
         require(p.data()[1].pattern == 3);
      }
      {
         Budget budget(5);
         Structure s;
         s.n = 1;
         Group g;
         g.reverse = {0};
         g.support = {1};
         g.omit = true;
         g.rows.emplace_back(0, Poly{{{0}, Q(2)}}, Q(1), Q(3));
         s.groups.push_back(g);
         Pool p(budget, 1);
         p.generate(s, Big(1));
         require(p.finalok && !p.pubok);
      }
      {
         Budget budget(5);
         Structure s;
         s.n = 1;
         Group g;
         g.reverse = {0};
         g.support = {1};
         g.omit = true;
         g.rows.emplace_back(0, Poly{{{0}, Q(1)}}, Q(1), Q(1));
         s.groups.push_back(g);
         Pool p(budget, 1);
         bool refused = false;
         try {
            p.generate(s, Big(1));
         } catch (const Refusal &) {
            refused = true;
         }
         require(refused);
      }
      {
         Budget budget(5);
         Structure s;
         s.n = 4;
         Group g;
         g.omit = true;
         for (int i = 0; i < 4; ++i) {
            g.reverse.push_back(i);
            g.support.push_back(Mask(1) << i);
            term(g.cost, {i}, Q(i - 3));
            for (int j = 0; j < i; ++j)
               term(g.cost, {i, j}, Q((i + j) % 3 - 1));
         }
         s.groups.push_back(g);
         Pool p(budget, 4);
         p.generate(s, Big(1));
         std::function<I(Mask)> oracle = [&](Mask mask) {
            if (!mask)
               return I(0);
            I best = 1000000;
            for (const auto &c : p.data())
               if ((c.cover & mask) == c.cover && (c.cover & (Mask(1) << first(mask))))
                  best = std::min(best, add(c.cost, oracle(mask ^ c.cover)));
            return best;
         };
         I expected = oracle(15);
         Proof proof = p.prove({{11, -6, 3, -9}});
         require(proof.complete && proof.bound == expected * 65536);
         Proof interrupted = p.prove({{0, 0, 0, 0}}, 0);
         require(!interrupted.complete && interrupted.winner.empty() &&
                 interrupted.bound <= expected * 65536);
      }
      require(SCIPpresolGetPriority(SCIPfindPresol(scip, "partitionpatterns")) == 210000000);
      for (int j = 0; j < SCIPgetNPresols(scip); ++j) {
         auto p = SCIPgetPresols(scip)[j];
         if (std::string(SCIPpresolGetName(p)) != "partitionpatterns")
            require(SCIPpresolGetPriority(p) != 210000000);
      }
#endif
      std::cout << "executed assertions=" << assertions << "\n";
   } else {
      if (argc > 2 && std::string(argv[1]) == "--order-file") {
#ifdef PARTITION_CANDIDATE
         SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "presolving/partitionpatterns/enabled", argc > 3));
         if (argc > 4)
            SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/partitionpatterns/searchlimit", 0));
#endif
         SCIP_CALL_ABORT(SCIPsetRealParam(scip, "limits/time", 2.0));
         SCIP_CALL_ABORT(SCIPsetLongintParam(scip, "limits/nodes", 1));
         SCIP_CALL_ABORT(SCIPreadProb(scip, argv[2], nullptr));
         SCIP_CALL_ABORT(SCIPsolve(scip));
      }
      std::cout << "counts presolvers=" << SCIPgetNPresols(scip)
                << " constraints=" << SCIPgetNConshdlrs(scip)
                << " heuristics=" << SCIPgetNHeurs(scip) << " separators=" << SCIPgetNSepas(scip)
                << " propagators=" << SCIPgetNProps(scip) << "\n";
      auto names = order(scip);
      std::cout << "priority";
      for (const auto &name : names)
         std::cout << " " << name;
      std::cout << "\n";
      SCIPsetSortPresolsName(scip->set);
      names = order(scip);
      std::cout << "after-name";
      for (const auto &name : names)
         std::cout << " " << name;
      std::cout << "\n";
      SCIP_Bool valid;
      SCIP *copy = nullptr;
      SCIP_CALL_ABORT(SCIPcreate(&copy));
      SCIP_CALL_ABORT(SCIPcopyPlugins(scip, copy, TRUE, TRUE, TRUE, TRUE, TRUE, TRUE, TRUE, TRUE,
                                      TRUE, TRUE, TRUE, TRUE, TRUE, TRUE, TRUE, TRUE, TRUE, TRUE,
                                      TRUE, TRUE, &valid));
      names = order(copy);
      std::cout << "copy";
      for (const auto &name : names)
         std::cout << " " << name;
      std::cout << "\n";
      SCIP_CALL_ABORT(SCIPfree(&copy));
   }
   SCIP_CALL_ABORT(SCIPfree(&scip));
   return 0;
}
