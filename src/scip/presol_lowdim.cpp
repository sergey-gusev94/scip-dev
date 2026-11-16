/* Certified box minimization. Original expressions and rows remain installed. */
#include "scip/presol_lowdim.h"
#include "interval.hpp"
#include "lowdim.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_expr.h"
#include "scip/scipdefplugins.h"
#include <cstring>
#include <map>
#include <vector>
using lowdim::Q;
struct SCIP_PresolData {
   SCIP_Bool enabled;
};
namespace {
struct Decline {};
struct Capture {
   SCIP *scip;
   std::vector<LDNode> nodes;
   std::vector<SCIP_VAR *> free;
   std::map<SCIP_EXPR *, int> memo;
   std::map<std::tuple<int, int, int, std::uint64_t>, int> intern;
   SCIP_VAR *carrier = nullptr;
   const char *last = "none";
   std::chrono::steady_clock::time_point start = std::chrono::steady_clock::now();
   double elapsed() const {
      return std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
   }
   void check() {
      if (nodes.size() >= 50000 || elapsed() >= .045)
         throw Decline();
   }
   int put(int op, int a = -1, int b = -1, double v = 0) {
      check();
      if ((op == LD_ADD || op == LD_MUL) && a > b)
         std::swap(a, b);
      std::uint64_t bits;
      std::memcpy(&bits, &v, sizeof bits);
      auto key = std::make_tuple(op, a, b, bits);
      auto old = intern.find(key);
      if (old != intern.end())
         return old->second;
      int at = int(nodes.size());
      nodes.push_back({op, a, b, v});
      intern[key] = at;
      return at;
   }
   int con(double v) {
      if (!std::isfinite(v))
         throw Decline();
      return put(LD_CONST, -1, -1, v);
   }
   int sum(std::vector<int> a) {
      if (a.empty())
         return con(0);
      while (a.size() > 1) {
         std::vector<int> b;
         for (size_t i = 0; i < a.size(); i += 2)
            b.push_back(i + 1 == a.size() ? a[i] : put(LD_ADD, a[i], a[i + 1]));
         a.swap(b);
      }
      return a[0];
   }
   int read(SCIP_EXPR *e, int depth = 0) {
      check();
      if (depth > 128)
         throw Decline();
      auto old = memo.find(e);
      if (old != memo.end())
         return old->second;
      const char *name = SCIPexprhdlrGetName(SCIPexprGetHdlr(e));
      last = name;
      int at = -1;
      auto children = SCIPexprGetChildren(e);
      int n = SCIPexprGetNChildren(e);
      if (!strcmp(name, "val"))
         at = con(SCIPgetValueExprValue(e));
      else if (!strcmp(name, "var")) {
         auto v = SCIPgetVarExprVar(e);
         if (v == carrier || SCIPvarGetType(v) != SCIP_VARTYPE_CONTINUOUS)
            throw Decline();
         double l = SCIPvarGetLbOriginal(v), h = SCIPvarGetUbOriginal(v);
         if (l == h)
            at = con(l);
         else {
            int j = 0;
            for (; j < int(free.size()) && free[j] != v; ++j) {
            }
            if (j == int(free.size()))
               free.push_back(v);
            if (free.size() > 3 || SCIPisInfinity(scip, std::abs(l)) || SCIPisInfinity(scip, std::abs(h)))
               throw Decline();
            at = put(LD_VAR, -1, -1, j);
         }
      } else if (!strcmp(name, "sum")) {
         std::vector<int> a{con(SCIPgetConstantExprSum(e))};
         auto co = SCIPgetCoefsExprSum(e);
         for (int j = 0; j < n; ++j)
            a.push_back(put(LD_MUL, con(co[j]), read(children[j], depth + 1)));
         at = sum(a);
      } else if (!strcmp(name, "prod")) {
         at = con(SCIPgetCoefExprProduct(e));
         for (int j = 0; j < n; ++j)
            at = put(LD_MUL, at, read(children[j], depth + 1));
      } else if (!strcmp(name, "pow")) {
         double exp = SCIPgetExponentExprPow(e);
         if (exp == .5)
            at = put(LD_SQRT, read(children[0], depth + 1));
         else
            at = put(LD_POW, read(children[0], depth + 1), -1, exp);
      } else if (n == 1) {
         int op = !strcmp(name, "exp")   ? LD_EXP
                  : !strcmp(name, "log") ? LD_LOG
                  : !strcmp(name, "abs") ? LD_ABS
                                         : -1;
         if (op < 0)
            throw Decline();
         at = put(op, read(children[0], depth + 1));
      } else
         throw Decline();
      memo[e] = at;
      return at;
   }
};
/* No premise row is used for a paid bound here. Non-carrier rows, including
 * gcd-scaled/aggregated rows, refuse before any model change. */
SCIP_RETCODE attempt(SCIP *scip, SCIP_RESULT *result, int *nchgbds) {
   Capture c{scip};
   bool applicable = false, acted = false;
   const char *stage = "header";
   try {
      if (SCIPgetNOrigVars(scip) > 4096 || SCIPgetNOrigConss(scip) != 1 || SCIPgetNOrigBinVars(scip) ||
          SCIPgetNOrigIntVars(scip))
         throw Decline();
      stage = "row";
      auto cons = SCIPgetOrigConss(scip)[0];
      if (strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)), "nonlinear"))
         throw Decline();
      SCIP_EXPR *expr = SCIPgetExprNonlinear(cons);
      if (strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(expr)), "sum"))
         throw Decline();
      stage = "carrier";
      int n = SCIPexprGetNChildren(expr);
      auto children = SCIPexprGetChildren(expr);
      auto coefficients = SCIPgetCoefsExprSum(expr);
      double sense = SCIPgetObjsense(scip) == SCIP_OBJSENSE_MINIMIZE ? 1. : -1.;
      Q other = Q(SCIPgetOrigObjoffset(scip));
      auto vars = SCIPgetOrigVars(scip);
      int nv = SCIPgetNOrigVars(scip);
      for (int i = 0; i < nv; ++i) {
         c.check();
         if (SCIPvarGetType(vars[i]) != SCIP_VARTYPE_CONTINUOUS)
            throw Decline();
         double obj = SCIPvarGetObj(vars[i]);
         if (obj == 0)
            continue;
         if (SCIPvarGetLbOriginal(vars[i]) == SCIPvarGetUbOriginal(vars[i]))
            other += Q(obj) * Q(SCIPvarGetLbOriginal(vars[i]));
         else {
            if (c.carrier)
               throw Decline();
            c.carrier = vars[i];
         }
      }
      if (!c.carrier || !SCIPisInfinity(scip, -SCIPvarGetLbOriginal(c.carrier)) ||
          !SCIPisInfinity(scip, SCIPvarGetUbOriginal(c.carrier)))
         throw Decline();
      int pivot = -1;
      double a = 0, objcoef = SCIPvarGetObj(c.carrier);
      for (int j = 0; j < n; ++j)
         if (!strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(children[j])), "var") &&
             SCIPgetVarExprVar(children[j]) == c.carrier) {
            if (pivot >= 0)
               throw Decline();
            pivot = j;
            a = coefficients[j];
         }
      if (pivot < 0 || a == 0)
         throw Decline();
      double lhs = SCIPgetLhsNonlinear(cons), rhs = SCIPgetRhsNonlinear(cons), side;
      if (sense * objcoef * a > 0 && !SCIPisInfinity(scip, -lhs) && SCIPisInfinity(scip, rhs))
         side = lhs;
      else if (sense * objcoef * a < 0 && SCIPisInfinity(scip, -lhs) && !SCIPisInfinity(scip, rhs))
         side = rhs;
      else
         throw Decline();
      stage = "tape";
      std::vector<int> terms{c.con(SCIPgetConstantExprSum(expr)), c.con(-side)};
      for (int j = 0; j < n; ++j)
         if (j != pivot)
            terms.push_back(c.put(LD_MUL, c.con(coefficients[j]), c.read(children[j])));
      int carrierexpr = c.put(LD_DIV, c.put(LD_MUL, c.con(-1), c.sum(terms)), c.con(a));
      int root = c.put(LD_ADD, c.put(LD_MUL, c.con(sense * objcoef), carrierexpr),
                       c.put(LD_MUL, c.con(sense), c.con(0)));
      /* Keep the fixed objective contribution exact on the tape, without first
       * rounding a rational sum to a double. */
      for (int i = 0; i < nv; ++i)
         if (vars[i] != c.carrier && SCIPvarGetObj(vars[i]) != 0)
            root = c.put(
                LD_ADD, root,
                c.put(LD_MUL, c.con(sense * SCIPvarGetObj(vars[i])), c.con(SCIPvarGetLbOriginal(vars[i]))));
      root = c.put(LD_ADD, root, c.con(sense * SCIPgetOrigObjoffset(scip)));
      std::vector<double> lo, hi, point(c.free.size());
      for (auto v : c.free) {
         lo.push_back(SCIPvarGetLbOriginal(v));
         hi.push_back(SCIPvarGetUbOriginal(v));
      }
      double timelimit;
      SCIP_CALL(SCIPgetRealParam(scip, "limits/time", &timelimit));
      double scale = SCIPgetTransObjscale(scip);
      if (!(scale > 0) || !std::isfinite(scale))
         throw Decline();
      double epsilon = std::min(1e-9, SCIPepsilon(scip));
      double target = lowdim::rational(Q(epsilon) * Q(scale) / 8).l;
      if (target <= 0 || c.elapsed() >= .045)
         throw Decline();
      stage = "engine";
      LDInput in{c.nodes.data(),
                 int(c.nodes.size()),
                 int(c.free.size()),
                 root,
                 lo.data(),
                 hi.data(),
                 nullptr,
                 0,
                 timelimit,
                 target,
                 0,
                 -INFINITY,
                 c.elapsed()};
      LDOutput out{};
      out.point = point.data();
      ld_minimize(&in, &out);
      applicable = out.status != LD_REFUSED;
      stage = "gap";
      if (out.status != LD_GAP)
         throw Decline();
      /* The carrier is chosen outward, hence the DYADIC point itself satisfies
       * the exact stored epigraph/hypograph row. Other coordinates are dyadic. */
      stage = "witness";
      Q z = (Q(sense) * Q(out.upper) - other) / Q(objcoef);
      auto zi = lowdim::rational(z);
      double witnessz = sense * objcoef > 0 ? zi.h : zi.l;
      Q value = Q(sense) * (other + Q(objcoef) * Q(witnessz));
      Q m = Q(out.lower), internalm = (m - Q(sense) * Q(SCIPgetOrigObjoffset(scip))) / Q(scale) -
                                      Q(SCIPgetTransObjoffset(scip));
      Q internalv =
          (value - Q(sense) * Q(SCIPgetOrigObjoffset(scip))) / Q(scale) - Q(SCIPgetTransObjoffset(scip));
      double transported = lowdim::rational(internalm).l;
      if (internalv - Q(transported) > Q(epsilon) || internalv < Q(transported))
         throw Decline();
      auto incumbent = SCIPgetBestSol(scip);
      if (incumbent && Q(sense * SCIPgetSolOrigObj(scip, incumbent)) < m - Q(epsilon) * Q(scale))
         throw Decline();
      stage = "native";
      SCIP_SOL *sol = nullptr;
      SCIP_CALL(SCIPcreateOrigSol(scip, &sol, nullptr));
      for (int i = 0; i < nv; ++i) {
         double valuei = SCIPvarGetLbOriginal(vars[i]);
         if (vars[i] == c.carrier)
            valuei = witnessz;
         else {
            for (size_t j = 0; j < c.free.size(); ++j)
               if (vars[i] == c.free[j]) {
                  valuei = point[j];
                  break;
               }
            if (!std::isfinite(valuei))
               valuei = 0;
         }
         SCIP_CALL(SCIPsetSolVal(scip, sol, vars[i], valuei));
      }
      SCIP_Bool feasible = FALSE, stored = FALSE;
      SCIP_CALL(SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE));
      if (feasible) {
         SCIP_CALL(SCIPtrySol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
      }
      if (feasible && !stored) {
         auto existing = SCIPgetBestSol(scip);
         if (existing) {
            stored = TRUE;
            for (int i = 0; i < nv; ++i)
               if (SCIPgetSolVal(scip, existing, vars[i]) != SCIPgetSolVal(scip, sol, vars[i])) {
                  stored = FALSE;
                  break;
               }
         }
      }
      SCIP_CALL(SCIPfreeSol(scip, &sol));
      if (!stored)
         throw Decline();
      /* Native closure, including native objective summation and cutoff epsilon,
       * is checked AFTER storage. No partial unpaid lower bound is submitted. */
      stage = "closure";
      if (!SCIPisGE(scip, transported, SCIPgetCutoffbound(scip)))
         throw Decline();
      Q boundz = (Q(sense) * m - other) / Q(objcoef);
      auto bi = lowdim::rational(boundz);
      SCIP_VAR *transformed = nullptr;
      SCIP_CALL(SCIPgetTransformedVar(scip, c.carrier, &transformed));
      if (sense * objcoef > 0) {
         SCIP_CALL(SCIPchgVarLbGlobal(scip, transformed, bi.l));
      } else {
         SCIP_CALL(SCIPchgVarUbGlobal(scip, transformed, bi.h));
      }
      ++*nchgbds;
      *result = SCIP_CUTOFF;
      acted = true;
   } catch (const Decline &) {
   } catch (const lowdim::Refused &) {
   } catch (const std::exception &) {
   }
   SCIPinfoMessage(scip, nullptr, "[feature] name=low-dimension-engine applicable=%d acted=%d seconds=%.9f\n",
                   int(applicable), int(acted), c.elapsed());
   SCIPinfoMessage(scip, nullptr, "lowdim: stage=%s last=%s nodes=%zu free=%zu\n", stage, c.last,
                   c.nodes.size(), c.free.size());
   return SCIP_OKAY;
}
SCIP_DECL_PRESOLEXEC(execLowdim) {
   *result = SCIP_DIDNOTRUN;
   auto data = SCIPpresolGetData(presol);
   if (data->enabled && nrounds == 0) {
      *result = SCIP_DIDNOTFIND;
      SCIP_CALL(attempt(scip, result, nchgbds));
   }
   return SCIP_OKAY;
}
SCIP_DECL_PRESOLFREE(freeLowdim) {
   delete SCIPpresolGetData(presol);
   SCIPpresolSetData(presol, nullptr);
   return SCIP_OKAY;
}
} // namespace
extern "C" SCIP_RETCODE SCIPincludePresolLowdim(SCIP *scip) {
   auto data = new SCIP_PresolData{FALSE};
   SCIP_PRESOL *presol = nullptr;
   SCIP_CALL(SCIPincludePresolBasic(scip, &presol, "lowdim", "certified low dimensional exact optimum",
                                    9000000, 1, SCIP_PRESOLTIMING_FAST, execLowdim, data));
   SCIP_CALL(SCIPsetPresolFree(scip, presol, freeLowdim));
   SCIP_CALL(SCIPaddBoolParam(scip, "presolving/lowdim/enabled", "enable certified low-dimensional engine",
                              &data->enabled, FALSE, FALSE, nullptr, nullptr));
   return SCIP_OKAY;
}
