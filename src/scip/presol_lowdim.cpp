/* Certified box minimization. Original expressions and rows remain installed. */
#include "scip/presol_lowdim.h"
#include "lowdim/interval.hpp"
#include "lowdim/lowdim.h"
#include "scip/optimum_publication.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_expr.h"
#include "scip/scipdefplugins.h"
#include <cstring>
#include <map>
#include <set>
#include <vector>
using lowdim::Q;
namespace {
// The data type has a name of its own: a second C++ definition of
// SCIP_PresolData in the program would break the one-definition rule.
struct LowdimData {
   SCIP_Bool enabled;
   SCIP_Bool attempted;
};
LowdimData *lowdimData(SCIP_PRESOL *presol) {
   return reinterpret_cast<LowdimData *>(SCIPpresolGetData(presol));
}
struct Decline {};
struct Capture {
   SCIP *scip;
   std::vector<LDNode> nodes;
   std::vector<SCIP_VAR *> free;
   std::map<SCIP_EXPR *, int> memo;
   std::map<std::tuple<int, int, int, std::uint64_t>, int> intern;
   SCIP_VAR *carrier = nullptr;
   std::set<SCIP_VAR *> original;
   const char *last = "none";
   std::uint64_t work = 0, nextcheck = 0;
   std::chrono::steady_clock::time_point start = std::chrono::steady_clock::now();
   double elapsed() const {
      return std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
   }
   void check(std::uint64_t charge = 1) {
      if (charge > 500000 - work)
         throw Decline();
      work += charge;
      if (nodes.size() >= 50000)
         throw Decline();
      if (work >= nextcheck) {
         nextcheck = work + 64;
         if (elapsed() >= .045)
            throw Decline();
      }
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
      check((nodes.size() == nodes.capacity() ? nodes.size() : 0) + 2);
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
         check(a.size() + 1);
         std::vector<int> b;
         for (size_t i = 0; i < a.size(); i += 2)
            b.push_back(i + 1 == a.size() ? a[i] : put(LD_ADD, a[i], a[i + 1]));
         a.swap(b);
      }
      return a[0];
   }
   int variable(SCIP_VAR *v) {
      check();
      if (v == carrier || SCIPvarGetType(v) != SCIP_VARTYPE_CONTINUOUS ||
          SCIPvarGetStatus(v) != SCIP_VARSTATUS_ORIGINAL || !original.count(v))
         throw Decline();
      double l = SCIPvarGetLbOriginal(v), h = SCIPvarGetUbOriginal(v);
      if (l == h)
         return con(l);
      int j = 0;
      for (; j < int(free.size()) && free[j] != v; ++j) {
      }
      if (j == int(free.size())) {
         check(free.size() + 1);
         free.push_back(v);
      }
      if (free.size() > 3 || SCIPisInfinity(scip, std::abs(l)) || SCIPisInfinity(scip, std::abs(h)))
         throw Decline();
      return put(LD_VAR, -1, -1, j);
   }
   int read(SCIP_EXPR *e, int depth = 0) {
      check();
      if (!e || depth > 128)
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
         at = variable(SCIPgetVarExprVar(e));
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
      check();
      memo[e] = at;
      return at;
   }
   std::map<SCIP_EXPR *, bool> carrier_cache;
   bool hascarrier(SCIP_EXPR *e, int depth = 0) {
      check();
      if (!e || depth > 128)
         throw Decline();
      auto old = carrier_cache.find(e);
      if (old != carrier_cache.end())
         return old->second;
      const char *name = SCIPexprhdlrGetName(SCIPexprGetHdlr(e));
      bool yes = false;
      if (!strcmp(name, "var"))
         yes = SCIPgetVarExprVar(e) == carrier;
      else
         for (int j = 0; j < SCIPexprGetNChildren(e); ++j)
            yes |= hascarrier(SCIPexprGetChildren(e)[j], depth + 1);
      return carrier_cache[e] = yes;
   }
   void checkexact(const Q &value) {
      check();
      Q positive = value < 0 ? -value : value;
      if (positive != 0 && (boost::multiprecision::msb(numerator(positive)) > 4095 ||
                            boost::multiprecision::msb(denominator(positive)) > 4095))
         throw Decline();
      if (positive != 0) {
         unsigned bits = std::max(boost::multiprecision::msb(numerator(positive)),
                                  boost::multiprecision::msb(denominator(positive))) + 1;
         unsigned limbs = (bits + 63) / 64;
         check(1 + limbs * limbs);
      }
   }
   Q exactconstant(SCIP_EXPR *e, int depth = 0) {
      check();
      if (!e || depth > 128)
         throw Decline();
      const char *name = SCIPexprhdlrGetName(SCIPexprGetHdlr(e));
      auto children = SCIPexprGetChildren(e);
      int n = SCIPexprGetNChildren(e);
      Q value;
      if (!strcmp(name, "val"))
         value = Q(SCIPgetValueExprValue(e));
      else if (!strcmp(name, "sum")) {
         value = Q(SCIPgetConstantExprSum(e));
         auto co = SCIPgetCoefsExprSum(e);
         for (int j = 0; j < n; ++j) {
            value += Q(co[j]) * exactconstant(children[j], depth + 1);
            checkexact(value);
         }
      } else if (!strcmp(name, "prod")) {
         value = Q(SCIPgetCoefExprProduct(e));
         for (int j = 0; j < n; ++j) {
            value *= exactconstant(children[j], depth + 1);
            checkexact(value);
         }
      } else if (!strcmp(name, "pow")) {
         double exponent = SCIPgetExponentExprPow(e);
         if (std::abs(exponent) > 32 || exponent != int(exponent))
            throw Decline();
         int k = int(exponent);
         Q base = exactconstant(children[0], depth + 1);
         if (k < 0) {
            if (base == 0)
               throw Decline();
            base = 1 / base;
            k = -k;
         }
         value = 1;
         for (int j = 0; j < k; ++j) {
            value *= base;
            checkexact(value);
         }
      } else
         throw Decline();
      Q positive = value < 0 ? -value : value;
      if (positive != 0 && (boost::multiprecision::msb(numerator(positive)) > 4095 ||
                            boost::multiprecision::msb(denominator(positive)) > 4095))
         throw Decline();
      if (positive != 0) {
         unsigned bits = std::max(boost::multiprecision::msb(numerator(positive)),
                                  boost::multiprecision::msb(denominator(positive))) + 1;
         unsigned limbs = (bits + 63) / 64;
         check(1 + limbs * limbs);
      }
      return value;
   }
   struct Split {
      Q a;
      int coefficient, rest;
   };
   Split split(SCIP_EXPR *e, int depth = 0) {
      check();
      if (!e || depth > 128)
         throw Decline();
      if (!hascarrier(e))
         return {0, con(0), read(e)};
      const char *name = SCIPexprhdlrGetName(SCIPexprGetHdlr(e));
      auto children = SCIPexprGetChildren(e);
      int n = SCIPexprGetNChildren(e);
      if (!strcmp(name, "var"))
         return {1, con(1), con(0)};
      if (!strcmp(name, "sum")) {
         Q a = 0;
         std::vector<int> coefficients, rest{con(SCIPgetConstantExprSum(e))};
         auto co = SCIPgetCoefsExprSum(e);
         for (int j = 0; j < n; ++j) {
            auto part = split(children[j], depth + 1);
            a += Q(co[j]) * part.a;
            checkexact(a);
            coefficients.push_back(put(LD_MUL, con(co[j]), part.coefficient));
            rest.push_back(put(LD_MUL, con(co[j]), part.rest));
         }
         return {a, sum(coefficients), sum(rest)};
      }
      if (!strcmp(name, "prod")) {
         int active = -1;
         Q factor = Q(SCIPgetCoefExprProduct(e));
         int factor_node = con(SCIPgetCoefExprProduct(e));
         for (int j = 0; j < n; ++j) {
            if (hascarrier(children[j])) {
               if (active >= 0)
                  throw Decline();
               active = j;
            } else {
               factor *= exactconstant(children[j]);
               checkexact(factor);
               factor_node = put(LD_MUL, factor_node, read(children[j]));
            }
         }
         if (active < 0)
            throw Decline();
         auto part = split(children[active], depth + 1);
         return {factor * part.a, put(LD_MUL, factor_node, part.coefficient),
                 put(LD_MUL, factor_node, part.rest)};
      }
      throw Decline();
   }
};
/* No premise row is used for a paid bound here. Non-carrier rows, including
 * gcd-scaled/aggregated rows, refuse before any model change. */
SCIP_RETCODE attempt(SCIP *scip, SCIP_RESULT *result, bool probeonly = false) {
   Capture c{scip};
   bool applicable = false, acted = false;
   const char *stage = "header";
   try {
      if (SCIPgetNOrigVars(scip) > 4096 || SCIPgetNOrigConss(scip) != 1 || SCIPgetNOrigBinVars(scip) ||
          SCIPgetNOrigIntVars(scip) || SCIPgetNOrigImplVars(scip))
         throw Decline();
      if (SCIPgetSubscipDepth(scip) > 0 || !SCIPallowStrongDualReds(scip))
         throw Decline();
      stage = "row";
      auto cons = SCIPgetOrigConss(scip)[0];
      if (strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)), "nonlinear"))
         throw Decline();
      if (SCIPconsIsLocal(cons) || SCIPconsIsModifiable(cons) || !SCIPconsIsChecked(cons) ||
          !SCIPconsIsEnforced(cons))
         throw Decline();
      SCIP_EXPR *expr = SCIPgetExprNonlinear(cons);
      stage = "carrier";
      double sense = SCIPgetObjsense(scip) == SCIP_OBJSENSE_MINIMIZE ? 1. : -1.;
      auto vars = SCIPgetOrigVars(scip);
      int nv = SCIPgetNOrigVars(scip);
      for (int i = 0; i < nv; ++i) {
         c.check(2);
         if (!c.original.insert(vars[i]).second)
            throw Decline();
         if (SCIPvarGetType(vars[i]) != SCIP_VARTYPE_CONTINUOUS)
            throw Decline();
         double lb = SCIPvarGetLbOriginal(vars[i]), ub = SCIPvarGetUbOriginal(vars[i]);
         if (SCIPisInfinity(scip, lb) || SCIPisInfinity(scip, -ub) || lb > ub)
            throw Decline();
         double obj = SCIPvarGetObj(vars[i]);
         if (obj == 0)
            continue;
         if (SCIPvarGetLbOriginal(vars[i]) == SCIPvarGetUbOriginal(vars[i]))
            continue;
         bool unboundedlow = SCIPisInfinity(scip, -lb), unboundedhigh = SCIPisInfinity(scip, ub);
         if (!unboundedlow && !unboundedhigh)
            continue;
         if (!unboundedlow || !unboundedhigh || c.carrier)
            throw Decline();
         c.carrier = vars[i];
      }
      if (!c.carrier || !SCIPisInfinity(scip, -SCIPvarGetLbOriginal(c.carrier)) ||
          !SCIPisInfinity(scip, SCIPvarGetUbOriginal(c.carrier)))
         throw Decline();
      stage = "tape";
      // The NL objective carrier is usually a direct sum term. Capture its
      // remaining tape once; read() refuses any hidden second occurrence.
      Capture::Split normalized;
      bool direct = false;
      if (!strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(expr)), "sum")) {
         auto children = SCIPexprGetChildren(expr);
         auto coefficients = SCIPgetCoefsExprSum(expr);
         int n = SCIPexprGetNChildren(expr), pivot = -1;
         for (int j = 0; j < n; ++j) {
            c.check();
            if (!strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(children[j])), "var") &&
                SCIPgetVarExprVar(children[j]) == c.carrier) {
               if (pivot >= 0)
                  throw Decline();
               pivot = j;
            }
         }
         if (pivot >= 0) {
            std::vector<int> rest{c.con(SCIPgetConstantExprSum(expr))};
            for (int j = 0; j < n; ++j)
               if (j != pivot)
                  rest.push_back(c.put(LD_MUL, c.con(coefficients[j]), c.read(children[j])));
            normalized = {Q(coefficients[pivot]), c.con(coefficients[pivot]), c.sum(rest)};
            direct = true;
         }
      }
      if (!direct)
         normalized = c.split(expr);
      Q a = normalized.a;
      c.checkexact(a);
      if (a == 0)
         throw Decline();
      double objcoef = SCIPvarGetObj(c.carrier);
      double lhs = SCIPgetLhsNonlinear(cons), rhs = SCIPgetRhsNonlinear(cons), side;
      Q direction = Q(sense) * Q(objcoef) * a;
      if (direction > 0 && !SCIPisInfinity(scip, -lhs) && SCIPisInfinity(scip, rhs))
         side = lhs;
      else if (direction < 0 && SCIPisInfinity(scip, -lhs) && !SCIPisInfinity(scip, rhs))
         side = rhs;
      else
         throw Decline();
      int numerator = c.put(LD_ADD, c.con(side), c.put(LD_MUL, c.con(-1), normalized.rest));
      int carrierexpr = c.put(LD_DIV, numerator, normalized.coefficient);
      int root = c.put(LD_MUL, c.con(sense * objcoef), carrierexpr);
      // Capture the COMPLETE objective, including physical linear terms.
      for (int i = 0; i < nv; ++i) {
         c.check();
         if (vars[i] != c.carrier && SCIPvarGetObj(vars[i]) != 0)
            root = c.put(LD_ADD, root,
                         c.put(LD_MUL, c.con(sense * SCIPvarGetObj(vars[i])), c.variable(vars[i])));
      }
      // Keep the original constant offset exact outside the interval search.
      Q signedoffset = Q(sense) * Q(SCIPgetOrigObjoffset(scip));
      std::vector<double> lo, hi, point(c.free.size());
      for (auto v : c.free) {
         lo.push_back(SCIPvarGetLbOriginal(v));
         hi.push_back(SCIPvarGetUbOriginal(v));
      }
      double timelimit;
      SCIP_CALL(SCIPgetRealParam(scip, "limits/time", &timelimit));
      double scale = probeonly ? 1. : SCIPgetTransObjscale(scip);
      if (!(scale > 0) || !std::isfinite(scale))
         throw Decline();
      Q precision = Q(1) / 1000000000;
      Q nativeprecision = std::min(precision, Q(SCIPepsilon(scip)));
      double epsilon = lowdim::rational(nativeprecision).l;
      Q source_epsilon = Q(epsilon) * Q(scale);
      if (source_epsilon > precision)
         source_epsilon = precision;
      double target = lowdim::rational(source_epsilon / 2).l;
      if (target <= 0 || c.elapsed() >= .045)
         throw Decline();
      if (probeonly)
         timelimit = std::min(timelimit, .675);
      else
         timelimit = 15 * std::max(0., std::min(4., timelimit / 15) - .005);
      stage = "engine";
      LDInput in{c.nodes.data(),
                 int(c.nodes.size()),
                 int(c.free.size()),
                 root,
                 lo.data(),
                 hi.data(),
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
      if (probeonly || out.status != LD_GAP)
         throw Decline();
      /* The carrier is chosen outward, hence the DYADIC point itself satisfies
       * the exact stored epigraph/hypograph row. Other coordinates are dyadic. */
      stage = "witness";
      std::vector<double> witness_values(nv);
      Q other = Q(SCIPgetOrigObjoffset(scip));
      for (int i = 0; i < nv; ++i)
         if (vars[i] != c.carrier) {
            double valuei = SCIPvarGetLbOriginal(vars[i]);
            if (SCIPisInfinity(scip, -valuei))
               valuei = std::min(0., SCIPvarGetUbOriginal(vars[i]));
            for (size_t j = 0; j < c.free.size(); ++j)
               if (vars[i] == c.free[j]) {
                  valuei = point[j];
                  break;
               }
            if (!std::isfinite(valuei))
               valuei = 0;
            witness_values[i] = valuei;
            other += Q(SCIPvarGetObj(vars[i])) * Q(valuei);
         }
      Q z = (Q(sense) * (Q(out.upper) + signedoffset) - other) / Q(objcoef);
      auto zi = lowdim::rational(z);
      double witnessz = sense * objcoef > 0 ? zi.h : zi.l;
      if (SCIPisInfinity(scip, std::abs(witnessz)))
         throw Decline();
      Q value = Q(sense) * (other + Q(objcoef) * Q(witnessz));
      Q m = Q(out.lower) + signedoffset, internalm = (m - Q(sense) * Q(SCIPgetOrigObjoffset(scip))) / Q(scale) -
                                      Q(SCIPgetTransObjoffset(scip));
      Q internalv =
          (value - Q(sense) * Q(SCIPgetOrigObjoffset(scip))) / Q(scale) - Q(SCIPgetTransObjoffset(scip));
      double transported = lowdim::rational(internalm).l;
      if (value - m > precision || internalv - Q(transported) > Q(epsilon) || internalv < Q(transported))
         throw Decline();
      auto incumbent = SCIPgetBestSol(scip);
      if (incumbent) {
         double original = SCIPgetSolOrigObj(scip, incumbent);
         double native = SCIPgetSolTransObj(scip, incumbent);
         double upper = SCIPgetUpperbound(scip);
         if (!std::isfinite(original) || !std::isfinite(native) || !std::isfinite(upper) ||
             Q(sense) * Q(original) < m - source_epsilon ||
             Q(native) < Q(transported) - Q(epsilon) ||
             Q(upper) < Q(transported) - Q(epsilon))
            throw Decline();
      }
      stage = "native";
      auto objective_safe = [&](SCIP_SOL *candidate) {
         double reported = SCIPgetSolOrigObj(scip, candidate);
         if (!std::isfinite(reported) || SCIPisInfinity(scip, std::abs(reported)) ||
             SCIPisInfinity(scip, std::abs(transported)))
            return false;
         Q r = Q(sense) * Q(reported);
         if (r < m || r - m > source_epsilon)
            return false;
         Q ri = (r - Q(sense) * Q(SCIPgetOrigObjoffset(scip))) / Q(scale) - Q(SCIPgetTransObjoffset(scip));
         if (ri < Q(transported) || ri - Q(transported) > Q(epsilon))
            return false;
         double native_internal = SCIPgetSolTransObj(scip, candidate);
         return std::isfinite(native_internal) && !SCIPisInfinity(scip, std::abs(native_internal)) &&
                Q(native_internal) >= Q(transported) && Q(native_internal) - Q(transported) <= Q(epsilon);
      };
      SCIP_SOL *sol = nullptr;
      SCIP_CALL(SCIPcreateOrigSol(scip, &sol, nullptr));
      for (int i = 0; i < nv; ++i) {
         if (vars[i] == c.carrier)
            witness_values[i] = witnessz;
         SCIP_CALL(SCIPsetSolVal(scip, sol, vars[i], witness_values[i]));
      }
      SCIP_Bool feasible = FALSE, stored = FALSE;
      if (!objective_safe(sol)) {
         SCIP_CALL(SCIPfreeSol(scip, &sol));
         stage = "reported-objective";
         throw Decline();
      }
      SCIP_CALL(SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE));
      SCIP_SOL *witness = sol;
      if (feasible) {
         SCIP_CALL(SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
         acted = stored;
      }
      auto existing = SCIPgetBestSol(scip);
      if (feasible && (!stored || existing != witness)) {
         bool same_inputs = existing != nullptr;
         for (int i = 0; i < nv && same_inputs; ++i)
            if (vars[i] != c.carrier && SCIPgetSolVal(scip, existing, vars[i]) != witness_values[i])
               same_inputs = false;
         if (same_inputs) {
            double existing_z = SCIPgetSolVal(scip, existing, c.carrier);
            Q existing_value = Q(sense) * (other + Q(objcoef) * Q(existing_z));
            Q existing_internal = (existing_value - signedoffset) / Q(scale) - Q(SCIPgetTransObjoffset(scip));
            // At identical physical inputs a higher objective carrier keeps the
            // exact row feasible. Certify this retained point independently;
            // objective proximity alone never certifies another coordinate.
            if (std::isfinite(existing_z) && !SCIPisInfinity(scip, std::abs(existing_z)) &&
                existing_value >= value && existing_value - m <= precision &&
                existing_internal >= Q(transported) && existing_internal - Q(transported) <= Q(epsilon)) {
               SCIP_Bool checked = FALSE;
               SCIP_CALL(SCIPcheckSolOrig(scip, existing, &checked, FALSE, TRUE));
               if (checked) {
                  witness = existing;
                  stored = TRUE;
                  value = existing_value;
                  internalv = existing_internal;
                  for (int i = 0; i < nv; ++i)
                     if (vars[i] == c.carrier)
                        witness_values[i] = existing_z;
               }
            }
         }
      }
      if (sol)
         SCIP_CALL(SCIPfreeSol(scip, &sol));
      if (!stored)
         throw Decline();
      /* Native closure, including native objective summation and cutoff epsilon,
       * is checked AFTER storage. No partial unpaid lower bound is submitted. */
      stage = "closure";
      auto best = SCIPgetBestSol(scip);
      if (!best || !objective_safe(best))
         throw Decline();
      if (!SCIPisGE(scip, transported, SCIPgetCutoffbound(scip)))
         throw Decline();
      // The exact certificate belongs to this retained object. A different
      // tolerance-feasible best point cannot borrow its objective enclosure.
      if (SCIPisStopped(scip) || !SCIPoptimumPublicationAllowed(scip, transported, witness, stored))
         throw Decline();
      // The verified scalar objective certificate closes the cutoff. No
      // variable bound is needed, including when the objective has affine terms.
      *result = SCIP_CUTOFF;
      acted = true;
      SCIPinfoMessage(scip, nullptr,
                      "lowdim certificate: lower=%.17g witness-upper=%.17g source-gap=%.17g "
                      "internal-gap=%.17g epsilon=%.17g\n",
                      lowdim::rational(m).l, lowdim::rational(value).h, lowdim::rational(value - m).h,
                      lowdim::rational(internalv - Q(transported)).h, epsilon);
      auto exactlower = m.str(), exactwitness = value.str();
      SCIPinfoMessage(scip, nullptr,
                      "lowdim rational objective: lower=%s witness=%s transported-lower=%a\n",
                      exactlower.c_str(), exactwitness.c_str(), transported);
      for (int i = 0; i < nv; ++i)
         SCIPinfoMessage(scip, nullptr, "lowdim witness: index=%d value=%a\n", i, witness_values[i]);
   } catch (const Decline &) {
   } catch (const lowdim::Refused &) {
   } catch (const std::exception &) {
   }
   auto nodes = c.nodes.size(), free = c.free.size(), work = c.work;
   std::vector<LDNode>().swap(c.nodes);
   std::vector<SCIP_VAR *>().swap(c.free);
   c.memo.clear();
   c.intern.clear();
   c.carrier_cache.clear();
   c.original.clear();
   SCIPinfoMessage(scip, nullptr, "[feature] name=low-dimension-engine applicable=%d acted=%d seconds=%.9f\n",
                   int(applicable), int(acted), c.elapsed());
   SCIPinfoMessage(scip, nullptr, "lowdim: stage=%s last=%s nodes=%zu free=%zu work=%llu\n", stage, c.last, nodes,
                   free, static_cast<unsigned long long>(work));
   return SCIP_OKAY;
}
SCIP_DECL_PRESOLEXEC(execLowdim) {
   *result = SCIP_DIDNOTRUN;
   auto data = lowdimData(presol);
   if (data->enabled && !data->attempted && nrounds == 0) {
      data->attempted = TRUE;
      *result = SCIP_DIDNOTFIND;
      SCIP_CALL(attempt(scip, result));
   }
   return SCIP_OKAY;
}
SCIP_DECL_PRESOLINIT(initLowdim) {
   lowdimData(presol)->attempted = FALSE;
   return SCIP_OKAY;
}
SCIP_DECL_PRESOLFREE(freeLowdim) {
   delete lowdimData(presol);
   SCIPpresolSetData(presol, nullptr);
   return SCIP_OKAY;
}
} // namespace
extern "C" SCIP_RETCODE SCIPincludePresolLowdim(SCIP *scip) {
   auto data = new LowdimData{TRUE, FALSE};
   SCIP_PRESOL *presol = nullptr;
   SCIP_CALL(SCIPincludePresolBasic(scip, &presol, "lowdim", "certified low dimensional exact optimum",
                                    9000000, 1, SCIP_PRESOLTIMING_FAST, execLowdim,
                                    reinterpret_cast<SCIP_PRESOLDATA *>(data)));
   SCIP_CALL(SCIPsetPresolFree(scip, presol, freeLowdim));
   SCIP_CALL(SCIPsetPresolInit(scip, presol, initLowdim));
   SCIP_CALL(SCIPaddBoolParam(scip, "presolving/lowdim/enabled", "enable certified low-dimensional engine",
                              &data->enabled, FALSE, TRUE, nullptr, nullptr));
   return SCIP_OKAY;
}

/* Read-only entry used by the full-corpus gate-cost diagnostic. It never stores
 * solutions or publishes bounds, and caps private proof work at 0.045 seconds. */
extern "C" SCIP_RETCODE SCIPprobeLowdim(SCIP *scip) {
   SCIP_RESULT result = SCIP_DIDNOTRUN;
   return attempt(scip, &result, true);
}
