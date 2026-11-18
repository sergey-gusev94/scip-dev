/** Certified integer-quadratic search over an immutable copy of original rows.
 *  The event handler owns scheduling and optional native consumers; the header
 *  owns the mathematical proof and charges every arithmetic operation. */
#include "scip/event_dualgap.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/dual_gap_certificate.hpp"
#include "scip/paid_bound_publication.h"
#include "scip/pub_event.h"
#include "scip/pub_expr.h"
#include "scip/pub_var.h"
#include "scip/scipdefplugins.h"
#include "scip/struct_scip.h"
#include "scip/struct_set.h"
#include <cfenv>
#include <chrono>
#include <cstdio>
#include <functional>
#include <unordered_map>
#include <unordered_set>
#if defined(__GLIBC__)
#include <gnu/libc-version.h>
#endif
#if defined(__SSE__)
#include <xmmintrin.h>
#endif

using namespace dualgap;
struct DualGapData {
   std::unique_ptr<Engine> engine;
   std::vector<SCIP_VAR *> variables;
   SCIP_VAR *carrier = nullptr;
   bool root = false, deferred = false, caught = false, ready = false, setupDeferred = false;
   unsigned submissionSkipped = 0, fixingSkipped = 0;
   double seconds = 0, reported = 0, feastol = 0;
   std::string refusal, submissionRefusal, fixingRefusal, publicationRefusal;
   double external = -INFINITY, scale = 0, offset = 0;
   // Presolved-model coverage of the cached bound, verified for this snapshot.
   long long coveredRuns = -1;
   int coveredConss = -1, coveredVars = -1;
   bool audited = false;
   unsigned publicationSkipped = 0, contractFailures = 0;
};
static double now() {
   return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
static DualGapData *data(SCIP *scip) {
   auto h = SCIPfindEventhdlr(scip, "dualgap");
   return h ? reinterpret_cast<DualGapData *>(SCIPeventhdlrGetData(h)) : nullptr;
}
static bool squareAccuracySupported() {
#if defined(__GLIBC__) && defined(__x86_64__)
   int major = 0, minor = 0;
   return std::sscanf(gnu_get_libc_version(), "%d.%d", &major, &minor) == 2 && major == 2 && minor >= 29 &&
          minor <= 39;
#else
   return false;
#endif
}
static Poly parse(SCIP_EXPR *expr, const std::unordered_map<SCIP_VAR *, int> &index, Work &w,
                  int depth = 0) {
   if (++w.visits > 65536 || depth > 128)
      throw Refuse("expression visits or depth");
   const char *name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
   auto child = SCIPexprGetChildren(expr);
   int n = SCIPexprGetNChildren(expr);
   if (std::strcmp(name, "var") == 0) {
      auto it = index.find(SCIPgetVarExprVar(expr));
      if (it == index.end())
         throw Refuse("source variable mapping");
      return variable(it->second);
   }
   if (std::strcmp(name, "val") == 0)
      return constant(w.from(SCIPgetValueExprValue(expr)));
   if (std::strcmp(name, "sum") == 0) {
      Poly p = constant(w.from(SCIPgetConstantExprSum(expr)));
      auto coef = SCIPgetCoefsExprSum(expr);
      for (int j = 0; j < n; ++j)
         p = sum(std::move(p), parse(child[j], index, w, depth + 1), w.from(coef[j]), w);
      return p;
   }
   if (std::strcmp(name, "prod") == 0) {
      Poly p = constant(w.from(SCIPgetCoefExprProduct(expr)));
      for (int j = 0; j < n; ++j)
         p = product(p, parse(child[j], index, w, depth + 1), w);
      return p;
   }
   if (std::strcmp(name, "pow") == 0 && SCIPgetExponentExprPow(expr) == 2) {
      Poly p = parse(child[0], index, w, depth + 1);
      return product(p, p, w);
   }
   throw Refuse("unsupported source expression");
}
static void preflight(SCIP *scip) {
   if (SCIPgetNActivePricers(scip) || SCIPgetNActiveBenders(scip))
      throw Refuse("pricing or decomposition");
#ifdef __FAST_MATH__
   throw Refuse("fast-math build");
#endif
#if defined(__SSE__)
   if (_mm_getcsr() & ((1U << 15) | (1U << 6)))
      throw Refuse("nonstandard subnormal mode");
#endif
   if (!std::numeric_limits<double>::is_iec559)
      throw Refuse("non-IEEE binary64");
   if (std::fegetround() != FE_TONEAREST)
      throw Refuse("unsupported rounding mode");
   if (SCIPgetNOrigVars(scip) < 2 || SCIPgetNOrigVars(scip) > 65 || SCIPgetNOrigConss(scip) > 256 ||
       SCIPisExact(scip) || SCIPgetSubscipDepth(scip) > 0)
      throw Refuse("counts or solver mode");
   if (SCIPgetObjsense(scip) != SCIP_OBJSENSE_MINIMIZE || SCIPgetOrigObjscale(scip) != 1 ||
       SCIPgetOrigObjoffset(scip) != 0)
      throw Refuse("objective mapping");
   SCIP_Bool relative = FALSE;
   SCIP_CALL_ABORT(SCIPgetBoolParam(scip, "constraints/linear/checkrelmaxabs", &relative));
   if (relative)
      throw Refuse("linear acceptance mode");
   std::vector<std::pair<SCIP_EXPR *, int>> pending;
   unsigned visits = 0;
   for (int k = 0; k < SCIPgetNOrigConss(scip); ++k) {
      auto cons = SCIPgetOrigConss(scip)[k];
      if (SCIPconsIsModifiable(cons))
         throw Refuse("modifiable row");
      const char *h = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      if (std::strcmp(h, "nonlinear") == 0)
         pending.push_back({SCIPgetExprNonlinear(cons), 0});
      else if (std::strcmp(h, "linear") != 0)
         throw Refuse("unsupported constraint");
   }
   while (!pending.empty()) {
      auto p = pending.back();
      pending.pop_back();
      if (++visits > 65536 || p.second > 128)
         throw Refuse("expression visits or depth");
      const char *h = SCIPexprhdlrGetName(SCIPexprGetHdlr(p.first));
      if (!std::strcmp(h, "pow") && !squareAccuracySupported())
         throw Refuse("unverified square evaluator");
      if (std::strcmp(h, "var") && std::strcmp(h, "val") && std::strcmp(h, "sum") &&
          std::strcmp(h, "prod") && (std::strcmp(h, "pow") || SCIPgetExponentExprPow(p.first) != 2))
         throw Refuse("unsupported opcode");
      for (int j = 0; j < SCIPexprGetNChildren(p.first); ++j)
         pending.push_back({SCIPexprGetChildren(p.first)[j], p.second + 1});
   }
}
static void capture(SCIP *scip, DualGapData &state) {
   preflight(scip);
   Work w;
   Source s;
   std::unordered_map<SCIP_VAR *, int> index;
   SCIP_VAR *carrier = nullptr;
   for (int j = 0; j < SCIPgetNOrigVars(scip); ++j) {
      auto var = SCIPgetOrigVars(scip)[j];
      if (SCIPvarGetType(var) == SCIP_VARTYPE_CONTINUOUS) {
         if (carrier)
            throw Refuse("continuous core");
         carrier = var;
      } else {
         index[var] = state.variables.size();
         state.variables.push_back(var);
      }
   }
   if (!carrier || state.variables.empty() || SCIPvarGetObj(carrier) != 1 ||
       !SCIPisInfinity(scip, -SCIPvarGetLbOriginal(carrier)) ||
       !SCIPisInfinity(scip, SCIPvarGetUbOriginal(carrier)))
      throw Refuse("carrier type, coefficient or bounds");
   int n = state.variables.size();
   index[carrier] = n;
   state.carrier = carrier;
   for (auto var : state.variables) {
      if (SCIPvarGetObj(var) != 0)
         throw Refuse("objective ownership");
      double lb = SCIPvarGetLbOriginal(var), ub = SCIPvarGetUbOriginal(var);
      bool finiteL = !SCIPisInfinity(scip, -lb), finiteU = !SCIPisInfinity(scip, ub);
      s.haslo.push_back(finiteL);
      s.hashi.push_back(finiteU);
      s.lower.push_back(finiteL ? w.from(lb) : Q(0));
      s.upper.push_back(finiteU ? w.from(ub) : Q(0));
   }
   int uses = 0;
   size_t retained = 0;
   for (int k = 0; k < SCIPgetNOrigConss(scip); ++k) {
      auto cons = SCIPgetOrigConss(scip)[k];
      const char *h = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      Poly p;
      double lhs, rhs;
      bool linear = std::strcmp(h, "linear") == 0;
      if (linear) {
         p = constant(0);
         std::unordered_set<SCIP_VAR *> seen;
         auto vars = SCIPgetVarsLinear(scip, cons);
         auto vals = SCIPgetValsLinear(scip, cons);
         for (int j = 0; j < SCIPgetNVarsLinear(scip, cons); ++j) {
            if (++w.visits > 65536 || !seen.insert(vars[j]).second)
               throw Refuse("visits or repeated linear column");
            auto it = index.find(vars[j]);
            if (it == index.end())
               throw Refuse("linear mapping");
            p = sum(std::move(p), variable(it->second), w.from(vals[j]), w);
         }
         lhs = SCIPgetLhsLinear(scip, cons);
         rhs = SCIPgetRhsLinear(scip, cons);
      } else {
         p = parse(SCIPgetExprNonlinear(cons), index, w);
         lhs = SCIPgetLhsNonlinear(cons);
         rhs = SCIPgetRhsNonlinear(cons);
      }
      bool haslo = !SCIPisInfinity(scip, -lhs), hashi = !SCIPisInfinity(scip, rhs);
      bool carrierused = false;
      for (auto &t : p.absolute)
         if (std::find(t.first.begin(), t.first.end(), n) != t.first.end()) {
            carrierused = true;
            if (t.first != Key{n})
               throw Refuse("nonlinear carrier occurrence");
         }
      if (carrierused) {
         if (++uses > 1 || haslo || !hashi || rhs != 0 || p.coefficient({n}) != -1)
            throw Refuse("carrier ownership or orientation");
         p.carrierabsolute = p.absolute[{n}];
         p.terms.erase({n});
         p.absolute.erase({n});
         retained += p.terms.size() + p.absolute.size();
         s.objective = std::move(p);
      } else {
         Row row;
         row.p = std::move(p);
         row.haslo = haslo;
         row.hashi = hashi;
         row.relative = linear;
         if (haslo)
            row.lo = w.from(lhs);
         if (hashi)
            row.hi = w.from(rhs);
         retained += row.p.terms.size() + row.p.absolute.size();
         s.rows.push_back(std::move(row));
      }
      if (retained > 10000)
         throw Refuse("proof storage");
   }
   if (uses != 1)
      throw Refuse("missing carrier row");
   state.engine = std::make_unique<Engine>(std::move(s));
   state.engine->w = w;
}
static bool mapping(SCIP *scip, DualGapData &state) {
   for (size_t j = 0; j < state.variables.size(); ++j) {
      auto original = state.variables[j];
      SCIP_VAR *var = nullptr;
      if (SCIPgetTransformedVar(scip, original, &var) != SCIP_OKAY || !var)
         return false;
      auto status = SCIPvarGetStatus(var);
      if (status != SCIP_VARSTATUS_COLUMN && status != SCIP_VARSTATUS_LOOSE &&
          status != SCIP_VARSTATUS_FIXED)
         return false;
      if (status == SCIP_VARSTATUS_FIXED && state.engine->haswinner &&
          dyadic(SCIPvarGetLbGlobal(var)) != Q(state.engine->winner[j]))
         return false;
   }
   // The outward carrier value cannot be assigned to a presolve-fixed or
   // multiple-aggregated variable, even when every integer coordinate maps.
   SCIP_VAR *carrier = nullptr;
   if (SCIPgetTransformedVar(scip, state.carrier, &carrier) != SCIP_OKAY || !carrier ||
       (SCIPvarGetStatus(carrier) != SCIP_VARSTATUS_COLUMN &&
        SCIPvarGetStatus(carrier) != SCIP_VARSTATUS_LOOSE))
      return false;
   return true;
}
/** Exact positive scaling is the sole authority for source/LP correspondence. */
static Q matchingScale(const std::vector<Q> &a, const Q &rhs, const Side &original, Work &work) {
   Q scale = 0;
   for (size_t j = 0; j < a.size(); ++j) {
      if (a[j] != 0 && scale == 0)
         scale = work.op('/', original.a[j], a[j]);
      if (a[j] == 0 && original.a[j] != 0)
         return 0;
   }
   if (scale <= 0)
      return 0;
   for (size_t j = 0; j < a.size(); ++j)
      if (work.op('*', scale, a[j]) != original.a[j])
         return 0;
   return work.op('*', scale, rhs) == original.rhs ? scale : Q(0);
}
/** Certify an untrusted proposal without losing the cached QP certificate. */
static void acceptLPProposal(Engine &engine, const std::vector<double> &weights) {
   auto proposal = engine.certify(weights);
   ++engine.counters.lpcertified;
   engine.select(std::move(proposal));
}
static void tryLP(SCIP *scip, DualGapData &state) {
   Engine &e = *state.engine;
   if (SCIPgetLPSolstat(scip) != SCIP_LPSOLSTAT_OPTIMAL)
      return;
   uint64_t exactlimit = e.w.exactlimit, floatlimit = e.w.floatlimit;
   e.w.exactlimit = std::min(exactlimit, e.w.exact + 50000);
   e.w.floatlimit = std::min(floatlimit, e.w.floating + 25000);
   ++e.counters.lpattempts;
   try {
      std::unordered_map<SCIP_VAR *, int> ids;
      bool complete = true;
      for (size_t j = 0; j < state.variables.size(); ++j) {
         SCIP_VAR *var = nullptr;
         SCIP_CALL_ABORT(SCIPgetTransformedVar(scip, state.variables[j], &var));
         if (!var || (SCIPvarGetStatus(var) != SCIP_VARSTATUS_COLUMN &&
                      SCIPvarGetStatus(var) != SCIP_VARSTATUS_LOOSE)) {
            complete = false;
            break;
         }
         ids[var] = j;
      }
      std::vector<double> weights(e.sides.size());
      SCIP_ROW **rows = nullptr;
      int nr = 0;
      SCIP_CALL_ABORT(SCIPgetLPRowsData(scip, &rows, &nr));
      if (complete)
         for (int r = 0; r < nr; ++r) {
            e.w.fp(4);
            double dual = SCIProwGetDualsol(rows[r]);
            if (!std::isfinite(dual) || dual == 0)
               continue;
            double side = dual > 0 ? SCIProwGetLhs(rows[r]) : SCIProwGetRhs(rows[r]);
            if (SCIPisInfinity(scip, std::abs(side)))
               continue;
            std::vector<Q> a(state.variables.size());
            auto cols = SCIProwGetCols(rows[r]);
            auto vals = SCIProwGetVals(rows[r]);
            bool known = true;
            for (int j = 0; j < SCIProwGetNNonz(rows[r]); ++j) {
               auto it = ids.find(SCIPcolGetVar(cols[j]));
               if (it == ids.end()) {
                  known = false;
                  break;
               }
               a[it->second] = e.w.op('+', a[it->second], e.w.from(dual > 0 ? vals[j] : -vals[j]));
            }
            if (!known)
               continue;
            Q rhs = e.w.op('-', e.w.from(dual > 0 ? side : -side),
                           e.w.from(dual > 0 ? SCIProwGetConstant(rows[r]) : -SCIProwGetConstant(rows[r])));
            for (size_t k = 0; k < e.sides.size(); ++k) {
               auto &original = e.sides[k];
               if (original.kind != 0)
                  continue;
               Q scale = matchingScale(a, rhs, original, e.w);
               if (scale <= 0)
                  continue;
               Q proposed = e.w.op('/', e.w.from(std::abs(dual)), scale);
               e.w.charge(proposed);
               e.w.fp(2);
               weights[k] += proposed.convert_to<double>();
               break;
            }
         }
      acceptLPProposal(e, weights);
   } catch (const Refuse &) {
      ++e.counters.lpfallback;
   }
   e.w.exactlimit = exactlimit;
   e.w.floatlimit = floatlimit;
}
static bool currentcheck(SCIP *scip, SCIP_SOL *sol, Engine &e) {
   Arithmetic iv{e.w};
   double reserve = std::min(SCIPfeastol(scip), SCIPgetLPFeastol(scip)) / 4;
   auto inside = [&](I v, double lhs, double rhs) {
      return (SCIPisInfinity(scip, -lhs) || v.lo >= lhs - reserve) &&
             (SCIPisInfinity(scip, rhs) || v.hi <= rhs + reserve);
   };
   for (int k = 0; k < SCIPgetNConss(scip); ++k) {
      auto cons = SCIPgetConss(scip)[k];
      if ((!SCIPconsIsActive(cons) || SCIPconsIsLocal(cons)))
         continue;
      const char *h = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      if (std::strcmp(h, "linear") == 0) {
         I activity{0, 0};
         auto vars = SCIPgetVarsLinear(scip, cons);
         auto coefs = SCIPgetValsLinear(scip, cons);
         for (int j = 0; j < SCIPgetNVarsLinear(scip, cons); ++j) {
            double v = SCIPgetSolVal(scip, sol, vars[j]);
            activity = iv.add(activity, iv.mul({coefs[j], coefs[j]}, {v, v}));
         }
         if (!inside(activity, SCIPgetLhsLinear(scip, cons), SCIPgetRhsLinear(scip, cons)))
            return false;
      } else if (std::strcmp(h, "nonlinear") == 0) {
         std::vector<std::pair<SCIP_EXPR *, bool>> stack{{SCIPgetExprNonlinear(cons), false}};
         std::unordered_map<SCIP_EXPR *, I> vals;
         while (!stack.empty()) {
            auto cur = stack.back();
            stack.pop_back();
            auto expr = cur.first;
            if (vals.count(expr))
               continue;
            if (++e.w.visits > 65536)
               throw Refuse("current expression visits");
            int n = SCIPexprGetNChildren(expr);
            auto children = SCIPexprGetChildren(expr);
            const char *op = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
            if (!cur.second && n) {
               stack.push_back({expr, true});
               for (int j = 0; j < n; ++j)
                  stack.push_back({children[j], false});
               continue;
            }
            I value{0, 0};
            if (!std::strcmp(op, "var")) {
               double v = SCIPgetSolVal(scip, sol, SCIPgetVarExprVar(expr));
               value = iv.checked(v, v);
            } else if (!std::strcmp(op, "val")) {
               double v = SCIPgetValueExprValue(expr);
               value = iv.checked(v, v);
            } else if (!std::strcmp(op, "sum")) {
               double c = SCIPgetConstantExprSum(expr);
               value = {c, c};
               auto coefs = SCIPgetCoefsExprSum(expr);
               for (int j = 0; j < n; ++j)
                  value = iv.add(value, iv.mul({coefs[j], coefs[j]}, vals.at(children[j])));
            } else if (!std::strcmp(op, "prod")) {
               double c = SCIPgetCoefExprProduct(expr);
               value = {c, c};
               for (int j = 0; j < n; ++j)
                  value = iv.mul(value, vals.at(children[j]));
            } else if (!std::strcmp(op, "pow") && SCIPgetExponentExprPow(expr) == 2) {
               if (!squareAccuracySupported())
                  return false;
               value = iv.square(vals.at(children[0]));
               double err = std::max(std::abs(value.lo), std::abs(value.hi)) * std::ldexp(1., -50) +
                            std::numeric_limits<double>::denorm_min();
               value = iv.add(value, {-err, err});
            } else
               return false;
            vals[expr] = value;
            auto aux = SCIPgetExprAuxVarNonlinear(expr);
            if (aux) {
               double v = value.lo / 2 + value.hi / 2;
               if (!std::isfinite(v) || !inside({v, v}, SCIPvarGetLbGlobal(aux), SCIPvarGetUbGlobal(aux)))
                  return false;
               SCIP_CALL_ABORT(SCIPsetSolVal(scip, sol, aux, v));
            }
         }
         if (!inside(vals.at(SCIPgetExprNonlinear(cons)), SCIPgetLhsNonlinear(cons),
                     SCIPgetRhsNonlinear(cons)))
            return false;
      } else
         return false;
   }
   for (int j = 0; j < SCIPgetNVars(scip); ++j) {
      auto var = SCIPgetVars(scip)[j];
      double v = SCIPgetSolVal(scip, sol, var);
      if (!inside({v, v}, SCIPvarGetLbGlobal(var), SCIPvarGetUbGlobal(var)))
         return false;
   }
   SCIP_ROW **rows = nullptr;
   int nr = 0;
   SCIP_CALL_ABORT(SCIPgetLPRowsData(scip, &rows, &nr));
   for (int k = 0; k < nr; ++k) {
      if (SCIProwIsLocal(rows[k]))
         continue;
      I activity{SCIProwGetConstant(rows[k]), SCIProwGetConstant(rows[k])};
      auto cols = SCIProwGetCols(rows[k]);
      auto coeffs = SCIProwGetVals(rows[k]);
      for (int j = 0; j < SCIProwGetNNonz(rows[k]); ++j) {
         double v = SCIPgetSolVal(scip, sol, SCIPcolGetVar(cols[j]));
         activity = iv.add(activity, iv.mul({coeffs[j], coeffs[j]}, {v, v}));
      }
      if (!inside(activity, SCIProwGetLhs(rows[k]), SCIProwGetRhs(rows[k])))
         return false;
   }
   return true;
}
static bool exactcurrent(SCIP *scip, DualGapData &state, SCIP_SOL *sol) {
   Engine &e = *state.engine;
   std::unordered_map<SCIP_VAR *, int> ids;
   std::vector<Q> point;
   for (size_t j = 0; j < state.variables.size(); ++j) {
      SCIP_VAR *var = nullptr;
      SCIP_CALL_ABORT(SCIPgetTransformedVar(scip, state.variables[j], &var));
      ids[var] = j;
      point.push_back(Q(e.winner[j]));
      if ((!SCIPisInfinity(scip, -SCIPvarGetLbGlobal(var)) &&
           point.back() < dyadic(SCIPvarGetLbGlobal(var))) ||
          (!SCIPisInfinity(scip, SCIPvarGetUbGlobal(var)) &&
           point.back() > dyadic(SCIPvarGetUbGlobal(var))))
         return false;
   }
   SCIP_VAR *carrier = nullptr;
   SCIP_CALL_ABORT(SCIPgetTransformedVar(scip, state.carrier, &carrier));
   if (!carrier || (SCIPvarGetStatus(carrier) != SCIP_VARSTATUS_COLUMN &&
                    SCIPvarGetStatus(carrier) != SCIP_VARSTATUS_LOOSE))
      return false;
   ids[carrier] = point.size();
   point.push_back(e.w.from(SCIPgetSolVal(scip, sol, carrier)));
   for (int k = 0; k < SCIPgetNConss(scip); ++k) {
      auto cons = SCIPgetConss(scip)[k];
      if ((!SCIPconsIsActive(cons) || SCIPconsIsLocal(cons)))
         continue;
      Poly p;
      double lhs, rhs;
      auto h = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      if (!std::strcmp(h, "nonlinear")) {
         try {
            p = parse(SCIPgetExprNonlinear(cons), ids, e.w);
         } catch (const Refuse &) {
            return false;
         }
         lhs = SCIPgetLhsNonlinear(cons);
         rhs = SCIPgetRhsNonlinear(cons);
      } else if (!std::strcmp(h, "linear")) {
         auto vars = SCIPgetVarsLinear(scip, cons);
         auto coefs = SCIPgetValsLinear(scip, cons);
         for (int j = 0; j < SCIPgetNVarsLinear(scip, cons); ++j) {
            auto it = ids.find(vars[j]);
            if (it == ids.end())
               return false;
            p.terms[{it->second}] = e.w.op('+', p.terms[{it->second}], e.w.from(coefs[j]));
         }
         lhs = SCIPgetLhsLinear(scip, cons);
         rhs = SCIPgetRhsLinear(scip, cons);
      } else
         return false;
      Q value = 0;
      for (auto &term : p.terms) {
         Q v = term.second;
         for (int j : term.first)
            v = e.w.op('*', v, point[j]);
         value = e.w.op('+', value, v);
      }
      if (!SCIPisInfinity(scip, -lhs) && value < e.w.from(lhs))
         return false;
      if (!SCIPisInfinity(scip, rhs) && value > e.w.from(rhs))
         return false;
   }
   return true;
}
static bool acceptanceUnchanged(SCIP *scip, const DualGapData &state) {
   SCIP_Bool relative = FALSE;
   return SCIPgetBoolParam(scip, "constraints/linear/checkrelmaxabs", &relative) == SCIP_OKAY &&
          !relative && SCIPfeastol(scip) == state.feastol;
}
/** Terms with fixed core coordinates replaced by their exact values. */
static Terms substituted(const Terms &terms, const std::vector<bool> &fixed, const std::vector<Q> &value,
                         Work &w) {
   Terms out;
   for (const auto &item : terms) {
      Q coef = item.second;
      Key key;
      for (int j : item.first)
         if (j < int(fixed.size()) && fixed[j])
            coef = w.op('*', coef, value[j]);
         else
            key.push_back(j);
      out[key] = w.op('+', out[key], coef);
   }
   for (auto it = out.begin(); it != out.end();)
      it = it->second == 0 ? out.erase(it) : std::next(it);
   return out;
}
/** Exact alpha != 0 with live = alpha * source on every nonconstant term. */
static bool proportional(const Terms &source, const Terms &live, Q &alpha, Work &w) {
   alpha = 0;
   for (const auto &item : live)
      if (!item.first.empty()) {
         auto it = source.find(item.first);
         if (it == source.end())
            return false;
         alpha = w.op('/', item.second, it->second);
         break;
      }
   if (alpha == 0)
      return false;
   for (const auto *terms : {&source, &live})
      for (const auto &item : *terms) {
         if (item.first.empty())
            continue;
         auto s = source.find(item.first), l = live.find(item.first);
         Q a = s == source.end() ? Q(0) : s->second, b = l == live.end() ? Q(0) : l->second;
         if (w.op('*', alpha, a) != b)
            return false;
      }
   return true;
}
/** A paid bound must cover every point that an active acceptance route can
 *  accept. The allowances are derived from SCIP's checks of the original model;
 *  during the search SCIP also accepts points by the checks of the presolved
 *  model. Prove that every point the presolved checks accept also satisfies the
 *  original rows, bounds, integrality and epigraph within the certified
 *  allowances, or refuse. Uses its own counted work, never the search budget. */
static bool presolvedCovered(SCIP *scip, DualGapData &state, std::string &why) {
   Engine &e = *state.engine;
   const int n = state.variables.size();
   Work w;
   w.exactlimit = 4000000;
   w.floatlimit = 4000000;
   Work saved = e.w;
   e.w = w;
   struct Restore {
      Engine &e;
      Work &saved;
      ~Restore() { e.w = saved; }
   } restore{e, saved};
   try {
      Q tol = dyadic(state.feastol), tau = e.integralityRadius();
      Q gamma2 = (Q(2) / (Z(1) << 53)) / (Q(1) - Q(2) / (Z(1) << 53));
      Q bt = tol / (Q(1) - gamma2), boundtol = bt / (1 - bt);
      std::unordered_map<SCIP_VAR *, int> index;
      std::vector<bool> fixed(n, false);
      std::vector<Q> value(n), magnitude(n), rounded(n);
      for (int j = 0; j < n; ++j) {
         magnitude[j] = std::max(absq(e.Ylo[j]), absq(e.Yhi[j]));
         rounded[j] = std::max(absq(Q(e.lo[j])), absq(Q(e.hi[j])));
         SCIP_VAR *var = nullptr;
         if (SCIPgetTransformedVar(scip, state.variables[j], &var) != SCIP_OKAY || !var) {
            why = "presolved core mapping";
            return false;
         }
         auto status = SCIPvarGetStatus(var);
         if (status == SCIP_VARSTATUS_FIXED) {
            Q v = e.w.from(SCIPvarGetLbGlobal(var));
            if (floorq(v) != ceilq(v) || v < Q(e.lo[j]) || v > Q(e.hi[j])) {
               why = "presolved fixed value outside the certified box";
               return false;
            }
            fixed[j] = true;
            value[j] = v;
            continue;
         }
         if (status != SCIP_VARSTATUS_COLUMN && status != SCIP_VARSTATUS_LOOSE) {
            why = "presolved core mapping";
            return false;
         }
         // Integrality is checked for every noncontinuous column.
         if (SCIPvarGetType(var) == SCIP_VARTYPE_CONTINUOUS) {
            why = "presolved continuous core";
            return false;
         }
         double lb = SCIPvarGetLbGlobal(var), ub = SCIPvarGetUbGlobal(var);
         if (SCIPisInfinity(scip, -lb) || SCIPisInfinity(scip, ub)) {
            why = "presolved unbounded core";
            return false;
         }
         // Relative bound acceptance, then rounding by the integrality radius.
         Q l = e.w.from(lb), u = e.w.from(ub);
         Q low = e.w.op('-', e.w.op('-', l, e.w.op('*', boundtol, std::max(Q(1), absq(l)))), tau);
         Q high = e.w.op('+', e.w.op('+', u, e.w.op('*', boundtol, std::max(Q(1), absq(u)))), tau);
         if (ceilq(low) < Z(e.lo[j]) || floorq(high) > Z(e.hi[j])) {
            why = "presolved bounds outside the certified box";
            return false;
         }
         index[var] = j;
      }
      SCIP_VAR *carrier = nullptr;
      if (SCIPgetTransformedVar(scip, state.carrier, &carrier) != SCIP_OKAY || !carrier ||
          (SCIPvarGetStatus(carrier) != SCIP_VARSTATUS_COLUMN &&
           SCIPvarGetStatus(carrier) != SCIP_VARSTATUS_LOOSE) ||
          !(SCIPvarGetObj(carrier) > 0)) {
         why = "presolved carrier";
         return false;
      }
      index[carrier] = n;
      for (int j = 0; j < SCIPgetNVars(scip); ++j)
         if (SCIPgetVars(scip)[j] != carrier && SCIPvarGetObj(SCIPgetVars(scip)[j]) != 0) {
            why = "presolved objective";
            return false;
         }
      std::vector<Row> live;
      std::vector<bool> carries;
      for (int k = 0; k < SCIPgetNConss(scip); ++k) {
         auto cons = SCIPgetConss(scip)[k];
         if (!SCIPconsIsActive(cons) || !SCIPconsIsChecked(cons))
            continue;
         const char *h = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
         Row row;
         double lhs, rhs;
         if (!std::strcmp(h, "linear")) {
            row.p = constant(0);
            auto vars = SCIPgetVarsLinear(scip, cons);
            auto vals = SCIPgetValsLinear(scip, cons);
            for (int j = 0; j < SCIPgetNVarsLinear(scip, cons); ++j) {
               if (++e.w.visits > 65536)
                  throw Refuse("presolved visits");
               auto it = index.find(vars[j]);
               if (it == index.end()) {
                  why = "presolved row outside the certified variables";
                  return false;
               }
               row.p = sum(std::move(row.p), variable(it->second), e.w.from(vals[j]), e.w);
            }
            lhs = SCIPgetLhsLinear(scip, cons);
            rhs = SCIPgetRhsLinear(scip, cons);
            row.relative = true;
         } else if (!std::strcmp(h, "nonlinear")) {
            row.p = parse(SCIPgetExprNonlinear(cons), index, e.w);
            lhs = SCIPgetLhsNonlinear(cons);
            rhs = SCIPgetRhsNonlinear(cons);
         } else {
            why = std::string("presolved constraint type ") + h;
            return false;
         }
         row.haslo = !SCIPisInfinity(scip, -lhs);
         row.hashi = !SCIPisInfinity(scip, rhs);
         if (row.haslo)
            row.lo = e.w.from(lhs);
         if (row.hashi)
            row.hi = e.w.from(rhs);
         bool uses = false;
         for (auto &t : row.p.terms)
            uses |= std::find(t.first.begin(), t.first.end(), n) != t.first.end();
         live.push_back(std::move(row));
         carries.push_back(uses);
      }
      // Every finite side of every original row: a proportional presolved row
      // whose side is no looser and whose allowance is no larger, or the side
      // holds within its allowance on the whole certified integer box.
      for (size_t k = 0; k < e.s.rows.size(); ++k) {
         const Row &row = e.s.rows[k];
         Terms source = substituted(row.p.terms, fixed, value, e.w);
         Q cs = source.count(Key{}) ? source[Key{}] : Q(0);
         source.erase(Key{});
         for (int side = 0; side < 2; ++side) {
            if (side == 0 ? !row.haslo : !row.hashi)
               continue;
            Q target = e.w.op('-', side == 0 ? row.lo : row.hi, cs);
            bool covered = false;
            for (size_t r = 0; r < live.size() && !covered; ++r) {
               if (carries[r])
                  continue;
               Terms terms = live[r].p.terms;
               Q cl = terms.count(Key{}) ? terms[Key{}] : Q(0);
               terms.erase(Key{});
               Q alpha;
               if (!proportional(source, terms, alpha, e.w))
                  continue;
               bool lower = (side == 0) == (alpha > 0);
               if (lower ? !live[r].haslo : !live[r].hashi)
                  continue;
               Q allowed = e.w.op('/', e.allowance(live[r], magnitude, rounded, tol, tau), absq(alpha));
               if (allowed > e.eta[k])
                  continue;
               Q bound = e.w.op('/', e.w.op('-', lower ? live[r].lo : live[r].hi, cl), alpha);
               covered = side == 0 ? bound >= target : bound <= target;
            }
            if (!covered) {
               // Interval of the substituted row over the certified box.
               Q low = 0, high = 0;
               for (auto &item : source) {
                  Q a = item.second, b = item.second;
                  for (int j : item.first) {
                     Q l = e.lo[j], u = e.hi[j];
                     Q c[4] = {e.w.op('*', a, l), e.w.op('*', a, u), e.w.op('*', b, l), e.w.op('*', b, u)};
                     a = *std::min_element(c, c + 4);
                     b = *std::max_element(c, c + 4);
                  }
                  low = e.w.op('+', low, a);
                  high = e.w.op('+', high, b);
               }
               covered = side == 0 ? low >= e.w.op('-', target, e.eta[k])
                                   : high <= e.w.op('+', target, e.eta[k]);
            }
            if (!covered) {
               why = "original row without a covering presolved row";
               return false;
            }
         }
      }
      // The epigraph: one presolved row proportional to f(x) - z, no looser,
      // whose tolerance, graph error and operation count fit the objective
      // allowance used by the search.
      Terms source = substituted(e.s.objective.terms, fixed, value, e.w);
      source[{n}] = -1;
      Q cs = source.count(Key{}) ? source[Key{}] : Q(0);
      source.erase(Key{});
      int found = 0;
      for (size_t r = 0; r < live.size(); ++r) {
         if (!carries[r])
            continue;
         if (++found > 1) {
            why = "carrier in several presolved rows";
            return false;
         }
         Terms terms = live[r].p.terms;
         Q cl = terms.count(Key{}) ? terms[Key{}] : Q(0);
         terms.erase(Key{});
         Q alpha;
         if (live[r].relative || !proportional(source, terms, alpha, e.w) || alpha <= 0 || !live[r].hashi ||
             e.w.op('/', e.w.op('-', live[r].hi, cl), alpha) > e.w.op('-', Q(0), cs) || tol / alpha > tol ||
             e.w.op('/', live[r].p.error(magnitude, e.w), alpha) > e.objectiveerror ||
             e.w.op('*', Q(live[r].p.operations + 2), live[r].p.absolute[{n}] / alpha) >
                 e.w.op('*', Q(e.s.objective.operations + 2), e.s.objective.carrierabsolute)) {
            why = "presolved epigraph";
            return false;
         }
      }
      if (found != 1) {
         why = "presolved epigraph missing";
         return false;
      }
      return true;
   } catch (const Refuse &ex) {
      why = std::string("presolved coverage: ") + ex.what();
      return false;
   }
}
/** Find an external value whose actual rounded native conversion stays below
 *  the exact internal certificate, including a large offset or nonunit scale. */
static double publicationValue(Engine &engine, Q os, Q ts, Q to) {
   if (ts <= 0)
      throw Refuse("objective scale");
   Arithmetic iv{engine.w};
   Q internal = (engine.bound - os) / ts - to;
   double external = iv.enc(engine.bound).lo;
   for (int k = 0; k < 16; ++k) {
      I value = iv.sub(iv.div(iv.sub({external, external}, iv.enc(os)), iv.enc(ts)), iv.enc(to));
      if (dyadic(value.hi) <= internal)
         return external;
      engine.w.fp();
      // With cancellation in the native subtraction, one external ulp can
      // be much smaller than an internal rounding error. Pay that error in
      // external units before the next outward conversion.
      Q gap = engine.w.op('-', dyadic(value.hi), internal);
      external = iv.enc(engine.w.op('-', dyadic(external), engine.w.op('*', gap, ts))).lo;
   }
   return -INFINITY;
}
/** Refuse a bound that the presolved acceptance is not proved to respect, or
 *  that lies above a stored solution (exact, both objective units). */
static bool publishable(SCIP *scip, DualGapData &state, double external) {
   if (!std::isfinite(external))
      return false;
   long long runs = SCIPgetNRuns(scip);
   int conss = SCIPgetNConss(scip), vars = SCIPgetNVars(scip);
   if (runs != state.coveredRuns || conss != state.coveredConss || vars != state.coveredVars) {
      std::string why;
      if (!presolvedCovered(scip, state, why)) {
         state.publicationRefusal = why;
         ++state.publicationSkipped;
         return false;
      }
      state.coveredRuns = runs;
      state.coveredConss = conss;
      state.coveredVars = vars;
   }
   SCIP_Real internal = 0;
   Q original = dyadic(external);
   if (!SCIPpaidBoundTransport(scip, original, &internal) ||
       !SCIPpaidBoundIncumbentsCompatible(scip, internal, original)) {
      state.publicationRefusal = "stored solution below the bound";
      ++state.publicationSkipped;
      return false;
   }
   return true;
}
static SCIP_RETCODE publish(SCIP *scip, DualGapData &state) {
   if (!acceptanceUnchanged(scip, state))
      return SCIP_OKAY;
   if (SCIPinProbing(scip) || SCIPinDive(scip) || SCIPinRepropagation(scip) ||
       SCIPgetNActivePricers(scip) || SCIPgetNActiveBenders(scip))
      return SCIP_OKAY;
   Engine &e = *state.engine;
   Arithmetic iv{e.w};
   if (e.hasbound) {
      // Enclose SCIP's actual nearest-rounded original-to-internal conversion.
      Q os = dyadic(SCIPgetOrigObjoffset(scip)), ts = dyadic(SCIPgetTransObjscale(scip)),
        to = dyadic(SCIPgetTransObjoffset(scip));
      double external = publicationValue(e, os, ts, to);
      state.external = -INFINITY;
      state.coveredRuns = -1;
      if (publishable(scip, state, external)) {
         state.external = external;
         state.scale = SCIPgetTransObjscale(scip);
         state.offset = SCIPgetTransObjoffset(scip);
         if (external > SCIPgetLocalDualbound(scip)) {
            SCIP_CALL(SCIPupdateLocalDualbound(scip, external));
            ++e.counters.published;
         }
      }
   }
   if (!e.haswinner || !e.finished)
      return SCIP_OKAY;
   if (!mapping(scip, state)) {
      ++state.submissionSkipped;
      state.submissionRefusal = "transformed mapping";
      return SCIP_OKAY;
   }
   // Candidate checks cannot repair or reject a row: first prove a strict
   // source feasibility margin from its actual captured evaluation graph.
   std::vector<Q> magnitudes;
   for (auto v : e.winner)
      magnitudes.push_back(absq(Q(v)));
   Q reserve = dyadic(SCIPfeastol(scip)) / 2;
   for (auto &row : e.s.rows) {
      Q value = row.p.evaluate(e.winner, e.w), error = row.p.error(magnitudes, e.w);
      if ((row.haslo && value < row.lo + error - reserve) ||
          (row.hashi && value > row.hi - error + reserve)) {
         ++state.submissionSkipped;
         state.submissionRefusal = "source feasibility margin";
         return SCIP_OKAY;
      }
   }
   double carrier = iv.enc(e.winnervalue).hi;
   Q ferror = e.s.objective.error(magnitudes, e.w);
   if (ferror + Q(2) * (absq(e.winnervalue) + 1) / (Z(1) << 53) > reserve) {
      ++state.submissionSkipped;
      state.submissionRefusal = "source objective margin";
      return SCIP_OKAY;
   }
   SCIP_SOL *sol = nullptr;
   SCIP_CALL(SCIPcreateSol(scip, &sol, nullptr));
   for (size_t j = 0; j < state.variables.size(); ++j)
      SCIP_CALL(SCIPsetSolVal(scip, sol, state.variables[j], double(e.winner[j])));
   SCIP_CALL(SCIPsetSolVal(scip, sol, state.carrier, carrier));
   SCIP_Bool feasible = FALSE, stored = FALSE;
   bool checked = false, exactlive = false;
   try {
      checked = currentcheck(scip, sol, e);
      if (checked)
         exactlive = exactcurrent(scip, state, sol);
   } catch (const Refuse &ex) {
      SCIP_CALL(SCIPfreeSol(scip, &sol));
      throw;
   }
   if (!checked) {
      ++state.submissionSkipped;
      state.submissionRefusal = "live transformed check (handler, row or bound)";
      SCIP_CALL(SCIPfreeSol(scip, &sol));
      return SCIP_OKAY;
   }
   SCIP_CALL(SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE));
   if (feasible)
      SCIP_CALL(SCIPtrySol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
   SCIP_CALL(SCIPfreeSol(scip, &sol));
   if (stored) {
      ++e.counters.incumbents;
      e.counters.submissionnode = SCIPgetNTotalNodes(scip);
   }
   ++e.counters.fixingattempts;
   // A failed storage or a wider native carrier must not fix under a smaller T.
   // Bound publication is independent of this optional consumer.
   // The fixing removes accepted points, so the presolved acceptance must be
   // covered as for the bound.
   if (!stored || !exactlive || e.counters.ties || !SCIPallowWeakDualReds(scip) ||
       dyadic(SCIPgetPrimalbound(scip)) > e.finalcutoff()) {
      ++state.fixingSkipped;
      state.fixingRefusal = !stored                        ? "submission not stored"
                            : !exactlive                   ? "live exact check"
                            : e.counters.ties              ? "multiple retained tuples"
                            : !SCIPallowWeakDualReds(scip) ? "weak dual reductions off"
                                                           : "incumbent above cutoff";
      return SCIP_OKAY;
   }
   std::string uncovered;
   if (!presolvedCovered(scip, state, uncovered)) {
      ++state.fixingSkipped;
      state.fixingRefusal = "presolved coverage: " + uncovered;
      return SCIP_OKAY;
   }
   bool needed = false;
   for (size_t j = 0; j < state.variables.size(); ++j) {
      SCIP_VAR *var = nullptr;
      SCIP_CALL(SCIPgetTransformedVar(scip, state.variables[j], &var));
      double value = double(e.winner[j]);
      needed |= SCIPvarGetLbGlobal(var) != value || SCIPvarGetUbGlobal(var) != value;
      double lower = iv.enc(e.w.op('-', Q(e.winner[j]), e.integralityRadius())).lo;
      double upper = iv.enc(e.w.op('+', Q(e.winner[j]), e.integralityRadius())).hi;
      if (!SCIPisFeasGE(scip, lower, value) || !SCIPisFeasLE(scip, upper, value)) {
         ++state.fixingSkipped;
         state.fixingRefusal = "integrality tube";
         return SCIP_OKAY;
      }
      if (SCIPvarGetStatus(var) == SCIP_VARSTATUS_FIXED && SCIPvarGetLbGlobal(var) != value) {
         ++state.fixingSkipped;
         state.fixingRefusal = "different fixed value";
         return SCIP_OKAY;
      }
   }
   if (!needed) {
      ++state.fixingSkipped;
      state.fixingRefusal = "bounds already fixed";
      return SCIP_OKAY;
   }
   for (size_t j = 0; j < state.variables.size(); ++j) {
      SCIP_VAR *var = nullptr;
      SCIP_CALL(SCIPgetTransformedVar(scip, state.variables[j], &var));
      SCIP_CALL(SCIPchgVarLbGlobal(scip, var, double(e.winner[j])));
      SCIP_CALL(SCIPchgVarUbGlobal(scip, var, double(e.winner[j])));
   }
   ++e.counters.fixings;
   e.counters.fixingnode = SCIPgetNTotalNodes(scip);
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTFREE(freeDualgap) {
   delete reinterpret_cast<DualGapData *>(SCIPeventhdlrGetData(eventhdlr));
   SCIPeventhdlrSetData(eventhdlr, nullptr);
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT(initDualgap) {
   auto &state = *data(scip);
   state = DualGapData{};
   if (!scip->set->dualgap_enabled)
      return SCIP_OKAY;
   double start = now();
   try {
      capture(scip, state);
      SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED | SCIP_EVENTTYPE_SOLFOUND, eventhdlr, nullptr,
                                nullptr));
      state.caught = true;
   } catch (const Refuse &e) {
      state.refusal = e.what();
   }
   state.seconds += now() - start;
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(exitDualgap) {
   auto &state = *data(scip);
   if (state.caught) {
      SCIP_CALL(SCIPdropEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED | SCIP_EVENTTYPE_SOLFOUND, eventhdlr, nullptr, -1));
      state.caught = false;
   }
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXITSOL(statsDualgap) {
   if (!scip->set->dualgap_enabled)
      return SCIP_OKAY;
   auto &state = *data(scip);
   Counters empty;
   auto &c = state.engine ? state.engine->counters : empty;
   SCIPinfoMessage(scip, nullptr, "[feature] name=dual-gap-budgets applicable=%d acted=%d seconds=%.9f\n",
                   int(c.applicable), int(c.published || c.incumbents || c.fixings),
                   state.seconds - state.reported);
   state.reported = state.seconds;
   SCIPinfoMessage(
       scip, nullptr,
       "[dual-gap-budgets] lp_attempts=%llu lp_certified=%llu lp_fallback=%llu lp_selected=%llu "
       "root=%d deferred=%d discovery_node=%lld submission_node=%lld fixing_node=%lld cached_bound=%.17g\n",
       (unsigned long long)c.lpattempts, (unsigned long long)c.lpcertified,
       (unsigned long long)c.lpfallback, (unsigned long long)c.lpselected, int(state.root),
       int(state.deferred), c.discoverynode, c.submissionnode, c.fixingnode, state.external);
   SCIPinfoMessage(scip, nullptr,
                   "[dual-gap-budgets] completed=%llu published=%llu incumbents=%llu fixing_attempts=%llu "
                   "fixings=%llu ties=%d ambiguous=%llu values=%llu exact=%llu floating=%llu reason=%s\n",
                   (unsigned long long)c.completed, (unsigned long long)c.published,
                   (unsigned long long)c.incumbents, (unsigned long long)c.fixingattempts,
                   (unsigned long long)c.fixings, int(c.ties), (unsigned long long)c.ambiguous,
                   state.engine ? (unsigned long long)state.engine->w.values : 0,
                   state.engine ? (unsigned long long)state.engine->w.exact : 0,
                   state.engine ? (unsigned long long)state.engine->w.floating : 0,
                   state.engine ? state.engine->reason.c_str() : state.refusal.c_str());
   SCIPinfoMessage(
       scip, nullptr,
       "[dual-gap-budgets] submission_skipped=%u fixing_skipped=%u submission_reason=%s fixing_reason=%s\n",
       state.submissionSkipped, state.fixingSkipped, state.submissionRefusal.c_str(),
       state.fixingRefusal.c_str());
   SCIPinfoMessage(scip, nullptr,
                   "[dual-gap-budgets] publication_skipped=%u publication_reason=%s contract_failures=%u\n",
                   state.publicationSkipped, state.publicationRefusal.c_str(), state.contractFailures);
   SCIPinfoMessage(scip, nullptr,
                   "[dual-gap-budgets] plugins eventhdlrs=%d presolvers=%d propagators=%d heuristics=%d "
                   "separators=%d\n",
                   SCIPgetNEventhdlrs(scip), SCIPgetNPresols(scip), SCIPgetNProps(scip),
                   SCIPgetNHeurs(scip), SCIPgetNSepas(scip));
   return SCIP_OKAY;
}
/** The same continuation is used by the event and the native regression. */
static SCIP_RETCODE runDeferred(SCIP *scip, DualGapData &state) {
   if (!state.ready && !state.setupDeferred)
      return SCIP_OKAY;
   state.deferred = true;
   double start = now();
   try {
      if (!state.ready) {
         state.setupDeferred = false;
         state.engine->setup(dyadic(SCIPfeastol(scip)), dyadic(SCIPfeastol(scip)));
         state.ready = true;
      }
      state.engine->deferredbudget();
      state.engine->w.exactlimit -= 50000;
      state.engine->w.floatlimit -= 10000;
      state.engine->run();
      if (state.engine->haswinner && state.engine->counters.discoverynode < 0)
         state.engine->counters.discoverynode = SCIPgetNTotalNodes(scip);
      state.engine->w.exactlimit += 50000;
      state.engine->w.floatlimit += 10000;
      SCIP_CALL(publish(scip, state));
   } catch (const Refuse &e) {
      state.engine->reason = e.what();
   }
   state.seconds += now() - start;
   return SCIP_OKAY;
}
/** A later stored solution below the installed paid bound contradicts the
 *  allowances: report a contract failure and stop the solve. */
static SCIP_RETCODE audit(SCIP *scip, DualGapData &state, SCIP_SOL *sol) {
   if (!std::isfinite(state.external) || sol == nullptr)
      return SCIP_OKAY;
   double value = SCIPgetSolOrigObj(scip, sol);
   if (std::isfinite(value) && dyadic(value) >= dyadic(state.external))
      return SCIP_OKAY;
   ++state.contractFailures;
   SCIPwarningMessage(scip, "dual-gap-budgets: later solution %.17g below installed bound %.17g; contract failure\n",
                      value, state.external);
   SCIPinfoMessage(scip, nullptr, "[dual-gap-budgets] contract_failures=%u later_solution=1\n",
                   state.contractFailures);
   state.external = -INFINITY;
   return SCIP_INVALIDDATA;
}
static SCIP_DECL_EVENTEXEC(execDualgap) {
   if (scip->set->dualgap_enabled && (SCIPeventGetType(event) & SCIP_EVENTTYPE_SOLFOUND)) {
      auto &state = *data(scip);
      return audit(scip, state, SCIPeventGetSol(event));
   }
   if (!scip->set->dualgap_enabled || SCIPinProbing(scip) || SCIPinDive(scip) || SCIPinRepropagation(scip) ||
       SCIPgetNActivePricers(scip) || SCIPgetNActiveBenders(scip))
      return SCIP_OKAY;
   auto &state = *data(scip);
   if (!state.engine || !state.root || (!state.ready && !state.setupDeferred) ||
       !acceptanceUnchanged(scip, state))
      return SCIP_OKAY;
   if (!state.deferred && !state.engine->finished && SCIPgetNTotalNodes(scip) >= 4096) {
      SCIP_CALL(runDeferred(scip, state));
   } else if (std::isfinite(state.external) && state.scale == SCIPgetTransObjscale(scip) &&
              state.offset == SCIPgetTransObjoffset(scip) && state.external > SCIPgetLocalDualbound(scip)) {
      double start = now();
      try {
         state.engine->w.fp(8);
      } catch (const Refuse &) {
         return SCIP_OKAY;
      }
      if (!publishable(scip, state, state.external)) {
         state.external = -INFINITY;
         state.seconds += now() - start;
         return SCIP_OKAY;
      }
      SCIP_CALL(SCIPupdateLocalDualbound(scip, state.external));
      ++state.engine->counters.published;
      state.seconds += now() - start;
   }
   return SCIP_OKAY;
}
SCIP_RETCODE SCIPdualGapRoot(SCIP *scip, SCIP_Bool *changed) {
   *changed = FALSE;
   if (SCIPinProbing(scip) || SCIPinDive(scip) || SCIPinRepropagation(scip) ||
       SCIPgetNActivePricers(scip) || SCIPgetNActiveBenders(scip))
      return SCIP_OKAY;
   auto &state = *data(scip);
   if (state.root || !state.engine || SCIPisStopped(scip))
      return SCIP_OKAY;
   state.root = true;
   auto oldfixings = state.engine->counters.fixings;
   double start = now();
   try {
      state.engine->w.stopped = [scip]() { return bool(SCIPisStopped(scip)); };
      if (state.ready && state.feastol != SCIPfeastol(scip)) {
         state.ready = false;
         throw Refuse("changed acceptance contract");
      }
      state.feastol = SCIPfeastol(scip);
      // Reserve dense cubic work for a solver that has spent 4096 nodes.
      // This is a scheduling limit; the structural scan keeps the full gate.
      size_t dimension = state.variables.size();
      if (!state.ready && dimension * dimension * dimension > 4096) {
         state.setupDeferred = true;
         state.engine->reason = "dense setup deferred";
         state.seconds += now() - start;
         return SCIP_OKAY;
      }
      if (!state.ready)
         state.engine->setup(dyadic(SCIPfeastol(scip)), dyadic(SCIPfeastol(scip)));
      state.feastol = SCIPfeastol(scip);
      state.ready = true;
      state.engine->rootbudget();
      state.engine->w.exactlimit = state.engine->w.exact + 250000;
      state.engine->w.floatlimit = state.engine->w.floating + 500000;
      state.engine->w.valuelimit = 1024;
      tryLP(scip, state);
      state.engine->w.exactlimit -= 50000;
      state.engine->w.floatlimit -= 10000;
      state.engine->run();
      if (state.engine->haswinner && state.engine->counters.discoverynode < 0)
         state.engine->counters.discoverynode = SCIPgetNTotalNodes(scip);
      state.engine->w.exactlimit += 50000;
      state.engine->w.floatlimit += 10000;
      SCIP_CALL(publish(scip, state));
   } catch (const Refuse &e) {
      state.engine->reason = e.what();
   }
   *changed = state.engine->counters.fixings > oldfixings;
   state.seconds += now() - start;
   return SCIP_OKAY;
}
SCIP_RETCODE SCIPdualGapScan(SCIP *scip, SCIP_Bool *applicable) {
   *applicable = FALSE;
   auto state = data(scip);
   if (!state || !state->engine || SCIPgetStage(scip) != SCIP_STAGE_TRANSFORMED)
      return SCIP_OKAY;
   double start = now();
   try {
      state->engine->setup(dyadic(SCIPfeastol(scip)), dyadic(SCIPfeastol(scip)));
      state->ready = true;
      state->feastol = SCIPfeastol(scip);
      *applicable = TRUE;
   } catch (const Refuse &ex) {
      state->engine->reason = ex.what();
   }
   state->seconds += now() - start;
   SCIPinfoMessage(scip, nullptr, "[dualgap-gate] reason=%s exact=%llu", state->engine->reason.c_str(),
                   (unsigned long long)state->engine->w.exact);
   for (auto &stage : state->engine->stages)
      SCIPinfoMessage(scip, nullptr, " %s=%llu", stage.first.c_str(), (unsigned long long)stage.second);
   SCIPinfoMessage(scip, nullptr, "\n");
   return SCIP_OKAY;
}
SCIP_RETCODE SCIPincludeEventhdlrDualgap(SCIP *scip) {
   auto state = new DualGapData;
   SCIP_EVENTHDLR *handler = nullptr;
   SCIP_CALL(SCIPincludeEventhdlrBasic(scip, &handler, "dualgap",
                                       "certified original integer-quadratic gap budgets", execDualgap,
                                       reinterpret_cast<SCIP_EVENTHDLRDATA *>(state)));
   SCIP_CALL(SCIPsetEventhdlrFree(scip, handler, freeDualgap));
   SCIP_CALL(SCIPsetEventhdlrInit(scip, handler, initDualgap));
   SCIP_CALL(SCIPsetEventhdlrExit(scip, handler, exitDualgap));
   SCIP_CALL(SCIPsetEventhdlrExitsol(scip, handler, statsDualgap));
   SCIP_CALL(SCIPaddBoolParam(scip, "constraints/dualgap/enabled",
                              "certify bounded original integer-quadratic regions",
                              &scip->set->dualgap_enabled, FALSE, FALSE, nullptr, nullptr));
   return SCIP_OKAY;
}
