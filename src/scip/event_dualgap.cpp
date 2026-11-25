/** Certified integer-quadratic search over an immutable copy of original rows.
 *  The event handler owns scheduling and optional native consumers; the header
 *  owns the mathematical proof and charges every arithmetic operation. */
#include "scip/event_dualgap.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/dual_gap_certificate.hpp"
#include "scip/optimum_publication.h"
#include "scip/paid_bound_publication.h"
#include "scip/pub_event.h"
#include "scip/pub_expr.h"
#include "scip/pub_var.h"
#include "scip/scipdefplugins.h"
#include "scip/solution_adoption.h"
#include "scip/struct_event.h"
#include "scip/struct_relax.h"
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
   // Set by the node-focus handler for the focused node (number deferNode); the node solve consumes the
   // request and runs the deferred search (SCIPdualGapFocus).
   bool deferRequested = false;
   SCIP_Longint deferNode = -1;
   unsigned submissionSkipped = 0, fixingSkipped = 0;
   double seconds = 0, reported = 0, feastol = 0;
   std::string refusal, submissionRefusal, fixingRefusal, publicationRefusal;
   double external = -INFINITY, scale = 0, offset = 0;
   // Once a bound or fixing is in use, only originally accepted points are stored.
   bool adopting = false, installed = false, guardFailed = false, timing = false, stopped = false,
        failureReported = false;
   int armedRun = -1;
   unsigned checkerErrors = 0;
   // The largest bound ever installed, in both units, for the audit of later
   // solutions; it stays valid after a restart, so it is never reset.
   Q installedOriginal = 0;
   double installedInternal = -INFINITY;
   unsigned publicationSkipped = 0, contractFailures = 0, adoptionRefused = 0, enforcementRefused = 0,
            enforcementBranched = 0, enforcementStored = 0, enforcementEmpty = 0;
   // Exact completion (constraints/dualgap/completion): the exact optimum only, without the paid bound,
   // fixing or paid incumbent. Once closed, every later focused node is cut off at exactLower, the largest
   // binary64 at most the exact optimum, while the full guard holds for the kept witness.
   SCIP_Bool completion = FALSE;
   bool closed = false, reinstallStopped = false;
   Q exactMinimum = 0;
   double exactLower = -INFINITY;
   SCIP_SOL *exactWitness = nullptr; // compared with SCIP's best solution before it is read
   bool exactEqualWitness = false;   // the witness is an equal solution SCIP held, not the submitted one
   double exactWitnessValue = NAN;   // the witness objective at closure
   long long closedNode = -1;
   unsigned exactAttempts = 0, exactReinstalls = 0, exactStored = 0;
   std::string exactRefusal;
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
      // The original checks are the covered acceptance route; an unchecked
      // row would be a premise that no route enforces.
      if (!SCIPconsIsChecked(cons))
         throw Refuse("unchecked row");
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
/** Exactly one occurrence of the carrier in the stored expression graph, as a
 *  direct child of the root sum with coefficient -1. */
static bool directCarrier(SCIP_EXPR *root, SCIP_VAR *carrier) {
   if (std::strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(root)), "sum") != 0)
      return false;
   int direct = 0, total = 0;
   auto children = SCIPexprGetChildren(root);
   for (int j = 0; j < SCIPexprGetNChildren(root); ++j)
      if (!std::strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(children[j])), "var") &&
          SCIPgetVarExprVar(children[j]) == carrier && SCIPgetCoefsExprSum(root)[j] == -1)
         ++direct;
   std::vector<SCIP_EXPR *> stack{root};
   unsigned visits = 0;
   while (!stack.empty()) {
      SCIP_EXPR *e = stack.back();
      stack.pop_back();
      if (++visits > 65536)
         return false;
      if (!std::strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(e)), "var") && SCIPgetVarExprVar(e) == carrier)
         ++total;
      for (int j = 0; j < SCIPexprGetNChildren(e); ++j)
         stack.push_back(SCIPexprGetChildren(e)[j]);
   }
   return direct == 1 && total == 1;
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
         // The carrier must be a single direct child of the stored root sum with
         // coefficient -1, so the checked activity is monotone in it.
         if (linear || !directCarrier(SCIPgetExprNonlinear(cons), carrier))
            throw Refuse("carrier occurrence in the stored graph");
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
/** The original model's checks and the certificate's integrality radius:
 *  the acceptance route from which the allowances are derived. */
static bool acceptedOriginally(SCIP *scip, const DualGapData &state, SCIP_SOL *sol) {
   if (!state.engine || !acceptanceUnchanged(scip, state))
      return false;
   SCIP_Bool feasible = FALSE;
   if (SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE) != SCIP_OKAY) {
      // An error of the checker is not a refusal; enforcement must not prove from it.
      ++const_cast<DualGapData &>(state).checkerErrors;
      return false;
   }
   if (!feasible)
      return false;
   try {
      const Q &tau = state.engine->integralityRadius();
      for (auto var : state.variables) {
         double x = SCIPgetSolVal(scip, sol, var);
         if (!std::isfinite(x) || absq(Q(dyadic(x) - dyadic(std::round(x)))) > tau)
            return false;
      }
      return std::isfinite(SCIPgetSolVal(scip, sol, state.carrier));
   } catch (const Refuse &) {
      return false;
   }
}
/** Every point SCIP stores must pass the original checks once a bound or
 *  fixing is in use. Presolve may widen the presolved model's checks; this
 *  keeps every stored point inside the set the certificate covers. A stored
 *  point below an installed bound contradicts the allowances: it is kept, so
 *  the contradiction stays visible, reported, and the solve is interrupted.
 *  Runs synchronously inside storage, never inside an event dispatch. */
static void recordContractFailure(SCIP *scip, DualGapData &state) {
   ++state.contractFailures;
   SCIPinfoMessage(scip, nullptr, "[dual-gap-budgets] contract_failures=%u\n", state.contractFailures);
   SCIP_STAGE stage = SCIPgetStage(scip);
   if (stage >= SCIP_STAGE_INITPRESOLVE && stage <= SCIP_STAGE_SOLVING)
      (void)SCIPinterruptSolve(scip);
}
static void contractFailure(SCIP *scip, DualGapData &state, const char *what, double value) {
   SCIPwarningMessage(scip, "dual-gap-budgets: %s %.17g, installed bound %.17g; contract failure\n", what, value,
                      state.installedOriginal.convert_to<double>());
   recordContractFailure(scip, state);
}
/** A stored solution below the published exact optimum by more than the publication epsilon refutes the
 *  pruning on it, like a solution below an installed paid bound. */
static void exactContractFailure(SCIP *scip, DualGapData &state) {
   SCIP_SOL *best = SCIPgetBestSol(scip);
   SCIPwarningMessage(scip, "dual-gap-budgets: stored solution %.17g below the exact optimum %.17g; contract failure\n",
                      best ? SCIPgetSolOrigObj(scip, best) : NAN, state.exactMinimum.convert_to<double>());
   recordContractFailure(scip, state);
}
/** An originally accepted point below an installed paid bound refutes the
 *  certificate, whether or not storage keeps it: reported and the solve is
 *  stopped. Original units always; internal units only under the mapping in
 *  force when the bound was installed. */
static bool belowInstalled(SCIP *scip, const DualGapData &state, SCIP_SOL *sol) {
   if (!state.installed)
      return false;
   double original = SCIPgetSolOrigObj(scip, sol);
   if (!std::isfinite(original))
      return true;
   if (dyadic(original) < state.installedOriginal)
      return true;
   return SCIPgetTransObjscale(scip) == state.scale && SCIPgetTransObjoffset(scip) == state.offset &&
          SCIPgetSolTransObj(scip, sol) < state.installedInternal;
}
static SCIP_Bool adoption(SCIP *scip, SCIP_SOL *sol, void *ptr) {
   auto &state = *static_cast<DualGapData *>(ptr);
   // Once armed, the check stays in force for the whole solve, whatever the switch.
   if (!state.adopting)
      return TRUE;
   double start = state.timing ? 0 : now();
   SCIP_Bool keep = TRUE;
   if (!acceptanceUnchanged(scip, state)) {
      // The covered acceptance is no longer SCIP's: stop rather than filter.
      contractFailure(scip, state, "acceptance settings changed after installation; solution", SCIPgetSolOrigObj(scip, sol));
   } else if (!acceptedOriginally(scip, state, sol)) {
      ++state.adoptionRefused;
      keep = FALSE;
   } else {
      bool below = true;
      try {
         below = belowInstalled(scip, state, sol);
      } catch (const Refuse &) {
      }
      if (below)
         contractFailure(scip, state, "originally accepted solution", SCIPgetSolOrigObj(scip, sol));
   }
   if (!state.timing)
      state.seconds += now() - start;
   return keep;
}
/** Smallest binary64 carrier value at which a copy of sol with every other
 *  coordinate unchanged passes the original checks, or NaN if none up to
 *  high does. Acceptance is monotone in the carrier: it occurs only as a
 *  linear term of the epigraph's stored sum, rounding is monotone, and no
 *  other check reads it. Bisection over the ordered binary64 values. */
/** The solve deadline: the time limit, or a stop SCIP already recorded. */
static bool pastDeadline(SCIP *scip) {
   return SCIPisStopped(scip) ||
          (scip->set->istimelimitfinite && SCIPgetSolvingTime(scip) >= scip->set->limit_time);
}
static double smallestAcceptedCarrier(SCIP *scip, DualGapData &state, SCIP_SOL *sol, SCIP_VAR *carrier,
                                      double low, double high, bool &timeout) {
   timeout = false;
   SCIP_SOL *trial = nullptr;
   SCIP_CALL_ABORT(SCIPcreateSolCopy(scip, &trial, sol));
   // Each probe first checks the deadline, and so does the end of the search:
   // a deadline that passes during any probe leaves the result unproved.
   auto accepts = [&](double z) {
      if (timeout || pastDeadline(scip)) {
         timeout = true;
         return false;
      }
      SCIP_CALL_ABORT(SCIPsetSolVal(scip, trial, carrier, z));
      return acceptedOriginally(scip, state, trial);
   };
   double found = NAN;
   if (accepts(high)) {
      // Map finite binary64 values to unsigned integers in the same order, so
      // that bisection covers every value and distances cannot overflow.
      auto key = [](double v) {
         uint64_t k;
         std::memcpy(&k, &v, sizeof k);
         return (k >> 63) ? ~k : k | (uint64_t(1) << 63);
      };
      auto value = [](uint64_t k) {
         k = (k >> 63) ? k & ~(uint64_t(1) << 63) : ~k;
         double v;
         std::memcpy(&v, &k, sizeof v);
         return v;
      };
      uint64_t lo = key(low), hi = key(high); // accepts(value(hi)); value(lo) may or may not
      if (accepts(low))
         hi = lo;
      while (hi - lo > 1 && !timeout) {
         uint64_t mid = lo + (hi - lo) / 2;
         (accepts(value(mid)) ? hi : lo) = mid;
      }
      found = value(hi);
   }
   SCIP_CALL_ABORT(SCIPfreeSol(scip, &trial));
   if (pastDeadline(scip))
      timeout = true;
   return timeout ? NAN : found;
}
/** Enforcement of the adoption check. A node whose solution every constraint
 *  handler accepts would otherwise be closed as solved although storage
 *  refuses its solution, losing its other, originally accepted points.
 *  - An integer column is unfixed: unresolved, and SCIP branches.
 *  - Every integer column is fixed: the node's points share the integer tuple
 *    x and differ only in the carrier, and acceptance is monotone in it. If no
 *    carrier value is accepted, the node is cut off. Otherwise the smallest
 *    accepted value z* within the carrier's bounds is offered to storage, and
 *    the node is cut off: its accepted points are (x, z) with z >= z*.
 *  - Anything else ends the solve with an explicit error, keeping the node.
 *  A recorded contract failure or changed acceptance settings also end the
 *  solve with an error, at this point outside any event dispatch. */
static SCIP_RETCODE enforcement(SCIP *scip, SCIP_SOL *given, SCIP_RESULT *result, void *ptr) {
   auto &state = *static_cast<DualGapData *>(ptr);
   *result = SCIP_FEASIBLE;
   if (!state.adopting)
      return SCIP_OKAY;
   if (state.contractFailures > 0 || state.stopped) {
      SCIPerrorMessage("dual-gap-budgets: contract failure recorded; stopping the solve\n");
      state.stopped = true;
      return SCIP_INVALIDDATA;
   }
   state.timing = false;
   if (!acceptanceUnchanged(scip, state)) {
      contractFailure(scip, state, "acceptance settings changed after installation; node value",
                      SCIPgetLocalLowerbound(scip));
      state.stopped = true;
      return SCIP_INVALIDDATA;
   }
   double start = now();
   state.timing = true;
   // Solutions created here; freed on every path, including SCIP errors.
   std::vector<SCIP_SOL *> owned;
   SCIP_RETCODE code = [&]() -> SCIP_RETCODE {
      // The candidate storage will take, by the rule of the solve loop: a valid
      // relaxation solution that includes the LP and beats the LP value, else
      // the current LP or pseudo solution.
      std::vector<SCIP_SOL *> candidates;
      if (given != nullptr)
         candidates.push_back(given);
      else {
         SCIP_SOL *current = nullptr;
         const SCIP_RELAXATION *relaxation = scip->relaxation;
         if (relaxation->relaxsolvalid && relaxation->relaxsolincludeslp &&
             (!SCIPhasCurrentNodeLP(scip) || SCIPisGT(scip, relaxation->relaxsolobjval, SCIPgetLPObjval(scip))))
            SCIP_CALL(SCIPcreateRelaxSol(scip, &current, nullptr));
         else
            SCIP_CALL(SCIPcreateCurrentSol(scip, &current, nullptr));
         owned.push_back(current);
         candidates.push_back(current);
      }
      SCIP_SOL *rejected = nullptr;
      for (auto sol : candidates) {
         if (!acceptedOriginally(scip, state, sol)) {
            rejected = sol;
            break;
         }
         bool below = true;
         try {
            below = belowInstalled(scip, state, sol);
         } catch (const Refuse &) {
         }
         if (below) {
            contractFailure(scip, state, "originally accepted node solution", SCIPgetSolOrigObj(scip, sol));
            return SCIP_INVALIDDATA;
         }
      }
      if (rejected == nullptr)
         return SCIP_OKAY;
      ++state.enforcementRefused;
      *result = SCIP_INFEASIBLE;
      if (SCIPgetNPseudoBranchCands(scip) > 0) {
         ++state.enforcementBranched;
         return SCIP_OKAY;
      }
      SCIP_VAR *carrier = nullptr;
      bool integral = true;
      std::vector<long long> x;
      for (auto var : state.variables) {
         double v = SCIPgetSolVal(scip, rejected, var);
         integral &= std::isfinite(v) && v == std::round(v) && std::abs(v) < std::ldexp(1., 52);
         x.push_back(integral ? (long long)v : 0);
      }
      bool mapped = SCIPgetTransformedVar(scip, state.carrier, &carrier) == SCIP_OKAY && carrier &&
                    (SCIPvarGetStatus(carrier) == SCIP_VARSTATUS_COLUMN ||
                     SCIPvarGetStatus(carrier) == SCIP_VARSTATUS_LOOSE);
      double high = NAN;
      if (integral && mapped) {
         try {
            Work w; // own counted work: the search budget may be spent
            w.stopped = [scip]() { return pastDeadline(scip); };
            Arithmetic iv{w};
            double f = iv.enc(state.engine->s.objective.evaluate(x, w)).hi;
            // Above f(x) by more than the certified graph error of the
            // objective on the certified box plus the tolerance, so the
            // epigraph accepts there and a refusal comes from a row, a bound
            // or integrality, none of which reads the carrier.
            double margin = iv.enc(w.op('+', state.engine->objectiveerror, Q(1) + absq(Q(f)))).hi;
            high = iv.add({f, f}, {margin, margin}).hi;
         } catch (const Refuse &) {
            high = NAN;
         }
      }
      double low = SCIPgetSolVal(scip, rejected, carrier ? carrier : state.carrier);
      // A rejected carrier above the probe: the failure is not the epigraph's.
      if (std::isfinite(low) && low > high)
         high = low;
      if (!std::isfinite(high) || !std::isfinite(low) || SCIPisInfinity(scip, high) ||
          SCIPisInfinity(scip, -low)) {
         SCIPerrorMessage(pastDeadline(scip) ? "dual-gap-budgets: the solve deadline passed while resolving a fixed node\n"
                                             : "dual-gap-budgets: a refused node solution with all integers fixed cannot be resolved\n");
         return SCIP_INVALIDDATA;
      }
      unsigned errors = state.checkerErrors;
      bool timeout = false;
      double z = smallestAcceptedCarrier(scip, state, rejected, carrier, low, high, timeout);
      if (timeout) {
         // The node is not closed on an unfinished search.
         SCIPerrorMessage("dual-gap-budgets: the solve deadline passed while resolving a fixed node\n");
         return SCIP_INVALIDDATA;
      }
      if (state.checkerErrors != errors) {
         SCIPerrorMessage("dual-gap-budgets: the original check failed while resolving a fixed node\n");
         return SCIP_INVALIDDATA;
      }
      // No accepted carrier, or none within the node's carrier bounds: the node
      // holds no storable accepted point. Otherwise offer z*.
      if (!std::isfinite(z) || z > SCIPvarGetUbLocal(carrier)) {
         ++state.enforcementEmpty;
         *result = SCIP_CUTOFF;
         return SCIP_OKAY;
      }
      // The node's accepted points are (x, z') with z' >= z: once a point of
      // this objective or better is stored, bounding prunes the node.
      double kept = std::max(z, SCIPvarGetLbLocal(carrier));
      SCIP_SOL *repaired = nullptr;
      SCIP_CALL(SCIPcreateSolCopy(scip, &repaired, rejected));
      owned.push_back(repaired);
      SCIP_CALL(SCIPsetSolVal(scip, repaired, carrier, kept));
      SCIP_Bool stored = FALSE;
      SCIP_CALL(SCIPtrySol(scip, repaired, FALSE, FALSE, TRUE, TRUE, TRUE, &stored));
      // Internal and original units agree under the objective identity.
      if (!stored && SCIPgetCutoffbound(scip) > kept) {
         SCIPerrorMessage("dual-gap-budgets: the accepted point of a fixed tuple was not stored\n");
         return SCIP_INVALIDDATA;
      }
      ++state.enforcementStored;
      *result = SCIP_CUTOFF;
      return SCIP_OKAY;
   }();
   for (auto sol : owned) {
      SCIP_RETCODE freed = SCIPfreeSol(scip, &sol);
      if (code == SCIP_OKAY)
         code = freed;
   }
   state.timing = false;
   state.seconds += now() - start;
   if (code != SCIP_OKAY)
      state.stopped = true;
   return code;
}
/** Called at the end of every solve loop: a recorded contract failure, or
 *  acceptance settings changed after arming, refuse a conclusive status. */
static SCIP_RETCODE finalCheck(SCIP *scip, void *ptr) {
   auto &state = *static_cast<DualGapData *>(ptr);
   if (state.adopting && state.contractFailures == 0 && !acceptanceUnchanged(scip, state))
      contractFailure(scip, state, "acceptance settings changed after installation; primal bound",
                      SCIPgetPrimalbound(scip));
   // A solution stored after the last focused node, or after reinstallation stopped, against the exact optimum.
   if (state.closed && state.contractFailures == 0 && !scip_optimum::incumbentsCompatible(scip, state.exactMinimum))
      exactContractFailure(scip, state);
   if (state.contractFailures > 0 || state.stopped) {
      if (!state.failureReported)
         SCIPerrorMessage("dual-gap-budgets: %u contract failure(s) or an unresolved node; the solve has no valid "
                          "result\n",
                          state.contractFailures);
      state.failureReported = true;
      return SCIP_INVALIDDATA;
   }
   return SCIP_OKAY;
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
/** The internal objective must be the carrier alone with unit coefficient,
 *  unit scale and zero offsets, so that internal and original prices agree. */
static bool objectiveIdentity(SCIP *scip, DualGapData &state) {
   SCIP_VAR *carrier = nullptr;
   if (SCIPgetTransformedVar(scip, state.carrier, &carrier) != SCIP_OKAY || !carrier ||
       (SCIPvarGetStatus(carrier) != SCIP_VARSTATUS_COLUMN && SCIPvarGetStatus(carrier) != SCIP_VARSTATUS_LOOSE) ||
       SCIPvarGetObj(carrier) != 1 || SCIPgetTransObjscale(scip) != 1 || SCIPgetTransObjoffset(scip) != 0 ||
       SCIPgetOrigObjoffset(scip) != 0)
      return false;
   for (int j = 0; j < SCIPgetNVars(scip); ++j)
      if (SCIPgetVars(scip)[j] != carrier && SCIPvarGetObj(SCIPgetVars(scip)[j]) != 0)
         return false;
   return true;
}
/** Stored solutions against an exact original-unit bound: an originally
 *  accepted one below it refutes the certificate (contract failure, blocks
 *  every reduction); one not originally accepted is uncovered and refuses
 *  only the publication. Before the check is armed every stored solution is
 *  verified; afterwards storage admits only originally accepted ones. */
static bool storedCompatible(SCIP *scip, DualGapData &state, const Q &original, double internal, bool &uncovered) {
   uncovered = false;
   for (int k = 0; k < SCIPgetNSols(scip); ++k) {
      SCIP_SOL *sol = SCIPgetSols(scip)[k];
      double value = SCIPgetSolOrigObj(scip, sol);
      bool below = !std::isfinite(value) || dyadic(value) < original ||
                   (std::isfinite(internal) && SCIPgetSolTransObj(scip, sol) < internal);
      bool covered = (state.adopting && SCIPgetNRuns(scip) == state.armedRun) || acceptedOriginally(scip, state, sol);
      if (below && covered) {
         // The certificate is refuted: it blocks every reduction. Below an
         // installed bound this is a contract failure; otherwise nothing that
         // was used is contradicted, and the increase is only refused.
         state.guardFailed = true;
         // A fixing in use rests on this certificate; an installed bound on its own value.
         if ((state.adopting && !state.installed) ||
             (state.installed && (!std::isfinite(value) || dyadic(value) < state.installedOriginal)))
            contractFailure(scip, state, "stored solution below the certified bound:", value);
         else
            SCIPwarningMessage(scip, "dual-gap-budgets: stored solution %.17g below the certificate; refused\n",
                               value);
         return false;
      }
      uncovered |= below || !covered;
   }
   if (!uncovered && state.adopting)
      state.armedRun = SCIPgetNRuns(scip);
   return true;
}
/** Before an installation: the objective identity, then the stored solutions
 *  compared exactly with the value SCIP will install. */
static bool publishable(SCIP *scip, DualGapData &state, double external, double &internal) {
   if (!std::isfinite(external))
      return false;
   if (!objectiveIdentity(scip, state)) {
      state.publicationRefusal = "transformed objective";
      ++state.publicationSkipped;
      return false;
   }
   // SCIP installs its own nearest-rounded conversion of the external value.
   internal = SCIPtransformObj(scip, external);
   if (!std::isfinite(internal) || SCIPisInfinity(scip, std::abs(internal))) {
      state.publicationRefusal = "transformed objective";
      ++state.publicationSkipped;
      return false;
   }
   bool uncovered = false;
   if (!storedCompatible(scip, state, dyadic(external), internal, uncovered)) {
      state.publicationRefusal = "stored solution below the bound";
      ++state.publicationSkipped;
      return false;
   }
   if (uncovered) {
      state.publicationRefusal = "stored solution not originally accepted";
      ++state.publicationSkipped;
      return false;
   }
   return true;
}
static void recordInstallation(SCIP *scip, DualGapData &state, double external, double internal) {
   Q original = dyadic(external);
   if (!state.installed || original > state.installedOriginal)
      state.installedOriginal = original;
   state.installedInternal = std::max(state.installedInternal, internal);
   if (!state.adopting)
      state.armedRun = SCIPgetNRuns(scip);
   state.installed = state.adopting = true;
   state.scale = SCIPgetTransObjscale(scip);
   state.offset = SCIPgetTransObjoffset(scip);
}
/** Largest binary64 number at most an exact value. */
static double lowerDouble(const Q &value) {
   double lower = value.convert_to<double>();
   if (std::isfinite(lower) && dyadic(lower) > value)
      lower = std::nextafter(lower, -INFINITY);
   return lower;
}
/** The exact optimum stays publishable under the conditions of its first publication: unchanged acceptance,
 *  weak dual reductions, the objective identity, and the shared guard for the kept witness. */
static bool exactPublishable(SCIP *scip, DualGapData &state) {
   return acceptanceUnchanged(scip, state) && SCIPallowWeakDualReds(scip) && objectiveIdentity(scip, state) &&
          scip_optimum::publicationAllowed(scip, state.exactMinimum, state.exactWitness, TRUE);
}
/** Whether the feature changed the solve: a published bound, a paid incumbent or fixing, a stored exact
 *  witness, or a closure. */
static bool acted(const DualGapData &state) {
   if (state.closed || state.exactStored > 0)
      return true;
   if (!state.engine)
      return false;
   const auto &c = state.engine->counters;
   return c.published || c.incumbents || c.fixings;
}
/** Exact completion. A finished search whose smallest surviving value V lies at or below its final cutoff
 *  and belongs to an exactly feasible leaf proves that leaf optimal for the stored model, with optimum
 *  m = V (Theorem dual-gap-budgets:publication). m is published without allowance under the exact-optimum
 *  exception: a stored witness with the winner's integer values and an exactly feasible carrier, checked by
 *  SCIP's check of the original model and by the shared guard (optimum_publication.h) in both objective
 *  units, after which the focused node is cut off. The objective identity makes m its own transformed
 *  value. A refusal before the witness is stored leaves the solve as it was; a refusal after it leaves the
 *  stored witness, which is counted in exactStored. */
static SCIP_RETCODE completeExactly(SCIP *scip, DualGapData &state) {
   Engine &e = *state.engine;
   if (state.closed || !e.finished || !e.haswinner)
      return SCIP_OKAY;
   ++state.exactAttempts;
   // The proved bound min(T, V) of the stored model equals the winner's exact value only if V <= T.
   if (e.winnervalue != e.exactbound) {
      state.exactRefusal = "winner above the final cutoff";
      return SCIP_OKAY;
   }
   // Closing removes the points SCIP accepts within its tolerances below the optimum.
   if (!SCIPallowWeakDualReds(scip)) {
      state.exactRefusal = "dual reductions off";
      return SCIP_OKAY;
   }
   const Q m = e.winnervalue;
   if (!objectiveIdentity(scip, state)) {
      state.exactRefusal = "transformed objective";
      return SCIP_OKAY;
   }
   if (!scip_optimum::incumbentsCompatible(scip, m)) {
      state.exactRefusal = "stored solution below the optimum";
      return SCIP_OKAY;
   }
   // The carrier receives the smallest binary64 number at least m, so the epigraph holds exactly.
   double carrier = m.convert_to<double>();
   if (!std::isfinite(carrier) || SCIPisInfinity(scip, std::abs(carrier))) {
      state.exactRefusal = "optimum range";
      return SCIP_OKAY;
   }
   if (dyadic(carrier) < m)
      carrier = std::nextafter(carrier, INFINITY);
   // Refusals that storage would make certain are made before storing.
   if (SCIPisStopped(scip)) {
      state.exactRefusal = "solve stopped";
      return SCIP_OKAY;
   }
   if (dyadic(carrier) - m > scip_optimum::publicationEpsilon(scip)) {
      state.exactRefusal = "optimum guard";
      return SCIP_OKAY;
   }
   SCIP_SOL *sol = nullptr;
   SCIP_CALL(SCIPcreateOrigSol(scip, &sol, nullptr));
   for (size_t j = 0; j < state.variables.size(); ++j)
      SCIP_CALL(SCIPsetSolVal(scip, sol, state.variables[j], double(e.winner[j])));
   SCIP_CALL(SCIPsetSolVal(scip, sol, state.carrier, carrier));
   SCIP_Bool feasible = FALSE, stored = FALSE;
   SCIP_CALL(SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE));
   if (!feasible) {
      SCIP_CALL(SCIPfreeSol(scip, &sol));
      state.exactRefusal = "witness check";
      return SCIP_OKAY;
   }
   // SCIPtrySolFree() keeps this object if it stores it, and stores nothing if SCIP holds a solution it
   // considers equal.
   SCIP_SOL *witness = sol;
   SCIP_CALL(SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
   const bool submitted = stored;
   if (stored)
      ++state.exactStored;
   else {
      // An equal stored solution is a witness only with exactly the winner's integer values and a carrier
      // at least m, which is then exactly feasible, and if it passes the original check itself.
      witness = SCIPgetBestSol(scip);
      bool same = witness != nullptr;
      for (size_t j = 0; same && j < state.variables.size(); ++j)
         same = SCIPgetSolVal(scip, witness, state.variables[j]) == double(e.winner[j]);
      if (same) {
         double value = SCIPgetSolVal(scip, witness, state.carrier);
         same = std::isfinite(value) && dyadic(value) >= m;
      }
      if (same)
         SCIP_CALL(SCIPcheckSolOrig(scip, witness, &feasible, FALSE, TRUE));
      stored = same && feasible;
   }
   if (!stored) {
      state.exactRefusal = "witness not stored";
      return SCIP_OKAY;
   }
   if (SCIPisStopped(scip) || !scip_optimum::publicationAllowed(scip, m, witness, stored)) {
      state.exactRefusal = SCIPisStopped(scip) ? "solve stopped" : "optimum guard";
      return SCIP_OKAY;
   }
   state.closed = true;
   state.exactMinimum = m;
   state.exactWitness = witness;
   state.exactEqualWitness = !submitted;
   state.exactWitnessValue = SCIPgetSolTransObj(scip, witness);
   state.exactLower = lowerDouble(m);
   state.closedNode = SCIPgetNTotalNodes(scip);
   state.exactRefusal.clear();
   SCIP_CALL(SCIPupdateLocalLowerbound(scip, state.exactLower));
   return SCIP_OKAY;
}
/** Publication after a search: the exact optimum if completion is on, then, if paid is set and the
 *  optimum was not published, the paid bound, the winner and the fixing. */
static SCIP_RETCODE publish(SCIP *scip, DualGapData &state, bool paid) {
   if (!acceptanceUnchanged(scip, state))
      return SCIP_OKAY;
   if (SCIPinProbing(scip) || SCIPinDive(scip) || SCIPinRepropagation(scip) ||
       SCIPgetNActivePricers(scip) || SCIPgetNActiveBenders(scip))
      return SCIP_OKAY;
   if (state.completion)
      SCIP_CALL(completeExactly(scip, state));
   if (state.closed || !paid)
      return SCIP_OKAY;
   Engine &e = *state.engine;
   Arithmetic iv{e.w};
   if (e.hasbound) {
      // Enclose SCIP's actual nearest-rounded original-to-internal conversion.
      Q os = dyadic(SCIPgetOrigObjoffset(scip)), ts = dyadic(SCIPgetTransObjscale(scip)),
        to = dyadic(SCIPgetTransObjoffset(scip));
      double external = publicationValue(e, os, ts, to);
      state.external = -INFINITY;
      double internal = -INFINITY;
      if (publishable(scip, state, external, internal)) {
         state.external = external;
         state.scale = SCIPgetTransObjscale(scip);
         state.offset = SCIPgetTransObjoffset(scip);
         if (external > SCIPgetLocalDualbound(scip)) {
            recordInstallation(scip, state, external, internal);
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
       dyadic(SCIPgetPrimalbound(scip)) > e.finalcutoff() || state.guardFailed) {
      ++state.fixingSkipped;
      state.fixingRefusal = !stored                        ? "submission not stored"
                            : !exactlive                   ? "live exact check"
                            : e.counters.ties              ? "multiple retained tuples"
                            : !SCIPallowWeakDualReds(scip) ? "weak dual reductions off"
                            : state.guardFailed            ? "stored solution below the bound"
                                                           : "incumbent above cutoff";
      return SCIP_OKAY;
   }
   // The fixing pays the same premises as a bound: the objective identity, and
   // no stored solution below the certificate or outside the covered route.
   bool uncovered = false;
   if (!objectiveIdentity(scip, state) || !storedCompatible(scip, state, e.bound, -INFINITY, uncovered) ||
       uncovered) {
      ++state.fixingSkipped;
      state.fixingRefusal = "objective or stored-solution premise";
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
   // From here on only originally accepted points may be stored.
   if (!state.adopting)
      state.armedRun = SCIPgetNRuns(scip);
   state.adopting = true;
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
   SCIPremoveAdoptionCheck(scip, adoption, SCIPeventhdlrGetData(eventhdlr));
   delete reinterpret_cast<DualGapData *>(SCIPeventhdlrGetData(eventhdlr));
   SCIPeventhdlrSetData(eventhdlr, nullptr);
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT(initDualgap) {
   auto &state = *data(scip);
   SCIPremoveAdoptionCheck(scip, adoption, &state);
   state = DualGapData{};
   if (!scip->set->dualgap_enabled)
      return SCIP_OKAY;
   SCIP_CALL(SCIPgetBoolParam(scip, "constraints/dualgap/completion", &state.completion));
   double start = now();
   try {
      capture(scip, state);
      // Its own enforcement and final hook; the check audits every candidate (solution_adoption.h).
      if (!SCIPaddAdoptionHooks(scip, adoption, enforcement, finalCheck, &state)) {
         state.engine.reset(); // inert without its guards
         throw Refuse("adoption registry");
      }
      SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, nullptr));
      state.caught = true;
   } catch (const Refuse &e) {
      state.refusal = e.what();
   }
   state.seconds += now() - start;
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(exitDualgap) {
   auto &state = *data(scip);
   SCIPremoveAdoptionCheck(scip, adoption, &state);
   if (state.caught) {
      SCIP_CALL(SCIPdropEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, -1));
      state.caught = false;
   }
   return SCIP_OKAY;
}
/** Why an applicable exact completion did not close: the attempt's refusal, or the unfinished search. */
static std::string refusalReason(const DualGapData &state) {
   if (state.exactAttempts > 0)
      return state.exactRefusal;
   const Engine &e = *state.engine;
   if (e.finished && !e.haswinner)
      return "no exactly feasible point";
   return "search unfinished: " + (e.reason.empty() ? std::string("not run") : e.reason);
}
static SCIP_DECL_EVENTEXITSOL(statsDualgap) {
   if (!scip->set->dualgap_enabled)
      return SCIP_OKAY;
   auto &state = *data(scip);
   Counters empty;
   auto &c = state.engine ? state.engine->counters : empty;
   SCIPinfoMessage(scip, nullptr, "[feature] name=dual-gap-budgets applicable=%d acted=%d seconds=%.9f\n",
                   int(c.applicable), int(acted(state)), state.seconds - state.reported);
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
                   "[dual-gap-budgets] publication_skipped=%u publication_reason=%s contract_failures=%u "
                   "adoption_refused=%u enforcement_refused=%u enforcement_branched=%u enforcement_stored=%u "
                   "enforcement_empty=%u\n",
                   state.publicationSkipped, state.publicationRefusal.c_str(), state.contractFailures,
                   state.adoptionRefused, state.enforcementRefused, state.enforcementBranched,
                   state.enforcementStored, state.enforcementEmpty);
   SCIPinfoMessage(scip, nullptr,
                   "[dual-gap-budgets] completion=%d exact_attempts=%u exact_stored=%u exact_closed=%d "
                   "exact_node=%lld exact_reinstalls=%u exact_lower=%.17g exact_witness=%s exact_witness_value=%.17g "
                   "exact_reason=%s\n",
                   int(state.completion), state.exactAttempts, state.exactStored, int(state.closed),
                   state.closedNode, state.exactReinstalls, state.exactLower,
                   !state.closed ? "none" : state.exactEqualWitness ? "equal" : "submitted", state.exactWitnessValue,
                   state.exactRefusal.c_str());
   // One refusal line for the run record, only at the final run end: a restart may still close the optimum.
   if (state.completion && c.applicable && !state.closed && !SCIPisInRestart(scip))
      SCIPinfoMessage(scip, nullptr, "[dual-gap-budgets] refused: %s\n", refusalReason(state).c_str());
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
      SCIP_CALL(publish(scip, state, !state.completion));
   } catch (const Refuse &e) {
      state.engine->reason = e.what();
   }
   state.seconds += now() - start;
   return SCIP_OKAY;
}
/** The switch and the solve state under which the node-focus handler acts. */
static bool focusAllowed(SCIP *scip) {
   return scip->set->dualgap_enabled && !SCIPinProbing(scip) && !SCIPinDive(scip) &&
          !SCIPinRepropagation(scip) && !SCIPgetNActivePricers(scip) && !SCIPgetNActiveBenders(scip);
}
/** The premises of the deferred search, other than the node count. */
static bool deferrable(SCIP *scip, const DualGapData &state) {
   return state.engine && state.root && (state.ready || state.setupDeferred) && acceptanceUnchanged(scip, state) &&
          !state.deferred && !state.engine->finished;
}
static SCIP_DECL_EVENTEXEC(execDualgap) {
   if (!focusAllowed(scip))
      return SCIP_OKAY;
   auto &state = *data(scip);
   if (state.adopting && state.contractFailures == 0 && !acceptanceUnchanged(scip, state)) {
      contractFailure(scip, state, "acceptance settings changed after installation; node bound",
                      SCIPgetLocalLowerbound(scip));
      return SCIP_OKAY;
   }
   if (!state.engine || !state.root || (!state.ready && !state.setupDeferred) ||
       !acceptanceUnchanged(scip, state) || state.closed)
      return SCIP_OKAY;
   if (deferrable(scip, state) && SCIPgetNTotalNodes(scip) >= 4096) {
      // The deferred search may store a solution. Storing here would dispatch a solution event inside
      // this node-focus dispatch on the same global event filter, which SCIP does not allow. The node
      // solve calls SCIPdualGapFocus after all node-focus handlers and before native work on this node.
      state.deferRequested = true;
      state.deferNode = SCIPnodeGetNumber(SCIPeventGetNode(event));
   } else if (std::isfinite(state.external) && state.scale == SCIPgetTransObjscale(scip) &&
              state.offset == SCIPgetTransObjoffset(scip) && state.external > SCIPgetLocalDualbound(scip)) {
      double start = now();
      try {
         state.engine->w.fp(8);
      } catch (const Refuse &) {
         return SCIP_OKAY;
      }
      double internal = -INFINITY;
      if (!publishable(scip, state, state.external, internal)) {
         state.external = -INFINITY;
         state.seconds += now() - start;
         return SCIP_OKAY;
      }
      recordInstallation(scip, state, state.external, internal);
      SCIP_CALL(SCIPupdateLocalDualbound(scip, state.external));
      ++state.engine->counters.published;
      state.seconds += now() - start;
   }
   return SCIP_OKAY;
}
SCIP_RETCODE SCIPdualGapFocus(SCIP *scip) {
   auto *state = data(scip);
   if (state == nullptr)
      return SCIP_OKAY;
   // After exact completion every focused node lies at or above the optimum: cut it off here, outside any
   // event dispatch, while the guard still holds. The node solve then cuts the node by bounding.
   if (state->closed && !state->reinstallStopped && focusAllowed(scip) && SCIPgetFocusNode(scip) != nullptr) {
      double start = now();
      if (exactPublishable(scip, *state)) {
         SCIP_CALL(SCIPupdateLocalLowerbound(scip, state->exactLower));
         ++state->exactReinstalls;
      } else {
         state->reinstallStopped = true;
         state->exactRefusal = "guard failed after closure";
         // Nodes were pruned on the optimum: a stored solution below it refutes that pruning.
         if (!scip_optimum::incumbentsCompatible(scip, state->exactMinimum))
            exactContractFailure(scip, *state);
         else
            SCIPwarningMessage(scip, "dual-gap-budgets: the exact optimum no longer passes the guard; not reinstalled\n");
      }
      state->seconds += now() - start;
   }
   if (!state->deferRequested)
      return SCIP_OKAY;
   // Consume the request whatever happens next: it belongs to the node whose focus event made it. A later
   // node-focus handler may have switched the feature off or changed the acceptance settings, so the
   // premises are read again; a refused request leaves the deferred search unspent.
   state->deferRequested = false;
   SCIP_NODE *node = SCIPgetFocusNode(scip);
   if (node == nullptr || SCIPnodeGetNumber(node) != state->deferNode || !focusAllowed(scip) ||
       !deferrable(scip, *state))
      return SCIP_OKAY;
   return runDeferred(scip, *state);
}
/** The root call, after the root LP loop and its heuristics, so that the search does not delay SCIP's first
 *  incumbent. Under exact completion a heuristic may by then hold the optimal tuple: SCIP keeps that solution
 *  instead of the witness, and completeExactly() accepts it as witness only if its carrier is at least the
 *  exact optimum, and refuses otherwise. */
static SCIP_RETCODE rootSearch(SCIP *scip, DualGapData &state, SCIP_Bool *changed) {
   *changed = FALSE;
   if (SCIPinProbing(scip) || SCIPinDive(scip) || SCIPinRepropagation(scip) ||
       SCIPgetNActivePricers(scip) || SCIPgetNActiveBenders(scip))
      return SCIP_OKAY;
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
      // Exact completion performs the dense setup at the root and searches with the full root budget.
      size_t dimension = state.variables.size();
      bool dense = dimension * dimension * dimension > 4096;
      if (!state.ready && dense && !state.completion) {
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
      if (!state.completion) {
         state.engine->w.exactlimit = state.engine->w.exact + 250000;
         state.engine->w.floatlimit = state.engine->w.floating + 500000;
         state.engine->w.valuelimit = 1024;
      }
      tryLP(scip, state);
      state.engine->w.exactlimit -= 50000;
      state.engine->w.floatlimit -= 10000;
      state.engine->run();
      if (state.engine->haswinner && state.engine->counters.discoverynode < 0)
         state.engine->counters.discoverynode = SCIPgetNTotalNodes(scip);
      state.engine->w.exactlimit += 50000;
      state.engine->w.floatlimit += 10000;
      SCIP_CALL(publish(scip, state, !state.completion));
   } catch (const Refuse &e) {
      state.engine->reason = e.what();
   }
   *changed = state.engine->counters.fixings > oldfixings;
   state.seconds += now() - start;
   return SCIP_OKAY;
}
SCIP_RETCODE SCIPdualGapRoot(SCIP *scip, SCIP_Bool *changed) {
   *changed = FALSE;
   auto *state = data(scip);
   if (state == nullptr)
      return SCIP_OKAY;
   return rootSearch(scip, *state, changed);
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
SCIP_Bool SCIPdualGapIsBuiltin(SCIP_EVENTHDLR *eventhdlr) {
   return eventhdlr->eventexec == execDualgap;
}
SCIP_Bool SCIPdualGapActive(SCIP *scip) {
   auto *state = data(scip);
   return scip->set->dualgap_enabled && state != nullptr && state->caught;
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
   SCIP_CALL(SCIPaddBoolParam(scip, "constraints/dualgap/completion",
                              "publish the exact optimum where the search proves it, instead of the paid bound, "
                              "fixing and incumbent (read when the solve starts)",
                              nullptr, FALSE, FALSE, nullptr, nullptr));
   return SCIP_OKAY;
}
