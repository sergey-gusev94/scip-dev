#include "scip/presol_locationallocation.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "scip/floor_audit.hpp"
#include "scip/interrupt.h"
#include "scip/locationallocation_core.h"
#include "scip/pub_cons.h"
#include "scip/pub_expr.h"
#include "scip/pub_var.h"
#include <cstring>
using namespace locationallocation;
namespace
{
/* The floor is prepared in the init-presolve stage. There, with a stored solution, upstream SCIPisStopped()
 * calls SCIPgetGap(), which this stage does not allow (a stage error in debug builds). Outside the stages from
 * presolving to solved, only the interrupt flags and the time limit are read. */
bool
stopped (SCIP *scip)
{
   SCIP_STAGE stage = SCIPgetStage (scip);
   if (stage >= SCIP_STAGE_PRESOLVING && stage <= SCIP_STAGE_SOLVED)
      return SCIPisStopped (scip) != FALSE;
   double limit = SCIPinfinity (scip);
   return SCIPisSolveInterrupted (scip) || SCIPinterrupted ()
          || (SCIPgetRealParam (scip, "limits/time", &limit) == SCIP_OKAY && SCIPgetSolvingTime (scip) >= limit);
}
struct ExprValue
{
   Poly p;
   double magnitude = 0, error = 0;
};
struct Capture
{
   SCIP *scip;
   Work &work;
   std::map<SCIP_VAR *, int> index;
   std::vector<double> magnitudes;
   std::map<SCIP_EXPR *, ExprValue> memo;
   ExprValue
   expression (SCIP_EXPR *root)
   {
      std::vector<std::pair<SCIP_EXPR *, bool>> stack = { { root, false } };
      while (!stack.empty ())
         {
            auto item = stack.back ();
            stack.pop_back ();
            auto expr = item.first;
            if (memo.count (expr))
               continue;
            work.charge ();
            const char *name = SCIPexprhdlrGetName (SCIPexprGetHdlr (expr));
            ExprValue out;
            if (!std::strcmp (name, "var"))
               {
                  auto var = SCIPgetVarExprVar (expr);
                  need (index.count (var));
                  int j = index[var];
                  out.p[Mon{ j }] = 1;
                  out.magnitude = magnitudes[j];
                  memo[expr] = out;
                  continue;
               }
            if (!std::strcmp (name, "val"))
               {
                  double v = SCIPgetValueExprValue (expr);
                  need (std::isfinite (v));
                  if (v)
                     out.p[Mon{}] = Q (v);
                  out.magnitude = std::fabs (v);
                  memo[expr] = out;
                  continue;
               }
            bool sum = !std::strcmp (name, "sum"), product = !std::strcmp (name, "prod");
            need (sum || product, name);
            int nc = SCIPexprGetNChildren (expr);
            need (nc <= 4096);
            auto children = SCIPexprGetChildren (expr);
            if (!item.second)
               {
                  work.charge (nc);
                  stack.push_back ({ expr, true });
                  for (int j = 0; j < nc; ++j)
                     if (!memo.count (children[j]))
                        stack.push_back ({ children[j], false });
                  continue;
               }
            if (sum)
               {
                  double constant = SCIPgetConstantExprSum (expr);
                  need (std::isfinite (constant));
                  if (constant)
                     out.p[Mon{}] = Q (constant);
                  out.magnitude = std::fabs (constant);
                  auto coefs = SCIPgetCoefsExprSum (expr);
                  for (int j = 0; j < nc; ++j)
                     {
                        auto value = memo.at (children[j]);
                        double co = coefs[j];
                        need (std::isfinite (co));
                        work.charge (value.p.size ());
                        for (auto term : value.p)
                           out.p[term.first] += Q (co) * term.second;
                        double mm = upper (std::fabs (co) * value.magnitude),
                               ee
                               = upper (std::fabs (co) * value.error
                                        + 4 * std::numeric_limits<double>::epsilon () * (mm + value.error));
                        out.magnitude = upper (out.magnitude + mm);
                        out.error = upper (out.error + ee
                                           + 4 * std::numeric_limits<double>::epsilon ()
                                                 * (out.magnitude + out.error + ee));
                     }
               }
            else
               {
                  double co = SCIPgetCoefExprProduct (expr);
                  need (std::isfinite (co));
                  out.p[Mon{}] = Q (co);
                  out.magnitude = std::fabs (co);
                  for (int j = 0; j < nc; ++j)
                     {
                        auto value = memo.at (children[j]);
                        Poly next;
                        work.charge (out.p.size () * value.p.size ());
                        for (auto a : out.p)
                           for (auto b : value.p)
                              {
                                 Mon mon = a.first;
                                 mon.insert (mon.end (), b.first.begin (), b.first.end ());
                                 std::sort (mon.begin (), mon.end ());
                                 need (mon.size () <= 3
                                       && std::adjacent_find (mon.begin (), mon.end ()) == mon.end ());
                                 next[mon] += a.second * b.second;
                              }
                        double ma = out.magnitude, ea = out.error, mb = value.magnitude, eb = value.error;
                        out.magnitude = upper (ma * mb);
                        out.error
                            = upper (ma * eb + mb * ea + ea * eb
                                     + 4 * std::numeric_limits<double>::epsilon () * (ma + ea) * (mb + eb));
                        out.p = std::move (next);
                     }
               }
            for (auto it = out.p.begin (); it != out.p.end ();)
               if (it->second == 0)
                  it = out.p.erase (it);
               else
                  {
                     exact (it->second);
                     ++it;
                  }
            need (out.p.size () <= 4096);
            memo[expr] = out;
         }
      return memo.at (root);
   }
   Row
   row (SCIP_CONS *cons)
   {
      need (SCIPconsIsChecked (cons) && (SCIPconsIsOriginal (cons) || SCIPconsIsActive (cons))
                && !SCIPconsIsLocal (cons) && !SCIPconsIsModifiable (cons),
            "unchecked premise");
      const char *handler = SCIPconshdlrGetName (SCIPconsGetHdlr (cons));
      Row row;
      double lhs, rhs;
      if (!std::strcmp (handler, "linear"))
         {
            need (!SCIPisCheckabsoluteLinear (scip, cons), "checkabsolute");
            int n = SCIPgetNVarsLinear (scip, cons);
            need (n <= 4096);
            auto vars = SCIPgetVarsLinear (scip, cons);
            auto vals = SCIPgetValsLinear (scip, cons);
            std::set<int> seen;
            lhs = SCIPgetLhsLinear (scip, cons);
            rhs = SCIPgetRhsLinear (scip, cons);
            for (int i = 0; i < n; ++i)
               {
                  work.charge ();
                  need (index.count (vars[i]));
                  int j = index[vars[i]];
                  need (seen.insert (j).second, "repeated affine column");
                  need (std::isfinite (vals[i]));
                  if (vals[i])
                     row.p[Mon{ j }] = Q (vals[i]);
                  row.magnitude = upper (row.magnitude + std::fabs (vals[i]) * magnitudes[j]);
               }
            double u = std::numeric_limits<double>::epsilon ();
            need (n * u < 0.25);
            row.error = upper ((n + 2) * u / (1 - (n + 2) * u) * row.magnitude);
         }
      else if (!std::strcmp (handler, "nonlinear"))
         {
            auto value = expression (SCIPgetExprNonlinear (cons));
            row.p = value.p;
            row.magnitude = value.magnitude;
            row.error = value.error;
            lhs = SCIPgetLhsNonlinear (cons);
            rhs = SCIPgetRhsNonlinear (cons);
         }
      else
         throw Refuse ("handler");
      bool left = !SCIPisInfinity (scip, -lhs), right = !SCIPisInfinity (scip, rhs);
      need (left || right);
      row.eq = left && right;
      need (!row.eq || lhs == rhs, "range row");
      double side = left ? lhs : rhs;
      need (std::isfinite (side));
      int sign = left ? 1 : -1;
      Q constant = 0;
      auto ci = row.p.find (Mon{});
      if (ci != row.p.end ())
         {
            constant = ci->second;
            row.p.erase (ci);
         }
      row.rhs = sign * (Q (side) - constant);
      if (sign < 0)
         for (auto &term : row.p)
            term.second = -term.second;
      return row;
   }
};
struct SolOwner
{
   SCIP *scip;
   SCIP_SOL *value = nullptr;
   explicit SolOwner (SCIP *s) : scip (s) {}
   ~SolOwner ()
   {
      if (value)
         SCIPfreeSol (scip, &value);
   }
};
struct ConsOwner
{
   SCIP *scip;
   SCIP_CONS *value = nullptr;
   explicit ConsOwner (SCIP *s) : scip (s) {}
   ~ConsOwner ()
   {
      if (value)
         SCIPreleaseCons (scip, &value);
   }
};
struct Plan
{
   bool attempted = false, applicable = false, acted = false, closed = false, pending = false;
   double seconds = 0, budget = 0, paid = 0, unpaid = 0;
   Q witnessvalue = 0;
   std::vector<SCIP_VAR *> witnessvars;
   std::vector<double> witnesspoint;
   std::string reason = "screen";
};
// The data type has a name of its own: a second C++ definition of
// SCIP_PresolData in the program would break the one-definition rule.
struct LocationData
{
   SCIP_Bool enabled = TRUE;
   Plan plan;
   scip_floor::Audit audit{ "location-allocation" };
};
LocationData *
locationData (SCIP_PRESOL *presol)
{
   return reinterpret_cast<LocationData *> (SCIPpresolGetData (presol));
}
static SCIP_DECL_PRESOLFREE (freeLocation)
{
   delete locationData (presol);
   SCIPpresolSetData (presol, nullptr);
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLINIT (initLocation)
{
   locationData (presol)->plan = Plan ();
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLCOPY (copyLocation)
{
   SCIP_CALL (SCIPincludePresolLocationallocation (scip));
   return SCIP_OKAY;
}
static SCIP_RETCODE
readModel (SCIP *scip, Work &work, Data &data, std::vector<SCIP_VAR *> &originals,
           std::vector<SCIP_VAR *> &variables)
{
   need (SCIPgetObjsense (scip) == SCIP_OBJSENSE_MINIMIZE && SCIPgetOrigObjoffset (scip) == 0
             && SCIPgetOrigObjscale (scip) == 1 && SCIPgetTransObjoffset (scip) == 0
             && SCIPgetTransObjscale (scip) == 1,
         "objective map");
   int nv = SCIPgetNOrigVars (scip), nr = SCIPgetNOrigConss (scip);
   need (nv > 0 && nv <= 4096 && nr > 0 && nr <= 20000);
   need (SCIPgetNVars (scip) == nv && SCIPgetNConss (scip) == nr, "identity map");
   Capture reader{ scip, work, {}, {}, {} };
   double tau = SCIPfeastol (scip);
   need (tau > 0 && tau < 1);
   auto vs = SCIPgetOrigVars (scip);
   for (int i = 0; i < nv; ++i)
      {
         SCIP_VAR *v = vs[i];
         SCIP_VAR *t = nullptr;
         SCIP_CALL (SCIPgetTransformedVar (scip, v, &t));
         need (t && SCIPvarIsActive (t) && !SCIPvarIsNegated (t), "identity map");
         double l = SCIPvarGetLbOriginal (v), u = SCIPvarGetUbOriginal (v);
         need (std::isfinite (l) && std::isfinite (u) && !SCIPisInfinity (scip, std::fabs (l))
               && !SCIPisInfinity (scip, std::fabs (u)) && l <= u);
         need (l == SCIPvarGetLbGlobal (t) && u == SCIPvarGetUbGlobal (t)
                   && SCIPvarGetObj (v) == SCIPvarGetObj (t),
               "identity map");
         bool binary = SCIPvarGetType (v) != SCIP_VARTYPE_CONTINUOUS;
         need (!binary || (l == 0 && u == 1));
         if (binary)
            data.binary.insert (i);
         originals.push_back (v);
         variables.push_back (t);
         reader.index[v] = reader.index[t] = i;
         data.lo.emplace_back (l);
         data.hi.emplace_back (u);
         reader.magnitudes.push_back (
             up (std::max (absq (Q (l)), absq (Q (u)))
                 + Q (tau) * std::max (Q (1), std::max (absq (Q (l)), absq (Q (u)))) / (1 - Q (tau))));
         double obj = SCIPvarGetObj (v);
         if (obj)
            {
               need (obj == 1);
               data.objective[i] = 1;
            }
      }
   need (!data.objective.empty ());
   auto cs = SCIPgetOrigConss (scip);
   for (int r = 0; r < nr; ++r)
      {
         work.charge ();
         SCIP_CONS *trans = nullptr;
         SCIP_CALL (SCIPgetTransformedCons (scip, cs[r], &trans));
         need (trans != nullptr, "identity map");
         Row original = reader.row (cs[r]), working = reader.row (trans);
         need (original.eq == working.eq && original.rhs == working.rhs && original.p == working.p,
               "identity map");
         data.rows.push_back (std::move (working));
      }
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLINITPRE (prepareLocation)
{
   auto data = locationData (presol);
   auto &plan = data->plan;
   if (!data->enabled || plan.attempted || SCIPgetNRuns (scip) > 1 || SCIPgetSubscipDepth (scip) > 0)
      return SCIP_OKAY;
   plan.attempted = true;
   auto start = std::chrono::steady_clock::now ();
   try
      {
         SCIP_Bool relmax = FALSE;
         SCIP_CALL (SCIPgetBoolParam (scip, "constraints/linear/checkrelmaxabs", &relmax));
         need (!relmax, "checkrelmaxabs");
         need (!SCIPisReoptEnabled (scip), "reoptimization");
         need (SCIPgetSubscipDepth (scip) == 0 && !SCIPisExact (scip), "solve mode");
         double limit;
         SCIP_CALL (SCIPgetRealParam (scip, "limits/time", &limit));
         double budget = std::min (5., std::max (0., limit - SCIPgetSolvingTime (scip)) / 10);
         plan.budget = budget;
         Work work (0.9 * budget);
         Data source;
         std::vector<SCIP_VAR *> originals, variables;
         SCIP_CALL (readModel (scip, work, source, originals, variables));
         Structure structure (source, work);
         plan.applicable = true;
         work.stage (50000000);
         auto allowance = allowances (structure, SCIPfeastol (scip));
         auto base = floor (structure, allowance.capacity);
         double paid = down (Q (base.lower) - allowance.error);
         plan.reason = "floor";
         bool exactcert = false;
         double unpaid = 0;
         Q witnessvalue = 0;
         std::vector<double> witnesspoint;
         SolOwner candidate (scip);
         if (structure.single)
            {
               work.stage (500000000);
               try
                  {
                     auto result = partitions (structure, base, allowance.capacity);
                     paid = std::max (paid, down (Q (result.lower) - allowance.error));
                     plan.reason = "partitions";
                     auto point = witness (structure, result);
                     Q eps = std::min (Q (SCIPepsilon (scip)), Q (1, 1000000000));
                     Q lower (result.lower);
                     SCIP_SOL *old = SCIPgetBestSol (scip);
                     Q incumbent;
                     const Q *guard = nullptr;
                     if (old)
                        {
                           incumbent = Q (SCIPgetSolOrigObj (scip, old));
                           guard = &incumbent;
                        }
                     need (precision (lower, point.second, eps, guard),
                           "objective enclosure or incumbent guard");
                     SolOwner sol (scip);
                     SCIP_CALL (SCIPcreateOrigSol (scip, &sol.value, nullptr));
                     SCIP_CALL (SCIPsetSolVals (scip, sol.value, static_cast<int> (originals.size ()),
                                                originals.data (), point.first.data ()));
                     SCIP_Bool feasible = FALSE;
                     SCIP_CALL (SCIPcheckSolOrig (scip, sol.value, &feasible, FALSE, TRUE));
                     need (feasible, "native witness");
                     double native = SCIPgetSolOrigObj (scip, sol.value);
                     unpaid = std::min (result.lower, native);
                     Q upper = std::max (point.second, Q (native));
                     need (precision (Q (unpaid), upper, eps, guard) && SCIPisEQ (scip, native, unpaid),
                           "native objective comparison");
                     work.charge ();
                     candidate.value = sol.value;
                     sol.value = nullptr;
                     exactcert = true;
                     witnessvalue = upper;
                     witnesspoint = std::move (point.first);
                  }
               catch (const Refuse &e)
                  {
                     plan.reason = e.what ();
                  }
            }
         need (!stopped (scip), "stopped");
         std::vector<SCIP_VAR *> vs;
         std::vector<double> coefficients;
         for (auto t : source.objective)
            {
               vs.push_back (variables[t.first]);
               coefficients.push_back (1.);
            }
         // The floor is a checked row of the model, added while the presolved
         // rows still equal the original rows (readModel). As a reduction it
         // removes no point the original checks accept, and SCIP's later
         // presolve treats it as part of the model. An unchecked row would act
         // as a cut on the presolved search, whose checks can accept more.
         ConsOwner cons (scip);
         SCIP_CALL (SCIPcreateConsLinear (scip, &cons.value, "location_allocation_floor", vs.size (),
                                          vs.data (), coefficients.data (), paid, SCIPinfinity (scip), TRUE,
                                          TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE));
         need (SCIPgetLhsLinear (scip, cons.value) == paid
                   && SCIPgetNVarsLinear (scip, cons.value) == (int)vs.size (),
               "stored floor");
         for (int j = 0; j < (int)vs.size (); ++j)
            need (SCIPgetVarsLinear (scip, cons.value)[j] == vs[j]
                      && SCIPgetValsLinear (scip, cons.value)[j] == 1.,
                  "stored floor");
         need (data->audit.snapshot (scip, cons.value), "floor audit mapping");
         // Compare every stored solution with the floor before installing it.
         for (int k = 0; k < SCIPgetNSols (scip); ++k)
            {
               SCIP_SOL *sol = SCIPgetSols (scip)[k];
               double value = SCIPgetSolOrigObj (scip, sol);
               need (data->audit.accepts (scip, sol) && std::isfinite (value) && value >= paid,
                     "incumbent below paid floor");
            }
         need (std::chrono::duration<double> (std::chrono::steady_clock::now () - start).count () <= budget,
               "publication deadline");
         SCIP_CALL (SCIPaddCons (scip, cons.value));
         SCIP_CALL (data->audit.arm (scip));
         plan.paid = paid;
         plan.acted = true;
         if (candidate.value)
            {
               SCIP_Bool stored = FALSE;
               SCIP_CALL (SCIPaddSol (scip, candidate.value, &stored));
               exactcert = exactcert && stored;
               if (!stored)
                  plan.reason = "exact witness not stored";
            }
         plan.unpaid = unpaid;
         plan.witnessvalue = witnessvalue;
         if (exactcert)
            {
               plan.witnessvars = originals;
               plan.witnesspoint = std::move (witnesspoint);
            }
         plan.pending = exactcert;
      }
   catch (const Refuse &e)
      {
         plan.reason = e.what ();
      }
   catch (const std::bad_alloc &)
      {
         plan.reason = "memory";
      }
   catch (const std::exception &)
      {
         plan.pending = false;
         plan.reason = "internal-error";
      }
   plan.seconds = std::chrono::duration<double> (std::chrono::steady_clock::now () - start).count ();
   SCIPinfoMessage (scip, nullptr, "[feature] name=location-allocation applicable=%d acted=%d seconds=%.9f\n",
                    (int)plan.applicable, (int)plan.acted, plan.seconds);
   SCIPinfoMessage (scip, nullptr, "[location-allocation] stop=%s\n", plan.reason.c_str ());
   if (plan.acted)
      SCIPinfoMessage (scip, nullptr, "[location-allocation] paid=%.17g\n", plan.paid);
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLEXEC (execLocation)
{
   *result = SCIP_DIDNOTRUN;
   return SCIP_OKAY;
}
}
SCIP_RETCODE
SCIPgetLocationallocationRootCertificate (SCIP *scip, SCIP_Real *external,
                                         SCIP_Real *internal, SCIP_Bool *valid)
{
   *valid = FALSE;
   auto presol = SCIPfindPresol (scip, "locationallocation");
   if (!presol)
      return SCIP_OKAY;
   auto data = locationData (presol);
   auto &p = data->plan;
   if (!data->enabled || !p.pending)
      return SCIP_OKAY;
   p.pending = false;
   auto start = std::chrono::steady_clock::now ();
   try
      {
         SCIP_SOL *best = SCIPgetBestSol (scip);
         need (best != nullptr);
         need (!p.witnesspoint.empty () && p.witnessvars.size () == p.witnesspoint.size ());
         for (size_t j = 0; j < p.witnessvars.size (); ++j)
            need (SCIPgetSolVal (scip, best, p.witnessvars[j]) == p.witnesspoint[j],
                  "stored witness changed");
         SCIP_Bool feasible = FALSE;
         SCIP_CALL (SCIPcheckSolOrig (scip, best, &feasible, FALSE, TRUE));
         need (feasible, "native stored witness");
         Q incumbent (SCIPgetSolOrigObj (scip, best));
         Q scale (SCIPgetTransObjscale (scip));
         need (scale > 0 && SCIPgetOrigObjscale (scip) == 1);
         Q offset (SCIPgetOrigObjoffset (scip)), shift (SCIPgetTransObjoffset (scip));
         // Presolve has finished: use its final affine objective map, round the
         // actual root bound outward, and check that exact value in v-m.
         double lower = transportLower (Q (p.unpaid), scale, offset, shift);
         double reported = SCIPretransformObj (scip, lower);
         for (int j = 0; j < 8 && Q (reported) > Q (p.unpaid); ++j)
            {
               lower = std::nextafter (lower, -INFINITY);
               reported = SCIPretransformObj (scip, lower);
            }
         need (std::isfinite (reported) && Q (reported) <= Q (p.unpaid), "outward objective report");
         Q transported = std::min (Q (reported), Q ((Q (lower) + shift) * scale + offset));
         Q epsilon = std::min (Q (SCIPepsilon (scip)) * scale, Q (1, 1000000000));
         double native = SCIPgetSolTransObj (scip, best);
         Q upper = std::max (p.witnessvalue, incumbent);
         upper = std::max (upper, Q ((Q (native) + shift) * scale + offset));
         need (incumbent >= Q (p.unpaid) - epsilon, "incumbent below certificate");
         need (precision (transported, upper, epsilon, &incumbent), "transported objective enclosure");
         need (SCIPisEQ (scip, native, lower), "native comparison");
         // Condition 4: SCIP's own pruning test (SCIPsetIsGE against the
         // cutoff bound) must close the root on the seeded bound, so the unpaid
         // bound never reaches a continuing search. SCIPisEQ alone does not
         // imply it at the epsilon boundary. Solve-init callbacks run after
         // this seed but cannot store solutions (SCIP stage INITSOLVE).
         need (SCIPisGE (scip, lower, SCIPgetCutoffbound (scip)), "native closure");
         need (p.seconds + std::chrono::duration<double> (std::chrono::steady_clock::now () - start).count ()
                   <= p.budget, "publication deadline");
         *external = p.unpaid;
         *internal = lower;
         *valid = TRUE;
         p.closed = true;
         SCIPinfoMessage (scip, nullptr,
                          "location-allocation: optimal within objective-comparison precision\n");
      }
   catch (const Refuse &e)
      {
         p.reason = e.what ();
      }
   catch (const std::exception &)
      {
         p.reason = "internal-error";
      }
   return SCIP_OKAY;
}
SCIP_RETCODE
SCIPincludePresolLocationallocation (SCIP *scip)
{
   SCIP_PRESOL *presol = nullptr;
   auto data = new LocationData;
   SCIP_CALL (SCIPincludePresolBasic (scip, &presol, "locationallocation",
                                      "certified L1 location-allocation floors", 9999999, 1,
                                      SCIP_PRESOLTIMING_FAST, execLocation,
                                      reinterpret_cast<SCIP_PRESOLDATA *> (data)));
   SCIP_CALL (SCIPsetPresolCopy (scip, presol, copyLocation));
   SCIP_CALL (SCIPsetPresolFree (scip, presol, freeLocation));
   SCIP_CALL (SCIPsetPresolInit (scip, presol, initLocation));
   SCIP_CALL (SCIPsetPresolInitpre (scip, presol, prepareLocation));
   SCIP_CALL (data->audit.include (scip));
   SCIP_CALL (SCIPaddBoolParam (scip, "presolving/locationallocation/enabled",
                                "enable certified location-allocation floors", &data->enabled, FALSE, FALSE,
                                nullptr, nullptr));
   return SCIP_OKAY;
}
