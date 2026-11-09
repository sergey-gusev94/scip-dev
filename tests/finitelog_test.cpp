/** Standalone native contracts; build target finitelog_test (no Criterion). */
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_exp.h"
#include "scip/expr_log.h"
#include <random>
#include <boost/multiprecision/cpp_int.hpp>
#include <boost/rational.hpp>
#include "scip/expr_pow.h"
#include "scip/expr_product.h"
#include "scip/expr_sum.h"
#include "scip/expr_var.h"
#include "scip/presol_finitelog.h"
#include "scip/pub_cons.h"
#include "scip/pub_expr.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
#define CALL(x)                                                                                              \
   do                                                                                                        \
      {                                                                                                      \
         SCIP_RETCODE code = (x);                                                                            \
         if (code != SCIP_OKAY)                                                                              \
            {                                                                                                \
               std::cerr << #x << " failed: " << int (code) << "\n";                                         \
               std::exit (1);                                                                                \
            }                                                                                                \
      }                                                                                                      \
   while (0)
#define REQUIRE(x)                                                                                           \
   do                                                                                                        \
      {                                                                                                      \
         if (!(x))                                                                                           \
            {                                                                                                \
               std::cerr << #x << " at " << __LINE__ << "\n";                                                \
               std::exit (1);                                                                                \
            }                                                                                                \
      }                                                                                                      \
   while (0)
static SCIP *
solver ()
{
   SCIP *s;
   CALL (SCIPcreate (&s));
   CALL (SCIPincludeDefaultPlugins (s));
   CALL (SCIPsetIntParam (s, "display/verblevel", 0));
   CALL (SCIPcreateProbBasic (s, "fixture"));
   return s;
}
static SCIP_VAR *
variable (SCIP *s, const char *name, double l, double u, bool binary = false, double cost = 0)
{
   SCIP_VAR *v;
   CALL (
       SCIPcreateVarBasic (s, &v, name, l, u, cost, binary ? SCIP_VARTYPE_BINARY : SCIP_VARTYPE_CONTINUOUS));
   CALL (SCIPaddVar (s, v));
   SCIP_VAR *r = v;
   CALL (SCIPreleaseVar (s, &v));
   return r;
}
static SCIP_EXPR *
atom (SCIP *s, SCIP_VAR *v)
{
   SCIP_EXPR *e;
   CALL (SCIPcreateExprVar (s, &e, v, nullptr, nullptr));
   return e;
}
static SCIP_EXPR *
sum (SCIP *s, const std::vector<SCIP_EXPR *> &es, const std::vector<double> &as, double c = 0)
{
   SCIP_EXPR *e;
   CALL (SCIPcreateExprSum (s, &e, (int)es.size (), const_cast<SCIP_EXPR **> (es.data ()),
                            const_cast<double *> (as.data ()), c, nullptr, nullptr));
   return e;
}
static SCIP_EXPR *
power (SCIP *s, SCIP_EXPR *arg, double p)
{
   SCIP_EXPR *e;
   CALL (SCIPcreateExprPow (s, &e, arg, p, nullptr, nullptr));
   return e;
}
static SCIP_EXPR *
product (SCIP *s, SCIP_EXPR *a, SCIP_EXPR *b)
{
   SCIP_EXPR *es[2] = { a, b };
   SCIP_EXPR *e;
   CALL (SCIPcreateExprProduct (s, &e, 2, es, 1, nullptr, nullptr));
   return e;
}
static void
linear (SCIP *s, const std::vector<SCIP_VAR *> &xs, const std::vector<double> &as, double l, double u)
{
   SCIP_CONS *c;
   CALL (SCIPcreateConsBasicLinear (s, &c, "fixture_row", (int)xs.size (),
                                    const_cast<SCIP_VAR **> (xs.data ()), const_cast<double *> (as.data ()),
                                    l, u));
   CALL (SCIPaddCons (s, c));
   CALL (SCIPreleaseCons (s, &c));
}
static SCIP_CONS *
graph (SCIP *s, SCIP_EXPR *e, SCIP_VAR *h)
{
   SCIP_EXPR *he = atom (s, h);
   SCIP_EXPR *body = sum (s, { e, he }, { 1, -1 });
   SCIP_CONS *c;
   CALL (SCIPcreateConsBasicNonlinear (s, &c, "source_graph", body, 0, 0));
   CALL (SCIPaddCons (s, c));
   SCIP_CONS *r = c;
   CALL (SCIPreleaseCons (s, &c));
   CALL (SCIPreleaseExpr (s, &body));
   CALL (SCIPreleaseExpr (s, &he));
   return r;
}
using ExactInt = boost::multiprecision::cpp_int;
using Exact = boost::rational<ExactInt>;
static Exact
exact (double x)
{
   if (x == 0) return Exact (0);
   int exponent;
   double mantissa = std::frexp (x, &exponent);
   ExactInt n = static_cast<int64_t> (std::ldexp (mantissa, 53));
   exponent -= 53;
   return exponent >= 0 ? Exact (n << exponent) : Exact (n, ExactInt (1) << -exponent);
}
static void
check_source_and_lift (SCIP *s, const std::map<SCIP_VAR *, double> &point, bool expectaction)
{
   std::vector<SCIP_VAR *> old (SCIPgetOrigVars (s), SCIPgetOrigVars (s) + SCIPgetNOrigVars (s));
   std::vector<SCIP_CONS *> oldcs (SCIPgetOrigConss (s), SCIPgetOrigConss (s) + SCIPgetNOrigConss (s));
   std::map<SCIP_CONS *, std::pair<bool, bool>> flags;
   for (auto c : oldcs)
      flags[c] = { bool (SCIPconsIsChecked (c)), bool (SCIPconsIsEnforced (c)) };
   SCIP_SOL *sol;
   CALL (SCIPcreateOrigSol (s, &sol, nullptr));
   for (auto &p : point)
      CALL (SCIPsetSolVal (s, sol, p.first, p.second));
   SCIP_Bool feasible;
   CALL (SCIPcheckSol (s, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
   REQUIRE (feasible);
   SCIP_Bool stored;
   CALL (SCIPaddSol (s, sol, &stored));
   REQUIRE (stored);
   CALL (SCIPsetBoolParam (s, "presolving/finitelog/enabled", TRUE));
   CALL (SCIPpresolveFinitelogOriginal (s));
   REQUIRE ((SCIPgetNOrigVars (s) > (int)old.size ()) == expectaction);
   REQUIRE (SCIPgetNSols (s) == 1);
   CALL (SCIPcheckSol (s, SCIPgetSols (s)[0], FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
   REQUIRE (feasible);
   for (auto &p : point)
      REQUIRE (SCIPgetSolVal (s, SCIPgetSols (s)[0], p.first) == p.second);
   auto cs = SCIPgetOrigConss (s);
   int nc = SCIPgetNOrigConss (s);
   for (int i = 0; i < nc; ++i)
      if (std::string (SCIPconsGetName (cs[i])).find ("finitelog_r") == 0)
         {
            Exact value (0);
            auto xs = SCIPgetVarsLinear (s, cs[i]);
            auto as = SCIPgetValsLinear (s, cs[i]);
            for (int j = 0; j < SCIPgetNVarsLinear (s, cs[i]); ++j)
               value += exact (as[j]) * exact (SCIPgetSolVal (s, SCIPgetSols (s)[0], xs[j]));
            double lo = SCIPgetLhsLinear (s, cs[i]), hi = SCIPgetRhsLinear (s, cs[i]);
            REQUIRE (SCIPisInfinity (s, -lo) || value >= exact (lo));
            REQUIRE (SCIPisInfinity (s, hi) || value <= exact (hi));
         }

   for (auto c : oldcs)
      {
         REQUIRE (bool (SCIPconsIsChecked (c)) == flags[c].first);
         REQUIRE (bool (SCIPconsIsEnforced (c)) == flags[c].second);
         REQUIRE (std::find (cs, cs + nc, c) != cs + nc);
      }
   if (expectaction)
      {
         // A second invocation on this original problem must not duplicate blocks.
         int nv = SCIPgetNOrigVars (s);
         CALL (SCIPpresolveFinitelogOriginal (s));
         REQUIRE (SCIPgetNOrigVars (s) == nv);
         SCIP *lift = solver ();
         std::map<SCIP_VAR *, SCIP_VAR *> mapped;
         std::set<SCIP_VAR *> oldset (old.begin (), old.end ());
         for (int j = 0; j < SCIPgetNOrigVars (s); ++j)
            {
               SCIP_VAR *v = SCIPgetOrigVars (s)[j];
               bool source = oldset.count (v);
               double value = point.count (v) ? point.at (v) : 0;
               mapped[v]
                   = variable (lift, nullptr, source ? value : SCIPvarGetLbOriginal (v),
                               source ? value : SCIPvarGetUbOriginal (v), !source && SCIPvarIsIntegral (v));
            }
         for (int j = 0; j < nc; ++j)
            {
               SCIP_CONS *c = cs[j];
               if (std::find (oldcs.begin (), oldcs.end (), c) != oldcs.end ())
                  continue;
               std::string handler = SCIPconshdlrGetName (SCIPconsGetHdlr (c));
               if (handler == "linear")
                  {
                     int n = SCIPgetNVarsLinear (s, c);
                     auto vs = SCIPgetVarsLinear (s, c);
                     auto as = SCIPgetValsLinear (s, c);
                     std::vector<SCIP_VAR *> xs;
                     std::vector<double> vals;
                     for (int k = 0; k < n; ++k)
                        {
                           xs.push_back (mapped.at (vs[k]));
                           vals.push_back (as[k]);
                        }
                     linear (lift, xs, vals, SCIPgetLhsLinear (s, c), SCIPgetRhsLinear (s, c));
                  }
               else if (handler == "nonlinear")
                  {
                     // New graph rows are affine in one new output, and their source
                     // subexpressions depend only on the fixed raw source coordinates.
                     SCIP_EXPR *e = SCIPgetExprNonlinear (c);
                     REQUIRE (std::string (SCIPexprhdlrGetName (SCIPexprGetHdlr (e))) == "sum");
                     auto children = SCIPexprGetChildren (e);
                     auto as = SCIPgetCoefsExprSum (e);
                     double constant = SCIPgetConstantExprSum (e);
                     std::vector<SCIP_VAR *> xs;
                     std::vector<double> vals;
                     for (int k = 0; k < SCIPexprGetNChildren (e); ++k)
                        {
                           SCIP_EXPR *child = children[k];
                           if (std::string (SCIPexprhdlrGetName (SCIPexprGetHdlr (child))) == "var"
                               && !oldset.count (SCIPgetVarExprVar (child)))
                              {
                                 xs.push_back (mapped.at (SCIPgetVarExprVar (child)));
                                 vals.push_back (as[k]);
                              }
                           else
                              {
                                 CALL (SCIPevalExpr (s, child, sol, 0));
                                 constant += as[k] * SCIPexprGetEvalValue (child);
                              }
                        }
                     linear (lift, xs, vals, SCIPgetLhsNonlinear (c) - constant,
                             SCIPgetRhsNonlinear (c) - constant);
                  }
               else
                  REQUIRE (false);
            }
         CALL (SCIPsetRealParam (lift, "limits/time", 5));
         CALL (SCIPsolve (lift));
         REQUIRE (SCIPgetBestSol (lift) != nullptr);
         CALL (SCIPfree (&lift));
      }
   CALL (SCIPfreeSol (s, &sol));
}
static void
packing (bool exactly)
{
   SCIP *s = solver ();
   auto a = variable (s, "a", 0, 1, true), b = variable (s, "b", 0, 1, true), u = variable (s, "u", 1, 12),
        h = variable (s, "h", 0, 10, false, 1);
   double c = std::ldexp (1., -24);
   linear (s, { a, b }, { c, c }, exactly ? c : -SCIPinfinity (s), c);
   linear (s, { u, a, b }, { 1, -3, -8 }, 1, 1);
   auto ue = atom (s, u);
   auto root = power (s, ue, .5);
   graph (s, root, h);
   double av = exactly ? 0 : 1, bv = av, uv = 1 + 3 * av + 8 * bv;
   check_source_and_lift (s, { { a, av }, { b, bv }, { u, uv }, { h, std::sqrt (uv) } }, false);
   CALL (SCIPreleaseExpr (s, &root));
   CALL (SCIPreleaseExpr (s, &ue));
   CALL (SCIPfree (&s));
}
static void
scalar (int mode)
{
   SCIP *s = solver ();
   auto a = variable (s, "a", 0, 1, true), h = variable (s, "h", 0, SCIPinfinity (s), false, 1);
   auto ae = atom (s, a);
   SCIP_EXPR *arg;
   std::map<SCIP_VAR *, double> values;
   values[a] = 1e-7;
   SCIP_EXPR *be = nullptr;
   if (mode)
      {
         auto b = variable (s, "b", 0, 1, true);
         be = atom (s, b);
         double coefficient = mode == 1 ? 1e7 : 1e8, base = 10 * coefficient;
         arg = sum (s, { ae, be }, { coefficient, -coefficient }, base);
         values[a] = 1 - 1e-7;
         values[b] = 1 + 1e-7;
         values[h] = std::sqrt (base + coefficient * values[a] - coefficient * values[b]);
      }
   else
      {
         arg = sum (s, { ae }, { 99999999 }, 1);
         values[h] = std::sqrt (1 + 99999999 * values[a]);
      }
   auto root = power (s, arg, .5);
   graph (s, root, h);
   // The cancelled square-root menu spans about 1000 in source units, so its
   // band rows carry selector coefficients about 500 times the output's: the
   // amplification screen leaves it native. The tolerance-edge point must
   // still check and keep its values.
   check_source_and_lift (s, values, false);
   CALL (SCIPreleaseExpr (s, &root));
   CALL (SCIPreleaseExpr (s, &arg));
   CALL (SCIPreleaseExpr (s, &ae));
   if (be)
      CALL (SCIPreleaseExpr (s, &be));
   CALL (SCIPfree (&s));
}
static void
products (bool quotient)
{
   SCIP *s = solver ();
   auto b = variable (s, "b", 0, 1, true), t = variable (s, "t", quotient ? 1 : 0, 3),
        h = variable (s, "h", -SCIPinfinity (s), SCIPinfinity (s), false, 1);
   auto be = atom (s, b), te = atom (s, t);
   SCIP_EXPR *factor, *arg = nullptr;
   SCIP_VAR *u = nullptr;
   if (quotient)
      {
         arg = sum (s, { be }, { .999 }, .001);
         factor = power (s, arg, -1);
      }
   else
      {
         u = variable (s, "u", 1, 4);
         linear (s, { u, b }, { 1, -3 }, 1, 1);
         arg = atom (s, u);
         factor = power (s, arg, .5);
      }
   auto expression = product (s, factor, te);
   graph (s, expression, h);
   double bv = std::nextafter (SCIPfeastol (s), 0.), tv = quotient ? 2 : -std::nextafter (SCIPfeastol (s), 0.),
          hv = quotient ? tv / (.001 + .999 * bv) : std::sqrt (1 + 3 * bv) * tv;
   std::map<SCIP_VAR *, double> point{ { b, bv }, { t, tv }, { h, hv } };
   if (u)
      point[u] = 1 + 3 * bv;
   check_source_and_lift (s, point, true);
   CALL (SCIPreleaseExpr (s, &expression));
   CALL (SCIPreleaseExpr (s, &factor));
   if (arg)
      CALL (SCIPreleaseExpr (s, &arg));
   CALL (SCIPreleaseExpr (s, &be));
   CALL (SCIPreleaseExpr (s, &te));
   CALL (SCIPfree (&s));
}
// An identity product over at most two distinct values is the McCormick
// envelope on the image hull and stays native: a carrier of one bit, two bits
// of an exactly-one group, and repeated values under a packing row. Three
// distinct values, or a nonlinear kernel over two values, still act. Repeated
// entries of a single value form a singleton image even under a kernel.
static void
identity_products (int mode)
{
   SCIP *s = solver ();
   std::vector<SCIP_VAR *> bs;
   for (int k = 0; k < 3; ++k)
      bs.push_back (variable (s, ("b" + std::to_string (k)).c_str (), 0, 1, true));
   auto t = variable (s, "t", 0, 3), h = variable (s, "h", -SCIPinfinity (s), SCIPinfinity (s));
   // A non-quadratic row keeps the whole-model quadratic refusal out of the way.
   auto w = variable (s, "w", 0, 1);
   auto we = atom (s, w);
   SCIP_EXPR *ew;
   CALL (SCIPcreateExprExp (s, &ew, we, nullptr, nullptr));
   SCIP_CONS *inert;
   CALL (SCIPcreateConsBasicNonlinear (s, &inert, "inert", ew, -SCIPinfinity (s), 10));
   CALL (SCIPaddCons (s, inert));
   CALL (SCIPreleaseCons (s, &inert));
   std::vector<SCIP_EXPR *> es;
   for (auto b : bs)
      es.push_back (atom (s, b));
   std::map<SCIP_VAR *, double> point{ { t, 2 } };
   SCIP_EXPR *arg, *factor = nullptr;
   double value;
   bool acts;
   switch (mode)
      {
      case 0: // one bit through a carrier equality: values 1, 4
         {
            auto u = variable (s, "u", 1, 4);
            linear (s, { u, bs[0] }, { 1, -3 }, 1, 1);
            arg = atom (s, u);
            point[u] = value = 1;
            acts = false;
            break;
         }
      case 1: // two bits, exactly one: values 480, 360
         linear (s, { bs[0], bs[1] }, { 1, 1 }, 1, 1);
         arg = sum (s, { es[0], es[1] }, { 480, 360 });
         point[bs[0]] = 1;
         value = 480;
         acts = false;
         break;
      case 2: // packing with a base: entries 1, 1.5, 1.5, 1.5
         linear (s, bs, { 1, 1, 1 }, -SCIPinfinity (s), 1);
         arg = sum (s, es, { .5, .5, .5 }, 1);
         value = 1;
         acts = false;
         break;
      case 3: // packing with a base: values 1, 2, 4
         linear (s, { bs[0], bs[1] }, { 1, 1 }, -SCIPinfinity (s), 1);
         arg = sum (s, { es[0], es[1] }, { 1, 3 }, 1);
         point[bs[1]] = 1;
         value = 4;
         acts = true;
         break;
      default: // exactly one under log: entries 3, 3, 4 or 3, 3, 3
         linear (s, bs, { 1, 1, 1 }, 1, 1);
         arg = sum (s, es, { 2, 2, mode == 4 ? 3. : 2. }, 1);
         CALL (SCIPcreateExprLog (s, &factor, arg, nullptr, nullptr));
         point[bs[0]] = 1;
         value = std::log (3.);
         acts = mode == 4;
      }
   auto te = atom (s, t);
   auto expression = product (s, factor ? factor : arg, te);
   graph (s, expression, h);
   point[h] = value * 2;
   check_source_and_lift (s, point, acts);
   for (auto e : { expression, te, arg, ew, we }) CALL (SCIPreleaseExpr (s, &e));
   if (factor)
      CALL (SCIPreleaseExpr (s, &factor));
   for (auto e : es) CALL (SCIPreleaseExpr (s, &e));
   CALL (SCIPfree (&s));
}
// s has two distinct values (480, 360 on an exactly-one pair), t has four
// (1, 2, 4, 8 on a packing row with a base). The s orientation comes first and
// is refused, so the partition is built on t: a base copy and three bit copies,
// not the two copies an s-oriented block would add.
static void
refused_orientation ()
{
   SCIP *s = solver ();
   std::vector<SCIP_VAR *> bs;
   std::vector<SCIP_EXPR *> es;
   for (int k = 0; k < 5; ++k)
      {
         bs.push_back (variable (s, ("b" + std::to_string (k)).c_str (), 0, 1, true));
         es.push_back (atom (s, bs.back ()));
      }
   auto h = variable (s, "h", -SCIPinfinity (s), SCIPinfinity (s));
   // A non-quadratic row keeps the whole-model quadratic refusal out of the way.
   auto w = variable (s, "w", 0, 1);
   auto we = atom (s, w);
   SCIP_EXPR *ew;
   CALL (SCIPcreateExprExp (s, &ew, we, nullptr, nullptr));
   SCIP_CONS *inert;
   CALL (SCIPcreateConsBasicNonlinear (s, &inert, "inert", ew, -SCIPinfinity (s), 10));
   CALL (SCIPaddCons (s, inert));
   CALL (SCIPreleaseCons (s, &inert));
   linear (s, { bs[0], bs[1] }, { 1, 1 }, 1, 1);
   linear (s, { bs[2], bs[3], bs[4] }, { 1, 1, 1 }, -SCIPinfinity (s), 1);
   auto two = sum (s, { es[0], es[1] }, { 480, 360 });
   auto four = sum (s, { es[2], es[3], es[4] }, { 1, 3, 7 }, 1);
   auto expression = product (s, two, four);
   graph (s, expression, h);
   int before = SCIPgetNOrigBinVars (s);
   check_source_and_lift (s, { { bs[0], 1 }, { bs[3], 1 }, { h, 480 * 4 } }, true);
   REQUIRE (SCIPgetNOrigBinVars (s) - before == 4);
   for (auto e : { expression, two, four, ew, we }) CALL (SCIPreleaseExpr (s, &e));
   for (auto e : es) CALL (SCIPreleaseExpr (s, &e));
   CALL (SCIPfree (&s));
}
// A quotient over a denominator image with one distinct value (entries 2, 2, 2)
// is refused; entries 2, 2, 3 still act. (Entries 3, 3, 3 would also be refused
// by the amplification screen, so they would not test the singleton guard.)
static void
quotient_singleton (bool repeated)
{
   SCIP *s = solver ();
   std::vector<SCIP_VAR *> bs;
   std::vector<SCIP_EXPR *> es;
   for (int k = 0; k < 3; ++k)
      {
         bs.push_back (variable (s, ("b" + std::to_string (k)).c_str (), 0, 1, true));
         es.push_back (atom (s, bs.back ()));
      }
   auto t = variable (s, "t", 0, 3), h = variable (s, "h", -SCIPinfinity (s), SCIPinfinity (s));
   linear (s, bs, { 1, 1, 1 }, 1, 1);
   auto den = sum (s, es, { 1, 1, repeated ? 1. : 2. }, 1);
   auto inv = power (s, den, -1);
   auto te = atom (s, t);
   auto expression = product (s, te, inv);
   graph (s, expression, h);
   check_source_and_lift (s, { { bs[0], 1 }, { t, 2 }, { h, 1 } }, !repeated);
   for (auto e : { expression, te, inv, den }) CALL (SCIPreleaseExpr (s, &e));
   for (auto e : es) CALL (SCIPreleaseExpr (s, &e));
   CALL (SCIPfree (&s));
}
static void
unchecked_definition ()
{
   SCIP *s = solver ();
   auto b = variable (s, "b", 0, 1, true), u = variable (s, "u", 1, 9), h = variable (s, "h", 0, 4);
   linear (s, { u, b }, { 1, -3 }, 1, 1);
   CALL (SCIPsetConsChecked (s, SCIPgetOrigConss (s)[0], FALSE));
   auto ue = atom (s, u), root = power (s, ue, .5);
   graph (s, root, h);
   check_source_and_lift (s, { { b, 0 }, { u, 9 }, { h, 3 } }, false);
   CALL (SCIPreleaseExpr (s, &root));
   CALL (SCIPreleaseExpr (s, &ue));
   CALL (SCIPfree (&s));
}
static void
cancelling_factor ()
{
   SCIP *s = solver ();
   auto b = variable (s, "b", 0, 1, true), u = variable (s, "u", 1, 4), t = variable (s, "t", 0, 1),
        h = variable (s, "h", -SCIPinfinity (s), SCIPinfinity (s));
   linear (s, { u, b }, { 1, -3 }, 1, 1);
   auto ue = atom (s, u), te = atom (s, t);
   auto a = sum (s, { te }, { 1 }, 1e16);
   auto c = sum (s, { a }, { 1 }, 1);
   auto d = sum (s, { c }, { 1 }, -1e16);
   auto root = power (s, ue, .5);
   auto expression = product (s, root, d);
   graph (s, expression, h);
   check_source_and_lift (s, { { b, 0 }, { u, 1 }, { t, 0 }, { h, 0 } }, true);
   CALL (SCIPreleaseExpr (s, &expression));
   CALL (SCIPreleaseExpr (s, &root));
   CALL (SCIPreleaseExpr (s, &d));
   CALL (SCIPreleaseExpr (s, &c));
   CALL (SCIPreleaseExpr (s, &a));
   CALL (SCIPreleaseExpr (s, &te));
   CALL (SCIPreleaseExpr (s, &ue));
   CALL (SCIPfree (&s));
}
static void
scaled_reciprocal ()
{
   SCIP *s = solver ();
   auto b = variable (s, "b", 0, 1, true), u = variable (s, "u", 1, 4),
        h = variable (s, "h", -SCIPinfinity (s), SCIPinfinity (s));
   linear (s, { u, b }, { 1, -3 }, 1, 1);
   auto ue = atom (s, u);
   auto reciprocal = power (s, ue, -1);
   SCIP_EXPR *constant;
   CALL (SCIPcreateExprValue (s, &constant, 1e8, nullptr, nullptr));
   auto expression = product (s, constant, reciprocal);
   graph (s, expression, h);
   check_source_and_lift (s, { { b, 0 }, { u, 1 }, { h, 1e8 } }, true);
   CALL (SCIPreleaseExpr (s, &expression));
   CALL (SCIPreleaseExpr (s, &constant));
   CALL (SCIPreleaseExpr (s, &reciprocal));
   CALL (SCIPreleaseExpr (s, &ue));
   CALL (SCIPfree (&s));
}
static void
stored_rows ()
{
   SCIP *s = solver ();
   SCIP_VAR *b0 = variable (s, "choice", 0, 1, true);
   SCIP_VAR *x = variable (s, "large_carrier", 2e10, 3e10);
   linear (s, { x, b0 }, { 1, -1e10 }, 2e10, 2e10);
   SCIP_VAR *h = variable (s, "h", 0, 40, false, 1);
   SCIP_EXPR *xe = atom (s, x), *root;
   CALL (SCIPcreateExprLog (s, &root, xe, nullptr, nullptr));
   graph (s, root, h);
   // An equivalent value row has coefficient 1e-10 on x: its contribution
   // is two at this exact point. Native cleanup must not silently lose it.
   check_source_and_lift (s, { { b0, 0 }, { x, 2e10 }, { h, std::log (2e10) } }, true);
   for (int j = 0; j < SCIPgetNOrigConss (s); ++j)
      {
         auto c = SCIPgetOrigConss (s)[j];
         if (std::string (SCIPconsGetName (c)).find ("finitelog_r") != 0)
            continue;
         REQUIRE (std::string (SCIPconshdlrGetName (SCIPconsGetHdlr (c))) == "linear");
         REQUIRE (SCIPconsIsModifiable (c));
         auto a = SCIPgetValsLinear (s, c);
         for (int k = 0; k < SCIPgetNVarsLinear (s, c); ++k)
            REQUIRE (std::fabs (a[k]) <= 1 && std::ldexp (a[k], 24) == std::floor (std::ldexp (a[k], 24)));
      }
   CALL (SCIPreleaseExpr (s, &root));
   CALL (SCIPreleaseExpr (s, &xe));
   CALL (SCIPfree (&s));

   s = solver ();
   auto b = variable (s, "b", 0, 1, true),
        u = variable (s, "unbounded_carrier", -SCIPinfinity (s), SCIPinfinity (s));
   h = variable (s, "h", -SCIPinfinity (s), SCIPinfinity (s));
   linear (s, { u, b }, { 1, -1 }, 40, 40);
   auto ue = atom (s, u);
   SCIP_EXPR *ex;
   CALL (SCIPcreateExprExp (s, &ex, ue, nullptr, nullptr));
   graph (s, ex, h);
   // This graph scale would make the atom's coefficient too small after native
   // normalization. The entire transaction declines before adding anything.
   check_source_and_lift (s, { { b, 0 }, { u, 40 }, { h, std::exp (40.) } }, false);
   CALL (SCIPreleaseExpr (s, &ex));
   CALL (SCIPreleaseExpr (s, &ue));
   CALL (SCIPfree (&s));
}
// Continuous implied-integral variables are not checked as explicit integers.
// Their fractional source points cannot use a one-integer-tolerance image.
static void
root_product_point ()
{
   SCIP *s = solver ();
   auto a = variable (s, "a", 0, 1, true), b = variable (s, "b", 0, 1, true);
   auto u = variable (s, "u", 1, 4), v = variable (s, "v", 4, 9);
   auto h = variable (s, "h", 0, 10, false, 1);
   linear (s, { u, a }, { 1, -3 }, 1, 1);
   linear (s, { v, b }, { 1, -5 }, 4, 4);
   auto ue = atom (s, u), ve = atom (s, v);
   auto uv = product (s, ue, ve);
   auto root = power (s, uv, .5);
   graph (s, root, h);
   double av = 1e-7, bv = 1 - 1e-7, us = 1 + 3 * av, vs = 4 + 5 * bv;
   check_source_and_lift (s, { { a, av }, { b, bv }, { u, us }, { v, vs }, { h, std::sqrt (us * vs) } },
                          true);
   CALL (SCIPreleaseExpr (s, &root));
   CALL (SCIPreleaseExpr (s, &uv));
   CALL (SCIPreleaseExpr (s, &ue));
   CALL (SCIPreleaseExpr (s, &ve));
   CALL (SCIPfree (&s));
}
static void
implied_integrality ()
{
   SCIP *s = solver ();
   auto x = variable (s, "x", 0, 1), h = variable (s, "h", 0, 2, false, 1);
   SCIP_Bool infeasible;
   CALL (SCIPchgVarImplType (s, x, SCIP_IMPLINTTYPE_WEAK, &infeasible));
   REQUIRE (!infeasible);
   auto xe = atom (s, x);
   auto arg = sum (s, { xe }, { 1 }, 1);
   auto root = power (s, arg, .5);
   graph (s, root, h);
   check_source_and_lift (s, { { x, .5 }, { h, std::sqrt (1.5) } }, false);
   CALL (SCIPreleaseExpr (s, &root));
   CALL (SCIPreleaseExpr (s, &arg));
   CALL (SCIPreleaseExpr (s, &xe));
   CALL (SCIPfree (&s));
}
// A steep inverse menu is left native before installation; the cold solve
// must retain its analytic optimum as well as the supplied-point refusal.
static void
inverse_menu_refused_solve ()
{
   SCIP *s = solver ();
   auto b = variable (s, "b", 0, 1, true), h = variable (s, "h", 0, 1001, false, 1);
   auto be = atom (s, b);
   auto arg = sum (s, { be }, { .999 }, .001);
   auto inverse = power (s, arg, -1);
   graph (s, inverse, h);
   CALL (SCIPreleaseExpr (s, &inverse));
   CALL (SCIPreleaseExpr (s, &arg));
   CALL (SCIPreleaseExpr (s, &be));
   CALL (SCIPsetBoolParam (s, "presolving/finitelog/enabled", TRUE));
   int nv = SCIPgetNOrigVars (s);
   CALL (SCIPpresolveFinitelogOriginal (s));
   REQUIRE (SCIPgetNOrigVars (s) == nv);
   CALL (SCIPsetRealParam (s, "limits/time", 15));
   CALL (SCIPsolve (s));
   REQUIRE (SCIPgetStatus (s) == SCIP_STATUS_OPTIMAL);
   REQUIRE (std::abs (SCIPgetPrimalbound (s) - 1) < 1e-5);
   REQUIRE (std::abs (SCIPgetDualbound (s) - 1) < 1e-5);
   CALL (SCIPfree (&s));
}
static void
changed_bounds_after_free_transform ()
{
   SCIP *s = solver ();
   auto x = variable (s, "x", 1, 2), h = variable (s, "h", 0, 10, false, 1);
   SCIP_Bool infeasible;
   CALL (SCIPchgVarType (s, x, SCIP_VARTYPE_INTEGER, &infeasible));
   REQUIRE (!infeasible);
   auto xe = atom (s, x), root = power (s, xe, .5);
   graph (s, root, h);
   CALL (SCIPreleaseExpr (s, &root));
   CALL (SCIPreleaseExpr (s, &xe));
   int nv = SCIPgetNOrigVars (s), nc = SCIPgetNOrigConss (s);
   CALL (SCIPsetBoolParam (s, "presolving/finitelog/enabled", TRUE));
   CALL (SCIPsetRealParam (s, "limits/time", 10));
   CALL (SCIPsolve (s));
   REQUIRE (SCIPgetStatus (s) == SCIP_STATUS_OPTIMAL);
   CALL (SCIPfreeTransform (s));
   REQUIRE (SCIPgetNOrigVars (s) == nv);
   REQUIRE (SCIPgetNOrigConss (s) == nc);
   CALL (SCIPchgVarUb (s, x, 4));
   CALL (SCIPchgVarLb (s, x, 3));
   CALL (SCIPsolve (s));
   REQUIRE (SCIPgetStatus (s) == SCIP_STATUS_OPTIMAL);
   REQUIRE (std::abs (SCIPgetPrimalbound (s) - std::sqrt (3.)) < 1e-5);
   SCIP_Bool feasible;
   CALL (SCIPcheckSolOrig (s, SCIPgetBestSol (s), &feasible, TRUE, TRUE));
   REQUIRE (feasible);
   CALL (SCIPfree (&s));
}
static void
supplied_solution (bool partial)
{
   SCIP *s = solver ();
   auto b = variable (s, "b", 0, 1, true), h = variable (s, "h", 0, 1001, false, 1);
   auto be = atom (s, b);
   auto arg = sum (s, { be }, { -1 }, 2);
   auto inverse = power (s, arg, -1);
   graph (s, inverse, h);
   CALL (SCIPreleaseExpr (s, &inverse));
   CALL (SCIPreleaseExpr (s, &arg));
   CALL (SCIPreleaseExpr (s, &be));
   SCIP_SOL *sol;
   if (partial)
      CALL (SCIPcreatePartialSol (s, &sol, nullptr));
   else
      CALL (SCIPcreateOrigSol (s, &sol, nullptr));
   CALL (SCIPsetSolVal (s, sol, b, 1));
   if (!partial)
      CALL (SCIPsetSolVal (s, sol, h, 1));
   SCIP_Bool stored, feasible;
   CALL (SCIPaddSolFree (s, &sol, &stored));
   REQUIRE (stored);
   int nv = SCIPgetNOrigVars (s);
   CALL (SCIPsetBoolParam (s, "presolving/finitelog/enabled", TRUE));
   CALL (SCIPpresolveFinitelogOriginal (s));
   REQUIRE ((SCIPgetNOrigVars (s) > nv) == !partial);
   if (partial)
      REQUIRE (SCIPsolIsPartial (SCIPgetPartialSols (s)[0]));
   else
      REQUIRE (SCIPgetNSols (s) == 1);
   if (!partial)
      {
         CALL (SCIPcheckSol (s, SCIPgetSols (s)[0], FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
         REQUIRE (feasible);
         REQUIRE (SCIPgetSolVal (s, SCIPgetSols (s)[0], b) == 1);
         REQUIRE (SCIPgetSolVal (s, SCIPgetSols (s)[0], h) == 1);
      }
   CALL (SCIPfree (&s));
}
static void
collect (SCIP *s, SCIP_EXPR *e, std::set<SCIP_VAR *> &aux)
{
   std::string name = SCIPexprhdlrGetName (SCIPexprGetHdlr (e));
   if (name == "pow" && SCIPgetExponentExprPow (e) == .5)
      {
         SCIP_VAR *a = SCIPgetExprAuxVarNonlinear (e);
         if (a)
            aux.insert (a);
      }
   for (int k = 0; k < SCIPexprGetNChildren (e); ++k)
      collect (s, SCIPexprGetChildren (e)[k], aux);
}
static void
root_sharing (const char *path)
{
   SCIP *s = solver ();
   CALL (SCIPreadProb (s, path, nullptr));
   CALL (SCIPsetBoolParam (s, "presolving/finitelog/enabled", TRUE));
   CALL (SCIPpresolveFinitelogOriginal (s));
   std::vector<SCIP_CONS *> source, links;
   auto cs = SCIPgetOrigConss (s);
   int nc = SCIPgetNOrigConss (s);
   for (int k = 0; k < nc; ++k)
      if (std::string (SCIPconshdlrGetName (SCIPconsGetHdlr (cs[k]))) == "nonlinear")
         {
            if (std::string (SCIPconsGetName (cs[k])).find ("finitelog_graph") == 0)
               links.push_back (cs[k]);
            else
               source.push_back (cs[k]);
         }
   REQUIRE (links.size () == 16);
   CALL (SCIPsetLongintParam (s, "limits/nodes", 1));
   CALL (SCIPsetRealParam (s, "limits/time", 30));
   CALL (SCIPsolve (s));
   std::set<SCIP_VAR *> sa, la;
   for (auto c : source)
      {
         SCIP_CONS *t;
         CALL (SCIPgetTransformedCons (s, c, &t));
         if (t)
            collect (s, SCIPgetExprNonlinear (t), sa);
      }
   for (auto c : links)
      {
         SCIP_CONS *t;
         CALL (SCIPgetTransformedCons (s, c, &t));
         if (t)
            collect (s, SCIPgetExprNonlinear (t), la);
      }
   int shared = 0;
   for (auto v : sa)
      if (la.count (v))
         ++shared;
   REQUIRE (shared == 16);
   REQUIRE (SCIPgetDualbound (s) > 5);
   REQUIRE (SCIPgetDualbound (s) <= 8.3 + 1e-6);
   std::cout << "tls4 shared root auxiliaries=" << shared << " bound=" << SCIPgetDualbound (s) << "\n";
   int augmented = SCIPgetNOrigVars (s);
   CALL (SCIPfreeTransform (s));
   int nv = SCIPgetNOrigVars (s);
   REQUIRE (nv < augmented);
   CALL (SCIPpresolveFinitelogOriginal (s));
   REQUIRE (SCIPgetNOrigVars (s) == augmented);
   CALL (SCIPfreeProb (s));
   CALL (SCIPcreateProbBasic (s, "next_problem"));
   auto b = variable (s, "b", 0, 1, true), u = variable (s, "u", 1, 4), h = variable (s, "h", 0, 3);
   linear (s, { u, b }, { 1, -3 }, 1, 1);
   auto ue = atom (s, u);
   auto root = power (s, ue, .5);
   graph (s, root, h);
   check_source_and_lift (s, { { b, 0 }, { u, 1 }, { h, 1 } }, true);
   CALL (SCIPreleaseExpr (s, &root));
   CALL (SCIPreleaseExpr (s, &ue));
   CALL (SCIPfree (&s));
}
static void
native_scaled_binary_polynomial ()
{
   SCIP *s = solver ();
   auto b = variable (s, "b", 0, 1, true), c = variable (s, "c", 0, 1, true);
   auto h = variable (s, "h", 0, 10000);
   auto be = atom (s, b), ce = atom (s, c);
   auto scaled = sum (s, { be }, { 64 });
   auto term = product (s, scaled, ce), squared = power (s, term, 2);
   graph (s, squared, h);
   check_source_and_lift (s, { { b, 0 }, { c, 1 }, { h, 0 } }, false);
   for (auto e : { squared, term, scaled, ce, be }) CALL (SCIPreleaseExpr (s, &e));
   CALL (SCIPfree (&s));
}
// Full solves catch LP reasoning failures that a valid-row lift cannot detect.
static double
quotient_optimum (bool enabled, double cy, double ch)
{
   SCIP *s = solver ();
   auto n = variable (s, "n", 1, 4);
   SCIP_Bool infeasible;
   CALL (SCIPchgVarType (s, n, SCIP_VARTYPE_INTEGER, &infeasible));
   REQUIRE (!infeasible);
   auto y = variable (s, "y", -3, 5, false, cy);
   auto h = variable (s, "h", -100, 100, false, ch);
   auto ne = atom (s, n), ye = atom (s, y);
   auto den = sum (s, { ne }, { 2 }, .5);
   auto inv = power (s, den, -1), ratio = product (s, ye, inv);
   graph (s, ratio, h);
   CALL (SCIPsetBoolParam (s, "presolving/finitelog/enabled", enabled));
   int before = SCIPgetNOrigVars (s);
   if (enabled)
      {
         CALL (SCIPpresolveFinitelogOriginal (s));
         REQUIRE (SCIPgetNOrigVars (s) > before);
      }
   CALL (SCIPsolve (s));
   REQUIRE (SCIPgetStatus (s) == SCIP_STATUS_OPTIMAL);
   double result = SCIPgetPrimalbound (s);
   double expected = 1e100;
   for (int k = 1; k <= 4; ++k)
      for (double v : { -3., 5. })
         expected = std::min (expected, cy * v + ch * v / (.5 + 2 * k));
   REQUIRE (std::fabs (result - expected) < 2e-4);
   for (auto e : { ratio, inv, den, ye, ne }) CALL (SCIPreleaseExpr (s, &e));
   CALL (SCIPfree (&s));
   return result;
}
static void
quotient_full_solves ()
{
   std::mt19937 rng (31);
   for (int k = 0; k < 40; ++k)
      {
         double cy = k == 0 ? -.5 : (int)(rng () % 41) - 20;
         double ch = k == 0 ? 1 : (int)(rng () % 41) - 20;
         REQUIRE (std::fabs (quotient_optimum (false, cy, ch)
                             - quotient_optimum (true, cy, ch)) < 2e-4);
      }
}
static void
budget_refusal ()
{
   SCIP *s = solver ();
   auto b = variable (s, "b", 0, 1, true);
   auto c = variable (s, "c", 0, 1, true);
   linear (s, { b, c }, { 1, 1 }, -SCIPinfinity (s), 1);
   auto be = atom (s, b), ce = atom (s, c);
   // Two choices ensure this reaches interval evaluation rather than the
   // native single-bit-product refusal.
   auto arg = sum (s, { be, ce }, { 1, 3 }, 1);
   std::vector<SCIP_EXPR *> logs;
   for (int i = 0; i < 1600; ++i)
      {
         auto v = variable (s, ("z" + std::to_string (i)).c_str (), 1, 2);
         auto ve = atom (s, v);
         SCIP_EXPR *le;
         CALL (SCIPcreateExprLog (s, &le, ve, nullptr, nullptr));
         logs.push_back (le);
         CALL (SCIPreleaseExpr (s, &ve));
      }
   auto ls = sum (s, logs, std::vector<double> (logs.size (), 1));
   auto out = product (s, arg, ls);
   graph (s, out, variable (s, "out", -1e6, 1e6));
   int nv = SCIPgetNOrigVars (s), nc = SCIPgetNOrigConss (s);
   CALL (SCIPsetBoolParam (s, "presolving/finitelog/enabled", TRUE));
   CALL (SCIPpresolveFinitelogOriginal (s));
   REQUIRE (SCIPgetNOrigVars (s) == nv && SCIPgetNOrigConss (s) == nc);
   for (auto e : logs) CALL (SCIPreleaseExpr (s, &e));
   for (auto e : { out, ls, arg, ce, be }) CALL (SCIPreleaseExpr (s, &e));
   CALL (SCIPfree (&s));
}
// Many valid packing rows must not turn membership lookup into unbudgeted work.
static void
selector_search_budget ()
{
   SCIP *s = solver ();
   std::vector<SCIP_VAR *> bs;
   for (int i = 0; i < 200; ++i)
      bs.push_back (variable (s, ("b" + std::to_string (i)).c_str (), 0, 1, true));
   for (int i = 0; i < 2048; ++i)
      linear (s, { bs[0], bs[1] }, { 1, 1 }, -SCIPinfinity (s), 1);
   for (int i = 0; i < 200; ++i)
      {
         auto b = atom (s, bs[i]);
         auto arg = sum (s, { b }, { 1 }, 1);
         SCIP_EXPR *e;
         CALL (SCIPcreateExprExp (s, &e, arg, nullptr, nullptr));
         graph (s, e, variable (s, ("h" + std::to_string (i)).c_str (), 0, 10));
         for (auto ex : { e, arg, b }) CALL (SCIPreleaseExpr (s, &ex));
      }
   int nv = SCIPgetNOrigVars (s), nc = SCIPgetNOrigConss (s);
   CALL (SCIPsetBoolParam (s, "presolving/finitelog/enabled", TRUE));
   CALL (SCIPpresolveFinitelogOriginal (s));
   REQUIRE (SCIPgetNOrigVars (s) == nv && SCIPgetNOrigConss (s) == nc);
   CALL (SCIPfree (&s));
}
// Equal stored side values are not an equality when either side is inactive
// under SCIP's infinity convention. Both source-row equality consumers require
// haslhs && hasrhs, whose flags are set with SCIPisInfinity before comparison.
static void
infinite_equal_sides (bool nonlinear, double sign)
{
   SCIP *s = solver ();
   double large = sign * 16 * SCIPinfinity (s);
   double coefficient = sign * SCIPinfinity (s) / 4;
   REQUIRE (SCIPisInfinity (s, std::fabs (large)));
   REQUIRE (!SCIPisInfinity (s, 3 * std::fabs (coefficient)));
   auto b = variable (s, "b", 0, 1, true);
   auto u = variable (s, "u", 1, 256);
   auto h = variable (s, "h", 0, 20);
   auto be = atom (s, b), ue = atom (s, u);
   std::vector<double> coefficients = { -3 * coefficient, coefficient };
   if (nonlinear)
      {
         auto body = sum (s, { be, ue }, coefficients);
         SCIP_CONS *c;
         CALL (SCIPcreateConsBasicNonlinear (s, &c, "infinite_sides", body, large, large));
         CALL (SCIPaddCons (s, c));
         CALL (SCIPreleaseCons (s, &c));
         CALL (SCIPreleaseExpr (s, &body));
      }
   else
      linear (s, { b, u }, coefficients, large, large);
   auto root = power (s, ue, .5);
   graph (s, root, h);
   // Only one side is active, so u=128 is accepted at b=0. Treating the
   // equal side values as an equation would falsely force u=64+3b.
   check_source_and_lift (s, { { b, 0 }, { u, 128 }, { h, std::sqrt (128.) } }, false);
   CALL (SCIPreleaseExpr (s, &root));
   CALL (SCIPreleaseExpr (s, &ue));
   CALL (SCIPreleaseExpr (s, &be));
   CALL (SCIPfree (&s));
}
static void
structurally_shared_output ()
{
   SCIP *s = solver ();
   auto b = variable (s, "b", 0, 1, true);
   auto h1 = variable (s, "h1", 0, 1), h2 = variable (s, "h2", 0, 1);
   for (auto h : { h1, h2 })
      {
         auto be = atom (s, b), arg = sum (s, { be }, { 3 }, 1);
         auto inv = power (s, arg, -1);
         graph (s, inv, h);
         for (auto e : { inv, arg, be }) CALL (SCIPreleaseExpr (s, &e));
      }
   check_source_and_lift (s, { { b, 1 }, { h1, .25 }, { h2, .25 } }, true);
   int links = 0;
   auto conss = SCIPgetOrigConss (s);
   for (int k = 0; k < SCIPgetNOrigConss (s); ++k)
      if (std::string (SCIPconsGetName (conss[k])).find ("finitelog_") == 0
          && std::string (SCIPconshdlrGetName (SCIPconsGetHdlr (conss[k]))) == "nonlinear")
         {
            REQUIRE (SCIPgetCoefsExprSum (SCIPgetExprNonlinear (conss[k]))[0] == 1);
            ++links;
         }
   REQUIRE (links == 1);
   REQUIRE (SCIPgetNOrigVars (s) == 4); // b, h1, h2 and one continuous output
   CALL (SCIPfree (&s));
}
static void
inverse_menu_conditioning ()
{
   SCIP *s = solver ();
   auto b = variable (s, "b", 0, 1, true), h = variable (s, "h", 0, 2000);
   auto be = atom (s, b), arg = sum (s, { be }, { .999 }, .001);
   auto inv = power (s, arg, -1);
   graph (s, inv, h);
   check_source_and_lift (s, { { b, 0 }, { h, 1000 } }, false);
   for (auto e : { inv, arg, be }) CALL (SCIPreleaseExpr (s, &e));
   CALL (SCIPfree (&s));
}
// The amplification screen applies to every image type. An exponential menu
// on one bit is admitted when its jump is at most the output coefficient, and
// left native when its band rows carry a selector coefficient over 1000 times
// the output's.
static void
exp_menu_amplification (double rate, bool expectaction)
{
   SCIP *s = solver ();
   auto b = variable (s, "b", 0, 1, true), h = variable (s, "h", 0, 2000);
   auto be = atom (s, b), arg = sum (s, { be }, { rate });
   SCIP_EXPR *ex;
   CALL (SCIPcreateExprExp (s, &ex, arg, nullptr, nullptr));
   graph (s, ex, h);
   check_source_and_lift (s, { { b, 1 }, { h, std::exp (rate) } }, expectaction);
   for (auto e : { ex, arg, be }) CALL (SCIPreleaseExpr (s, &e));
   CALL (SCIPfree (&s));
}
// Repeated inert constraints make one planning round cost over half the work
// budget. Alone, the mild exponential menu fits in one round and installs.
// With a refused steep menu the rebuild continues the same work count, so the
// attempt exceeds the budget and leaves the model unchanged.
static bool
budget_spans_rebuild (int rows, bool refusal)
{
   SCIP *s = solver ();
   auto b = variable (s, "b", 0, 1, true), c = variable (s, "c", 0, 1, true);
   auto h = variable (s, "h", 0, 2000), k = variable (s, "k", 0, 2000);
   auto be = atom (s, b), ce = atom (s, c);
   auto mild = sum (s, { be }, { .5 }), steep = sum (s, { ce }, { std::log (1024.) });
   SCIP_EXPR *e1, *e2;
   CALL (SCIPcreateExprExp (s, &e1, mild, nullptr, nullptr));
   CALL (SCIPcreateExprExp (s, &e2, steep, nullptr, nullptr));
   graph (s, e1, h);
   if (refusal)
      graph (s, e2, k);
   // One shared, inert expression: each constraint is charged a few work
   // units for its visit but no planned memory.
   auto x = variable (s, "x", 0, 1);
   auto xe = atom (s, x);
   SCIP_EXPR *inert;
   CALL (SCIPcreateExprExp (s, &inert, xe, nullptr, nullptr));
   for (int i = 0; i < rows; ++i)
      {
         SCIP_CONS *row;
         CALL (SCIPcreateConsBasicNonlinear (s, &row, "inert", inert, -SCIPinfinity (s), 10));
         CALL (SCIPaddCons (s, row));
         CALL (SCIPreleaseCons (s, &row));
      }
   int nv = SCIPgetNOrigVars (s);
   CALL (SCIPsetBoolParam (s, "presolving/finitelog/enabled", TRUE));
   CALL (SCIPpresolveFinitelogOriginal (s));
   bool acted = SCIPgetNOrigVars (s) > nv;
   for (auto e : { inert, xe, e1, e2, mild, steep, be, ce }) CALL (SCIPreleaseExpr (s, &e));
   CALL (SCIPfree (&s));
   return acted;
}
static void
cancelled_scalar_multiplier ()
{
   SCIP *s = solver ();
   auto b = variable (s, "b", 0, 1, true), x = variable (s, "x", 1, 1);
   auto h = variable (s, "h", 0, 2);
   auto be = atom (s, b), xe = atom (s, x);
   auto plus = sum (s, { xe }, { 1 }, std::ldexp (1., -54));
   auto cancel = sum (s, { plus, xe }, { 1, -1 });
   auto scalar = sum (s, { cancel }, { std::ldexp (1., 54) });
   auto mult = product (s, scalar, be), arg = sum (s, { mult }, { 1 }, 1);
   auto inv = power (s, arg, -1);
   graph (s, inv, h);
   check_source_and_lift (s, { { b, 1 }, { x, 1 }, { h, 1 } }, false);
   for (auto e : { inv, arg, mult, scalar, cancel, plus, xe, be }) CALL (SCIPreleaseExpr (s, &e));
   CALL (SCIPfree (&s));
}
int
main (int argc, char **argv)
{
   if (argc == 3 && std::string (argv[1]) == "--activate")
      {
         SCIP *s = solver ();
         CALL (SCIPreadProb (s, argv[2], nullptr));
         CALL (SCIPsetBoolParam (s, "presolving/finitelog/enabled", TRUE));
         CALL (SCIPpresolveFinitelogOriginal (s));
         CALL (SCIPfree (&s));
         return 0;
      }
   std::cout << "packing upper" << std::endl;
   native_scaled_binary_polynomial ();
   cancelled_scalar_multiplier ();
   structurally_shared_output ();
   inverse_menu_conditioning ();
   exp_menu_amplification (.5, true);
   exp_menu_amplification (std::log (1024.), false);
   // 17000 inert constraints cost about 0.75 of the work budget per round.
   REQUIRE (budget_spans_rebuild (17000, false));
   REQUIRE (!budget_spans_rebuild (17000, true));
   quotient_full_solves ();
   budget_refusal ();
   selector_search_budget ();
   for (bool nonlinear : { false, true })
      for (double sign : { -1., 1. })
         infinite_equal_sides (nonlinear, sign);
   packing (false);
   std::cout << "packing lower" << std::endl;
   packing (true);
   std::cout << "scalar domain" << std::endl;
   scalar (false);
   std::cout << "scalar cancellation" << std::endl;
   scalar (1);
   std::cout << "scalar unsafe graph scale" << std::endl;
   scalar (2);
   std::cout << "product" << std::endl;
   products (false);
   std::cout << "quotient" << std::endl;
   products (true);
   std::cout << "identity products" << std::endl;
   for (int mode = 0; mode < 6; ++mode)
      identity_products (mode);
   std::cout << "refused orientation" << std::endl;
   refused_orientation ();
   std::cout << "quotient singleton" << std::endl;
   quotient_singleton (true);
   quotient_singleton (false);
   unchecked_definition ();
   cancelling_factor ();
   scaled_reciprocal ();
   inverse_menu_refused_solve ();
   supplied_solution (false);
   supplied_solution (true);
   changed_bounds_after_free_transform ();
   root_product_point ();
   implied_integrality ();
   std::cout << "stored rows" << std::endl;
   stored_rows ();
   if (argc == 2)
      root_sharing (argv[1]);
   std::cout << "finite image native contracts passed\n";
   return 0;
}
