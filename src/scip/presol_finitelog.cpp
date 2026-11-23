/** Additive finite-image graph strengthening. Source expressions stay intact. */
#include "scip/presol_finitelog.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_pow.h"
#include "scip/expr_product.h"
#include "scip/expr_sum.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "scip/pub_cons.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"
#include "scip/pub_sol.h"
#include "scip/pub_var.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <boost/rational.hpp>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <limits>
#include <map>
#include <memory>
#include <new>
#include <set>
#include <string>
#include <vector>

using Int = boost::multiprecision::cpp_int;
using Rat = boost::rational<Int>;
namespace
{
const int WORK = 1 << 18;
const int ENTRIES = 4096;
// Largest admitted ratio of another stored coefficient to a graph output's
// coefficient in one row (see Plan::amplified).
const int AMPLIFICATION = 2;
struct Decline
{
};
struct Budget : Decline
{
};
struct Depth
{
   int &depth;
   explicit Depth (int &d) : depth (d)
   {
      if (++depth > 128)
         throw Decline ();
   }
   ~Depth () { --depth; }
};
Rat
absq (const Rat &q)
{
   return q < 0 ? -q : q;
}
Rat
qdouble (double x)
{
   if (!std::isfinite (x))
      throw Decline ();
   if (x == 0)
      return Rat (0);
   int exp;
   double f = std::frexp (x, &exp);
   Int m = static_cast<int64_t> (std::ldexp (f, 53));
   exp -= 53;
   return exp >= 0 ? Rat (m << exp) : Rat (m, Int (1) << -exp);
}
Rat
input (double x)
{
   if (x != 0 && (std::fabs (x) < std::ldexp (1., -200) || std::fabs (x) > std::ldexp (1., 200)))
      throw Decline ();
   return qdouble (x);
}
double
asdouble (const Rat &q)
{
   double f = static_cast<double> (q.numerator ().convert_to<long double> ()
                                   / q.denominator ().convert_to<long double> ());
   if (!std::isfinite (f))
      throw Decline ();
   return f;
}
double
upward (const Rat &q)
{
   double f = asdouble (q);
   for (int k = 0; k < 4; ++k)
      {
         if (qdouble (f) >= q)
            return f;
         f = std::nextafter (f, INFINITY);
      }
   throw Decline ();
}
double
downward (const Rat &q)
{
   return -upward (-q);
}
Rat
sqrtq (const Rat &q, bool up)
{
   if (q < 0)
      throw Decline ();
   double f = std::sqrt (asdouble (q));
   for (int k = 0; k < 4; ++k)
      {
         Rat r = qdouble (f);
         if (up ? r * r >= q : r * r <= q)
            return r;
         f = std::nextafter (f, up ? INFINITY : -INFINITY);
      }
   throw Decline ();
}
Rat
eps ()
{
   return Rat (1, Int (1) << 52);
}
void
guard (const Rat &q)
{
   auto bits = [] (Int a)
      {
         if (a < 0)
            a = -a;
         return a == 0 ? 0 : static_cast<int> (boost::multiprecision::msb (a)) + 1;
      };
   if (bits (q.numerator ()) > 4096 || bits (q.denominator ()) > 4096)
      throw Decline ();
}
Rat
scale (const Rat &m)
{
   Rat v = std::max (Rat (1), absq (m)), s (1);
   while (s < v)
      s *= 2;
   if (s > Rat (Int (1) << 100))
      throw Decline ();
   return s;
}
std::pair<Rat, Rat>
logpoint (Rat x)
{
   if (x <= 0)
      throw Decline ();
   int k = 0;
   while (x < 1)
      {
         x *= 2;
         --k;
      }
   while (x >= 2)
      {
         x /= 2;
         ++k;
      }
   auto series = [] (Rat z)
      {
         Rat power = z, sum = 0;
         for (int j = 0; j < 24; ++j)
            {
               sum += 2 * power / (2 * j + 1);
               power *= z * z;
               guard (sum);
               guard (power);
            }
         Rat tail = 2 * power / (49 * (1 - z * z));
         return std::make_pair (sum, sum + tail);
      };
   // Enclose the series argument on a fixed dyadic grid. Odd input
   // denominators otherwise grow at every power in the exact series.
   Rat z = (x - 1) / (x + 1);
   Int grid = Int (1) << 64;
   Rat lower (z.numerator () * grid / z.denominator (), grid);
   auto r = series (lower);
   // d[2 atanh(z)]/dz <= 9/4 on [0,1/3].
   r.second += Rat (3, grid);
   static const auto two = series (Rat (1, 3));
   if (k >= 0)
      return { r.first + k * two.first, r.second + k * two.second };
   return { r.first + k * two.second, r.second + k * two.first };
}
std::pair<Rat, Rat>
exppoint (Rat x)
{
   bool negative = x < 0;
   if (negative)
      x = -x;
   if (x > 100)
      throw Decline ();
   int squares = 0;
   while (x > Rat (1, 2))
      {
         x /= 2;
         ++squares;
      }
   Rat term = 1, sum = 1;
   for (int k = 1; k <= 32; ++k)
      {
         term = term * x / k;
         sum += term;
         guard (sum);
      }
   Rat tail = 2 * term * x / 33;
   Rat l = qdouble (downward (sum)), u = qdouble (upward (sum + tail));
   for (int k = 0; k < squares; ++k)
      {
         l = qdouble (downward (l * l));
         u = qdouble (upward (u * u));
      }
   return negative ? std::make_pair (Rat (1) / u, Rat (1) / l) : std::make_pair (l, u);
}
std::pair<Rat, Rat>
functionexact (const std::string &name, Rat l, Rat u)
{
   if (name == "identity")
      return { l, u };
   if (name == "sqrt")
      return { sqrtq (l, false), sqrtq (u, true) };
   if (name == "reciprocal")
      {
         if (l <= 0 && u >= 0)
            throw Decline ();
         return { std::min (Rat (1) / l, Rat (1) / u), std::max (Rat (1) / l, Rat (1) / u) };
      }
   if (name == "log")
      {
         // Dyadic outward input endpoints keep the bounded rational series small.
         auto a = logpoint (qdouble (downward (l))), b = logpoint (qdouble (upward (u)));
         return { a.first, b.second };
      }
   if (name == "exp")
      {
         auto a = exppoint (qdouble (downward (l))), b = exppoint (qdouble (upward (u)));
         return { a.first, b.second };
      }
   if (name.compare (0, 5, "power") == 0)
      {
         int p = std::stoi (name.substr (5));
         if (p < -16 || p > 16 || (p < 0 && l <= 0 && u >= 0))
            throw Decline ();
         auto power = [p] (Rat x)
            {
               Rat out = 1;
               for (int k = 0; k < std::abs (p); ++k)
                  {
                     out *= x;
                     guard (out);
                  }
               return p < 0 ? Rat (1) / out : out;
            };
         Rat a = power (l), b = power (u);
         return { p > 0 && p % 2 == 0 && l <= 0 && u >= 0 ? Rat (0) : std::min (a, b), std::max (a, b) };
      }
   throw Decline ();
}
std::pair<Rat, Rat>
evaluateFunction (const std::string &name, Rat l, Rat u)
{
   auto interval = functionexact (name, l, u);
   return { qdouble (downward (interval.first)), qdouble (upward (interval.second)) };
}
struct Affine
{
   Rat constant = 0, magnitude = 0;
   std::map<int, Rat> terms, mags;
   int ops = 0;
   bool valid = true;
};
void
add (Affine &a, const Affine &b, const Rat &c)
{
   a.constant += c * b.constant;
   a.magnitude += absq (c) * b.magnitude;
   if (b.ops >= WORK || a.ops >= WORK - b.ops)
      throw Decline ();
   a.ops += b.ops + 1;
   for (auto &t : b.terms)
      {
         a.terms[t.first] += c * t.second;
         if (a.terms[t.first] == 0)
            a.terms.erase (t.first);
      }
   for (auto &t : b.mags)
      a.mags[t.first] += absq (c) * t.second;
}
struct SourceRow
{
   Affine a;
   Rat lhs = 0, rhs = 0;
   bool haslhs = false, hasrhs = false;
};
struct Image
{
   SCIP_EXPR *argument = nullptr;
   std::vector<Rat> values;
   Rat radius = 0;
   std::vector<int> bits;
   bool encoded = false, base = false;
   // Number of distinct values. An encoded image lists one entry per
   // selector, so bits with equal coefficients repeat a value.
   size_t distinct = 0;
};
struct Row
{
   std::map<int, Rat> terms;
   Rat lo = 0, hi = 0;
   bool haslo = false, hashi = false;
   SCIP_EXPR *block = nullptr; // root expression of the block that planned this row
};
struct Var
{
   Rat lo, hi;
   bool binary;
};
struct Graph
{
   int var;
   SCIP_EXPR *expr;
   Rat factor, pad;
};
struct Group
{
   std::set<int> bits;
   bool exactly;
};
struct ProductLift
{
   int var, selector, factor;
};
struct LinearLift
{
   int var;
   std::map<int, Rat> terms;
};

class Plan
{
 public:
   SCIP *scip;
   std::vector<SCIP_VAR *> original;
   std::map<SCIP_VAR *, int> indices;
   std::map<SCIP_EXPR *, SCIP_EXPR *> representatives;
   std::map<unsigned int, std::vector<std::pair<SCIP_EXPR *, int>>> buckets;
   std::map<std::pair<SCIP_EXPR *, Rat>, int> outputs;
   std::map<SCIP_EXPR *, Affine> affinecache;
   std::vector<SourceRow> sources;
   std::vector<Group> groups;
   std::map<int, std::vector<SourceRow>> definitions;
   std::map<SCIP_EXPR *, Image> images;
   std::set<SCIP_EXPR *> absent, actednodes;
   std::set<std::pair<SCIP_EXPR *, int>> visited;
   std::map<int, Rat> bound;
   std::map<int, int> copies;
   std::map<int, bool> binarycache;
   std::map<std::vector<int>, std::vector<int>> partitions;
   std::map<SCIP_EXPR *, std::vector<int>> valuechoices;
   std::vector<Var> vars;
   std::vector<Row> rows;
   std::vector<Graph> graphs;
   std::vector<Graph> outputlifts;
   std::vector<ProductLift> productlifts;
   std::vector<LinearLift> linearlifts;
   std::vector<SCIP_VAR *> installedvars;
   std::vector<SCIP_CONS *> installedconss;
   int work = 0, entries = 0, blocks = 0, nbinary = 0, depth = 0;
   size_t memory = 0;
   Rat eta, tol;
   const std::set<SCIP_EXPR *> &refused;
   SCIP_EXPR *current = nullptr;
   struct Block
   {
      Plan &p;
      SCIP_EXPR *previous;
      Block (Plan &plan, SCIP_EXPR *e) : p (plan), previous (plan.current) { p.current = e; }
      ~Block () { p.current = previous; }
   };
   // `spent` is the work already charged by earlier rounds of the same attempt.
   Plan (SCIP *s, const std::set<SCIP_EXPR *> &r, int spent = 0)
      : scip (s), work (spent), eta (qdouble (SCIPfeastol (s))), tol (eta), refused (r)
   {
      if (eta < Rat (1, Int (1) << 100) || eta > Rat (1, 1000))
         throw Decline ();
      tick (SCIPgetNOrigVars (s));
      charge (512u * SCIPgetNOrigVars (s));
      original.assign (SCIPgetOrigVars (s), SCIPgetOrigVars (s) + SCIPgetNOrigVars (s));
      for (int i = 0; i < (int)original.size (); ++i)
         indices[original[i]] = i;
   }
   void
   tick (int n = 1)
   {
      if (n < 0 || n > WORK - work)
         throw Budget ();
      work += n;
   }
   std::pair<Rat, Rat>
   function (const std::string &name, Rat l, Rat u)
   {
      // Charge every endpoint evaluation, including interval/product discovery.
      tick (name == "log" || name == "exp" ? 200 : 1);
      return evaluateFunction (name, l, u);
   }
   void
   charge (size_t bytes)
   {
      memory += bytes;
      if (memory > 64u * (1u << 20))
         throw Budget ();
   }
   void
   check (const Affine &a)
   {
      tick ((int)a.terms.size () + 1);
      guard (a.constant);
      guard (a.magnitude);
      for (auto &t : a.terms)
         guard (t.second);
      for (auto &t : a.mags)
         guard (t.second);
   }
   SCIP_EXPR *
   canonical (SCIP_EXPR *e)
   {
      auto found = representatives.find (e);
      if (found != representatives.end ())
         return found->second;
      // Hashing and comparison walk the source tree; charge those walks too.
      int size = 0;
      std::vector<std::pair<SCIP_EXPR *, int>> pending{ { e, 1 } };
      while (!pending.empty ())
         {
            auto item = pending.back ();
            pending.pop_back ();
            if (item.second > 128) throw Budget ();
            // Comparisons recurse through repeated children, so charge the
            // expanded tree rather than only distinct DAG nodes.
            int n = SCIPexprGetNChildren (item.first);
            tick (n + 1);
            size += n + 1;
            auto children = SCIPexprGetChildren (item.first);
            for (int k = 0; k < n; ++k) pending.push_back ({ children[k], item.second + 1 });
         }
      unsigned int hash;
      if (SCIPhashExpr (scip, e, &hash) != SCIP_OKAY) throw Decline ();
      auto &bucket = buckets[hash];
      for (auto &candidate : bucket)
         {
            tick (size + candidate.second);
            if (SCIPcompareExpr (scip, e, candidate.first) == 0)
               {
                  charge (64);
                  representatives[e] = candidate.first;
                  return candidate.first;
               }
         }
      charge (128);
      bucket.push_back ({ e, size });
      representatives[e] = e;
      return e;
   }
   Affine
   affine (SCIP_EXPR *e)
   {
      e = canonical (e);
      Depth nesting (depth);
      tick ();
      auto found = affinecache.find (e);
      if (found != affinecache.end ())
         return found->second;
      Affine a;
      const char *name = SCIPexprhdlrGetName (SCIPexprGetHdlr (e));
      auto children = SCIPexprGetChildren (e);
      int n = SCIPexprGetNChildren (e);
      if (std::string (name) == "var")
         {
            auto it = indices.find (SCIPgetVarExprVar (e));
            if (it == indices.end ())
               throw Decline ();
            a.terms[it->second] = 1;
            a.mags[it->second] = 1;
         }
      else if (std::string (name) == "val")
         {
            a.constant = input (SCIPgetValueExprValue (e));
            a.magnitude = absq (a.constant);
         }
      else if (std::string (name) == "sum")
         {
            a.constant = input (SCIPgetConstantExprSum (e));
            a.magnitude = absq (a.constant);
            double *coefs = SCIPgetCoefsExprSum (e);
            for (int k = 0; k < n; ++k)
               {
                  Affine b = affine (children[k]);
                  if (!b.valid)
                     {
                        a.valid = false;
                        break;
                     }
                  add (a, b, input (coefs[k]));
               }
         }
      else if (std::string (name) == "prod")
         {
            Rat c = input (SCIPgetCoefExprProduct (e));
            Affine variable;
            bool have = false;
            for (int k = 0; k < n; ++k)
               {
                  Affine b = affine (children[k]);
                  if (!b.valid || (!b.terms.empty () && have))
                     {
                        a.valid = false;
                        break;
                     }
                  if (b.terms.empty ())
                     {
                        if (!b.mags.empty () || b.magnitude != absq (b.constant))
                           {
                              a.valid = false;
                              break;
                           }
                        c *= b.constant;
                     }
                  else
                     {
                        variable = b;
                        have = true;
                     }
               }
            if (a.valid)
               {
                  if (have)
                     add (a, variable, c);
                  else
                     {
                        a.constant = c;
                        a.magnitude = absq (c);
                     }
               }
         }
      else
         a.valid = false;
      if (a.valid)
         check (a);
      charge (256 + 2048 * (a.terms.size () + a.mags.size ()));
      affinecache.emplace (e, a);
      return a;
   }
   std::pair<Rat, Rat>
   bounds (int j)
   {
      Rat l = input (SCIPvarGetLbOriginal (original[j])), u = input (SCIPvarGetUbOriginal (original[j]));
      if (SCIPisInfinity (scip, std::fabs (asdouble (l))) || SCIPisInfinity (scip, std::fabs (asdouble (u))))
         throw Decline ();
      Rat d = 2 * tol * std::max (Rat (1), std::max (absq (l), absq (u))) / (1 - tol);
      return { l - d, u + d };
   }
   bool
   binary (int j)
   {
      auto old = binarycache.find (j);
      if (old != binarycache.end ())
         return old->second;
      bool ok = false;
      if (SCIPvarIsNonimpliedIntegral (original[j]))
         try
            {
               auto b = bounds (j);
               ok = b.first - eta > -1 && b.first - eta <= 0 && b.second + eta >= 1 && b.second + eta < 2;
            }
         catch (const Budget &) { throw; }
         catch (Decline &)
            {
            }
      binarycache[j] = ok;
      return ok;
   }
   Rat
   mag (int j)
   {
      auto it = bound.find (j);
      if (it != bound.end ())
         return it->second;
      auto b = bounds (j);
      return std::max (absq (b.first), absq (b.second));
   }
   Rat
   kappa (const Affine &a)
   {
      int n = 2 * a.ops + (int)a.terms.size () + 2;
      Rat g = n * eps () / (1 - n * eps ());
      return 2 * tol + 4 * g;
   }
   int
   degree (SCIP_EXPR *e, std::map<SCIP_EXPR *, int> &cache)
   {
      Depth nesting (depth);
      tick ();
      auto found = cache.find (e);
      if (found != cache.end ())
         return found->second;
      std::string name = SCIPexprhdlrGetName (SCIPexprGetHdlr (e));
      auto cs = SCIPexprGetChildren (e);
      int n = SCIPexprGetNChildren (e), d = -1;
      if (name == "val")
         d = 0;
      else if (name == "var")
         d = 1;
      else if (name == "sum" || name == "prod")
         {
            d = 0;
            for (int k = 0; k < n; ++k)
               {
                  int c = degree (cs[k], cache);
                  if (c < 0)
                     {
                        d = -1;
                        break;
                     }
                  d = name == "sum" ? std::max (d, c) : std::min (3, d + c);
               }
         }
      else if (name == "pow" && n == 1)
         {
            double p = SCIPgetExponentExprPow (e);
            int c = degree (cs[0], cache);
            if (c >= 0 && p >= 0 && p == std::floor (p))
               d = p == 0 || c == 0 ? 0 : p > 2 ? 3 : std::min (3, c * (int)p);
         }
      charge (128);
      cache[e] = d;
      return d;
   }
   bool
   nativequadratic ()
   {
      std::map<SCIP_EXPR *, int> cache;
      auto cs = SCIPgetOrigConss (scip);
      for (int k = 0; k < SCIPgetNOrigConss (scip); ++k)
         {
            tick ();
            std::string h = SCIPconshdlrGetName (SCIPconsGetHdlr (cs[k]));
            if (h == "linear")
               continue;
            if (h != "nonlinear")
               return false;
            int d = degree (SCIPgetExprNonlinear (cs[k]), cache);
            if (d < 0 || d > 2)
               return false;
         }
      return true;
   }
   void
   index ()
   {
      auto conss = SCIPgetOrigConss (scip);
      int nc = SCIPgetNOrigConss (scip);
      for (int c = 0; c < nc; ++c)
         {
            tick ();
            if (!SCIPconsIsChecked (conss[c]) || SCIPconsIsLocal (conss[c])
                || SCIPconsIsModifiable (conss[c]))
               continue;
            SourceRow row;
            std::string h = SCIPconshdlrGetName (SCIPconsGetHdlr (conss[c]));
            double l, u;
            if (h == "linear")
               {
                  int n = SCIPgetNVarsLinear (scip, conss[c]);
                  auto vs = SCIPgetVarsLinear (scip, conss[c]);
                  auto as = SCIPgetValsLinear (scip, conss[c]);
                  tick (n);
                  for (int k = 0; k < n; ++k)
                     {
                        auto it = indices.find (vs[k]);
                        if (it == indices.end ())
                           throw Decline ();
                        Rat a = input (as[k]);
                        row.a.terms[it->second] += a;
                        row.a.mags[it->second] += absq (a);
                     }
                  row.a.ops = 2 * n;
                  l = SCIPgetLhsLinear (scip, conss[c]);
                  u = SCIPgetRhsLinear (scip, conss[c]);
               }
            else if (h == "nonlinear")
               {
                  row.a = affine (SCIPgetExprNonlinear (conss[c]));
                  if (!row.a.valid)
                     continue;
                  l = SCIPgetLhsNonlinear (conss[c]);
                  u = SCIPgetRhsNonlinear (conss[c]);
               }
            else
               continue;
            if (!SCIPisInfinity (scip, -l))
               {
                  row.lhs = input (l);
                  row.haslhs = true;
               }
            if (!SCIPisInfinity (scip, u))
               {
                  row.rhs = input (u);
                  row.hasrhs = true;
               }
            charge (2048u * (row.a.terms.size () + 1));
            sources.push_back (row);
         }
      for (auto &row : sources)
         {
            if (row.a.terms.empty ())
               continue;
            bool allbin = true;
            Rat coef = row.a.terms.begin ()->second;
            for (auto &t : row.a.terms)
               if (!binary (t.first) || t.second != coef)
                  allbin = false;
            if (allbin && coef != 0)
               {
                  bool up = coef > 0;
                  Rat c = absq (coef);
                  bool has = up ? row.hasrhs : row.haslhs;
                  Rat side = up ? row.rhs - row.a.constant : row.a.constant - row.lhs;
                  if (has && side == c)
                     {
                        Rat m = row.a.magnitude + absq (up ? row.rhs : row.lhs);
                        for (auto &t : row.a.mags)
                           m += t.second * mag (t.first);
                        Rat rho = kappa (row.a) * std::max (Rat (1), m);
                        if (c * (1 - (int)row.a.terms.size () * eta) > rho)
                           {
                              Group g;
                              for (auto &t : row.a.terms)
                                 g.bits.insert (t.first);
                              g.exactly = row.haslhs && row.hasrhs && row.lhs == row.rhs;
                              groups.push_back (g);
                           }
                     }
               }
            if (row.haslhs && row.hasrhs && row.lhs == row.rhs)
               {
                  std::vector<int> nonbinary;
                  for (auto &t : row.a.terms)
                     if (!binary (t.first))
                        nonbinary.push_back (t.first);
                  if (nonbinary.size () == 1)
                     definitions[nonbinary[0]].push_back (row);
               }
         }
   }
   bool
   encoded (SCIP_EXPR *e, const Affine &a, Image &im)
   {
      if (a.terms.empty ())
         return false;
      tick (a.terms.size () + 1);
      std::set<int> bs;
      for (auto &t : a.terms)
         {
            if (!binary (t.first))
               return false;
            bs.insert (t.first);
         }
      bool found = false, exactly = false;
      size_t size = std::numeric_limits<size_t>::max ();
      for (auto &g : groups)
         {
            tick (g.bits.size () + bs.size () + 1);
            if (std::includes (g.bits.begin (), g.bits.end (), bs.begin (), bs.end ()) && g.bits.size () < size)
               {
                  found = true;
                  size = g.bits.size ();
                  exactly = g.exactly && g.bits == bs;
               }
         }
      if (bs.size () == 1 && !found)
         {
            found = true;
            exactly = false;
         }
      if (!found)
         return false;
      im.argument = e;
      im.encoded = true;
      im.base = !exactly;
      if (im.base)
         im.values.push_back (a.constant);
      for (auto &t : a.terms)
         {
            im.bits.push_back (t.first);
            im.values.push_back (a.constant + t.second);
            im.radius += absq (t.second) * eta;
         }
      return true;
   }
   Image *
   image (SCIP_EXPR *e)
   {
      e = canonical (e);
      tick ();
      auto it = images.find (e);
      if (it != images.end ())
         return &it->second;
      if (absent.count (e))
         return nullptr;
      std::vector<Image> candidates;
      Affine a = affine (e);
      Image im;
      if (a.valid)
         {
            if (encoded (e, a, im))
               candidates.push_back (im);
            bool ints = !a.terms.empty ();
            for (auto &t : a.terms)
               if (!SCIPvarIsNonimpliedIntegral (original[t.first]))
                  ints = false;
            if (ints)
               {
                  std::set<Rat> vals{ a.constant };
                  Rat delta = 0;
                  bool done = true;
                  for (auto &t : a.terms)
                     {
                        try
                           {
                              auto b = bounds (t.first);
                              if (std::max (absq (b.first), absq (b.second)) > Rat (Int (1) << 52))
                                 {
                                    done = false;
                                    break;
                                 }
                              long long l = (long long)std::ceil (downward (b.first - eta)),
                                        u = (long long)std::floor (upward (b.second + eta));
                              if ((u - l + 1) * (long long)vals.size () > WORK - work)
                                 throw Budget ();
                              if (u < l || u - l >= ENTRIES)
                                 {
                                    done = false;
                                    break;
                                 }
                              tick ((int)((u - l + 1) * vals.size ()));
                              std::set<Rat> next;
                              for (auto &v : vals)
                                 for (long long k = l; k <= u; ++k)
                                    {
                                       next.insert (v + t.second * k);
                                       if (next.size () > ENTRIES)
                                          throw Decline ();
                                    }
                              if (next.size () > ENTRIES)
                                 {
                                    done = false;
                                    break;
                                 }
                              vals.swap (next);
                              delta += absq (t.second) * eta;
                           }
                        catch (const Budget &) { throw; }
                        catch (Decline &)
                           {
                              done = false;
                              break;
                           }
                     }
                  if (done)
                     {
                        Image b;
                        b.argument = e;
                        b.values.assign (vals.begin (), vals.end ());
                        b.radius = delta;
                        candidates.push_back (b);
                     }
               }
         }
      if (a.valid && a.constant == 0 && a.terms.size () == 1 && a.terms.begin ()->second == 1)
         {
            int j = a.terms.begin ()->first;
            for (auto &row : definitions[j])
               {
                  Rat alpha = row.a.terms.at (j);
                  Affine b;
                  b.constant = (row.lhs - row.a.constant) / alpha;
                  for (auto &t : row.a.terms)
                     if (t.first != j)
                        b.terms[t.first] = -t.second / alpha;
                  Image d;
                  if (!encoded (e, b, d))
                     continue;
                  Rat rest = row.a.magnitude + absq (row.lhs), natural = absq (row.a.constant - row.lhs);
                  for (auto &t : row.a.mags)
                     if (t.first != j)
                        rest += t.second * mag (t.first);
                  for (auto &t : row.a.terms)
                     if (t.first != j)
                        natural += absq (t.second) * mag (t.first);
                  Rat k = kappa (row.a), mj = row.a.mags.at (j), denom = absq (alpha) - k * mj;
                  if (denom <= 0)
                     continue;
                  Rat ub = (natural + k * std::max (Rat (1), rest)) / denom;
                  if (ub > Rat (Int (1) << 100))
                     continue;
                  Rat rho = k * (std::max (Rat (1), rest) + mj * ub);
                  d.radius += rho / absq (alpha);
                  bound[j] = std::max (bound[j], ub);
                  candidates.push_back (d);
               }
         }
      if (candidates.empty ())
         {
            absent.insert (e);
            return nullptr;
         }
      auto best = std::min_element (candidates.begin (), candidates.end (),
                                    [] (const Image &x, const Image &y)
                                       {
                                          return x.values.size () != y.values.size ()
                                                     ? x.values.size () < y.values.size ()
                                                     : x.encoded > y.encoded;
                                       });
      Rat m = 1;
      for (auto &v : best->values)
         m = std::max (m, absq (v));
      if (a.valid && a.ops > 0)
         {
            Rat envelope = a.magnitude;
            for (auto &t : a.mags)
               envelope += t.second * mag (t.first);
            int n = 2 * a.ops + (int)a.terms.size () + 2;
            best->radius += n * eps () / (1 - n * eps ()) * envelope;
         }
      best->radius += 128 * eps () * m;
      if (best->radius > m)
         {
            absent.insert (e);
            return nullptr;
         }
      tick ((int)best->values.size ());
      best->distinct = std::set<Rat> (best->values.begin (), best->values.end ()).size ();
      return &images.emplace (e, *best).first->second;
   }
   int
   newvar (Rat l, Rat u, bool bin = false)
   {
      tick ();
      if (vars.size () >= 16384 || (bin && nbinary >= 4096) || l > u
          || std::max (absq (l), absq (u)) > Rat (Int (1) << 100))
         throw Decline ();
      charge (1024);
      int j = (int)(original.size () + vars.size ());
      vars.push_back ({ l, u, bin });
      bound[j] = std::max (absq (l), absq (u));
      if (bin)
         ++nbinary;
      return j;
   }
   void
   row (std::map<int, Rat> a, bool hl, Rat l, bool hu, Rat u)
   {
      for (auto it = a.begin (); it != a.end ();)
         if (it->second == 0)
            it = a.erase (it);
         else
            ++it;
      tick ((int)a.size () + 1);
      if (rows.size () >= 65536)
         throw Decline ();
      // Form integer rows before SCIP's constraint/LP cleanup. A coefficient
      // is not safe merely because its initial conversion was outward/exact.
      Rat R = 1;
      for (auto &t : a)
         R = std::max (R, absq (t.second));
      R = scale (R);
      Rat threshold = 32 * qdouble (std::max (SCIPepsilon (scip), SCIPsumepsilon (scip)));
      const Int D = Int (1) << 24;
      std::map<int, Rat> prepared;
      Rat movement = 0;
      for (auto &t : a)
         {
            guard (t.second);
            Rat normalized = t.second / R, stored = 0;
            if (absq (normalized) < threshold)
               {
                  if (t.first < (int)original.size ())
                     {
                        SCIP_VAR *x = original[t.first];
                        if (SCIPisInfinity (scip, -SCIPvarGetLbOriginal (x))
                            || SCIPisInfinity (scip, SCIPvarGetUbOriginal (x)))
                           throw Decline ();
                     }
               }
            else
               {
                  Int numerator = normalized.numerator () * D, denominator = normalized.denominator ();
                  bool negative = numerator < 0;
                  if (negative)
                     numerator = -numerator;
                  Int rounded = (2 * numerator + denominator) / (2 * denominator);
                  stored = Rat (negative ? -rounded : rounded, D);
               }
            movement += absq (normalized - stored) * mag (t.first);
            guard (movement);
            if (stored != 0)
               prepared[t.first] = stored * Rat (D);
         }
      Int gcd = 0;
      for (auto &t : prepared)
         gcd = boost::integer::gcd (gcd, Int (boost::multiprecision::abs (t.second.numerator ())));
      if (gcd == 0)
         gcd = 1;
      Rat rowfactor = Rat (D, gcd), m = 0;
      for (auto &t : prepared)
         {
            t.second /= Rat (gcd);
            m += absq (t.second) * mag (t.first);
            guard (m);
         }
      if (m >= qdouble (SCIPinfinity (scip)) / 16)
         throw Decline ();
      Rat error = movement * rowfactor + 128 * ((int)prepared.size () + 2) * eps () * std::max (Rat (1), m);
      guard (error);
      charge (2048 * (prepared.size () + 1));
      Row r;
      r.block = current;
      r.terms = std::move (prepared);
      r.haslo = hl;
      r.hashi = hu;
      r.lo = l / R * rowfactor - error;
      r.hi = u / R * rowfactor + error;
      guard (r.lo);
      guard (r.hi);
      // Exact binary rescaling preserves the certificate while avoiding large
      // LP coefficients. Modifiable rows bypass SCIP's own normalization.
      Rat largest = 1;
      for (auto &t : r.terms)
         largest = std::max (largest, absq (t.second));
      Rat divisor = scale (largest);
      for (auto &t : r.terms)
         t.second /= divisor;
      r.lo /= divisor;
      r.hi /= divisor;
      rows.push_back (std::move (r));
   }
   void
   equal (std::map<int, Rat> a, Rat v, Rat error = Rat (0))
   {
      row (std::move (a), true, v - error, true, v + error);
   }
   std::vector<int>
   choices (Image &im)
   {
      auto seen = valuechoices.find (im.argument);
      if (seen != valuechoices.end ())
         return seen->second;
      std::vector<int> ps, key = im.bits;
      key.push_back (im.base ? -1 : -2);
      auto it = partitions.find (key);
      if (im.encoded && it != partitions.end ())
         ps = it->second;
      else
         {
            entries += (int)im.values.size ();
            if (entries > ENTRIES)
               throw Decline ();
            if (im.encoded)
               {
                  if (im.base)
                     ps.push_back (newvar (0, 1, true));
                  for (int j : im.bits)
                     {
                        if (!copies.count (j))
                           {
                              int q = newvar (0, 1, true);
                              copies[j] = q;
                              equal ({ { j, 1 }, { q, -1 } }, 0, eta);
                           }
                        ps.push_back (copies.at (j));
                     }
               }
            else
               for (size_t k = 0; k < im.values.size (); ++k)
                  ps.push_back (newvar (0, 1, true));
            std::map<int, Rat> sum;
            for (int p : ps)
               sum[p] = 1;
            equal (sum, 1);
            if (im.encoded)
               partitions[key] = ps;
         }
      Affine a = affine (im.argument);
      if (!a.valid)
         throw Decline ();
      auto terms = a.terms;
      for (size_t k = 0; k < ps.size (); ++k)
         terms[ps[k]] -= im.values[k];
      equal (terms, -a.constant, im.radius);
      valuechoices[im.argument] = ps;
      return ps;
   }
   int
   graph (SCIP_EXPR *e, Rat lo, Rat hi, Rat s)
   {
      e = canonical (e);
      auto key = std::make_pair (e, s);
      auto existing = outputs.find (key);
      if (existing != outputs.end ()) return existing->second;
      Rat minimum = 32 * qdouble (std::max (SCIPepsilon (scip), SCIPsumepsilon (scip)));
      if (Rat (1) / s < minimum)
         throw Decline ();
      Rat pad = 256 * eps () * std::max (Rat (1), std::max (absq (lo / s), absq (hi / s)));
      int h = newvar (lo / s - pad, hi / s + pad);
      charge (128);
      outputlifts.push_back ({ h, e, 1 / s, pad });
      auto a = affine (e);
      if (a.valid)
         {
            // Affine links must use the protected linear-constraint path:
            // a nonlinear-to-linear conversion could otherwise discard terms.
            Rat envelope = a.magnitude;
            for (auto &t : a.mags)
               envelope += t.second * mag (t.first);
            int n = 2 * a.ops + (int)a.terms.size () + 2;
            Rat error = n * eps () / (1 - n * eps ()) * envelope;
            std::map<int, Rat> terms;
            for (auto &t : a.terms)
               terms[t.first] = -t.second;
            terms[h] = s;
            equal (terms, a.constant, s * pad + error);
         }
      else
         graphs.push_back ({ h, e, 1 / s, pad });
      outputs[key] = h;
      return h;
   }
   std::vector<int>
   partition (const std::vector<int> &ps, int t, Rat lo, Rat hi)
   {
      if (std::max (absq (lo), absq (hi)) * eta > tol)
         throw Decline ();
      std::vector<int> zs;
      std::map<int, Rat> sum{ { t, -1 } };
      for (int p : ps)
         {
            int z = newvar (std::min (Rat (0), lo), std::max (Rat (0), hi));
            productlifts.push_back ({ z, p, t });
            zs.push_back (z);
            sum[z] = 1;
            row ({ { z, 1 }, { p, -lo } }, true, 0, false, 0);
            row ({ { z, 1 }, { p, -hi } }, false, 0, true, 0);
         }
      equal (sum, 0);
      return zs;
   }
   bool
   rootproduct (SCIP_EXPR *e, SCIP_EXPR *arg)
   {
      Block owner (*this, e);
      if (std::string (SCIPexprhdlrGetName (SCIPexprGetHdlr (arg))) != "prod"
          || SCIPexprGetNChildren (arg) != 2 || SCIPgetCoefExprProduct (arg) != 1)
         return false;
      auto c = SCIPexprGetChildren (arg);
      Image *a = image (c[0]);
      Image *b = image (c[1]);
      if (!a || !b)
         return false;
      std::vector<Rat> ra, rb;
      Rat ea = 0, eb = 0;
      auto roots = [this] (Image &im, std::vector<Rat> &rs, Rat &err)
         {
            for (auto &v : im.values)
               {
                  if (v - im.radius < 0)
                     return false;
                  Int n = sqrt (v.numerator ()), d = sqrt (v.denominator ());
                  if (n * n != v.numerator () || d * d != v.denominator ())
                     return false;
                  Rat r (n, d);
                  rs.push_back (r);
                  auto band = function ("sqrt", v - im.radius, v + im.radius);
                  err = std::max (err, std::max (r - band.first, band.second - r));
               }
            return true;
         };
      if (!roots (*a, ra, ea) || !roots (*b, rb, eb))
         return false;
      if (a->values.size () > b->values.size ())
         {
            std::swap (a, b);
            ra.swap (rb);
            std::swap (ea, eb);
         }
      Rat am = *std::max_element (ra.begin (), ra.end ()), bm = *std::max_element (rb.begin (), rb.end ());
      Rat A = scale (am), B = scale (bm);
      auto pa = choices (*a), pb = choices (*b);
      Rat tl = *std::min_element (rb.begin (), rb.end ()) / B, tu = bm / B;
      int t = newvar (tl, tu);
      std::map<int, Rat> tr{ { t, 1 } };
      for (size_t k = 0; k < pb.size (); ++k)
         tr[pb[k]] -= rb[k] / B;
      std::map<int, Rat> nominal;
      for (size_t k = 0; k < pb.size (); ++k)
         nominal[pb[k]] += rb[k] / B;
      charge (1024 * nominal.size ());
      linearlifts.push_back ({ t, nominal });
      equal (tr, 0);
      auto zs = partition (pa, t, tl, tu);
      Rat error = (am * eb + bm * ea + ea * eb) / (A * B);
      auto output = function ("sqrt", (*std::min_element (a->values.begin (), a->values.end ()) - a->radius)
                          * (*std::min_element (b->values.begin (), b->values.end ()) - b->radius),
                     (*std::max_element (a->values.begin (), a->values.end ()) + a->radius)
                          * (*std::max_element (b->values.begin (), b->values.end ()) + b->radius));
      Rat lo = output.first, hi = output.second;
      int h = graph (e, lo, hi, A * B);
      std::map<int, Rat> out{ { h, 1 } };
      for (size_t k = 0; k < zs.size (); ++k)
         out[zs[k]] -= ra[k] / A;
      equal (out, 0, error);
      actednodes.insert (e);
      ++blocks;
      return true;
   }
   bool
   univariate (SCIP_EXPR *e, SCIP_EXPR *arg, const std::string &kind, int direction = 0)
   {
      Block owner (*this, e);
      Image *im = image (arg);
      if (!im || im->distinct < 2)
         return false;
      // A graph equality would conceal the native convex unary occurrence.
      int curvature = kind == "sqrt" || kind == "log" ? -1 : kind == "exp" ? 1 : 0;
      if (kind == "reciprocal" || kind.compare (0, 5, "power") == 0)
         {
            int p = kind == "reciprocal" ? -1 : std::stoi (kind.substr (5));
            Rat lo = *std::min_element (im->values.begin (), im->values.end ()) - im->radius;
            Rat hi = *std::max_element (im->values.begin (), im->values.end ()) + im->radius;
            if (p > 1 && p % 2 == 0)
               curvature = 1;
            else if (lo > 0)
               curvature = 1;
            else if (hi < 0)
               curvature = p % 2 == 0 ? 1 : -1;
         }
      if (direction && direction == curvature)
         return false;
      std::vector<std::pair<Rat, Rat>> bands;
      Rat lo, hi;
      bool first = true;
      for (auto &v : im->values)
         {
            Rat l = v - im->radius, u = v + im->radius;
            std::pair<Rat, Rat> f;
            if ((kind == "sqrt" && l < 0) || (kind == "log" && l <= 0)
                || (kind == "reciprocal" && l <= 0 && u >= 0))
               return false;
            try
               {
                  f = function (kind, l, u);
               }
            catch (const Budget &) { throw; }
            catch (Decline &)
               {
                  return false;
               }
            if (first)
               {
                  lo = f.first;
                  hi = f.second;
                  first = false;
               }
            else
               {
                  lo = std::min (lo, f.first);
                  hi = std::max (hi, f.second);
               }
            bands.push_back (f);
         }
      Rat S = scale (std::max (absq (lo), absq (hi)));
      bool useful = false;
      for (auto &b : bands)
         if (b.second - b.first < hi - lo - 1024 * eps () * S)
            useful = true;
      if (!useful)
         return false;
      // Keep a unary graph in the source atom's units. Scaled links can
      // destabilize native root cuts even with well-conditioned linear bands.
      Rat minimum = 32 * qdouble (std::max (SCIPepsilon (scip), SCIPsumepsilon (scip)));
      if (Rat (1) / S < minimum)
         return false; // retain the output column through stored-row cleanup
      S = 1;
      if (im->encoded)
         {
            // Unary bands need no disaggregated products. Use original bits
            // and pay their distance from canonical choices in each side.
            Rat lowerbase = bands[0].first, upperbase = bands[0].second;
            Rat lowererror = 0, uppererror = 0, largest = 1;
            for (size_t i = 0; i < im->bits.size (); ++i)
               {
                  size_t k = i + (im->base ? 1 : 0);
                  largest = std::max (largest, absq (bands[k].first - lowerbase));
                  largest = std::max (largest, absq (bands[k].second - upperbase));
               }
            if (Rat (1) / scale (largest) < minimum) return false;
            int h = graph (e, lo, hi, S);
            std::map<int, Rat> lower{ { h, 1 } }, upper{ { h, 1 } };
            for (size_t i = 0; i < im->bits.size (); ++i)
               {
                  size_t k = i + (im->base ? 1 : 0);
                  Rat l = bands[k].first - lowerbase, u = bands[k].second - upperbase;
                  lower[im->bits[i]] -= l;
                  upper[im->bits[i]] -= u;
                  lowererror += eta * absq (l);
                  uppererror += eta * absq (u);
               }
            row (lower, true, lowerbase - lowererror, false, 0);
            row (upper, false, 0, true, upperbase + uppererror);
            actednodes.insert (e);
            ++blocks;
            return true;
         }
      auto ps = choices (*im);
      int h = graph (e, lo, hi, S);
      std::map<int, Rat> lower{ { h, 1 } }, upper{ { h, 1 } };
      for (size_t k = 0; k < ps.size (); ++k)
         {
            lower[ps[k]] -= bands[k].first / S;
            upper[ps[k]] -= bands[k].second / S;
         }
      row (lower, true, 0, false, 0);
      row (upper, false, 0, true, 0);
      actednodes.insert (e);
      ++blocks;
      return true;
   }
   std::pair<Rat, Rat>
   rounded (const Rat &l, const Rat &u, bool accepted)
   {
      if (!accepted)
         return { l, u };
      Rat lo = qdouble (std::nextafter (downward (l), -INFINITY));
      Rat hi = qdouble (std::nextafter (upward (u), INFINITY));
      guard (lo);
      guard (hi);
      return { lo, hi };
   }
   std::pair<Rat, Rat>
   interval (SCIP_EXPR *e, bool accepted = true)
   {
      Depth nesting (depth);
      tick ();
      std::string name = SCIPexprhdlrGetName (SCIPexprGetHdlr (e));
      auto cs = SCIPexprGetChildren (e);
      int n = SCIPexprGetNChildren (e);
      if (name == "var")
         {
            int j = indices.at (SCIPgetVarExprVar (e));
            if (!accepted)
               return { input (SCIPvarGetLbOriginal (original[j])),
                        input (SCIPvarGetUbOriginal (original[j])) };
            try
               {
                  return bounds (j);
               }
            catch (const Budget &) { throw; }
            catch (Decline &)
               {
                  Image *im = image (e);
                  if (!im)
                     throw;
                  return { *std::min_element (im->values.begin (), im->values.end ()) - im->radius,
                           *std::max_element (im->values.begin (), im->values.end ()) + im->radius };
               }
         }
      if (name == "val")
         {
            Rat v = input (SCIPgetValueExprValue (e));
            return { v, v };
         }
      if (name == "sum")
         {
            Rat l = input (SCIPgetConstantExprSum (e)), u = l;
            auto as = SCIPgetCoefsExprSum (e);
            for (int k = 0; k < n; ++k)
               {
                  auto b = interval (cs[k], accepted);
                  Rat a = input (as[k]);
                  if (a < 0)
                     std::swap (b.first, b.second);
                  auto term = rounded (a * b.first, a * b.second, accepted);
                  auto total = rounded (l + term.first, u + term.second, accepted);
                  l = total.first;
                  u = total.second;
               }
            return { l, u };
         }
      if (name == "prod")
         {
            Rat l = input (SCIPgetCoefExprProduct (e)), u = l;
            for (int k = 0; k < n; ++k)
               {
                  auto b = interval (cs[k], accepted);
                  std::vector<Rat> v{ l * b.first, l * b.second, u * b.first, u * b.second };
                  auto bnd = rounded (*std::min_element (v.begin (), v.end ()),
                                      *std::max_element (v.begin (), v.end ()), accepted);
                  l = bnd.first;
                  u = bnd.second;
                  if (std::max (absq (l), absq (u)) > Rat (Int (1) << 100))
                     throw Decline ();
               }
            return { l, u };
         }
      if (n == 1 && (name == "log" || name == "exp" || name == "pow"))
         {
            auto b = interval (cs[0], accepted);
            std::string kind = name;
            if (name == "pow")
               {
                  double p = SCIPgetExponentExprPow (e);
                  if (p != .5 && p != -1)
                     throw Decline ();
                  kind = p == .5 ? "sqrt" : "reciprocal";
               }
            auto f = function (kind, b.first, b.second);
            if (accepted)
               {
                  Rat pad = 256 * eps () * std::max (Rat (1), std::max (absq (f.first), absq (f.second)));
                  f.first -= pad;
                  f.second += pad;
               }
            return rounded (f.first, f.second, accepted);
         }
      throw Decline ();
   }
   bool
   quotient (SCIP_EXPR *e, SCIP_EXPR *numerator, SCIP_EXPR *denominator)
   {
      Block owner (*this, e);
      Image *im = image (denominator);
      if (!im || im->distinct < 2)
         return false;
      std::pair<Rat, Rat> n;
      std::vector<Rat> vals;
      try
         {
            n = interval (numerator);
            for (auto &v : im->values)
               {
                  Rat l = v - im->radius, u = v + im->radius;
                  if (l <= 0 && u >= 0)
                     return false;
                  vals.push_back (n.first / l);
                  vals.push_back (n.first / u);
                  vals.push_back (n.second / l);
                  vals.push_back (n.second / u);
               }
         }
      catch (const Budget &) { throw; }
      catch (Decline &)
         {
            return false;
         }
      Rat l = *std::min_element (vals.begin (), vals.end ()),
          u = *std::max_element (vals.begin (), vals.end ());
      Rat W = scale (std::max (absq (l), absq (u))), S = 1;
      for (auto &v : im->values)
         S = std::max (S, absq (v));
      S = scale (S);
      auto ps = choices (*im);
      int h = graph (e, l, u, W);
      auto zs = partition (ps, h, l / W, u / W);
      std::map<int, Rat> out;
      for (size_t k = 0; k < zs.size (); ++k)
         out[zs[k]] += im->values[k] / S;
      int num = graph (numerator, n.first, n.second, W);
      out[num] -= Rat (1) / S;
      equal (out, 0, im->radius * std::max (absq (l), absq (u)) / (W * S));
      actednodes.insert (e);
      ++blocks;
      return true;
   }
   bool
   product (SCIP_EXPR *e)
   {
      Block owner (*this, e);
      if (SCIPexprGetNChildren (e) != 2 || SCIPgetCoefExprProduct (e) != 1)
         return false;
      auto cs = SCIPexprGetChildren (e);
      // A constant multiple needs only the child's table. A second product
      // graph adds no coupling and can require an unsafe output scale.
      for (int k = 0; k < 2; ++k)
         {
            auto a = affine (cs[k]);
            if (a.valid && a.terms.empty ())
               return false;
         }
      for (int orientation = 0; orientation < 2; ++orientation)
         {
            SCIP_EXPR *factor = cs[orientation];
            SCIP_EXPR *other = cs[1 - orientation];
            SCIP_EXPR *arg = factor;
            std::string kind = "identity";
            std::string name = SCIPexprhdlrGetName (SCIPexprGetHdlr (factor));
            if (name == "pow" && SCIPexprGetNChildren (factor) == 1)
               {
                  double p = SCIPgetExponentExprPow (factor);
                  if (p == -1)
                     {
                        if (quotient (e, other, SCIPexprGetChildren (factor)[0]))
                           return true;
                        continue;
                     }
                  if (p == .5)
                     {
                        kind = "sqrt";
                        arg = SCIPexprGetChildren (factor)[0];
                     }
               }
            else if ((name == "log" || name == "exp") && SCIPexprGetNChildren (factor) == 1)
               {
                  kind = name;
                  arg = SCIPexprGetChildren (factor)[0];
               }
            if (kind == "identity")
               {
                  auto a = affine (arg);
                  // A scaled/offset single bit is still a native binary product
                  // (a fast path of the two-value rule below).
                  if (a.valid && a.terms.size () == 1 && binary (a.terms.begin ()->first))
                     continue;
               }
            Image *im = image (arg);
            // An identity product over at most two distinct values is the
            // McCormick envelope of the product on the image hull, which the
            // native relaxation already has; the block would add size only.
            if (!im || im->distinct < 2 || (kind == "identity" && (!im->encoded || im->distinct <= 2)))
               continue;
            std::vector<std::pair<Rat, Rat>> bands;
            std::pair<Rat, Rat> b, nom;
            try
               {
                  for (auto &v : im->values)
                     bands.push_back (function (kind, v - im->radius, v + im->radius));
                  b = interval (other);
                  nom = interval (other, false);
               }
            catch (const Budget &) { throw; }
            catch (Decline &)
               {
                  continue;
               }
            int sign = 1;
            if (nom.second <= 0)
               {
                  sign = -1;
                  b = { -b.second, -b.first };
                  nom = { -nom.second, -nom.first };
               }
            if (nom.first < 0)
               continue;
            Rat fl = bands[0].first, fu = bands[0].second, width = 0;
            for (auto &v : bands)
               {
                  fl = std::min (fl, v.first);
                  fu = std::max (fu, v.second);
                  width = std::max (width, v.second - v.first);
               }
            Rat A = scale (std::max (absq (fl), absq (fu))),
                T = scale (std::max (absq (b.first), absq (b.second)));
            std::vector<Rat> v{ fl * b.first, fl * b.second, fu * b.first, fu * b.second };
            Rat l = *std::min_element (v.begin (), v.end ()), u = *std::max_element (v.begin (), v.end ());
            auto ps = choices (*im);
            int t = graph (other, sign == 1 ? b.first : -b.second, sign == 1 ? b.second : -b.first, T);
            // Reflect the sign in the sum link instead of creating/mutating an expression.
            auto zs = partition (ps, t, sign == 1 ? b.first / T : -b.second / T,
                                 sign == 1 ? b.second / T : -b.first / T);
            int h = graph (e, sign == 1 ? l : -u, sign == 1 ? u : -l, A * T);
            std::map<int, Rat> lower{ { h, 1 } }, upper{ { h, 1 } };
            for (size_t k = 0; k < zs.size (); ++k)
               {
                  if (sign == 1)
                     {
                        lower[zs[k]] -= bands[k].first / A;
                        upper[zs[k]] -= bands[k].second / A;
                     }
                  else
                     {
                        lower[zs[k]] -= bands[k].second / A;
                        upper[zs[k]] -= bands[k].first / A;
                     }
               }
            Rat error = width * std::max (Rat (0), -b.first) / (A * T);
            row (lower, true, -error, false, 0);
            row (upper, false, 0, true, error);
            actednodes.insert (e);
            ++blocks;
            return true;
         }
      return false;
   }
   void
   visit (SCIP_EXPR *e, int direction = 0)
   {
      e = canonical (e);
      Depth nesting (depth);
      tick ();
      if (actednodes.count (e) || !visited.insert ({ e, direction }).second)
         return;
      if (affine (e).valid)
         return;
      std::string name = SCIPexprhdlrGetName (SCIPexprGetHdlr (e));
      auto cs = SCIPexprGetChildren (e);
      int n = SCIPexprGetNChildren (e);
      if (refused.count (e))
         {
            for (int k = 0; k < n; ++k)
               visit (cs[k]);
            return;
         }
      if (name == "sum")
         {
            auto as = SCIPgetCoefsExprSum (e);
            for (int k = 0; k < n; ++k)
               if (as[k] != 0)
                  visit (cs[k], as[k] > 0 ? direction : -direction);
            return;
         }
      if (name == "prod")
         {
            Rat c = input (SCIPgetCoefExprProduct (e));
            if (c == 0)
               return;
            int child = -1;
            bool multiple = false;
            for (int k = 0; k < n; ++k)
               {
                  auto a = affine (cs[k]);
                  if (a.valid && a.terms.empty ())
                     c *= a.constant;
                  else if (child < 0)
                     child = k;
                  else
                     multiple = true;
               }
            if (c == 0)
               return;
            if (!multiple && child >= 0)
               {
                  visit (cs[child], c > 0 ? direction : -direction);
                  return;
               }
         }
      if ((name == "log" || name == "exp") && n == 1)
         {
            if (univariate (e, cs[0], name, direction))
               return;
         }
      if (name == "prod" && product (e))
         return;
      if (name == "pow" && n == 1)
         {
            double p = SCIPgetExponentExprPow (e);
            if (p == .5)
               {
                  if (rootproduct (e, cs[0]) || univariate (e, cs[0], "sqrt", direction))
                     return;
               }
            else if (p == -1)
               {
                  if (univariate (e, cs[0], "reciprocal", direction))
                     return;
               }
            else if (p < 0 && p == std::floor (p) && std::fabs (p) <= 16)
               {
                  if (univariate (e, cs[0], "power" + std::to_string ((int)p), direction))
                     return;
               }
         }
      for (int k = 0; k < n; ++k)
         visit (cs[k]);
   }
   // Amplification of a graph output h on the stored rows: the largest other
   // coefficient magnitude relative to h's coefficient. Native propagation
   // and cuts may move an activity by about epsilon, which moves h by up to
   // this factor times epsilon, while the graph row admits only epsilon plus
   // its sub-epsilon pad. Collect the blocks of rows that exceed the limit.
   bool
   amplified (std::set<SCIP_EXPR *> &offending)
   {
      std::set<int> outs;
      for (auto &g : outputlifts)
         outs.insert (g.var);
      for (auto &r : rows)
         {
            tick ((int)r.terms.size ());
            for (auto &t : r.terms)
               {
                  if (!outs.count (t.first))
                     continue;
                  Rat other = 0;
                  for (auto &u : r.terms)
                     if (u.first != t.first)
                        other = std::max (other, absq (u.second));
                  if (other > AMPLIFICATION * absq (t.second))
                     offending.insert (r.block);
               }
         }
      return !offending.empty ();
   }
   void
   reserveSolutionLifts ()
   {
      if (SCIPgetNPartialSols (scip) > 0)
         throw Decline ();
      int n = SCIPgetNSols (scip);
      if (n == 0)
         return;
      for (int k = 0; k < n; ++k)
         if (SCIPsolIsPartial (SCIPgetSols (scip)[k]))
            throw Decline ();
      int cost = (int)(original.size () + vars.size () + copies.size () + productlifts.size ());
      for (auto &p : valuechoices)
         cost += (int)p.second.size () + (int)affinecache.at (p.first).terms.size () + 1;
      for (auto &l : linearlifts)
         cost += (int)l.terms.size () + 1;
      for (auto &g : outputlifts)
         {
            std::set<SCIP_EXPR *> seen;
            std::vector<SCIP_EXPR *> pending{ g.expr };
            while (!pending.empty ())
               {
                  auto e = pending.back ();
                  pending.pop_back ();
                  if (!seen.insert (e).second)
                     continue;
                  int nc = SCIPexprGetNChildren (e);
                  tick (nc + 1);
                  cost += nc + 1;
                  auto children = SCIPexprGetChildren (e);
                  if (nc > 0)
                     pending.insert (pending.end (), children, children + nc);
               }
         }
      if (cost <= 0 || n > (WORK - work) / cost)
         throw Decline ();
      tick (n * cost);
      charge (sizeof (double) * (original.size () + vars.size ()));
   }
   SCIP_RETCODE
   liftSolutions (const std::vector<SCIP_VAR *> &vs)
   {
      // Original candidates remain in SCIP's problem-stage store. Populate
      // their added coordinates directly; ordinary native checking still
      // decides feasibility. A partial or invalid candidate need not lift.
      for (int k = 0; k < SCIPgetNSols (scip); ++k)
         {
            SCIP_SOL *sol = SCIPgetSols (scip)[k];
            if (SCIPsolIsPartial (sol))
               continue;
            std::vector<double> point (vs.size (), 0);
            for (size_t j = 0; j < original.size (); ++j)
               point[j] = SCIPgetSolVal (scip, sol, original[j]);
            try
               {
                  for (auto &c : copies)
                     point[c.second] = std::round (point[c.first]);
                  for (auto &v : valuechoices)
                     {
                        const Image &im = images.at (v.first);
                        if (im.encoded)
                           {
                              if (im.base)
                                 {
                                    double base = 1;
                                    for (int j : im.bits)
                                       base -= std::round (point[j]);
                                    point[v.second[0]] = base;
                                 }
                           }
                        else
                           {
                              const Affine &a = affinecache.at (v.first);
                              Rat value = a.constant;
                              for (auto &t : a.terms)
                                 value += t.second * qdouble (std::round (point[t.first]));
                              auto found = std::find (im.values.begin (), im.values.end (), value);
                              if (found == im.values.end ())
                                 throw Decline ();
                              point[v.second[found - im.values.begin ()]] = 1;
                           }
                     }
                  for (auto &g : outputlifts)
                     {
                        if (SCIPevalExpr (scip, g.expr, sol, 0) != SCIP_OKAY)
                           throw Decline ();
                        double value = SCIPexprGetEvalValue (g.expr);
                        if (!std::isfinite (value) || SCIPisInfinity (scip, std::fabs (value)))
                           throw Decline ();
                        point[g.var] = value * asdouble (g.factor);
                     }
                  for (auto &l : linearlifts)
                     {
                        Rat value = 0;
                        for (auto &t : l.terms)
                           value += t.second * qdouble (point[t.first]);
                        point[l.var] = asdouble (value);
                     }
                  for (auto &p : productlifts)
                     point[p.var] = point[p.selector] * point[p.factor];
                  for (size_t j = original.size (); j < vs.size (); ++j)
                     if (!std::isfinite (point[j]))
                        throw Decline ();
                  for (size_t j = original.size (); j < vs.size (); ++j)
                     SCIP_CALL (SCIPsetSolVal (scip, sol, vs[j], point[j]));
               }
            catch (const Budget &) { throw; }
            catch (Decline &)
               {
               }
         }
      return SCIP_OKAY;
   }
   SCIP_RETCODE
   install ()
   {
      struct Transaction
      {
         Plan &p;
         std::vector<SCIP_VAR *> vars;
         std::vector<SCIP_CONS *> conss;
         std::vector<SCIP_EXPR *> exprs;
         bool committed = false;
         explicit Transaction (Plan &plan) : p (plan) {}
         ~Transaction ()
         {
            if (!committed)
               {
                  for (auto c : p.installedconss)
                     (void)SCIPdelCons (p.scip, c);
                  for (auto v : p.installedvars)
                     {
                        SCIP_Bool deleted;
                        (void)SCIPdelVar (p.scip, v, &deleted);
                     }
                  p.installedconss.clear ();
                  p.installedvars.clear ();
               }
            for (auto c : conss)
               (void)SCIPreleaseCons (p.scip, &c);
            for (auto e : exprs)
               (void)SCIPreleaseExpr (p.scip, &e);
            for (auto v : vars)
               (void)SCIPreleaseVar (p.scip, &v);
         }
      } transaction (*this);
      // Check all planned scalar conversions before making any SCIP mutation.
      for (auto &v : vars) { (void)downward (v.lo); (void)upward (v.hi); }
      for (auto &r : rows)
         {
            for (auto &t : r.terms) (void)asdouble (t.second);
            if (r.haslo) (void)downward (r.lo);
            if (r.hashi) (void)upward (r.hi);
         }
      for (auto &g : graphs)
         { (void)asdouble (Rat (1) / g.factor); (void)upward (g.pad / g.factor); }
      std::vector<SCIP_VAR *> vs = original;
      std::string prefix = "finitelog_";
      for (size_t k = 0; k < vars.size (); ++k)
         {
            auto &v = vars[k];
            SCIP_VAR *x;
            std::string name = prefix + "v" + std::to_string (k);
            SCIP_CALL (SCIPcreateVarBasic (scip, &x, name.c_str (), downward (v.lo), upward (v.hi), 0,
                                           v.binary ? SCIP_VARTYPE_BINARY : SCIP_VARTYPE_CONTINUOUS));
            transaction.vars.push_back (x);
            SCIP_CALL (SCIPaddVar (scip, x));
            installedvars.push_back (x);
            // Keep scaled graph outputs explicit. Probing may otherwise turn
            // near-fixed conditional bounds into an aggregation, whose source
            // scale amplifies its feasibility-sized displacement.
            SCIP_CALL (SCIPmarkDoNotAggrVar (scip, x));
            SCIP_CALL (SCIPmarkDoNotMultaggrVar (scip, x));
            vs.push_back (x);

         }
      int count = 0;
      for (auto &r : rows)
         {
            std::vector<SCIP_VAR *> xs;
            std::vector<double> as;
            for (auto &t : r.terms)
               {
                  xs.push_back (vs[t.first]);
                  as.push_back (asdouble (t.second));
               }
            // Modifiable linear constraints bypass normalizeCons and upgrades.
            // The coefficient/side certificate must survive native cleanup.
            SCIP_CONS *c;
            std::string name = prefix + "r" + std::to_string (count++);
            SCIP_CALL (SCIPcreateConsLinear (scip, &c, name.c_str (), (int)xs.size (), xs.data (), as.data (),
                                             r.haslo ? downward (r.lo) : -SCIPinfinity (scip),
                                             r.hashi ? upward (r.hi) : SCIPinfinity (scip), TRUE, TRUE, TRUE,
                                             TRUE, TRUE, FALSE, TRUE, FALSE, FALSE, FALSE));
            transaction.conss.push_back (c);
            std::map<SCIP_VAR *, Rat> difference;
            for (auto &t : r.terms)
               difference[vs[t.first]] += t.second;
            auto storedvars = SCIPgetVarsLinear (scip, c);
            auto storedcoefs = SCIPgetValsLinear (scip, c);
            for (int k = 0; k < SCIPgetNVarsLinear (scip, c); ++k)
               difference[storedvars[k]] -= qdouble (storedcoefs[k]);
            Rat correction = 0;
            for (auto &t : difference)
               {
                  auto where = std::find (vs.begin (), vs.end (), t.first);
                  if (where == vs.end ())
                     throw Decline ();
                  correction += absq (t.second) * mag ((int)(where - vs.begin ()));
               }
            // A changed constructor coefficient is covered before the
            // constraint is registered. Integer preparation normally makes
            // this correction zero on the pinned build.
            double lower = r.haslo ? downward (r.lo - correction) : -SCIPinfinity (scip);
            double upper = r.hashi ? upward (r.hi + correction) : SCIPinfinity (scip);
            SCIP_CALL (SCIPchgLhsLinear (scip, c, lower));
            SCIP_CALL (SCIPchgRhsLinear (scip, c, upper));
            if (SCIPgetLhsLinear (scip, c) > lower || SCIPgetRhsLinear (scip, c) < upper)
               throw Decline ();
            SCIP_CALL (SCIPaddCons (scip, c));
            installedconss.push_back (c);

         }
      for (auto &g : graphs)
         {
            SCIP_EXPR *v, *sum;
            SCIP_CALL (SCIPcreateExprVar (scip, &v, vs[g.var], nullptr, nullptr));
            transaction.exprs.push_back (v);
            SCIP_EXPR *children[2] = { v, g.expr };
            double coefs[2] = { asdouble (Rat (1) / g.factor), -1 };
            SCIP_CALL (SCIPcreateExprSum (scip, &sum, 2, children, coefs, 0, nullptr, nullptr));
            transaction.exprs.push_back (sum);
            SCIP_CONS *c;
            std::string name = prefix + "graph" + std::to_string (count++);
            SCIP_CALL (SCIPcreateConsBasicNonlinear (scip, &c, name.c_str (), sum, -upward (g.pad / g.factor),
                                                     upward (g.pad / g.factor)));
            transaction.conss.push_back (c);
            SCIP_EXPR *stored = SCIPgetExprNonlinear (c);
            Rat ah = 0, aH = 0, constant = 0;
            if (std::string (SCIPexprhdlrGetName (SCIPexprGetHdlr (stored))) != "sum")
               throw Decline ();
            auto schildren = SCIPexprGetChildren (stored);
            auto scoefs = SCIPgetCoefsExprSum (stored);
            constant = qdouble (SCIPgetConstantExprSum (stored));
            for (int k = 0; k < SCIPexprGetNChildren (stored); ++k)
               {
                  SCIP_EXPR *child = schildren[k];
                  std::string kind = SCIPexprhdlrGetName (SCIPexprGetHdlr (child));
                  if (kind == "var" && SCIPgetVarExprVar (child) == vs[g.var])
                     ah += qdouble (scoefs[k]);
                  else if (SCIPcompareExpr (scip, child, g.expr) == 0)
                     aH += qdouble (scoefs[k]);
                  else if (kind == "val")
                     constant += qdouble (scoefs[k]) * qdouble (SCIPgetValueExprValue (child));
                  else
                     throw Decline ();
               }
            Rat correction = absq (ah - Rat (1) / g.factor) * mag (g.var)
                             + absq (aH + 1) * mag (g.var) / g.factor + absq (constant);
            Rat pad = g.pad / g.factor + correction;
            SCIP_CALL (SCIPchgLhsNonlinear (scip, c, -upward (pad)));
            SCIP_CALL (SCIPchgRhsNonlinear (scip, c, upward (pad)));
            if (SCIPgetLhsNonlinear (c) > -upward (pad) || SCIPgetRhsNonlinear (c) < upward (pad))
               throw Decline ();
            SCIP_CALL (SCIPaddCons (scip, c));
            installedconss.push_back (c);


         }
      SCIP_CALL (liftSolutions (vs));
      transaction.committed = true;
      return SCIP_OKAY;
   }
};
// The data type has a name of its own: a second C++ definition of
// SCIP_PresolData in the program would break the one-definition rule.
struct FinitelogData
{
   SCIP_Bool enabled = FALSE;
   bool installed = false;
   std::vector<SCIP_VAR *> vars;
   std::vector<SCIP_CONS *> conss;
};
FinitelogData *
finitelogData (SCIP_PRESOL *presol)
{
   return reinterpret_cast<FinitelogData *> (SCIPpresolGetData (presol));
}
} // namespace
static SCIP_DECL_PRESOLEXEC (presolExecFinitelog)
{
   *result = SCIP_DIDNOTRUN;
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLFREE (presolFreeFinitelog)
{
   auto d = finitelogData (presol);
   delete d;
   SCIPpresolSetData (presol, nullptr);
   return SCIP_OKAY;
}
SCIP_RETCODE
SCIPincludePresolFinitelog (SCIP *scip)
{
   // This no-op presolver only owns the switch; the problem-stage hook does
   // the work. No copy callback: sub-SCIPs do not install the extension.
   SCIP_PRESOL *p;
   auto d = new FinitelogData;
   SCIP_CALL (SCIPincludePresolBasic (scip, &p, "finitelog", "additive finite-image graphs", 0, 0,
                                      SCIP_PRESOLTIMING_FAST, presolExecFinitelog,
                                      reinterpret_cast<SCIP_PRESOLDATA *> (d)));
   SCIP_CALL (SCIPsetPresolFree (scip, p, presolFreeFinitelog));
   SCIP_CALL (SCIPaddBoolParam (scip, "presolving/finitelog/enabled",
                                "enable bounded additive finite-image graph strengthening", &d->enabled,
                                FALSE, FALSE, nullptr, nullptr));
   return SCIP_OKAY;
}
SCIP_RETCODE
SCIPfreeFinitelogOriginal (SCIP *scip)
{
   if (SCIPgetStage (scip) != SCIP_STAGE_PROBLEM)
      return SCIP_OKAY;
   auto p = SCIPfindPresol (scip, "finitelog");
   if (!p)
      return SCIP_OKAY;
   auto d = finitelogData (p);
   if (!d->installed)
      return SCIP_OKAY;
   // Original objects stay alive in the original problem until this boundary.
   // Do not capture them across freeProb; delete rows before their columns.
   std::set<SCIP_CONS *> liveconss (SCIPgetOrigConss (scip),
                                    SCIPgetOrigConss (scip) + SCIPgetNOrigConss (scip));
   for (auto c : d->conss)
      if (liveconss.count (c))
         SCIP_CALL (SCIPdelCons (scip, c));
   std::set<SCIP_VAR *> livevars (SCIPgetOrigVars (scip), SCIPgetOrigVars (scip) + SCIPgetNOrigVars (scip));
   for (auto v : d->vars)
      if (livevars.count (v))
         {
            SCIP_Bool deleted;
            SCIP_CALL (SCIPdelVar (scip, v, &deleted));
            if (!deleted)
               return SCIP_INVALIDDATA;
         }
   d->conss.clear ();
   d->vars.clear ();
   d->installed = false;
   return SCIP_OKAY;
}
SCIP_Bool
SCIPfinitelogHasOriginal (SCIP *scip)
{
   auto p = SCIPfindPresol (scip, "finitelog");
   return p && finitelogData (p)->installed;
}
SCIP_RETCODE
SCIPpresolveFinitelogOriginal (SCIP *scip)
{
   auto p = SCIPfindPresol (scip, "finitelog");
   if (!p)
      return SCIP_OKAY;
   auto d = finitelogData (p);
   if (!d->enabled)
      return SCIP_OKAY;
   if (SCIPgetNOrigVars (scip) == 0)
      return SCIP_OKAY;
   if (d->installed)
      return SCIP_OKAY;
   auto start = std::chrono::steady_clock::now ();
   bool acted = false, applicable = false;
   if (!SCIPisExact (scip) && SCIPgetNActivePricers (scip) == 0 && !SCIPisReoptEnabled (scip)
       && SCIPgetNActiveBenders (scip) == 0)
      {
         try
            {
               // Plan, then refuse every block whose stored rows amplify a graph
               // output by more than the limit and plan again without them.
               // One work budget covers every round, including discarded plans.
               std::set<SCIP_EXPR *> refused;
               std::unique_ptr<Plan> planned;
               int spent = 0;
               for (int round = 0;; ++round)
                  {
                     if (round >= 8)
                        throw Decline ();
                     planned.reset (new Plan (scip, refused, spent));
                     Plan &attempt = *planned;
                     if (attempt.nativequadratic ())
                        throw Decline ();
                     attempt.index ();
                     auto cs = SCIPgetOrigConss (scip);
                     int n = SCIPgetNOrigConss (scip);
                     for (int k = 0; k < n; ++k)
                        if (std::string (SCIPconshdlrGetName (SCIPconsGetHdlr (cs[k]))) == "nonlinear"
                            && SCIPconsIsChecked (cs[k]) && SCIPconsIsEnforced (cs[k]) && !SCIPconsIsLocal (cs[k]))
                           {
                              double lo = SCIPgetLhsNonlinear (cs[k]), hi = SCIPgetRhsNonlinear (cs[k]);
                              bool hl = !SCIPisInfinity (scip, -lo), hu = !SCIPisInfinity (scip, hi);
                              if (hl || hu)
                                 attempt.visit (SCIPgetExprNonlinear (cs[k]), hl == hu ? 0 : hu ? 1 : -1);
                           }
                     std::set<SCIP_EXPR *> offending;
                     bool amplifying = attempt.amplified (offending);
                     spent = attempt.work;
                     if (!amplifying)
                        break;
                     size_t before = refused.size ();
                     offending.erase (nullptr);
                     refused.insert (offending.begin (), offending.end ());
                     if (refused.size () == before)
                        throw Decline ();
                  }
               Plan &plan = *planned;
               applicable = plan.blocks > 0;
               if (applicable)
                  {
                     plan.reserveSolutionLifts ();
                     SCIP_CALL (plan.install ());
                     d->vars.swap (plan.installedvars);
                     d->conss.swap (plan.installedconss);
                     d->installed = true;
                     acted = true;
                  }
            }
         catch (const Decline &)
            {
            }
         catch (const std::bad_alloc &)
            {
               return SCIP_NOMEMORY;
            }
      }
   double seconds = std::chrono::duration<double> (std::chrono::steady_clock::now () - start).count ();
   SCIPinfoMessage (scip, nullptr, "[feature] name=finite-log-images applicable=%d acted=%d seconds=%.6f\n",
                    applicable ? 1 : 0, acted ? 1 : 0, seconds);
   return SCIP_OKAY;
}
