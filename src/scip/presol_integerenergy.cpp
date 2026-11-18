/* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * */
/*                                                                           */
/*                  This file is part of the program and library             */
/*         SCIP --- Solving Constraint Integer Programs                      */
/*                                                                           */
/*  Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)                      */
/*                                                                           */
/*  Licensed under the Apache License, Version 2.0 (the "License");          */
/*  you may not use this file except in compliance with the License.         */
/*  You may obtain a copy of the License at                                  */
/*                                                                           */
/*      http://www.apache.org/licenses/LICENSE-2.0                           */
/*                                                                           */
/*  Unless required by applicable law or agreed to in writing, software      */
/*  distributed under the License is distributed on an "AS IS" BASIS,        */
/*  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. */
/*  See the License for the specific language governing permissions and      */
/*  limitations under the License.                                           */
/*                                                                           */
/*  You should have received a copy of the Apache-2.0 license                */
/*  along with SCIP; see the file LICENSE. If not visit scipopt.org.         */
/*                                                                           */
/* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * */

/**@file presol_integerenergy.cpp
 * @brief exact integer graph-square infeasibility certificates
 *
 * For q(x) = c + sum_i (a_i x_i^2 + d_i x_i) + sum_{i<j} b_ij x_i x_j,
 * subtract |b_ij|/2 (x_i + sign(b_ij) x_j)^2 for each edge.  If the remaining
 * diagonal coefficients are nonnegative, minimizing each remaining univariate
 * quadratic over the integers gives a valid lower bound.  A strictly positive
 * lower bound for q(x) - rhs proves infeasibility of q(x) <= rhs.
 *
 * The expression is expanded from the original row with checked, dyadic
 * integer arithmetic. Unsupported operators, nonintegral variables, large
 * expressions, unrepresentable coefficients and arithmetic overflow decline.
 * No floating-point quadratic decomposition supplies proof authority.
 *
 * Infeasibility must hold for every point SCIP accepts, so the gap must
 * exceed an allowance (numerical-safety section, infeasibility): SCIP accepts
 * an integer value within iota of an integer, so each reduced univariate
 * quadratic r_i may fall below its integer minimum by iota |r_i'(n)| at the
 * nearest integers n; the row is checked absolutely with feastol; and SCIP
 * evaluates the row in floating point, with an error bounded over the
 * variable bounds widened by their allowance. The lower bound itself still
 * ignores the bounds. The feature also refuses whenever SCIP holds a solution.
 */

#include "scip/presol_integerenergy.h"
#include "scip/scip.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_cons.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"
#include "scip/pub_var.h"

#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <cassert>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <limits>
#include <map>
#include <utility>
#include <vector>
#if defined(__GLIBC__) && defined(__x86_64__)
#include <gnu/libc-version.h>
#include <xmmintrin.h>
#endif

namespace
{
using Int = std::int64_t;
using Monomial = std::pair<int, int>;

/* A bounded exact dyadic value, mantissa * 2^exponent. Values read from
 * binary64 are exact. Every arithmetic operation checks its mantissa cap;
 * widely separated exponents or large products simply decline the proof. */
constexpr Int CAP = Int(1) << 60;
constexpr int MAXEXPONENT = 4096;
struct Dyadic
{
   Int value;
   int exponent;
   bool valid;
   Dyadic(Int v = 0, int e = 0) : value(v), exponent(e), valid(true)
   {
      if( value == 0 )
      {
         exponent = 0;
         return;
      }
      if( value < -CAP || value > CAP || exponent < -MAXEXPONENT || exponent > MAXEXPONENT )
      {
         valid = false;
         return;
      }
      while( value % 2 == 0 )
      {
         value /= 2;
         if( exponent == MAXEXPONENT )
         {
            valid = false;
            return;
         }
         ++exponent;
      }
   }
};
using Polynomial = std::map<Monomial, Dyadic>;
constexpr int MAXVARS = 128;
constexpr int MAXTERMS = 4096;
constexpr int MAXWORK = 50000;
constexpr int MAXDEPTH = 64;

bool shift(Int value, int places, Int& result)
{
   if( value == 0 )
   {
      result = 0;
      return true;
   }
   if( places >= 61 || std::abs(value) > (CAP >> places) )
      return false;
   result = value * (Int(1) << places);
   return true;
}

bool add(Dyadic a, Dyadic b, Dyadic& result)
{
   if( !a.valid || !b.valid )
      return false;
   if( a.value == 0 )
   {
      result = b;
      return true;
   }
   if( b.value == 0 )
   {
      result = a;
      return true;
   }
   int exponent = std::min(a.exponent, b.exponent);
   Int av;
   Int bv;
   if( !shift(a.value, a.exponent - exponent, av) || !shift(b.value, b.exponent - exponent, bv)
      || (bv > 0 && av > CAP - bv) || (bv < 0 && av < -CAP - bv) )
      return false;
   result = Dyadic(av + bv, exponent);
   return result.valid;
}

bool multiply(Dyadic a, Dyadic b, Dyadic& result)
{
   if( !a.valid || !b.valid )
      return false;
   if( a.value != 0 && b.value != 0 && std::abs(a.value) > CAP / std::abs(b.value) )
      return false;
   /* Both exponents have already been bounded, so even the intermediate
    * integer sum cannot overflow before the result checks its range. */
   result = Dyadic(a.value * b.value, a.exponent + b.exponent);
   return result.valid;
}

bool fromDouble(double value, Dyadic& result)
{
   if( !std::isfinite(value) )
      return false;
   int exponent;
   double fraction = std::frexp(value, &exponent);
   result = Dyadic(static_cast<Int>(std::ldexp(fraction, 53)), exponent - 53);
   return result.valid;
}

int compare(Dyadic a, Dyadic b)
{
   assert(a.valid && b.valid);
   if( a.value < 0 && b.value >= 0 ) return -1;
   if( a.value >= 0 && b.value < 0 ) return 1;
   if( a.value == 0 ) return b.value == 0 ? 0 : -1;
   if( b.value == 0 ) return 1;
   std::uint64_t av = std::uint64_t(std::abs(a.value));
   std::uint64_t bv = std::uint64_t(std::abs(b.value));
   auto bits = [](std::uint64_t v) {
      int n = 0;
      while( v != 0 ) { ++n; v >>= 1; }
      return n;
   };
   int atop = a.exponent + bits(av);
   int btop = b.exponent + bits(bv);
   int result;
   if( atop != btop )
      result = atop < btop ? -1 : 1;
   else
   {
      /* Equal highest bits imply these shifts fit in 61 bits. */
      int exponent = std::min(a.exponent, b.exponent);
      av <<= a.exponent - exponent;
      bv <<= b.exponent - exponent;
      result = av < bv ? -1 : av > bv ? 1 : 0;
   }
   return a.value < 0 ? -result : result;
}

bool floorQuotient(Dyadic numerator, Dyadic denominator, Int& result)
{
   if( !numerator.valid || !denominator.valid )
      return false;
   int exponent = std::min(numerator.exponent, denominator.exponent);
   Int n;
   Int d;
   if( denominator.value <= 0 || !shift(numerator.value, numerator.exponent - exponent, n)
      || !shift(denominator.value, denominator.exponent - exponent, d) )
      return false;
   result = n / d;
   if( n < 0 && n % d != 0 )
      --result;
   return true;
}

bool accumulate(Polynomial& target, const Monomial& monomial, Dyadic value)
{
   auto found = target.find(monomial);
   if( found != target.end() )
   {
      if( !add(found->second, value, value) )
         return false;
      if( value.value == 0 )
         target.erase(found);
      else
         found->second = value;
   }
   else if( value.value != 0 )
   {
      if( target.size() >= MAXTERMS )
         return false;
      target.emplace(monomial, value);
   }
   return true;
}

bool scale(Polynomial& polynomial, Dyadic factor)
{
   for( auto& term : polynomial )
   {
      Dyadic product;
      if( !multiply(term.second, factor, product) )
         return false;
      term.second = product;
   }
   return true;
}

struct Capture
{
   std::map<SCIP_VAR*, int> variables;
   std::map<SCIP_EXPR*, Polynomial> memo;
   int work = 0;

   bool charge(std::size_t amount)
   {
      if( amount > std::size_t(MAXWORK - work) )
         return false;
      work += int(amount);
      return true;
   }

   bool product(const Polynomial& left, const Polynomial& right, Polynomial& result)
   {
      for( const auto& a : left )
         for( const auto& b : right )
         {
            if( !charge(1) )
               return false;
            int indices[4] = {a.first.first, a.first.second, b.first.first, b.first.second};
            std::sort(indices, indices + 4);
            if( indices[1] >= 0 ) /* degree greater than two */
               return false;
            Dyadic coefficient;
            if( !multiply(a.second, b.second, coefficient)
               || !accumulate(result, Monomial(indices[2], indices[3]), coefficient) )
               return false;
         }
      return true;
   }

   bool read(SCIP_EXPR* expr, Polynomial& result, int depth = 0)
   {
      if( expr == NULL || depth > MAXDEPTH || !charge(1) )
         return false;
      auto cached = memo.find(expr);
      if( cached != memo.end() )
      {
         if( !charge(cached->second.size()) )
            return false;
         result = cached->second;
         return true;
      }
      Polynomial expanded;
      if( !expand(expr, expanded, depth) || !charge(expanded.size()) )
         return false;
      memo.emplace(expr, expanded);
      result.swap(expanded);
      return true;
   }

   bool expand(SCIP_EXPR* expr, Polynomial& result, int depth)
   {
      const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
      int nchildren = SCIPexprGetNChildren(expr);
      SCIP_EXPR** children = SCIPexprGetChildren(expr);
      Dyadic coefficient;
      if( std::strcmp(name, "val") == 0 )
      {
         return fromDouble(SCIPgetValueExprValue(expr), coefficient)
            && accumulate(result, Monomial(-1, -1), coefficient);
      }
      if( std::strcmp(name, "var") == 0 )
      {
         SCIP_VAR* var = SCIPgetVarExprVar(expr);
         /* Weak implicit integrality need not hold at every feasible point. */
         if( SCIPvarGetType(var) != SCIP_VARTYPE_BINARY && SCIPvarGetType(var) != SCIP_VARTYPE_INTEGER )
            return false;
         auto inserted = variables.emplace(var, int(variables.size()));
         if( variables.size() > MAXVARS )
            return false;
         return accumulate(result, Monomial(-1, inserted.first->second), Dyadic(1));
      }
      if( std::strcmp(name, "sum") == 0 )
      {
         if( !fromDouble(SCIPgetConstantExprSum(expr), coefficient)
            || !accumulate(result, Monomial(-1, -1), coefficient) )
            return false;
         for( int i = 0; i < nchildren; ++i )
         {
            Polynomial child;
            if( !read(children[i], child, depth + 1)
               || !fromDouble(SCIPgetCoefsExprSum(expr)[i], coefficient)
               || !charge(child.size()) || !scale(child, coefficient) || !charge(child.size()) )
               return false;
            for( const auto& term : child )
               if( !accumulate(result, term.first, term.second) )
                  return false;
         }
         return true;
      }
      if( std::strcmp(name, "prod") == 0 )
      {
         if( !fromDouble(SCIPgetCoefExprProduct(expr), coefficient)
            || !accumulate(result, Monomial(-1, -1), coefficient) )
            return false;
         for( int i = 0; i < nchildren; ++i )
         {
            Polynomial child;
            Polynomial next;
            if( !read(children[i], child, depth + 1) || !product(result, child, next) )
               return false;
            result.swap(next);
         }
         return true;
      }
      /* Refuse powers zero and one as well: they can hide source-domain
       * restrictions. Only an actual square is part of this grammar. */
      if( std::strcmp(name, "pow") == 0 && nchildren == 1 && SCIPgetExponentExprPow(expr) == 2.0 )
      {
         Polynomial child;
         return read(children[0], child, depth + 1) && product(child, child, result);
      }
      return false;
   }
};

using Q = boost::multiprecision::cpp_rational;
using Z = boost::multiprecision::cpp_int;

Q exactValue(Dyadic d)
{
   Q value(d.value);
   if( d.exponent >= 0 )
      value *= Q(Z(1) << d.exponent);
   else
      value /= Q(Z(1) << -d.exponent);
   return value;
}

/** the decomposition q(x) >= constant + sum_i (diagonal_i x_i^2 + linear_i x_i)
 * for all real x, and slope = sum_i max(|r_i'(f_i)|, |r_i'(f_i+1)|) for the
 * reduced quadratics r_i and the neighbours f_i, f_i+1 of their minimizers */
struct Reduction
{
   std::vector<Q> diagonal;
   std::vector<Q> linear;
   Q constant;
   Q slope;
};

/** returns an exact lower bound over all integer points; original variable
 * bounds are deliberately relaxed. */
bool lowerBound(const Polynomial& polynomial, int nvars, Dyadic& bound, Reduction* reduction = NULL)
{
   std::vector<Dyadic> diagonal(nvars);
   std::vector<Dyadic> linear(nvars);
   bound = Dyadic();
   for( const auto& term : polynomial )
   {
      int i = term.first.first;
      int j = term.first.second;
      if( j < 0 )
         bound = term.second;
      else if( i < 0 )
         linear[j] = term.second;
      else if( i == j )
         diagonal[i] = term.second;
   }
   for( const auto& term : polynomial )
   {
      int i = term.first.first;
      int j = term.first.second;
      if( i >= 0 && i != j )
      {
         Dyadic negativehalf(-std::abs(term.second.value), term.second.exponent - 1);
         if( !add(diagonal[i], negativehalf, diagonal[i])
            || !add(diagonal[j], negativehalf, diagonal[j]) )
            return false;
      }
   }
   if( reduction != NULL )
   {
      reduction->constant = exactValue(bound);
      reduction->slope = 0;
      reduction->diagonal.clear();
      reduction->linear.clear();
      for( int i = 0; i < nvars; ++i )
      {
         reduction->diagonal.push_back(exactValue(diagonal[i]));
         reduction->linear.push_back(exactValue(linear[i]));
      }
   }
   for( int i = 0; i < nvars; ++i )
   {
      Dyadic a = diagonal[i];
      Dyadic b = linear[i];
      if( a.value < 0 || (a.value == 0 && b.value != 0) )
         return false;
      if( a.value == 0 )
         continue;
      Int floor;
      if( !floorQuotient(Dyadic(-b.value, b.exponent), Dyadic(a.value, a.exponent + 1), floor) )
         return false;
      if( reduction != NULL )
      {
         Q qa = exactValue(a);
         Q qb = exactValue(b);
         Q left = 2 * qa * Q(floor) + qb;
         Q right = left + 2 * qa;
         reduction->slope += std::max(left < 0 ? Q(-left) : left, right < 0 ? Q(-right) : right);
      }
      Dyadic best;
      for( Int x = floor; x <= floor + 1; ++x )
      {
         Dyadic quadratic;
         Dyadic affine;
         Dyadic value;
         if( !multiply(Dyadic(x), Dyadic(x), quadratic) || !multiply(a, quadratic, quadratic)
            || !multiply(b, Dyadic(x), affine) || !add(quadratic, affine, value) )
            return false;
         if( x == floor || compare(value, best) < 0 )
            best = value;
      }
      if( !add(bound, best, bound) )
         return false;
   }
   return true;
}

const Q UNIT = Q(1) / Q(Z(1) << 53);   /* binary64 unit roundoff */
const Q TINY = Q(1) / Q(Z(1) << 1074); /* gradual-underflow term */

Q absq(const Q& x)
{
   return x < 0 ? Q(-x) : x;
}

/** smallest binary64 value not below x, as an exact upper bound; false if none */
bool ceilq(const Q& x, Q& result)
{
   double value = x.convert_to<double>();
   if( !std::isfinite(value) )
      return false;
   if( Q(value) < x )
      value = std::nextafter(value, INFINITY);
   if( !std::isfinite(value) )
      return false;
   result = Q(value);
   return true;
}

/** glibc 2.34--2.39 dbl-64/e_pow.c states a 0.54-ulp worst-case bound for
 * pow, which SCIP uses for squares; the error is charged as 64u. The same
 * premise and check are used by trim-loss-cells and neighborhood-tours. */
bool powPlatform()
{
#if defined(__GLIBC__) && defined(__x86_64__) && !defined(__FAST_MATH__)
   unsigned major = 0;
   unsigned minor = 0;
   if( std::sscanf(gnu_get_libc_version(), "%u.%u", &major, &minor) != 2 || major != 2 || minor < 34 || minor > 39 )
      return false;
   return std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits == 53
      && FLT_EVAL_METHOD == 0 && std::fegetround() == FE_TONEAREST && (_mm_getcsr() & 0x8040) == 0;
#else
   return false;
#endif
}

/** (m, e): |exact value| <= m and |computed - exact| <= e */
struct Enclosure
{
   Q magnitude;
   Q error;
};

/** bounds SCIP's evaluation error of the row (expr_sum, expr_product,
 * expr_pow in their evaluation order) over the box |x_v| <= box[v] */
bool evaluationError(SCIP_EXPR* expr, const std::map<SCIP_VAR*, Q>& box, Enclosure& result, Capture& work, int depth = 0)
{
   /* Every visit is charged: shared subexpressions are evaluated per use. */
   if( expr == NULL || depth > MAXDEPTH || !work.charge(1) )
      return false;
   auto times = [](const Enclosure& a, const Enclosure& b, Enclosure& out) {
      return ceilq(a.magnitude * b.magnitude, out.magnitude)
         && ceilq(a.magnitude * b.error + b.magnitude * a.error + a.error * b.error
            + UNIT * (a.magnitude + a.error) * (b.magnitude + b.error) + TINY, out.error);
   };
   auto plus = [](const Enclosure& a, const Enclosure& b, Enclosure& out) {
      return ceilq(a.magnitude + b.magnitude, out.magnitude)
         && ceilq(a.error + b.error + UNIT * (a.magnitude + b.magnitude + a.error + b.error) + TINY, out.error);
   };
   const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
   int nchildren = SCIPexprGetNChildren(expr);
   SCIP_EXPR** children = SCIPexprGetChildren(expr);
   if( std::strcmp(name, "val") == 0 )
   {
      result = {absq(Q(SCIPgetValueExprValue(expr))), Q(0)};
      return true;
   }
   if( std::strcmp(name, "var") == 0 )
   {
      auto found = box.find(SCIPgetVarExprVar(expr));
      if( found == box.end() )
         return false;
      result = {found->second, Q(0)};
      return true;
   }
   if( std::strcmp(name, "sum") == 0 )
   {
      Enclosure value{absq(Q(SCIPgetConstantExprSum(expr))), Q(0)};
      for( int i = 0; i < nchildren; ++i )
      {
         Enclosure child;
         Enclosure term;
         Enclosure next;
         if( !evaluationError(children[i], box, child, work, depth + 1)
            || !times({absq(Q(SCIPgetCoefsExprSum(expr)[i])), Q(0)}, child, term) || !plus(value, term, next) )
            return false;
         value = next;
      }
      result = value;
      return true;
   }
   if( std::strcmp(name, "prod") == 0 )
   {
      Enclosure value{absq(Q(SCIPgetCoefExprProduct(expr))), Q(0)};
      for( int i = 0; i < nchildren; ++i )
      {
         Enclosure child;
         Enclosure next;
         if( !evaluationError(children[i], box, child, work, depth + 1) || !times(value, child, next) )
            return false;
         value = next;
      }
      result = value;
      return true;
   }
   if( std::strcmp(name, "pow") == 0 && nchildren == 1 && SCIPgetExponentExprPow(expr) == 2.0 )
   {
      /* |pow(b',2) - b^2| <= 2 m e + e^2 + 64u (m + e)^2 + tiny */
      Enclosure child;
      if( !evaluationError(children[0], box, child, work, depth + 1) )
         return false;
      Q top = child.magnitude + child.error;
      return ceilq(child.magnitude * child.magnitude, result.magnitude)
         && ceilq(2 * child.magnitude * child.error + child.error * child.error + 64 * UNIT * top * top + TINY,
            result.error);
   }
   return false;
}

/** upper bound on sqrt(x) for x >= 0 */
bool sqrtUp(const Q& x, Q& result)
{
   if( x < 0 )
      return false;
   double value = std::sqrt(x.convert_to<double>());
   for( int step = 0; std::isfinite(value) && Q(value) * Q(value) < x; ++step )
   {
      if( step == 64 )
         return false;
      value = std::nextafter(value, INFINITY);
   }
   if( !std::isfinite(value) )
      return false;
   result = Q(value);
   return true;
}

/** Global evaluation model: for every real x at which SCIP's evaluation is
 * finite (a nonfinite node makes the row invalid, hence violated, in the
 * standard build), SCIP's computed row value
 * differs from the exact one by at most K (1 + sum_i x_i^2).
 *
 * Expanding the tree without cancellation, every tree monomial passes at most
 * D roundings (pow counted as 64, the 64u premise), so the rounding part is at
 * most gamma_D P(|x|), where P evaluates the tree with absolute coefficients.
 * An underflow error tiny at a node is multiplied by its ancestors' siblings,
 * at most C (1 + gamma_D) (1 + sum x^2) with C the product of max(1, A_v(1))
 * over all nodes and coefficients. A square counts its base's roundings
 * twice (2r + 64), which covers the doubling of an incoming relative error. For tree degree <= 2 every monomial is at
 * most 1 + sum x_i^2, so P(|x|) <= P(1) (1 + sum x_i^2). */
struct Tree
{
   Q ones = 0;       /* A(1): absolute evaluation at |x_i| = 1 */
   Q product = 1;    /* C */
   long long roundings = 0;
   int degree = 0;
};

bool treeModel(SCIP_EXPR* expr, Tree& result, Capture& work, int depth = 0)
{
   if( expr == NULL || depth > MAXDEPTH || !work.charge(1) )
      return false;
   const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
   int nchildren = SCIPexprGetNChildren(expr);
   SCIP_EXPR** children = SCIPexprGetChildren(expr);
   auto factor = [](const Q& x) { return std::max(Q(1), x); };
   Tree value;
   if( std::strcmp(name, "val") == 0 )
      value.ones = absq(Q(SCIPgetValueExprValue(expr)));
   else if( std::strcmp(name, "var") == 0 )
   {
      value.ones = 1;
      value.degree = 1;
   }
   else if( std::strcmp(name, "sum") == 0 || std::strcmp(name, "prod") == 0 )
   {
      bool sum = std::strcmp(name, "sum") == 0;
      value.ones = absq(Q(sum ? SCIPgetConstantExprSum(expr) : SCIPgetCoefExprProduct(expr)));
      value.product = sum ? Q(1) : factor(value.ones);
      for( int i = 0; i < nchildren; ++i )
      {
         Tree child;
         if( !treeModel(children[i], child, work, depth + 1) )
            return false;
         value.roundings += child.roundings + 2;
         value.product *= child.product;
         if( sum )
         {
            Q coefficient = absq(Q(SCIPgetCoefsExprSum(expr)[i]));
            value.ones += coefficient * child.ones;
            value.product *= factor(coefficient);
            value.degree = std::max(value.degree, child.degree);
         }
         else
         {
            value.ones *= child.ones;
            value.degree += child.degree;
         }
      }
   }
   else if( std::strcmp(name, "pow") == 0 && nchildren == 1 && SCIPgetExponentExprPow(expr) == 2.0 )
   {
      Tree child;
      if( !treeModel(children[0], child, work, depth + 1) )
         return false;
      value.ones = child.ones * child.ones;
      value.product = child.product * child.product;
      value.roundings = 2 * child.roundings + 64;
      value.degree = 2 * child.degree;
   }
   else
      return false;
   value.product *= factor(value.ones);
   /* Cap the rounding count before it can overflow; the caller refuses
    * long before gamma_D reaches 1/2. */
   if( value.roundings > (Int(1) << 40) || value.degree > 2 || !ceilq(value.ones, value.ones) || !ceilq(value.product, value.product) )
      return false;
   result = value;
   return true;
}

/** what an attempt proved: the exact gap and the allowance it must exceed */
struct Margin
{
   double gap = 0;
   double integrality = 0;
   double tolerance = 0;
   double evaluation = 0;
};

/** applies the same exact bound to the row's own expression and sides; the
 * gap must exceed the allowance of every point SCIP accepts */
bool rowContradiction(SCIP* scip, SCIP_CONS* cons, Capture& capture, const Polynomial& polynomial, bool live,
   Margin* margin = NULL)
{
   Q tau = Q(SCIPfeastol(scip));
   if( !(tau > 0 && tau < Q(1) / 1000) || !powPlatform() )
      return false;
   /* Stored bounds widened by SCIP's relative bound check. Original rows
    * read original bounds, live rows the current global bounds. */
   Q threshold = tau * (1 + 4 * UNIT);
   int nvars = int(capture.variables.size());
   std::vector<Q> stored(nvars, Q(-1));
   for( const auto& variable : capture.variables )
   {
      SCIP_VAR* var = variable.first;
      bool original = SCIPvarIsOriginal(var);
      double lb = original ? SCIPvarGetLbOriginal(var) : SCIPvarGetLbGlobal(var);
      double ub = original ? SCIPvarGetUbOriginal(var) : SCIPvarGetUbGlobal(var);
      /* SCIP checks integrality and bounds of active transformed variables
       * only; an aggregated one gets a reconstructed, unchecked value. A live
       * row must therefore name active transformed variables only, and an
       * original row original variables only. */
      if( live ? (original || !SCIPvarIsActive(var)) : !original )
         return false;
      if( !std::isfinite(lb) || !std::isfinite(ub) || SCIPisInfinity(scip, -lb) || SCIPisInfinity(scip, ub) )
         continue;
      Q low = Q(lb) - threshold * std::max(Q(1), absq(Q(lb))) / (1 - threshold);
      Q high = Q(ub) + threshold * std::max(Q(1), absq(Q(ub))) / (1 - threshold);
      if( !ceilq(std::max(absq(low), absq(high)), stored[variable.second]) )
         return false;
   }
   Tree tree;
   if( !treeModel(SCIPgetExprNonlinear(cons), tree, capture) || Q(tree.roundings + 1) * UNIT >= Q(1) / 2 )
      return false;
   Q gamma = Q(tree.roundings) * UNIT / (1 - Q(tree.roundings) * UNIT);
   Q K = gamma * tree.ones + Q(tree.roundings + 1) * TINY * tree.product * (1 + gamma);
   /* SCIP rejects the row if fl(activity - side) > feastol (absolute). */
   Q tolerance = tau / (1 - UNIT);
   for( int side = 0; side < 2; ++side )
   {
      double rhs = side == 0 ? SCIPgetRhsNonlinear(cons) : -SCIPgetLhsNonlinear(cons);
      if( !std::isfinite(rhs) || SCIPisInfinity(scip, std::abs(rhs)) )
         continue;
      /* Charge the side copy and lower-bound passes before coefficient work. */
      if( !capture.charge(3 * polynomial.size() + 20 * capture.variables.size()) )
         return false;
      Polynomial signedpoly = polynomial;
      if( side == 1 )
         for( auto& term : signedpoly )
            term.second.value = -term.second.value;
      Dyadic bound;
      Dyadic sidevalue;
      Reduction reduction;
      if( !lowerBound(signedpoly, nvars, bound, &reduction) || !fromDouble(rhs, sidevalue) )
         continue;
      Q gap = exactValue(bound) - exactValue(sidevalue);
      if( gap <= tolerance )
         continue;
      /* A box of every accepted point. Without finite stored bounds, the row
       * itself gives one: accepted points satisfy sum_i ((a_i - K) x_i^2 +
       * d_i x_i) <= rhs + tolerance + K - c. */
      std::vector<Q> box = stored;
      bool unbounded = std::any_of(box.begin(), box.end(), [](const Q& x) { return x < 0; });
      if( unbounded )
      {
         Q W = Q(rhs) + tolerance + K - reduction.constant;
         std::vector<Q> minimum(nvars);
         Q sum = 0;
         bool usable = true;
         for( int i = 0; i < nvars && usable; ++i )
         {
            Q A = reduction.diagonal[i] - K;
            usable = A > 0;
            if( usable )
            {
               minimum[i] = -reduction.linear[i] * reduction.linear[i] / (4 * A);
               sum += minimum[i];
            }
         }
         if( !usable )
            continue;
         for( int i = 0; i < nvars; ++i )
         {
            Q A = reduction.diagonal[i] - K;
            Q d = reduction.linear[i];
            Q discriminant = d * d + 4 * A * (W - (sum - minimum[i]));
            Q root;
            Q radius = 0;
            if( discriminant >= 0 && (!sqrtUp(discriminant, root) || !ceilq((absq(d) + root) / (2 * A), radius)) )
               return false;
            if( box[i] < 0 || radius < box[i] )
               box[i] = radius;
         }
      }
      std::map<SCIP_VAR*, Q> boxmap;
      Q largest = 0;
      for( const auto& variable : capture.variables )
      {
         boxmap[variable.first] = box[variable.second];
         largest = std::max(largest, box[variable.second]);
      }
      Enclosure evaluation;
      if( !evaluationError(SCIPgetExprNonlinear(cons), boxmap, evaluation, capture) )
         return false;
      /* An accepted integer value x satisfies x - floor(x + tau) <= tau in
       * binary64, so its distance to an integer is at most iota. */
      Q iota = tau * (1 + 2 * UNIT) + UNIT * (largest + 1);
      Q integrality = iota * reduction.slope;
      if( margin != NULL )
      {
         margin->gap = gap.convert_to<double>();
         margin->integrality = integrality.convert_to<double>();
         margin->tolerance = tolerance.convert_to<double>();
         margin->evaluation = evaluation.error.convert_to<double>();
      }
      if( gap > integrality + tolerance + evaluation.error )
         return true;
   }
   return false;
}

static SCIP_DECL_PRESOLCOPY(presolCopyIntegerenergy)
{
   SCIP_CALL( SCIPincludePresolIntegerenergy(scip) );
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(presolExecIntegerenergy)
{
   SCIP_Bool enabled;
   *result = SCIP_DIDNOTRUN;
   SCIP_CALL( SCIPgetBoolParam(scip, "presolving/integerenergy/enabled", &enabled) );
   if( !enabled || SCIPisStopped(scip) )
      return SCIP_OKAY;
   *result = SCIP_DIDNOTFIND;
   /* An infeasibility proof refuses whenever SCIP holds a solution. */
   if( SCIPgetNSols(scip) > 0 )
      return SCIP_OKAY;
   double prooftolerance = SCIPfeastol(scip);

   /* Original rows avoid coefficient-rounding introduced by presolve rewrites.
    * A single original row is enough for an infeasibility certificate. */
   SCIP_CONS** conss = SCIPgetOrigConss(scip);
   int nconss = SCIPgetNOrigConss(scip);
   if( nconss > 1024 )
      return SCIP_OKAY;
   int work = 0;
   for( int c = 0; c < nconss && work < MAXWORK && !SCIPisStopped(scip); ++c )
   {
      SCIP_CONS* cons = conss[c];
      SCIP_CONS* transformed = NULL;
      SCIP_CALL( SCIPgetTransformedCons(scip, cons, &transformed) );
      if( transformed == NULL || SCIPconsIsDeleted(transformed) || !SCIPconsIsEnabled(transformed)
         || !SCIPconsIsActive(transformed) || SCIPconsIsModifiable(transformed)
         || !SCIPconsIsEnforced(transformed) || !SCIPconsIsChecked(transformed)
         || SCIPconsIsDeleted(cons) || !SCIPconsIsEnforced(cons)
         || !SCIPconsIsChecked(cons) || SCIPconsIsModifiable(cons)
         || std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)), "nonlinear") != 0
         || std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(transformed)), "nonlinear") != 0 )
         continue;
      Capture capture;
      capture.work = work;
      Polynomial polynomial;
      bool captured = capture.read(SCIPgetExprNonlinear(cons), polynomial);
      work = capture.work;
      if( !captured )
         continue;
      /* A caller may relax transformed variable types after transformation.
       * The source proof requires integrality in the live model as well. */
      bool integral = true;
      for( const auto& variable : capture.variables )
      {
         SCIP_VAR* transformedvar = NULL;
         SCIP_CALL( SCIPgetTransformedVar(scip, variable.first, &transformedvar) );
         if( transformedvar == NULL || (SCIPvarGetType(transformedvar) != SCIP_VARTYPE_BINARY
            && SCIPvarGetType(transformedvar) != SCIP_VARTYPE_INTEGER) )
         {
            integral = false;
            break;
         }
      }
      if( !integral )
         continue;
      Margin margin;
      bool originalcontradiction = rowContradiction(scip, cons, capture, polynomial, false, &margin);
      work = capture.work;
      if( !originalcontradiction )
         continue;

      /* Generic expression setters can legally alter a transformed expression
       * without altering retained original syntax. Prove a contradiction in
       * the live row independently, rather than trusting source identity. */
      Capture livecapture;
      livecapture.work = work;
      Polynomial livepolynomial;
      bool livecontradiction = livecapture.read(SCIPgetExprNonlinear(transformed), livepolynomial)
         && rowContradiction(scip, transformed, livecapture, livepolynomial, true);
      work = livecapture.work;
      if( !livecontradiction || SCIPisStopped(scip) || SCIPgetNSols(scip) > 0 )
         continue;
      SCIPverbMessage(scip, SCIP_VERBLEVEL_NORMAL, NULL,
         "integerenergy: exact graph-square certificate proves original and live row <%s> infeasible\n",
         SCIPconsGetName(cons));
      SCIPverbMessage(scip, SCIP_VERBLEVEL_NORMAL, NULL,
         "integerenergy: margin gap=%.6e allowance=%.6e integrality=%.6e tolerance=%.6e evaluation=%.6e\n",
         margin.gap, margin.integrality + margin.tolerance + margin.evaluation, margin.integrality,
         margin.tolerance, margin.evaluation);
      /* A message handler may have stored a solution or changed the
       * tolerance or floating-point environment the proof used. */
      if( SCIPgetNSols(scip) > 0 || SCIPfeastol(scip) != prooftolerance || !powPlatform() )
         return SCIP_OKAY;
      *result = SCIP_CUTOFF;
      return SCIP_OKAY;
   }
   return SCIP_OKAY;
}
}

SCIP_RETCODE SCIPincludePresolIntegerenergy(SCIP* scip)
{
   SCIP_PRESOL* presol;
   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, "integerenergy",
      "exact graph-square lower bounds for integer quadratic rows", 10000000, 1,
      SCIP_PRESOLTIMING_FAST, presolExecIntegerenergy, NULL) );
   SCIP_CALL( SCIPsetPresolCopy(scip, presol, presolCopyIntegerenergy) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/integerenergy/enabled",
      "enable exact integer graph-square infeasibility certificates", NULL, TRUE, TRUE, NULL, NULL) );
   return SCIP_OKAY;
}
