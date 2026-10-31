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
 */

#include "scip/presol_integerenergy.h"
#include "scip/scip.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_cons.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"
#include "scip/pub_var.h"

#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <map>
#include <utility>
#include <vector>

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

/** returns an exact lower bound over all integer points; original variable
 * bounds are deliberately relaxed. */
bool lowerBound(const Polynomial& polynomial, int nvars, Dyadic& bound)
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

/** applies the same exact bound to the row's own expression and sides */
bool rowContradiction(SCIP* scip, SCIP_CONS* cons, Capture& capture, const Polynomial& polynomial)
{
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
      Dyadic gap;
      Dyadic tolerance;
      if( lowerBound(signedpoly, int(capture.variables.size()), bound)
         && fromDouble(rhs, sidevalue) && fromDouble(SCIPfeastol(scip), tolerance)
         && add(bound, Dyadic(-sidevalue.value, sidevalue.exponent), gap)
         && compare(gap, tolerance) > 0 )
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
      bool originalcontradiction = rowContradiction(scip, cons, capture, polynomial);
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
         && rowContradiction(scip, transformed, livecapture, livepolynomial);
      work = livecapture.work;
      if( !livecontradiction || SCIPisStopped(scip) )
         continue;
      SCIPverbMessage(scip, SCIP_VERBLEVEL_NORMAL, NULL,
         "integerenergy: exact graph-square certificate proves original and live row <%s> infeasible\n",
         SCIPconsGetName(cons));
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
      "enable exact integer graph-square infeasibility certificates", NULL, TRUE, FALSE, NULL, NULL) );
   return SCIP_OKAY;
}
