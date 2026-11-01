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

/**@file presol_finiteenergycover.cpp
 * @brief exact finite covers of integer energy and network fibers
 *
 * Complete covers are derived from separable integer minima, low-energy
 * bipartite balance fibers, or binary network chords. Only a complete cover
 * and an exactly feasible attaining point permit optimum-preserving fixings.
 * Every original row is matched to its current exact polynomial, and the
 * winner is checked against current bounds and both original and current
 * native models before use.
 */

#include "scip/presol_finiteenergycover.h"
#include "scip/scip.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_cons.h"
#include "scip/pub_expr.h"
#include "scip/pub_event.h"
#include "scip/pub_var.h"
#include "scip/scip_benders.h"
#include "scip/scip_pricer.h"
#include "scip/scip_event.h"

#include <algorithm>
#include <new>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <map>
#include <queue>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace
{
using Int = std::int64_t;
constexpr Int CAP = Int(1) << 60;
constexpr int MAXVARS = 256;
constexpr int MAXROWS = 128;
constexpr int MAXTERMS = 4096;
constexpr int MAXPOINTS = 2048;
constexpr int MAXRESOURCEPAIRS = 32;

struct Decline {};

void demand(bool condition)
{
   if( !condition )
      throw Decline();
}

Int gcd(Int a, Int b)
{
   a = std::abs(a);
   b = std::abs(b);
   while( b != 0 )
   {
      Int rest = a % b;
      a = b;
      b = rest;
   }
   return a;
}

Int times(Int a, Int b)
{
   demand(a == 0 || b == 0 || std::abs(a) <= CAP / std::abs(b));
   return a * b;
}

Int plus(Int a, Int b)
{
   demand(!((b > 0 && a > CAP - b) || (b < 0 && a < -CAP - b)));
   return a + b;
}

/** Exact bounded fractions; cross cancellation precedes multiplication.
 * A representation that exceeds the cap declines instead of rounding. */
struct Fraction
{
   Int n;
   Int d;
   Fraction(Int numerator = 0, Int denominator = 1) : n(numerator), d(denominator)
   {
      demand(n >= -CAP && n <= CAP && d > 0 && d <= CAP);
      Int common = gcd(n, d);
      n /= common;
      d /= common;
   }
   static Fraction real(double value)
   {
      demand(std::isfinite(value));
      if( value == 0.0 )
         return Fraction();
      int exponent;
      double fraction = std::frexp(value, &exponent);
      Int numerator = static_cast<Int>(std::ldexp(fraction, 53));
      exponent -= 53;
      while( numerator % 2 == 0 )
      {
         numerator /= 2;
         ++exponent;
      }
      if( exponent >= 0 )
      {
         demand(exponent <= 60 && std::abs(numerator) <= (CAP >> exponent));
         return Fraction(numerator * (Int(1) << exponent));
      }
      demand(exponent >= -60);
      return Fraction(numerator, Int(1) << -exponent);
   }
   bool zero() const { return n == 0; }
   Fraction operator-() const { return Fraction(-n, d); }
   Fraction operator+(Fraction other) const
   {
      Int common = gcd(d, other.d);
      return Fraction(plus(times(n, other.d / common), times(other.n, d / common)),
         times(d / common, other.d));
   }
   Fraction operator-(Fraction other) const { return *this + -other; }
   Fraction operator*(Fraction other) const
   {
      Int first = gcd(n, other.d);
      Int second = gcd(other.n, d);
      return Fraction(times(n / first, other.n / second), times(d / second, other.d / first));
   }
   Fraction operator/(Fraction other) const
   {
      demand(other.n != 0);
      return *this * Fraction(other.n < 0 ? -other.d : other.d, std::abs(other.n));
   }
   bool operator==(Fraction other) const { return n == other.n && d == other.d; }
   bool operator!=(Fraction other) const { return !(*this == other); }
   int compare(Fraction other) const
   {
      if( n < 0 && other.n >= 0 ) return -1;
      if( n >= 0 && other.n < 0 ) return 1;
      Int a = std::abs(n);
      Int b = d;
      Int c = std::abs(other.n);
      Int e = other.d;
      int direction = n < 0 ? -1 : 1;
      for(;;)
      {
         Int aq = a / b;
         Int cq = c / e;
         if( aq != cq ) return direction * (aq < cq ? -1 : 1);
         a %= b;
         c %= e;
         if( a == 0 || c == 0 ) return direction * (a == 0 ? (c == 0 ? 0 : -1) : 1);
         std::swap(a, b);
         std::swap(c, e);
         direction = -direction;
      }
   }
   bool operator<(Fraction other) const { return compare(other) < 0; }
   bool operator>(Fraction other) const { return compare(other) > 0; }
   bool operator<=(Fraction other) const { return compare(other) <= 0; }
   Int floor() const { return n / d - (n < 0 && n % d != 0 ? 1 : 0); }
   Int ceil() const { return -(-*this).floor(); }
   double exactDouble() const
   {
      double value = double(n) / double(d);
      demand(real(value) == *this);
      return value;
   }
};

using Term = std::pair<int, int>;
using Polynomial = std::map<Term, Fraction>;

struct Budget
{
   SCIP* scip = NULL;
   double timelimit = 0.0;
   unsigned polls = 0;
   int remaining = 200000;
   std::chrono::steady_clock::time_point deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(50);
   explicit Budget(SCIP* solver = NULL) : scip(solver)
   {
      if( scip != NULL ) demand(SCIPgetRealParam(scip, "limits/time", &timelimit) == SCIP_OKAY);
   }
   void use(std::size_t amount = 1)
   {
      demand(amount <= std::size_t(remaining));
      remaining -= int(amount);
      demand(std::chrono::steady_clock::now() <= deadline);
      if( scip != NULL && (amount == 0 || (++polls & 63u) == 1u) )
         demand(!SCIPisStopped(scip) && SCIPgetSolvingTime(scip) < timelimit);
   }
};

Fraction tolerance(SCIP* scip)
{
   /* This is an admission margin, not a model coefficient. Round it upward
    * to a bounded dyadic so a tiny binary64 tolerance needs no large
    * denominator and the guard stays conservative. */
   double scaled = std::ceil(std::ldexp(SCIPfeastol(scip), 40));
   demand(std::isfinite(scaled) && scaled >= 0.0 && scaled <= double(CAP));
   return Fraction(static_cast<Int>(scaled), Int(1) << 40);
}

void insert(Polynomial& polynomial, Term term, Fraction value)
{
   auto found = polynomial.find(term);
   if( found != polynomial.end() )
   {
      value = found->second + value;
      if( value.zero() ) polynomial.erase(found);
      else found->second = value;
   }
   else if( !value.zero() )
   {
      demand(polynomial.size() < MAXTERMS);
      polynomial.emplace(term, value);
   }
}

Fraction coefficient(const Polynomial& polynomial, Term term)
{
   auto found = polynomial.find(term);
   return found == polynomial.end() ? Fraction() : found->second;
}

Polynomial scaled(const Polynomial& polynomial, Fraction scale, Budget& budget)
{
   budget.use(polynomial.size());
   Polynomial result;
   for( const auto& term : polynomial ) insert(result, term.first, term.second * scale);
   return result;
}

Polynomial merged(Polynomial left, const Polynomial& right, Budget& budget)
{
   budget.use(right.size());
   for( const auto& term : right ) insert(left, term.first, term.second);
   return left;
}

struct Reader
{
   SCIP* scip;
   const std::map<SCIP_VAR*, int>& indices;
   Budget& budget;
   std::map<SCIP_EXPR*, Polynomial> cache;
   Reader(SCIP* solver, const std::map<SCIP_VAR*, int>& map, Budget& limit) : scip(solver), indices(map), budget(limit) {}

   Polynomial product(const Polynomial& first, const Polynomial& second)
   {
      Polynomial result;
      for( const auto& a : first )
         for( const auto& b : second )
         {
            budget.use();
            int positions[4] = {a.first.first, a.first.second, b.first.first, b.first.second};
            std::sort(positions, positions + 4);
            demand(positions[1] < 0);
            insert(result, Term(positions[2], positions[3]), a.second * b.second);
         }
      return result;
   }
   Polynomial read(SCIP_EXPR* expression, int depth = 0)
   {
      budget.use();
      demand(expression != NULL && depth <= 64);
      auto cached = cache.find(expression);
      if( cached != cache.end() )
      {
         budget.use(cached->second.size());
         return cached->second;
      }
      const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expression));
      int nchildren = SCIPexprGetNChildren(expression);
      SCIP_EXPR** children = SCIPexprGetChildren(expression);
      Polynomial result;
      if( std::strcmp(name, "val") == 0 )
         insert(result, Term(-1, -1), Fraction::real(SCIPgetValueExprValue(expression)));
      else if( std::strcmp(name, "var") == 0 )
      {
         auto variable = indices.find(SCIPgetVarExprVar(expression));
         demand(variable != indices.end());
         insert(result, Term(-1, variable->second), Fraction(1));
      }
      else if( std::strcmp(name, "sum") == 0 )
      {
         insert(result, Term(-1, -1), Fraction::real(SCIPgetConstantExprSum(expression)));
         for( int i = 0; i < nchildren; ++i )
         {
            Polynomial child = read(children[i], depth + 1);
            child = scaled(child, Fraction::real(SCIPgetCoefsExprSum(expression)[i]), budget);
            result = merged(std::move(result), child, budget);
         }
      }
      else if( std::strcmp(name, "prod") == 0 )
      {
         insert(result, Term(-1, -1), Fraction::real(SCIPgetCoefExprProduct(expression)));
         for( int i = 0; i < nchildren; ++i )
            result = product(result, read(children[i], depth + 1));
      }
      else if( std::strcmp(name, "pow") == 0 && nchildren == 1 && SCIPgetExponentExprPow(expression) == 2.0 )
      {
         Polynomial child = read(children[0], depth + 1);
         result = product(child, child);
      }
      else throw Decline();
      budget.use(result.size());
      cache.emplace(expression, result);
      return result;
   }
   Polynomial constraint(SCIP_CONS* cons)
   {
      const char* name = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      if( std::strcmp(name, "nonlinear") == 0 ) return read(SCIPgetExprNonlinear(cons));
      demand(std::strcmp(name, "linear") == 0);
      int size = SCIPgetNVarsLinear(scip, cons);
      SCIP_VAR** vars = SCIPgetVarsLinear(scip, cons);
      SCIP_Real* values = SCIPgetValsLinear(scip, cons);
      budget.use(size);
      Polynomial result;
      for( int i = 0; i < size; ++i )
      {
         auto found = indices.find(vars[i]);
         demand(found != indices.end());
         insert(result, Term(-1, found->second), Fraction::real(values[i]));
      }
      return result;
   }
};

struct Row
{
   Polynomial polynomial;
   bool haslower;
   bool hasupper;
   Fraction lower;
   Fraction upper;
};

void normalize(Row& row)
{
   Fraction constant = coefficient(row.polynomial, Term(-1, -1));
   row.polynomial.erase(Term(-1, -1));
   if( row.haslower ) row.lower = row.lower - constant;
   if( row.hasupper ) row.upper = row.upper - constant;
}

Row readRow(SCIP* scip, SCIP_CONS* cons, Reader& reader)
{
   bool linear = std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)), "linear") == 0;
   double lower = linear ? SCIPgetLhsLinear(scip, cons) : SCIPgetLhsNonlinear(cons);
   double upper = linear ? SCIPgetRhsLinear(scip, cons) : SCIPgetRhsNonlinear(cons);
   Row row;
   row.polynomial = reader.constraint(cons);
   row.haslower = !SCIPisInfinity(scip, -lower);
   row.hasupper = !SCIPisInfinity(scip, upper);
   if( row.haslower ) row.lower = Fraction::real(lower);
   if( row.hasupper ) row.upper = Fraction::real(upper);
   return row;
}

Polynomial substitute(const Polynomial& polynomial, const std::vector<bool>& fixed,
   const std::vector<Fraction>& values, Budget& budget)
{
   budget.use(polynomial.size());
   Polynomial result;
   for( const auto& term : polynomial )
   {
      int i = term.first.first;
      int j = term.first.second;
      Fraction value = term.second;
      if( i >= 0 && fixed[i] ) { value = value * values[i]; i = -1; }
      if( j >= 0 && fixed[j] ) { value = value * values[j]; j = -1; }
      if( i > j ) std::swap(i, j);
      insert(result, Term(i, j), value);
   }
   return result;
}

Fraction evaluate(const Polynomial& polynomial, const std::vector<Fraction>& point, Budget& budget)
{
   budget.use(polynomial.size());
   Fraction result;
   for( const auto& term : polynomial )
   {
      Fraction value = term.second;
      if( term.first.first >= 0 ) value = value * point[term.first.first];
      if( term.first.second >= 0 ) value = value * point[term.first.second];
      result = result + value;
   }
   return result;
}

struct Model
{
   SCIP* scip;
   Budget budget;
   std::vector<SCIP_VAR*> original;
   std::vector<SCIP_VAR*> current;
   std::vector<bool> fixed;
   std::vector<Fraction> point;
   std::vector<int> active;
   std::vector<Row> rows;
   Polynomial objective;
   int carrier = -1;
   Polynomial carrierformula;

   explicit Model(SCIP* solver) : scip(solver), budget(solver) {}
   bool within(int i, Fraction value) const
   {
      double lower = SCIPvarGetLbGlobal(current[i]);
      double upper = SCIPvarGetUbGlobal(current[i]);
      if( !SCIPisInfinity(scip, -lower) && value < Fraction::real(lower) ) return false;
      if( !SCIPisInfinity(scip, upper) && value > Fraction::real(upper) ) return false;
      return true;
   }
   bool feasible(std::vector<Fraction>& candidate)
   {
      budget.use(original.size());
      if( carrier >= 0 ) candidate[carrier] = evaluate(carrierformula, candidate, budget);
      for( std::size_t i = 0; i < original.size(); ++i )
         if( !within(int(i), candidate[i]) ) return false;
      for( const Row& row : rows )
      {
         Fraction value = evaluate(row.polynomial, candidate, budget);
         if( (row.haslower && value < row.lower) || (row.hasupper && value > row.upper) ) return false;
      }
      return true;
   }
};

bool safeHandler(const char* name)
{
   const char* known[] = {"integral", "components", "fixedvar", "exactsol", "countsols", "benders", "benderslp"};
   for( const char* candidate : known ) if( std::strcmp(name, candidate) == 0 ) return true;
   return false;
}

bool safeEventHandler(const char* name)
{
   /* Only the pinned default plugin implementations are recognized. Added
    * event handlers, and replacing default plugin callbacks or data, are
    * outside this static-model proof contract. In particular, solution and
    * fixing events must not let user code mutate a completed proof. */
   const char* known[] = {
      "ConflictStore", "Nlpdiving", "SOS1", "SOS2", "and", "bounddisjunction",
      "cardinality", "cumulative", "estim", "event_shadowtree", "eventhdlr_distribution",
      "eventhdlr_distributiondiving", "eventhdlrshiftandpropagate", "exactlinear", "genvbounds",
      "indicatorbound", "indicatorlinconsbound", "indicatorrestart", "intobj", "knapsack", "linear",
      "linking", "logicor", "nlpEventHdlr", "nonlinear_boundchange", "nonlinear_newsolution", "or",
      "pseudoobj", "setppc", "softtimelimit", "solvingphase", "subnlp", "symmetry_orbital",
      "symmetry_orbitopal_eventhdlr", "varbound", "vbounds", "xor"
   };
   for( const char* candidate : known ) if( std::strcmp(name, candidate) == 0 ) return true;
   return false;
}

bool noVariableRelations(SCIP_VAR* variable)
{
   /* These restrictions can exist without a source constraint and are not
    * all checked by SCIPcheckSol. A row-based optimum proof cannot use them
    * to establish that its attaining point is feasible. */
   if( SCIPvarGetNVlbs(variable) != 0 || SCIPvarGetNVubs(variable) != 0
      || SCIPvarGetNCliques(variable, FALSE) != 0 || SCIPvarGetNCliques(variable, TRUE) != 0 ) return false;
   /* SCIPvarFix removes implication lists before deactivating fixed variables;
    * the public implication getters require an active variable. */
   if( !SCIPvarIsActive(variable) ) return SCIPvarGetStatus(variable) == SCIP_VARSTATUS_FIXED;
   return SCIPvarGetNImpls(variable, FALSE) == 0 && SCIPvarGetNImpls(variable, TRUE) == 0;
}

void capture(Model& model)
{
   SCIP* scip = model.scip;
   model.budget.use(0);
   demand(SCIPallowStrongDualReds(scip) && SCIPgetNActivePricers(scip) == 0 && SCIPgetNActiveBenders(scip) == 0);
   for( int h = 0; h < SCIPgetNEventhdlrs(scip); ++h )
   {
      model.budget.use();
      demand(safeEventHandler(SCIPeventhdlrGetName(SCIPgetEventhdlrs(scip)[h])));
   }
   if( SCIPgetParam(scip, "constraints/countsols/active") != NULL )
   {
      SCIP_Bool counting;
      demand(SCIPgetBoolParam(scip, "constraints/countsols/active", &counting) == SCIP_OKAY && !counting);
   }
   int nvars = SCIPgetNOrigVars(scip);
   int nrows = SCIPgetNOrigConss(scip);
   demand(nvars > 0 && nvars <= MAXVARS && nrows <= MAXROWS);
   model.original.assign(SCIPgetOrigVars(scip), SCIPgetOrigVars(scip) + nvars);
   model.current.resize(nvars);
   model.fixed.resize(nvars);
   model.point.resize(nvars);
   std::map<SCIP_VAR*, int> originalmap;
   std::map<SCIP_VAR*, int> currentmap;
   Polynomial originalobjective;
   Polynomial currentobjective;
   int sense = SCIPgetObjsense(scip) == SCIP_OBJSENSE_MINIMIZE ? 1 : -1;
   insert(originalobjective, Term(-1, -1), Fraction::real(SCIPgetOrigObjoffset(scip)) * Fraction(sense));
   insert(currentobjective, Term(-1, -1), Fraction::real(SCIPgetTransObjoffset(scip)));
   for( int i = 0; i < nvars; ++i )
   {
      model.budget.use();
      SCIP_VAR* original = model.original[i];
      SCIP_VAR* current = NULL;
      demand(SCIPgetTransformedVar(scip, original, &current) == SCIP_OKAY && current != NULL);
      model.current[i] = current;
      demand(originalmap.emplace(original, i).second && currentmap.emplace(current, i).second);
      SCIP_VARSTATUS status = SCIPvarGetStatus(current);
      demand(status == SCIP_VARSTATUS_LOOSE || status == SCIP_VARSTATUS_COLUMN || status == SCIP_VARSTATUS_FIXED);
      demand(SCIPvarGetType(original) == SCIPvarGetType(current));
      demand(noVariableRelations(original) && noVariableRelations(current));
      demand(SCIPvarGetHolelistOriginal(original) == NULL && SCIPvarGetHolelistGlobal(current) == NULL
         && SCIPvarGetHolelistLocal(current) == NULL);
      demand(SCIPisInfinity(scip, -SCIPvarGetLbLazy(original)) && SCIPisInfinity(scip, SCIPvarGetUbLazy(original)));
      demand(SCIPisInfinity(scip, -SCIPvarGetLbLazy(current)) && SCIPisInfinity(scip, SCIPvarGetUbLazy(current)));
      double olower = SCIPvarGetLbOriginal(original);
      double oupper = SCIPvarGetUbOriginal(original);
      double lower = SCIPvarGetLbGlobal(current);
      double upper = SCIPvarGetUbGlobal(current);
      demand(SCIPvarGetLbLocal(current) == lower && SCIPvarGetUbLocal(current) == upper);
      demand(lower >= olower && upper <= oupper && lower <= upper);
      if( olower == oupper ) demand(lower == olower && upper == oupper);
      model.fixed[i] = lower == upper;
      if( !model.fixed[i] ) demand(SCIPvarIsActive(current));
      if( model.fixed[i] )
      {
         model.point[i] = Fraction::real(lower);
         if( SCIPvarGetType(original) != SCIP_VARTYPE_CONTINUOUS ) demand(model.point[i].d == 1);
      }
      else if( SCIPvarGetType(original) == SCIP_VARTYPE_BINARY || SCIPvarGetType(original) == SCIP_VARTYPE_INTEGER )
         model.active.push_back(i);
      else
      {
         demand(SCIPvarGetType(original) == SCIP_VARTYPE_CONTINUOUS && model.carrier < 0
            && SCIPvarGetImplType(original) == SCIP_IMPLINTTYPE_NONE
            && SCIPvarGetImplType(current) == SCIP_IMPLINTTYPE_NONE);
         demand(SCIPisInfinity(scip, -lower) && SCIPisInfinity(scip, upper));
         model.carrier = i;
      }
      insert(originalobjective, Term(-1, i), Fraction::real(SCIPvarGetObj(original)) * Fraction(sense));
      insert(currentobjective, Term(-1, i), Fraction::real(SCIPvarGetObj(current)));
   }
   demand(SCIPgetNVars(scip) <= nvars && SCIPgetNFixedVars(scip) <= nvars);
   for( int i = 0; i < SCIPgetNVars(scip); ++i )
   {
      model.budget.use();
      demand(currentmap.count(SCIPgetVars(scip)[i]) == 1);
   }
   for( int i = 0; i < SCIPgetNFixedVars(scip); ++i )
   {
      model.budget.use();
      SCIP_VAR* variable = SCIPgetFixedVars(scip)[i];
      demand(currentmap.count(variable) == 1 && SCIPvarGetStatus(variable) == SCIP_VARSTATUS_FIXED);
   }
   originalobjective = substitute(originalobjective, model.fixed, model.point, model.budget);
   currentobjective = substitute(currentobjective, model.fixed, model.point, model.budget);
   Fraction factor(1);
   bool chosen = false;
   for( const auto& term : originalobjective )
      if( term.first.second >= 0 )
      {
         factor = coefficient(currentobjective, term.first) / term.second;
         demand(factor.n > 0);
         chosen = true;
         break;
      }
   for( int i = 0; i < nvars; ++i )
      demand(coefficient(currentobjective, Term(-1, i)) == coefficient(originalobjective, Term(-1, i)) * factor);
   (void)chosen;
   model.objective = originalobjective;

   Reader originalreader(scip, originalmap, model.budget);
   Reader currentreader(scip, currentmap, model.budget);
   std::set<SCIP_CONS*> expected;
   for( int c = 0; c < nrows; ++c )
   {
      SCIP_CONS* original = SCIPgetOrigConss(scip)[c];
      SCIP_CONS* current = NULL;
      demand(SCIPgetTransformedCons(scip, original, &current) == SCIP_OKAY && current != NULL);
      demand(SCIPconsIsChecked(original) && SCIPconsIsEnforced(original) && !SCIPconsIsDeleted(original)
         && !SCIPconsIsModifiable(original) && !SCIPconsIsLocal(original));
      demand(SCIPconsIsChecked(current) && SCIPconsIsEnforced(current) && !SCIPconsIsDeleted(current)
         && SCIPconsIsActive(current) && SCIPconsIsEnabled(current) && !SCIPconsIsModifiable(current)
         && !SCIPconsIsLocal(current) && expected.insert(current).second);
      const char* oldname = SCIPconshdlrGetName(SCIPconsGetHdlr(original));
      const char* newname = SCIPconshdlrGetName(SCIPconsGetHdlr(current));
      demand((std::strcmp(oldname, "linear") == 0 || std::strcmp(oldname, "nonlinear") == 0)
         && (std::strcmp(newname, "linear") == 0 || std::strcmp(newname, "nonlinear") == 0));
      Row oldrow = readRow(scip, original, originalreader);
      Row newrow = readRow(scip, current, currentreader);
      oldrow.polynomial = substitute(oldrow.polynomial, model.fixed, model.point, model.budget);
      newrow.polynomial = substitute(newrow.polynomial, model.fixed, model.point, model.budget);
      normalize(oldrow);
      normalize(newrow);
      demand(oldrow.polynomial == newrow.polynomial && oldrow.haslower == newrow.haslower && oldrow.hasupper == newrow.hasupper
         && (!oldrow.haslower || oldrow.lower == newrow.lower) && (!oldrow.hasupper || oldrow.upper == newrow.upper));
      model.rows.push_back(std::move(oldrow));
   }
   demand(int(expected.size()) == SCIPgetNConss(scip));
   for( int c = 0; c < SCIPgetNConss(scip); ++c ) demand(expected.count(SCIPgetConss(scip)[c]) == 1);
   for( int h = 0; h < SCIPgetNConshdlrs(scip); ++h )
   {
      SCIP_CONSHDLR* handler = SCIPgetConshdlrs(scip)[h];
      if( !SCIPconshdlrNeedsCons(handler) ) demand(safeHandler(SCIPconshdlrGetName(handler)));
      for( int c = 0; c < SCIPconshdlrGetNCheckConss(handler); ++c )
         demand(expected.count(SCIPconshdlrGetCheckConss(handler)[c]) == 1);
   }
   if( model.carrier >= 0 )
   {
      int carrier = model.carrier;
      Fraction objectivecoef = coefficient(model.objective, Term(-1, carrier));
      demand(!objectivecoef.zero());
      int owner = -1;
      Fraction carriercoef;
      for( std::size_t r = 0; r < model.rows.size(); ++r )
         for( const auto& term : model.rows[r].polynomial )
            if( term.first.first == carrier || term.first.second == carrier )
            {
               demand(term.first == Term(-1, carrier) && owner < 0);
               owner = int(r);
               carriercoef = term.second;
            }
      demand(owner >= 0);
      Row& row = model.rows[owner];
      demand(!row.haslower || !row.hasupper || row.lower <= row.upper);
      Fraction ratio = objectivecoef / carriercoef;
      demand(ratio.n > 0 ? row.haslower : row.hasupper);
      Fraction side = ratio.n > 0 ? row.lower : row.upper;
      model.budget.use(row.polynomial.size());
      Polynomial rest = row.polynomial;
      rest.erase(Term(-1, carrier));
      insert(rest, Term(-1, -1), -side);
      model.carrierformula = scaled(rest, Fraction(-1) / carriercoef, model.budget);
      model.objective.erase(Term(-1, carrier));
      model.objective = merged(std::move(model.objective), scaled(model.carrierformula, objectivecoef, model.budget), model.budget);
      /* The owner row attains its selected side by construction. Retain it
       * for the final original-row check, but omit it from cover recognition. */
   }
   demand(!model.active.empty());
}

struct Answer
{
   bool complete = false;
   bool haspoint = false;
   Fraction value;
   std::vector<Fraction> point;
   const char* route = "none";
};

void consider(Model& model, const std::vector<Fraction>& input, Answer& answer)
{
   model.budget.use(input.size());
   std::vector<Fraction> point = input;
   if( !model.feasible(point) ) return;
   Fraction value = evaluate(model.objective, point, model.budget);
   if( !answer.haspoint || value < answer.value )
   {
      answer.haspoint = true;
      answer.value = value;
      answer.point = std::move(point);
   }
}

bool diagonal(const Polynomial& polynomial, Model& model, std::vector<Fraction>& weights,
   std::vector<Fraction>& linear)
{
   model.budget.use(polynomial.size());
   bool quadratic = false;
   for( const auto& term : polynomial )
   {
      if( term.first.first >= 0 && term.first.first != term.first.second ) return false;
      if( term.first.first >= 0 ) quadratic = true;
   }
   if( !quadratic ) return false;
   model.budget.use(2 * model.original.size() + model.active.size() + polynomial.size());
   weights.assign(model.original.size(), Fraction());
   linear.assign(model.original.size(), Fraction());
   for( const auto& term : polynomial )
   {
      int i = term.first.first;
      int j = term.first.second;
      if( i >= 0 && i != j ) return false;
      if( i >= 0 ) weights[i] = term.second;
      else if( j >= 0 ) linear[j] = term.second;
   }
   for( int i : model.active ) if( weights[i].n <= 0 ) return false;
   return true;
}

std::vector<Polynomial> resources(Model& model)
{
   std::vector<Polynomial> result;
   for( const Row& row : model.rows )
   {
      /* Capture established that the carrier's sole occurrence is linear. */
      if( model.carrier >= 0 && !coefficient(row.polynomial, Term(-1, model.carrier)).zero() ) continue;
      if( row.hasupper )
      {
         model.budget.use(row.polynomial.size());
         Polynomial polynomial = row.polynomial;
         insert(polynomial, Term(-1, -1), -row.upper);
         result.push_back(std::move(polynomial));
      }
      if( row.haslower )
      {
         Polynomial polynomial = scaled(row.polynomial, Fraction(-1), model.budget);
         insert(polynomial, Term(-1, -1), row.lower);
         result.push_back(std::move(polynomial));
      }
   }
   return result;
}

Answer singleton(Model& model, const std::vector<Polynomial>& candidates)
{
   for( const Polynomial& polynomial : candidates )
   {
      std::vector<Fraction> weights;
      std::vector<Fraction> linear;
      if( !diagonal(polynomial, model, weights, linear) ) continue;
      Fraction minimum = coefficient(polynomial, Term(-1, -1));
      model.budget.use(model.point.size());
      std::vector<Fraction> point = model.point;
      bool unique = true;
      Fraction leastgap;
      bool gapchosen = false;
      for( int i : model.active )
      {
         model.budget.use();
         Fraction center = -linear[i] / (Fraction(2) * weights[i]);
         Int floor = center.floor();
         Fraction left(floor);
         Fraction right(plus(floor, 1));
         Fraction lv = weights[i] * left * left + linear[i] * left;
         Fraction rv = weights[i] * right * right + linear[i] * right;
         if( lv == rv ) unique = false;
         point[i] = lv < rv ? left : right;
         Fraction best = lv < rv ? lv : rv;
         minimum = minimum + best;
         /* The nearest alternative can be on either side of an integer
          * minimizer, including when the continuous center is integral. */
         Fraction before = point[i] - Fraction(1);
         Fraction after = point[i] + Fraction(1);
         Fraction gap = weights[i] * before * before + linear[i] * before - best;
         Fraction other = weights[i] * after * after + linear[i] * after - best;
         if( other < gap ) gap = other;
         if( !gapchosen || gap < leastgap ) { leastgap = gap; gapchosen = true; }
      }
      if( minimum.n > 0 || !unique || !(leastgap + minimum > tolerance(model.scip)) ) continue;
      Answer answer;
      answer.complete = true;
      answer.route = "singleton";
      consider(model, std::move(point), answer);
      return answer;
   }
   return Answer();
}

struct Edge
{
   int variable;
   int first;
   int second;
   Fraction firstcoef;
   Fraction secondcoef;
};

struct Graph
{
   std::vector<Fraction> rhs;
   std::vector<Edge> edges;
   std::vector<std::vector<int>> incident;
};

bool network(Model& model, Graph& graph)
{
   std::map<int, std::vector<std::pair<int, Fraction>>> incidence;
   for( const Row& row : model.rows )
   {
      if( !row.haslower || !row.hasupper || row.lower != row.upper || row.polynomial.empty() ) continue;
      model.budget.use(row.polynomial.size());
      bool linear = true;
      for( const auto& term : row.polynomial )
         if( term.first.first >= 0 || term.first.second == model.carrier ) linear = false;
      if( !linear ) continue;
      int vertex = int(graph.rhs.size());
      graph.rhs.push_back(row.lower);
      for( const auto& term : row.polynomial )
      {
         model.budget.use();
         if( term.first.second >= 0 ) incidence[term.first.second].emplace_back(vertex, term.second);
      }
   }
   if( graph.rhs.empty() ) return false;
   model.budget.use(graph.rhs.size() + model.active.size());
   graph.incident.resize(graph.rhs.size());
   for( int variable : model.active )
   {
      const auto& ends = incidence[variable];
      if( ends.size() != 2 || ends[0].first == ends[1].first ) return false;
      int edge = int(graph.edges.size());
      graph.edges.push_back({variable, ends[0].first, ends[1].first, ends[0].second, ends[1].second});
      graph.incident[ends[0].first].push_back(edge);
      graph.incident[ends[1].first].push_back(edge);
   }
   return true;
}

int other(const Edge& edge, int vertex)
{
   return vertex == edge.first ? edge.second : edge.first;
}

Fraction incidenceCoefficient(const Edge& edge, int vertex)
{
   return vertex == edge.first ? edge.firstcoef : edge.secondcoef;
}

bool uniform(Model& model, const Graph& graph, std::vector<Fraction>& rhs, std::vector<int>& color)
{
   model.budget.use(2 * graph.rhs.size() + graph.edges.size());
   rhs.resize(graph.rhs.size());
   color.assign(graph.rhs.size(), -1);
   std::set<std::pair<int, int>> pairs;
   for( const Edge& edge : graph.edges )
      if( !pairs.emplace(std::min(edge.first, edge.second), std::max(edge.first, edge.second)).second ) return false;
   for( std::size_t v = 0; v < graph.rhs.size(); ++v )
   {
      if( graph.incident[v].empty() ) return false;
      Fraction common = incidenceCoefficient(graph.edges[graph.incident[v][0]], int(v));
      for( int e : graph.incident[v] )
      {
         model.budget.use();
         if( incidenceCoefficient(graph.edges[e], int(v)) != common ) return false;
      }
      rhs[v] = graph.rhs[v] / common;
   }
   for( std::size_t root = 0; root < color.size(); ++root )
      if( color[root] < 0 )
      {
         std::queue<int> queue;
         queue.push(int(root));
         color[root] = 0;
         while( !queue.empty() )
         {
            int v = queue.front(); queue.pop();
            for( int e : graph.incident[v] )
            {
               model.budget.use();
               int w = other(graph.edges[e], v);
               if( color[w] == color[v] ) return false;
               if( color[w] < 0 ) { color[w] = 1 - color[v]; queue.push(w); }
            }
         }
      }
   return true;
}

bool balanced(Model& model, const Graph& graph, const std::vector<Fraction>& rhs, const std::vector<Fraction>& point)
{
   for( std::size_t v = 0; v < graph.rhs.size(); ++v )
   {
      Fraction total;
      for( int e : graph.incident[v] ) { model.budget.use(); total = total + point[graph.edges[e].variable]; }
      if( total != rhs[v] ) return false;
   }
   return true;
}

bool potentials(Model& model, const Graph& graph, const std::vector<Fraction>& gradient)
{
   model.budget.use(2 * graph.rhs.size());
   std::vector<Fraction> value(graph.rhs.size());
   std::vector<bool> assigned(graph.rhs.size(), false);
   for( std::size_t root = 0; root < graph.rhs.size(); ++root )
      if( !assigned[root] )
      {
         assigned[root] = true;
         std::queue<int> queue;
         queue.push(int(root));
         while( !queue.empty() )
         {
            int v = queue.front(); queue.pop();
            for( int e : graph.incident[v] )
            {
               model.budget.use();
               int w = other(graph.edges[e], v);
               Fraction expected = gradient[graph.edges[e].variable] - value[v];
               if( assigned[w] && expected != value[w] ) return false;
               if( !assigned[w] ) { assigned[w] = true; value[w] = expected; queue.push(w); }
            }
         }
      }
   return true;
}

std::vector<Fraction> gradient(const Polynomial& objective, const std::vector<Fraction>& center, Budget& budget)
{
   budget.use(objective.size() + center.size());
   std::vector<Fraction> result(center.size());
   for( const auto& term : objective )
   {
      int i = term.first.first;
      int j = term.first.second;
      if( i >= 0 )
      {
         result[i] = result[i] + term.second * center[j];
         result[j] = result[j] + term.second * center[i];
      }
      else if( j >= 0 ) result[j] = result[j] + term.second;
   }
   return result;
}

using Move = std::vector<std::pair<int, int>>;

Fraction changedObjective(const Polynomial& objective, const std::vector<Fraction>& grad,
   Fraction base, const Move& move, Budget& budget)
{
   budget.use(move.size() * move.size() + move.size());
   Fraction result = base;
   for( std::size_t a = 0; a < move.size(); ++a )
   {
      int i = move[a].first;
      Fraction step(move[a].second);
      result = result + grad[i] * step + coefficient(objective, Term(i, i)) * step * step;
      for( std::size_t b = a + 1; b < move.size(); ++b )
      {
         int j = move[b].first;
         result = result + coefficient(objective, Term(std::min(i, j), std::max(i, j))) * step * Fraction(move[b].second);
      }
   }
   return result;
}

std::vector<Fraction> moved(const std::vector<Fraction>& center, const Move& move, Budget& budget)
{
   budget.use(center.size());
   std::vector<Fraction> point = center;
   for( const auto& change : move ) point[change.first] = point[change.first] + Fraction(change.second);
   return point;
}

struct PairColumn
{
   int column;
   int upper;
   int lower;
   Fraction energy;
   Fraction positive;
   Fraction negative;
};

std::vector<std::vector<PairColumn>> rectangles(Model& model, const Graph& graph,
   const std::vector<int>& color, const std::vector<Fraction>& weights, const std::vector<Fraction>& grad)
{
   model.budget.use(color.size() + graph.edges.size());
   std::vector<int> left;
   std::vector<int> right;
   for( std::size_t v = 0; v < color.size(); ++v ) (color[v] == 0 ? left : right).push_back(int(v));
   std::map<std::pair<int, int>, int> edgeof;
   for( const Edge& edge : graph.edges )
      edgeof.emplace(color[edge.first] == 0 ? std::make_pair(edge.first, edge.second) : std::make_pair(edge.second, edge.first), edge.variable);
   std::vector<std::vector<PairColumn>> result;
   for( std::size_t a = 0; a < left.size(); ++a )
      for( std::size_t b = a + 1; b < left.size(); ++b )
      {
         std::vector<PairColumn> columns;
         for( int column : right )
         {
            model.budget.use();
            auto first = edgeof.find(std::make_pair(left[a], column));
            auto second = edgeof.find(std::make_pair(left[b], column));
            if( first == edgeof.end() || second == edgeof.end() ) continue;
            int i = first->second;
            int j = second->second;
            Fraction qi = coefficient(model.objective, Term(i, i));
            Fraction qj = coefficient(model.objective, Term(j, j));
            columns.push_back({column, i, j, weights[i] + weights[j], qi + grad[i] + qj - grad[j], qi - grad[i] + qj + grad[j]});
         }
         if( columns.size() >= 2 ) result.push_back(std::move(columns));
      }
   return result;
}

Move rectangleMove(const PairColumn& first, const PairColumn& second, int sign = 1)
{
   return {{first.upper, sign}, {first.lower, -sign}, {second.upper, -sign}, {second.lower, sign}};
}

/** For a separable objective, minimize over the full energy-admitted rectangle
 * cover without enumerating its quadratic number of column pairs. */
std::pair<Fraction, Move> implicitMinimum(Model& model, const std::vector<std::vector<PairColumn>>& groups,
   Fraction budget, Fraction base)
{
   std::pair<Fraction, Move> best(base, Move());
   for( const auto& columns : groups )
   {
      model.budget.use(columns.size());
      std::vector<int> order;
      for( std::size_t i = 0; i < columns.size(); ++i ) order.push_back(int(i));
      std::sort(order.begin(), order.end(), [&](int a, int b) {
         model.budget.use(); return columns[a].energy < columns[b].energy;
      });
      std::vector<std::pair<int, int>> prefix;
      int first = -1;
      int second = -1;
      for( int index : order )
      {
         model.budget.use();
         if( first < 0 || columns[index].negative < columns[first].negative ) { second = first; first = index; }
         else if( second < 0 || columns[index].negative < columns[second].negative ) second = index;
         prefix.emplace_back(first, second);
      }
      for( std::size_t i = 0; i < columns.size(); ++i )
      {
         Fraction allowance = budget - columns[i].energy;
         int low = 0;
         int high = int(order.size());
         while( low < high )
         {
            model.budget.use();
            int middle = low + (high - low) / 2;
            if( columns[order[middle]].energy <= allowance ) low = middle + 1;
            else high = middle;
         }
         if( low == 0 ) continue;
         int j = prefix[low - 1].first;
         if( j == int(i) ) j = prefix[low - 1].second;
         if( j < 0 ) continue;
         Fraction value = base + columns[i].positive + columns[j].negative;
         if( value < best.first ) best = std::make_pair(value, rectangleMove(columns[i], columns[j]));
      }
   }
   return best;
}

Answer integerRectangles(Model& model, const Graph& graph, const std::vector<Polynomial>& candidates)
{
   std::vector<Fraction> rhs;
   std::vector<int> color;
   if( !uniform(model, graph, rhs, color) ) return Answer();
   for( const Polynomial& resource : candidates )
   {
      std::vector<Fraction> weights;
      std::vector<Fraction> linear;
      if( !diagonal(resource, model, weights, linear) ) continue;
      for( int method = 0; method < 2; ++method )
      {
         model.budget.use(model.point.size());
         std::vector<Fraction> center = model.point;
         bool available = true;
         for( int i : model.active )
         {
            model.budget.use();
            if( method == 0 )
            {
               center[i] = -linear[i] / (Fraction(2) * weights[i]);
               if( center[i].d != 1 ) { available = false; break; }
            }
            else
            {
               double lower = SCIPvarGetLbGlobal(model.current[i]);
               double upper = SCIPvarGetUbGlobal(model.current[i]);
               if( SCIPisInfinity(model.scip, -lower) || SCIPisInfinity(model.scip, upper) ) { available = false; break; }
               center[i] = Fraction(Fraction(plus(Fraction::real(lower).ceil(), Fraction::real(upper).floor()), 2).floor());
            }
            if( !model.within(i, center[i]) ) { available = false; break; }
         }
         if( !available || !balanced(model, graph, rhs, center) ) continue;
         model.budget.use(model.original.size() + 2 * model.active.size());
         std::vector<Fraction> resourcegradient(model.original.size());
         for( int i : model.active ) resourcegradient[i] = Fraction(2) * weights[i] * center[i] + linear[i];
         if( !potentials(model, graph, resourcegradient) ) continue;
         Fraction allowance = -evaluate(resource, center, model.budget);
         if( allowance.n < 0 ) continue;
         std::vector<Fraction> sorted;
         for( int i : model.active ) sorted.push_back(weights[i]);
         std::sort(sorted.begin(), sorted.end(), [&](Fraction a, Fraction b) { model.budget.use(); return a < b; });
         Fraction four;
         Fraction six;
         for( std::size_t i = 0; i < sorted.size() && i < 6; ++i )
         {
            if( i < 4 ) four = four + sorted[i];
            six = six + sorted[i];
         }
         /* Enlarging the budget by the native tolerance is conservative and
          * keeps strict threshold boundaries out of the numerical grey zone. */
         Fraction enlarged = allowance + tolerance(model.scip);
         if( (sorted.size() >= 4 && !(enlarged < Fraction(4) * four))
            || (sorted.size() >= 6 && !(enlarged < six)) ) continue;
         std::vector<Fraction> grad = gradient(model.objective, center, model.budget);
         Fraction base = evaluate(model.objective, center, model.budget);
         auto groups = rectangles(model, graph, color, weights, grad);
         bool separable = true;
         for( const auto& term : model.objective )
            if( term.first.first >= 0 && term.first.first != term.first.second ) separable = false;
         std::pair<Fraction, Move> lower;
         if( separable )
         {
            lower = implicitMinimum(model, groups, allowance, base);
            Answer answer;
            consider(model, moved(center, lower.second, model.budget), answer);
            if( answer.haspoint ) { answer.complete = true; answer.route = "implicit-rectangles"; return answer; }
         }
         Answer answer;
         answer.route = "quadratic-rectangles";
         consider(model, center, answer);
         int points = 1;
         for( const auto& columns : groups )
            for( std::size_t a = 0; a < columns.size(); ++a )
               for( std::size_t b = a + 1; b < columns.size(); ++b )
                  if( columns[a].energy + columns[b].energy <= allowance )
                     for( int sign : {-1, 1} )
                     {
                        model.budget.use();
                        demand(++points <= MAXPOINTS);
                        Move move = rectangleMove(columns[a], columns[b], sign);
                        Fraction value = changedObjective(model.objective, grad, base, move, model.budget);
                        if( answer.haspoint && !(value < answer.value) ) continue;
                        consider(model, moved(center, move, model.budget), answer);
                        if( separable && answer.haspoint && answer.value == lower.first )
                        {
                           answer.complete = true;
                           return answer;
                        }
                     }
         answer.complete = true;
         return answer;
      }
   }
   return Answer();
}

Answer binaryChords(Model& model, const Graph& graph)
{
   model.budget.use(model.active.size() + 4 * graph.rhs.size() + 3 * graph.edges.size());
   for( int i : model.active )
   {
      double lower = SCIPvarGetLbGlobal(model.current[i]);
      double upper = SCIPvarGetUbGlobal(model.current[i]);
      if( !std::isfinite(lower) || !std::isfinite(upper) || Fraction::real(lower).ceil() < 0 || Fraction::real(upper).floor() > 1 ) return Answer();
   }
   std::vector<Fraction> scale(graph.rhs.size());
   std::vector<bool> assigned(graph.rhs.size(), false);
   std::vector<bool> tree(graph.edges.size(), false);
   for( std::size_t root = 0; root < graph.rhs.size(); ++root )
      if( !assigned[root] )
      {
         assigned[root] = true;
         scale[root] = Fraction(1);
         std::queue<int> queue;
         queue.push(int(root));
         while( !queue.empty() )
         {
            int v = queue.front(); queue.pop();
            for( int e : graph.incident[v] )
            {
               model.budget.use();
               const Edge& edge = graph.edges[e];
               int w = other(edge, v);
               Fraction expected = -scale[v] * incidenceCoefficient(edge, v) / incidenceCoefficient(edge, w);
               if( assigned[w] && scale[w] != expected ) return Answer();
               if( !assigned[w] )
               {
                  assigned[w] = true;
                  scale[w] = expected;
                  tree[e] = true;
                  queue.push(w);
               }
            }
         }
      }
   std::vector<int> chords;
   std::vector<Fraction> amount(graph.edges.size());
   std::vector<int> sign(graph.edges.size());
   std::vector<int> degree(graph.rhs.size(), 0);
   for( std::size_t e = 0; e < graph.edges.size(); ++e )
   {
      Fraction value = scale[graph.edges[e].first] * graph.edges[e].firstcoef;
      sign[e] = value.n > 0 ? 1 : -1;
      amount[e] = value.n > 0 ? value : -value;
      if( tree[e] ) { ++degree[graph.edges[e].first]; ++degree[graph.edges[e].second]; }
      else chords.push_back(int(e));
   }
   if( chords.size() > 8 ) return Answer();
   Answer answer;
   answer.route = "binary-chords";
   for( unsigned mask = 0; mask < (1U << chords.size()); ++mask )
   {
      model.budget.use(model.point.size() + 3 * graph.rhs.size() + graph.edges.size());
      std::vector<Fraction> point = model.point;
      std::vector<Fraction> residual(graph.rhs.size());
      for( std::size_t v = 0; v < residual.size(); ++v ) residual[v] = scale[v] * graph.rhs[v];
      for( std::size_t j = 0; j < chords.size(); ++j )
      {
         int e = chords[j];
         int choice = (mask >> j) & 1U;
         point[graph.edges[e].variable] = Fraction(choice);
         Fraction flow = amount[e] * Fraction(choice * sign[e]);
         residual[graph.edges[e].first] = residual[graph.edges[e].first] - flow;
         residual[graph.edges[e].second] = residual[graph.edges[e].second] + flow;
      }
      std::vector<int> remaining = degree;
      std::vector<bool> done(graph.edges.size(), false);
      std::queue<int> leaves;
      for( std::size_t v = 0; v < remaining.size(); ++v ) if( remaining[v] == 1 ) leaves.push(int(v));
      bool valid = true;
      while( !leaves.empty() && valid )
      {
         int v = leaves.front(); leaves.pop();
         if( remaining[v] != 1 ) continue;
         for( int e : graph.incident[v] )
            if( tree[e] && !done[e] )
            {
               model.budget.use();
               int w = other(graph.edges[e], v);
               int orientation = v == graph.edges[e].first ? sign[e] : -sign[e];
               Fraction flow = residual[v] * Fraction(orientation);
               if( !flow.zero() && flow != amount[e] ) { valid = false; break; }
               point[graph.edges[e].variable] = Fraction(flow.zero() ? 0 : 1);
               residual[w] = residual[w] + residual[v];
               residual[v] = Fraction();
               done[e] = true;
               --remaining[v];
               --remaining[w];
               if( remaining[w] == 1 ) leaves.push(w);
               break;
            }
      }
      if( !valid ) continue;
      for( Fraction value : residual ) if( !value.zero() ) valid = false;
      if( valid ) consider(model, std::move(point), answer);
   }
   answer.complete = true;
   return answer;
}

/** Each oriented source resource is nonpositive at every feasible point.
 * Its exact midpoint with another such row is therefore necessary too.
 * Try only a bounded number after all original-resource routes declined;
 * no derived resource is reused to form another pair. */
Answer midpointCover(Model& model, const std::vector<Polynomial>& candidates, const Graph* graph)
{
   std::vector<const Polynomial*> eligible;
   for( const Polynomial& candidate : candidates )
   {
      std::vector<Fraction> weights;
      std::vector<Fraction> linear;
      if( diagonal(candidate, model, weights, linear) ) eligible.push_back(&candidate);
   }
   int pairs = 0;
   for( std::size_t i = 0; i < eligible.size(); ++i )
      for( std::size_t j = i + 1; j < eligible.size(); ++j )
      {
         if( pairs == MAXRESOURCEPAIRS ) return Answer();
         ++pairs;
         model.budget.use();
         Polynomial midpoint = merged(scaled(*eligible[i], Fraction(1, 2), model.budget),
            scaled(*eligible[j], Fraction(1, 2), model.budget), model.budget);
         std::vector<Polynomial> resource;
         resource.push_back(std::move(midpoint));
         Answer answer = singleton(model, resource);
         if( !answer.complete && graph != NULL ) answer = integerRectangles(model, *graph, resource);
         if( answer.complete && answer.haspoint )
         {
            if( std::strcmp(answer.route, "singleton") == 0 ) answer.route = "midpoint-singleton";
            else if( std::strcmp(answer.route, "implicit-rectangles") == 0 ) answer.route = "midpoint-implicit-rectangles";
            else answer.route = "midpoint-quadratic-rectangles";
            return answer;
         }
      }
   return Answer();
}

static SCIP_DECL_PRESOLCOPY(presolCopyFiniteenergycover)
{
   SCIP_CALL( SCIPincludePresolFiniteenergycover(scip) );
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(presolExecFiniteenergycover)
{
   SCIP_Bool enabled;
   *result = SCIP_DIDNOTRUN;
   SCIP_CALL( SCIPgetBoolParam(scip, "presolving/finiteenergycover/enabled", &enabled) );
   if( !enabled ) return SCIP_OKAY;
   *result = SCIP_DIDNOTFIND;
   try
   {
      Model model(scip);
      capture(model);
      std::vector<Polynomial> candidates = resources(model);
      Answer answer = singleton(model, candidates);
      if( !answer.complete )
      {
         Graph graph;
         bool hasgraph = network(model, graph);
         if( hasgraph )
         {
            answer = integerRectangles(model, graph, candidates);
            if( !answer.complete ) answer = binaryChords(model, graph);
         }
         if( !answer.complete ) answer = midpointCover(model, candidates, hasgraph ? &graph : NULL);
      }
      if( !answer.complete ) return SCIP_OKAY;
      model.budget.use(0);
      /* This optimizer publishes only a feasible attaining optimum. Empty
       * exact covers retain the ordinary solver's feasibility handling. */
      if( !answer.haspoint ) return SCIP_OKAY;
      (void)answer.value.exactDouble();
      std::vector<double> values;
      for( Fraction value : answer.point ) values.push_back(value.exactDouble());
      SCIP_SOL* solution = NULL;
      SCIP_CALL( SCIPcreateSol(scip, &solution, NULL) );
      SCIP_RETCODE code = SCIP_OKAY;
      for( std::size_t i = 0; i < values.size() && code == SCIP_OKAY; ++i )
         code = SCIPsetSolVal(scip, solution, model.current[i], values[i]);
      SCIP_Bool feasible = FALSE;
      /* Exact polynomial equality does not imply identical numerical
       * evaluation after presolve: canceled source operands can be invalid.
       * The attaining point must pass the retained original model too. */
      if( code == SCIP_OKAY )
         code = SCIPcheckSolOrig(scip, solution, &feasible, FALSE, TRUE);
      if( code == SCIP_OKAY && feasible )
         code = SCIPcheckSol(scip, solution, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible);
      if( code != SCIP_OKAY || !feasible )
      {
         SCIP_CALL( SCIPfreeSol(scip, &solution) );
         return code;
      }
      try
      {
         model.budget.use(0);
      }
      catch( const Decline& )
      {
         SCIP_CALL( SCIPfreeSol(scip, &solution) );
         return SCIP_OKAY;
      }
      if( SCIPgetBestSol(scip) != NULL && SCIPisLT(scip,
         SCIPgetSolTransObj(scip, SCIPgetBestSol(scip)), SCIPgetSolTransObj(scip, solution)) )
      {
         SCIP_CALL( SCIPfreeSol(scip, &solution) );
         return SCIP_OKAY;
      }
      SCIP_Bool stored;
      /* Nonconsuming submission keeps this temporary separate from the pool,
       * including errors after a copied solution has already been stored. */
      code = SCIPtrySol(scip, solution, FALSE, TRUE, TRUE, TRUE, TRUE, &stored);
      SCIP_RETCODE freecode = SCIPfreeSol(scip, &solution);
      SCIP_CALL( code );
      SCIP_CALL( freecode );
      model.budget.use(0);
      int fixings = 0;
      for( std::size_t i = 0; i < values.size(); ++i )
         if( !model.fixed[i] )
         {
            SCIP_Bool infeasible;
            SCIP_Bool fixed;
            SCIP_CALL( SCIPfixVar(scip, model.current[i], values[i], &infeasible, &fixed) );
            if( infeasible ) return SCIP_ERROR;
            if( fixed ) { ++*nfixedvars; ++fixings; }
         }
      SCIPverbMessage(scip, SCIP_VERBLEVEL_NORMAL, NULL,
         "finiteenergycover: exact %s cover fixes %d variables at a global optimum\n", answer.route, fixings);
      *result = fixings > 0 ? SCIP_SUCCESS : SCIP_DIDNOTFIND;
   }
   catch( const Decline& ) {}
   catch( const std::bad_alloc& )
   {
      return SCIP_NOMEMORY;
   }
   return SCIP_OKAY;
}
}

SCIP_RETCODE SCIPincludePresolFiniteenergycover(SCIP* scip)
{
   SCIP_PRESOL* presol;
   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, "finiteenergycover",
      "exact finite covers of integer energy and network fibers", 12000000, 1,
      SCIP_PRESOLTIMING_FAST, presolExecFiniteenergycover, NULL) );
   SCIP_CALL( SCIPsetPresolCopy(scip, presol, presolCopyFiniteenergycover) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/finiteenergycover/enabled",
      "enable exact finite-cover optimum-preserving fixings", NULL, TRUE, FALSE, NULL, NULL) );
   return SCIP_OKAY;
}
