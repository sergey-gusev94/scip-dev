/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

/**@file presol_cardinalitycore.cpp
 * @brief exact weak-sum and residual-cover Boolean cardinality presolver
 */

#include "scip/presol_cardinalitycore.h"
#include "scip/cardinalitycore_internal.hpp"
#include "scip/scip.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_cons.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"
#include "scip/pub_var.h"

#include <array>
#include <cstring>
#include <map>
#include <new>
#include <unordered_map>

namespace
{
using namespace scip_cardinalitycore;

/** An exact dyadic n*2^e. Bounds on numerator and exponent are refusal guards. */
struct Dyadic
{
   Integer n;
   int e;
   Dyadic(Integer numerator = 0, int exponent = 0) : n(numerator), e(exponent)
   {
      if( n <= -(Integer(1) << 50) || n >= (Integer(1) << 50) )
         throw Refusal("dyadic numerator limit");
      while( n != 0 && n % 2 == 0 )
      {
         n /= 2;
         ++e;
      }
      if( n == 0 )
         e = 0;
      if( e < -40 || e > 40 )
         throw Refusal("dyadic exponent limit");
   }
   static Dyadic real(SCIP_Real value)
   {
      if( !std::isfinite(value) )
         throw Refusal("nonfinite coefficient");
      if( value == 0.0 )
         return Dyadic();
      int exponent;
      SCIP_Real fraction = std::frexp(value, &exponent);
      Integer numerator = Integer(std::ldexp(fraction, 53));
      while( numerator % 2 == 0 )
      {
         numerator /= 2;
         ++exponent;
      }
      return Dyadic(numerator, exponent - 53);
   }
   bool operator==(const Dyadic& other) const { return n == other.n && e == other.e; }
   bool operator!=(const Dyadic& other) const { return !(*this == other); }
};

Integer shift(Integer value, int bits)
{
   if( bits < 0 || bits > 50 )
      throw Refusal("dyadic alignment limit");
   return multiply(value, Integer(1) << bits);
}

Dyadic sum(const Dyadic& a, const Dyadic& b)
{
   if( a.n == 0 ) return b;
   if( b.n == 0 ) return a;
   int exponent = std::min(a.e, b.e);
   return Dyadic(add(shift(a.n, a.e - exponent), shift(b.n, b.e - exponent)), exponent);
}

Dyadic product(const Dyadic& a, const Dyadic& b)
{
   if( a.n == 0 || b.n == 0 ) return Dyadic();
   return Dyadic(multiply(a.n, b.n), a.e + b.e);
}

using Monomial = std::array<int, 2>;
using Polynomial = std::map<Monomial, Dyadic>;
const Monomial CONSTANT = {{-1, -1}};

void accumulate(Polynomial& poly, const Monomial& monomial, const Dyadic& coefficient)
{
   auto it = poly.find(monomial);
   Dyadic value = sum(it == poly.end() ? Dyadic() : it->second, coefficient);
   if( value.n != 0 )
      poly[monomial] = value;
   else if( it != poly.end() )
      poly.erase(it);
   if( poly.size() > 8192 )
      throw Refusal("source polynomial size limit");
}

class Extractor
{
   const std::unordered_map<SCIP_VAR*, int>& positions;
   int carrier;
   size_t work = 0;
   size_t storage = 0;
   Stop stop;
   std::unordered_map<SCIP_EXPR*, Polynomial> cache;

   void charge(size_t count = 1)
   {
      if( count > 200000 - work )
         throw Refusal("source expansion work limit");
      if( (work >> 8) != ((work + count) >> 8) ) stop.check();
      work += count;
   }

   Polynomial times(const Polynomial& a, const Polynomial& b)
   {
      Polynomial result;
      for( const auto& left : a )
         for( const auto& right : b )
         {
            charge();
            std::vector<int> support;
            for( int index : left.first ) if( index >= 0 ) support.push_back(index);
            for( int index : right.first ) if( index >= 0 ) support.push_back(index);
            if( left.first != CONSTANT && right.first != CONSTANT
               && std::find(support.begin(), support.end(), carrier) != support.end() )
               throw Refusal("nonlinear objective carrier");
            std::sort(support.begin(), support.end());
            support.erase(std::unique(support.begin(), support.end()), support.end());
            if( support.size() > 2 )
               throw Refusal("nonquadratic Boolean polynomial");
            Monomial monomial = CONSTANT;
            for( size_t j = 0; j < support.size(); ++j ) monomial[j] = support[j];
            accumulate(result, monomial, product(left.second, right.second));
         }
      return result;
   }

public:
   Extractor(const std::unordered_map<SCIP_VAR*, int>& positions_, int carrier_, Stop stop_)
      : positions(positions_), carrier(carrier_), stop(stop_) { stop.check(); }

   Polynomial read(SCIP_EXPR* expr, int depth = 0)
   {
      charge();
      if( depth > 100 ) throw Refusal("source expression depth limit");
      auto it = cache.find(expr);
      if( it != cache.end() )
      {
         charge(it->second.size());
         return it->second;
      }
      const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
      int count = SCIPexprGetNChildren(expr);
      SCIP_EXPR** children = SCIPexprGetChildren(expr);
      Polynomial result;
      if( std::strcmp(name, "var") == 0 )
      {
         auto pos = positions.find(SCIPgetVarExprVar(expr));
         if( pos == positions.end() ) throw Refusal("unmapped source variable");
         accumulate(result, {{pos->second, -1}}, Dyadic(1));
      }
      else if( std::strcmp(name, "val") == 0 )
         accumulate(result, CONSTANT, Dyadic::real(SCIPgetValueExprValue(expr)));
      else if( std::strcmp(name, "sum") == 0 )
      {
         accumulate(result, CONSTANT, Dyadic::real(SCIPgetConstantExprSum(expr)));
         for( int j = 0; j < count; ++j )
         {
            Dyadic coefficient = Dyadic::real(SCIPgetCoefsExprSum(expr)[j]);
            Polynomial child = read(children[j], depth + 1);
            for( const auto& term : child )
            {
               charge();
               accumulate(result, term.first, product(coefficient, term.second));
            }
         }
      }
      else if( std::strcmp(name, "prod") == 0 )
      {
         accumulate(result, CONSTANT, Dyadic::real(SCIPgetCoefExprProduct(expr)));
         for( int j = 0; j < count; ++j )
            result = times(result, read(children[j], depth + 1));
      }
      else if( std::strcmp(name, "pow") == 0 )
      {
         SCIP_Real power = SCIPgetExponentExprPow(expr);
         if( count != 1 || power < 0 || power > 2 || power != std::trunc(power) )
            throw Refusal("unsupported source power");
         Polynomial child = read(children[0], depth + 1);
         accumulate(result, CONSTANT, Dyadic(1));
         for( int j = 0; j < int(power); ++j ) result = times(result, child);
      }
      else
         throw Refusal("unsupported source operator");
      storage += result.size();
      if( storage > 50000 ) throw Refusal("source cache storage limit");
      cache.emplace(expr, result);
      return result;
   }
};

int cardinality(SCIP* scip, SCIP_CONS* cons, const std::unordered_map<SCIP_VAR*, int>& positions, int n)
{
   SCIP_Real lhs = SCIPgetLhsLinear(scip, cons), rhs = SCIPgetRhsLinear(scip, cons);
   if( lhs != rhs || !std::isfinite(lhs) || SCIPisInfinity(scip, std::abs(lhs))
      || SCIPgetNVarsLinear(scip, cons) > 1000 )
      throw Refusal("bounded cardinality equality required");
   std::vector<Dyadic> coefs(n);
   for( int j = 0; j < SCIPgetNVarsLinear(scip, cons); ++j )
   {
      auto pos = positions.find(SCIPgetVarsLinear(scip, cons)[j]);
      if( pos == positions.end() || pos->second >= n ) throw Refusal("nonbinary cardinality column");
      coefs[pos->second] = sum(coefs[pos->second], Dyadic::real(SCIPgetValsLinear(scip, cons)[j]));
   }
   Dyadic coefficient = coefs[0];
   if( coefficient.n == 0 ) throw Refusal("empty cardinality coefficient");
   for( const auto& value : coefs ) if( value != coefficient ) throw Refusal("weighted cardinality row");
   Dyadic side = Dyadic::real(lhs);
   for( int k = 0; k <= n; ++k )
      if( product(coefficient, Dyadic(k)) == side ) return k;
   throw Refusal("noninteger cardinality target");
}

bool staticRow(SCIP_CONS* cons)
{
   return !SCIPconsIsLocal(cons) && !SCIPconsIsModifiable(cons)
      && !SCIPconsIsDynamic(cons) && !SCIPconsIsRemovable(cons)
      && !SCIPconsIsDeleted(cons) && SCIPconsIsChecked(cons) && SCIPconsIsEnforced(cons);
}

bool stopped(void* data) { return SCIPisStopped(static_cast<SCIP*>(data)); }

/** Keeps witness ownership on every return, including errors from native callbacks. */
struct OwnedSolution
{
   SCIP* scip;
   SCIP_SOL* sol = nullptr;
   explicit OwnedSolution(SCIP* scip_) : scip(scip_) {}
   ~OwnedSolution()
   {
      if( sol != nullptr ) SCIP_CALL_ABORT( SCIPfreeSol(scip, &sol) );
   }
};

struct Data { SCIP_Bool enabled; };
static SCIP_DECL_PRESOLCOPY(copyPresol)
{
   SCIP_CALL( SCIPincludePresolCardinalitycore(scip) );
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLFREE(freePresol)
{
   auto* data = reinterpret_cast<Data*>(SCIPpresolGetData(presol));
   if( data != nullptr ) SCIPfreeBlockMemory(scip, &data);
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(executePresol)
{
   *result = SCIP_DIDNOTRUN;
   if( !reinterpret_cast<Data*>(SCIPpresolGetData(presol))->enabled ) return SCIP_OKAY;
   *result = SCIP_DIDNOTFIND;
   if( SCIPgetNOrigVars(scip) < 3 || SCIPgetNOrigVars(scip) > 121
      || SCIPgetNVars(scip) != SCIPgetNOrigVars(scip)
      || SCIPgetNFixedVars(scip) != 0
      || SCIPgetNOrigConss(scip) != 2 || SCIPgetNConss(scip) != 2
      || SCIPgetNActivePricers(scip) || SCIPgetNActiveBenders(scip)
      || SCIPisReoptEnabled(scip) || SCIPisStopped(scip) || SCIPgetNCliques(scip) != 0 ) return SCIP_OKAY;
   try
   {
      Stop stop = {stopped, scip};
      std::vector<SCIP_VAR*> original, live;
      SCIP_VAR* carrier = nullptr;
      SCIP_VAR* livecarrier = nullptr;
      Integer direction = 0;
      for( int i = 0; i < SCIPgetNOrigVars(scip); ++i )
      {
         SCIP_VAR* var = SCIPgetOrigVars(scip)[i];
         SCIP_VAR* transformed = nullptr;
         SCIP_CALL( SCIPgetTransformedVar(scip, var, &transformed) );
         if( transformed == nullptr || !SCIPvarIsActive(transformed) ) throw Refusal("inactive source variable");
         if( SCIPvarGetHolelistOriginal(var) || SCIPvarGetHolelistGlobal(transformed)
            || SCIPvarGetHolelistLocal(transformed)
            || SCIPvarGetNVlbs(transformed) || SCIPvarGetNVubs(transformed)
            || SCIPvarGetNImpls(transformed, FALSE) || SCIPvarGetNImpls(transformed, TRUE) )
            throw Refusal("hidden source variable restrictions");
         SCIP_Real cost = SCIPvarGetObj(var);
         if( cost != 0.0 )
         {
            if( carrier || std::abs(cost) != 1.0 || SCIPvarGetType(var) != SCIP_VARTYPE_CONTINUOUS
               || SCIPvarGetType(transformed) != SCIP_VARTYPE_CONTINUOUS ) throw Refusal("objective carrier scope");
            carrier = var;
            livecarrier = transformed;
            direction = Integer(cost) * Integer(SCIPgetObjsense(scip));
            if( SCIPvarGetObj(transformed) != direction ) throw Refusal("changed objective coefficient");
         }
         else
         {
            if( (SCIPvarGetType(var) != SCIP_VARTYPE_BINARY && SCIPvarGetType(var) != SCIP_VARTYPE_INTEGER)
               || SCIPvarGetType(transformed) != SCIP_VARTYPE_BINARY
               || SCIPvarGetLbOriginal(var) != 0.0 || SCIPvarGetUbOriginal(var) != 1.0
               || SCIPvarGetLbGlobal(transformed) != 0.0 || SCIPvarGetUbGlobal(transformed) != 1.0
               || SCIPvarGetObj(transformed) != 0.0 ) throw Refusal("full unchanged binary source required");
            original.push_back(var);
            live.push_back(transformed);
         }
      }
      if( !carrier || original.size() < 2 ) throw Refusal("missing objective carrier");
      const int n = int(original.size());
      std::unordered_map<SCIP_VAR*, int> origmap, livemap;
      for( int i = 0; i < n; ++i ) { origmap[original[i]] = i; livemap[live[i]] = i; }
      origmap[carrier] = n;
      livemap[livecarrier] = n;
      SCIP_CONS* sourcecard = nullptr;
      SCIP_CONS* sourcenonlinear = nullptr;
      SCIP_CONS* livecard = nullptr;
      SCIP_CONS* livenonlinear = nullptr;
      for( int i = 0; i < 2; ++i )
      {
         SCIP_CONS* cons = SCIPgetOrigConss(scip)[i];
         SCIP_CONS* transformed = nullptr;
         SCIP_CALL( SCIPgetTransformedCons(scip, cons, &transformed) );
         if( !transformed || !SCIPconsIsActive(transformed) || !SCIPconsIsEnabled(transformed)
            || !staticRow(cons) || !staticRow(transformed)
            || (transformed != SCIPgetConss(scip)[0] && transformed != SCIPgetConss(scip)[1]) )
            throw Refusal("changed original constraint ownership");
         const char* name = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
         if( std::strcmp(name, SCIPconshdlrGetName(SCIPconsGetHdlr(transformed))) != 0 )
            throw Refusal("changed constraint type");
         if( std::strcmp(name, "linear") == 0 && !sourcecard ) { sourcecard = cons; livecard = transformed; }
         else if( std::strcmp(name, "nonlinear") == 0 && !sourcenonlinear ) { sourcenonlinear = cons; livenonlinear = transformed; }
         else throw Refusal("unsupported source rows");
      }
      if( !sourcecard || !sourcenonlinear ) throw Refusal("source row coverage");
      int k = cardinality(scip, sourcecard, origmap, n);
      if( cardinality(scip, livecard, livemap, n) != k
         || SCIPgetLhsNonlinear(sourcenonlinear) != SCIPgetLhsNonlinear(livenonlinear)
         || SCIPgetRhsNonlinear(sourcenonlinear) != SCIPgetRhsNonlinear(livenonlinear) )
         throw Refusal("changed current row");
      Extractor source(origmap, n, stop), current(livemap, n, stop);
      Polynomial polynomial = source.read(SCIPgetExprNonlinear(sourcenonlinear));
      if( polynomial != current.read(SCIPgetExprNonlinear(livenonlinear)) ) throw Refusal("changed current polynomial");
      auto carrierterm = polynomial.find({{n, -1}});
      if( carrierterm == polynomial.end() || (carrierterm->second != Dyadic(1) && carrierterm->second != Dyadic(-1)) )
         throw Refusal("nonunit row carrier");
      Integer rowsign = carrierterm->second.n;
      polynomial.erase(carrierterm);
      SCIP_Real lhs = SCIPgetLhsNonlinear(sourcenonlinear), rhs = SCIPgetRhsNonlinear(sourcenonlinear);
      SCIP_Real side = direction * rowsign > 0 ? lhs : rhs;
      if( lhs > rhs || SCIPisInfinity(scip, std::abs(side)) ) throw Refusal("unbounded row side");
      for( auto& term : polynomial ) term.second = product(Dyadic(-direction * rowsign), term.second);
      accumulate(polynomial, CONSTANT, product(Dyadic(direction * rowsign), Dyadic::real(side)));
      int exponent = 0;
      for( const auto& term : polynomial ) exponent = std::min(exponent, term.second.e);
      if( exponent < -30 ) throw Refusal("source denominator limit");
      Integer constant = 0;
      std::vector<Integer> linear(n, 0);
      std::vector<std::vector<Integer>> quadratic(n, std::vector<Integer>(n, 0));
      for( const auto& term : polynomial )
      {
         Integer coefficient = shift(term.second.n, term.second.e - exponent);
         int i = term.first[0], j = term.first[1];
         if( i == n || j == n ) throw Refusal("nonlinear objective carrier");
         if( i < 0 ) constant = coefficient;
         else if( j < 0 ) linear[i] = coefficient;
         else quadratic[i][j] = quadratic[j][i] = coefficient;
      }
      Result optimum = minimize(constant, linear, quadratic, k, stop);
      SCIP_Real value = std::ldexp(SCIP_Real(direction * optimum.value), exponent);
      if( SCIPisInfinity(scip, std::abs(value))
         || value < SCIPvarGetLbOriginal(carrier) || value > SCIPvarGetUbOriginal(carrier)
         || value < SCIPvarGetLbGlobal(livecarrier) || value > SCIPvarGetUbGlobal(livecarrier) )
         throw Refusal("source attainer outside carrier box");
      stop.check();
      OwnedSolution witness(scip);
      SCIP_SOL* created = nullptr;
      /* Only completed native construction establishes public-free authority. */
      SCIP_CALL( SCIPcreateSol(scip, &created, nullptr) );
      witness.sol = created;
      SCIP_SOL*& sol = witness.sol;
      for( int i = 0; i < n; ++i ) SCIP_CALL( SCIPsetSolVal(scip, sol, live[i], optimum.point[i]) );
      SCIP_CALL( SCIPsetSolVal(scip, sol, livecarrier, value) );
      SCIP_Bool feasible = FALSE;
      SCIP_CALL( SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible) );
      if( feasible ) SCIP_CALL( SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE) );
      if( !feasible || SCIPisStopped(scip) ) { SCIP_CALL( SCIPfreeSol(scip, &sol) ); return SCIP_OKAY; }
      SCIP_Bool stored = FALSE, infeasible = FALSE, tightened = FALSE;
      /* The pool takes a copy; witness retains its own completed solution. */
      SCIP_CALL( SCIPtrySol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored) );
      if( SCIPisStopped(scip) ) return SCIP_OKAY;
      if( direction > 0 ) SCIP_CALL( SCIPtightenVarLb(scip, livecarrier, value, TRUE, &infeasible, &tightened) );
      else SCIP_CALL( SCIPtightenVarUb(scip, livecarrier, value, TRUE, &infeasible, &tightened) );
      if( infeasible ) return SCIP_ERROR;
      if( tightened ) { ++*nchgbds; *result = SCIP_SUCCESS; }
      SCIPverbMessage(scip, SCIP_VERBLEVEL_NORMAL, nullptr,
         "cardinalitycore: exact carrier value %.17g, %d binaries, k=%d, cover=%d\n", value, n, k, optimum.coversize);
   }
   catch( const Refusal& refusal )
   {
      SCIPverbMessage(scip, SCIP_VERBLEVEL_FULL, nullptr, "cardinalitycore: refused %s\n", refusal.what());
   }
   catch( const std::bad_alloc& ) { return SCIP_NOMEMORY; }
   return SCIP_OKAY;
}
}

SCIP_RETCODE SCIPincludePresolCardinalitycore(SCIP* scip)
{
   Data* data = nullptr;
   SCIP_PRESOL* presol = nullptr;
   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, "cardinalitycore",
      "exact bounded residual-cover cardinality optimization", 100000000, 1, SCIP_PRESOLTIMING_FAST,
      executePresol, nullptr) );
   /* Install cleanup before allocating data; failed/duplicate inclusion owns none. */
   SCIP_CALL( SCIPsetPresolFree(scip, presol, freePresol) );
   SCIP_CALL( SCIPallocBlockMemory(scip, &data) );
   data->enabled = FALSE;
   SCIPpresolSetData(presol, reinterpret_cast<SCIP_PRESOLDATA*>(data));
   SCIP_CALL( SCIPsetPresolCopy(scip, presol, copyPresol) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/cardinalitycore/enabled",
      "enable exact bounded residual-cover cardinality optimization", &data->enabled, FALSE, FALSE, nullptr, nullptr) );
   return SCIP_OKAY;
}
