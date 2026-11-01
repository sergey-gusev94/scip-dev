/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

/**@file presol_countfrontier.cpp
 * @brief exact binary polynomial optimization with one retained resource total
 */

#include "scip/presol_countfrontier.h"
#include "scip/countfrontier_internal.hpp"
#include "scip/scip.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"
#include "scip/pub_var.h"

#include <cmath>
#include <cstring>
#include <map>
#include <new>
#include <stdexcept>
#include <unordered_map>

namespace
{
typedef int64_t Integer;
const Integer LIMIT = Integer(1) << 46;
struct Refusal {};
struct PresolData { SCIP_Bool enabled; };

Integer literal(SCIP_Real value)
{
   if( !std::isfinite(value) || std::abs(value) >= SCIP_Real(LIMIT) || std::floor(value) != value )
      throw Refusal();
   return Integer(value);
}

Integer sum(Integer a, Integer b)
{
   if( a <= -LIMIT || a >= LIMIT || b <= -LIMIT || b >= LIMIT
      || (b > 0 && a >= LIMIT - b) || (b < 0 && a <= -LIMIT - b) )
      throw Refusal();
   return a + b;
}

Integer product(Integer a, Integer b)
{
   if( a == 0 || b == 0 )
      return 0;
   if( std::abs(a) >= LIMIT || std::abs(b) >= LIMIT || std::abs(a) > (LIMIT - 1) / std::abs(b) )
      throw Refusal();
   return a * b;
}

/** A separate carrier flag avoids shifting by 64 when all 64 binary bits are present. */
struct Monomial
{
   uint64_t bits;
   bool carrier;
   bool operator<(const Monomial& other) const
   { return carrier != other.carrier ? carrier < other.carrier : bits < other.bits; }
};
typedef std::map<Monomial, Integer> Polynomial;
const Monomial CONSTANT = {0, false};
const Monomial CARRIER = {0, true};

int degree(uint64_t bits)
{
   int result = 0;
   while( bits != 0 ) { bits &= bits - 1; ++result; }
   return result;
}

void accumulate(Polynomial& polynomial, Monomial key, Integer coefficient)
{
   if( coefficient == 0 )
      return;
   Integer& value = polynomial[key];
   value = sum(value, coefficient);
   if( value == 0 )
      polynomial.erase(key);
   if( polynomial.size() > 4096 )
      throw Refusal();
}

/** Bounded eager source expansion: unsupported children refuse even in canceled terms. */
class Extractor
{
   SCIP* scip;
   const std::unordered_map<SCIP_VAR*, Monomial>& variables;
   size_t operations;
   size_t visits;

   void tick()
   {
      if( ++operations > 300000 || ((operations & 63u) == 1 && SCIPisStopped(scip)) )
         throw Refusal();
   }

   Polynomial multiply(const Polynomial& a, const Polynomial& b)
   {
      Polynomial result;
      for( const auto& left : a )
         for( const auto& right : b )
         {
            tick();
            Monomial key = {left.first.bits | right.first.bits, left.first.carrier || right.first.carrier};
            if( degree(key.bits) > 4 || (left.first.carrier && (right.first.carrier || right.first.bits != 0))
               || (right.first.carrier && left.first.bits != 0) )
               throw Refusal();
            accumulate(result, key, product(left.second, right.second));
         }
      return result;
   }

public:
   Extractor(SCIP* scip_, const std::unordered_map<SCIP_VAR*, Monomial>& variables_)
      : scip(scip_), variables(variables_), operations(0), visits(0) {}

   Polynomial read(SCIP_EXPR* expr, int depth = 0)
   {
      tick();
      if( ++visits > 8192 || depth > 64 )
         throw Refusal();
      const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
      SCIP_EXPR** children = SCIPexprGetChildren(expr);
      const int nchildren = SCIPexprGetNChildren(expr);
      Polynomial result;
      if( std::strcmp(name, "var") == 0 )
      {
         const auto variable = variables.find(SCIPgetVarExprVar(expr));
         if( variable == variables.end() )
            throw Refusal();
         accumulate(result, variable->second, 1);
      }
      else if( std::strcmp(name, "val") == 0 )
         accumulate(result, CONSTANT, literal(SCIPgetValueExprValue(expr)));
      else if( std::strcmp(name, "sum") == 0 )
      {
         accumulate(result, CONSTANT, literal(SCIPgetConstantExprSum(expr)));
         for( int i = 0; i < nchildren; ++i )
         {
            const Integer coefficient = literal(SCIPgetCoefsExprSum(expr)[i]);
            const Polynomial child = read(children[i], depth + 1);
            for( const auto& term : child )
            {
               tick();
               accumulate(result, term.first, product(coefficient, term.second));
            }
         }
      }
      else if( std::strcmp(name, "prod") == 0 )
      {
         accumulate(result, CONSTANT, literal(SCIPgetCoefExprProduct(expr)));
         for( int i = 0; i < nchildren; ++i )
         {
            const Polynomial child = read(children[i], depth + 1);
            result = multiply(result, child);
         }
      }
      else if( std::strcmp(name, "pow") == 0 )
      {
         const Integer exponent = literal(SCIPgetExponentExprPow(expr));
         if( exponent < 0 || exponent > 4 || nchildren != 1 )
            throw Refusal();
         const Polynomial child = read(children[0], depth + 1);
         accumulate(result, CONSTANT, 1);
         for( int i = 0; i < exponent; ++i )
            result = multiply(result, child);
      }
      else
         throw Refusal();
      Integer magnitude = 0;
      for( const auto& term : result )
      {
         tick();
         magnitude = sum(magnitude, std::abs(term.second));
      }
      return result;
   }
};

bool imposed(SCIP_CONS* cons)
{
   return SCIPconsIsActive(cons) && SCIPconsIsEnabled(cons) && SCIPconsIsChecked(cons)
      && SCIPconsIsEnforced(cons) && !SCIPconsIsDeleted(cons) && !SCIPconsIsLocal(cons)
      && !SCIPconsIsModifiable(cons);
}

Integer gcd(Integer a, Integer b)
{
   while( b != 0 ) { const Integer remainder = a % b; a = b; b = remainder; }
   return a;
}

Integer floorDivide(Integer a, Integer b)
{
   return a / b - ((a % b) < 0);
}

Integer ceilDivide(Integer a, Integer b)
{
   return a / b + ((a % b) > 0);
}

static SCIP_DECL_PRESOLCOPY(presolCopyCountfrontier)
{
   SCIP_CALL( SCIPincludePresolCountfrontier(scip) );
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLFREE(presolFreeCountfrontier)
{
   PresolData* data = reinterpret_cast<PresolData*>(SCIPpresolGetData(presol));
   SCIPfreeBlockMemory(scip, &data);
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(presolExecCountfrontier)
{
   *result = SCIP_DIDNOTRUN;
   if( !reinterpret_cast<const PresolData*>(SCIPpresolGetData(presol))->enabled )
      return SCIP_OKAY;
   *result = SCIP_DIDNOTFIND;
   if( SCIPisStopped(scip) || SCIPgetNConss(scip) != 2 || SCIPgetNVars(scip) < 3
      || SCIPgetNVars(scip) > 65 || SCIPgetNVars(scip) != SCIPgetNOrigVars(scip)
      || SCIPgetNFixedVars(scip) != 0 || SCIPgetNCliques(scip) != 0
      || SCIPgetNActivePricers(scip) != 0 || SCIPgetNActiveBenders(scip) != 0 )
      return SCIP_OKAY;
   SCIP_CONS* objective = nullptr;
   SCIP_CONS* resource = nullptr;
   for( int i = 0; i < 2; ++i )
   {
      SCIP_CONS* cons = SCIPgetConss(scip)[i];
      if( !imposed(cons) )
         return SCIP_OKAY;
      const char* name = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      if( std::strcmp(name, "nonlinear") == 0 && objective == nullptr )
         objective = cons;
      else if( std::strcmp(name, "linear") == 0 && resource == nullptr )
         resource = cons;
      else
         return SCIP_OKAY;
   }
   if( objective == nullptr || resource == nullptr )
      return SCIP_OKAY;

   try
   {
      SCIP_VAR* carrier = nullptr;
      Integer cost = 0;
      std::vector<SCIP_VAR*> binaries;
      std::unordered_map<SCIP_VAR*, Monomial> variables;
      for( int i = 0; i < SCIPgetNOrigVars(scip); ++i )
         if( SCIPvarGetHolelistOriginal(SCIPgetOrigVars(scip)[i]) != nullptr )
            throw Refusal();
      for( int i = 0; i < SCIPgetNVars(scip); ++i )
      {
         SCIP_VAR* var = SCIPgetVars(scip)[i];
         if( SCIPvarGetNVlbs(var) != 0 || SCIPvarGetNVubs(var) != 0
            || SCIPvarGetNImpls(var, FALSE) != 0 || SCIPvarGetNImpls(var, TRUE) != 0
            || SCIPvarGetHolelistGlobal(var) != nullptr || SCIPvarGetHolelistLocal(var) != nullptr )
            throw Refusal();
         if( SCIPvarGetObj(var) != 0 )
         {
            if( carrier != nullptr || std::abs(SCIPvarGetObj(var)) != 1.0
               || SCIPvarGetType(var) != SCIP_VARTYPE_CONTINUOUS )
               throw Refusal();
            carrier = var;
            cost = Integer(SCIPvarGetObj(var));
            variables[var] = CARRIER;
         }
         else
         {
            if( binaries.size() >= 64
               || (SCIPvarGetType(var) != SCIP_VARTYPE_BINARY && SCIPvarGetType(var) != SCIP_VARTYPE_INTEGER)
               || SCIPvarGetLbGlobal(var) != 0
               || SCIPvarGetUbGlobal(var) != 1 || SCIPvarGetLbLocal(var) != 0 || SCIPvarGetUbLocal(var) != 1 )
               throw Refusal();
            const Monomial key = {uint64_t(1) << binaries.size(), false};
            variables[var] = key;
            binaries.push_back(var);
         }
      }
      if( carrier == nullptr || binaries.size() < 2 || binaries.size() > 64 )
         throw Refusal();
      std::vector<Integer> weights(binaries.size(), 0);
      if( SCIPgetNVarsLinear(scip, resource) > 128 )
         throw Refusal();
      for( int j = 0; j < SCIPgetNVarsLinear(scip, resource); ++j )
      {
         const auto var = variables.find(SCIPgetVarsLinear(scip, resource)[j]);
         if( var == variables.end() || var->second.carrier )
            throw Refusal();
         size_t index = 0;
         while( (uint64_t(1) << index) != var->second.bits )
            ++index;
         weights[index] = sum(weights[index], literal(SCIPgetValsLinear(scip, resource)[j]));
      }
      Integer divisor = 0;
      for( Integer weight : weights )
         divisor = gcd(divisor, std::abs(weight));
      if( divisor == 0 )
         throw Refusal();
      Integer lo = 0;
      Integer hi = 0;
      for( Integer& weight : weights )
      {
         weight /= divisor;
         if( weight < 0 ) lo = sum(lo, weight); else hi = sum(hi, weight);
      }
      if( hi - lo > 256 )
         throw Refusal();
      const SCIP_Real lhs = SCIPgetLhsLinear(scip, resource);
      const SCIP_Real rhs = SCIPgetRhsLinear(scip, resource);
      if( lhs > rhs )
         throw Refusal();
      const Integer lower = SCIPisInfinity(scip, -lhs) ? lo : std::max(lo, ceilDivide(literal(lhs), divisor));
      const Integer upper = SCIPisInfinity(scip, rhs) ? hi : std::min(hi, floorDivide(literal(rhs), divisor));
      Extractor extractor(scip, variables);
      Polynomial polynomial = extractor.read(SCIPgetExprNonlinear(objective));
      const auto auxterm = polynomial.find(CARRIER);
      if( auxterm == polynomial.end() || std::abs(auxterm->second) != 1 )
         throw Refusal();
      const Integer rowcost = auxterm->second;
      polynomial.erase(auxterm);
      const SCIP_Real objlhs = SCIPgetLhsNonlinear(objective);
      const SCIP_Real objrhs = SCIPgetRhsNonlinear(objective);
      const SCIP_Real side = cost * rowcost < 0 ? objrhs : objlhs;
      if( objlhs > objrhs || SCIPisInfinity(scip, std::abs(side)) )
         throw Refusal();
      for( auto& term : polynomial )
      {
         if( term.first.carrier )
            throw Refusal();
         term.second = product(-cost * rowcost, term.second);
      }
      accumulate(polynomial, CONSTANT, product(cost * rowcost, literal(side)));
      std::vector<scip_countfrontier::Term> terms;
      for( const auto& term : polynomial )
      {
         scip_countfrontier::Term entry = {term.first.bits, term.second};
         terms.push_back(entry);
      }
      const scip_countfrontier::Result optimum = scip_countfrontier::solve(int(binaries.size()), terms,
         weights, lower, upper, [scip]() { return SCIPisStopped(scip); });
      if( !optimum.success || optimum.empty || SCIPisStopped(scip) )
         return SCIP_OKAY;
      const SCIP_Real value = SCIP_Real(cost * optimum.value);
      if( value < SCIPvarGetLbGlobal(carrier) || value > SCIPvarGetUbGlobal(carrier)
         || value < SCIPvarGetLbLocal(carrier) || value > SCIPvarGetUbLocal(carrier) )
         return SCIP_OKAY;
      SCIP_SOL* sol = nullptr;
      SCIP_CALL( SCIPcreateSol(scip, &sol, nullptr) );
      for( size_t i = 0; i < binaries.size(); ++i )
         SCIP_CALL_FINALLY( SCIPsetSolVal(scip, sol, binaries[i], (optimum.assignment >> i) & 1u), SCIPfreeSol(scip, &sol) );
      SCIP_CALL_FINALLY( SCIPsetSolVal(scip, sol, carrier, value), SCIPfreeSol(scip, &sol) );
      SCIP_Bool feasible = FALSE;
      SCIP_CALL_FINALLY( SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible), SCIPfreeSol(scip, &sol) );
      if( feasible && !SCIPisStopped(scip) )
         SCIP_CALL_FINALLY( SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE), SCIPfreeSol(scip, &sol) );
      if( !feasible || SCIPisStopped(scip) )
      {
         SCIP_CALL( SCIPfreeSol(scip, &sol) );
         return SCIP_OKAY;
      }
      SCIP_Bool stored = FALSE;
      /* The pool receives a copy; the temporary remains caller-owned even
       * when a storage event returns an error after inserting that copy. */
      SCIP_RETCODE submitcode = SCIPtrySol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored);
      SCIP_RETCODE freecode = SCIPfreeSol(scip, &sol);
      SCIP_CALL( submitcode );
      SCIP_CALL( freecode );
      if( SCIPisStopped(scip) )
         return SCIP_OKAY;
      SCIP_Bool infeasible = FALSE;
      SCIP_Bool tightened = FALSE;
      if( cost > 0 )
         SCIP_CALL( SCIPtightenVarLb(scip, carrier, value, TRUE, &infeasible, &tightened) );
      else
         SCIP_CALL( SCIPtightenVarUb(scip, carrier, value, TRUE, &infeasible, &tightened) );
      if( infeasible )
         return SCIP_ERROR; /* the validated attaining point forbids a conflicting bound */
      if( tightened )
      {
         ++*nchgbds;
         *result = SCIP_SUCCESS;
      }
      SCIPverbMessage(scip, SCIP_VERBLEVEL_NORMAL, nullptr,
         "countfrontier: exact count-conditioned objective %lld, %d binaries, total %lld, bound tightened %u\n",
         static_cast<long long>(optimum.value), int(binaries.size()), static_cast<long long>(optimum.total), tightened);
   }
   catch( const Refusal& ) {}
   catch( const std::bad_alloc& ) { return SCIP_NOMEMORY; }
   return SCIP_OKAY;
}
}

SCIP_RETCODE SCIPincludePresolCountfrontier(SCIP* scip)
{
   PresolData* data = nullptr;
   SCIP_CALL( SCIPallocBlockMemory(scip, &data) );
   data->enabled = FALSE;
   SCIP_PRESOL* presol = nullptr;
   SCIP_CALL_FINALLY( SCIPincludePresolBasic(scip, &presol, "countfrontier",
         "exact binary polynomial optimization retaining one resource total", 100000000, 1,
         SCIP_PRESOLTIMING_FAST, presolExecCountfrontier, reinterpret_cast<SCIP_PRESOLDATA*>(data)),
      SCIPfreeBlockMemory(scip, &data) );
   SCIP_CALL( SCIPsetPresolFree(scip, presol, presolFreeCountfrontier) );
   SCIP_CALL( SCIPsetPresolCopy(scip, presol, presolCopyCountfrontier) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/countfrontier/enabled",
         "enable exact count-conditioned binary frontier optimization", &data->enabled, FALSE,
         FALSE, nullptr, nullptr) );
   return SCIP_OKAY;
}
