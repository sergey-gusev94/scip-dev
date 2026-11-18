/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */
/**@file presol_pottselimination.cpp
 * @brief bounded exact signed Potts elimination on a complete one-hot source model
 */
#include "scip/presol_pottselimination.h"
#include "scip/pottselimination_internal.hpp"
#include "scip/pottscanonical_internal.hpp"
#include "scip/cons_linear.h"
#include "scip/cons_setppc.h"
#include "scip/cons_nonlinear.h"
#include "scip/optimum_publication.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"
#include "scip/pub_var.h"
#include "scip/scip.h"
#include <chrono>
#include <cmath>
#include <cstring>
#include <unordered_map>

namespace
{
using namespace scip_potts;
using Monomial = std::vector<int>;
using Polynomial = std::map<Monomial, Integer>;
struct Data { SCIP_Bool enabled; };

Integer integer(SCIP_Real value)
{
   if( !std::isfinite(value) || std::trunc(value) != value || std::abs(value) >= std::ldexp(1.0, 40) )
      throw Refusal("finite exact integer coefficient required");
   return Integer(value);
}
void add(Polynomial& polynomial, const Monomial& key, Integer value)
{
   auto found = polynomial.find(key);
   Integer sum = checked(Integer(value) + (found == polynomial.end() ? 0 : found->second));
   if( sum == 0 ) { if( found != polynomial.end() ) polynomial.erase(found); }
   else polynomial[key] = sum;
}

/** Every original operand is visited before algebraic cancellation. In particular
 * zero products and zeroth powers cannot conceal restricted log/reciprocal domains.
 */
class Capture
{
   SCIP* scip;
   const std::unordered_map<SCIP_VAR*, int>& indices;
   int auxiliary;
   size_t operations = 0;
   size_t stored = 0;
   std::chrono::steady_clock::time_point deadline;
   std::unordered_map<SCIP_EXPR*, Polynomial> cache;
   Polynomial multiply(const Polynomial& a, const Polynomial& b)
   {
      Polynomial result;
      for( const auto& left : a ) for( const auto& right : b )
      {
         tick();
         Monomial key = left.first;
         key.insert(key.end(), right.first.begin(), right.first.end());
         std::sort(key.begin(), key.end());
         if( key.size() > 2 ) throw Refusal("quadratic syntax required");
         if( key.size() == 2 && key[0] == key[1] )
         {
            if( key[0] == auxiliary ) throw Refusal("nonlinear objective carrier");
            key.pop_back();
         }
         if( key.size() == 2 && std::binary_search(key.begin(), key.end(), auxiliary) )
            throw Refusal("nonlinear objective carrier");
         add(result, key, scip_potts::multiply(left.second,right.second));
      }
      return result;
   }
public:
   Capture(SCIP* scip_, const std::unordered_map<SCIP_VAR*, int>& indices_, int auxiliary_)
      : scip(scip_), indices(indices_), auxiliary(auxiliary_),
        deadline(std::chrono::steady_clock::now() + std::chrono::milliseconds(200)) {}
   void tick()
   {
      if( ++operations > 200000 ) throw Refusal("source work limit");
      if( (operations & 255) == 0 && (SCIPisStopped(scip) || std::chrono::steady_clock::now() >= deadline) )
         throw Refusal("source deadline");
   }
   void finish() const
   {
      if( SCIPisStopped(scip) || std::chrono::steady_clock::now() >= deadline ) throw Refusal("publication deadline");
   }
   Polynomial expression(SCIP_EXPR* expr, int depth = 0)
   {
      tick();
      if( depth > 128 ) throw Refusal("expression depth");
      auto hit = cache.find(expr);
      if( hit != cache.end() ) return hit->second;
      const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
      int nchildren = SCIPexprGetNChildren(expr);
      SCIP_EXPR** children = SCIPexprGetChildren(expr);
      Polynomial result;
      if( std::strcmp(name, "var") == 0 )
      {
         auto found = indices.find(SCIPgetVarExprVar(expr));
         if( found == indices.end() ) throw Refusal("unmapped source variable");
         add(result, {found->second}, 1);
      }
      else if( std::strcmp(name, "val") == 0 ) add(result, {}, integer(SCIPgetValueExprValue(expr)));
      else if( std::strcmp(name, "sum") == 0 )
      {
         add(result, {}, integer(SCIPgetConstantExprSum(expr)));
         for( int i = 0; i < nchildren; ++i )
         {
            Integer coefficient = integer(SCIPgetCoefsExprSum(expr)[i]);
            Polynomial child = expression(children[i], depth+1);
            for( const auto& term : child ) { tick(); add(result, term.first, scip_potts::multiply(coefficient,term.second)); }
         }
      }
      else if( std::strcmp(name, "prod") == 0 )
      {
         add(result, {}, integer(SCIPgetCoefExprProduct(expr)));
         for( int i = 0; i < nchildren; ++i )
         {
            Polynomial child = expression(children[i], depth+1);
            result = multiply(result, child);
         }
      }
      else if( std::strcmp(name, "pow") == 0 )
      {
         Integer exponent = integer(SCIPgetExponentExprPow(expr));
         if( nchildren != 1 || exponent < 0 || exponent > 2 ) throw Refusal("unsupported power");
         Polynomial child = expression(children[0], depth+1);
         add(result, {}, 1);
         for( int i = 0; i < exponent; ++i ) result = multiply(result, child);
      }
      else throw Refusal("unsupported source operator");
      stored += result.size();
      if( stored > 100000 ) throw Refusal("source storage limit");
      cache.emplace(expr, result);
      return result;
   }
};

/** Transformation may cancel zero terms. Preserve the original operator-domain
 * guard even when the transformed row no longer contains that operand. */
void originalSyntax(SCIP_EXPR* expr, std::set<SCIP_EXPR*>& seen, Capture& capture, int depth = 0)
{
   capture.tick();
   if( depth > 128 || seen.size() >= 50000 ) throw Refusal("original syntax limit");
   if( !seen.insert(expr).second ) return;
   const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
   if( std::strcmp(name, "val") == 0 ) (void)integer(SCIPgetValueExprValue(expr));
   else if( std::strcmp(name, "sum") == 0 )
   {
      (void)integer(SCIPgetConstantExprSum(expr));
      for( int i = 0; i < SCIPexprGetNChildren(expr); ++i )
      { capture.tick(); (void)integer(SCIPgetCoefsExprSum(expr)[i]); }
   }
   else if( std::strcmp(name, "prod") == 0 ) (void)integer(SCIPgetCoefExprProduct(expr));
   else if( std::strcmp(name, "pow") == 0 )
   {
      Integer exponent = integer(SCIPgetExponentExprPow(expr));
      if( exponent < 0 || exponent > 2 ) throw Refusal("unsupported original power");
   }
   else if( std::strcmp(name, "var") != 0 ) throw Refusal("unsupported original operator");
   for( int i = 0; i < SCIPexprGetNChildren(expr); ++i ) originalSyntax(SCIPexprGetChildren(expr)[i], seen, capture, depth+1);
}

static SCIP_DECL_PRESOLCOPY(copyPotts)
{
   SCIP_CALL( SCIPincludePresolPottselimination(scip) );
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLFREE(freePotts)
{
   auto* data = reinterpret_cast<Data*>(SCIPpresolGetData(presol));
   SCIPfreeBlockMemory(scip, &data);
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLEXEC(execPotts)
{
   *result = SCIP_DIDNOTRUN;
   const auto* data = reinterpret_cast<const Data*>(SCIPpresolGetData(presol));
   if( !data->enabled ) return SCIP_OKAY;
   *result = SCIP_DIDNOTFIND;
   if( SCIPgetNVars(scip) < 5 || SCIPgetNVars(scip) > 1025 || SCIPgetNConss(scip) < 3
      || SCIPgetNConss(scip) > 129 || SCIPgetNActivePricers(scip) != 0
      || SCIPgetNActiveBenders(scip) != 0 || SCIPgetNCliques(scip) != 0
      || SCIPgetNFixedVars(scip) != 0
      || SCIPgetNOrigVars(scip) != SCIPgetNVars(scip)
      || SCIPisReoptEnabled(scip) || SCIPisStopped(scip) )
      return SCIP_OKAY;
   try
   {
      std::unordered_map<SCIP_VAR*, int> indices;
      std::vector<SCIP_VAR*> binaries;
      SCIP_VAR* auxiliary = nullptr;
      Integer objective = 0;
      for( int i = 0; i < SCIPgetNVars(scip); ++i )
      {
         SCIP_VAR* var = SCIPgetVars(scip)[i];
         // Complete handler checks do not cover every native metadata owner.
         // This root proof supports explicit rows and interval boxes only.
         if( SCIPvarGetNVlbs(var) != 0 || SCIPvarGetNVubs(var) != 0
            || SCIPvarGetNImpls(var, FALSE) != 0 || SCIPvarGetNImpls(var, TRUE) != 0
            || SCIPvarGetHolelistGlobal(var) != nullptr || SCIPvarGetHolelistLocal(var) != nullptr )
            throw Refusal("unsupported native variable metadata");
         if( SCIPvarGetObj(var) != 0 )
         {
            if( auxiliary != nullptr || std::abs(SCIPvarGetObj(var)) != 1
               || SCIPvarGetType(var) != SCIP_VARTYPE_CONTINUOUS ) throw Refusal("unit objective carrier required");
            auxiliary = var;
            objective = Integer(SCIPvarGetObj(var));
         }
         else
         {
            if( (SCIPvarGetType(var) != SCIP_VARTYPE_BINARY && SCIPvarGetType(var) != SCIP_VARTYPE_INTEGER)
               || SCIPvarGetLbGlobal(var) != 0
               || SCIPvarGetUbGlobal(var) != 1 ) throw Refusal("full Boolean domains required");
            indices[var] = int(binaries.size());
            binaries.push_back(var);
         }
      }
      if( auxiliary == nullptr ) throw Refusal("missing objective carrier");
      const int auxindex = int(binaries.size());
      indices[auxiliary] = auxindex;
      Capture capture(scip, indices, auxindex);
      for( int i = 0; i < SCIPgetNOrigVars(scip); ++i )
      {
         capture.tick();
         SCIP_VAR* transformed = nullptr;
         SCIP_CALL( SCIPgetTransformedVar(scip, SCIPgetOrigVars(scip)[i], &transformed) );
         if( transformed == nullptr || !SCIPvarIsActive(transformed) || indices.find(transformed) == indices.end() )
            throw Refusal("unowned original variable reconstruction");
         if( SCIPvarGetHolelistOriginal(SCIPgetOrigVars(scip)[i]) != nullptr )
            throw Refusal("unsupported original domain holes");
      }
      std::set<SCIP_EXPR*> originalseen;
      for( int c = 0; c < SCIPgetNOrigConss(scip); ++c )
      {
         capture.tick();
         SCIP_CONS* cons = SCIPgetOrigConss(scip)[c];
         if( !SCIPconsIsChecked(cons) || !SCIPconsIsEnforced(cons) )
            throw Refusal("checked and enforced original source required");
         const char* handler = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
         if( std::strcmp(handler, "nonlinear") == 0 ) originalSyntax(SCIPgetExprNonlinear(cons), originalseen, capture);
         else if( std::strcmp(handler, "linear") != 0 && std::strcmp(handler, "setppc") != 0 )
            throw Refusal("unsupported original constraint");
      }
      std::vector<std::vector<int>> groups;
      std::vector<int> group(binaries.size(), -1);
      std::vector<int> label(binaries.size(), -1);
      SCIP_CONS* objectivecons = nullptr;
      for( int c = 0; c < SCIPgetNConss(scip); ++c )
      {
         capture.tick();
         SCIP_CONS* cons = SCIPgetConss(scip)[c];
         if( SCIPconsIsLocal(cons) || SCIPconsIsModifiable(cons) || !SCIPconsIsChecked(cons)
            || !SCIPconsIsEnforced(cons)
            || !SCIPconsIsEnabled(cons) || !SCIPconsIsActive(cons) || SCIPconsIsDeleted(cons) )
            throw Refusal("static checked and enforced source required");
         const char* handler = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
         SCIP_VAR** vars = nullptr;
         int nvars = 0;
         if( std::strcmp(handler, "nonlinear") == 0 )
         {
            if( objectivecons != nullptr ) throw Refusal("extra nonlinear row");
            objectivecons = cons;
            continue;
         }
         if( std::strcmp(handler, "linear") == 0 )
         {
            nvars = SCIPgetNVarsLinear(scip, cons);
            vars = SCIPgetVarsLinear(scip, cons);
            if( SCIPgetLhsLinear(scip, cons) != 1 || SCIPgetRhsLinear(scip, cons) != 1 )
               throw Refusal("exactly-one rows required");
            for( int i = 0; i < nvars; ++i ) if( SCIPgetValsLinear(scip, cons)[i] != 1 )
               throw Refusal("unit exactly-one coefficients required");
         }
         else if( std::strcmp(handler, "setppc") == 0 )
         {
            if( SCIPgetTypeSetppc(scip, cons) != SCIP_SETPPCTYPE_PARTITIONING ) throw Refusal("partition rows required");
            nvars = SCIPgetNVarsSetppc(scip, cons);
            vars = SCIPgetVarsSetppc(scip, cons);
         }
         else throw Refusal("unsupported source row");
         if( nvars < 2 || nvars > 16 || (!groups.empty() && int(groups[0].size()) != nvars) )
            throw Refusal("equal label dimensions required");
         std::vector<int> members;
         for( int i = 0; i < nvars; ++i )
         {
            auto found = indices.find(vars[i]);
            if( found == indices.end() || found->second == auxindex || group[found->second] >= 0 )
               throw Refusal("disjoint complete groups required");
            group[found->second] = int(groups.size());
            members.push_back(found->second);
         }
         std::sort(members.begin(), members.end());
         for( int i = 0; i < nvars; ++i ) label[members[i]] = i;
         groups.push_back(std::move(members));
      }
      if( objectivecons == nullptr || groups.size() < 2 || std::find(group.begin(), group.end(), -1) != group.end() )
         throw Refusal("complete one-hot source required");
      Polynomial polynomial = capture.expression(SCIPgetExprNonlinear(objectivecons));
      // The certificate reads the live rows. It proves the original optimum only if the original model has
      // the same rows, boxes and objective carrier: an edited live row or box could be stronger.
      {
         if( SCIPgetTransObjscale(scip) != 1 || SCIPgetNOrigConss(scip) != SCIPgetNConss(scip) )
            throw Refusal("live model differs from the original");
         std::unordered_map<SCIP_VAR*, int> originalindices;
         for( int i = 0; i < SCIPgetNOrigVars(scip); ++i )
         {
            SCIP_VAR* original = SCIPgetOrigVars(scip)[i];
            SCIP_VAR* transformed = nullptr;
            SCIP_CALL( SCIPgetTransformedVar(scip, original, &transformed) );
            // Labels must be integral in the original model too: the polynomial replay uses x^2 = x.
            const bool label = transformed != auxiliary;
            if( (label ? SCIPvarGetType(original) != SCIP_VARTYPE_BINARY && SCIPvarGetType(original) != SCIP_VARTYPE_INTEGER
                  : SCIPvarGetType(original) != SCIPvarGetType(transformed))
               || SCIPvarGetLbOriginal(original) != SCIPvarGetLbGlobal(transformed)
               || SCIPvarGetUbOriginal(original) != SCIPvarGetUbGlobal(transformed)
               || int(SCIPgetObjsense(scip)) * SCIPvarGetObj(original) != SCIPvarGetObj(transformed) )
               throw Refusal("live box or objective differs from the original");
            auto found = indices.find(transformed);
            if( found == indices.end() ) throw Refusal("unowned original variable reconstruction");
            originalindices[original] = found->second;
         }
         Capture source(scip, originalindices, auxindex);
         std::set<std::vector<int>> livegroups(groups.begin(), groups.end());
         std::set<std::vector<int>> originalgroups;
         int nnonlinear = 0;
         for( int c = 0; c < SCIPgetNOrigConss(scip); ++c )
         {
            source.tick();
            SCIP_CONS* cons = SCIPgetOrigConss(scip)[c];
            const char* handler = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
            SCIP_VAR** vars = nullptr;
            int nvars = 0;
            if( std::strcmp(handler, "nonlinear") == 0 )
            {
               if( ++nnonlinear > 1 || source.expression(SCIPgetExprNonlinear(cons)) != polynomial
                  || SCIPgetLhsNonlinear(cons) != SCIPgetLhsNonlinear(objectivecons)
                  || SCIPgetRhsNonlinear(cons) != SCIPgetRhsNonlinear(objectivecons) )
                  throw Refusal("live objective row differs from the original");
               continue;
            }
            if( std::strcmp(handler, "linear") == 0 )
            {
               nvars = SCIPgetNVarsLinear(scip, cons);
               vars = SCIPgetVarsLinear(scip, cons);
               if( SCIPgetLhsLinear(scip, cons) != 1 || SCIPgetRhsLinear(scip, cons) != 1 )
                  throw Refusal("original exactly-one rows required");
               for( int i = 0; i < nvars; ++i ) if( SCIPgetValsLinear(scip, cons)[i] != 1 )
                  throw Refusal("original unit exactly-one coefficients required");
            }
            else if( std::strcmp(handler, "setppc") == 0 && SCIPgetTypeSetppc(scip, cons) == SCIP_SETPPCTYPE_PARTITIONING )
            {
               nvars = SCIPgetNVarsSetppc(scip, cons);
               vars = SCIPgetVarsSetppc(scip, cons);
            }
            else throw Refusal("unsupported original row");
            std::vector<int> members;
            for( int i = 0; i < nvars; ++i )
            {
               auto found = originalindices.find(vars[i]);
               if( found == originalindices.end() ) throw Refusal("unmapped original row variable");
               members.push_back(found->second);
            }
            std::sort(members.begin(), members.end());
            originalgroups.insert(std::move(members));
         }
         if( nnonlinear != 1 || originalgroups != livegroups )
            throw Refusal("live rows differ from the original");
      }
      auto carrier = polynomial.find({auxindex});
      if( carrier == polynomial.end() || std::abs(carrier->second) != 1 ) throw Refusal("unit affine carrier required");
      Integer carriercoef = carrier->second;
      polynomial.erase(carrier);
      SCIP_Real lhs = SCIPgetLhsNonlinear(objectivecons);
      SCIP_Real rhs = SCIPgetRhsNonlinear(objectivecons);
      SCIP_Real side = objective*carriercoef < 0 ? rhs : lhs;
      if( lhs > rhs || SCIPisInfinity(scip, std::abs(side)) ) throw Refusal("objective row orientation");
      for( auto& term : polynomial )
      {
         if( std::binary_search(term.first.begin(), term.first.end(), auxindex) ) throw Refusal("nonlinear carrier");
         term.second = checked(-Integer(objective)*carriercoef*term.second);
      }
      add(polynomial, {}, checked(Integer(objective)*carriercoef*integer(side)));
      const int q = int(groups[0].size());
      Problem problem;
      problem.labels = q;
      problem.unary.assign(groups.size(), std::vector<Integer>(q, 0));
      std::map<std::pair<int,int>, std::vector<Integer>> matrices;
      // Every categorical cost is scaled by two, so half-integral gauges remain exact integers.
      for( const auto& term : polynomial )
      {
         capture.tick();
         Integer value = checked(Integer(2)*term.second);
         if( term.first.empty() ) problem.constant = checked(Integer(problem.constant)+value);
         else if( term.first.size() == 1 )
         {
            int i = term.first[0];
            auto& cost = problem.unary[group[i]][label[i]];
            cost = checked(Integer(cost)+value);
         }
         else
         {
            int i = term.first[0];
            int j = term.first[1];
            if( group[i] == group[j] ) continue; // Distinct one-hot labels cannot both be selected.
            if( group[i] > group[j] ) std::swap(i,j);
            auto key = std::make_pair(group[i],group[j]);
            auto insertion = matrices.emplace(key, std::vector<Integer>(q*q,0));
            auto& cost = insertion.first->second[label[i]*q+label[j]];
            cost = checked(Integer(cost)+value);
         }
      }
      for( const auto& block : matrices )
      {
         const auto& matrix = block.second;
         // matrix is 2*M. Extract w in the same scaled units; exact divisibility is checked.
         Integer residual = checked(Integer(matrix[q+1])-matrix[q]-matrix[1]+matrix[0]);
         if( residual % 2 != 0 ) throw Refusal("nonintegral scaled gauge");
         Integer weight = residual/2;
         for( int a = 0; a < q; ++a ) for( int b = 0; b < q; ++b )
         {
            capture.tick();
            Integer observed = checked(Integer(matrix[a*q+b])-matrix[a*q]-matrix[b]+matrix[0]);
            if( observed != checked(Integer(weight)*((a==b)-(a==0)-(b==0)+1)) )
               throw Refusal("pair block is not Potts modulo unary potentials");
         }
         const int g = block.first.first;
         const int h = block.first.second;
         for( int a = 0; a < q; ++a )
         {
            problem.unary[g][a] = checked(Integer(problem.unary[g][a])+matrix[a*q]- (a==0 ? weight : 0));
            problem.unary[h][a] = checked(Integer(problem.unary[h][a])+matrix[a]- (a==0 ? weight : 0));
         }
         problem.constant = checked(Integer(problem.constant)-matrix[0]+weight);
         if( weight != 0 ) problem.edges[block.first] = weight;
      }
      bool symmetric = true;
      for( const auto& unary : problem.unary )
         for( Integer value : unary ) if( value != unary[0] ) symmetric = false;
      const auto poll = [&]() { capture.finish(); };
      Result optimum = symmetric ? eliminateCanonical(problem, 16384, 2000000, poll)
         : eliminate(problem, 16384, 2000000, poll);
      if( optimum.value % 2 != 0 ) throw Refusal("original objective is not integral");
      Integer floor = optimum.value/2;
      std::vector<int> point(binaries.size(),0);
      for( size_t g = 0; g < groups.size(); ++g ) point[groups[g][optimum.labels[g]]] = 1;
      Integer original = 0;
      for( const auto& term : polynomial )
      {
         bool present = true;
         for( int i : term.first ) present = present && point[i] != 0;
         if( present ) original = checked(Integer(original)+term.second);
      }
      if( original != floor ) throw Refusal("original objective replay failed");
      SCIP_Real carrierpoint = SCIP_Real(objective*floor);
      if( carrierpoint < SCIPvarGetLbGlobal(auxiliary) || carrierpoint > SCIPvarGetUbGlobal(auxiliary) )
         throw Refusal("attainer violates carrier domain");
      capture.finish();
      SCIP_SOL* solution = nullptr;
      SCIP_CALL( SCIPcreateSol(scip, &solution, nullptr) );
      for( size_t i = 0; i < binaries.size(); ++i ) SCIP_CALL_FINALLY( SCIPsetSolVal(scip, solution, binaries[i], point[i]),
         solution != nullptr ? (void)SCIPfreeSol(scip, &solution) : (void)0 );
      SCIP_CALL_FINALLY( SCIPsetSolVal(scip, solution, auxiliary, carrierpoint),
         solution != nullptr ? (void)SCIPfreeSol(scip, &solution) : (void)0 );
      SCIP_Bool feasible = FALSE;
      SCIP_CALL_FINALLY( SCIPcheckSol(scip, solution, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible),
         solution != nullptr ? (void)SCIPfreeSol(scip, &solution) : (void)0 );
      if( feasible )
         SCIP_CALL_FINALLY( SCIPcheckSolOrig(scip, solution, &feasible, FALSE, TRUE),
            solution != nullptr ? (void)SCIPfreeSol(scip, &solution) : (void)0 );
      // The carrier bound is the exact optimum without a tolerance allowance (the exact-optimum
      // exception). floor is the transformed objective minimum and |floor| < 2^51 is exact.
      const SCIP_Real minimum = SCIP_Real(floor);
      if( !feasible || !SCIPoptimumIncumbentsCompatible(scip, minimum) )
      {
         SCIP_CALL( SCIPfreeSol(scip, &solution) );
         return SCIP_OKAY;
      }
      // Checking and storing are native calls. Do not start a bound mutation after the allowance expired.
      try { capture.finish(); }
      catch( const Refusal& ) { SCIP_CALL( SCIPfreeSol(scip, &solution) ); return SCIP_OKAY; }
      SCIP_Bool stored = FALSE;
      SCIP_CALL_FINALLY( SCIPtrySol(scip, solution, FALSE, TRUE, TRUE, TRUE, TRUE, &stored),
         (void)SCIPfreeSol(scip, &solution) );
      // The stored witness: a copy, or an equal solution stored before (a heuristic may have found it).
      SCIP_SOL* witness = SCIPoptimumBestWithValues(scip, solution);
      SCIP_CALL( SCIPfreeSol(scip, &solution) );
      try { capture.finish(); }
      catch( const Refusal& )
      {
         if( stored ) SCIPverbMessage(scip, SCIP_VERBLEVEL_NORMAL, nullptr,
            "pottselimination: checked point stored; allowance expired before bound publication\n");
         return SCIP_OKAY;
      }
      if( SCIPisStopped(scip) || !SCIPoptimumPublicationAllowed(scip, minimum, witness, witness != nullptr) )
         return SCIP_OKAY;
      SCIP_Bool infeasible = FALSE;
      SCIP_Bool tightened = FALSE;
      if( objective > 0 ) SCIP_CALL( SCIPtightenVarLb(scip, auxiliary, carrierpoint, TRUE, &infeasible, &tightened) );
      else SCIP_CALL( SCIPtightenVarUb(scip, auxiliary, carrierpoint, TRUE, &infeasible, &tightened) );
      if( infeasible ) { SCIPerrorMessage("Potts bound conflicts with its checked attainer\n"); return SCIP_ERROR; }
      if( tightened ) ++*nchgbds;
      // End the solve on the stored witness: no solution better than the cutoff exists. A continuing
      // search could accept another point beyond the objective band.
      *result = SCIP_CUTOFF;
      SCIPverbMessage(scip, SCIP_VERBLEVEL_NORMAL, nullptr,
         "pottselimination: exact objective %lld, %d groups, %d labels, %zu transitions, label quotient %u, bound tightened %u\n",
         static_cast<long long>(floor), int(groups.size()), q, optimum.transitions, unsigned(symmetric), tightened);
   }
   catch( const Refusal& ) { /* Optional refusal leaves all source constraints intact. */ }
   catch( const std::bad_alloc& ) { return SCIP_NOMEMORY; }
   return SCIP_OKAY;
}
}

SCIP_RETCODE SCIPincludePresolPottselimination(SCIP* scip)
{
   Data* data = nullptr;
   SCIP_CALL( SCIPallocBlockMemory(scip, &data) );
   data->enabled = FALSE;
   SCIP_PRESOL* presol = nullptr;
   SCIP_CALL_FINALLY( SCIPincludePresolBasic(scip, &presol, "pottselimination",
      "exact bounded signed one-hot Potts elimination", 100000000, 1, SCIP_PRESOLTIMING_FAST,
      execPotts, reinterpret_cast<SCIP_PRESOLDATA*>(data)), SCIPfreeBlockMemory(scip, &data) );
   SCIP_CALL_FINALLY( SCIPsetPresolFree(scip, presol, freePotts), SCIPfreeBlockMemory(scip, &data) );
   SCIP_CALL( SCIPsetPresolCopy(scip, presol, copyPotts) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/pottselimination/enabled",
      "enable exact bounded signed one-hot Potts elimination", &data->enabled, FALSE, TRUE, nullptr, nullptr) );
   return SCIP_OKAY;
}
