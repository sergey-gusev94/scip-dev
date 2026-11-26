/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

/**@file presol_booleanlowreach.cpp
 * @brief exact complement-quotient dynamic programming for bounded-reach Boolean objectives
 */

#include "scip/presol_booleanlowreach.h"
#include "scip/booleanlevels_native.h"
#include "scip/optimum_publication.h"
#include <chrono>
#include "scip/booleanlowreach_internal.hpp"
#include "scip/scip.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"
#include "scip/pub_var.h"

#include <cmath>
#include <cstring>
#include <new>
#include <unordered_map>

namespace
{
using namespace scip_booleanlowreach;

struct PresolData
{
   SCIP_Bool enabled;
   SCIP_Bool copied;
   SCIP_Bool levels;
   SCIP_Bool largelevelcap;
   SCIP_Bool applicable;
   SCIP_Bool acted;
   SCIP_Real levelseconds;
};

/** Polynomial source recognition. Every subtree is visited, including zero terms:
 * dropping an unsupported log/division domain is not an algebraic simplification.
 */
class Extractor
{
   SCIP* scip;
   const std::unordered_map<SCIP_VAR*, int>& indices;
   int auxiliary;
   size_t operations = 0;
   size_t cachedterms = 0;
   size_t nextstopcheck = 64;
   std::unordered_map<SCIP_EXPR*, Polynomial> cache;

   void tick(size_t count = 1)
   {
      if( count > 200000 - operations )
         throw Refusal("polynomial work limit");
      operations += count;
      if( operations >= nextstopcheck )
      {
         nextstopcheck = operations + 64;
         if( SCIPisStopped(scip) )
            throw Refusal("solve stopped");
      }
   }

   Polynomial product(const Polynomial& left, const Polynomial& right)
   {
      Polynomial result;
      for( const auto& a : left )
         for( const auto& b : right )
         {
            tick();
            Mask mask = unite(a.first, b.first);
            if( degree(mask) > 4 || (contains(mask, auxiliary) && a.first != EMPTY && b.first != EMPTY) )
               throw Refusal("degree limit or nonlinear objective variable");
            accumulate(result, mask, multiply(a.second, b.second));
         }
      return result;
   }

public:
   Extractor(SCIP* scip_, const std::unordered_map<SCIP_VAR*, int>& indices_, int auxiliary_)
      : scip(scip_), indices(indices_), auxiliary(auxiliary_) {}

   Polynomial expression(SCIP_EXPR* expr, int depth = 0)
   {
      tick();
      if( depth > 128 )
         throw Refusal("expression depth limit");
      auto found = cache.find(expr);
      if( found != cache.end() )
      {
         tick(found->second.size()); /* returning a cached polynomial copies its terms */
         return found->second;
      }
      const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
      SCIP_EXPR** children = SCIPexprGetChildren(expr);
      int nchildren = SCIPexprGetNChildren(expr);
      Polynomial result;
      if( std::strcmp(name, "var") == 0 )
      {
         auto index = indices.find(SCIPgetVarExprVar(expr));
         if( index == indices.end() )
            throw Refusal("unmapped expression variable");
         accumulate(result, bit(index->second), 1);
      }
      else if( std::strcmp(name, "val") == 0 )
         accumulate(result, EMPTY, integer(SCIPgetValueExprValue(expr)));
      else if( std::strcmp(name, "sum") == 0 )
      {
         accumulate(result, EMPTY, integer(SCIPgetConstantExprSum(expr)));
         for( int i = 0; i < nchildren; ++i )
         {
            Integer coefficient = integer(SCIPgetCoefsExprSum(expr)[i]);
            Polynomial child = expression(children[i], depth + 1);
            for( const auto& term : child )
            {
               tick();
               accumulate(result, term.first, multiply(coefficient, term.second));
            }
         }
      }
      else if( std::strcmp(name, "prod") == 0 )
      {
         accumulate(result, EMPTY, integer(SCIPgetCoefExprProduct(expr)));
         for( int i = 0; i < nchildren; ++i )
         {
            Polynomial child = expression(children[i], depth + 1);
            result = product(result, child);
         }
      }
      else if( std::strcmp(name, "pow") == 0 )
      {
         Integer exponent = integer(SCIPgetExponentExprPow(expr));
         if( nchildren != 1 || exponent < 0 || exponent > 4 )
            throw Refusal("unsupported power");
         Polynomial child = expression(children[0], depth + 1);
         accumulate(result, EMPTY, 1);
         for( int i = 0; i < exponent; ++i )
            result = product(result, child);
      }
      else
         throw Refusal("unsupported expression operator");
      cachedterms += result.size();
      if( cachedterms > 100000 )
         throw Refusal("polynomial storage limit");
      cache.emplace(expr, result);
      return result;
   }
};

/** A conservative DAG scan rejects broad products before polynomial expansion.
 * A sum keeps its union for its parent's product, but its own monomials retain
 * their children's reach; powers >=2 and products may couple the whole union.
 */
struct Reach
{
   int first;
   int last;
};

class Preflight
{
   SCIP* scip;
   const std::unordered_map<SCIP_VAR*, int>& indices;
   int auxiliary;
   std::unordered_map<SCIP_EXPR*, Reach> cache;
   size_t visits = 0;

public:
   Preflight(SCIP* scip_, const std::unordered_map<SCIP_VAR*, int>& indices_, int auxiliary_)
      : scip(scip_), indices(indices_), auxiliary(auxiliary_) {}

   Reach visit(SCIP_EXPR* expr, int depth = 0)
   {
      if( depth > 128 || ++visits > 100000 || cache.size() >= 50000 )
         throw Refusal("expression scan limit");
      if( (visits & 63u) == 1 && SCIPisStopped(scip) )
         throw Refusal("solve stopped");
      auto found = cache.find(expr);
      if( found != cache.end() )
         return found->second;
      Reach reach = {128, -1};
      const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
      int nchildren = SCIPexprGetNChildren(expr);
      if( std::strcmp(name, "var") == 0 )
      {
         auto index = indices.find(SCIPgetVarExprVar(expr));
         if( index == indices.end() )
            throw Refusal("unmapped expression variable");
         if( index->second != auxiliary )
            reach = {index->second, index->second};
      }
      else if( std::strcmp(name, "val") == 0 )
         (void)integer(SCIPgetValueExprValue(expr));
      else if( std::strcmp(name, "sum") == 0 || std::strcmp(name, "prod") == 0
         || std::strcmp(name, "pow") == 0 )
      {
         for( int i = 0; i < nchildren; ++i )
         {
            Reach child = visit(SCIPexprGetChildren(expr)[i], depth + 1);
            reach.first = std::min(reach.first, child.first);
            reach.last = std::max(reach.last, child.last);
         }
         bool couples = std::strcmp(name, "prod") == 0;
         if( std::strcmp(name, "pow") == 0 )
         {
            Integer exponent = integer(SCIPgetExponentExprPow(expr));
            if( nchildren != 1 || exponent < 0 || exponent > 4 )
               throw Refusal("unsupported power");
            couples = exponent >= 2;
         }
         if( couples && reach.last - reach.first + 1 > 16 )
            throw Refusal("intermediate expression reach limit");
      }
      else
         throw Refusal("unsupported expression operator");
      cache.emplace(expr, reach);
      return reach;
   }
};

static SCIP_DECL_PRESOLCOPY(presolCopyBooleanlowreach)
{
   SCIP_CALL( SCIPincludePresolBooleanlowreach(scip) );
   auto* data = reinterpret_cast<PresolData*>(SCIPpresolGetData(SCIPfindPresol(scip, "booleanlowreach")));
   data->copied = TRUE;
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLFREE(presolFreeBooleanlowreach)
{
   auto* data = reinterpret_cast<PresolData*>(SCIPpresolGetData(presol));
   SCIPfreeBlockMemory(scip, &data);
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(presolExecLegacyBooleanlowreach)
{
   *result = SCIP_DIDNOTRUN;
   auto* data = reinterpret_cast<PresolData*>(SCIPpresolGetData(presol));
   if( !data->enabled )
      return SCIP_OKAY;
   /* No source construction, allocation, parameter changes, or random draws while disabled. */
   /* Bound optional optimization to the main instance. Parameter copying must not re-enable it in a copy. */
   if( data->copied || SCIPgetSubscipDepth(scip) > 0 || SCIPisReoptEnabled(scip)
      || !SCIPallowWeakDualReds(scip) )
      return SCIP_OKAY;
   *result = SCIP_DIDNOTFIND;
   if( SCIPgetNConss(scip) != 1 || SCIPgetNVars(scip) < 3 || SCIPgetNVars(scip) > 121
      || SCIPgetNVars(scip) != SCIPgetNOrigVars(scip) || SCIPgetNFixedVars(scip) != 0
      || SCIPgetNCliques(scip) != 0 || SCIPgetNActivePricers(scip) != 0
      || SCIPgetNActiveBenders(scip) != 0 || SCIPisStopped(scip) )
      return SCIP_OKAY;
   SCIP_CONS* cons = SCIPgetConss(scip)[0];
   if( std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)), "nonlinear") != 0
      || SCIPconsIsLocal(cons) || SCIPconsIsModifiable(cons) || SCIPconsIsDeleted(cons)
      || !SCIPconsIsActive(cons) || !SCIPconsIsEnabled(cons)
      || !SCIPconsIsChecked(cons) || !SCIPconsIsEnforced(cons) )
      return SCIP_OKAY;

   try
   {
      std::unordered_map<SCIP_VAR*, int> indices;
      std::vector<SCIP_VAR*> binaries;
      SCIP_VAR* auxiliary = nullptr;
      Integer objective = 0;
      SCIP_VAR** vars = SCIPgetVars(scip);
      /* SCIPcheckSol() does not inspect these native restriction stores.
       * This bounded source recognizer admits only a complete uncoupled box. */
      for( int i = 0; i < SCIPgetNOrigVars(scip); ++i )
         if( SCIPvarGetHolelistOriginal(SCIPgetOrigVars(scip)[i]) != nullptr )
            throw Refusal("original domain holes");
      for( int i = 0; i < SCIPgetNVars(scip); ++i )
      {
         SCIP_VAR* var = vars[i];
         if( SCIPvarGetNVlbs(var) != 0 || SCIPvarGetNVubs(var) != 0
            || SCIPvarGetNImpls(var, FALSE) != 0 || SCIPvarGetNImpls(var, TRUE) != 0
            || SCIPvarGetHolelistGlobal(var) != nullptr || SCIPvarGetHolelistLocal(var) != nullptr )
            throw Refusal("native variable restrictions");
         SCIP_Real coefficient = SCIPvarGetObj(var);
         if( coefficient != 0.0 )
         {
            if( auxiliary != nullptr || std::abs(coefficient) != 1.0
               || SCIPvarGetType(var) != SCIP_VARTYPE_CONTINUOUS )
               throw Refusal("objective variable scope");
            auxiliary = var;
            objective = Integer(coefficient); /* transformed objective is already minimized */
         }
         else
         {
            if( SCIPvarGetType(var) != SCIP_VARTYPE_BINARY || SCIPvarGetLbGlobal(var) != 0.0
               || SCIPvarGetUbGlobal(var) != 1.0 )
               throw Refusal("full independent binary domain required");
            indices[var] = int(binaries.size());
            binaries.push_back(var);
         }
      }
      if( auxiliary == nullptr || binaries.size() < 2 )
         throw Refusal("missing objective variable");
      const int auxindex = int(binaries.size());
      indices[auxiliary] = auxindex;
      /* The exact-optimum exception needs a bound for the original model and a witness that is
       * exactly feasible for it. Require the live row to be the transformed image of the sole
       * original row, with identical sides, the identical exact polynomial over identical Boolean
       * domains and an exact affine identity between the original and transformed objectives;
       * otherwise a rewritten live row or objective would certify a different model. The exact
       * identity relies on this presolver running in the first round before constraint-handler
       * presolving (priority 100000000, one round), where the transformed row is a plain copy of
       * the original; equivalent rewrites such as a negated row with swapped sides are refused. */
      if( SCIPgetNOrigConss(scip) != 1 )
         throw Refusal("original constraint count");
      SCIP_CONS* original = SCIPgetOrigConss(scip)[0];
      SCIP_CONS* mapped = nullptr;
      if( std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(original)), "nonlinear") != 0 )
         throw Refusal("original constraint handler");
      SCIP_CALL( SCIPgetTransformedCons(scip, original, &mapped) );
      if( mapped != cons || SCIPgetLhsNonlinear(original) != SCIPgetLhsNonlinear(cons)
         || SCIPgetRhsNonlinear(original) != SCIPgetRhsNonlinear(cons) )
         throw Refusal("original row identity");
      std::unordered_map<SCIP_VAR*, int> originalindices;
      SCIP_VAR* origcarrier = nullptr;
      for( int i = 0; i < SCIPgetNOrigVars(scip); ++i )
      {
         SCIP_VAR* origvar = SCIPgetOrigVars(scip)[i];
         SCIP_VAR* transvar = nullptr;
         SCIP_CALL( SCIPgetTransformedVar(scip, origvar, &transvar) );
         auto index = transvar == nullptr ? indices.end() : indices.find(transvar);
         if( index == indices.end() )
            throw Refusal("original variable mapping");
         if( index->second == auxindex )
         {
            if( SCIPvarGetType(origvar) != SCIP_VARTYPE_CONTINUOUS || SCIPvarGetObj(origvar) == 0.0 )
               throw Refusal("original objective variable");
            origcarrier = origvar;
         }
         else if( (SCIPvarGetType(origvar) != SCIP_VARTYPE_BINARY && SCIPvarGetType(origvar) != SCIP_VARTYPE_INTEGER)
            || SCIPvarGetLbOriginal(origvar) != 0.0 || SCIPvarGetUbOriginal(origvar) != 1.0
            || SCIPvarGetObj(origvar) != 0.0 )
            throw Refusal("original Boolean domain");
         originalindices[origvar] = index->second;
      }
      if( origcarrier == nullptr )
         throw Refusal("original objective variable");
      /* Original objective = sense * scale * (transformed + transformed offset) + original offset.
       * Exact sense * c_orig = scale * c_trans and a zero transformed offset make the transformed
       * carrier bound an exact image of the original objective; the shared guard transports the
       * original offset. Submission can dispatch callbacks, so this is checked again before
       * tightening, together with the carrier cost the dynamic program used and zero costs on
       * every other variable in both spaces. */
      const auto objectiveIdentity = [scip, auxiliary, origcarrier, objective]()
      {
         using scip_optimum::Rational;
         const SCIP_Real scale = SCIPgetTransObjscale(scip);
         const int sense = SCIPgetObjsense(scip) == SCIP_OBJSENSE_MAXIMIZE ? -1 : 1;
         /* Scan the current transformed variables: a callback may have added one. */
         bool carrierfound = false;
         for( int i = 0; i < SCIPgetNVars(scip); ++i )
         {
            SCIP_VAR* var = SCIPgetVars(scip)[i];
            if( var == auxiliary )
               carrierfound = SCIPvarGetObj(var) == SCIP_Real(objective);
            else if( SCIPvarGetObj(var) != 0.0 )
               return false;
         }
         if( !carrierfound )
            return false;
         for( int i = 0; i < SCIPgetNOrigVars(scip); ++i )
            if( SCIPgetOrigVars(scip)[i] != origcarrier && SCIPvarGetObj(SCIPgetOrigVars(scip)[i]) != 0.0 )
               return false;
         return std::isfinite(scale) && scale > 0.0 && SCIPgetTransObjoffset(scip) == 0.0
            && std::isfinite(SCIPvarGetObj(origcarrier))
            && Rational(sense) * Rational(SCIPvarGetObj(origcarrier))
               == Rational(scale) * Rational(SCIPvarGetObj(auxiliary));
      };
      if( !objectiveIdentity() )
         throw Refusal("original objective identity");
      SCIP_EXPR* expr = SCIPgetExprNonlinear(cons);
      Polynomial polynomial;
      {
         Preflight preflight(scip, indices, auxindex);
         (void)preflight.visit(expr);
         Extractor extractor(scip, indices, auxindex);
         polynomial = extractor.expression(expr);
      }
      {
         SCIP_EXPR* originalexpr = SCIPgetExprNonlinear(original);
         Preflight originalpreflight(scip, originalindices, auxindex);
         (void)originalpreflight.visit(originalexpr);
         Extractor originalextractor(scip, originalindices, auxindex);
         if( originalextractor.expression(originalexpr) != polynomial )
            throw Refusal("original/current polynomial identity");
      }
      auto auxterm = polynomial.find(bit(auxindex));
      if( auxterm == polynomial.end() || std::abs(auxterm->second) != 1 )
         throw Refusal("unit linear objective variable required");
      const Integer rowcoefficient = auxterm->second;
      polynomial.erase(auxterm);
      SCIP_Real lhs = SCIPgetLhsNonlinear(cons);
      SCIP_Real rhs = SCIPgetRhsNonlinear(cons);
      SCIP_Real side = objective * rowcoefficient < 0 ? rhs : lhs;
      if( lhs > rhs || SCIPisInfinity(scip, std::abs(side)) )
         throw Refusal("row orientation or side scope");
      for( auto& term : polynomial )
      {
         if( contains(term.first, auxindex) )
            throw Refusal("nonlinear objective variable");
         term.second = multiply(-objective * rowcoefficient, term.second);
      }
      accumulate(polynomial, EMPTY, multiply(objective * rowcoefficient, integer(side)));
      data->applicable = TRUE;
      ExactResult optimum = minimize(polynomial, int(binaries.size()), [scip]() { return SCIPisStopped(scip); });
      const SCIP_Real auxvalue = SCIP_Real(objective * optimum.value);
      if( auxvalue < SCIPvarGetLbGlobal(auxiliary) || auxvalue > SCIPvarGetUbGlobal(auxiliary)
         || auxvalue < SCIPvarGetLbOriginal(origcarrier) || auxvalue > SCIPvarGetUbOriginal(origcarrier) )
         throw Refusal("attainer violates objective variable bounds");
      if( SCIPisStopped(scip) )
         return SCIP_OKAY;

      SCIP_SOL* sol = nullptr;
      SCIP_CALL( SCIPcreateSol(scip, &sol, nullptr) );
      for( size_t i = 0; i < binaries.size(); ++i )
         SCIP_CALL( SCIPsetSolVal(scip, sol, binaries[i], optimum.assignment[i]) );
      SCIP_CALL( SCIPsetSolVal(scip, sol, auxiliary, auxvalue) );
      SCIP_Bool feasible = FALSE;
      SCIP_CALL( SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible) );
      if( feasible && !SCIPisStopped(scip) )
         SCIP_CALL( SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE) );
      if( !feasible || SCIPisStopped(scip)
         || !scip_booleanlevels::witnessObjectiveCompatible(scip, optimum.value, SCIPgetSolTransObj(scip, sol)) )
      {
         SCIP_CALL( SCIPfreeSol(scip, &sol) );
         return SCIP_OKAY;
      }
      if( !SCIPoptimumIncumbentsCompatible(scip, optimum.value) )
      {
         SCIP_CALL( SCIPfreeSol(scip, &sol) );
         return SCIP_OKAY;
      }
      SCIP_Bool stored = FALSE;
      SCIP_SOL* witness = sol;
      SCIP_CALL( SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored) );
      data->acted = stored;
      /* Submission dispatches solution events synchronously. A callback may
       * revoke dual-reduction permission after the entry check. */
      if( SCIPisStopped(scip) || !SCIPoptimumPublicationAllowed(scip, optimum.value, witness, stored)
         || !SCIPallowWeakDualReds(scip) || !objectiveIdentity() )
         return SCIP_OKAY;
      SCIP_Bool infeasible = FALSE;
      SCIP_Bool tightened = FALSE;
      if( objective > 0 )
         SCIP_CALL( SCIPtightenVarLb(scip, auxiliary, auxvalue, TRUE, &infeasible, &tightened) );
      else
         SCIP_CALL( SCIPtightenVarUb(scip, auxiliary, auxvalue, TRUE, &infeasible, &tightened) );
      if( infeasible )
      {
         SCIPerrorMessage("Boolean low-reach bound conflicts with its checked attainer\n");
         return SCIP_ERROR;
      }
      if( tightened )
      {
         ++*nchgbds;
         *result = SCIP_SUCCESS;
      }
      SCIPverbMessage(scip, SCIP_VERBLEVEL_NORMAL, nullptr,
         "booleanlowreach: exact objective %lld, %d binaries, %d gauges, width %d, bound tightened %u\n",
         static_cast<long long>(optimum.value), int(binaries.size()), optimum.gauges, optimum.width, tightened);
   }
   catch( const Refusal& )
   {
      /* Bounded recognition/optimization is optional; refusal leaves the model unchanged. */
   }
   catch( const std::bad_alloc& )
   {
      return SCIP_NOMEMORY;
   }
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLEXEC(presolExecBooleanlowreach)
{
   auto* data = reinterpret_cast<PresolData*>(SCIPpresolGetData(presol));
   if( !data->enabled || data->copied || SCIPgetSubscipDepth(scip) > 0 )
      { *result = SCIP_DIDNOTRUN; return SCIP_OKAY; }
   data->applicable = FALSE;
   data->acted = FALSE;
   auto began = std::chrono::steady_clock::now();
   SCIP_CALL( presolExecLegacyBooleanlowreach(scip, presol, nrounds, presoltiming,
      nnewfixedvars, nnewaggrvars, nnewchgvartypes, nnewchgbds, nnewholes,
      nnewdelconss, nnewaddconss, nnewupgdconss, nnewchgcoefs, nnewchgsides,
      nfixedvars, naggrvars, nchgvartypes, nchgbds, naddholes,
      ndelconss, naddconss, nupgdconss, nchgcoefs, nchgsides, result) );
   SCIP_Bool acted = data->acted || *result == SCIP_SUCCESS;
   double seconds = std::chrono::duration<double>(std::chrono::steady_clock::now()-began).count();
   SCIPinfoMessage(scip, nullptr, "[feature] name=booleanlowreach applicable=%d acted=%d seconds=%.6f\n",
      int(data->applicable), int(acted), seconds);
   return SCIP_OKAY;
}
/* This hook runs after the existing exact presolvers without changing their order.
 * Its data is owned by booleanlowreach; it has no separate free callback. */
static SCIP_DECL_PRESOLEXEC(presolExecBooleanLevels)
{
   *result = SCIP_DIDNOTRUN;
   auto* data = reinterpret_cast<PresolData*>(SCIPpresolGetData(presol));
   if( !data->enabled || !data->levels || data->copied || SCIPgetSubscipDepth(scip) > 0 )
      return SCIP_OKAY;
   auto began = std::chrono::steady_clock::now();
   SCIP_PRESOL* reflection = SCIPfindPresol(scip, "reflectionrescue");
   if( data->acted || (reflection != nullptr && SCIPpresolGetNChgBds(reflection) > 0) )
   {
      double seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - began).count();
      SCIPinfoMessage(scip, nullptr, "[feature] name=booleanlowreachlevels applicable=0 acted=0 seconds=%.6f\n", seconds);
      return SCIP_OKAY;
   }
   *result = SCIP_DIDNOTFIND;
   SCIP_Bool applicable = FALSE;
   SCIP_Bool acted = FALSE;
   int before = *nchgbds;
   SCIP_CALL( SCIPpresolveBooleanLevels(scip, &applicable, &acted, nchgbds, data->levelseconds,
      data->largelevelcap) );
   if( *nchgbds > before )
      *result = SCIP_SUCCESS;
   double seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - began).count();
   SCIPinfoMessage(scip, nullptr, "[feature] name=booleanlowreachlevels applicable=%d acted=%d seconds=%.6f\n",
      int(applicable), int(acted), seconds);
   return SCIP_OKAY;
}

}

SCIP_RETCODE SCIPincludePresolBooleanlowreach(SCIP* scip)
{
   PresolData* data = nullptr;
   SCIP_CALL( SCIPallocBlockMemory(scip, &data) );
   data->enabled = FALSE;
   data->copied = FALSE;
   data->levels = FALSE;
   data->largelevelcap = FALSE;
   data->levelseconds = 300.0;
   data->applicable = FALSE;
   data->acted = FALSE;
   SCIP_PRESOL* presol = nullptr;
   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, "booleanlowreach",
         "exact bounded-reach Boolean objective dynamic program", 100000000, 1, SCIP_PRESOLTIMING_FAST,
         presolExecBooleanlowreach, reinterpret_cast<SCIP_PRESOLDATA*>(data)) );
   SCIP_CALL( SCIPsetPresolCopy(scip, presol, presolCopyBooleanlowreach) );
   SCIP_CALL( SCIPsetPresolFree(scip, presol, presolFreeBooleanlowreach) );
   SCIP_PRESOL* levelpresol = nullptr;
   SCIP_CALL( SCIPincludePresolBasic(scip, &levelpresol, "booleanlowreachlevels",
      "private thin-level hook after the existing exact Boolean presolvers", 99999999, 1,
      SCIP_PRESOLTIMING_FAST, presolExecBooleanLevels, reinterpret_cast<SCIP_PRESOLDATA*>(data)) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/booleanlowreach/enabled",
         "enable exact bounded-reach Boolean objective dynamic programming", &data->enabled, FALSE,
         TRUE, nullptr, nullptr) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/booleanlowreach/levels",
      "enable the exact thin-level extension", &data->levels, FALSE, TRUE, nullptr, nullptr) );
   SCIP_CALL( SCIPaddRealParam(scip, "presolving/booleanlowreach/levelseconds",
      "cap optional level action time (zero measures detection only)", &data->levelseconds, FALSE, 300.0, 0.0, 300.0, nullptr, nullptr) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/booleanlowreach/largelevelcap",
      "raise the level storage cap from 1024 MiB to 2000 MiB", &data->largelevelcap, FALSE, FALSE,
      nullptr, nullptr) );
   return SCIP_OKAY;
}
