/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

/**@file presol_reflectionrescue.cpp
 * @brief exact original-model reflection-section rescue for wider Boolean windows
 */

#include "scip/presol_reflectionrescue.h"
#include "scip/reflectionrescue_internal.hpp"
#include "scip/optimum_publication.h"
#include "scip/scip.h"
#include "scip/cons_nonlinear.h"
#include "scip/event_dualgap.h"
#include "scip/event_allocationexact.h"
#include "scip/pub_cons.h"
#include "scip/pub_event.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"
#include "scip/pub_var.h"
#include "scip/event_packingfloors.h"
#include "scip/sepa_frustratedcycles.h"

#include <chrono>
#include <cmath>
#include <cstring>
#include <new>
#include <set>
#include <unordered_map>
#include <unordered_set>

namespace
{
using namespace scip_reflectionrescue;
struct Data { SCIP_Bool enabled; };
const Integer ARITHMETIC = Integer(1) << 50;

Integer exact(SCIP_Real value)
{
   if( !std::isfinite(value) || value != std::trunc(value) || std::abs(value) >= double(Integer(1) << 40) )
      throw Refusal("noninteger or large literal");
   return Integer(value);
}

Integer checkedadd(Integer left, Integer right)
{
   if( left <= -ARITHMETIC || left >= ARITHMETIC || right <= -ARITHMETIC || right >= ARITHMETIC
      || (right > 0 && left >= ARITHMETIC - right) || (right < 0 && left <= -ARITHMETIC - right) )
      throw Refusal("source arithmetic allowance");
   return left + right;
}

Integer checkedproduct(Integer left, Integer right)
{
   if( left <= -ARITHMETIC || left >= ARITHMETIC || right <= -ARITHMETIC || right >= ARITHMETIC
      || (right && std::abs(left) > (ARITHMETIC - 1) / std::abs(right)) )
      throw Refusal("source arithmetic allowance");
   return left * right;
}

void add(Polynomial& polynomial, Mask mask, Integer value)
{
   value = checkedadd(polynomial.count(mask) ? polynomial[mask] : 0, value);
   if( value ) polynomial[mask] = value;
   else polynomial.erase(mask);
   if( polynomial.size() > 20000 ) throw Refusal("source polynomial allowance");
}

/** Every operand is audited before simplification. In particular the carrier
 * is never treated as idempotent and unsupported domains survive zero scales. */
class Reader
{
   const std::unordered_map<SCIP_VAR*, int>& columns_;
   int carrier_;
   const std::function<bool()>& stop_;
   std::unordered_map<SCIP_EXPR*, Polynomial> cache_;
   std::unordered_set<SCIP_EXPR*> active_;
   size_t work_ = 0;
   size_t stored_ = 0;
   void charge(size_t amount = 1)
   {
      if( amount > 3000000 - work_ ) throw Refusal("source work allowance");
      size_t before = work_;
      work_ += amount;
      if( (before >> 8) != (work_ >> 8) && stop_() ) throw Refusal("source interrupted");
   }
   Polynomial product(const Polynomial& left, const Polynomial& right)
   {
      Polynomial result;
      for( const auto& a : left ) for( const auto& b : right )
      {
         charge();
         if( ((a.first & (Mask(1) << carrier_)) && b.first)
            || ((b.first & (Mask(1) << carrier_)) && a.first) )
            throw Refusal("nonlinear continuous carrier");
         Mask mask = a.first | b.first;
         if( countbits(mask) > 4 ) throw Refusal("polynomial degree allowance");
         add(result, mask, checkedproduct(a.second, b.second));
      }
      return result;
   }
public:
   Reader(const std::unordered_map<SCIP_VAR*, int>& columns, int carrier,
      const std::function<bool()>& stop) : columns_(columns), carrier_(carrier), stop_(stop) {}
   Polynomial read(SCIP_EXPR* expression, unsigned depth = 0)
   {
      charge();
      if( depth > 128 || stop_() ) throw Refusal("source depth or stop");
      auto found = cache_.find(expression);
      if( found != cache_.end() ) { charge(found->second.size()); return found->second; }
      if( !active_.insert(expression).second ) throw Refusal("cyclic expression");
      int arity = SCIPexprGetNChildren(expression);
      if( arity < 0 || arity > 20000 ) throw Refusal("source fanout allowance");
      SCIP_EXPR** children = SCIPexprGetChildren(expression);
      const char* kind = SCIPexprhdlrGetName(SCIPexprGetHdlr(expression));
      Polynomial result;
      if( std::strcmp(kind, "var") == 0 )
      {
         auto column = columns_.find(SCIPgetVarExprVar(expression));
         if( arity || column == columns_.end() ) throw Refusal("foreign source variable");
         add(result, Mask(1) << column->second, 1);
      }
      else if( std::strcmp(kind, "val") == 0 )
      {
         if( arity ) throw Refusal("malformed constant");
         add(result, 0, exact(SCIPgetValueExprValue(expression)));
      }
      else if( std::strcmp(kind, "sum") == 0 )
      {
         add(result, 0, exact(SCIPgetConstantExprSum(expression)));
         for( int i = 0; i < arity; ++i )
         {
            Integer coefficient = exact(SCIPgetCoefsExprSum(expression)[i]);
            Polynomial child = read(children[i], depth + 1);
            for( const auto& term : child ) { charge(); add(result, term.first, checkedproduct(coefficient, term.second)); }
         }
      }
      else if( std::strcmp(kind, "prod") == 0 )
      {
         add(result, 0, exact(SCIPgetCoefExprProduct(expression)));
         for( int i = 0; i < arity; ++i )
         {
            Polynomial child = read(children[i], depth + 1);
            result = product(result, child);
         }
      }
      else if( std::strcmp(kind, "pow") == 0 )
      {
         Integer exponent = exact(SCIPgetExponentExprPow(expression));
         if( arity != 1 || exponent < 0 || exponent > 4 ) throw Refusal("unsupported source power");
         Polynomial child = read(children[0], depth + 1);
         add(result, 0, 1);
         for( Integer i = 0; i < exponent; ++i ) result = product(result, child);
      }
      else throw Refusal("unsupported source operation");
      active_.erase(expression);
      if( result.size() > 400000 - stored_ ) throw Refusal("source cache allowance");
      stored_ += result.size();
      cache_.emplace(expression, result);
      return result;
   }
};

bool row(SCIP_CONS* cons, bool current)
{
   return cons && std::strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)), "nonlinear") == 0
      && !SCIPconsIsLocal(cons) && !SCIPconsIsModifiable(cons) && !SCIPconsIsDynamic(cons)
      && !SCIPconsIsRemovable(cons) && !SCIPconsIsDeleted(cons)
      && SCIPconsIsChecked(cons) && SCIPconsIsEnforced(cons)
      && (!current || (SCIPconsIsActive(cons) && SCIPconsIsEnabled(cons)));
}

bool known(const char* name, const char* const* names)
{
   for( ; *names; ++names ) if( std::strcmp(name, *names) == 0 ) return true;
   return false;
}

/** Closed standard-plugin interface. Rowless custom feasibility handlers and
 * custom event callbacks are outside this original-model proof owner. */
void plugins(SCIP* scip)
{
   if( SCIPgetNConshdlrs(scip) > 128 || SCIPgetNEventhdlrs(scip) > 128 )
      throw Refusal("plugin inventory allowance");
   const char* rowless[] = {"integral", "exactsol", "fixedvar", "benders", "benderslp", "countsols", "components", nullptr};
   const char* events[] = {"nlpEventHdlr", "nonlinear_boundchange", "nonlinear_newsolution", "linear", "exactlinear",
      "and", "bounddisjunction", "cardinality", "cumulative", "indicatorbound", "indicatorlinconsbound",
      "indicatorrestart", "knapsack", "linking", "logicor", "or", "setppc", "SOS1", "SOS2", "varbound", "xor",
      "eventhdlr_distribution", "estim", "softtimelimit", "solvingphase", "eventhdlrshiftandpropagate", "Nlpdiving",
      "eventhdlr_distributiondiving", "subnlp", "genvbounds", "vbounds", "pseudoobj", "event_shadowtree",
      "symmetry_orbitopal_eventhdlr", "symmetry_orbital", "intobj", "ConflictStore",
      /* Fractional only publishes a node bound. */
      "fractional-root",
      /* Mixfix changes the transformed model during initialization, before
       * capture audits its rows and domains. */
      "mixfix",
      /* Neighborhood tours is inert during this presolve proof: its only
       * subscription is NODEBRANCHED, emitted in SOLVING. Its restart guard
       * starts only on publication there and is restored in EXITSOL. Its gate
       * also needs private continuous regions and degree rows, absent from
       * this single-row binary/free-carrier reflection source. */
      "neighborhoodtours",
      /* This root-bound audit subscribes in INITSOL, after this presolve proof.
       * It checks later incumbents but cannot add a row, bound, or solution. */
      "exclusiveregions",
      /* Nuclear subscribes after installing its cap and audits later solutions. */
      "nuclear-audit",
      /* Facility Lagrangian subscribes in INITSOL and audits later incumbents. */
      "facilitylagrangian",
      /* These audits subscribe after installing a checked floor row. They read
       * stored solutions and can request a solve stop on an audit failure. */
      "location-allocation", "partitionpatterns",
      /* Onehotfloorcheck only audits incumbents and never changes a domain. */
      "onehotfloorcheck", nullptr};
   /* Both features capture their class from the original model in INIT,
    * before this presolve, and install their hooks only on success. The
    * built-in handler is inert only when it holds no capture: its switch was
    * off at transformation or its capture refused this model. A retained
    * capture refuses even with the switch off now, since the switch can be
    * turned back on during the solve. Another handler under its name is
    * custom. */
   const struct { SCIP_Bool (*builtin)(SCIP_EVENTHDLR*); SCIP_Bool (*active)(SCIP*); } domain_events[] = {
      {SCIPpackingfloorsIsBuiltin, SCIPpackingfloorsCaptured},
      {SCIPfrustratedcyclesIsBuiltin, SCIPfrustratedcyclesCaptured}};
   for( int i = 0; i < SCIPgetNConshdlrs(scip); ++i )
   {
      SCIP_CONSHDLR* handler = SCIPgetConshdlrs(scip)[i];
      if( !SCIPconshdlrNeedsCons(handler) && !known(SCIPconshdlrGetName(handler), rowless) )
         throw Refusal("custom rowless constraint handler");
   }
   for( int i = 0; i < SCIPgetNEventhdlrs(scip); ++i )
   {
      SCIP_EVENTHDLR* eventhdlr = SCIPgetEventhdlrs(scip)[i];
      const char* name = SCIPeventhdlrGetName(eventhdlr);
      if( known(name, events) ) continue;
      /* SCIPdualGapCaptured reports whether the capture, run in EVENTINIT
       * before this presolve, registered its hooks. A retained capture
       * refuses even with the switch off now, since the switch can be turned
       * back on during the solve. Another handler under the name dualgap is
       * custom. */
      bool inactive = SCIPdualGapIsBuiltin(eventhdlr) && !SCIPdualGapCaptured(scip);
      /* The allocation search catches no event and acts only at the root.
       * SCIPallocationExactCaptures is false when its capture refuses this
       * original model, whatever the switch says, as it refuses every
       * reflection source: its class needs link rows, and this source has one
       * row. Another handler under the name allocationexact is custom. */
      if( SCIPallocationExactIsBuiltin(eventhdlr) && !SCIPallocationExactCaptures(scip) ) inactive = true;
      for( const auto& handler : domain_events )
      {
         if( handler.builtin(eventhdlr) && !handler.active(scip) ) inactive = true;
      }
      /* Later domain changes and admission callbacks are not part of the
       * closed source model. A registered but disabled handler has no effect. */
      if( !inactive ) throw Refusal("custom or active domain-changing event handler");
   }
   SCIP_Bool counting = FALSE;
   if( SCIPgetBoolParam(scip, "constraints/countsols/active", &counting) == SCIP_OKAY && counting )
      throw Refusal("active solution counting");
}

struct Source
{
   std::vector<SCIP_VAR*> original;
   std::vector<SCIP_VAR*> current;
   SCIP_VAR* carrier;
   SCIP_VAR* livecarrier;
   SCIP_CONS* constraint;
   SCIP_CONS* liveconstraint;
   Polynomial polynomial;
   Integer direction;
   SCIP_Real lhs;
   SCIP_Real rhs;
   SCIP_Real lower;
   SCIP_Real upper;
   bool operator==(const Source& other) const
   {
      return original == other.original && current == other.current && carrier == other.carrier
         && livecarrier == other.livecarrier && constraint == other.constraint && liveconstraint == other.liveconstraint
         && polynomial == other.polynomial && direction == other.direction && lhs == other.lhs && rhs == other.rhs
         && lower == other.lower && upper == other.upper;
   }
};

Source capture(SCIP* scip, const std::function<bool()>& stop)
{
   if( SCIPgetNOrigVars(scip) < 26 || SCIPgetNOrigVars(scip) > 37 || SCIPgetNOrigConss(scip) != 1
      || SCIPgetNVars(scip) != SCIPgetNOrigVars(scip) || SCIPgetNConss(scip) != 1 || SCIPgetNFixedVars(scip)
      || SCIPgetNCliques(scip) || SCIPgetNActivePricers(scip) || SCIPgetNActiveBenders(scip)
      || SCIPisReoptEnabled(scip) || stop() ) throw Refusal("native source scope");
   if( SCIPgetSubscipDepth(scip) > 0 || SCIPgetDepth(scip) > 0 || !SCIPallowWeakDualReds(scip) )
      throw Refusal("native depth or reduction permission");
   plugins(scip);
   Source source;
   source.carrier = source.livecarrier = nullptr;
   source.constraint = SCIPgetOrigConss(scip)[0];
   if( SCIPgetTransformedCons(scip, source.constraint, &source.liveconstraint) != SCIP_OKAY
      || source.liveconstraint != SCIPgetConss(scip)[0] || !row(source.constraint, false)
      || !row(source.liveconstraint, true) ) throw Refusal("original/current row authority");
   for( int i = 0; i < SCIPgetNConshdlrs(scip); ++i )
   {
      SCIP_CONSHDLR* handler = SCIPgetConshdlrs(scip)[i];
      int expected = handler == SCIPconsGetHdlr(source.liveconstraint) ? 1 : 0;
      if( SCIPconshdlrGetNConss(handler) != expected || SCIPconshdlrGetNCheckConss(handler) != expected
         || (expected && (SCIPconshdlrGetConss(handler)[0] != source.liveconstraint
            || SCIPconshdlrGetCheckConss(handler)[0] != source.liveconstraint)) )
         throw Refusal("unmapped native constraint owner");
   }
   std::unordered_map<SCIP_VAR*, int> original, current;
   std::set<SCIP_VAR*> owners;
   for( int i = 0; i < SCIPgetNOrigVars(scip); ++i )
   {
      SCIP_VAR* var = SCIPgetOrigVars(scip)[i];
      SCIP_VAR* live = nullptr;
      if( SCIPgetTransformedVar(scip, var, &live) != SCIP_OKAY || !live || !SCIPvarIsActive(live)
         || !owners.insert(live).second || SCIPvarGetStatus(live) != SCIP_VARSTATUS_LOOSE
         || SCIPvarGetHolelistOriginal(var) || SCIPvarGetHolelistGlobal(live) || SCIPvarGetHolelistLocal(live)
         || SCIPvarGetNVlbs(live) || SCIPvarGetNVubs(live)
         || SCIPvarGetNImpls(live, FALSE) || SCIPvarGetNImpls(live, TRUE) )
         throw Refusal("native variable ownership or restrictions");
      SCIP_Real cost = SCIPvarGetObj(var);
      if( cost )
      {
         if( source.carrier || std::abs(cost) != 1 || SCIPvarGetType(var) != SCIP_VARTYPE_CONTINUOUS
            || SCIPvarGetType(live) != SCIP_VARTYPE_CONTINUOUS
            || !SCIPisInfinity(scip, -SCIPvarGetLbOriginal(var)) || !SCIPisInfinity(scip, SCIPvarGetUbOriginal(var)) )
            throw Refusal("free unit objective carrier required");
         source.carrier = var;
         source.livecarrier = live;
         source.direction = Integer(cost) * Integer(SCIPgetObjsense(scip));
         if( SCIPvarGetObj(live) != source.direction ) throw Refusal("changed objective coefficient");
      }
      else
      {
         if( (SCIPvarGetType(var) != SCIP_VARTYPE_BINARY && SCIPvarGetType(var) != SCIP_VARTYPE_INTEGER)
            || SCIPvarGetType(live) != SCIP_VARTYPE_BINARY || SCIPvarGetObj(live) != 0
            || SCIPvarGetLbOriginal(var) != 0 || SCIPvarGetUbOriginal(var) != 1
            || SCIPvarGetLbGlobal(live) != 0 || SCIPvarGetUbGlobal(live) != 1 )
            throw Refusal("full binary source domains required");
         int column = int(source.original.size());
         original[var] = current[live] = column;
         source.original.push_back(var);
         source.current.push_back(live);
      }
   }
   if( !source.carrier || source.original.size() < 25 || source.original.size() > 36 ) throw Refusal("binary source dimensions");
   const int n = int(source.original.size());
   original[source.carrier] = current[source.livecarrier] = n;
   Reader originalreader(original, n, stop), currentreader(current, n, stop);
   Polynomial body = originalreader.read(SCIPgetExprNonlinear(source.constraint));
   if( body != currentreader.read(SCIPgetExprNonlinear(source.liveconstraint)) ) throw Refusal("changed current polynomial");
   source.lhs = SCIPgetLhsNonlinear(source.constraint);
   source.rhs = SCIPgetRhsNonlinear(source.constraint);
   if( source.lhs != SCIPgetLhsNonlinear(source.liveconstraint) || source.rhs != SCIPgetRhsNonlinear(source.liveconstraint)
      || std::isnan(source.lhs) || std::isnan(source.rhs) || source.lhs > source.rhs ) throw Refusal("changed source sides");
   auto carrier = body.find(Mask(1) << n);
   if( carrier == body.end() || std::abs(carrier->second) != 1 ) throw Refusal("unit carrier row coefficient");
   Integer rowcoefficient = carrier->second;
   body.erase(carrier);
   SCIP_Real side = source.direction * rowcoefficient > 0 ? source.lhs : source.rhs;
   if( SCIPisInfinity(scip, std::abs(side)) ) throw Refusal("unbounded objective row side");
   for( const auto& term : body )
   {
      if( term.first & (Mask(1) << n) ) throw Refusal("nonlinear carrier source");
      add(source.polynomial, term.first, checkedproduct(-source.direction * rowcoefficient, term.second));
   }
   add(source.polynomial, 0, checkedproduct(source.direction * rowcoefficient, exact(side)));
   source.lower = SCIPvarGetLbGlobal(source.livecarrier);
   source.upper = SCIPvarGetUbGlobal(source.livecarrier);
   return source;
}

/** Own a pending point across SCIP error returns and C++ allocation refusals.
 * Successful submission transfers this owner to SCIP and clears the pointer. */
struct SolutionGuard
{
   SCIP* scip;
   SCIP_SOL*& solution;
   ~SolutionGuard()
   {
      if( solution ) SCIP_CALL_ABORT( SCIPfreeSol(scip, &solution) );
   }
};

static SCIP_DECL_PRESOLFREE(freePresol)
{
   auto* data = reinterpret_cast<Data*>(SCIPpresolGetData(presol));
   SCIPfreeBlockMemory(scip, &data);
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLCOPY(copyPresol)
{
   SCIP_CALL( SCIPincludePresolReflectionrescue(scip) );
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(executePresol)
{
   *result = SCIP_DIDNOTRUN;
   if( !reinterpret_cast<Data*>(SCIPpresolGetData(presol))->enabled ) return SCIP_OKAY;
   *result = SCIP_DIDNOTFIND;
   const auto began = std::chrono::steady_clock::now();
   std::function<bool()> stop = [scip, began]()
   {
      return SCIPisStopped(scip) || std::chrono::steady_clock::now() - began > std::chrono::seconds(8);
   };
   try
   {
      Source source = capture(scip, stop);
      unsigned originalreach = 1;
      for( const auto& term : source.polynomial )
         if( term.first ) originalreach = std::max(originalreach, unsigned(lastbit(term.first) - firstbit(term.first) + 1));
      if( originalreach <= 16 ) throw Refusal("ordinary small-window source");
      Result optimum = minimize(source.polynomial, int(source.original.size()), stop);
      SCIP_Real value = SCIP_Real(source.direction * optimum.value);
      if( SCIPisInfinity(scip, std::abs(value)) || value < source.lower || value > source.upper )
         throw Refusal("carrier attainer outside current box");
      if( !(capture(scip, stop) == source) ) throw Refusal("source changed during reflection proof");
      SCIP_SOL* solution = nullptr;
      SCIP_CALL( SCIPcreateSol(scip, &solution, nullptr) );
      SolutionGuard guard{scip, solution};
      for( size_t i = 0; i < source.current.size(); ++i ) SCIP_CALL( SCIPsetSolVal(scip, solution, source.current[i], optimum.point[i]) );
      SCIP_CALL( SCIPsetSolVal(scip, solution, source.livecarrier, value) );
      SCIP_Bool feasible = FALSE;
      SCIP_CALL( SCIPcheckSol(scip, solution, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible) );
      if( feasible ) SCIP_CALL( SCIPcheckSolOrig(scip, solution, &feasible, FALSE, TRUE) );
      if( !feasible || stop() || !SCIPoptimumIncumbentsCompatible(scip, optimum.value) ) return SCIP_OKAY;
      if( !(capture(scip, stop) == source) ) throw Refusal("source changed in point validation");
      SCIP_Bool stored = FALSE;
      SCIP_SOL* witness = solution;
      SCIP_CALL( SCIPtrySolFree(scip, &solution, FALSE, TRUE, TRUE, TRUE, TRUE, &stored) );
      if( !(capture(scip, stop) == source) ) throw Refusal("source changed in point submission");
      if( stop() || !SCIPoptimumPublicationAllowed(scip, optimum.value, witness, stored) ) return SCIP_OKAY;
      SCIP_Bool infeasible = FALSE, tightened = FALSE;
      if( source.direction > 0 ) SCIP_CALL( SCIPtightenVarLb(scip, source.livecarrier, value, TRUE, &infeasible, &tightened) );
      else SCIP_CALL( SCIPtightenVarUb(scip, source.livecarrier, value, TRUE, &infeasible, &tightened) );
      if( infeasible ) return SCIP_ERROR;
      if( tightened ) { ++*nchgbds; *result = SCIP_SUCCESS; }
      SCIPverbMessage(scip, SCIP_VERBLEVEL_NORMAL, nullptr,
         "reflectionrescue: exact carrier %.17g, %d binaries, %d pivots, reach %u, DP payload %llu bytes\n",
         value, int(source.original.size()), int(optimum.pivots.size()), optimum.reach,
         static_cast<unsigned long long>(optimum.memory));
   }
   catch( const Refusal& refusal )
   {
      SCIPverbMessage(scip, SCIP_VERBLEVEL_FULL, nullptr, "reflectionrescue: refused %s\n", refusal.what());
   }
   catch( const std::bad_alloc& ) { return SCIP_NOMEMORY; }
   return SCIP_OKAY;
}
}

SCIP_RETCODE SCIPincludePresolReflectionrescue(SCIP* scip)
{
   Data* data = nullptr;
   SCIP_CALL( SCIPallocBlockMemory(scip, &data) );
   data->enabled = FALSE;
   SCIP_PRESOL* presol = nullptr;
   SCIP_RETCODE retcode = SCIPincludePresolBasic(scip, &presol, "reflectionrescue",
      "exact bounded reflection section and wider Boolean window optimization", 100000000, 1, SCIP_PRESOLTIMING_FAST,
      executePresol, reinterpret_cast<SCIP_PRESOLDATA*>(data));
   if( retcode != SCIP_OKAY )
   {
      SCIPfreeBlockMemory(scip, &data);
      return retcode;
   }
   SCIP_CALL( SCIPsetPresolFree(scip, presol, freePresol) );
   SCIP_CALL( SCIPsetPresolCopy(scip, presol, copyPresol) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/reflectionrescue/enabled",
      "enable exact original-model reflection rescue", &data->enabled, FALSE, TRUE, nullptr, nullptr) );
   return SCIP_OKAY;
}
