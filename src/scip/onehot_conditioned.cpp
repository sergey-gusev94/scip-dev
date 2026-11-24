/* Copyright (c) 2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */
#include "scip/conditioned_assignment.hpp"
#include "scip/scip.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "scip/expr_sum.h"
#include "scip/expr_product.h"
#include "scip/pub_expr.h"
#include "scip/pub_event.h"
#include "scip/solution_adoption.h"
#include "scip/optimum_publication.h"
#include "scip/paid_bound_publication.h"
#include "scip/presol_onehotfloor.h"
#include "scip/fp_environment.hpp"
#include "scip/struct_scip.h"
#include <cmath>
#include <chrono>
#include <unordered_map>

namespace ca = conditioned_assignment;
namespace
{
using Clock = std::chrono::steady_clock;
/* State of the published bound. The exact path route publishes in presolve and
 * ends the solve. The grid route computes a paid bound in presolve and installs
 * it at the first root focus, with the shared adoption check and no restarts. */
struct Audit
{
   std::optional<double> bound;          // published bound, original units
   std::optional<double> transformed;    // installed grid bound, transformed units
   unsigned below = 0;
   int filterpos = -1;
   std::optional<double> pending;        // paid grid bound awaiting the root
   double feastol = 0;                   // feasibility tolerance the grid bound paid for
   SCIP_Bool relmaxabs = FALSE;          // the grid bound also paid for checkrelmaxabs
   double infinity = 0;                  // numerics/infinity the grid bound paid for
   int focuspos = -1;
   bool adoption = false;
};
static SCIP_Bool adoptGrid(SCIP* scip, SCIP_SOL* sol, void* data)
{
   auto* audit = static_cast<Audit*>(data);
   // A smaller infinity clips row activities the premise guard did not budget.
   if( SCIPinfinity(scip) < audit->infinity ) return FALSE;
   return SCIPadoptionAcceptedByOriginal(scip,sol,audit->feastol,audit->relmaxabs);
}
static SCIP_RETCODE auditSolution(SCIP* scip, Audit* audit, SCIP_SOL* solution)
{
   if( !audit->bound || !solution ) return SCIP_OKAY;
   if( SCIPgetSolOrigObj(scip,solution) >= *audit->bound
      && (!audit->transformed || SCIPgetSolTransObj(scip,solution) >= *audit->transformed) )
      return SCIP_OKAY;
   ++audit->below;
   SCIP_Bool feasible = FALSE;
   SCIPmarkBoundAuditFailed(scip);
   (void)SCIPcheckSolOrig(scip,solution,&feasible,FALSE,TRUE);
   SCIPinfoMessage(scip,nullptr,"[onehotfloor] below_bound_incumbents=%u original_ok=%d completion_credit=0\n",
      audit->below,int(feasible));
   return SCIP_OKAY;
}
/* Install the paid grid bound at the root of the presolved search. The bound covers
 * the points that pass SCIP's checks of the original model, so every stored solution,
 * earlier ones included, must pass them while it is in use. */
static SCIP_RETCODE installGrid(SCIP* scip, SCIP_EVENTHDLR* handler, Audit* audit)
{
   SCIP_CALL( SCIPdropEvent(scip,SCIP_EVENTTYPE_NODEFOCUSED,handler,nullptr,audit->focuspos) );
   audit->focuspos = -1;
   const double lower = *audit->pending;
   audit->pending.reset();
   const SCIP_Real started = SCIPgetSolvingTime(scip);
   double internal = -SCIPinfinity(scip);
   const scip_paidbound::Rational original(lower);
   auto refusal = [&]() -> const char*
   {
      if( SCIPgetStage(scip) != SCIP_STAGE_SOLVING || SCIPgetDepth(scip) != 0 || SCIPisStopped(scip) )
         return "not at the root";
      // The bound is reported through SCIP's round-to-nearest objective map, which
      // only the identity map leaves exact.
      if( SCIPgetTransObjscale(scip) != 1 || SCIPgetTransObjoffset(scip) != 0
         || SCIPgetOrigObjscale(scip) != 1 || SCIPgetOrigObjoffset(scip) != 0 )
         return "nonidentity objective transport";
      if( !SCIPpaidBoundTransport(scip,original,&internal) )
         return "objective transport";
      if( internal != lower )
         return "nonidentity objective transport";
      if( !SCIPisGT(scip,internal,std::max(SCIPgetLocalLowerbound(scip),SCIPgetPseudoObjval(scip))) )
         return "no improvement";
      if( !SCIPadoptionPremisesHold(scip,audit->feastol,audit->relmaxabs) || SCIPinfinity(scip) < audit->infinity )
         return "changed tolerances";
      for( int i = 0; i < SCIPgetNSols(scip); ++i )
         if( !adoptGrid(scip,SCIPgetSols(scip)[i],audit) )
            return "stored solution fails original checks";
      if( !SCIPpaidBoundIncumbentsCompatible(scip,internal,original) )
         return "stored solution below bound";
      if( !SCIPaddAdoptionCheck(scip,adoptGrid,audit) )
         return "adoption check";
      return nullptr;
   };
   const char* reason = refusal();
   const bool installed = reason == nullptr;
   if( installed )
   {
      audit->adoption = true;
      scip->onehotgridboundactive = TRUE;
      audit->bound = lower;
      audit->transformed = internal;
      if( audit->filterpos < 0 )
         SCIP_CALL( SCIPcatchEvent(scip,SCIP_EVENTTYPE_SOLFOUND,handler,nullptr,&audit->filterpos) );
      SCIP_CALL( SCIPupdateNodeLowerbound(scip,SCIPgetCurrentNode(scip),internal) );
   }
   SCIPinfoMessage(scip,nullptr,"[onehotfloor] grid_bound=%.17g transformed=%.17g installed=%d reason=%s\n",
      lower,internal,int(installed),installed ? "installed" : reason);
   SCIPinfoMessage(scip,nullptr,"[feature] name=onehotfloor applicable=1 acted=%d seconds=%.9f\n",
      int(installed),std::max(0.0,SCIPgetSolvingTime(scip)-started));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXEC(auditIncumbent)
{
   auto* audit = reinterpret_cast<Audit*>(SCIPeventhdlrGetData(eventhdlr));
   if( SCIPeventGetType(event) & SCIP_EVENTTYPE_NODEFOCUSED )
      return audit->pending ? installGrid(scip,eventhdlr,audit) : SCIP_OKAY;
   return auditSolution(scip,audit,SCIPeventGetSol(event));
}
/* Restarts are blocked while the grid bound is active, so this runs when the tree
 * is freed at the end of the solve. */
static SCIP_DECL_EVENTEXITSOL(exitsolAudit)
{
   scip->onehotgridboundactive = FALSE;
   reinterpret_cast<Audit*>(SCIPeventhdlrGetData(eventhdlr))->transformed.reset();
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(exitAudit)
{
   auto* audit = reinterpret_cast<Audit*>(SCIPeventhdlrGetData(eventhdlr));
   if( audit->filterpos >= 0 )
      SCIP_CALL( SCIPdropEvent(scip,SCIP_EVENTTYPE_SOLFOUND,eventhdlr,nullptr,audit->filterpos) );
   if( audit->focuspos >= 0 )
      SCIP_CALL( SCIPdropEvent(scip,SCIP_EVENTTYPE_NODEFOCUSED,eventhdlr,nullptr,audit->focuspos) );
   // Reductions derived under the bound can outlive the tree; keep the check
   // until the transformed problem is freed.
   if( audit->adoption )
      SCIPremoveAdoptionCheck(scip,adoptGrid,audit);
   *audit = Audit{};
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTFREE(freeAudit)
{
   delete reinterpret_cast<Audit*>(SCIPeventhdlrGetData(eventhdlr));
   SCIPeventhdlrSetData(eventhdlr,nullptr);
   return SCIP_OKAY;
}
/* A transformed solution setter cannot assign a fixed variable another value,
 * even temporarily. Check the live representative before constructing a point;
 * unsupported multi-aggregations refuse publication. */
static SCIP_RETCODE liveWitnessValue(SCIP* scip, SCIP_VAR* var, double value, bool& supported)
{
   double scalar = 1, constant = 0;
   SCIP_CALL( SCIPgetProbvarSum(scip,&var,&scalar,&constant) );
   if( scalar == 0 ) supported = value == constant;
   else if( SCIPvarGetStatus(var) != SCIP_VARSTATUS_LOOSE && SCIPvarGetStatus(var) != SCIP_VARSTATUS_COLUMN )
      supported = false;
   else
   {
      double mapped = (value-constant)/scalar;
      supported = std::isfinite(mapped) && mapped >= SCIPvarGetLbGlobal(var) && mapped <= SCIPvarGetUbGlobal(var);
   }
   return SCIP_OKAY;
}

struct Polynomial
{
   std::map<std::vector<int>,ca::Integer> terms;
   ca::Integer absolute = 0;
   uint64_t operations = 0;
};
struct Capture
{
   SCIP* scip;
   std::unordered_map<SCIP_VAR*,int> index;
   ca::Budget& work;
   uint64_t visits = 0;
   int carrierindex = -1;
   int carrieroccurrences = 0;
   static ca::Integer integer(SCIP_Real x)
   {
      if( !std::isfinite(x) || std::abs(x) > 9007199254740992.0 || std::trunc(x) != x )
         throw ca::Refusal("noninteger source datum");
      return ca::Integer(x);
   }
   void check(const ca::Integer& x)
   {
      ca::Integer a = x < 0 ? -x : x;
      if( a != 0 && boost::multiprecision::msb(a) >= 512 ) throw ca::Refusal("source integer bits");
   }
   Polynomial expression(SCIP_EXPR* expr, int depth = 0)
   {
      if( ++visits > 8000000 || depth > 256 ) throw ca::Refusal("source visits/depth");
      if( (visits & 1023) == 0 ) work.spend();
      Polynomial p;
      if( SCIPisExprValue(scip,expr) )
      {
         auto a = integer(SCIPgetValueExprValue(expr));
         p.terms[{}] = a; p.absolute = boost::multiprecision::abs(a); return p;
      }
      if( SCIPisExprVar(scip,expr) )
      {
         auto found = index.find(SCIPgetVarExprVar(expr));
         if( found == index.end() ) throw ca::Refusal("foreign source variable");
         if( found->second == carrierindex ) ++carrieroccurrences;
         p.terms[{found->second}] = 1; p.absolute = 1; return p;
      }
      int count = SCIPexprGetNChildren(expr); auto children = SCIPexprGetChildren(expr);
      if( SCIPisExprSum(scip,expr) )
      {
         auto constant = integer(SCIPgetConstantExprSum(expr));
         p.terms[{}] = constant; p.absolute = boost::multiprecision::abs(constant);
         for( int i = 0; i < count; ++i )
         {
            auto a = integer(SCIPgetCoefsExprSum(expr)[i]);
            auto child = expression(children[i],depth+1);
            for( const auto& entry : child.terms )
            {
               work.spend(); p.terms[entry.first] += a*entry.second; check(p.terms[entry.first]);
            }
            p.absolute += boost::multiprecision::abs(a)*child.absolute;
            p.operations += child.operations+2;
         }
      }
      else if( SCIPisExprProduct(scip,expr) )
      {
         auto a = integer(SCIPgetCoefExprProduct(expr)); p.terms[{}] = a;
         p.absolute = boost::multiprecision::abs(a);
         for( int i = 0; i < count; ++i )
         {
            auto child = expression(children[i],depth+1);
            std::map<std::vector<int>,ca::Integer> terms;
            for( const auto& x : p.terms ) for( const auto& y : child.terms )
            {
               work.spend(); auto key = x.first; key.insert(key.end(),y.first.begin(),y.first.end());
               if( key.size() > 2 ) throw ca::Refusal("source degree");
               std::sort(key.begin(),key.end());
               if( key.size() == 2 && key[0] == key[1] ) throw ca::Refusal("source square");
               terms[key] += x.second*y.second; check(terms[key]);
            }
            p.terms = std::move(terms); p.absolute *= child.absolute;
            p.operations += child.operations+1;
         }
      }
      else throw ca::Refusal("source expression kind");
      check(p.absolute);
      if( p.terms.size() > 1000000 ) throw ca::Refusal("source terms");
      return p;
   }
};
bool unitCarrierPath(SCIP* scip, SCIP_EXPR* expr, SCIP_VAR* carrier, bool unit,
   uint64_t& visits, int& occurrences, int depth = 0)
{
   if( ++visits > 8000000 || depth > 256 || ((visits & 1023) == 0 && SCIPisStopped(scip)) )
      return false;
   if( SCIPisExprVar(scip,expr) )
   {
      if( SCIPgetVarExprVar(expr) != carrier ) return true;
      ++occurrences;
      return unit;
   }
   const int count = SCIPexprGetNChildren(expr);
   if( uint64_t(count) > 8000000-visits ) return false;
   auto children = SCIPexprGetChildren(expr);
   int nonunit = 0;
   if( SCIPisExprProduct(scip,expr) )
      for( int i = 0; i < count; ++i )
         if( !SCIPisExprValue(scip,children[i]) || std::abs(SCIPgetValueExprValue(children[i])) != 1 ) ++nonunit;
   for( int i = 0; i < count; ++i )
   {
      bool childunit = false;
      if( SCIPisExprSum(scip,expr) )
         childunit = unit && std::abs(SCIPgetCoefsExprSum(expr)[i]) == 1;
      else if( SCIPisExprProduct(scip,expr) )
      {
         const int childnonunit = !SCIPisExprValue(scip,children[i]) || std::abs(SCIPgetValueExprValue(children[i])) != 1;
         childunit = unit && std::abs(SCIPgetCoefExprProduct(expr)) == 1 && nonunit-childnonunit == 0;
      }
      if( !unitCarrierPath(scip,children[i],carrier,childunit,visits,occurrences,depth+1) )
         return false;
   }
   return true;
}
/* The grid route ends the presolve attempt with a bound awaiting the root. */
struct GridPending {};
ca::Rational gamma(uint64_t operations)
{
   ca::Rational g = ca::Rational(operations)/(ca::Integer(1)<<53);
   if( g >= ca::Rational(1)/4 ) throw ca::Refusal("source error range");
   return g/(1-g);
}
double downward(const ca::Rational& x)
{
   double d = x.convert_to<double>();
   if( !std::isfinite(d) ) throw ca::Refusal("bound conversion");
   if( ca::Rational(d) > x ) d = std::nextafter(d,-INFINITY);
   return d;
}
}

/* A final collected coefficient -1 does not certify the native carrier path:
 * constant cancellation may amplify its evaluation error. The audited route requires
 * one occurrence reached only through unit sums and literal unit products. */
extern "C" SCIP_Bool SCIPonehotUnitCarrier(SCIP* scip, SCIP_EXPR* expr, SCIP_VAR* carrier)
{
   uint64_t visits = 0; int occurrences = 0;
   return unitCarrierPath(scip,expr,carrier,true,visits,occurrences)
      && occurrences == 1;
}

extern "C" SCIP_RETCODE SCIPincludeOnehotConditionedAudit(SCIP* scip)
{
   SCIP_EVENTHDLR* handler = nullptr;
   SCIP_CALL( SCIPincludeEventhdlrBasic(scip,&handler,"onehotfloorcheck","audit late incumbents below an original scalar",
      auditIncumbent,reinterpret_cast<SCIP_EVENTHDLRDATA*>(new Audit())) );
   SCIP_CALL( SCIPsetEventhdlrExitsol(scip,handler,exitsolAudit) );
   SCIP_CALL( SCIPsetEventhdlrExit(scip,handler,exitAudit) );
   SCIP_CALL( SCIPsetEventhdlrFree(scip,handler,freeAudit) );
   return SCIP_OKAY;
}

extern "C" SCIP_Bool SCIPonehotGridBoundActive(SCIP* scip)
{
   return scip->onehotgridboundactive;
}

extern "C" SCIP_RETCODE SCIPtryConditionedOnehot(SCIP* scip, SCIP_Bool gridbound, SCIP_Bool* solved,
   SCIP_Bool* admitted, SCIP_Bool* submitted)
{
   *solved = FALSE; *admitted = FALSE; *submitted = FALSE;
   const auto started = Clock::now();
   bool applicable = false, acted = false, completed = false;
   const char* reason = "structure";
   uint64_t nodes = 0; int omitted = 0;
   try
   {
      if( SCIPisReoptEnabled(scip) ) throw ca::Refusal("reoptimization");
      if( !scip_fp::binary64Environment() ) throw ca::Refusal("floating-point environment");
      if( SCIPgetObjsense(scip) != SCIP_OBJSENSE_MINIMIZE || SCIPgetOrigObjoffset(scip) != 0
         || SCIPgetOrigObjscale(scip) != 1 || SCIPgetNActivePricers(scip) != 0 ) throw ca::Refusal("objective/pricer");
      double remaining = 60;
      SCIP_CALL( SCIPgetRealParam(scip,"limits/time",&remaining) );
      remaining -= SCIPgetSolvingTime(scip);
      if( remaining <= 0 ) throw ca::Refusal("solve deadline");
      auto deadline = started+std::chrono::duration<double>(std::min(10.0,remaining/5));
      ca::Budget work;
      work.stopped = [&] { return SCIPisStopped(scip) || Clock::now() >= deadline; };
      ca::Model model; std::vector<SCIP_VAR*> binaries; SCIP_VAR* carrier = nullptr;
      auto vars = SCIPgetOrigVars(scip); int count = SCIPgetNOrigVars(scip);
      if( count < 2 || uint64_t(count)*uint64_t(count) > 2000000 ) throw ca::Refusal("pair storage");
      for( int i = 0; i < count; ++i )
      {
         SCIP_VAR* v = vars[i];
         if( SCIPvarGetObj(v) != 0 )
         {
            if( carrier || SCIPvarGetObj(v) != 1 || SCIPvarGetType(v) != SCIP_VARTYPE_CONTINUOUS )
               throw ca::Refusal("unit carrier");
            carrier = v;
         }
         else
         {
            if( (SCIPvarGetType(v) != SCIP_VARTYPE_BINARY && SCIPvarGetType(v) != SCIP_VARTYPE_INTEGER)
               || SCIPvarGetLbOriginal(v) != 0 || SCIPvarGetUbOriginal(v) != 1 ) throw ca::Refusal("original binary domain");
            binaries.push_back(v);
         }
      }
      if( !carrier ) throw ca::Refusal("missing carrier");
      Capture capture{scip,{},work};
      for( int i = 0; i < int(binaries.size()); ++i ) capture.index[binaries[i]] = i;
      int n = int(binaries.size()); capture.index[carrier] = n; capture.carrierindex = n;
      model.linear.assign(n,0);
      SCIP_CONS* objective = nullptr;
      ca::Rational delta(SCIPfeastol(scip)), epsilon(SCIPfeastol(scip));
      if( delta <= 0 || delta >= ca::Rational(1)/4 ) throw ca::Refusal("feasibility tolerance");
      /* Integrality radius of the grid route. EPSISINT accepts x when x+delta rounds
       * to an integer, so a binary64 x can lie up to delta(1+2u)+2u from it. */
      const ca::Rational unit = ca::Rational(1)/(ca::Integer(1)<<53);
      const ca::Rational iota = delta*(1+2*unit)+2*unit;
      bool gridpremises = true;
      SCIP_Bool noisy = FALSE;
      SCIP_CALL( SCIPgetBoolParam(scip,"constraints/linear/checkrelmaxabs",&noisy) );
      auto constraints = SCIPgetOrigConss(scip);
      for( int ri = 0; ri < SCIPgetNOrigConss(scip); ++ri )
      {
         SCIP_CONS* cons = constraints[ri]; work.spend();
         if( !SCIPconsIsChecked(cons) || SCIPconsIsLocal(cons) || SCIPconsIsModifiable(cons) ) throw ca::Refusal("premise flags");
         std::string handler = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
         if( handler == "nonlinear" )
         { if( objective ) throw ca::Refusal("nonlinear side row"); objective = cons; continue; }
         if( handler != "linear" ) throw ca::Refusal("row handler");
         ca::Row row; double lhs = SCIPgetLhsLinear(scip,cons), rhs = SCIPgetRhsLinear(scip,cons);
         if( !SCIPisInfinity(scip,-lhs) ) row.lower = Capture::integer(lhs).convert_to<ca::Cost>();
         if( !SCIPisInfinity(scip,rhs) ) row.upper = Capture::integer(rhs).convert_to<ca::Cost>();
         ca::Rational norm = 0, maximum = 1, maximumiota = 1;
         int length = SCIPgetNVarsLinear(scip,cons);
         for( int j = 0; j < length; ++j )
         {
            work.spend(); auto it = capture.index.find(SCIPgetVarsLinear(scip,cons)[j]);
            if( it == capture.index.end() || it->second == n ) throw ca::Refusal("carrier side row");
            auto a = Capture::integer(SCIPgetValsLinear(scip,cons)[j]).convert_to<ca::Cost>();
            if( !row.entries.emplace(it->second,a).second ) throw ca::Refusal("duplicate premise column");
            ca::Rational magnitude = boost::multiprecision::abs(ca::Rational(a));
            norm += magnitude; maximum = std::max(maximum,ca::Rational(magnitude*(1+delta)));
            maximumiota = std::max(maximumiota,ca::Rational(magnitude*(1+iota)));
         }
         ca::Rational tolerance = 0, toleranceiota = 0;
         for( auto side : {row.lower,row.upper} ) if( side )
         {
            ca::Rational scale = std::max(ca::Rational(1),ca::Rational(boost::multiprecision::abs(ca::Integer(*side))));
            tolerance = std::max(tolerance,ca::Rational(epsilon*scale/(1-epsilon)));
            toleranceiota = std::max(toleranceiota,ca::Rational(epsilon*scale/(1-epsilon)));
            if( noisy )
            {
               tolerance = std::max(tolerance,ca::Rational(ca::Rational(1e-15)*maximum));
               toleranceiota = std::max(toleranceiota,ca::Rational(ca::Rational(1e-15)*maximumiota));
               if( *side == 0 )
               {
                  tolerance = std::max(tolerance,ca::Rational(epsilon*maximum));
                  toleranceiota = std::max(toleranceiota,ca::Rational(epsilon*maximumiota));
               }
            }
         }
         ca::Rational error = gamma(2*uint64_t(length)+4)*norm*(1+delta);
         if( tolerance+error+delta*norm >= 1 ) throw ca::Refusal("premise rounding guard");
         /* The grid route pays the integrality radius iota, and SCIP clips row
          * activities at numerics/infinity, which the guard must not reach. */
         ca::Rational erroriota = gamma(2*uint64_t(length)+4)*norm*(1+iota);
         if( toleranceiota+erroriota+iota*norm >= 1 || norm*(1+iota)+erroriota >= ca::Rational(SCIPinfinity(scip)) )
            gridpremises = false;
         model.rows.push_back(std::move(row));
      }
      if( !objective ) throw ca::Refusal("missing objective row");
      /* Reject nonstructural rows before visiting the large objective. */
      auto path = ca::dag(model,work); auto grouping = path ? std::optional<ca::Grid>{} : ca::grid(model,work);
      if( !path && !grouping ) throw ca::Refusal("no grid or DAG");
      applicable = true;
      // Without the grid switch, retain the structural census but do no objective
      // capture or grid-floor work. Sub-SCIPs never publish a grid bound.
      if( !path && (!gridbound || SCIPgetSubscipDepth(scip) > 0) )
      {
         SCIPinfoMessage(scip,nullptr,"[onehotfloor] paid_bound_refused=1\n");
         throw ca::Refusal("continuing paid publication disabled");
      }
      if( !path && !gridpremises )
      {
         SCIPinfoMessage(scip,nullptr,"[onehotfloor] paid_bound_refused=1\n");
         throw ca::Refusal("grid premise rounding guard");
      }
      model.pair.assign(n,std::vector<ca::Cost>(n,0));
      if( !SCIPonehotUnitCarrier(scip,SCIPgetExprNonlinear(objective),carrier) )
         throw ca::Refusal("native carrier path is not unit");
      auto p = capture.expression(SCIPgetExprNonlinear(objective));
      auto z = p.terms.find({n});
      if( z == p.terms.end() || z->second != -1 || capture.carrieroccurrences != 1 ) throw ca::Refusal("epigraph carrier coefficient");
      p.terms.erase(z);
      double rhs = SCIPgetRhsNonlinear(objective), lhs = SCIPgetLhsNonlinear(objective);
      if( SCIPisInfinity(scip,rhs) || (!SCIPisInfinity(scip,-lhs) && lhs != rhs) ) throw ca::Refusal("epigraph sides");
      auto side = Capture::integer(rhs); p.terms[{}] -= side;
      for( const auto& entry : p.terms )
      {
         const auto& key = entry.first;
         if( std::find(key.begin(),key.end(),n) != key.end() ) throw ca::Refusal("nonlinear carrier");
         if( boost::multiprecision::abs(entry.second) >= (ca::Integer(1)<<60) ) throw ca::Refusal("coefficient range");
         auto a = entry.second.convert_to<ca::Cost>();
         if( key.empty() ) model.constant = a;
         else if( key.size() == 1 ) model.linear[key[0]] = a;
         else model.pair[key[0]][key[1]] = model.pair[key[1]][key[0]] = a;
      }
      if( !path )
      {
         const ca::Certificate certificate = ca::gridFloor(model,*grouping,work);
         omitted = certificate.omitted;
         /* A point that SCIP's original checks accept lies within iota of a binary
          * point x that satisfies every premise row exactly, so f(x) is an integer of at
          * least ceil(L). Pay the change of f to the accepted point, the carrier row's
          * absolute tolerance and the evaluation error of that row. */
         ca::Rational perturbation = 0;
         for( int i = 0; i < n; ++i )
         {
            perturbation += iota*boost::multiprecision::abs(ca::Rational(model.linear[i]));
            for( int j = i+1; j < n; ++j )
               perturbation += (2*iota+iota*iota)*boost::multiprecision::abs(ca::Rational(model.pair[i][j]));
         }
         const ca::Rational g = gamma(p.operations+capture.visits+8);
         const ca::Rational magnitude = ca::Rational(p.absolute+boost::multiprecision::abs(side))*(1+iota)*(1+iota);
         /* The row also evaluates -z. Solve its relative error inequality rather than
          * assume a finite a-priori magnitude of an unbounded z. */
         const ca::Rational near = ca::Rational(ca::ceil(certificate.lower))-perturbation-epsilon;
         const ca::Rational allowance = g*(magnitude+boost::multiprecision::abs(near))/(1-g);
         const double lower = downward(near-allowance);
         if( SCIPisInfinity(scip,std::abs(lower)) ) throw ca::Refusal("bound range");
         SCIP_EVENTHDLR* handler = SCIPfindEventhdlr(scip,"onehotfloorcheck");
         auto* audit = reinterpret_cast<Audit*>(SCIPeventhdlrGetData(handler));
         if( audit->pending || audit->bound || audit->focuspos >= 0 ) throw ca::Refusal("grid bound state");
         audit->feastol = SCIPfeastol(scip);
         audit->relmaxabs = noisy;
         audit->infinity = SCIPinfinity(scip);
         SCIP_CALL( SCIPcatchEvent(scip,SCIP_EVENTTYPE_NODEFOCUSED,handler,nullptr,&audit->focuspos) );
         audit->pending = lower;
         SCIPinfoMessage(scip,nullptr,"[onehotfloor] grid_floor=%.17g paid_bound=%.17g pending=1\n",
            certificate.lower.convert_to<double>(),lower);
         throw GridPending{};
      }
      deadline = started+std::chrono::duration<double>(remaining/2);
      const ca::Certificate certificate = ca::search(model,*path,work);
      nodes = certificate.nodes; omitted = certificate.omitted;
      // Original-row paid certificates do not cover a continuing transformed
      // search. Keep recognition unchanged, but publish only a complete DAG proof.
      if( !certificate.completed || !certificate.optimum )
      {
         SCIPinfoMessage(scip,nullptr,"[onehotfloor] paid_bound_refused=1\n");
         throw ca::Refusal("continuing paid publication disabled");
      }
      if( p.absolute+boost::multiprecision::abs(ca::Integer(*certificate.optimum)) >= (ca::Integer(1)<<53) )
         throw ca::Refusal("exact witness evaluation range");
      // The shared guard expects transformed minimization units without offset.
      // Refuse nonidentity transport rather than round a certificate into them.
      if( SCIPgetTransObjoffset(scip) != 0 || SCIPgetTransObjscale(scip) != 1 )
         throw ca::Refusal("nonidentity objective transport");
      const ca::Cost exact = ca::pathValue(model,certificate.winner,*path);
      const double value = double(exact);
      if( ca::Integer(value) != exact || value < SCIPvarGetLbOriginal(carrier) || value > SCIPvarGetUbOriginal(carrier) )
         throw ca::Refusal("exact attainer outside carrier domain");
      std::vector<double> point(n+1,0);
      for( int i : certificate.winner ) point[i] = 1;
      point[n] = value;
      bool supported = true;
      for( int i = 0; i <= n && supported; ++i )
         SCIP_CALL( liveWitnessValue(scip,i<n ? binaries[i] : carrier,point[i],supported) );
      if( !supported ) throw ca::Refusal("unsupported live witness");
      struct SolutionGuard
      {
         SCIP* scip;
         SCIP_SOL* sol = nullptr;
         ~SolutionGuard() { if( sol ) (void)SCIPfreeSol(scip,&sol); }
      } solution{scip};
      SCIP_CALL( SCIPcreateSol(scip,&solution.sol,nullptr) );
      for( int i = 0; i <= n; ++i )
         SCIP_CALL( SCIPsetSolVal(scip,solution.sol,i<n ? binaries[i] : carrier,point[i]) );
      // Aggregation setters can round. Native tolerance acceptance is not a
      // substitute for the binary64 image of the exactly feasible path witness.
      auto matches = [&](SCIP_SOL* sol)
      {
         for( int i = 0; i <= n; ++i )
            if( SCIPgetSolVal(scip,sol,i<n ? binaries[i] : carrier) != point[i] ) return false;
         return true;
      };
      if( !matches(solution.sol) ) throw ca::Refusal("witness coordinates changed");
      SCIP_Bool feasible = FALSE;
      SCIP_CALL( SCIPcheckSol(scip,solution.sol,FALSE,TRUE,TRUE,TRUE,TRUE,&feasible) );
      if( feasible ) SCIP_CALL( SCIPcheckSolOrig(scip,solution.sol,&feasible,FALSE,TRUE) );
      if( !feasible || SCIPisStopped(scip) || !SCIPoptimumIncumbentsCompatible(scip,value) )
         throw ca::Refusal("ineligible exact witness or incumbent");
      SCIP_Bool stored = FALSE;
      SCIP_CALL( SCIPtrySol(scip,solution.sol,FALSE,TRUE,TRUE,TRUE,TRUE,&stored) );
      // SCIP stores a copy, or may already hold the same exact point. Check every
      // original and active value, so an equal-objective near-binary incumbent
      // cannot stand in for the witness.
      SCIP_SOL* witness = SCIPoptimumBestWithValues(scip,solution.sol);
      if( SCIPisStopped(scip) || SCIPgetTransObjoffset(scip) != 0 || SCIPgetTransObjscale(scip) != 1
         || !SCIPoptimumPublicationAllowed(scip,value,witness,witness != nullptr) || !matches(witness) )
         throw ca::Refusal("exact optimum publication guard");
      SCIP_EVENTHDLR* handler = SCIPfindEventhdlr(scip,"onehotfloorcheck");
      auto* audit = reinterpret_cast<Audit*>(SCIPeventhdlrGetData(handler));
      if( audit->filterpos < 0 )
         SCIP_CALL( SCIPcatchEvent(scip,SCIP_EVENTTYPE_SOLFOUND,handler,nullptr,&audit->filterpos) );
      SCIP_CALL( SCIPupdateLocalDualbound(scip,value) );
      audit->bound = value;
      completed = true; acted = true; *solved = TRUE;
      SCIPinfoMessage(scip,nullptr,"[onehotfloor] attainer_stored=%d\n",int(stored || witness != nullptr));
      SCIPinfoMessage(scip,nullptr,"[onehotfloor] conditional_bound=%.17g completed=1 nodes=%llu omitted=%d\n",
         value,(unsigned long long)nodes,omitted);
      reason = "exact path";
   }
   catch( const GridPending& ) { reason = "grid pending"; }
   catch( const ca::Refusal& e ) { completed = false; SCIPdebugMsg(scip,"conditioned floor refusal: %s\n",e.what()); reason = "refused"; }
   catch( const std::exception& e ) { completed = false; SCIPdebugMsg(scip,"conditioned floor exception: %s\n",e.what()); reason = "exception"; }
   double seconds = std::chrono::duration<double>(Clock::now()-started).count();
   *admitted = applicable ? TRUE : FALSE;
   *submitted = acted ? TRUE : FALSE;
   SCIPinfoMessage(scip,nullptr,"[onehotfloor] reason=%s completed=%d nodes=%llu omitted=%d conditional_seconds=%.9f\n",reason,int(completed),(unsigned long long)nodes,omitted,seconds);
   return SCIP_OKAY;
}
