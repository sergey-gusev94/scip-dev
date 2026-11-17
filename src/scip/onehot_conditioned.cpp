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
#include <cfenv>
#include <cmath>
#include <chrono>
#include <unordered_map>

namespace ca = conditioned_assignment;
namespace
{
using Clock = std::chrono::steady_clock;
struct Audit
{
   std::optional<double> bound;
   unsigned below = 0;
   bool caught = false;
};
static SCIP_DECL_EVENTEXEC(auditIncumbent)
{
   auto* audit = reinterpret_cast<Audit*>(SCIPeventhdlrGetData(eventhdlr));
   SCIP_SOL* solution = SCIPgetBestSol(scip);
   if( audit->bound && solution && *audit->bound > SCIPgetSolOrigObj(scip,solution) )
   {
      ++audit->below;
      SCIP_Bool original = FALSE;
      SCIP_CALL( SCIPcheckSolOrig(scip,solution,&original,FALSE,TRUE) );
      SCIPinfoMessage(scip,nullptr,"[onehotfloor] below_bound_incumbents=%u original_ok=%d completion_credit=0\n",
         audit->below,int(original));
   }
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT(initAudit)
{
   auto* audit = reinterpret_cast<Audit*>(SCIPeventhdlrGetData(eventhdlr));
   audit->bound.reset(); audit->below = 0;
   SCIP_Bool enabled = FALSE;
   SCIP_CALL( SCIPgetBoolParam(scip,"presolving/onehotfloor/enabled",&enabled) );
   if( enabled )
   {
      SCIP_CALL( SCIPcatchEvent(scip,SCIP_EVENTTYPE_BESTSOLFOUND,eventhdlr,nullptr,nullptr) );
      audit->caught = true;
   }
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(exitAudit)
{
   auto* audit = reinterpret_cast<Audit*>(SCIPeventhdlrGetData(eventhdlr));
   if( audit->caught ) SCIP_CALL( SCIPdropEvent(scip,SCIP_EVENTTYPE_BESTSOLFOUND,eventhdlr,nullptr,-1) );
   audit->caught = false;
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
 * unsupported multi-aggregations keep the paid certificate only. */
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
double downward(const ca::Rational& x)
{
   double d = x.convert_to<double>();
   if( !std::isfinite(d) ) throw ca::Refusal("bound conversion");
   if( ca::Rational(d) > x ) d = std::nextafter(d,-INFINITY);
   return d;
}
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
ca::Rational gamma(uint64_t operations)
{
   ca::Rational g = ca::Rational(operations)/(ca::Integer(1)<<53);
   if( g >= ca::Rational(1)/4 ) throw ca::Refusal("source error range");
   return g/(1-g);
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
   SCIP_CALL( SCIPsetEventhdlrInit(scip,handler,initAudit) );
   SCIP_CALL( SCIPsetEventhdlrExit(scip,handler,exitAudit) );
   SCIP_CALL( SCIPsetEventhdlrFree(scip,handler,freeAudit) );
   return SCIP_OKAY;
}

extern "C" SCIP_RETCODE SCIPtryConditionedOnehot(SCIP* scip, SCIP_Bool* solved, SCIP_Bool* admitted, SCIP_Bool* submitted)
{
   *solved = FALSE; *admitted = FALSE; *submitted = FALSE;
   const auto started = Clock::now();
   bool applicable = false, acted = false, completed = false;
   const char* reason = "structure";
   uint64_t nodes = 0; int omitted = 0;
   try
   {
      if( std::fegetround() != FE_TONEAREST ) throw ca::Refusal("rounding mode");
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
         ca::Rational norm = 0, maximum = 1;
         int length = SCIPgetNVarsLinear(scip,cons);
         for( int j = 0; j < length; ++j )
         {
            work.spend(); auto it = capture.index.find(SCIPgetVarsLinear(scip,cons)[j]);
            if( it == capture.index.end() || it->second == n ) throw ca::Refusal("carrier side row");
            auto a = Capture::integer(SCIPgetValsLinear(scip,cons)[j]).convert_to<ca::Cost>();
            if( !row.entries.emplace(it->second,a).second ) throw ca::Refusal("duplicate premise column");
            ca::Rational magnitude = boost::multiprecision::abs(ca::Rational(a));
            norm += magnitude; maximum = std::max(maximum,ca::Rational(magnitude*(1+delta)));
         }
         ca::Rational tolerance = 0;
         for( auto side : {row.lower,row.upper} ) if( side )
         {
            ca::Rational scale = std::max(ca::Rational(1),ca::Rational(boost::multiprecision::abs(ca::Integer(*side))));
            tolerance = std::max(tolerance,ca::Rational(epsilon*scale/(1-epsilon)));
            if( noisy )
            {
               tolerance = std::max(tolerance,ca::Rational(ca::Rational(1e-15)*maximum));
               if( *side == 0 ) tolerance = std::max(tolerance,ca::Rational(epsilon*maximum));
            }
         }
         ca::Rational error = gamma(2*uint64_t(length)+4)*norm*(1+delta);
         if( tolerance+error+delta*norm >= 1 ) throw ca::Refusal("premise rounding guard");
         model.rows.push_back(std::move(row));
      }
      if( !objective ) throw ca::Refusal("missing objective row");
      /* Reject nonstructural rows before visiting the large objective. */
      auto path = ca::dag(model,work); auto grouping = path ? std::optional<ca::Grid>{} : ca::grid(model,work);
      if( !path && !grouping ) throw ca::Refusal("no grid or DAG");
      applicable = true;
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
      ca::Certificate certificate;
      if( path )
      {
         deadline = started+std::chrono::duration<double>(remaining/2);
         certificate = ca::search(model,*path,work);
      }
      else certificate = ca::gridFloor(model,*grouping,work);
      nodes = certificate.nodes; omitted = certificate.omitted;
      ca::Rational perturbation = 0;
      for( int i = 0; i < n; ++i )
      {
         perturbation += delta*boost::multiprecision::abs(ca::Rational(model.linear[i]));
         for( int j = i+1; j < n; ++j )
            perturbation += (2*delta+delta*delta)*boost::multiprecision::abs(ca::Rational(model.pair[i][j]));
      }
      ca::Rational target = ca::ceil(certificate.lower);
      ca::Rational g = gamma(p.operations+capture.visits+8);
      ca::Rational magnitude = ca::Rational(p.absolute+boost::multiprecision::abs(side))*(1+delta)*(1+delta);
      /* The source row also evaluates -z. Solve its relative error inequality,
       * rather than assuming a finite a-priori magnitude for an unbounded z. */
      ca::Rational near = target-perturbation-epsilon;
      ca::Rational allowance = g*(magnitude+boost::multiprecision::abs(near))/(1-g);
      double lower = downward(near-allowance);
      SCIP_SOL* attainer = nullptr;
      const double paidlower = lower;
      if( certificate.completed && certificate.optimum && path
         && p.absolute+boost::multiprecision::abs(ca::Integer(*certificate.optimum)) < (ca::Integer(1)<<53) )
      {
         ca::Cost exact = ca::pathValue(model,certificate.winner,*path);
         double value = double(exact);
         if( ca::Integer(value) == exact && value >= SCIPvarGetLbOriginal(carrier) && value <= SCIPvarGetUbOriginal(carrier) )
         {
            std::vector<double> point(n+1,0);
            for( int i : certificate.winner ) point[i] = 1;
            point[n] = value;
            bool supported = true;
            for( int i = 0; i <= n && supported; ++i )
               SCIP_CALL( liveWitnessValue(scip,i<n ? binaries[i] : carrier,point[i],supported) );
            if( supported )
            {
               SCIP_SOL* sol = nullptr; SCIP_CALL( SCIPcreateSol(scip,&sol,nullptr) );
               for( int i = 0; i <= n; ++i )
                  SCIP_CALL( SCIPsetSolVal(scip,sol,i<n ? binaries[i] : carrier,point[i]) );
               SCIP_Bool feasible = FALSE;
               SCIP_CALL( SCIPcheckSol(scip,sol,FALSE,TRUE,TRUE,TRUE,TRUE,&feasible) );
               if( feasible ) SCIP_CALL( SCIPcheckSolOrig(scip,sol,&feasible,FALSE,TRUE) );
               if( feasible ) { attainer = sol; lower = value; completed = true; }
               else SCIP_CALL( SCIPfreeSol(scip,&sol) );
            }
         }
      }
      if( SCIPgetBestSol(scip) )
      {
         double upper = SCIPgetSolOrigObj(scip,SCIPgetBestSol(scip));
         /* Both are original objective values. The unit carrier makes the
          * exact integer witness representable; do not grant a scale-dependent
          * ulp allowance to a genuinely smaller incumbent. */
         if( lower > upper )
         {
            if( attainer ) SCIP_CALL( SCIPfreeSol(scip,&attainer) );
            throw ca::Refusal("incumbent below certificate");
         }
      }
      if( attainer )
      {
         SCIP_Bool stored = FALSE;
         SCIP_CALL( SCIPtrySolFree(scip,&attainer,FALSE,TRUE,TRUE,TRUE,TRUE,&stored) );
         SCIP_SOL* best = SCIPgetBestSol(scip);
         if( best && SCIPgetSolOrigObj(scip,best) < lower )
            throw ca::Refusal("incumbent below stored witness");
         /* A non-improving witness may enter the pool. Only the actual best
          * incumbent at the certified value authorizes the exact cutoff. */
         completed = best && SCIPgetSolOrigObj(scip,best) == lower;
         if( !completed ) lower = paidlower;
         SCIPinfoMessage(scip,nullptr,"[onehotfloor] attainer_stored=%d\n",int(completed));
      }
      if( !SCIPisStopped(scip) )
      {
         double previous = SCIPgetDualbound(scip);
         SCIP_CALL( SCIPupdateLocalDualbound(scip,lower) ); acted = completed || lower > previous;
         auto* audit = reinterpret_cast<Audit*>(SCIPeventhdlrGetData(SCIPfindEventhdlr(scip,"onehotfloorcheck")));
         audit->bound = lower;
         *solved = completed ? TRUE : FALSE;
         SCIPinfoMessage(scip,nullptr,"[onehotfloor] conditional_bound=%.17g completed=%d nodes=%llu omitted=%d\n",
            lower,int(completed),(unsigned long long)nodes,omitted);
      }
      reason = completed ? "exact path" : "scalar bound";
   }
   catch( const ca::Refusal& e ) { completed = false; SCIPdebugMsg(scip,"conditioned floor refusal: %s\n",e.what()); reason = "refused"; }
   catch( const std::exception& e ) { completed = false; SCIPdebugMsg(scip,"conditioned floor exception: %s\n",e.what()); reason = "exception"; }
   double seconds = std::chrono::duration<double>(Clock::now()-started).count();
   *admitted = applicable ? TRUE : FALSE;
   *submitted = acted ? TRUE : FALSE;
   SCIPinfoMessage(scip,nullptr,"[onehotfloor] reason=%s completed=%d nodes=%llu omitted=%d conditional_seconds=%.9f\n",reason,int(completed),(unsigned long long)nodes,omitted,seconds);
   return SCIP_OKAY;
}
