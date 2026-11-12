/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#include "scip/sepa_frustratedcycles.h"
#include "scip/frustratedcycles_model.hpp"
#include "scip/frustratedcycles_acceptance.hpp"
#include "scip/cons_and.h"
#include "scip/cons_varbound.h"
#include "scip/set.h"
#include "scip/struct_scip.h"
#include "scip/struct_sol.h"
#include "scip/struct_prob.h"
#include "scip/sol.h"
#include "scip/struct_set.h"
#include <chrono>
#include <memory>

using namespace frustratedcycles;
namespace
{
using Clock = std::chrono::steady_clock;
struct Factor
{
   SCIP_VAR* auxiliary;
   SCIP_VAR* factor;
   std::vector<SCIP_VAR*> partners;
   std::vector<double> coefficients;
   double lower;
   double upper;
   SCIP_CONS* rows[4];
};
struct State
{
   SCIP_Bool enabled = FALSE;
   std::unique_ptr<Model> model;
   std::vector<Factor> factors;
   Packing supports;
   double bound = -SCIP_INVALID;
   double seconds = 0.0;
   std::uint64_t arcs = 0, wedges = 0;
   bool packed = false;
   bool acted = false;
   SCIP_EVENTHDLR* events = nullptr;
};
State* state(SCIP* scip)
{
   SCIP_SEPA* sepa = SCIPfindSepa(scip,"frustratedcycles");
   return sepa ? reinterpret_cast<State*>(SCIPsepaGetData(sepa)) : nullptr;
}
SCIP_DECL_SEPAINIT(initialize)
{
   State& s = *reinterpret_cast<State*>(SCIPsepaGetData(sepa));
   if( !s.enabled ) return SCIP_OKAY;
   auto started=Clock::now();
   try { s.model.reset(new Model(Reader(scip).capture())); }
   catch( const Refusal& refusal ) { SCIPverbMessage(scip,SCIP_VERBLEVEL_HIGH,nullptr,"frustratedcycles refusal: %s\n",refusal.what()); }
   s.seconds += std::chrono::duration<double>(Clock::now()-started).count();
   return SCIP_OKAY;
}
SCIP_DECL_SEPAEXIT(deinitialize)
{
   State& s = *reinterpret_cast<State*>(SCIPsepaGetData(sepa));
   if( s.enabled && s.model )
      {
         SCIPinfoMessage(scip,nullptr,"[feature] name=frustrated-cycles applicable=1 acted=%d seconds=%.9f\n",s.acted?1:0,s.seconds);
         SCIPinfoMessage(scip,nullptr,"frustratedcycles counters: atoms=%zu bound=%.17g arcs=%llu wedges=%llu\n",s.model->atoms.size(),s.bound,static_cast<unsigned long long>(s.arcs),static_cast<unsigned long long>(s.wedges));
      }
   for( Factor& f : s.factors )
   {
      for( SCIP_CONS*& row : f.rows ) if( row ) { SCIP_CALL( SCIPreleaseCons(scip,&row) ); }
      for( SCIP_VAR*& var : f.partners ) { SCIP_CALL( SCIPreleaseVar(scip,&var) ); }
      SCIP_CALL( SCIPreleaseVar(scip,&f.factor) );
      SCIP_CALL( SCIPreleaseVar(scip,&f.auxiliary) );
   }
   s.factors.clear(); s.model.reset(); s.supports.clear(); s.packed=false;
   s.acted=false; s.bound=-SCIP_INVALID; s.arcs=0; s.wedges=0; s.seconds=0;
   return SCIP_OKAY;
}
SCIP_DECL_SEPAFREE(destroy)
{
   SCIP_CALL( SCIPsetKeepSepaProjection(scip->set,nullptr,FALSE,FALSE) );
   delete reinterpret_cast<State*>(SCIPsepaGetData(sepa));
   SCIPsepaSetData(sepa,nullptr);
   return SCIP_OKAY;
}
SCIP_DECL_EVENTEXEC(focus)
{
   State& s = *state(scip);
   if( !s.enabled || !s.model || SCIPgetDepth(scip)!=0 ) return SCIP_OKAY;
   auto started=Clock::now();
   if( !s.packed )
   {
      try
      {
         Graph graph(s.model->atoms); std::size_t prefix=0;
         s.supports=graph.shortPacking(s.wedges);
         s.bound=graph.certify(s.model->constant,s.supports,prefix).lo();
         s.supports.resize(prefix);
         Packing longpacking=graph.longPacking(s.arcs);
         double longbound=graph.certify(s.model->constant,longpacking,prefix).lo();
         if( longbound>s.bound ) { s.bound=longbound; longpacking.resize(prefix); s.supports=std::move(longpacking); }
         s.packed=true;
      }
      catch( const Refusal& refusal ) { SCIPverbMessage(scip,SCIP_VERBLEVEL_HIGH,nullptr,"frustratedcycles packing refusal: %s\n",refusal.what()); }
      SCIP_CALL( SCIPfrustratedcyclesInventory(scip) );
   }
   s.seconds += std::chrono::duration<double>(Clock::now()-started).count();
   return SCIP_OKAY;
}
SCIP_DECL_SEPAINITSOL(startsolving)
{
   State& s = *reinterpret_cast<State*>(SCIPsepaGetData(sepa));
   if( s.enabled && s.model ) { SCIP_CALL( SCIPcatchEvent(scip,SCIP_EVENTTYPE_NODEFOCUSED,s.events,nullptr,nullptr) ); }
   return SCIP_OKAY;
}
SCIP_DECL_SEPAEXITSOL(stopsolving)
{
   State& s = *reinterpret_cast<State*>(SCIPsepaGetData(sepa));
   if( s.enabled && s.model )
   {
      SCIP_CALL( SCIPdropEvent(scip,SCIP_EVENTTYPE_NODEFOCUSED,s.events,nullptr,-1) );

   }
   return SCIP_OKAY;
}
SCIP_DECL_SEPAEXECLP(separate)
{
   *result=SCIP_DIDNOTRUN;
   return SCIP_OKAY;
}
}
extern "C" void SCIPfrustratedcyclesRefreshPrice(SCIP* scip, SCIP_SOL* sol)
{
   // One fresh dot at admission bounds the actual price's rounding error.
   // Incremental caches can retain an error from arbitrary trial values.
   SCIP_SEPA* sepa=scip->set->projectionsepa;
   State* s=sepa ? reinterpret_cast<State*>(SCIPsepaGetData(sepa)) : nullptr;
   if( !s || !s->enabled || !s->model || SCIPsolIsExact(sol) ) return;
   auto started=Clock::now();
   if( SCIPsolIsOriginal(sol) ) SCIPsolRecomputeObj(sol,scip->set,scip->stat,scip->origprob);
   else
   {
      double objective=0;
      for( int i=0;i<scip->transprob->nvars;++i )
      {
         SCIP_VAR* var=scip->transprob->vars[i];
         double coefficient=SCIPvarGetUnchangedObj(var);
         if( coefficient!=0 ) objective+=coefficient*SCIPsolGetVal(sol,scip->set,scip->stat,var);
      }
      sol->obj=objective;
   }
   s->seconds+=std::chrono::duration<double>(Clock::now()-started).count();
}
extern "C" SCIP_RETCODE SCIPfrustratedcyclesRecordFactor(SCIP* scip, SCIP_VAR* auxiliary,
   SCIP_VAR* factor, SCIP_VAR** partners, SCIP_Real* coefficients, int n,
   SCIP_Real lower, SCIP_Real upper, SCIP_CONS** rows)
{
   State* s=state(scip);
   if( !s || !s->enabled || !s->model ) return SCIP_OKAY;
   Factor f; f.auxiliary=auxiliary; f.factor=factor; f.lower=lower; f.upper=upper;
   f.partners.assign(partners,partners+n); f.coefficients.assign(coefficients,coefficients+n);
   SCIP_CALL( SCIPcaptureVar(scip,auxiliary) ); SCIP_CALL( SCIPcaptureVar(scip,factor) );
   for( SCIP_VAR* var : f.partners ) { SCIP_CALL( SCIPcaptureVar(scip,var) ); }
   for( int i=0; i<4; ++i ) { f.rows[i]=rows[i]; if( rows[i] ) { SCIP_CALL( SCIPcaptureCons(scip,rows[i]) ); } }
   s->factors.push_back(std::move(f));
   return SCIP_OKAY;
}
extern "C" SCIP_RETCODE SCIPfrustratedcyclesInventory(SCIP* scip)
{
   State* s=state(scip);
   if( !s || !s->enabled || !s->model ) return SCIP_OKAY;
   int blocks=0, rows=0;
   for( const Factor& f : s->factors ) if( SCIPvarIsActive(f.auxiliary) )
   {
      int live=0; for( SCIP_CONS* row : f.rows ) if( row && SCIPconsIsActive(row) && !SCIPconsIsDeleted(row) ) ++live;
      ++blocks; rows+=live;
      SCIPinfoMessage(scip,nullptr,"frustratedcycles factor: auxiliary=%s terms=%zu defining_rows=%d\n",SCIPvarGetName(f.auxiliary),f.partners.size(),live);
   }
   SCIPinfoMessage(scip,nullptr,"frustratedcycles inventory: captured=%zu surviving_blocks=%d surviving_rows=%d\n",s->factors.size(),blocks,rows);
   return SCIP_OKAY;
}
extern "C" SCIP_RETCODE SCIPincludeSepaFrustratedcycles(SCIP* scip)
{
   // Preserve the exact old-list sort state before inclusion invalidates it.
   SCIP_Bool prioritysorted=scip->set->sepassorted;
   SCIP_Bool namesorted=scip->set->sepasnamesorted;
   auto* s=new State(); SCIP_SEPA* sepa=nullptr;
   SCIP_CALL( SCIPincludeSepaBasic(scip,&sepa,"frustratedcycles","certified frustrated-cycle bounds and rows",-10001,5,1.0,FALSE,TRUE,separate,nullptr,reinterpret_cast<SCIP_SEPADATA*>(s)) );
   SCIP_CALL( SCIPsetKeepSepaProjection(scip->set,sepa,prioritysorted,namesorted) );
   SCIP_CALL( SCIPsetSepaInit(scip,sepa,initialize) );
   SCIP_CALL( SCIPsetSepaExit(scip,sepa,deinitialize) );
   SCIP_CALL( SCIPsetSepaFree(scip,sepa,destroy) );
   SCIP_CALL( SCIPsetSepaInitsol(scip,sepa,startsolving) );
   SCIP_CALL( SCIPsetSepaExitsol(scip,sepa,stopsolving) );
   SCIP_CALL( SCIPincludeEventhdlrBasic(scip,&s->events,"frustratedcycles","root certificate publication",focus,nullptr) );
   SCIP_CALL( SCIPaddBoolParam(scip,"separating/frustratedcycles/enabled","enable certified frustrated-cycle bounds and rows",&s->enabled,FALSE,FALSE,nullptr,nullptr) );
   return SCIP_OKAY;
}
