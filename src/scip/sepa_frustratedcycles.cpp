/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#include "scip/sepa_frustratedcycles.h"
#include "scip/frustratedcycles_model.hpp"
#include "scip/frustratedcycles_acceptance.hpp"
#include "scip/frustratedcycles_native.hpp"
#include "scip/frustratedcycles_lattice.hpp"
#include "scip/cons_and.h"
#include "scip/cons_varbound.h"
#include "scip/set.h"
#include "scip/struct_scip.h"
#include "scip/struct_sol.h"
#include "scip/struct_prob.h"
#include "scip/sol.h"
#include "scip/struct_set.h"
#include "scip/struct_event.h"
#include "scip/struct_stat.h"
#include "scip/clock.h"
#include "scip/interrupt.h"
#include <cassert>
#include <chrono>
#include <functional>
#include <memory>

using namespace frustratedcycles;
namespace
{
using Clock = std::chrono::steady_clock;
// The feature's switches. The parameters write params; INIT, which captures the model, copies them into mode and fixes
// the four parameters until EXIT, so they cannot change while the problem is transformed: SCIPsetBoolParam() then
// fails with SCIP's fixed-parameter error. Changing numerics tolerances such as numerics/feastol on a retained
// transform after a floor was published is unsupported: the floor's certificate assumed the old tolerances.
struct Mode
{
   SCIP_Bool enabled = FALSE;
   SCIP_Bool bounds = FALSE, cuts = TRUE;
   SCIP_Bool outsidetree = FALSE; // publish the floor with SCIPpublishLowerbound(), which a restart discards
};
const char* const switches[] = {"separating/frustratedcycles/enabled","separating/frustratedcycles/bounds",
   "separating/frustratedcycles/cuts","separating/frustratedcycles/outsidetree"};
struct State
{
   Mode params, mode;
   bool longpending = false; // the long packing waits until it is due (outside the tree only)
   bool offerpending = false; // an offer to publish() waited while the objective could be temporary or, in the tree, during event processing
   int publishedrun=0;
   unsigned fixedswitches = 0; // the switches INIT fixed, one bit each in the order of switches[]; EXIT unfixes them
   std::unique_ptr<Model> model;
   std::vector<Factor> factors;
   Packing supports,shortsupports;
   double bound = -SCIP_INVALID;
   double cap = SCIP_INVALID; // packingCap() of the captured model, computed at its first use
   double seconds = 0.0;
   std::uint64_t arcs = 0, wedges = 0;
   std::uint64_t rootarcs=0,shortscans=0;
   int shortrows=0,longrows=0,opportunities=0,rootrounds=0;
   bool supported=false;
   std::vector<double> previousroot;

   bool runtimefailed = false;
   bool packed = false;
   bool acted = false;
   double published = -SCIP_INVALID;
   SCIP_EVENTHDLR* events = nullptr;
   SCIP_EVENTTYPE caught = SCIP_EVENTTYPE_DISABLED; // the events caught for this solve, dropped at its end
};
// Whether the feature acts in this transform.
bool active(const State& s)
{
   return s.mode.enabled && s.model;
}
State* state(SCIP* scip)
{
   SCIP_SEPA* sepa = scip->set->projectionsepa;
   return sepa ? reinterpret_cast<State*>(SCIPsepaGetData(sepa)) : nullptr;
}
SCIP_DECL_SEPAINIT(initialize)
{
   State& s = *reinterpret_cast<State*>(SCIPsepaGetData(sepa));
   s.mode=s.params;
   // A switch the user fixed stays fixed at EXIT.
   for( unsigned i=0; i<4; ++i ) if( !SCIPisParamFixed(scip,switches[i]) )
   {
      SCIP_CALL( SCIPfixParam(scip,switches[i]) );
      s.fixedswitches|=1u<<i;
   }
   if( !s.mode.enabled ) return SCIP_OKAY;
   auto started=Clock::now();
   // The half-point screen can refuse a model that the predictor accepts. It runs only in the configuration whose
   // cost it removes, the floor outside the tree without cuts; the cycle-row mode keeps its eligibility.
   bool screened=s.mode.outsidetree && s.mode.bounds && !s.mode.cuts;
   try { checkPlatform(); s.model.reset(new Model(Reader(scip).capture(screened))); }
   catch( const Refusal& refusal ) { SCIPverbMessage(scip,SCIP_VERBLEVEL_HIGH,nullptr,"frustratedcycles refusal: %s\n",refusal.what()); }
   s.seconds += std::chrono::duration<double>(Clock::now()-started).count();
   return SCIP_OKAY;
}
SCIP_DECL_SEPAEXIT(deinitialize)
{
   State& s = *reinterpret_cast<State*>(SCIPsepaGetData(sepa));
   if( s.mode.enabled && s.model )
      {
         SCIPinfoMessage(scip,nullptr,"[feature] name=frustrated-cycles applicable=1 acted=%d seconds=%.9f\n",s.acted?1:0,s.seconds);
         SCIPinfoMessage(scip,nullptr,"frustratedcycles counters: atoms=%zu bound=%.17g arcs=%llu wedges=%llu short_scans=%llu short_rows=%d long_rows=%d opportunities=%d root_rounds=%d\n",s.model->atoms.size(),s.bound,static_cast<unsigned long long>(s.arcs),static_cast<unsigned long long>(s.wedges),static_cast<unsigned long long>(s.shortscans),s.shortrows,s.longrows,s.opportunities,s.rootrounds);
      }
   else if( s.mode.enabled )
      SCIPinfoMessage(scip,nullptr,"[feature] name=frustrated-cycles applicable=0 acted=0 seconds=%.9f\n",s.seconds);
   for( Factor& f : s.factors )
   {
      for( SCIP_CONS*& row : f.rows ) if( row ) { SCIP_CALL( SCIPreleaseCons(scip,&row) ); }
      for( SCIP_VAR*& var : f.partners ) { SCIP_CALL( SCIPreleaseVar(scip,&var) ); }
      SCIP_CALL( SCIPreleaseVar(scip,&f.factor) );
      SCIP_CALL( SCIPreleaseVar(scip,&f.auxiliary) );
   }
   s.factors.clear(); s.model.reset(); s.supports.clear();s.shortsupports.clear(); s.packed=false;
   s.runtimefailed=false;
   s.rootarcs=0;s.shortscans=0;s.shortrows=0;s.longrows=0;s.opportunities=0;s.rootrounds=0;s.supported=false;s.previousroot.clear();
   s.acted=false; s.publishedrun=0;s.published=-SCIP_INVALID; s.bound=-SCIP_INVALID; s.arcs=0; s.wedges=0; s.seconds=0;
   s.longpending=false; s.offerpending=false; s.cap=SCIP_INVALID; s.mode=Mode();
   for( unsigned i=0; i<4; ++i ) if( s.fixedswitches & (1u<<i) ) { SCIP_CALL( SCIPunfixParam(scip,switches[i]) ); }
   s.fixedswitches=0;
   return SCIP_OKAY;
}
SCIP_DECL_SEPAFREE(destroy)
{
   SCIP_CALL( SCIPsetKeepSepaProjection(scip->set,nullptr,FALSE,FALSE) );
   delete reinterpret_cast<State*>(SCIPsepaGetData(sepa));
   SCIPsepaSetData(sepa,nullptr);
   return SCIP_OKAY;
}
// A floor is published only when it lies above this threshold, which the captured model fixes.
double publicationThreshold(const Model& model)
{
   return (Interval(model.half.hi())+Interval(.005)*Interval(std::max(1.0,std::abs(model.half.hi())))).hi();
}
// The cutoff epsilon in the transformed objective's units, which bounds the conversion's rounding allowance.
double cutoffEpsilon(SCIP* scip)
{
   return (Interval(SCIPepsilon(scip))*Interval(SCIPgetTransObjscale(scip))).lo();
}
// In probing and diving a plugin can change objective coefficients temporarily, and the native witness prices the
// coefficients it reads.
bool objectiveTemporary(SCIP* scip)
{
   return SCIPinProbing(scip) || SCIPinDive(scip);
}
// Whether SCIP is processing an event: its global event filter delays updates while it calls the handlers.
// SCIPupdateLocalLowerbound() can process a dual bound event, which SCIP must not process inside another one, so in
// the tree an offer made then waits for a later checkpoint. This holds for an event callback and for any call reached
// from one, such as this separator called by SCIPseparateSol() from an LP event handler. SCIPpublishLowerbound()
// processes no event.
bool processingEvent(SCIP* scip)
{
   return scip->eventfilter && scip->eventfilter->delayupdates;
}
SCIP_RETCODE publish(SCIP* scip,State& s)
{
   if(!active(s) || !s.packed || !s.mode.bounds) return SCIP_OKAY;
   // The floor bounds the objective over the current columns only; an active pricer can add more.
   if(SCIPgetNActivePricers(scip)>0) return SCIP_OKAY;
   // The offer waits for the next checkpoint with the objective restored, or, in the tree, outside event processing.
   if(objectiveTemporary(scip) || (!s.mode.outsidetree && processingEvent(scip))) { s.offerpending=true; return SCIP_OKAY; }
   s.offerpending=false;
   // A restart discards a floor published outside the tree; nothing is retained.
   if(s.mode.outsidetree && s.publishedrun!=SCIPgetNRuns(scip)) s.published=-SCIP_INVALID;
      try
      {
         // Every endpoint lies at or below the packing bound, so with no floor retained a bound below the
         // threshold publishes nothing.
         if(s.published==-SCIP_INVALID && s.bound<publicationThreshold(*s.model)) return SCIP_OKAY;
         double endpoint=Native(scip,*s.model,s.factors).endpoint(s.bound);
         assert(endpoint<=s.bound);
         Interval internal=(Interval(endpoint)-Interval(static_cast<int>(SCIPgetObjsense(scip)))*Interval(SCIPgetOrigObjoffset(scip)))/Interval(SCIPgetTransObjscale(scip))-Interval(SCIPgetTransObjoffset(scip));
         Interval magnitude=Interval(std::abs(SCIPgetOrigObjoffset(scip)))+Interval(std::abs(SCIPgetTransObjoffset(scip)))*Interval(SCIPgetTransObjscale(scip))+Interval(std::abs(endpoint))+Interval(internal.magnitude())*Interval(SCIPgetTransObjscale(scip));
         double reserve=(Interval(gammaBound(16))*magnitude).hi();
         double cutoffepsilon=cutoffEpsilon(scip);
         if( reserve>cutoffepsilon ) throw Refusal("objective conversion excursion exceeds cutoff epsilon");
         if( s.published>-SCIP_INVALID && endpoint<s.published-cutoffepsilon )
         {
            // A changed presolve can lose correlations in the cheap enclosure.
            // Validate the retained floor independently before continuing.
            double refined=Native(scip,*s.model,s.factors,true).endpoint(s.bound,true);
            if(refined<s.published-cutoffepsilon) throw Refusal("restarted acceptance floor weakened");
            s.publishedrun=SCIPgetNRuns(scip);
            SCIPinfoMessage(scip,nullptr,"frustratedcycles restart validation: retained=%.17g raw_endpoint=%.17g refined_endpoint=%.17g\n",s.published,endpoint,refined);
            return SCIP_OKAY;
         }
         if( s.published>-SCIP_INVALID ) s.publishedrun=SCIPgetNRuns(scip);
         if( endpoint>=publicationThreshold(*s.model) )
         {
            double effective=internal.lo();
            if(SCIPisObjIntegral(scip))
            {
               if(std::abs(effective)>=std::ldexp(1.0,53)) throw Refusal("integral seed magnitude");
               long long integer=static_cast<long long>(effective);
               if(static_cast<double>(integer)>effective) --integer;
               effective=static_cast<double>(integer);
            }
            Interval mapped=Interval(SCIPgetTransObjscale(scip))*(Interval(effective)+Interval(SCIPgetTransObjoffset(scip)))+Interval(static_cast<int>(SCIPgetObjsense(scip)))*Interval(SCIPgetOrigObjoffset(scip));
            if(mapped.lo()<publicationThreshold(*s.model)) return SCIP_OKAY;
            if(s.mode.outsidetree) { SCIP_CALL( SCIPpublishLowerbound(scip,effective) ); }
            else { SCIP_CALL( SCIPupdateLocalLowerbound(scip,effective) ); }
            s.published=mapped.hi(); s.publishedrun=SCIPgetNRuns(scip); s.acted=true;
            SCIPinfoMessage(scip,nullptr,"frustratedcycles publication: safe_endpoint=%.17g published_original=%.17g internal=%.17g obj_integral=%d conversion_allowance=%.17g cutoff_epsilon=%.17g\n",endpoint,s.published,effective,SCIPisObjIntegral(scip),reserve,cutoffepsilon);
         }
      }
      catch( const Refusal& refusal )
      {
         SCIPinfoMessage(scip,nullptr,"frustratedcycles publication refusal: %s\n",refusal.what());
         if( s.published>-SCIP_INVALID && s.publishedrun!=SCIPgetNRuns(scip) ) return SCIP_INVALIDDATA;
      }
   return SCIP_OKAY;
}
// publish() refuses every floor whose conversion allowance, 16 ulps of the magnitudes, exceeds the cutoff epsilon,
// and publishes none below the threshold. A floor is at most its packing bound, which is at most packingCap(), so a
// floor that could be published lies between the threshold and the cap, and its magnitude is at least the largest
// of 0, the threshold and minus the cap. When the offsets' magnitudes plus that one alone exceed the epsilon, no
// floor of this run can be published. Decided from the presolved objective before any packing; outside the tree
// without cuts, the packing serves only the floor and can then be skipped.
bool refusalCertain(SCIP* scip,State& s,double& least)
{
   if(s.cap==SCIP_INVALID) s.cap=packingCap(*s.model);
   Interval magnitude=Interval(std::abs(SCIPgetOrigObjoffset(scip)))+Interval(std::abs(SCIPgetTransObjoffset(scip)))*Interval(SCIPgetTransObjscale(scip))+Interval(std::max({0.0,publicationThreshold(*s.model),-s.cap}));
   least=(Interval(gammaBound(16))*magnitude).lo();
   return least>cutoffEpsilon(scip);
}
// SCIP's own record of whether the time limit is finite, which it updates whenever a limit changes.
bool finiteTimeLimit(SCIP* scip)
{
   return scip->set->istimelimitfinite;
}
double timeLimit(SCIP* scip)
{
   double limit=SCIPinfinity(scip);
   SCIP_CALL_ABORT( SCIPgetRealParam(scip,"limits/time",&limit) );
   return limit;
}
// A waiting long packing is due in the final reserve of the time limit T, from T - min(5 s, T/12) on: the reserve
// Discopt keeps for its exit stage, where it runs its long packing.
bool longPackingDue(SCIP* scip)
{
   if(!finiteTimeLimit(scip)) return true;
   double limit=timeLimit(scip);
   return SCIPgetSolvingTime(scip)>=limit-std::min(5.0,limit/12);
}
void longPack(State& s,const Graph& graph,const std::function<bool()>& stop=nullptr)
{
   std::size_t prefix=0;
   Packing longpacking=graph.longPacking(s.arcs,100000000,stop);
   double longbound=latticeBound(*s.model,graph.certify(s.model->constant,longpacking,prefix).lo());
   assert(longbound<=packingCap(*s.model));
   if( longbound>s.bound ) { s.bound=longbound; longpacking.resize(prefix); s.supports=std::move(longpacking); }
}
// An interruption by SCIPinterruptSolve(), Ctrl-C or a termination signal, or any recorded stop. SCIP's next limit
// check clears the first two flags and records the status instead, so the flags and the status are read; the status
// stays unknown while the solve runs. SCIPisStopped() would itself run that check, changing the solve's status and
// clock bookkeeping.
bool interrupted(SCIP* scip)
{
   return SCIPisSolveInterrupted(scip) || SCIPpressedCtrlC(scip) || SCIPterminated() || SCIPgetStatus(scip)!=SCIP_STATUS_UNKNOWN;
}
// Runs a waiting long packing once it is due, at any node, and returns whether it ran. The packing reads only the
// captured model, and the floor's conversion only global bounds and global constraints, so the floor is global.
// The search stops at nine tenths of the time left, like Discopt's exit stage, or on an interruption;
// certification runs after that deadline. An expired or interrupted solve skips the packing.
bool lateLongPacking(SCIP* scip,State& s)
{
   s.longpending=false;
   bool finite=finiteTimeLimit(scip);
   double left=finite ? timeLimit(scip)-SCIPgetSolvingTime(scip) : SCIPinfinity(scip);
   if( left<=0.0 || interrupted(scip) )
   {
      SCIPinfoMessage(scip,nullptr,"frustratedcycles long packing skipped: solving_time=%.3f time_left=%.3f\n",SCIPgetSolvingTime(scip),left);
      return false;
   }
   bool stopped=false;
   auto started=Clock::now(); double budget=0.9*left;
   std::function<bool()> stop=[&stopped,scip,finite,started,budget]()
   { return stopped=stopped || interrupted(scip) || (finite && std::chrono::duration<double>(Clock::now()-started).count()>=budget); };
   try { longPack(s,Graph(s.model->atoms),stop); }
   catch( const Refusal& refusal ) { SCIPverbMessage(scip,SCIP_VERBLEVEL_HIGH,nullptr,"frustratedcycles packing refusal: %s\n",refusal.what()); }
   SCIPinfoMessage(scip,nullptr,"frustratedcycles long packing: solving_time=%.3f depth=%d bound=%.17g stopped=%d\n",SCIPgetSolvingTime(scip),SCIPgetDepth(scip),s.bound,stopped?1:0);
   return true;
}
// A checkpoint: node focus or an LP solve, both events; the start of each separation round
// (SCIPfrustratedcyclesSeparationRound()); or a call of this delayed separator, which root separation makes in a round
// that finds no other cuts and in its last round, and which a plugin can make in probing or from an event handler.
// None acts while the objective can be temporary, or after an interruption. A checkpoint retries an offer that waited
// for that, or, in the tree, for a checkpoint outside event processing, and runs a waiting long packing, which only
// outside-tree runs have, once it is due. offered is the bound this callback has already offered to publish(), if
// any; an unchanged bound is not offered again.
SCIP_RETCODE checkpoint(SCIP* scip,State& s,const double* offered=nullptr)
{
   if( !active(s) ) return SCIP_OKAY;
   bool publishable=s.offerpending && (s.mode.outsidetree || !processingEvent(scip));
   if( !publishable && !s.longpending ) return SCIP_OKAY;
   if( objectiveTemporary(scip) ) return SCIP_OKAY;
   bool due=s.longpending && longPackingDue(scip);
   if( !publishable && !due ) return SCIP_OKAY;
   bool offer=s.offerpending;
   auto started=Clock::now();
   if( due && lateLongPacking(scip,s) )
      offer=offer || !offered || s.bound!=*offered;
   if( offer && !interrupted(scip) ) { SCIP_CALL( publish(scip,s) ); }
   s.seconds += std::chrono::duration<double>(Clock::now()-started).count();
   return SCIP_OKAY;
}
SCIP_DECL_EVENTEXEC(focus)
{
   State& s = *state(scip);
   if( !active(s) || (!s.mode.bounds && !s.mode.cuts) ) return SCIP_OKAY;
   // After an arithmetic refusal at admission, which rejected a candidate, a resumed solve stops at its first node.
   if( s.runtimefailed ) { SCIP_CALL( SCIPinterruptSolve(scip) ); return SCIP_OKAY; }
   // Other events, and focus below the root, are only checkpoints.
   if( SCIPeventGetType(event)!=SCIP_EVENTTYPE_NODEFOCUSED || SCIPgetDepth(scip)!=0 ) return checkpoint(scip,s);
   // A handler earlier in the same dispatch can have asked the solve to stop.
   if( interrupted(scip) ) return SCIP_OKAY;
   auto started=Clock::now();
   bool skip=false;
   if( !s.packed && s.mode.outsidetree && s.mode.bounds && !s.mode.cuts )
   {
      try
      {
         double least=0.0;
         if( refusalCertain(scip,s,least) )
         {
            SCIPinfoMessage(scip,nullptr,"frustratedcycles packing skipped: least_allowance=%.17g cutoff_epsilon=%.17g threshold=%.17g cap=%.17g\n",least,cutoffEpsilon(scip),publicationThreshold(*s.model),s.cap);
            skip=true;
         }
      }
      catch( const Refusal& ) {}
   }
   bool offered=false; double offeredbound=0.0; // the bound offered to publish() in this callback, if any
   if( !skip && !s.packed )
   {
      try
      {
         Graph graph(s.model->atoms); std::size_t prefix=0;
         s.supports=graph.shortPacking(s.wedges);
         s.bound=latticeBound(*s.model,graph.certify(s.model->constant,s.supports,prefix).lo());
         assert(s.bound<=packingCap(*s.model));
         s.supports.resize(prefix); s.shortsupports=s.supports;
         s.packed=true;
         if( !interrupted(scip) ) { SCIP_CALL( publish(scip,s) ); }
         offered=true; offeredbound=s.bound;
         // Long packing only prices the optional independent floor. Root
         // separation uses the short supports and its own LP-dependent oracle.
         // Outside the tree under a finite time limit, read now, the long packing waits, so that solves which
         // finish early do not pay for it. Node focus and this separator's calls are checkpoints in every mode.
         // Otherwise it runs now, unless the solve was asked to stop, and stops at such a request.
         if(s.mode.bounds)
         {
            if(s.mode.outsidetree && finiteTimeLimit(scip)) s.longpending=true;
            else if(!interrupted(scip)) longPack(s,graph,[scip]() { return interrupted(scip); });
         }
         s.packed=true;
      }
      catch( const Refusal& refusal ) { SCIPverbMessage(scip,SCIP_VERBLEVEL_HIGH,nullptr,"frustratedcycles packing refusal: %s\n",refusal.what()); }
      SCIP_CALL( SCIPfrustratedcyclesInventory(scip) );
   }
   // Offer the floor once per callback: again only if a long packing raised the bound after the first offer. In the
   // tree the offer waits for the root's first separation round, outside this event.
   if( (!offered || s.bound!=offeredbound) && !interrupted(scip) ) { SCIP_CALL( publish(scip,s) ); offered=true; offeredbound=s.bound; }
   s.seconds += std::chrono::duration<double>(Clock::now()-started).count();
   return checkpoint(scip,s,&offeredbound);
}
SCIP_DECL_SEPAINITSOL(startsolving)
{
   State& s = *reinterpret_cast<State*>(SCIPsepaGetData(sepa));
   if( active(s) )
   {
      // Outside the tree a long packing can wait for the final reserve; the root decides from the live time limit.
      // Node LP solves are then further checkpoints: SCIP reports the first LP solve once and each node's LP after
      // its whole price-and-cut loop, not after each separation round, which have a checkpoint of their own. All
      // events are caught here, never during event processing: adding to the event filter then can move the arrays
      // SCIP is iterating over. Rows added to the separation storage are not caught: a plugin can add one while SCIP
      // processes a global event, and processing the row's event inside that one fails.
      SCIP_EVENTTYPE mask=SCIP_EVENTTYPE_NODEFOCUSED;
      if( s.mode.outsidetree && s.mode.bounds ) mask|=SCIP_EVENTTYPE_LPEVENT;
      SCIP_CALL( SCIPcatchEvent(scip,mask,s.events,nullptr,nullptr) );
      s.caught=mask;
   }
   return SCIP_OKAY;
}
SCIP_DECL_SEPAEXITSOL(stopsolving)
{
   State& s = *reinterpret_cast<State*>(SCIPsepaGetData(sepa));
   if( s.longpending )
      SCIPinfoMessage(scip,nullptr,"frustratedcycles long packing pending at exit: run=%d solving_time=%.3f depth=%d\n",SCIPgetNRuns(scip),SCIPclockGetTime(scip->stat->solvingtime),SCIPgetDepth(scip));
   if( s.caught!=SCIP_EVENTTYPE_DISABLED )
   {
      SCIP_CALL( SCIPdropEvent(scip,s.caught,s.events,nullptr,-1) );
      s.caught=SCIP_EVENTTYPE_DISABLED;
   }
   return SCIP_OKAY;
}
SCIP_RETCODE addCycle(SCIP* scip,SCIP_SEPA* sepa,Native& native,const Cycle& cycle,
   int serial,bool& added,bool& cutoff)
{
   added=false; cutoff=false;
   try
   {
      auto data=native.cycleRow(cycle);
      char name[64]; SCIPsnprintf(name,64,"frustratedcycle_%d",serial);
      SCIP_ROW* row=nullptr;
      SCIP_CALL( SCIPcreateEmptyRowSepa(scip,&row,sepa,name,data.second,SCIPinfinity(scip),FALSE,FALSE,TRUE) );
      for(const auto& q:data.first) { SCIP_CALL( SCIPaddVarToRow(scip,row,q.first,q.second) ); }
      // Admission uses the stored row. Refuse an unexpected mutation before
      // the row reaches the LP; all planned native snaps/drops were prepaid.
      bool identical=SCIProwGetConstant(row)==0 && SCIProwGetNNonz(row)==static_cast<int>(data.first.size()) && SCIProwGetLhs(row)==data.second;
      std::map<SCIP_VAR*,double> expected;
      for(const auto& q:data.first) expected.emplace(q.first,q.second);
      for(int i=0;i<SCIProwGetNNonz(row) && identical;++i)
      {
         auto found=expected.find(SCIPcolGetVar(SCIProwGetCols(row)[i]));
         identical=found!=expected.end() && found->second==SCIProwGetVals(row)[i];
      }
      if(identical && SCIPisCutEfficacious(scip,nullptr,row) && SCIPisCutNew(scip,row))
      {
         SCIP_Bool infeasible=FALSE; SCIP_CALL( SCIPaddRow(scip,row,FALSE,&infeasible) );
         if(!infeasible) { SCIP_CALL(SCIPaddPoolCut(scip,row)); }
         cutoff=infeasible; added=true;
      }
      SCIP_CALL( SCIPreleaseRow(scip,&row) );
   }
   catch(const Refusal&) {}
   return SCIP_OKAY;
}
SCIP_DECL_SEPAEXECLP(separate)
{
   State& s=*reinterpret_cast<State*>(SCIPsepaGetData(sepa));
   *result=SCIP_DIDNOTRUN;
   SCIP_CALL( checkpoint(scip,s) );
   if(!active(s) || !s.mode.cuts || SCIPgetDepth(scip)!=0) return SCIP_OKAY;
   ++s.opportunities;
   if(s.rootrounds>=100 || s.shortrows+s.longrows>=2000) return SCIP_OKAY;
   auto started=Clock::now();
   try
   {
      Native native(scip,*s.model,s.factors);
      std::vector<Atom> partial;
      std::vector<int> originalids;
      std::vector<double> values;
      for(std::size_t i=0;i<s.model->atoms.size();++i)
      {
         try
         {
            double payment=0; Polynomial p=native.disagreement(s.model->atoms[i],payment);
            values.push_back(native.lpValue(p)); originalids.push_back(static_cast<int>(i)); partial.push_back(s.model->atoms[i]);
         }
         catch(const Refusal&) {}
      }
      if(!partial.empty())
      {
         *result=SCIP_DIDNOTFIND;
         Graph graph(partial);
         bool unchanged=values==s.previousroot;
         if(!unchanged)
         {
            s.previousroot=values;++s.rootrounds;
            std::set<std::vector<std::pair<int,bool>>> seen;
            int roundrows=0,roundcap=std::min(100,2000-s.shortrows-s.longrows);
            auto submit=[&](Cycle cycle,bool isshort,int& delivered)->SCIP_RETCODE
            {
               if(roundrows>=roundcap) return SCIP_OKAY;
               for(auto& step:cycle) step.edge=originalids.at(step.edge);
               std::vector<std::pair<int,bool>> signature;
               for(const auto& step:cycle) signature.emplace_back(step.edge,step.odd);
               std::sort(signature.begin(),signature.end());
               if(!seen.insert(signature).second) return SCIP_OKAY;
               bool added=false,cutoff=false;
               SCIP_CALL(addCycle(scip,sepa,native,cycle,s.shortrows+s.longrows,added,cutoff));
               if(added) {++roundrows;++delivered;if(isshort) ++s.shortrows;else ++s.longrows;s.acted=true;*result=cutoff ? SCIP_CUTOFF : SCIP_SEPARATED;}
               return SCIP_OKAY;
            };
            if(!s.supported)
            {
               s.supported=true; int cap=std::min(roundcap,SCIPgetNLPRows(scip)/4),delivered=0;
               std::map<int,int> local;
               for(std::size_t i=0;i<originalids.size();++i) local.emplace(originalids[i],static_cast<int>(i));
               for(const Support& support:s.shortsupports)
               {
                  if(delivered>=cap || *result==SCIP_CUTOFF || s.shortrows>=2000) break;
                  if(support.edges.size()>4) continue;
                  Cycle cycle; bool complete=true;
                  for(int edge:support.edges)
                  {auto known=local.find(edge);if(known==local.end()){complete=false;break;}cycle.push_back({known->second,s.model->atoms[edge].odd});}
                  if(complete) {SCIP_CALL(submit(std::move(cycle),true,delivered));}
               }
            }
            if(roundrows<roundcap && s.shortrows<2000 && s.shortscans<100000000 && *result!=SCIP_CUTOFF)
            {
               auto rows=graph.shortSeparate(values,s.shortscans,100000000,roundcap-roundrows);
               int delivered=0;
               for(const auto& row:rows) {SCIP_CALL(submit(row,true,delivered));if(*result==SCIP_CUTOFF) break;}
            }
            std::uint64_t& scans=s.rootarcs;
            const std::uint64_t limit=200000000;
            std::uint64_t before=scans;
            int delivered=0,cap=roundcap-roundrows;
            for(int vertex=0;vertex<graph.nvertices() && delivered<cap && scans<limit && *result!=SCIP_CUTOFF;++vertex)
            {
               Cycle row=graph.shortest(vertex,values,true,1-1e-6,scans,limit);
               if(row.size()<3 || row.size()>32) continue;
               SCIP_CALL(submit(std::move(row),false,delivered));
            }
            s.arcs+=scans-before;
         }
      }
   }
   catch(const Refusal& refusal)
   { SCIPverbMessage(scip,SCIP_VERBLEVEL_HIGH,nullptr,"frustratedcycles cut refusal: %s\n",refusal.what()); }
   s.seconds+=std::chrono::duration<double>(Clock::now()-started).count();
   return SCIP_OKAY;
}

}
extern "C" SCIP_Bool SCIPfrustratedcyclesIsBuiltin(SCIP_EVENTHDLR* eventhdlr)
{
   return eventhdlr->eventexec == focus;
}
extern "C" SCIP_RETCODE SCIPfrustratedcyclesSeparationRound(SCIP* scip)
{
   State* s=state(scip);
   if( !s ) return SCIP_OKAY;
   return checkpoint(scip,*s);
}
extern "C" SCIP_Bool SCIPfrustratedcyclesCaptured(SCIP* scip)
{
   State* s=state(scip);
   return s && s->model;
}
extern "C" SCIP_Bool SCIPfrustratedcyclesBasicPowers(SCIP* scip)
{
   SCIP_SEPA* sepa=scip->set->projectionsepa;
   State* s=sepa ? reinterpret_cast<State*>(SCIPsepaGetData(sepa)) : nullptr;
   return s && active(*s) && s->mode.bounds;
}
extern "C" SCIP_Bool SCIPfrustratedcyclesRefreshPrice(SCIP* scip, SCIP_SOL* sol)
{
   // One fresh dot at admission bounds the actual price's rounding error.
   // Incremental caches can retain an error from arbitrary trial values.
   SCIP_SEPA* sepa=scip->set->projectionsepa;
   State* s=sepa ? reinterpret_cast<State*>(SCIPsepaGetData(sepa)) : nullptr;
   if( !s || !active(*s) || !s->mode.bounds || SCIPsolIsExact(sol) ) return TRUE;
   // After an arithmetic refusal every later admission, also in a resumed solve, stops the solve again.
   if(s->runtimefailed) { SCIP_CALL_ABORT(SCIPinterruptSolve(scip)); return FALSE; }
   try {checkPlatform();}
   catch(const Refusal& reason)
   {
      s->runtimefailed=true;
      SCIPinfoMessage(scip,nullptr,"frustratedcycles arithmetic refusal at admission: %s\n",reason.what());
      SCIP_CALL_ABORT(SCIPinterruptSolve(scip));
      return FALSE;
   }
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
   return TRUE;
}
extern "C" SCIP_RETCODE SCIPfrustratedcyclesRecordFactor(SCIP* scip, SCIP_VAR* auxiliary,
   SCIP_VAR* factor, SCIP_VAR** partners, SCIP_Real* coefficients, int n,
   SCIP_Real lower, SCIP_Real upper, SCIP_CONS** rows)
{
   State* s=state(scip);
   if( !s || !s->mode.enabled || !s->model ) return SCIP_OKAY;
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
   if( !s || !active(*s) ) return SCIP_OKAY;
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
   SCIP_CALL( SCIPincludeSepaBasic(scip,&sepa,"frustratedcycles","certified frustrated-cycle bounds and rows",-10001,0,1.0,FALSE,TRUE,separate,nullptr,reinterpret_cast<SCIP_SEPADATA*>(s)) );
   SCIP_CALL( SCIPsetKeepSepaProjection(scip->set,sepa,prioritysorted,namesorted) );
   SCIP_CALL( SCIPsetSepaInit(scip,sepa,initialize) );
   SCIP_CALL( SCIPsetSepaExit(scip,sepa,deinitialize) );
   SCIP_CALL( SCIPsetSepaFree(scip,sepa,destroy) );
   SCIP_CALL( SCIPsetSepaInitsol(scip,sepa,startsolving) );
   SCIP_CALL( SCIPsetSepaExitsol(scip,sepa,stopsolving) );
   SCIP_CALL( SCIPincludeEventhdlrBasic(scip,&s->events,"frustratedcycles","root certificate publication",focus,nullptr) );
   SCIP_CALL( SCIPaddBoolParam(scip,"separating/frustratedcycles/bounds","diagnostic independent floor (can flatten carrier LPs); fixed while the problem is transformed",&s->params.bounds,TRUE,FALSE,nullptr,nullptr) );
   SCIP_CALL( SCIPaddBoolParam(scip,"separating/frustratedcycles/outsidetree","publish the independent floor outside the tree, for the reported dual bound and the closing test only; fixed while the problem is transformed",&s->params.outsidetree,FALSE,FALSE,nullptr,nullptr) );
   SCIP_CALL( SCIPaddBoolParam(scip,"separating/frustratedcycles/cuts","add verified cycle rows; fixed while the problem is transformed",&s->params.cuts,TRUE,TRUE,nullptr,nullptr) );
   SCIP_CALL( SCIPaddBoolParam(scip,"separating/frustratedcycles/enabled","enable certified frustrated-cycle bounds and rows; fixed while the problem is transformed, whose tolerances must not change after a floor is published",&s->params.enabled,FALSE,FALSE,nullptr,nullptr) );
   return SCIP_OKAY;
}
