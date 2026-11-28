/* Checks of SCIPpublishLowerbound(): a lower bound published outside the tree leaves the search unchanged, is
 * reported as the dual bound and gap, rounded outward, and closes the search once the cutoff bound reaches it.
 */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/struct_prob.h"
#include "scip/struct_scip.h"
#include "scip/struct_set.h"
#include "scip/struct_stat.h"
#include <algorithm>
#include <cfloat>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <stdexcept>
#include <string>
#include <thread>

static int checks = 0;
#define CHECK( c )                                                                                                     \
   do                                                                                                                  \
   {                                                                                                                   \
      ++checks;                                                                                                        \
      if( !( c ) )                                                                                                     \
         throw std::runtime_error( "failed: " #c );                                                                    \
   } while( false )
static void call( SCIP_RETCODE rc )
{
   if( rc != SCIP_OKAY )
      throw std::runtime_error( "SCIP call failed" );
}

/* When to publish. AtRoot: when the root is branched, as the features do. AtCutoff: when a node is branched while
 * open nodes exist and the incumbent's cutoff bound is at most the published bound, so that publishing closes the
 * search. AtOptimum: when a node is branched while open nodes exist and the incumbent is optimal. */
enum class When
{
   AtRoot,
   AtCutoff,
   AtOptimum
};

/* A bound in the original objective space, published in the transformed space. With restart, the run that
 * publishes then restarts; at the root of the next run, before anything is published again, the reported bound and
 * the primal-dual integral are read. */
struct Publication
{
   double value;
   When when = When::AtRoot;
   double nudge = 0; // added to the transformed value, to give it bits below the offsets' last place
   double optimum = 0; // for AtOptimum
   bool transformed = false; // value is in the transformed space
   bool restart = false;
   bool lowerinfinity = false; // lower SCIP's infinity below the bound's magnitude through the restart
   bool published = false;
   int run = 0; // the run that published
   SCIP_RETCODE retcode = SCIP_OKAY;
   double internal = 0;
   long long openatpublication = 0;
   // restart readings: integral and time when the restart is requested, and at the second run's root
   double integral1 = 0, time1 = 0, integral2 = 0, time2 = 0, gappublished = 0, gaptree = 0;
   double reported2 = 0, dual2 = 0;
   bool cleared2 = false; // no published bound is held at the next run's root
   bool read2 = false, waited = false;
};

/* the gap of SCIP's primal-dual integral, in percent */
static double integralGap( double primal, double dual )
{
   if( primal == dual )
      return 0;
   if( primal * dual <= 0 )
      return 100;
   return 100 * std::abs( primal - dual ) / std::max( std::abs( primal ), std::abs( dual ) );
}

static SCIP_DECL_EVENTEXEC( publishBound )
{
   auto p = reinterpret_cast<Publication *>( SCIPeventhdlrGetData( eventhdlr ) );
   (void)eventdata;
   if( SCIPeventGetType( event ) == SCIP_EVENTTYPE_NODEFOCUSED )
   {
      if( p->restart && p->published && !p->read2 && SCIPgetNRuns( scip ) == p->run + 1 && SCIPgetDepth( scip ) == 0 )
      {
         if( p->lowerinfinity )
            scip->set->num_infinity = SCIP_DEFAULT_INFINITY;
         p->read2 = true;
         p->cleared2 = !scip->stat->haspublishedbound;
         p->reported2 = SCIPgetReportedDualbound( scip );
         p->dual2 = SCIPgetDualbound( scip );
         p->integral2 = SCIPgetPrimalDualIntegral( scip );
         p->time2 = SCIPgetSolvingTime( scip );
      }
      return SCIP_OKAY;
   }
   if( p->published )
      return SCIP_OKAY;
   double internal = ( p->transformed ? p->value : SCIPtransformObj( scip, p->value ) ) + p->nudge;
   if( p->when == When::AtRoot && SCIPgetDepth( scip ) != 0 )
      return SCIP_OKAY;
   if( p->when == When::AtCutoff
       && ( SCIPgetNSols( scip ) == 0 || SCIPgetNNodesLeft( scip ) == 0 || !SCIPisGE( scip, internal, SCIPgetCutoffbound( scip ) ) ) )
      return SCIP_OKAY;
   if( p->when == When::AtOptimum
       && ( SCIPgetNSols( scip ) == 0 || SCIPgetNNodesLeft( scip ) == 0 || SCIPgetPrimalbound( scip ) != p->optimum ) )
      return SCIP_OKAY;
   p->published = true;
   p->run = SCIPgetNRuns( scip );
   p->internal = internal;
   p->openatpublication = SCIPgetNNodesLeft( scip );
   p->retcode = SCIPpublishLowerbound( scip, internal );
   if( p->restart && p->retcode == SCIP_OKAY )
   {
      p->gappublished = integralGap( SCIPgetPrimalbound( scip ), SCIPgetReportedDualbound( scip ) );
      p->gaptree = integralGap( SCIPgetPrimalbound( scip ), SCIPgetDualbound( scip ) );
      p->integral1 = SCIPgetPrimalDualIntegral( scip );
      p->time1 = SCIPgetSolvingTime( scip );
      if( p->lowerinfinity )
         scip->set->num_infinity = 1e10;
      p->retcode = SCIPrestartSolve( scip );
   }
   return SCIP_OKAY;
}
/* The presolving after the restart, before SCIP updates the integral, waits, so that this time dominates the
 * integral's increment over the restart. */
static SCIP_DECL_PRESOLINITPRE( waitAfterRestart )
{
   auto p = reinterpret_cast<Publication *>( SCIPpresolGetData( presol ) );
   if( p->restart && p->published && !p->waited && SCIPgetNRuns( scip ) == p->run + 1 )
   {
      p->waited = true;
      std::this_thread::sleep_for( std::chrono::milliseconds( 300 ) );
   }
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLEXEC( presolveNothing )
{
   (void)scip, (void)presol, (void)nrounds, (void)presoltiming, (void)nnewfixedvars, (void)nnewaggrvars,
      (void)nnewchgvartypes, (void)nnewchgbds, (void)nnewholes, (void)nnewdelconss, (void)nnewaddconss,
      (void)nnewupgdconss, (void)nnewchgcoefs, (void)nnewchgsides, (void)nfixedvars, (void)naggrvars,
      (void)nchgvartypes, (void)nchgbds, (void)naddholes, (void)ndelconss, (void)naddconss, (void)nupgdconss,
      (void)nchgcoefs, (void)nchgsides;
   *result = SCIP_DIDNOTRUN;
   return SCIP_OKAY;
}

static SCIP_DECL_EVENTINIT( catchEvents )
{
   SCIP_CALL( SCIPcatchEvent( scip, SCIP_EVENTTYPE_NODEBRANCHED | SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, nullptr ) );
   return SCIP_OKAY;
}

struct Setup
{
   long long nodelimit = -1;
   bool maximize = false;
   double origoffset = 0;   // offset of the original objective
   double fixedobjective = 0; // objective of a variable fixed to 1, which presolve moves to the transformed offset
   bool presolve = false;
   bool heuristics = false;
   double absgap = 0; // limits/absgap
   double gap = 0; // limits/gap
};

struct Result
{
   SCIP_STATUS status;
   double primal, dual, reported, gap, reportedgap;
   double upper, lower; // SCIPgetUpperbound() and SCIPgetLowerbound(), transformed
   long long nodes, lpiterations;
   double objscale, transoffset, origoffset;
   int nruns;
};

/* A multi-knapsack that needs a branch-and-bound tree: cuts are off, presolve and heuristics are off by default.
 * Minimizing, the objective is the negative profit; maximizing, the profit. */
static Result solve( Publication *publication, const Setup &setup = Setup() )
{
   SCIP *scip = nullptr;
   call( SCIPcreate( &scip ) );
   call( SCIPincludeDefaultPlugins( scip ) );
   SCIPsetMessagehdlrQuiet( scip, TRUE );
   if( publication != nullptr )
   {
      SCIP_EVENTHDLR *h = nullptr;
      call( SCIPincludeEventhdlrBasic( scip, &h, "publication", "publishes a lower bound", publishBound,
                                       reinterpret_cast<SCIP_EVENTHDLRDATA *>( publication ) ) );
      call( SCIPsetEventhdlrInit( scip, h, catchEvents ) );
      SCIP_PRESOL *presol = nullptr;
      call( SCIPincludePresolBasic( scip, &presol, "wait", "waits in the presolving after a restart", 0, -1,
                                    SCIP_PRESOLTIMING_FAST, presolveNothing,
                                    reinterpret_cast<SCIP_PRESOLDATA *>( publication ) ) );
      call( SCIPsetPresolInitpre( scip, presol, waitAfterRestart ) );
   }
   if( !setup.presolve )
      call( SCIPsetIntParam( scip, "presolving/maxrounds", 0 ) );
   call( SCIPsetIntParam( scip, "separating/maxroundsroot", 0 ) );
   call( SCIPsetIntParam( scip, "separating/maxrounds", 0 ) );
   if( !setup.heuristics )
      call( SCIPsetHeuristics( scip, SCIP_PARAMSETTING_OFF, TRUE ) );
   call( SCIPsetLongintParam( scip, "limits/nodes", setup.nodelimit ) );
   call( SCIPsetRealParam( scip, "limits/absgap", setup.absgap ) );
   call( SCIPsetRealParam( scip, "limits/gap", setup.gap ) );
   call( SCIPcreateProbBasic( scip, "multiknapsack" ) );
   if( setup.maximize )
      call( SCIPsetObjsense( scip, SCIP_OBJSENSE_MAXIMIZE ) );
   if( setup.origoffset != 0 )
      call( SCIPaddOrigObjoffset( scip, setup.origoffset ) );
   const int n = 50, m = 3;
   SCIP_VAR *x[n];
   unsigned state = 12345u;
   auto next = [&state]() {
      state = state * 1103515245u + 12345u;
      return int( ( state >> 16 ) % 61 ) + 20;
   };
   double weight[m][n], total[m] = { 0, 0, 0 };
   for( int j = 0; j < n; ++j )
   {
      double profit = next();
      for( int i = 0; i < m; ++i )
      {
         weight[i][j] = next();
         total[i] += weight[i][j];
      }
      std::string name = "x" + std::to_string( j );
      call( SCIPcreateVarBasic( scip, &x[j], name.c_str(), 0, 1, setup.maximize ? profit : -profit,
                                SCIP_VARTYPE_BINARY ) );
      call( SCIPaddVar( scip, x[j] ) );
   }
   SCIP_VAR *fixed = nullptr;
   if( setup.fixedobjective != 0 )
   {
      call( SCIPcreateVarBasic( scip, &fixed, "fixed", 1, 1, setup.fixedobjective, SCIP_VARTYPE_CONTINUOUS ) );
      call( SCIPaddVar( scip, fixed ) );
   }
   for( int i = 0; i < m; ++i )
   {
      SCIP_CONS *c = nullptr;
      std::string name = "capacity" + std::to_string( i );
      call( SCIPcreateConsBasicLinear( scip, &c, name.c_str(), n, x, weight[i], -SCIPinfinity( scip ),
                                       std::floor( total[i] / 2 ) ) );
      call( SCIPaddCons( scip, c ) );
      call( SCIPreleaseCons( scip, &c ) );
   }
   call( SCIPsolve( scip ) );
   Result r{ SCIPgetStatus( scip ),
             SCIPgetPrimalbound( scip ),
             SCIPgetDualbound( scip ),
             SCIPgetReportedDualbound( scip ),
             SCIPgetGap( scip ),
             SCIPgetReportedGap( scip ),
             SCIPgetUpperbound( scip ),
             SCIPgetLowerbound( scip ),
             SCIPgetNTotalNodes( scip ),
             SCIPgetNLPIterations( scip ),
             SCIPgetTransObjscale( scip ),
             SCIPgetTransObjoffset( scip ),
             SCIPgetOrigObjoffset( scip ),
             SCIPgetNRuns( scip ) };
   for( int j = 0; j < n; ++j )
      call( SCIPreleaseVar( scip, &x[j] ) );
   if( fixed != nullptr )
      call( SCIPreleaseVar( scip, &fixed ) );
   call( SCIPfree( &scip ) );
   return r;
}

/* The published bound in the original space, in extended precision: SCIP's conversion to the original space. */
static long double exactExternal( const Result &r, const Publication &p, bool maximize )
{
   long double v = (long double)r.objscale * ( (long double)p.internal + (long double)r.transoffset );
   return ( maximize ? -v : v ) + (long double)r.origoffset;
}

/* Publishes, with a node limit, a bound just past the optimum and checks that the reported bound is that bound,
 * rounded outward by little. */
static void checkReported( const Setup &setup, double optimum, double distance, double nudge = 0 )
{
   Setup limited = setup;
   limited.nodelimit = 3;
   Result base = solve( nullptr, limited );
   Publication p{ setup.maximize ? optimum + distance : optimum - distance };
   p.nudge = nudge;
   Result r = solve( &p, limited );
   CHECK( p.published && p.retcode == SCIP_OKAY );
   CHECK( r.status == SCIP_STATUS_NODELIMIT && r.nodes == base.nodes && r.lpiterations == base.lpiterations );
   CHECK( r.dual == base.dual && ( setup.maximize ? base.dual > p.value : base.dual < p.value ) );
   long double exact = exactExternal( r, p, setup.maximize );
   long double outward = setup.maximize ? (long double)r.reported - exact : exact - (long double)r.reported;
   CHECK( outward >= 0 && outward <= 1e-14L * ( 1e3 + std::abs( setup.origoffset ) + std::abs( setup.fixedobjective ) ) );
   CHECK( r.reportedgap < r.gap );
}

/* At the root, first tries to publish NaN, which must be refused and leave nothing published. Then publishes three
 * minimal subnormals and reads the reported bound with the transformed scale set to 1/2 and zero offsets. The exact
 * original value is 1.5 minimal subnormals; binary64 rounds the plain conversion to 2, and a relative margin
 * underflows to zero. */
static double subnormalReported = 0;
static bool subnormalRead = false;
static SCIP_RETCODE nanRetcode = SCIP_OKAY;
static bool nanPublished = true;
static SCIP_DECL_EVENTEXEC( publishSubnormal )
{
   (void)eventhdlr, (void)event, (void)eventdata;
   if( subnormalRead || SCIPgetDepth( scip ) != 0 )
      return SCIP_OKAY;
   subnormalRead = true;
   nanRetcode = SCIPpublishLowerbound( scip, std::nan( "" ) );
   nanPublished = scip->stat->haspublishedbound;
   SCIP_CALL( SCIPpublishLowerbound( scip, 3 * DBL_TRUE_MIN ) );
   double scale = scip->transprob->objscale;
   scip->transprob->objscale = 0.5;
   subnormalReported = SCIPgetReportedDualbound( scip );
   scip->transprob->objscale = scale;
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT( catchFocus )
{
   SCIP_CALL( SCIPcatchEvent( scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, nullptr ) );
   return SCIP_OKAY;
}
static void checkSubnormal()
{
   SCIP *scip = nullptr;
   call( SCIPcreate( &scip ) );
   call( SCIPincludeDefaultPlugins( scip ) );
   SCIPsetMessagehdlrQuiet( scip, TRUE );
   SCIP_EVENTHDLR *h = nullptr;
   call( SCIPincludeEventhdlrBasic( scip, &h, "subnormal", "publishes a subnormal bound", publishSubnormal, nullptr ) );
   call( SCIPsetEventhdlrInit( scip, h, catchFocus ) );
   call( SCIPsetIntParam( scip, "presolving/maxrounds", 0 ) );
   call( SCIPsetHeuristics( scip, SCIP_PARAMSETTING_OFF, TRUE ) );
   call( SCIPcreateProbBasic( scip, "subnormal" ) );
   SCIP_VAR *x = nullptr;
   call( SCIPcreateVarBasic( scip, &x, "x", 1, 2, 1, SCIP_VARTYPE_CONTINUOUS ) ); // optimum 1: the bound is valid
   call( SCIPaddVar( scip, x ) );
   call( SCIPsolve( scip ) );
   CHECK( subnormalRead && SCIPgetTransObjoffset( scip ) == 0 && SCIPgetOrigObjoffset( scip ) == 0 );
   CHECK( SCIPgetStatus( scip ) == SCIP_STATUS_OPTIMAL && SCIPgetPrimalbound( scip ) == 1 );
   CHECK( nanRetcode == SCIP_INVALIDDATA && !nanPublished );
   // exact: 1.5 minimal subnormals; the bound is published, not declined
   CHECK( std::isfinite( subnormalReported ) && subnormalReported > -1 && 2 * subnormalReported <= 3 * DBL_TRUE_MIN );
   call( SCIPreleaseVar( scip, &x ) );
   call( SCIPfree( &scip ) );
}

int main()
{
   try
   {
      Result base = solve( nullptr );
      CHECK( base.status == SCIP_STATUS_OPTIMAL );
      CHECK( base.nodes > 10 );
      double optimum = base.primal; // minimization: transformed and original values agree

      // A valid bound below the optimum changes no node, LP or incumbent.
      Publication below{ optimum - 5 };
      Result r = solve( &below );
      CHECK( below.published && below.retcode == SCIP_OKAY );
      CHECK( r.status == SCIP_STATUS_OPTIMAL && r.primal == optimum );
      CHECK( r.nodes == base.nodes && r.lpiterations == base.lpiterations );

      // Stopped early, SCIP keeps its own dual bound and reports the larger published one.
      Setup limited;
      limited.nodelimit = 3;
      Result baselimited = solve( nullptr, limited );
      Publication lim{ optimum - 5 };
      r = solve( &lim, limited );
      CHECK( r.status == SCIP_STATUS_NODELIMIT && baselimited.status == SCIP_STATUS_NODELIMIT );
      CHECK( baselimited.dual < optimum - 5 );
      CHECK( r.nodes == baselimited.nodes && r.lpiterations == baselimited.lpiterations );
      CHECK( r.primal == baselimited.primal && r.dual == baselimited.dual );
      CHECK( r.reported <= optimum - 5 && r.reported > optimum - 5 - 1e-11 );
      CHECK( baselimited.reported == baselimited.dual && baselimited.reportedgap == baselimited.gap );
      CHECK( r.reportedgap < r.gap );

      // A bound equal to the optimum, published at the root, closes the search as soon as an optimal incumbent is
      // found.
      Publication tight{ optimum };
      r = solve( &tight );
      CHECK( tight.published && tight.retcode == SCIP_OKAY );
      CHECK( r.status == SCIP_STATUS_OPTIMAL && r.primal == optimum && r.dual == optimum );
      CHECK( r.nodes < base.nodes );
      long long closednodes = r.nodes;

      // The same bound, published while branching a node with open children after an optimal incumbent was found,
      // closes the search before the next node, outside the event processing.
      Publication atcutoff{ optimum, When::AtCutoff };
      r = solve( &atcutoff );
      CHECK( atcutoff.published && atcutoff.retcode == SCIP_OKAY && atcutoff.openatpublication > 0 );
      CHECK( r.status == SCIP_STATUS_OPTIMAL && r.primal == optimum && r.dual == optimum );
      CHECK( r.nodes < base.nodes );

      // Maximization: the reported bound is the published bound in the original space, rounded upward.
      Setup maximize;
      maximize.maximize = true;
      Result basemax = solve( nullptr, maximize );
      CHECK( basemax.status == SCIP_STATUS_OPTIMAL && basemax.primal == -optimum );
      checkReported( maximize, -optimum, 5 );

      // Offsets that cancel: the original offset and the transformed offset (a fixed variable's objective) are
      // large and of opposite signs, so the plain conversion can round inward; the reported bound is outward in
      // both senses.
      for( bool sense : { false, true } )
      {
         Setup offsets;
         offsets.maximize = sense;
         offsets.origoffset = 1e9 + 0.3;
         offsets.fixedobjective = -1e9 - 0.1;
         offsets.presolve = true;
         Result baseoffsets = solve( nullptr, offsets );
         CHECK( baseoffsets.status == SCIP_STATUS_OPTIMAL );
         CHECK( baseoffsets.transoffset != 0 );
         for( int k = 1; k <= 6; ++k )
            checkReported( offsets, baseoffsets.primal, 0.1, k * 1e-5 / 7 );
      }

      // A restart discards the published bound: at the next run's root, before anything is published again, the
      // reported bound is SCIP's own, and the presolving after the restart is integrated with SCIP's own gap.
      // Presolving stays off: with it, SCIP's own gap after a restart can mix two transformed objective spaces.
      Setup restart;
      restart.heuristics = true;
      Publication restarted{ optimum - 1.5, When::AtOptimum };
      restarted.optimum = optimum;
      restarted.restart = true;
      r = solve( &restarted, restart );
      CHECK( restarted.published && restarted.retcode == SCIP_OKAY && restarted.waited && restarted.read2 );
      CHECK( r.status == SCIP_STATUS_OPTIMAL && r.primal == optimum && r.nruns > restarted.run );
      CHECK( restarted.reported2 == restarted.dual2 );
      CHECK( restarted.gaptree > 2 * restarted.gappublished );
      double meangap = ( restarted.integral2 - restarted.integral1 ) / ( restarted.time2 - restarted.time1 );
      CHECK( meangap > 0.5 * ( restarted.gappublished + restarted.gaptree ) );

      // A restart discards the published bound whatever SCIP's infinity is: lowered below the bound's magnitude
      // through the restart and raised again at the next run's root, it leaves no bound behind. The threshold is set
      // directly, because the parameter numerics/infinity aborts in a thread-safe debug build. The bound is held
      // internally only: a stale bound could only show if it were above SCIP's own bound, which needs objective
      // values beyond the smallest allowed infinity, 1e10.
      Publication large{ -5e10 };
      large.restart = true;
      large.lowerinfinity = true;
      r = solve( &large, restart );
      CHECK( large.published && large.retcode == SCIP_OKAY && large.read2 );
      CHECK( r.status == SCIP_STATUS_OPTIMAL && r.primal == optimum && r.nruns > large.run );
      CHECK( large.cleared2 && large.reported2 == large.dual2 );

      // Gap limits with large offsets, in both senses: none; an original offset of 2^65 alone; and an original
      // offset and the objective of a variable fixed to 1 (moved into the transformed offset by presolve) of 2^65 and
      // -2^65, or -2^65 and 2^65, which cancel. An ulp of the original values is then 8192, so distinct incumbents
      // can have equal original values; results are compared on the transformed upper bound.
      const double big = std::ldexp( 1.0, 65 );
      const double offsets[4][2] = { { 0, 0 }, { big, 0 }, { big, -big }, { -big, big } };
      for( bool sense : { false, true } )
         for( const auto &offset : offsets )
         {
            Setup setup;
            setup.maximize = sense;
            setup.origoffset = offset[0];
            setup.fixedobjective = offset[1];
            setup.presolve = offset[1] != 0;

            // The absolute gap limit counts the published bound. Published at the root 1.5 below the optimum, the
            // bound stays below the cutoff bound (the objective is integral, so the cutoff bound is the incumbent
            // minus 1) and does not close the search. It stops the search at a limit just above that gap, once the
            // incumbent is optimal; at a limit just below it, the search runs as without the bound. The gap is
            // computed without the offsets. (Taken as the difference of the original primal and reported dual
            // values, it vanished, and the search stopped at the root.)
            Setup above = setup, below = setup;
            above.absgap = 1.5 + 1e-3;
            below.absgap = 1.5 - 1e-3;
            Result controlabove = solve( nullptr, above ), controlbelow = solve( nullptr, below );
            CHECK( controlabove.status == SCIP_STATUS_OPTIMAL && controlabove.objscale == 1 );
            const double transoptimum = controlabove.upper;
            Publication hit{ transoptimum - 1.5 }, refused{ transoptimum - 1.5 };
            hit.transformed = refused.transformed = true;
            Result rhit = solve( &hit, above ), rrefused = solve( &refused, below );
            CHECK( hit.published && hit.retcode == SCIP_OKAY && refused.published && refused.retcode == SCIP_OKAY );
            CHECK( rhit.status == SCIP_STATUS_GAPLIMIT && rhit.nodes < controlabove.nodes );
            CHECK( rhit.upper == transoptimum );
            CHECK( rrefused.status == controlbelow.status && rrefused.nodes == controlbelow.nodes );
            CHECK( rrefused.lpiterations == controlbelow.lpiterations && rrefused.upper == controlbelow.upper );

            // The relative gap limit, without and with a bound published 23.5 below the optimum, a relative gap of
            // over 1%. With cancelling offsets, both original bounds rounded to zero and the search stopped at the
            // root with a reported gap of zero. A stop by the gap limit must hold the limit in exact arithmetic: the
            // offsets cancel exactly, so the original value of a transformed value x is +-x. With the offset 2^65
            // alone, the relative gap is below 1e-15 at once, and the search stops at the root.
            const double net = ( sense ? -1.0 : 1.0 ) * controlabove.transoffset + controlabove.origoffset;
            for( bool publish : { false, true } )
            {
               Setup relative = setup;
               relative.gap = 1e-3;
               Publication floor{ transoptimum - 23.5 };
               floor.transformed = true;
               Result r = solve( publish ? &floor : nullptr, relative );
               double lower = publish ? std::max( r.lower, std::min( floor.internal, r.upper ) ) : r.lower;
               CHECK( !publish || ( floor.published && floor.retcode == SCIP_OKAY ) );
               if( offset[0] != 0 && offset[1] == 0 )
               {
                  CHECK( r.status == SCIP_STATUS_GAPLIMIT && r.nodes == 1 );
                  continue;
               }
               CHECK( net == 0 );
               CHECK( r.status == SCIP_STATUS_OPTIMAL || r.status == SCIP_STATUS_GAPLIMIT );
               CHECK( r.status == SCIP_STATUS_OPTIMAL
                      || r.upper - lower < 1e-3 * std::min( std::abs( r.upper ), std::abs( lower ) ) );
            }

            // The relative gap limit still stops the search where the exact gap is below it.
            if( offset[0] == 0 || offset[1] != 0 )
            {
               Setup wide = setup;
               wide.gap = 0.05;
               Result r = solve( nullptr, wide );
               CHECK( r.status == SCIP_STATUS_GAPLIMIT && r.nodes < controlabove.nodes );
               CHECK( r.upper - r.lower < 0.05 * std::min( std::abs( r.upper ), std::abs( r.lower ) ) );
            }
         }

      // Outward per operation, also where the conversion underflows.
      checkSubnormal();

      std::printf( "published-bound checks passed: %d (nodes %lld, closed after %lld, restart gaps %.3g%% published, "
                   "%.3g%% tree, mean after the restart %.3g%%)\n",
                   checks, base.nodes, closednodes, restarted.gappublished, restarted.gaptree, meangap );
      return 0;
   }
   catch( const std::exception &e )
   {
      std::fprintf( stderr, "%s\n", e.what() );
      return 1;
   }
}
