/* Native acceptance tests; include the adapter to test its private gate. */
#include "scip/sepa_neighborhoodtours.cpp"
#include "scip/scipdefplugins.h"
#include "scip/struct_event.h"
#include "scip/pub_heur.h"
#include "scip/pub_tree.h"
#include "scip/pub_presol.h"
#include <iostream>
#include <sstream>
#include <cstdlib>
#include <new>

// Fail oversized C++ allocations only while testing the row gate. SCIP's
// fixture storage is allocated before this guard is armed.
static bool rejectlargeallocation = false;
void *operator new( std::size_t size )
{
   if( rejectlargeallocation && size > 131072 )
      throw std::bad_alloc();
   void *p = std::malloc( size ? size : 1 );
   if( !p )
      throw std::bad_alloc();
   return p;
}
void operator delete( void *p ) noexcept
{
   std::free( p );
}
void operator delete( void *p, std::size_t ) noexcept
{
   std::free( p );
}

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
static void row( SCIP *s, const std::string &text )
{
   SCIP_CONS *c = nullptr;
   SCIP_Bool ok = FALSE;
   call( SCIPparseCons( s, &c, text.c_str(), TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &ok ) );
   CHECK( ok );
   call( SCIPaddCons( s, c ) );
   call( SCIPreleaseCons( s, &c ) );
}
static SCIP *model( int a = -1, int b = -1, bool gcd = false, bool permute = false )
{
   SCIP *s = nullptr;
   call( SCIPcreate( &s ) );
   call( SCIPincludeDefaultPlugins( s ) );
   SCIPsetMessagehdlrQuiet( s, TRUE );
   call( SCIPcreateProbBasic( s, "geometric test" ) );
   std::vector<std::array<int, 2>> edges;
   for( int i = 0; i < 4; ++i )
      for( int j = i + 1; j < 4; ++j )
         edges.push_back( { i, j } );
   if( a >= 0 )
   {
      edges.push_back( { a, b } );
      if( a != b )
         edges.push_back( a < b ? std::array<int, 2>{ 2, 3 } : std::array<int, 2>{ 3, 2 } );
   }
   int dimension = permute ? 2 : 1;
   for( int i = 0; i < 4; ++i )
      for( int k = 0; k < dimension; ++k )
      {
         int coord = permute && i % 2 ? dimension - 1 - k : k;
         std::string name = "p" + std::to_string( i ) + "_" + std::to_string( coord );
         SCIP_VAR *v = nullptr;
         call( SCIPcreateVarBasic( s, &v, name.c_str(), -2, 40, 0, SCIP_VARTYPE_CONTINUOUS ) );
         call( SCIPaddVar( s, v ) );
         call( SCIPreleaseVar( s, &v ) );
      }
   for( std::size_t k = 0; k < edges.size(); ++k )
   {
      SCIP_VAR *v = nullptr;
      std::string name = "y" + std::to_string( k );
      call( SCIPcreateVarBasic( s, &v, name.c_str(), 0, 1, 0, SCIP_VARTYPE_BINARY ) );
      call( SCIPaddVar( s, v ) );
      call( SCIPreleaseVar( s, &v ) );
   }
   SCIP_VAR *v = nullptr;
   call( SCIPcreateVarBasic( s, &v, "t", 0, 1000, 1, SCIP_VARTYPE_CONTINUOUS ) );
   call( SCIPaddVar( s, v ) );
   call( SCIPreleaseVar( s, &v ) );
   for( int i = 0; i < 4; ++i )
   {
      std::ostringstream region, degree;
      region << "[nonlinear] <r" << i << ">: ";
      degree << "[linear] <d" << i << ">: ";
      for( int k = 0; k < dimension; ++k )
      {
         if( k )
            region << "+";
         region << "(<p" << i << "_" << k << ">-" << ( k ? i : 10 * i ) << ")^2";
      }
      region << " <= 1;";
      row( s, region.str() );
      bool first = true;
      for( std::size_t e = 0; e < edges.size(); ++e )
         if( edges[e][0] == i || edges[e][1] == i )
         {
            if( !first )
               degree << "+";
            first = false;
            degree << ( gcd ? 2 : 1 ) << "<y" << e << ">";
         }
      degree << " == " << ( gcd ? 4 : 2 ) << ";";
      row( s, degree.str() );
   }
   std::ostringstream objective;
   objective << "[nonlinear] <objective>: ";
   for( std::size_t e = 0; e < edges.size(); ++e )
   {
      if( e )
         objective << "+";
      objective << "<y" << e << ">*(";
      for( int k = 0; k < dimension; ++k )
      {
         if( k )
            objective << "+";
         objective << "(<p" << edges[e][0] << "_" << k << ">-<p" << edges[e][1] << "_" << k << ">)^2";
      }
      objective << ")^0.5";
   }
   objective << "-<t> <= 0;";
   row( s, objective.str() );
   return s;
}
static bool refused( SCIP *s )
{
   try
   {
      Capture c( s );
   }
   catch( const Refusal & )
   {
      return true;
   }
   return false;
}

/** Observe the real solve without adding cuts, solutions or bounds. */
struct PublicationObservation
{
   int separationcalls = 0;
   int heuristiccalls = 0;
   int branchcalls = 0;
   int children = 0;
   int filter = -1;
   bool premature = false;
   bool actedatbranch = false;
   bool childbounds = true;
};
static void observeBeforePublication( SCIP *scip, PublicationObservation *observation )
{
   auto data = toursData( SCIPfindSepa( scip, "neighborhoodtours" ) );
   observation->premature |= data->acted || data->lastrun >= 0 || data->publicationlpiterations >= 0;
}
static SCIP_DECL_SEPAEXECLP( observeSeparation )
{
   if( SCIPgetDepth( scip ) == 0 )
   {
      auto observation = reinterpret_cast<PublicationObservation *>( SCIPsepaGetData( sepa ) );
      ++observation->separationcalls;
      observeBeforePublication( scip, observation );
   }
   *result = SCIP_DIDNOTFIND;
   return SCIP_OKAY;
}
static SCIP_DECL_HEUREXEC( observeHeuristics )
{
   if( SCIPgetDepth( scip ) == 0 )
   {
      auto observation = reinterpret_cast<PublicationObservation *>( SCIPheurGetData( heur ) );
      ++observation->heuristiccalls;
      observeBeforePublication( scip, observation );
   }
   *result = SCIP_DIDNOTFIND;
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXEC( observeBranching )
{
   if( SCIPgetDepth( scip ) == 0 )
   {
      auto observation = reinterpret_cast<PublicationObservation *>( SCIPeventhdlrGetData( eventhdlr ) );
      ++observation->branchcalls;
      auto data = toursData( SCIPfindSepa( scip, "neighborhoodtours" ) );
      observation->actedatbranch = data->acted;
      if( data->acted )
      {
         SCIP_NODE **children = nullptr;
         int nchildren = 0;
         SCIP_CALL( SCIPgetChildren( scip, &children, &nchildren ) );
         observation->children = nchildren;
         for( int k = 0; k < nchildren; ++k )
            observation->childbounds &=
                SCIPnodeGetLowerbound( children[k] ) >= SCIPgetLocalLowerbound( scip );
      }
   }
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINITSOL( observeInitsol )
{
   auto observation = reinterpret_cast<PublicationObservation *>( SCIPeventhdlrGetData( eventhdlr ) );
   // The producer subscribes in EVENTINIT. Subscribing in EVENTINITSOL puts
   // this observer after it without relying on plugin registration order.
   SCIP_CALL( SCIPcatchEvent( scip, SCIP_EVENTTYPE_NODEBRANCHED, eventhdlr, nullptr, &observation->filter ) );
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXITSOL( observeExitsol )
{
   auto observation = reinterpret_cast<PublicationObservation *>( SCIPeventhdlrGetData( eventhdlr ) );
   SCIP_CALL( SCIPdropEvent( scip, SCIP_EVENTTYPE_NODEBRANCHED, eventhdlr, nullptr, observation->filter ) );
   return SCIP_OKAY;
}
static void observePublication( SCIP *scip, PublicationObservation *observation )
{
   SCIP_SEPA *sepa = nullptr;
   call( SCIPincludeSepaBasic( scip, &sepa, "observe-publication", "observe root separation", 1000000, 1, 1.0,
                               FALSE, FALSE, observeSeparation, nullptr,
                               reinterpret_cast<SCIP_SEPADATA *>( observation ) ) );
   SCIP_HEUR *heur = nullptr;
   call( SCIPincludeHeurBasic( scip, &heur, "observe-publication", "observe root heuristics", 'o', 0, 1, 0, 0,
                               SCIP_HEURTIMING_AFTERLPLOOP, FALSE, observeHeuristics,
                               reinterpret_cast<SCIP_HEURDATA *>( observation ) ) );
   SCIP_EVENTHDLR *eventhdlr = nullptr;
   call( SCIPincludeEventhdlrBasic( scip, &eventhdlr, "observe-publication", "observe root child bounds",
                                    observeBranching, reinterpret_cast<SCIP_EVENTHDLRDATA *>( observation ) ) );
   call( SCIPsetEventhdlrInitsol( scip, eventhdlr, observeInitsol ) );
   call( SCIPsetEventhdlrExitsol( scip, eventhdlr, observeExitsol ) );
}
/** Exercise the full reflection proof with the registered tour handler on/off. */
static void reflectionPresolve( bool enabled, const char *filename = nullptr, double expected = -25.0 )
{
   SCIP *s = nullptr;
   call( SCIPcreate( &s ) );
   call( SCIPincludeDefaultPlugins( s ) );
   SCIPsetMessagehdlrQuiet( s, TRUE );
   if( !SCIPfindSepa( s, "neighborhoodtours" ) )
      call( SCIPincludeSepaNeighborhoodtours( s ) );
   if( filename )
      call( SCIPreadProb( s, filename, nullptr ) );
   else
   {
      call( SCIPcreateProbBasic( s, "wide signed reflection cycle" ) );
      for( int i = 0; i < 26; ++i )
      {
         SCIP_VAR *var = nullptr;
         std::string name = i < 25 ? "b" + std::to_string( i ) : "carrier";
         call( SCIPcreateVarBasic( s, &var, name.c_str(), i < 25 ? 0 : -SCIPinfinity( s ),
                                    i < 25 ? 1 : SCIPinfinity( s ), i < 25 ? 0 : 1,
                                    i < 25 ? SCIP_VARTYPE_BINARY : SCIP_VARTYPE_CONTINUOUS ) );
         call( SCIPaddVar( s, var ) );
         call( SCIPreleaseVar( s, &var ) );
      }
      std::ostringstream expression;
      expression << "[nonlinear] <reflection>: ";
      for( int i = 0; i < 24; ++i )
         expression << ( i ? "+" : "" ) << "(2*<b" << i << ">-1)*(2*<b" << i + 1 << ">-1)";
      expression << "-(2*<b24>-1)*(2*<b0>-1)-<carrier> <= 0;";
      row( s, expression.str() );
   }
   CHECK( SCIPfindPresol( s, "reflectionrescue" ) != nullptr );
   call( SCIPsetBoolParam( s, "presolving/neighborhoodtours/enabled", enabled ) );
   call( SCIPsetIntParam( s, "presolving/maxrestarts", 7 ) );
   // Dual-gap completion, on by default, closes this model before
   // reflection-rescue's presolve proof, which this check needs to run.
   call( SCIPsetBoolParam( s, "constraints/dualgap/enabled", FALSE ) );
   call( SCIPsetRealParam( s, "limits/time", 10 ) );
   call( SCIPsetRealParam( s, "limits/memory", 4096 ) );
   call( SCIPsetIntParam( s, "parallel/maxnthreads", 1 ) );
   call( SCIPsetIntParam( s, "lp/threads", 1 ) );
   call( SCIPtransformProb( s ) );
   auto data = toursData( SCIPfindSepa( s, "neighborhoodtours" ) );
   // EVENTINIT has run, so the enabled handler is already subscribed.
   CHECK( ( data->filter >= 0 ) == enabled );
   CHECK( refused( s ) );
   call( SCIPsolve( s ) );
   CHECK( SCIPpresolGetNChgBds( SCIPfindPresol( s, "reflectionrescue" ) ) > 0 );
   CHECK( SCIPgetStatus( s ) == SCIP_STATUS_OPTIMAL );
   CHECK( SCIPisEQ( s, SCIPgetPrimalbound( s ), expected ) );
   CHECK( SCIPgetNNodes( s ) == 0 );
   CHECK( data->lastrun == -1 && data->publicationlpiterations == -1 );
   CHECK( !data->applicable && !data->acted && !data->restartguard );
   CHECK( data->savedrestarts == -1 );
   int restarts = -1;
   call( SCIPgetIntParam( s, "presolving/maxrestarts", &restarts ) );
   CHECK( restarts == 7 );
   std::cout << "reflection proof tours=" << enabled << " objective=" << SCIPgetPrimalbound( s )
             << " nodes=0 tour_attempts=0 maxrestarts=" << restarts << std::endl;
   call( SCIPfree( &s ) );
}
int main( int argc, char **argv )
{
   if( argc > 1 && std::string( argv[1] ) == "--reflection" )
   {
      for( bool enabled : { false, true } )
      {
         reflectionPresolve( enabled );
         if( argc > 3 )
            reflectionPresolve( enabled, argv[2], std::stod( argv[3] ) );
      }
      std::cout << "reflection/presolve isolation: " << checks << " assertions passed" << std::endl;
      return 0;
   }
   // Optional read-only census mode: parsing/presolve is outside the gate timer.
   if( argc > 1 )
   {
      SCIP *s = nullptr;
      call( SCIPcreate( &s ) );
      call( SCIPincludeDefaultPlugins( s ) );
      SCIPsetMessagehdlrQuiet( s, TRUE );
      auto readcode = SCIPreadProb( s, argv[1], nullptr );
      if( readcode != SCIP_OKAY )
      {
         std::cout << "0 0 native reader refusal " << int( readcode ) << std::endl;
         call( SCIPfree( &s ) );
         return 0;
      }
      call( SCIPsetRealParam( s, "limits/time", 1.0 ) );
      call( SCIPpresolve( s ) );
      auto start = std::chrono::steady_clock::now();
      bool accepted = true;
      std::string reason = "none";
      try
      {
         Capture c( s );
      }
      catch( const Refusal &e )
      {
         accepted = false;
         reason = e.what();
      }
      std::cout << accepted << " " << std::chrono::duration<double>( std::chrono::steady_clock::now() - start ).count()
                << " " << reason << std::endl;
      call( SCIPfree( &s ) );
      return 0;
   }
   for( auto edge : { std::array<int, 2>{ 0, 1 }, { 1, 0 }, { 0, 0 } } )
   {
      SCIP *s = model( edge[0], edge[1] );
      call( SCIPtransformProb( s ) );
      CHECK( refused( s ) );
      call( SCIPfree( &s ) );
   }
   SCIP *s = model();
   call( SCIPtransformProb( s ) );
   Capture c( s );
   auto cert = neighborhoodtours::Search( c.model, 5 ).run();
   double lower = cert.lower - c.objective_allowance;
   CHECK( cert.complete && lower <= 56 && lower > 55.9 );
   SCIP_SOL *sol = nullptr;
   call( SCIPcreateSol( s, &sol, nullptr ) );
   const double p[] = { 1 + 2e-8, 9, 19, 29 };
   for( int i = 0; i < 4; ++i )
      call( SCIPsetSolVal( s, sol, SCIPfindVar( s, ( "p" + std::to_string( i ) + "_0" ).c_str() ), p[i] ) );
   for( int e = 0; e < 6; ++e )
      call( SCIPsetSolVal( s, sol, SCIPfindVar( s, ( "y" + std::to_string( e ) ).c_str() ),
                           ( e == 0 || e == 2 || e == 3 || e == 5 ) ? 1 - 2e-7 : 0 ) );
   double objective = 2 * ( p[3] - p[0] ) * ( 1 - 2e-7 );
   call( SCIPsetSolVal( s, sol, SCIPfindVar( s, "t" ), objective ) );
   SCIP_Bool feasible = FALSE;
   call( SCIPcheckSol( s, sol, TRUE, TRUE, TRUE, TRUE, TRUE, &feasible ) );
   CHECK( feasible );
   CHECK( lower <= objective );
   SCIP_Bool stored = FALSE;
   call( SCIPaddSol( s, sol, &stored ) );
   CHECK( stored );
   bool rejected = false;
   try
   {
      checkPublication( s, objective + 1 );
   }
   catch( const Refusal &e )
   {
      rejected = std::string( e.what() ) == "incumbent below certificate";
   }
   CHECK( rejected );
   // A later incumbent below the published bound is a contract failure; one
   // at the bound is not.
   {
      auto *data = toursData( SCIPfindSepa( s, "neighborhoodtours" ) );
      SCIP_EVENTHDLR *handler = SCIPfindEventhdlr( s, "neighborhoodtours" );
      SCIP_EVENT event;
      event.eventtype = SCIP_EVENTTYPE_BESTSOLFOUND;
      event.data.sol = sol;
      SCIPsetMessagehdlrQuiet( s, TRUE );
      // Published in this run, as publish() records it; the default
      // outside-tree mode audits only the run that published.
      data->audited = true;
      data->lastrun = SCIPgetNRuns( s );
      data->installed = SCIPgetSolTransObj( s, sol );
      CHECK( rootexit( s, handler, &event, nullptr ) == SCIP_OKAY && data->audited );
      data->installed += 1;
      CHECK( rootexit( s, handler, &event, nullptr ) == SCIP_OKAY && !data->audited );
      CHECK( SCIPsolve( s ) == SCIP_INVALIDDATA && SCIPgetStatus( s ) == SCIP_STATUS_UNKNOWN );
   }
   call( SCIPfreeSol( s, &sol ) );
   call( SCIPfree( &s ) );
   // Acceptance settings wider than the derived allowances refuse.
   {
      s = model();
      call( SCIPsetBoolParam( s, "constraints/linear/checkrelmaxabs", TRUE ) );
      call( SCIPtransformProb( s ) );
      CHECK( !SCIPpremiseLPChecks( s ) );
      call( SCIPfree( &s ) );
   }
   // More stored entries than the gate allows must refuse before allocating
   // or converting a coefficient vector, even when columns repeat.
   s = model();
   std::vector<SCIP_VAR *> repeated( 8193, SCIPfindVar( s, "y0" ) );
   SCIP_CONS *oversized = nullptr;
   call( SCIPcreateConsBasicSetcover( s, &oversized, "oversized", int( repeated.size() ), repeated.data() ) );
   call( SCIPaddCons( s, oversized ) );
   call( SCIPreleaseCons( s, &oversized ) );
   call( SCIPtransformProb( s ) );
   rejected = false;
   rejectlargeallocation = true;
   try
   {
      Capture oversizedcapture( s );
   }
   catch( const Refusal &e )
   {
      rejected = std::string( e.what() ) == "row budget";
   }
   catch( ... )
   {
      rejectlargeallocation = false;
      throw;
   }
   rejectlargeallocation = false;
   CHECK( rejected );
   call( SCIPfree( &s ) );
   s = model();
   SCIP_Bool infeasible = FALSE;
   call( SCIPchgVarImplType( s, SCIPfindVar( s, "y0" ), SCIP_IMPLINTTYPE_WEAK, &infeasible ) );
   CHECK( !infeasible );
   call( SCIPtransformProb( s ) );
   CHECK( refused( s ) );
   call( SCIPfree( &s ) );
   // Unchecked relaxation/conflict rows are never feasibility premises.
   s = model();
   SCIP_VAR *relaxvars[] = { SCIPfindVar( s, "y0" ), SCIPfindVar( s, "y1" ) };
   SCIP_Real relaxcoefs[] = { 1, 1 };
   SCIP_CONS *relaxcons = nullptr;
   call( SCIPcreateConsLinear( s, &relaxcons, "relaxation", 2, relaxvars, relaxcoefs, -SCIPinfinity( s ), 1, TRUE, TRUE,
                               FALSE, FALSE, FALSE, FALSE, FALSE, TRUE, TRUE, FALSE ) );
   call( SCIPaddCons( s, relaxcons ) );
   call( SCIPreleaseCons( s, &relaxcons ) );
   call( SCIPtransformProb( s ) );
   Capture relaxed( s );
   CHECK( relaxed.model.rows.empty() );
   auto relaxedproof = neighborhoodtours::Search( relaxed.model, 5 ).run();
   CHECK( relaxedproof.complete && relaxedproof.lower > 55.9 && relaxedproof.lower <= 56 );
   call( SCIPfree( &s ) );
   for( int kind = 0; kind < 5; ++kind )
   {
      s = model();
      SCIP_VAR *vv[] = { SCIPfindVar( s, "y0" ), SCIPfindVar( s, "y1" ) };
      SCIP_CONS *cons = nullptr;
      if( kind == 0 )
      {
         SCIP_Longint weights[] = { 1, 2 };
         call( SCIPcreateConsBasicKnapsack( s, &cons, "extra", 2, vv, weights, 2 ) );
      }
      if( kind == 1 )
         call( SCIPcreateConsBasicSetpart( s, &cons, "extra", 2, vv ) );
      if( kind == 2 )
         call( SCIPcreateConsBasicSetpack( s, &cons, "extra", 2, vv ) );
      if( kind == 3 )
         call( SCIPcreateConsBasicSetcover( s, &cons, "extra", 2, vv ) );
      if( kind == 4 )
      {
         call( SCIPgetNegatedVar( s, vv[1], &vv[1] ) );
         call( SCIPcreateConsBasicLogicor( s, &cons, "extra", 2, vv ) );
      }
      call( SCIPaddCons( s, cons ) );
      call( SCIPreleaseCons( s, &cons ) );
      call( SCIPtransformProb( s ) );
      Capture upgraded( s );
      CHECK( upgraded.model.rows.size() == 1 );
      const auto &extra = upgraded.model.rows[0];
      if( kind == 0 )
         CHECK( extra.rhs == 2 && extra.weights[0] == 1 && extra.weights[1] == 2 );
      if( kind == 1 )
         CHECK( extra.lhs == 1 && extra.rhs == 1 );
      if( kind == 2 )
         CHECK( extra.rhs == 1 );
      if( kind == 3 )
         CHECK( extra.lhs == 1 );
      if( kind == 4 )
         CHECK( extra.lhs == 0 && extra.weights[0] == 1 && extra.weights[1] == -1 );
      call( SCIPfree( &s ) );
   }
   {
      s = model();
      call( SCIPsetRealParam( s, "numerics/infinity", 1e10 + 0x1p-12 ) );
      call( SCIPsetRealParam( s, "numerics/feastol", 1e-12 ) );
      call( SCIPsetRealParam( s, "numerics/epsilon", 1e-12 ) );
      SCIP_VAR *vars[] = { SCIPfindVar( s, "y0" ), SCIPfindVar( s, "y1" ) };
      SCIP_Real values[] = { 6000000001., 6000000007. };
      SCIP_CONS *cons = nullptr;
      call( SCIPcreateConsBasicLinear( s, &cons, "clipped", 2, vars, values, -SCIPinfinity( s ), 1e10 ) );
      call( SCIPaddCons( s, cons ) );
      call( SCIPreleaseCons( s, &cons ) );
      call( SCIPtransformProb( s ) );
      try
      {
         Capture clipped( s );
         CHECK( false );
      }
      catch( const Refusal &e )
      {
         CHECK( std::string( e.what() ) == "clipped row activity" );
      }
      call( SCIPfree( &s ) );
   }
   for( const char *param : { "constraints/knapsack/maxsepacuts", "constraints/knapsack/maxsepacutsroot" } )
   {
      s = model();
      call( SCIPsetIntParam( s, param, 0 ) );
      SCIP_VAR *vars[] = { SCIPfindVar( s, "y0" ), SCIPfindVar( s, "y1" ) };
      SCIP_Longint weights[] = { 1, 2 };
      SCIP_CONS *cons = nullptr;
      call( SCIPcreateConsBasicKnapsack( s, &cons, "knapsack", 2, vars, weights, 2 ) );
      call( SCIPaddCons( s, cons ) );
      call( SCIPreleaseCons( s, &cons ) );
      call( SCIPtransformProb( s ) );
      try
      {
         Capture knapsack( s );
         CHECK( false );
      }
      catch( const Refusal &e )
      {
         CHECK( std::string( e.what() ) == "knapsack enforcement limits" );
      }
      call( SCIPfree( &s ) );
   }
   {
      // Both the feature and its outside-tree publication are on by default.
      s = model();
      if( !SCIPfindSepa( s, "neighborhoodtours" ) )
         call( SCIPincludeSepaNeighborhoodtours( s ) );
      SCIP_Bool enabled = FALSE;
      SCIP_Bool outside = FALSE;
      call( SCIPgetBoolParam( s, "presolving/neighborhoodtours/enabled", &enabled ) );
      call( SCIPgetBoolParam( s, "presolving/neighborhoodtours/outsidetree", &outside ) );
      CHECK( enabled && outside );
      call( SCIPfree( &s ) );
   }
   for( int scenario : { 0, 1, 2, 3 } )
   {
      bool parallel = scenario == 1;
      bool primalcheck = scenario != 2;
      bool outsidetree = scenario == 3;
      s = parallel ? model( 0, 1 ) : model();
      call( SCIPsetBoolParam( s, "lp/checkprimfeas", primalcheck ) );
      if( !SCIPfindSepa( s, "neighborhoodtours" ) )
         call( SCIPincludeSepaNeighborhoodtours( s ) );
      call( SCIPsetBoolParam( s, "presolving/neighborhoodtours/enabled", TRUE ) );
      call( SCIPsetBoolParam( s, "presolving/neighborhoodtours/outsidetree", outsidetree ) );
      call( SCIPsetIntParam( s, "presolving/maxrounds", 0 ) );
      call( SCIPsetIntParam( s, "separating/maxroundsroot", 1 ) );
      call( SCIPsetHeuristics( s, SCIP_PARAMSETTING_OFF, TRUE ) );
      PublicationObservation observation;
      observePublication( s, &observation );
      call( SCIPsetIntParam( s, "presolving/maxrestarts", 4 ) );
      call( SCIPsetLongintParam( s, "limits/nodes", 1 ) );
      call( SCIPsetRealParam( s, "limits/time", 10 ) );
      call( SCIPsolve( s ) );
      auto data = toursData( SCIPfindSepa( s, "neighborhoodtours" ) );
      std::cerr << "publication fixture parallel=" << parallel << " reason=" << data->refusal
                << " LP=" << data->publicationlpiterations << std::endl;
      bool acts = !parallel && primalcheck;
      CHECK( data->acted == acts );
      if( !primalcheck )
         CHECK( data->refusal == "unsupported affine acceptance settings" );
      CHECK( observation.separationcalls > 0 );
      CHECK( observation.heuristiccalls > 0 );
      CHECK( !observation.premature );
      CHECK( observation.branchcalls == 1 );
      CHECK( observation.actedatbranch == acts );
      if( data->acted && !outsidetree )
      {
         CHECK( data->publicationlpiterations > 0 );
         CHECK( SCIPgetDualbound( s ) > 55.9 );
         CHECK( observation.children > 0 );
         CHECK( observation.childbounds );
      }
      if( outsidetree )
      {
         // Published outside the tree: reported, but no node bound and no restart guard.
         CHECK( data->acted && !data->restartguard );
         CHECK( SCIPgetReportedDualbound( s ) > 55.9 );
         CHECK( SCIPgetDualbound( s ) < SCIPgetReportedDualbound( s ) );
      }
      SCIP_RESULT result = SCIP_DIDNOTFIND;
      call( execute( s, SCIPfindSepa( s, "neighborhoodtours" ), &result, FALSE, 0 ) );
      CHECK( result == SCIP_DIDNOTRUN );
      int restarts = -1;
      if( parallel || outsidetree )
      {
         call( SCIPgetIntParam( s, "presolving/maxrestarts", &restarts ) );
         CHECK( restarts == 4 );
      }
      call( SCIPfreeTransform( s ) );
      call( SCIPgetIntParam( s, "presolving/maxrestarts", &restarts ) );
      CHECK( restarts == 4 );
      call( SCIPfree( &s ) );
   }
   s = model( -1, -1, false, true );
   call( SCIPtransformProb( s ) );
   Capture permuted( s );
   CHECK( permuted.model.regions[0].center.size() == 2 );
   call( SCIPfree( &s ) );
   s = model( -1, -1, true );
   call( SCIPsetIntParam( s, "presolving/maxrounds", 1 ) );
   call( SCIPpresolve( s ) );
   // Gcd-scaled degree rows are re-read in their final units, or refused.
   CHECK( refused( s ) );
   call( SCIPfree( &s ) );
   s = model();
   row( s, "[linear] <aggregate>: <p0_0>+<p1_0> == 10;" );
   call( SCIPsetIntParam( s, "presolving/maxrounds", 1 ) );
   call( SCIPpresolve( s ) );
   SCIP_VAR *a = nullptr;
   SCIP_VAR *b = nullptr;
   call( SCIPgetTransformedVar( s, SCIPfindVar( s, "p0_0" ), &a ) );
   call( SCIPgetTransformedVar( s, SCIPfindVar( s, "p1_0" ), &b ) );
   CHECK( !SCIPvarIsActive( a ) || !SCIPvarIsActive( b ) );
   CHECK( refused( s ) );
   call( SCIPfree( &s ) );
   // A finite narrow box may accept a point outside its exact bounds. The
   // whole-ellipsoid certificate never subtracts a box-based dilation loss.
   s = model();
   call( SCIPchgVarLbGlobal( s, SCIPfindVar( s, "p0_0" ), 0 ) );
   call( SCIPchgVarUbGlobal( s, SCIPfindVar( s, "p0_0" ), 1e-12 ) );
   call( SCIPtransformProb( s ) );
   Capture narrow( s );
   CHECK( neighborhoodtours::Search( narrow.model, 5 ).run().lower <= 56 );
   call( SCIPcreateSol( s, &sol, nullptr ) );
   for( int i = 0; i < 4; ++i )
      call( SCIPsetSolVal( s, sol, SCIPfindVar( s, ( "p" + std::to_string( i ) + "_0" ).c_str() ),
                           i ? 10 * i - 1 : 5e-7 ) );
   for( int e = 0; e < 6; ++e )
      call( SCIPsetSolVal( s, sol, SCIPfindVar( s, ( "y" + std::to_string( e ) ).c_str() ),
                           ( e == 0 || e == 2 || e == 3 || e == 5 ) ? 1 : 0 ) );
   call( SCIPsetSolVal( s, sol, SCIPfindVar( s, "t" ), 2 * ( 29 - 5e-7 ) ) );
   call( SCIPcheckSol( s, sol, TRUE, TRUE, TRUE, TRUE, TRUE, &feasible ) );
   CHECK( feasible );
   call( SCIPfreeSol( s, &sol ) );
   call( SCIPfree( &s ) );
   std::cout << "neighborhood tours native: " << checks << " assertions passed\n";
}
