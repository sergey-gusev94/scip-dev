/* Standalone certificate tests: c++ -std=c++17 -O2 -Isrc this-file -o test. */
#include "scip/neighborhoodtours_core.hpp"
#include "scip/neighborhoodtours_rational.hpp"
#include <cassert>
#include <iostream>
#if defined( __x86_64__ )
#include <xmmintrin.h>
#endif
using namespace neighborhoodtours;
static int checks = 0;
#define CHECK( c )                                                                                                     \
   do                                                                                                                  \
   {                                                                                                                   \
      ++checks;                                                                                                        \
      if( !( c ) )                                                                                                     \
         throw std::runtime_error( "failed: " #c );                                                                    \
   } while( false )
static Model line( int n )
{
   Model m;
   for( int i = 0; i < n; ++i )
      m.regions.push_back( { { Interval( 10.0 * i ) }, { Interval( 1.0 ) } } );
   for( int i = 0; i < n; ++i )
      for( int j = i + 1; j < n; ++j )
         m.edges.push_back( { i, j } );
   return m;
}
static bool refuses( Model m )
{
   try
   {
      Search( m, 5 ).run();
   }
   catch( const Refusal & )
   {
      return true;
   }
   return false;
}
int main()
{
   CHECK( arithmetic_contract() );
   int rounding = std::fegetround();
   std::fesetround( FE_UPWARD );
   bool denied = !arithmetic_contract();
   std::fesetround( rounding );
   CHECK( denied );
#if defined( __x86_64__ )
   auto csr = _mm_getcsr();
   _mm_setcsr( csr | 0x8040 );
   denied = !arithmetic_contract();
   _mm_setcsr( csr );
   CHECK( denied );
#endif
   CHECK( exact( 0.1 ) == Rat( Int( 3602879701896397LL ) ) / Rat( Int( 1 ) << 55 ) );
   auto q3 = enclosure( Rat( 1 ) / 3 );
   CHECK( exact( q3.lo ) <= Rat( 1 ) / 3 && exact( q3.hi ) >= Rat( 1 ) / 3 );
   for( double x : { 0.0, std::numeric_limits<double>::denorm_min(), 1e-300, 0.1, 1.0, 2.0, 1e300 } )
   {
      double r = rootup( x );
      CHECK( x == 0 || ( Interval( r ) * Interval( r ) ).lo >= x );
   }
   bool domain = false;
   try
   {
      rootup( -std::numeric_limits<double>::denorm_min() );
   }
   catch( const Refusal & )
   {
      domain = true;
   }
   CHECK( domain );
   auto a = line( 3 );
   auto r = Search( a, 5 ).run();
   CHECK( r.complete && r.leaves > 0 && r.lower <= 36.0 && r.lower > 35.9 );
   auto b = line( 5 );
   r = Search( b, 5 ).run();
   CHECK( r.complete && r.lower <= 76.0 && r.lower > 75.0 );
   auto c = line( 6 );
   for( int i = 0; i < 6; ++i )
      c.regions[i].center = { Interval( i < 3 ? 0.0 : 100.0 ) };
   r = Search( c, 5 ).run();
   CHECK( r.complete && r.lower <= 0.0 && r.lower > -1e-9 );
   auto partial = Search( b, 5, 0 ).run();
   CHECK( !partial.complete && partial.lower >= 0 && partial.lower <= 76 );
   b.edges.push_back( { 0, 1 } );
   CHECK( refuses( b ) );
   b = line( 4 );
   b.edges.push_back( { 1, 0 } );
   CHECK( refuses( b ) );
   b = line( 4 );
   b.edges.push_back( { 0, 0 } );
   CHECK( refuses( b ) );
   b = line( 4 );
   b.rows.push_back( { std::vector<std::int64_t>( b.edges.size(), INF ), -INF, INF } );
   CHECK( refuses( b ) );
   auto q = quantize( { 0.7071067811865476, 0.7071067811865476 } );
   CHECK( __int128( q[0] ) * q[0] + __int128( q[1] ) * q[1] <= __int128( DIR_SCALE ) * DIR_SCALE );
   // Independent subset enumeration pins the complete-search minimum, signed
   // extra rows, sparse graphs and disconnected covers on almost-point regions.
   auto tiny = line( 6 );
   const double positions[] = { 0, 1, 3, 100, 104, 109 };
   for( int i = 0; i < 6; ++i )
   {
      tiny.regions[i].center = { Interval( positions[i] ) };
      tiny.regions[i].radius2 = { Interval( std::ldexp( 1., -80 ) ) };
   }
   tiny.edges.pop_back();
   Row signedrow;
   signedrow.lhs = signedrow.rhs = 0;
   for( std::size_t e = 0; e < tiny.edges.size(); ++e )
      signedrow.weights.push_back( e % 2 ? 1 : -1 );
   tiny.rows.push_back( signedrow );
   double reference = 1e100;
   int feasible = 0;
   for( std::uint64_t mask = 0; mask < ( std::uint64_t( 1 ) << tiny.edges.size() ); ++mask )
   {
      int degree[6] = { 0 };
      int side = 0;
      double objective = 0;
      for( std::size_t e = 0; e < tiny.edges.size(); ++e )
         if( mask & ( std::uint64_t( 1 ) << e ) )
         {
            auto edge = tiny.edges[e];
            ++degree[edge[0]];
            ++degree[edge[1]];
            side += signedrow.weights[e];
            objective += std::fabs( positions[edge[0]] - positions[edge[1]] );
         }
      if( side == 0 && std::all_of( degree, degree + 6, []( int v ) { return v == 2; } ) )
      {
         ++feasible;
         reference = std::min( reference, objective );
      }
   }
   r = Search( tiny, 5 ).run();
   CHECK( feasible > 0 && r.complete && r.lower <= reference && r.lower > reference - 1e-4 );
   std::cout << "neighborhood tours: " << checks
             << " certificate, graph, cycle-cover and interruption assertions passed\n";
}
