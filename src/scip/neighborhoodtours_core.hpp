/* Copyright (c) 2026, licensed under Apache-2.0. */
#ifndef SCIP_NEIGHBORHOODTOURS_CORE_HPP
#define SCIP_NEIGHBORHOODTOURS_CORE_HPP

/* Pure geometric certificates. Optimization proposes directions only; every
 * published value uses outward intervals and integer-certified unit vectors.
 * The floating-point contract is binary64, round-to-nearest, gradual underflow,
 * and no fast-math reassociation. sqrt is only a proposal, checked by a lower
 * enclosure of its square before it is used as an upper endpoint. */
#include <algorithm>
#include <array>
#include <cfenv>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <limits>
#include <stdexcept>
#include <vector>

namespace neighborhoodtours
{
struct Refusal : std::runtime_error
{
   using std::runtime_error::runtime_error;
};
inline double down( double x )
{
   return std::nextafter( x, -std::numeric_limits<double>::infinity() );
}
inline double up( double x )
{
   return std::nextafter( x, std::numeric_limits<double>::infinity() );
}
struct Interval
{
   double lo, hi;
   explicit Interval( double x = 0.0 ) : lo( x ), hi( x )
   {
      check();
   }
   Interval( double a, double b ) : lo( a ), hi( b )
   {
      check();
   }
   void check() const
   {
      if( !std::isfinite( lo ) || !std::isfinite( hi ) || lo > hi )
         throw Refusal( "interval overflow" );
   }
};
inline Interval operator+( Interval a, Interval b )
{
   return { down( a.lo + b.lo ), up( a.hi + b.hi ) };
}
inline Interval operator-( Interval a, Interval b )
{
   return { down( a.lo - b.hi ), up( a.hi - b.lo ) };
}
inline Interval operator*( Interval a, Interval b )
{
   double v[] = { a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi };
   return { down( *std::min_element( v, v + 4 ) ), up( *std::max_element( v, v + 4 ) ) };
}
inline double rootup( double x )
{
   if( !std::isfinite( x ) || x < 0.0 )
      throw Refusal( "square-root domain" );
   if( x == 0.0 )
      return 0.0;
   double v = up( std::sqrt( std::max( x, std::numeric_limits<double>::min() ) ) );
   for( int k = 0; k < 16; ++k )
   {
      if( ( Interval( v ) * Interval( v ) ).lo >= x )
         return v;
      v = up( v );
   }
   throw Refusal( "unverified square root" );
}
inline bool arithmetic_contract()
{
   // Volatile operations plus bit checks test FTZ and DAZ at runtime; a
   // constant-folded product or floating comparison of denormals would not.
   volatile double normal = std::numeric_limits<double>::min(), half = 0.5;
   volatile double tiny = std::numeric_limits<double>::denorm_min(), two = 2.0;
   double a = normal * half, b = tiny * two;
   std::uint64_t abits = 0, bbits = 0;
   std::memcpy( &abits, &a, sizeof( a ) );
   std::memcpy( &bbits, &b, sizeof( b ) );
   return std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits == 53 &&
          std::fegetround() == FE_TONEAREST && abits == UINT64_C( 0x0008000000000000 ) && bbits == 2;
}
using Vector = std::vector<double>;
using Direction = std::vector<std::int64_t>;
constexpr std::int64_t DIR_SCALE = std::int64_t( 1 ) << 28;
constexpr std::int64_t FLOOR_SCALE = std::int64_t( 1 ) << 20;
constexpr std::int64_t INF = std::int64_t( 1 ) << 61;
struct Region
{
   std::vector<Interval> center, radius2;
};
struct Row
{
   std::vector<std::int64_t> weights;
   std::int64_t lhs = -INF, rhs = INF;
};
struct Model
{
   std::vector<Region> regions;
   std::vector<std::array<int, 2>> edges;
   std::vector<Row> rows;
};
struct Result
{
   double lower = 0.0;
   std::uint64_t nodes = 0, leaves = 0, evaluations = 0;
   bool complete = false;
};
class Budget
{
   std::chrono::steady_clock::time_point deadline;

 public:
   std::uint64_t evaluations = 0, nodes = 0;
   std::uint64_t maxnodes, maxeval;
   explicit Budget( double seconds, std::uint64_t n = ( 1u << 24 ), std::uint64_t e = ( 1u << 22 ) )
       : deadline( std::chrono::steady_clock::now() + std::chrono::duration_cast<std::chrono::steady_clock::duration>(
                                                          std::chrono::duration<double>( seconds ) ) ),
         maxnodes( n ), maxeval( e )
   {
      if( !std::isfinite( seconds ) || seconds <= 0.0 )
         throw Refusal( "time budget" );
   }
   void poll() const
   {
      if( std::chrono::steady_clock::now() >= deadline )
         throw Refusal( "time budget" );
   }
   void eval()
   {
      if( ++evaluations > maxeval )
         throw Refusal( "support budget" );
      if( !( evaluations & 255 ) )
         poll();
   }
   void node()
   {
      if( ++nodes > maxnodes )
         throw Refusal( "search budget" );
      if( !( nodes & 255 ) )
         poll();
   }
};
inline Direction quantize( Vector v )
{
   Direction q( v.size() );
   for( int attempt = 0; attempt < 8; ++attempt )
   {
      __int128 norm2 = 0;
      for( std::size_t k = 0; k < v.size(); ++k )
      {
         if( !std::isfinite( v[k] ) || std::fabs( v[k] ) > 2.0 )
            throw Refusal( "direction proposal" );
         q[k] = static_cast<std::int64_t>( v[k] * DIR_SCALE );
         norm2 += __int128( q[k] ) * q[k];
      }
      if( norm2 <= __int128( DIR_SCALE ) * DIR_SCALE )
         return q;
      for( double &x : v )
         x *= 0.999999;
   }
   throw Refusal( "unit direction" );
}
inline std::int64_t floorgrid( double v, int bits )
{
   if( !std::isfinite( v ) || std::fabs( v ) >= std::ldexp( 1.0, 60 - bits ) )
      throw Refusal( "floor magnitude" );
   return static_cast<std::int64_t>( std::floor( std::ldexp( v, bits ) ) );
}
class Search
{
   const Model &m;
   Budget budget;
   int n, d;
   std::vector<double> c, r;
   std::vector<std::int64_t> tau, delta;
   std::vector<Direction> dirs;
   std::vector<bool> adjacent, nonnegative;
   std::vector<std::int64_t> rowvalue;
   std::vector<std::array<int, 2>> selected;
   std::vector<int> path;
   std::int64_t best = INF, cheap = 0;
   std::uint64_t leaves = 0;
   std::size_t index( int j, int i, int k ) const
   {
      return ( j * n + i ) * n + k;
   }
   std::int64_t t( int j, int i, int k ) const
   {
      return tau[index( j, i, k )];
   }
   double cv( int i, int k ) const
   {
      return c[i * d + k];
   }
   double rv( int i, int k ) const
   {
      return r[i * d + k];
   }
   double value( const Vector &x, int i, int j, int k, Vector *gradient )
   {
      budget.eval();
      double v = 0.0, nu = 1e-12, nw = 1e-12, ns = 1e-12;
      for( int a = 0; a < d; ++a )
      {
         nu += std::pow( rv( i, a ) * x[a], 2 );
         nw += std::pow( rv( k, a ) * x[d + a], 2 );
         ns += std::pow( rv( j, a ) * ( x[a] + x[d + a] ), 2 );
         v -= ( cv( j, a ) - cv( i, a ) ) * x[a] + ( cv( j, a ) - cv( k, a ) ) * x[d + a];
      }
      nu = std::sqrt( nu );
      nw = std::sqrt( nw );
      ns = std::sqrt( ns );
      if( gradient )
      {
         gradient->assign( 2 * d, 0.0 );
         for( int a = 0; a < d; ++a )
         {
            double g = rv( j, a ) * rv( j, a ) * ( x[a] + x[d + a] ) / ns;
            ( *gradient )[a] = cv( i, a ) - cv( j, a ) + g + rv( i, a ) * rv( i, a ) * x[a] / nu;
            ( *gradient )[d + a] = cv( k, a ) - cv( j, a ) + g + rv( k, a ) * rv( k, a ) * x[d + a] / nw;
         }
      }
      return v + nu + nw + ns;
   }
   void project( Vector &x ) const
   {
      for( int off : { 0, d } )
      {
         double norm = 0.0;
         for( int k = 0; k < d; ++k )
            norm += x[off + k] * x[off + k];
         norm = std::sqrt( norm );
         if( norm > 1.0 )
            for( int k = 0; k < d; ++k )
               x[off + k] /= norm;
      }
   }
   std::pair<Direction, Direction> propose( int i, int j, int k )
   {
      Vector x( 2 * d ), y, g, next( 2 * d ), bestx;
      for( int a = 0; a < d; ++a )
      {
         x[a] = cv( j, a ) - cv( i, a );
         x[d + a] = cv( j, a ) - cv( k, a );
      }
      project( x );
      y = x;
      bestx = x;
      double step = 1.0, momentum = 1.0, bestvalue = value( x, i, j, k, nullptr );
      for( int iteration = 0; iteration < 320; ++iteration )
      {
         double old = value( y, i, j, k, &g ), v = old;
         bool accepted = false;
         for( int backtrack = 0; backtrack < 40; ++backtrack )
         {
            for( int a = 0; a < 2 * d; ++a )
               next[a] = y[a] - step * g[a];
            project( next );
            double lin = 0.0, square = 0.0;
            for( int a = 0; a < 2 * d; ++a )
            {
               double z = next[a] - y[a];
               lin += g[a] * z;
               square += z * z;
            }
            v = value( next, i, j, k, nullptr );
            if( v <= old + lin + square / ( 2 * step ) + 1e-12 )
            {
               accepted = true;
               break;
            }
            step *= 0.5;
         }
         if( !accepted )
            break;
         if( v < bestvalue )
         {
            bestvalue = v;
            bestx = next;
         }
         double newer = ( 1 + std::sqrt( 1 + 4 * momentum * momentum ) ) / 2;
         for( int a = 0; a < 2 * d; ++a )
            y[a] = next[a] + ( momentum - 1 ) / newer * ( next[a] - x[a] );
         x = next;
         momentum = newer;
         step *= 1.05;
      }
      return { quantize( Vector( bestx.begin(), bestx.begin() + d ) ),
               quantize( Vector( bestx.begin() + d, bestx.end() ) ) };
   }
   double minimum( int i, const Vector &g ) const
   {
      Interval dot, square;
      for( int a = 0; a < d; ++a )
      {
         dot = dot + m.regions[i].center[a] * Interval( g[a] );
         square = square + m.regions[i].radius2[a] * ( Interval( g[a] ) * Interval( g[a] ) );
      }
      return down( dot.lo - rootup( std::max( 0.0, square.hi ) ) );
   }
   Vector vector( const Direction &q, double divisor = double( DIR_SCALE ) ) const
   {
      Vector v( d );
      for( int a = 0; a < d; ++a )
         v[a] = q[a] / divisor;
      return v;
   }
   std::int64_t star( int i, int j, int k, const Direction &a, const Direction &b ) const
   {
      Vector u = vector( a ), w = vector( b ), sum( d );
      for( int z = 0; z < d; ++z )
         sum[z] = u[z] + w[z];
      for( double &z : u )
         z = -z;
      for( double &z : w )
         z = -z;
      return std::max<std::int64_t>(
          0, floorgrid( down( down( minimum( j, sum ) + minimum( i, u ) ) + minimum( k, w ) ), 20 ) );
   }
   void floors()
   {
      for( const auto &edge : m.edges )
      {
         int i = edge[0], j = edge[1];
         auto q = propose( i, j, i );
         Vector v( d );
         for( int a = 0; a < d; ++a )
            v[a] = ( q.first[a] + q.second[a] ) / double( 2 * DIR_SCALE );
         Direction direction = quantize( v );
         v = vector( direction );
         Vector neg = v;
         for( double &z : neg )
            z = -z;
         delta[i * n + j] = delta[j * n + i] =
             std::max<std::int64_t>( 0, floorgrid( down( minimum( j, v ) + minimum( i, neg ) ), 20 ) );
      }
      for( int j = 0; j < n; ++j )
         for( int i = 0; i < n; ++i )
            if( adjacent[j * n + i] )
               for( int k = i + 1; k < n; ++k )
                  if( adjacent[j * n + k] )
                  {
                     auto q = propose( i, j, k );
                     tau[index( j, i, k )] = tau[index( j, k, i )] =
                         std::max( star( i, j, k, q.first, q.second ), delta[j * n + i] + delta[j * n + k] );
                     dirs[index( j, i, k )] = q.first;
                     dirs[index( j, k, i )] = q.second;
                  }
      if( *std::max_element( tau.begin(), tau.end() ) >= INF / n )
         throw Refusal( "floor sum magnitude" );
      for( int j = 0; j < n; ++j )
      {
         std::int64_t z = INF;
         for( int i = 0; i < n; ++i )
            for( int k = i + 1; k < n; ++k )
               if( adjacent[j * n + i] && adjacent[j * n + k] )
                  z = std::min( z, t( j, i, k ) );
         if( z == INF || z >= INF / n )
            throw Refusal( "floor sum" );
         cheap += z;
      }
   }
   bool add( int i, int j )
   {
      for( std::size_t q = 0; q < m.rows.size(); ++q )
      {
         auto it =
             std::find( m.edges.begin(), m.edges.end(), std::array<int, 2>{ std::min( i, j ), std::max( i, j ) } );
         std::size_t e = it - m.edges.begin();
         if( e == m.edges.size() )
            return false;
         if( nonnegative[q] && rowvalue[q] + m.rows[q].weights[e] > m.rows[q].rhs )
            return false;
      }
      auto it = std::find( m.edges.begin(), m.edges.end(), std::array<int, 2>{ std::min( i, j ), std::max( i, j ) } );
      std::size_t e = it - m.edges.begin();
      if( e == m.edges.size() )
         return false;
      for( std::size_t q = 0; q < m.rows.size(); ++q )
         rowvalue[q] += m.rows[q].weights[e];
      selected.push_back( { i, j } );
      return true;
   }
   void undo()
   {
      auto edge = selected.back();
      selected.pop_back();
      std::sort( edge.begin(), edge.end() );
      auto it = std::find( m.edges.begin(), m.edges.end(), edge );
      std::size_t e = it - m.edges.begin();
      for( std::size_t q = 0; q < m.rows.size(); ++q )
         rowvalue[q] -= m.rows[q].weights[e];
   }
   std::int64_t partial( std::uint64_t mask, std::int64_t accum ) const
   {
      int s = path.front(), last = path.back();
      std::vector<int> vertices;
      for( int i = 0; i < n; ++i )
         if( mask & ( std::uint64_t( 1 ) << i ) )
            vertices.push_back( i );
      vertices.push_back( s );
      if( last != s )
         vertices.push_back( last );
      for( int j : vertices )
      {
         std::int64_t v = INF;
         if( path.size() > 1 && ( j == s || j == last ) )
         {
            int prev = j == s ? path[1] : path[path.size() - 2], opposite = j == s ? last : s;
            for( int k : vertices )
               if( k != j && k != prev && adjacent[j * n + k] && ( k != opposite || path.size() >= 3 ) )
                  v = std::min( v, t( j, prev, k ) );
         }
         else
         {
            for( int i : vertices )
               if( i != j && adjacent[j * n + i] )
                  for( int k : vertices )
                     if( k > i && k != j && adjacent[j * n + k] )
                        v = std::min( v, t( j, i, k ) );
         }
         if( v == INF || accum >= INF - v )
            return INF;
         accum += v;
      }
      return accum;
   }
   double locationvalue( const Vector &x, Vector *gradient )
   {
      budget.eval();
      Vector g( n * d, 0.0 ), points( n * d );
      double value = 0;
      for( std::size_t e = 0; e < selected.size(); ++e )
         for( int k = 0; k < d; ++k )
         {
            g[selected[e][0] * d + k] += x[e * d + k];
            g[selected[e][1] * d + k] -= x[e * d + k];
         }
      for( int i = 0; i < n; ++i )
      {
         double norm = 1e-12;
         for( int k = 0; k < d; ++k )
            norm += std::pow( rv( i, k ) * g[i * d + k], 2 );
         norm = std::sqrt( norm );
         value += norm;
         for( int k = 0; k < d; ++k )
         {
            value -= cv( i, k ) * g[i * d + k];
            points[i * d + k] = cv( i, k ) - rv( i, k ) * rv( i, k ) * g[i * d + k] / norm;
         }
      }
      if( gradient )
      {
         gradient->resize( x.size() );
         for( std::size_t e = 0; e < selected.size(); ++e )
            for( int k = 0; k < d; ++k )
               ( *gradient )[e * d + k] = points[selected[e][1] * d + k] - points[selected[e][0] * d + k];
      }
      return value;
   }
   void locationproject( Vector &x ) const
   {
      for( std::size_t e = 0; e < selected.size(); ++e )
      {
         double norm = 0;
         for( int k = 0; k < d; ++k )
            norm += x[e * d + k] * x[e * d + k];
         norm = std::sqrt( norm );
         if( norm > 1 )
            for( int k = 0; k < d; ++k )
               x[e * d + k] /= norm;
      }
   }
   std::int64_t certifylocation( const Vector &x ) const
   {
      std::vector<Direction> g( n, Direction( d, 0 ) );
      for( std::size_t e = 0; e < selected.size(); ++e )
      {
         auto q = quantize( Vector( x.begin() + e * d, x.begin() + ( e + 1 ) * d ) );
         for( int k = 0; k < d; ++k )
         {
            g[selected[e][0]][k] += q[k];
            g[selected[e][1]][k] -= q[k];
         }
      }
      double lower = 0;
      for( int i = 0; i < n; ++i )
         lower = down( lower + minimum( i, vector( g[i] ) ) );
      return floorgrid( lower, 21 );
   }
   std::int64_t leafdual( std::int64_t floor )
   {
      std::vector<std::vector<int>> neighbors( n );
      for( auto e : selected )
      {
         neighbors[e[0]].push_back( e[1] );
         neighbors[e[1]].push_back( e[0] );
      }
      Vector x( selected.size() * d );
      for( std::size_t e = 0; e < selected.size(); ++e )
      {
         int i = selected[e][0], j = selected[e][1];
         int a = neighbors[i][0] == j ? neighbors[i][1] : neighbors[i][0];
         int b = neighbors[j][0] == i ? neighbors[j][1] : neighbors[j][0];
         const auto &u = dirs[index( i, j, a )];
         const auto &v = dirs[index( j, i, b )];
         for( int k = 0; k < d; ++k )
            x[e * d + k] = ( u[k] - v[k] ) / double( 2 * DIR_SCALE );
      }
      std::int64_t certified = std::max( floor, certifylocation( x ) );
      Vector y = x, bestx = x, g, next( x.size() );
      double bestvalue = locationvalue( x, nullptr ), step = 1, momentum = 1;
      for( int iteration = 0; iteration < 128; ++iteration )
      {
         double old = locationvalue( y, &g ), value = old;
         bool accepted = false;
         for( int backtrack = 0; backtrack < 40; ++backtrack )
         {
            for( std::size_t k = 0; k < x.size(); ++k )
               next[k] = y[k] - step * g[k];
            locationproject( next );
            double linear = 0, square = 0;
            for( std::size_t k = 0; k < x.size(); ++k )
            {
               double z = next[k] - y[k];
               linear += g[k] * z;
               square += z * z;
            }
            value = locationvalue( next, nullptr );
            if( value <= old + linear + square / ( 2 * step ) + 1e-12 )
            {
               accepted = true;
               break;
            }
            step *= .5;
         }
         if( !accepted )
            break;
         if( value < bestvalue )
         {
            bestvalue = value;
            bestx = next;
         }
         double newer = ( 1 + std::sqrt( 1 + 4 * momentum * momentum ) ) / 2;
         for( std::size_t k = 0; k < x.size(); ++k )
            y[k] = next[k] + ( momentum - 1 ) / newer * ( next[k] - x[k] );
         x = next;
         momentum = newer;
         step *= 1.05;
      }
      return std::max( certified, certifylocation( bestx ) );
   }
   void dfs( std::uint64_t mask, std::int64_t accum )
   {
      budget.node();
      if( partial( mask, accum ) >= best )
         return;
      int s = path.front(), last = path.back();
      int remaining = __builtin_popcountll( mask );
      if( path.size() >= 3 && path[1] < last && ( remaining == 0 || remaining >= 3 ) && adjacent[last * n + s] &&
          add( last, s ) )
      {
         auto z = accum + t( s, path[1], last ) + t( last, path[path.size() - 2], s );
         if( mask == 0 )
         {
            bool valid = true;
            for( std::size_t q = 0; q < m.rows.size(); ++q )
               valid = valid && rowvalue[q] >= m.rows[q].lhs && rowvalue[q] <= m.rows[q].rhs;
            if( valid )
            {
               ++leaves;
               best = std::min( best, leafdual( z ) );
            }
         }
         else
         {
            auto saved = path;
            int first = __builtin_ctzll( mask );
            path = { first };
            dfs( mask ^ ( std::uint64_t( 1 ) << first ), z );
            path = saved;
         }
         undo();
      }
      for( int k = 0; k < n; ++k )
         if( ( mask & ( std::uint64_t( 1 ) << k ) ) && adjacent[last * n + k] && add( last, k ) )
         {
            auto z = accum;
            if( path.size() > 1 )
               z += t( last, path[path.size() - 2], k );
            path.push_back( k );
            dfs( mask ^ ( std::uint64_t( 1 ) << k ), z );
            path.pop_back();
            undo();
         }
   }

 public:
   Search( const Model &model, double seconds, std::uint64_t nodes = ( 1u << 24 ), std::uint64_t evals = ( 1u << 22 ) )
       : m( model ), budget( seconds, nodes, evals ), n( int( m.regions.size() ) ),
         d( n ? int( m.regions[0].center.size() ) : 0 )
   {
      if( !arithmetic_contract() || n < 3 || n > 32 || d < 1 || d > 16 )
         throw Refusal( "geometry/storage budget" );
      adjacent.assign( n * n, false );
      tau.assign( n * n * n, 0 );
      delta.assign( n * n, 0 );
      dirs.resize( n * n * n );
      for( auto e : m.edges )
      {
         if( e[0] < 0 || e[0] >= n || e[1] <= e[0] || e[1] >= n || adjacent[e[0] * n + e[1]] )
            throw Refusal( "simple graph" );
         adjacent[e[0] * n + e[1]] = adjacent[e[1] * n + e[0]] = true;
      }
      for( const auto &region : m.regions )
      {
         if( region.center.size() != std::size_t( d ) || region.radius2.size() != std::size_t( d ) )
            throw Refusal( "region dimension" );
         for( int k = 0; k < d; ++k )
         {
            region.center[k].check();
            region.radius2[k].check();
            if( region.radius2[k].lo <= 0 )
               throw Refusal( "region radius" );
            c.push_back( region.center[k].lo * 0.5 + region.center[k].hi * 0.5 );
            r.push_back( std::sqrt( region.radius2[k].hi ) );
         }
      }
      for( const auto &row : m.rows )
      {
         if( row.weights.size() != m.edges.size() || row.lhs > row.rhs )
            throw Refusal( "binary row" );
         __int128 sum = 0;
         bool nonneg = true;
         for( auto w : row.weights )
         {
            if( w <= -INF || w >= INF )
               throw Refusal( "row magnitude" );
            sum += w < 0 ? -__int128( w ) : w;
            nonneg = nonneg && w >= 0;
         }
         if( sum >= INF )
            throw Refusal( "row sum" );
         nonnegative.push_back( nonneg );
      }
      rowvalue.assign( m.rows.size(), 0 );
   }
   Result run()
   {
      floors();
      bool complete = true;
      path = { 0 };
      try
      {
         dfs( ( ( std::uint64_t( 1 ) << n ) - 1 ) ^ 1, 0 );
      }
      catch( const Refusal & )
      {
         complete = false;
      }
      // No incomplete minimum of visited leaves is ever published.
      std::int64_t lower = complete && best < INF ? best : cheap;
      return { down( std::ldexp( double( lower ), -21 ) ), budget.nodes, leaves, budget.evaluations,
               complete && best < INF };
   }
};
} // namespace neighborhoodtours
#endif
