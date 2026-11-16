/* Copyright (c) 2026, licensed under Apache-2.0. */
#ifndef SCIP_NEIGHBORHOODTOURS_RATIONAL_HPP
#define SCIP_NEIGHBORHOODTOURS_RATIONAL_HPP
#include "scip/neighborhoodtours_core.hpp"
#include <boost/multiprecision/cpp_int.hpp>
#include <cstring>
namespace neighborhoodtours
{
using Rat = boost::multiprecision::cpp_rational;
using Int = boost::multiprecision::cpp_int;
inline Rat exact( double v )
{
   if( !std::isfinite( v ) )
      throw Refusal( "nonfinite coefficient" );
   std::uint64_t bits;
   std::memcpy( &bits, &v, 8 );
   int exponent = int( ( bits >> 52 ) & 2047 );
   std::uint64_t significand = bits & ( ( std::uint64_t( 1 ) << 52 ) - 1 );
   if( exponent )
      significand |= std::uint64_t( 1 ) << 52;
   int shift = exponent ? exponent - 1023 - 52 : -1074;
   Int num = significand;
   if( bits >> 63 )
      num = -num;
   return shift >= 0 ? Rat( num << shift ) : Rat( num ) / Rat( Int( 1 ) << ( -shift ) );
}
inline Rat absolute( Rat x )
{
   return x < 0 ? -x : x;
}
inline void rationalcheck( const Rat &x )
{
   auto a = boost::multiprecision::numerator( x ), b = boost::multiprecision::denominator( x );
   if( a < 0 )
      a = -a;
   if( ( a != 0 && boost::multiprecision::msb( a ) > 4095 ) || boost::multiprecision::msb( b ) > 4095 )
      throw Refusal( "rational budget" );
}
inline Interval enclosure( const Rat &q )
{
   rationalcheck( q );
   double v = q.convert_to<double>();
   if( !std::isfinite( v ) )
      throw Refusal( "rational conversion" );
   double lo = v, hi = v;
   for( int k = 0; k < 16 && exact( lo ) > q; ++k )
      lo = down( lo );
   for( int k = 0; k < 16 && exact( hi ) < q; ++k )
      hi = up( hi );
   if( exact( lo ) > q || exact( hi ) < q )
      throw Refusal( "unverified conversion" );
   return { lo, hi };
}

} // namespace neighborhoodtours
#endif
