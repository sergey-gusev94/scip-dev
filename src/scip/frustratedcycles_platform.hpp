/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#ifndef SCIP_FRUSTRATEDCYCLES_PLATFORM_HPP
#define SCIP_FRUSTRATEDCYCLES_PLATFORM_HPP
#include "scip/frustratedcycles_graph.hpp"
#include <cstdint>
#include <cstring>
#include <limits>
namespace frustratedcycles
{
inline void checkPlatform()
{
#ifdef __FAST_MATH__
   throw Refusal("fast-math arithmetic is unsupported");
#endif
   if(!std::numeric_limits<double>::is_iec559 || std::numeric_limits<double>::radix!=2 || std::numeric_limits<double>::digits!=53 || !SCIPintervalHasRoundingControl())
      throw Refusal("binary64 interval arithmetic is unavailable");
   volatile double normal=std::numeric_limits<double>::min();
   volatile double half=0.5;
   volatile double sub=normal*half;
   if(sub==0 || sub+sub!=normal) throw Refusal("gradual underflow is unavailable");
   volatile double one=1,ulp=std::numeric_limits<double>::epsilon(),quarter=ulp*.25;
   double x=one; std::uint64_t bits=0; std::memcpy(&bits,&x,sizeof(bits));
   if(bits!=UINT64_C(0x3ff0000000000000)) throw Refusal("unsupported binary64 encoding");
   Interval enclosure=Interval(one)+Interval(quarter);
   if(enclosure.lo()>1 || enclosure.hi()<1+std::numeric_limits<double>::epsilon())
      throw Refusal("outward interval rounding failed");
}
}
#endif
