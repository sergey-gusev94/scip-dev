/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#ifndef SCIP_FP_ENVIRONMENT_HPP
#define SCIP_FP_ENVIRONMENT_HPP

#include <cfenv>
#include <cfloat>
#include <limits>
#if defined(__SSE2__)
#include <xmmintrin.h>
#endif

namespace scip_fp
{
/** Whether binary64 arithmetic uses round-to-nearest and gradual underflow. */
inline bool binary64Environment()
{
#if defined(__SSE2__) && !defined(__FAST_MATH__)
   // fegetround can read only x87. Check SSE rounding, flush-to-zero and denormals-are-zero separately.
   constexpr unsigned mxcsrMask = 0xE040;
   return std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits == 53
      && FLT_EVAL_METHOD == 0 && std::fegetround() == FE_TONEAREST && (_mm_getcsr() & mxcsrMask) == 0;
#else
   return false;
#endif
}
}

#endif
