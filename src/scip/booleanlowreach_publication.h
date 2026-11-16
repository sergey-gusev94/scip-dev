/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#ifndef SCIP_BOOLEANLOWREACH_PUBLICATION_H
#define SCIP_BOOLEANLOWREACH_PUBLICATION_H
#include "scip/scip.h"
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <cmath>
namespace scip_boolean_publication
{
using Int = boost::multiprecision::cpp_int;
using Rat = boost::multiprecision::cpp_rational;
inline Rat binary64(double value)
{
   if (value == 0)
      return Rat(0);
   int exponent;
   double mantissa = std::frexp(value, &exponent);
   Int numerator = int64_t(std::ldexp(mantissa, 53));
   exponent -= 53;
   return exponent >= 0 ? Rat(numerator << exponent)
                        : Rat(numerator, Int(1) << (-exponent));
}
inline Rat epsilon(SCIP *scip)
{
   return std::min(binary64(SCIPepsilon(scip)), Rat(Int(1), Int(1000000000)));
}
} // namespace scip_boolean_publication
/* Objective values are in SCIP's transformed minimization units. */
static inline SCIP_Bool SCIPbooleanIncumbentsCompatible(SCIP *scip, SCIP_Real minimum)
{
   using namespace scip_boolean_publication;
   if (!std::isfinite(minimum))
      return FALSE;
   const Rat lower = binary64(minimum) - epsilon(scip);
   SCIP_SOL **sols = SCIPgetSols(scip);
   int i;
   for (i = 0; i < SCIPgetNSols(scip); ++i)
      if (!std::isfinite(SCIPgetSolTransObj(scip, sols[i])) ||
          binary64(SCIPgetSolTransObj(scip, sols[i])) < lower)
         return FALSE;
   return TRUE;
}
static inline SCIP_Bool SCIPbooleanWitnessCompatible(SCIP *scip, SCIP_Real minimum,
                                                      SCIP_Real objective)
{
   using namespace scip_boolean_publication;
   if (!std::isfinite(minimum) || !std::isfinite(objective))
      return FALSE;
   const Rat difference = binary64(objective) - binary64(minimum);
   return difference >= -epsilon(scip) && difference <= epsilon(scip);
}
static inline SCIP_Bool SCIPbooleanPublicationAllowed(SCIP *scip, SCIP_Real minimum,
                                                      SCIP_Bool stored)
{
   return stored && SCIPbooleanIncumbentsCompatible(scip, minimum);
}
#endif
