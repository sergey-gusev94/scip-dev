/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#ifndef SCIP_BOOLEANLOWREACH_PUBLICATION_H
#define SCIP_BOOLEANLOWREACH_PUBLICATION_H

#include "scip/scip.h"
#include <boost/multiprecision/cpp_int.hpp>
#include <cmath>

/* The DP minimum excludes offsets and uses transformed minimization units.
 * Check both those units (SCIP's closing comparison) and original minimized
 * units, including exact scale/offset transport and its binary64 rounding.
 * cpp_rational is exact even in the benchmark's GMP/MPFR-off build. */
namespace scip_booleanlowreach
{
using ObjectiveRational = boost::multiprecision::cpp_rational;

inline ObjectiveRational publicationEpsilon(SCIP* scip)
{
   return std::min(ObjectiveRational(SCIPepsilon(scip)), ObjectiveRational(1) / 1000000000);
}

inline ObjectiveRational originalMinimum(SCIP* scip, SCIP_Real minimum)
{
   return ObjectiveRational(SCIPgetTransObjscale(scip))
      * (ObjectiveRational(minimum) + ObjectiveRational(SCIPgetTransObjoffset(scip)))
      + int(SCIPgetObjsense(scip)) * ObjectiveRational(SCIPgetOrigObjoffset(scip));
}
}

static inline SCIP_Bool SCIPbooleanIncumbentsCompatible(SCIP* scip, SCIP_Real minimum)
{
   using namespace scip_booleanlowreach;
   const auto epsilon = publicationEpsilon(scip);
   const auto original = originalMinimum(scip, minimum);
   SCIP_SOL** sols = SCIPgetSols(scip);
   for( int i = 0; i < SCIPgetNSols(scip); ++i )
   {
      const SCIP_Real transvalue = SCIPgetSolTransObj(scip, sols[i]);
      const SCIP_Real origvalue = int(SCIPgetObjsense(scip)) * SCIPgetSolOrigObj(scip, sols[i]);
      if( !std::isfinite(transvalue) || !std::isfinite(origvalue)
         || ObjectiveRational(transvalue) < ObjectiveRational(minimum) - epsilon
         || ObjectiveRational(origvalue) < original - epsilon )
         return FALSE;
   }
   return TRUE;
}

/* Pre-submission check in transformed units; the shared post-store guard below
 * additionally checks witness identity and exact original-unit transport. */
static inline SCIP_Bool SCIPbooleanWitnessCompatible(SCIP* scip, SCIP_Real minimum,
   SCIP_Real objective)
{
   using namespace scip_booleanlowreach;
   if( !std::isfinite(minimum) || !std::isfinite(objective) )
      return FALSE;
   return abs(ObjectiveRational(objective) - ObjectiveRational(minimum)) <= publicationEpsilon(scip);
}

static inline SCIP_Bool SCIPbooleanPublicationAllowed(SCIP* scip, SCIP_Real minimum,
   SCIP_SOL* witness, SCIP_Bool stored)
{
   using namespace scip_booleanlowreach;
   /* trySolFree retains this object only if stored. Compare identity before
    * reading it: acceptance events may have installed a better solution. */
   if( !stored || SCIPgetBestSol(scip) != witness || !SCIPbooleanIncumbentsCompatible(scip, minimum) )
      return FALSE;
   const SCIP_Real transvalue = SCIPgetSolTransObj(scip, witness);
   const SCIP_Real origvalue = int(SCIPgetObjsense(scip)) * SCIPgetSolOrigObj(scip, witness);
   const SCIP_Real transported = int(SCIPgetObjsense(scip)) * SCIPretransformObj(scip, minimum);
   if( !std::isfinite(transvalue) || !std::isfinite(origvalue) || !std::isfinite(transported) )
      return FALSE;
   const auto epsilon = publicationEpsilon(scip);
   const auto original = originalMinimum(scip, minimum);
   return abs(ObjectiveRational(transvalue) - ObjectiveRational(minimum)) <= epsilon
      && abs(ObjectiveRational(origvalue) - original) <= epsilon
      && abs(ObjectiveRational(transported) - original) <= epsilon
      && abs(ObjectiveRational(origvalue) - ObjectiveRational(transported)) <= epsilon;
}
#endif
