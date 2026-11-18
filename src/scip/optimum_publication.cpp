/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */

/**@file   optimum_publication.cpp
 * @brief  guards for publishing a certified exact optimum without a tolerance allowance
 */

#include "scip/optimum_publication.h"
#include "scip/scip.h"

extern "C" SCIP_Bool SCIPoptimumIncumbentsCompatible(SCIP* scip, SCIP_Real minimum)
{
   return std::isfinite(minimum) && scip_optimum::incumbentsCompatible(scip, minimum);
}

extern "C" SCIP_Bool SCIPoptimumPublicationAllowed(SCIP* scip, SCIP_Real minimum, SCIP_SOL* witness, SCIP_Bool stored)
{
   using namespace scip_optimum;
   if( !std::isfinite(minimum) || !publicationAllowed(scip, minimum, witness, stored) )
      return FALSE;
   /* A published binary64 bound is reported back through SCIP's own retransform. */
   const SCIP_Real origvalue = int(SCIPgetObjsense(scip)) * SCIPgetSolOrigObj(scip, witness);
   const SCIP_Real transported = int(SCIPgetObjsense(scip)) * SCIPretransformObj(scip, minimum);
   if( !std::isfinite(transported) )
      return FALSE;
   const Rational epsilon = publicationEpsilon(scip);
   return abs(Rational(transported) - originalMinimum(scip, minimum)) <= epsilon
      && abs(Rational(origvalue) - Rational(transported)) <= epsilon;
}

extern "C" SCIP_SOL* SCIPoptimumBestWithValues(SCIP* scip, SCIP_SOL* witness)
{
   return scip_optimum::bestWithValues(scip, witness);
}
