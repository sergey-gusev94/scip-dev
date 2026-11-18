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

/* Paid bounds (not the exact-optimum exception). `original` is an exact lower
 * bound in original minimized units, objsense * (original objective). The
 * transport inverts SCIPprobInternObjval exactly and rounds down, so the
 * installed transformed bound never exceeds the proved one. */
static inline SCIP_Bool SCIPpaidBoundTransport(SCIP* scip,
   const scip_booleanlowreach::ObjectiveRational& original, SCIP_Real* transformed)
{
   using namespace scip_booleanlowreach;
   const SCIP_Real scale = SCIPgetTransObjscale(scip);
   if( !(scale > 0.0) || !std::isfinite(scale) )
      return FALSE;
   const ObjectiveRational exact = (original
      - int(SCIPgetObjsense(scip)) * ObjectiveRational(SCIPgetOrigObjoffset(scip))) / ObjectiveRational(scale)
      - ObjectiveRational(SCIPgetTransObjoffset(scip));
   SCIP_Real value = exact.convert_to<SCIP_Real>();
   for( int i = 0; std::isfinite(value) && ObjectiveRational(value) > exact; ++i )
   {
      if( i == 16 )
         return FALSE;
      value = std::nextafter(value, -INFINITY);
   }
   if( !std::isfinite(value) || SCIPisInfinity(scip, std::fabs(value)) )
      return FALSE;
   *transformed = value;
   return TRUE;
}

/* Incumbent guard of a paid bound: every stored solution must lie on or above
 * the bound in both units, compared exactly (no epsilon). */
static inline SCIP_Bool SCIPpaidBoundIncumbentsCompatible(SCIP* scip, SCIP_Real transformed,
   const scip_booleanlowreach::ObjectiveRational& original)
{
   using namespace scip_booleanlowreach;
   SCIP_SOL** sols = SCIPgetSols(scip);
   for( int i = 0; i < SCIPgetNSols(scip); ++i )
   {
      const SCIP_Real transvalue = SCIPgetSolTransObj(scip, sols[i]);
      const SCIP_Real origvalue = int(SCIPgetObjsense(scip)) * SCIPgetSolOrigObj(scip, sols[i]);
      if( !std::isfinite(transvalue) || !std::isfinite(origvalue) || transvalue < transformed
         || ObjectiveRational(origvalue) < original )
         return FALSE;
   }
   return TRUE;
}
#endif
