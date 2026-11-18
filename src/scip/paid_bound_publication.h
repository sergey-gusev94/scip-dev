/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */

/**@file   paid_bound_publication.h
 * @brief  incumbent guard and outward transport for publishing a paid bound
 *
 * A paid bound holds for every accepted point, so it may be installed as a dual bound in a continuing
 * search. Before installation it is compared exactly (no epsilon) with every stored solution in both
 * objective units, and it is installed as the largest binary64 value at most its exact transport.
 * cpp_rational is exact even when SCIP is built without GMP. The exact-optimum exception has its own
 * guards in optimum_publication.h.
 */
#ifndef SCIP_PAID_BOUND_PUBLICATION_H
#define SCIP_PAID_BOUND_PUBLICATION_H

#include "scip/scip.h"
#include <boost/multiprecision/cpp_int.hpp>
#include <cmath>

namespace scip_paidbound
{
using Rational = boost::multiprecision::cpp_rational;
}

/* Paid bounds (not the exact-optimum exception). `original` is an exact lower
 * bound in original minimized units, objsense * (original objective). The
 * transport inverts SCIPprobInternObjval exactly and rounds down, so the
 * installed transformed bound never exceeds the proved one. */
static inline SCIP_Bool SCIPpaidBoundTransport(SCIP* scip,
   const scip_paidbound::Rational& original, SCIP_Real* transformed)
{
   using namespace scip_paidbound;
   const SCIP_Real scale = SCIPgetTransObjscale(scip);
   if( !(scale > 0.0) || !std::isfinite(scale) )
      return FALSE;
   const Rational exact = (original
      - int(SCIPgetObjsense(scip)) * Rational(SCIPgetOrigObjoffset(scip))) / Rational(scale)
      - Rational(SCIPgetTransObjoffset(scip));
   SCIP_Real value = exact.convert_to<SCIP_Real>();
   for( int i = 0; std::isfinite(value) && Rational(value) > exact; ++i )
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
   const scip_paidbound::Rational& original)
{
   using namespace scip_paidbound;
   SCIP_SOL** sols = SCIPgetSols(scip);
   for( int i = 0; i < SCIPgetNSols(scip); ++i )
   {
      const SCIP_Real transvalue = SCIPgetSolTransObj(scip, sols[i]);
      const SCIP_Real origvalue = int(SCIPgetObjsense(scip)) * SCIPgetSolOrigObj(scip, sols[i]);
      if( !std::isfinite(transvalue) || !std::isfinite(origvalue) || transvalue < transformed
         || Rational(origvalue) < original )
         return FALSE;
   }
   return TRUE;
}
#endif
