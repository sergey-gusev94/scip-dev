/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */

/**@file   optimum_publication.h
 * @brief  guards for publishing a certified exact optimum without a tolerance allowance
 *
 * A feature that proves the optimum m may publish it (a bound at m, or fixings that close on m)
 * only under the exact-optimum exception: its witness is stored and is SCIP's best solution, the
 * witness objective is within min(epsilon, 1e-9) of m in transformed and original units, and no
 * stored solution lies below m minus that epsilon. All comparisons are exact.
 *
 * @p minimum is m in transformed minimization units without the transformed objective offset,
 * the units of SCIPgetSolTransObj(). It is transported to original units exactly, through the
 * objective scale and both offsets. cpp_rational is exact even when SCIP is built without GMP.
 */

#ifndef SCIP_OPTIMUM_PUBLICATION_H
#define SCIP_OPTIMUM_PUBLICATION_H

#include "scip/scip.h"

#ifdef __cplusplus
extern "C" {
#endif

/** returns TRUE if no stored solution lies below minimum - min(epsilon, 1e-9) in either objective unit */
SCIP_EXPORT
SCIP_Bool SCIPoptimumIncumbentsCompatible(
   SCIP*                 scip,               /**< SCIP data structure */
   SCIP_Real             minimum             /**< exact optimum, transformed units without offset */
   );

/** returns TRUE if the stored witness may carry the publication of minimum
 *
 *  Requires that the witness was stored and is SCIP's best solution, that all incumbents are compatible,
 *  and that the witness objective and SCIP's own retransform of the binary64 minimum lie within
 *  min(epsilon, 1e-9) of the exact optimum in both units. The witness pointer is read only if stored.
 */
SCIP_EXPORT
SCIP_Bool SCIPoptimumPublicationAllowed(
   SCIP*                 scip,               /**< SCIP data structure */
   SCIP_Real             minimum,            /**< exact optimum, transformed units without offset */
   SCIP_SOL*             witness,            /**< stored witness: the object SCIPtrySolFree() kept, or
                                              *   the result of SCIPoptimumBestWithValues() */
   SCIP_Bool             stored              /**< whether the witness is stored */
   );

/** returns SCIP's best solution if it has exactly the values of a witness on every original and every active
 *  variable, else NULL
 *
 *  SCIPtrySol() stores a copy of the witness, or none if an equal solution is already stored (for example, one
 *  a heuristic found). Either way the stored witness is then this best solution.
 */
SCIP_EXPORT
SCIP_SOL* SCIPoptimumBestWithValues(
   SCIP*                 scip,               /**< SCIP data structure */
   SCIP_SOL*             witness             /**< checked witness, submitted with SCIPtrySol() */
   );

#ifdef __cplusplus
}

#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <cmath>

/* Exact versions for an optimum that need not be a binary64 number. A feature that publishes
 * fixings rather than a binary64 bound uses these; they omit the retransform check. */
namespace scip_optimum
{
using Rational = boost::multiprecision::cpp_rational;

inline Rational publicationEpsilon(SCIP* scip)
{
   return std::min(Rational(SCIPepsilon(scip)), Rational(1) / 1000000000);
}

inline Rational originalMinimum(SCIP* scip, const Rational& minimum)
{
   return Rational(SCIPgetTransObjscale(scip)) * (minimum + Rational(SCIPgetTransObjoffset(scip)))
      + int(SCIPgetObjsense(scip)) * Rational(SCIPgetOrigObjoffset(scip));
}

inline bool incumbentsCompatible(SCIP* scip, const Rational& minimum)
{
   const Rational epsilon = publicationEpsilon(scip);
   const Rational original = originalMinimum(scip, minimum);
   SCIP_SOL** sols = SCIPgetSols(scip);
   for( int i = 0; i < SCIPgetNSols(scip); ++i )
   {
      const SCIP_Real transvalue = SCIPgetSolTransObj(scip, sols[i]);
      const SCIP_Real origvalue = int(SCIPgetObjsense(scip)) * SCIPgetSolOrigObj(scip, sols[i]);
      if( !std::isfinite(transvalue) || !std::isfinite(origvalue)
         || Rational(transvalue) < minimum - epsilon || Rational(origvalue) < original - epsilon )
         return false;
   }
   return true;
}

/** see SCIPoptimumBestWithValues() */
inline SCIP_SOL* bestWithValues(SCIP* scip, SCIP_SOL* witness)
{
   SCIP_SOL* best = SCIPgetBestSol(scip);
   if( best == nullptr )
      return nullptr;
   for( int i = 0; i < SCIPgetNOrigVars(scip); ++i )
      if( SCIPgetSolVal(scip, best, SCIPgetOrigVars(scip)[i]) != SCIPgetSolVal(scip, witness, SCIPgetOrigVars(scip)[i]) )
         return nullptr;
   for( int i = 0; i < SCIPgetNVars(scip); ++i )
      if( SCIPgetSolVal(scip, best, SCIPgetVars(scip)[i]) != SCIPgetSolVal(scip, witness, SCIPgetVars(scip)[i]) )
         return nullptr;
   return best;
}

inline bool publicationAllowed(SCIP* scip, const Rational& minimum, SCIP_SOL* witness, SCIP_Bool stored)
{
   /* SCIPtrySolFree() retains this object only if stored. Compare identity before reading it:
    * acceptance events may have installed a better solution. */
   if( !stored || SCIPgetBestSol(scip) != witness || !incumbentsCompatible(scip, minimum) )
      return false;
   const SCIP_Real transvalue = SCIPgetSolTransObj(scip, witness);
   const SCIP_Real origvalue = int(SCIPgetObjsense(scip)) * SCIPgetSolOrigObj(scip, witness);
   if( !std::isfinite(transvalue) || !std::isfinite(origvalue) )
      return false;
   const Rational epsilon = publicationEpsilon(scip);
   return abs(Rational(transvalue) - minimum) <= epsilon
      && abs(Rational(origvalue) - originalMinimum(scip, minimum)) <= epsilon;
}
}
#endif

#endif
