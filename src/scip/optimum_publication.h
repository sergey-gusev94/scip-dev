/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */

/**@file   optimum_publication.h
 * @brief  guards for publishing a certified exact optimum without a tolerance allowance
 *
 * A feature that proves the optimum m may publish it (a bound at m, or fixings that close on m)
 * only under the exact-optimum exception: its witness is stored and is SCIP's best solution, the
 * witness objective is within min(epsilon, 1e-9) of m in transformed and original units, and so is the primal
 * bound SCIP reports, which is also within that epsilon of the witness's original objective, SCIP's cutoff test
 * passes at m also within min(epsilon, 1e-9), and no stored solution lies below m minus that epsilon. Objectives are compared both as SCIP reports them and exactly from the stored values.
 * All comparisons are exact.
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
 *  that the witness objective and SCIP's own retransform of the binary64 minimum lie within
 *  min(epsilon, 1e-9) of the exact optimum in both units, that SCIP's upper bound is the witness objective
 *  (no stricter objective limit) and its retransform, which SCIP reports, lies within min(epsilon, 1e-9) of the
 *  optimum and of the witness's original objective, as reported and exactly, and that the outward binary64 image of the minimum passes SCIP's cutoff test, also within
 *  min(epsilon, 1e-9), so that SCIP closes on it. The witness pointer is read only if stored.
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
 *  SCIPtrySol() stores a copy of the witness, or none if SCIP considers an already stored solution equal (for
 *  example, one a heuristic found). SCIP's equality test uses epsilon; if the stored one differs from the
 *  witness at all, this returns NULL and the caller refuses.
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

/* Exact versions for an optimum that need not be a binary64 number. They omit the retransform check of the binary64
 * minimum in SCIPoptimumPublicationAllowed(), which concerns a published binary64 bound. */
namespace scip_optimum
{
using Rational = boost::multiprecision::cpp_rational;

/* Internal linkage: a translation unit may observe these through macros (as the shared-service publication
 * tests do), and its copies must not be merged with the library's in a static build. */
namespace
{

inline Rational publicationEpsilon(SCIP* scip)
{
   return std::min(Rational(SCIPepsilon(scip)), Rational(1) / 1000000000);
}

inline Rational originalMinimum(SCIP* scip, const Rational& minimum)
{
   return Rational(SCIPgetTransObjscale(scip)) * (minimum + Rational(SCIPgetTransObjoffset(scip)))
      + int(SCIPgetObjsense(scip)) * Rational(SCIPgetOrigObjoffset(scip));
}

/** Exact objective of a solution's stored values: transformed units without offset over the active
 *  variables, and original units over the original variables, sense-normalized. SCIP's own binary64 sums
 *  can round a difference away when several terms are nonzero. */
inline bool exactObjectives(SCIP* scip, SCIP_SOL* sol, Rational& transformed, Rational& original)
{
   transformed = 0;
   original = Rational(SCIPgetOrigObjoffset(scip));
   for( int i = 0; i < SCIPgetNVars(scip); ++i )
   {
      const SCIP_Real objective = SCIPvarGetObj(SCIPgetVars(scip)[i]);
      if( objective == 0.0 )
         continue;
      const SCIP_Real value = SCIPgetSolVal(scip, sol, SCIPgetVars(scip)[i]);
      if( !std::isfinite(objective) || !std::isfinite(value) || value == SCIP_INVALID )
         return false;
      transformed += Rational(objective) * Rational(value);
   }
   for( int i = 0; i < SCIPgetNOrigVars(scip); ++i )
   {
      const SCIP_Real objective = SCIPvarGetObj(SCIPgetOrigVars(scip)[i]);
      if( objective == 0.0 )
         continue;
      const SCIP_Real value = SCIPgetSolVal(scip, sol, SCIPgetOrigVars(scip)[i]);
      if( !std::isfinite(objective) || !std::isfinite(value) || value == SCIP_INVALID )
         return false;
      original += Rational(objective) * Rational(value);
   }
   original *= int(SCIPgetObjsense(scip));
   return true;
}

/** Both SCIP's reported objectives and the exact objectives of the stored values, in both units. */
inline bool objectivesWithin(SCIP* scip, SCIP_SOL* sol, const Rational& minimum, const Rational& epsilon,
   bool below)
{
   const Rational original = originalMinimum(scip, minimum);
   const SCIP_Real transvalue = SCIPgetSolTransObj(scip, sol);
   const SCIP_Real origvalue = int(SCIPgetObjsense(scip)) * SCIPgetSolOrigObj(scip, sol);
   Rational transexact, origexact;
   if( !std::isfinite(transvalue) || !std::isfinite(origvalue) || !exactObjectives(scip, sol, transexact, origexact) )
      return false;
   const Rational values[2][2] = {{Rational(transvalue), transexact}, {Rational(origvalue), origexact}};
   const Rational targets[2] = {minimum, original};
   for( int unit = 0; unit < 2; ++unit )
      for( const Rational& value : values[unit] )
         if( below ? value < targets[unit] - epsilon : abs(value - targets[unit]) > epsilon )
            return false;
   return true;
}

inline bool incumbentsCompatible(SCIP* scip, const Rational& minimum)
{
   const Rational epsilon = publicationEpsilon(scip);
   SCIP_SOL** sols = SCIPgetSols(scip);
   for( int i = 0; i < SCIPgetNSols(scip); ++i )
      if( !objectivesWithin(scip, sols[i], minimum, epsilon, true) )
         return false;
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

/** SCIP closes on the optimum only if the largest binary64 number at or below it passes SCIP's cutoff test. That
 *  test allows SCIP's epsilon, which may exceed 1e-9; the closure must also hold within min(epsilon, 1e-9), exactly. */
inline bool closesAt(SCIP* scip, const Rational& minimum)
{
   double lower = minimum.convert_to<double>();
   const SCIP_Real cutoffbound = SCIPgetCutoffbound(scip);
   if( !std::isfinite(lower) || !std::isfinite(cutoffbound) )
      return false;
   if( Rational(lower) > minimum )
      lower = std::nextafter(lower, -HUGE_VAL);
   return SCIPisGE(scip, lower, cutoffbound) && Rational(lower) >= Rational(cutoffbound) - publicationEpsilon(scip);
}

/** Once SCIP closes, it reports both bounds as its retransform of the upper bound; that number must lie within
 *  min(epsilon, 1e-9) of the optimum in original units, and of the witness's original objective both as SCIP reports
 *  it and exactly from its stored values. Each of them may lie within the epsilon of the optimum but on opposite sides.
 *  A witness stored in original space has its own original objective, which the round trip through the transformed
 *  space need not reproduce; a transformed witness's original objective is that round trip, which need not match the
 *  exact objective of its values. */
inline bool reportedWithin(SCIP* scip, const Rational& minimum, SCIP_SOL* witness)
{
   const SCIP_Real reported = int(SCIPgetObjsense(scip)) * SCIPretransformObj(scip, SCIPgetUpperbound(scip));
   const SCIP_Real origvalue = int(SCIPgetObjsense(scip)) * SCIPgetSolOrigObj(scip, witness);
   Rational transexact, origexact;
   if( !std::isfinite(reported) || !std::isfinite(origvalue) || !exactObjectives(scip, witness, transexact, origexact) )
      return false;
   const Rational epsilon = publicationEpsilon(scip);
   return abs(Rational(reported) - originalMinimum(scip, minimum)) <= epsilon
      && abs(Rational(reported) - Rational(origvalue)) <= epsilon && abs(Rational(reported) - origexact) <= epsilon;
}

inline bool publicationAllowed(SCIP* scip, const Rational& minimum, SCIP_SOL* witness, SCIP_Bool stored)
{
   /* SCIPtrySolFree() retains this object only if stored. Compare identity before reading it:
    * acceptance events may have installed a better solution. */
   /* SCIP reports its upper bound as the primal bound. A stricter objective limit supplies that bound,
    * and SCIP would then report a value no stored point attains. */
   return stored && SCIPgetBestSol(scip) == witness && incumbentsCompatible(scip, minimum)
      && objectivesWithin(scip, witness, minimum, publicationEpsilon(scip), false)
      && SCIPgetUpperbound(scip) == SCIPgetSolTransObj(scip, witness) && closesAt(scip, minimum)
      && reportedWithin(scip, minimum, witness);
}

/** see SCIPoptimumIncumbentsCompatible() */
inline bool incumbentsCompatible(SCIP* scip, SCIP_Real minimum)
{
   return std::isfinite(minimum) && incumbentsCompatible(scip, Rational(minimum));
}

/** see SCIPoptimumPublicationAllowed(): a published binary64 bound is also reported back through SCIP's own
 *  retransform */
inline bool publicationAllowed(SCIP* scip, SCIP_Real minimum, SCIP_SOL* witness, SCIP_Bool stored)
{
   if( !std::isfinite(minimum) || !publicationAllowed(scip, Rational(minimum), witness, stored) )
      return false;
   const SCIP_Real origvalue = int(SCIPgetObjsense(scip)) * SCIPgetSolOrigObj(scip, witness);
   const SCIP_Real transported = int(SCIPgetObjsense(scip)) * SCIPretransformObj(scip, minimum);
   if( !std::isfinite(transported) )
      return false;
   const Rational epsilon = publicationEpsilon(scip);
   return abs(Rational(transported) - originalMinimum(scip, Rational(minimum))) <= epsilon
      && abs(Rational(origvalue) - Rational(transported)) <= epsilon;
}
}
}
#endif

#endif
