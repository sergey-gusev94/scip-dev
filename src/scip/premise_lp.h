/* Numerical admission for affine premises used by the benchmark features.
 * SPDX-License-Identifier: Apache-2.0
 */
#ifndef SCIP_PREMISE_LP_H
#define SCIP_PREMISE_LP_H

#include "scip/scip_numerics.h"
#include "scip/scip_param.h"
#include <math.h>

static inline SCIP_Bool SCIPpremiseLPChecks(SCIP* scip)
{
   SCIP_Bool primal;
   SCIP_Bool relmax;
   return SCIPgetBoolParam(scip, "lp/checkprimfeas", &primal) == SCIP_OKAY && primal
      && SCIPgetBoolParam(scip, "constraints/linear/checkrelmaxabs", &relmax) == SCIP_OKAY && !relmax;
}

/* Absolute allowance for the LP comparison, or SCIP_INVALID if the stored
 * coefficients can change when the row is built. LP feastol is capped by
 * feastol. Callers also enclose evaluation and use distinct active columns
 * (or account for exact binary negation). */
static inline SCIP_Real SCIPpremiseRowLPCharge(
   SCIP*                 scip,
   int                   nvals,
   const SCIP_Real*       vals
   )
{
   int i;
   if( !SCIPpremiseLPChecks(scip) )
      return SCIP_INVALID;
   for( i = 0; i < nvals; ++i )
   {
      SCIP_Real a = vals[i];
      /* Match rowAddCoef and also cover a sign change on inserting a
       * negated column. Test exact equality even for large integers. */
      if( !isfinite(a) || (a != 0.0 && SCIPisZero(scip, a))
         || (SCIPisIntegral(scip, a) && SCIPround(scip, a) != a)
         || (SCIPisIntegral(scip, -a) && SCIPround(scip, -a) != -a) )
         return SCIP_INVALID;
   }
   return SCIPfeastol(scip);
}

#endif
