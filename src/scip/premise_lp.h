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
   /* LP tolerances can be raised to numerics/epsilon. */
   return SCIPepsilon(scip) <= SCIPfeastol(scip)
      && SCIPgetBoolParam(scip, "lp/checkprimfeas", &primal) == SCIP_OKAY && primal
      && SCIPgetBoolParam(scip, "constraints/linear/checkrelmaxabs", &relmax) == SCIP_OKAY && !relmax;
}

/* Whether LP conversion preserves the stored coefficients under the
 * supported checking rules. Callers also enclose evaluation and loose
 * variable substitution and use distinct active columns. */
static inline SCIP_Bool SCIPpremiseRowLPStable(
   SCIP*                 scip,
   int                   nvals,
   const SCIP_Real*       vals
   )
{
   int i;
   if( !SCIPpremiseLPChecks(scip) )
      return FALSE;
   for( i = 0; i < nvals; ++i )
   {
      SCIP_Real a = vals[i];
      /* Match rowAddCoef and also cover a sign change on inserting a
       * negated column. Test exact equality even for large integers. */
      if( !isfinite(a) || (a != 0.0 && SCIPisZero(scip, a))
         || (SCIPisIntegral(scip, a) && SCIPround(scip, a) != a)
         || (SCIPisIntegral(scip, -a) && SCIPround(scip, -a) != -a) )
         return FALSE;
   }
   return TRUE;
}

#endif
