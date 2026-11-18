/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */

/**@file   optimum_publication.cpp
 * @brief  guards for publishing a certified exact optimum without a tolerance allowance
 */

#include "scip/optimum_publication.h"

extern "C" SCIP_Bool SCIPoptimumIncumbentsCompatible(SCIP* scip, SCIP_Real minimum)
{
   return scip_optimum::incumbentsCompatible(scip, minimum);
}

extern "C" SCIP_Bool SCIPoptimumPublicationAllowed(SCIP* scip, SCIP_Real minimum, SCIP_SOL* witness, SCIP_Bool stored)
{
   return scip_optimum::publicationAllowed(scip, minimum, witness, stored);
}

extern "C" SCIP_SOL* SCIPoptimumBestWithValues(SCIP* scip, SCIP_SOL* witness)
{
   return scip_optimum::bestWithValues(scip, witness);
}
