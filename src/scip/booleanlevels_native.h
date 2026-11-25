/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#ifndef SCIP_BOOLEANLEVELS_NATIVE_H
#define SCIP_BOOLEANLEVELS_NATIVE_H
#include "scip/scip.h"
#include "scip/optimum_publication.h"

namespace scip_booleanlevels
{
/* Optional pre-submission check, retained from the measured routes. Exact
 * optimum publication itself must use SCIPoptimumPublicationAllowed(). */
static inline SCIP_Bool witnessObjectiveCompatible(SCIP* scip, SCIP_Real minimum, SCIP_Real objective)
{
   using scip_optimum::Rational;
   return std::isfinite(minimum) && std::isfinite(objective)
      && abs(Rational(objective) - Rational(minimum)) <= scip_optimum::publicationEpsilon(scip);
}
}

SCIP_RETCODE SCIPpresolveBooleanLevels(SCIP *scip, SCIP_Bool *applicable, SCIP_Bool *acted,
                                       int *changes, double maxseconds, SCIP_Bool largecap);
#endif
