/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#ifndef SCIP_BOOLEANLOWREACH_PUBLICATION_H
#define SCIP_BOOLEANLOWREACH_PUBLICATION_H
#include "scip/scip.h"
/* Objective values are in SCIP's transformed minimization units. */
static inline SCIP_Bool SCIPbooleanIncumbentsCompatible(SCIP *scip, SCIP_Real minimum)
{
   SCIP_SOL **sols = SCIPgetSols(scip);
   int i;
   for (i = 0; i < SCIPgetNSols(scip); ++i)
      if (SCIPgetSolTransObj(scip, sols[i]) < minimum - SCIPfeastol(scip))
         return FALSE;
   return TRUE;
}
static inline SCIP_Bool SCIPbooleanPublicationAllowed(SCIP *scip, SCIP_Real minimum,
                                                      SCIP_Bool stored)
{
   return stored && SCIPbooleanIncumbentsCompatible(scip, minimum);
}
#endif
