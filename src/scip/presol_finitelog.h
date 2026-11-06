#ifndef SCIP_PRESOL_FINITELOG_H
#define SCIP_PRESOL_FINITELOG_H
#include "scip/def.h"
#include "scip/type_retcode.h"
#include "scip/type_scip.h"
#ifdef __cplusplus
extern "C"
{
#endif
   SCIP_EXPORT SCIP_RETCODE SCIPincludePresolFinitelog (SCIP *scip);
   /** Bounded additive source-graph strengthening, called before transformation. */
   SCIP_EXPORT SCIP_RETCODE SCIPpresolveFinitelogOriginal (SCIP *scip);
#ifdef __cplusplus
}
#endif
#endif
