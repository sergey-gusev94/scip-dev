#ifndef SCIP_TERMWISE_H
#define SCIP_TERMWISE_H
#include "scip/scip.h"
#include "scip/type_expr.h"
#include "scip/type_misc.h"
#ifdef __cplusplus
extern "C"
{
#endif
   /* Private exact certificate engine of nlhdlr_convex. */
   SCIP_EXPORT void *SCIPtermwiseWorkCreate(void);
   SCIP_EXPORT void SCIPtermwiseMarkUsed(void *work);
   SCIP_EXPORT void SCIPtermwiseWorkFree(SCIP *scip, void **work);
   SCIP_EXPORT void *SCIPtermwiseCertify(SCIP *scip, SCIP_EXPR *expr, void *work, SCIP_EXPRCURV *curvature);
   SCIP_EXPORT void SCIPtermwiseFree(void **proof);
   SCIP_EXPORT SCIP_RETCODE SCIPtermwiseEstimate(SCIP *scip, void *proof, SCIP_SOL *sol,
                                                 SCIP_ROWPREP *rowprep, SCIP_Bool *success);
   SCIP_EXPORT SCIP_Bool SCIPtermwiseValidate(void *proof, SCIP_VAR *auxvar, SCIP_ROWPREP *rowprep);
   SCIP_EXPORT SCIP_Bool SCIPtermwiseValidateRow(void *proof, SCIP_VAR *auxvar, SCIP_ROW *row);
#ifdef __cplusplus
}
#endif
#endif
