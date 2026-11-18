/* Registered adoption checks: refusal is enforced, not only applied at storage.
 *
 * When enforcement accepts a node's solution, SCIP closes the node as a feasible leaf and stores the solution.
 * A check that refused only at storage would close the node without a stored solution and lose its region.
 */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/solution_adoption.h"
#include "scip/struct_scip.h"
#include "scip/struct_set.h"
#include <stdio.h>
#include <stdlib.h>

#define CHECK(c)                                                                                             \
   do                                                                                                        \
   {                                                                                                         \
      if (!(c))                                                                                              \
      {                                                                                                      \
         fprintf(stderr, "check failed at %s:%d: %s\n", __FILE__, __LINE__, #c);                             \
         exit(1);                                                                                            \
      }                                                                                                      \
   } while (0)
#define CALL(c) CHECK((c) == SCIP_OKAY)

/* refuses every solution with x > 0.5; data is the original variable x */
static SCIP_Bool refuseLarge(SCIP *scip, SCIP_SOL *sol, void *data)
{
   return SCIPgetSolVal(scip, sol, (SCIP_VAR *)data) <= 0.5;
}

static SCIP *model(SCIP_VARTYPE type, SCIP_VAR **x)
{
   SCIP *scip = NULL;
   SCIP_VAR *y = NULL;
   SCIP_CONS *row = NULL;
   SCIP_VAR *vars[2];
   double ones[2] = {1, 1};
   CALL(SCIPcreate(&scip));
   CALL(SCIPincludeDefaultPlugins(scip));
   CALL(SCIPsetIntParam(scip, "display/verblevel", 0));
   CALL(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE));
   CALL(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
   CALL(SCIPsetRealParam(scip, "limits/time", 20));
   CALL(SCIPcreateProbBasic(scip, "adoption"));
   /* min -2x - y, x + y <= 1: the LP optimum x = 1, y = 0 is integral and refused */
   CALL(SCIPcreateVarBasic(scip, x, "x", 0, 1, -2, type));
   CALL(SCIPcreateVarBasic(scip, &y, "y", 0, 1, -1, type));
   CALL(SCIPaddVar(scip, *x));
   CALL(SCIPaddVar(scip, y));
   vars[0] = *x;
   vars[1] = y;
   CALL(SCIPcreateConsBasicLinear(scip, &row, "sum", 2, vars, ones, -SCIPinfinity(scip), 1));
   CALL(SCIPaddCons(scip, row));
   CALL(SCIPreleaseCons(scip, &row));
   CALL(SCIPreleaseVar(scip, &y));
   CHECK(SCIPaddAdoptionCheck(scip, refuseLarge, *x));
   return scip;
}

int main(void)
{
   SCIP *scip;
   SCIP_VAR *x = NULL;
   int i;

   /* Integer variables: the refused leaf is branched on, and the accepted optimum x = 0, y = 1 is found. A
    * refusal at storage alone would close the root as a feasible leaf and report the problem infeasible. */
   scip = model(SCIP_VARTYPE_BINARY, &x);
   CALL(SCIPsolve(scip));
   CHECK(SCIPgetStatus(scip) == SCIP_STATUS_OPTIMAL);
   CHECK(SCIPisEQ(scip, SCIPgetPrimalbound(scip), -1) && SCIPisEQ(scip, SCIPgetDualbound(scip), -1));
   for (i = 0; i < SCIPgetNSols(scip); ++i)
      CHECK(SCIPgetSolVal(scip, SCIPgetSols(scip)[i], x) <= 0.5);
   CHECK(scip->set->nadoptionchecks == 1);
   CALL(SCIPreleaseVar(scip, &x));
   CALL(SCIPfree(&scip));

   /* Continuous variables: no branching separates the refused LP optimum. The solve stops with the root open,
    * so the reported dual bound still covers its region (the accepted optimum is -1.5 at x = 0.5, y = 0.5). */
   scip = model(SCIP_VARTYPE_CONTINUOUS, &x);
   CALL(SCIPsolve(scip));
   CHECK(SCIPgetStatus(scip) == SCIP_STATUS_USERINTERRUPT);
   CHECK(SCIPgetDualbound(scip) <= -1.5);
   for (i = 0; i < SCIPgetNSols(scip); ++i)
      CHECK(SCIPgetSolVal(scip, SCIPgetSols(scip)[i], x) <= 0.5);
   CALL(SCIPreleaseVar(scip, &x));
   CALL(SCIPfree(&scip));

   /* Registry: a repeated registration is one entry, removal is by check and data, a full registry refuses. */
   CALL(SCIPcreate(&scip));
   {
      int data[SCIP_MAXADOPTIONCHECKS + 1];
      CHECK(SCIPaddAdoptionCheck(scip, refuseLarge, &data[0]));
      CHECK(SCIPaddAdoptionCheck(scip, refuseLarge, &data[0]));
      CHECK(scip->set->nadoptionchecks == 1);
      for (i = 1; i < SCIP_MAXADOPTIONCHECKS; ++i)
         CHECK(SCIPaddAdoptionCheck(scip, refuseLarge, &data[i]));
      CHECK(!SCIPaddAdoptionCheck(scip, refuseLarge, &data[SCIP_MAXADOPTIONCHECKS]));
      SCIPremoveAdoptionCheck(scip, refuseLarge, &data[0]);
      CHECK(scip->set->nadoptionchecks == SCIP_MAXADOPTIONCHECKS - 1 && scip->set->adoptiondata[0] == &data[1]);
      SCIPremoveAdoptionCheck(scip, refuseLarge, &data[0]);
      CHECK(scip->set->nadoptionchecks == SCIP_MAXADOPTIONCHECKS - 1);
      for (i = 1; i < SCIP_MAXADOPTIONCHECKS; ++i)
         SCIPremoveAdoptionCheck(scip, refuseLarge, &data[i]);
      CHECK(scip->set->nadoptionchecks == 0);
   }
   CALL(SCIPfree(&scip));
   printf("adoption checks are enforced: passed\n");
   return 0;
}
