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

static SCIP_RETCODE ownEnforcement(SCIP *scip, SCIP_SOL *sol, SCIP_RESULT *result, void *data)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

/* a certificate that paid for feastol 1e-7 while SCIP runs at 1e-6: a changed premise */
static SCIP_Bool stalePremise(SCIP *scip, SCIP_SOL *sol, void *data)
{
   return SCIPadoptionAcceptedByOriginal(scip, sol, 1e-7, FALSE);
}

static SCIP *model(SCIP_VARTYPE type, SCIP_VAR **x, SCIP_ADOPTIONCHECK check)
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
   CHECK(!SCIPaddAdoptionCheck(scip, check, *x)); /* needs the transformed problem */
   CALL(SCIPtransformProb(scip));
   CHECK(SCIPaddAdoptionCheck(scip, check, *x));
   CHECK(SCIPconshdlrGetNConss(SCIPfindConshdlr(scip, "adoption")) == 1);
   return scip;
}

int main(void)
{
   SCIP *scip;
   SCIP_VAR *x = NULL;
   int i;

   /* Integer variables: the refused root is branched on, and the accepted point x = 0, y = 1 is found. The node
    * x = 1, y = 0 has all variables fixed; under the tolerances it can still contain accepted points, so it is
    * kept open and the solve stops. A refusal at storage alone would close the root as a feasible leaf and
    * report the problem infeasible; a cutoff of the fixed node would claim optimality at -1. */
   scip = model(SCIP_VARTYPE_BINARY, &x, refuseLarge);
   CALL(SCIPsolve(scip));
   CHECK(SCIPgetStatus(scip) == SCIP_STATUS_USERINTERRUPT);
   CHECK(SCIPgetDualbound(scip) <= -2 + 1e-9);
   for (i = 0; i < SCIPgetNSols(scip); ++i)
      CHECK(SCIPgetSolVal(scip, SCIPgetSols(scip)[i], x) <= 0.5);
   CHECK(scip->set->nadoptionchecks == 1);
   CALL(SCIPreleaseVar(scip, &x));
   CALL(SCIPfree(&scip));

   /* Continuous variables: no branching separates the refused LP optimum. The solve stops with the root open,
    * so the reported dual bound still covers its region (the accepted optimum is -1.5 at x = 0.5, y = 0.5). */
   scip = model(SCIP_VARTYPE_CONTINUOUS, &x, refuseLarge);
   CALL(SCIPsolve(scip));
   CHECK(SCIPgetStatus(scip) == SCIP_STATUS_USERINTERRUPT);
   CHECK(SCIPgetDualbound(scip) <= -1.5);
   for (i = 0; i < SCIPgetNSols(scip); ++i)
      CHECK(SCIPgetSolVal(scip, SCIPgetSols(scip)[i], x) <= 0.5);
   CALL(SCIPreleaseVar(scip, &x));
   CALL(SCIPfree(&scip));

   /* A changed premise refuses without testing the point: the solve stops with the node open instead of
    * cutting it off. */
   scip = model(SCIP_VARTYPE_BINARY, &x, stalePremise);
   CALL(SCIPsolve(scip));
   CHECK(SCIPgetStatus(scip) == SCIP_STATUS_USERINTERRUPT);
   CHECK(SCIPgetDualbound(scip) <= -2 + 1e-9 && SCIPgetNSols(scip) == 0);
   CALL(SCIPreleaseVar(scip, &x));
   CALL(SCIPfree(&scip));

   /* Original integrality: presolve aggregates x := 2y. At y = 3 + 9e-7 the transformed integrality check and
    * SCIPcheckSolOrig pass, but x = 6 + 1.8e-6 fails the original integrality check. */
   {
      SCIP_VAR *y = NULL, *tx = NULL, *ty = NULL, *pair[2];
      SCIP_CONS *row = NULL;
      SCIP_SOL *sol = NULL;
      SCIP_Bool feasible = FALSE;
      double coefs[2] = {1, -2};
      CALL(SCIPcreate(&scip));
      CALL(SCIPincludeDefaultPlugins(scip));
      CALL(SCIPsetIntParam(scip, "display/verblevel", 0));
      CALL(SCIPsetBoolParam(scip, "misc/allowstrongdualreds", FALSE));
      CALL(SCIPsetBoolParam(scip, "misc/allowweakdualreds", FALSE));
      CALL(SCIPcreateProbBasic(scip, "aggregated integer"));
      CALL(SCIPcreateVarBasic(scip, &x, "x", 0, 20, 0, SCIP_VARTYPE_INTEGER));
      CALL(SCIPcreateVarBasic(scip, &y, "y", 0, 10, -1, SCIP_VARTYPE_INTEGER));
      CALL(SCIPaddVar(scip, x));
      CALL(SCIPaddVar(scip, y));
      pair[0] = x;
      pair[1] = y;
      CALL(SCIPcreateConsBasicLinear(scip, &row, "double", 2, pair, coefs, 0, 0));
      CALL(SCIPaddCons(scip, row));
      CALL(SCIPreleaseCons(scip, &row));
      CALL(SCIPpresolve(scip));
      CALL(SCIPgetTransformedVar(scip, x, &tx));
      CALL(SCIPgetTransformedVar(scip, y, &ty));
      CHECK(!SCIPvarIsActive(tx) && SCIPvarIsActive(ty));
      CALL(SCIPcreateSol(scip, &sol, NULL));
      CALL(SCIPsetSolVal(scip, sol, ty, 3 + 9e-7));
      CALL(SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE));
      CHECK(feasible);
      CHECK(!SCIPadoptionAcceptedByOriginal(scip, sol, SCIPfeastol(scip), FALSE));
      CALL(SCIPsetSolVal(scip, sol, ty, 3));
      CHECK(SCIPadoptionAcceptedByOriginal(scip, sol, SCIPfeastol(scip), FALSE));
      CALL(SCIPfreeSol(scip, &sol));
      CALL(SCIPreleaseVar(scip, &x));
      CALL(SCIPreleaseVar(scip, &y));
      CALL(SCIPfree(&scip));
   }

   /* Registry: a repeated registration is one entry, removal is by check and data, a full registry refuses. */
   CALL(SCIPcreate(&scip));
   CALL(SCIPincludeDefaultPlugins(scip));
   CALL(SCIPcreateProbBasic(scip, "registry"));
   CALL(SCIPtransformProb(scip));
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
      /* a check with its own enforcement adds no constraint and is not counted as the handler's */
      {
         int custom;
         SCIP_SET *set = scip->set;
         SCIPremoveAdoptionCheck(scip, refuseLarge, &data[1]);
         CHECK(SCIPaddAdoptionHooks(scip, refuseLarge, ownEnforcement, NULL, &custom));
         CHECK(SCIPgetNAdoptionChecks(scip) == SCIP_MAXADOPTIONCHECKS - 2);
         CHECK(set->adoptionenforce[set->nadoptionchecks - 1] == ownEnforcement);
         CHECK(SCIPconshdlrGetNConss(SCIPfindConshdlr(scip, "adoption")) == 1);
         SCIPremoveAdoptionCheck(scip, refuseLarge, &custom);
         CHECK(SCIPgetNAdoptionChecks(scip) == SCIP_MAXADOPTIONCHECKS - 2);
         CHECK(SCIPaddAdoptionCheck(scip, refuseLarge, &data[1]));
      }
      /* one activating constraint, however many checks */
      CHECK(SCIPconshdlrGetNConss(SCIPfindConshdlr(scip, "adoption")) == 1);
      for (i = 1; i < SCIP_MAXADOPTIONCHECKS; ++i)
         SCIPremoveAdoptionCheck(scip, refuseLarge, &data[i]);
      CHECK(scip->set->nadoptionchecks == 0);
   }
   CALL(SCIPfree(&scip));
   printf("adoption checks are enforced: passed\n");
   return 0;
}
