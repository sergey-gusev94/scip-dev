/* The termwise proof box must contain every point the presolved model accepts.
 *
 * The original row 10 x >= 0 accepts x >= -1e-7. Presolve turns it into the
 * bound x >= 0 and deletes it, and the bound check accepts x >= -1e-6. The
 * point x = -9e-7 therefore passes the presolved checks and fails the
 * original ones; the box must still contain it.
 */
#include "scip/termwise.cpp"
#include "scip/scipdefplugins.h"
#include <cstdio>
#include <cstdlib>

#define CHECK(c)                                                                                             \
   do                                                                                                        \
   {                                                                                                         \
      if (!(c))                                                                                              \
      {                                                                                                      \
         std::fprintf(stderr, "check failed at %s:%d: %s\n", __FILE__, __LINE__, #c);                        \
         std::exit(1);                                                                                       \
      }                                                                                                      \
   } while (0)
#define CALL(c) CHECK((c) == SCIP_OKAY)

int main()
{
   SCIP *scip = nullptr;
   SCIP_VAR *x = nullptr, *tx = nullptr;
   SCIP_CONS *row = nullptr;
   CALL(SCIPcreate(&scip));
   CALL(SCIPincludeDefaultPlugins(scip));
   CALL(SCIPsetIntParam(scip, "display/verblevel", 0));
   CALL(SCIPcreateProbBasic(scip, "termwise box"));
   CALL(SCIPcreateVarBasic(scip, &x, "x", -1, 1, 0, SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(scip, x));
   double ten = 10;
   CALL(SCIPcreateConsBasicLinear(scip, &row, "scaled", 1, &x, &ten, 0, SCIPinfinity(scip)));
   CALL(SCIPaddCons(scip, row));
   CALL(SCIPreleaseCons(scip, &row));
   // Keep x active: no dual fixing of the unused variable.
   CALL(SCIPsetBoolParam(scip, "misc/allowstrongdualreds", FALSE));
   CALL(SCIPsetBoolParam(scip, "misc/allowweakdualreds", FALSE));
   CALL(SCIPpresolve(scip));
   CALL(SCIPgetTransformedVar(scip, x, &tx));
   // Premise: the row became the bound x >= 0 and was deleted.
   CHECK(SCIPvarIsActive(tx) && SCIPvarGetLbGlobal(tx) == 0 && SCIPgetNConss(scip) == 0);
   SCIP_SOL *sol = nullptr;
   SCIP_Bool presolved = FALSE, original = TRUE;
   CALL(SCIPcreateSol(scip, &sol, nullptr));
   CALL(SCIPsetSolVal(scip, sol, tx, -9e-7));
   CALL(SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &presolved));
   CALL(SCIPcheckSolOrig(scip, sol, &original, FALSE, TRUE));
   CHECK(presolved && !original);
   CALL(SCIPfreeSol(scip, &sol));
   Bounds box = acceptedbox(scip, tx);
   CHECK(box.lowerfinite && box.lower <= Rat(-9) / Rat(10000000));
   // Every presolved bound in [cut - radius, cut + radius] is covered with its
   // own allowance: the lower end stays below -2e-6 + O(eps^2).
   CHECK(box.lower < Rat(-19) / Rat(10000000));
   CHECK(box.upperfinite && box.upper > 1);
   CALL(SCIPreleaseVar(scip, &x));
   CALL(SCIPfree(&scip));

   // With numerics/epsilon = 1e-4, presolve snaps the bound -5e-6 of the row
   // 10 x <= -5e-5 to 0, and the bound check accepts x up to 1e-6.
   CALL(SCIPcreate(&scip));
   CALL(SCIPincludeDefaultPlugins(scip));
   CALL(SCIPsetIntParam(scip, "display/verblevel", 0));
   CALL(SCIPsetRealParam(scip, "numerics/epsilon", 1e-4));
   CALL(SCIPcreateProbBasic(scip, "termwise snap"));
   CALL(SCIPcreateVarBasic(scip, &x, "x", -1, 1, 0, SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(scip, x));
   CALL(SCIPcreateConsBasicLinear(scip, &row, "snapped", 1, &x, &ten, -SCIPinfinity(scip), -5e-5));
   CALL(SCIPaddCons(scip, row));
   CALL(SCIPreleaseCons(scip, &row));
   CALL(SCIPsetBoolParam(scip, "misc/allowstrongdualreds", FALSE));
   CALL(SCIPsetBoolParam(scip, "misc/allowweakdualreds", FALSE));
   CALL(SCIPpresolve(scip));
   CALL(SCIPgetTransformedVar(scip, x, &tx));
   CHECK(SCIPvarIsActive(tx) && SCIPvarGetUbGlobal(tx) == 0 && SCIPgetNConss(scip) == 0);
   box = acceptedbox(scip, tx);
   CHECK(box.upperfinite && box.upper >= Rat(1) / Rat(1000000));
   CALL(SCIPreleaseVar(scip, &x));
   CALL(SCIPfree(&scip));
   std::printf("termwise box covers presolved bounds: passed\n");
   return 0;
}
