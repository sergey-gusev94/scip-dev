/* Standalone exact-certificate tests; Criterion is not required. */
#include "scip/termwise.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/nlhdlr_convex.h"
#include "scip/pub_misc_rowprep.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <math.h>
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

int main(void)
{
   SCIP *scip = NULL;
   SCIP_VAR *x = NULL, *t = NULL, *aux = NULL;
   SCIP_EXPR *expr = NULL;
   SCIP_EXPRCURV curvature = SCIP_EXPRCURV_UNKNOWN;
   SCIP_SOL *sol = NULL;
   SCIP_ROWPREP *row = NULL;
   SCIP_Bool success;
   void *work = SCIPtermwiseWorkCreate();
   void *proof = NULL;
   CALL(SCIPcreate(&scip));
   CALL(SCIPincludeDefaultPlugins(scip));
   CALL(SCIPcreateProbBasic(scip, "termwise"));
   CALL(SCIPcreateVarBasic(scip, &t, "t", 1.0, 2.0, 0.0, SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(scip, t));
   CALL(SCIPcreateVarBasic(scip, &x, "x", 1.0, 2.0, 0.0, SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(scip, x));
   CALL(SCIPcreateVarBasic(scip, &aux, "aux", -100, 100, 0.0, SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(scip, aux));
   /* Constant denominator, with either bounded coordinate as the affine axis. */
   CALL(SCIPparseExpr(scip, &expr, "log(<t>*<x>)", NULL, NULL, NULL));
   proof = SCIPtermwiseCertify(scip, expr, work, &curvature);
   CHECK(proof != NULL);
   CHECK(curvature == SCIP_EXPRCURV_CONCAVE);
   CALL(SCIPcreateSol(scip, &sol, NULL));
   CALL(SCIPsetSolVal(scip, sol, t, 1.5));
   CALL(SCIPsetSolVal(scip, sol, x, 1.5));
   CALL(SCIPcreateRowprep(scip, &row, SCIP_SIDETYPE_LEFT, FALSE));
   CALL(SCIPtermwiseEstimate(scip, proof, sol, row, &success));
   CHECK(success);
   CALL(SCIPaddRowprepTerm(scip, row, aux, -1.0));
   CHECK(SCIPtermwiseValidate(proof, aux, row));
   CALL(SCIPcleanupRowprep2(scip, row, NULL, SCIPgetHugeValue(scip), &success));
   CHECK(success);
   CHECK(SCIPtermwiseValidate(proof, aux, row));
   SCIProwprepSetSidetype(row, SCIP_SIDETYPE_RIGHT);
   CHECK(!SCIPtermwiseValidate(proof, aux, row));
   SCIProwprepSetSidetype(row, SCIP_SIDETYPE_LEFT);
   SCIProwprepAddSide(row, 1.0);
   CHECK(!SCIPtermwiseValidate(proof, aux, row));
   SCIPfreeRowprep(scip, &row);
   SCIPtermwiseFree(&proof);
   CALL(SCIPreleaseExpr(scip, &expr));
   /* A protected operand with wrong joint curvature must not certify. */
   CALL(SCIPparseExpr(scip, &expr, "log(100-<t>+0.75*(1+<t>)*<x>*(1+<x>)^(-1))", NULL, NULL, NULL));
   proof = SCIPtermwiseCertify(scip, expr, work, &curvature);
   CHECK(proof == NULL);
   CALL(SCIPreleaseExpr(scip, &expr));
   /* Exact exponents, not approximate matches. */
   CALL(SCIPparseExpr(scip, &expr, "log((1+<t>)*(<x>^0.9999990463256836))", NULL, NULL, NULL));
   proof = SCIPtermwiseCertify(scip, expr, work, &curvature);
   CHECK(proof == NULL);
   CALL(SCIPreleaseExpr(scip, &expr));
   /* Distributed stored form with a common reciprocal. */
   CALL(SCIPparseExpr(scip, &expr, "log(10-<t>+100*<x>*(0.2+<x>)^(-1)+0.5*<t>*<x>*(0.2+<x>)^(-1))", NULL,
                      NULL, NULL));
   proof = SCIPtermwiseCertify(scip, expr, work, &curvature);
   CHECK(proof != NULL);
   SCIPtermwiseFree(&proof);
   CALL(SCIPreleaseExpr(scip, &expr));
   /* Scaled numerator and affine addition in a positive entropy block. */
   CALL(SCIPparseExpr(scip, &expr, "<x>*(2+log(3*<x>*(<t>)^(-1)))", NULL, NULL, NULL));
   proof = SCIPtermwiseCertify(scip, expr, work, &curvature);
   CHECK(proof != NULL);
   CHECK(curvature == SCIP_EXPRCURV_CONVEX);
   CALL(SCIPcreateRowprep(scip, &row, SCIP_SIDETYPE_RIGHT, FALSE));
   CALL(SCIPtermwiseEstimate(scip, proof, sol, row, &success));
   CHECK(success);
   CALL(SCIPaddRowprepTerm(scip, row, aux, -1.0));
   CHECK(SCIPtermwiseValidate(proof, aux, row));
   SCIPfreeRowprep(scip, &row);
   SCIPtermwiseFree(&proof);
   CALL(SCIPreleaseExpr(scip, &expr));
   /* A solver-accepted bound violation must be covered by a support proof.
    * log(1+t*x) is concave on the exact [1,2]^2 box, but fails immediately
    * below its lower corner. The tolerance-expanded gate must refuse it. */
   CALL(SCIPsetSolVal(scip, sol, t, 1.0 - 0.5 * SCIPfeastol(scip)));
   CALL(SCIPsetSolVal(scip, sol, x, 1.0));
   CALL(SCIPcheckSolOrig(scip, sol, &success, FALSE, TRUE));
   CHECK(success);
   CALL(SCIPparseExpr(scip, &expr, "log(1+<t>*<x>)", NULL, NULL, NULL));
   proof = SCIPtermwiseCertify(scip, expr, work, &curvature);
   CHECK(proof == NULL);
   CALL(SCIPreleaseExpr(scip, &expr));
   CALL(SCIPparseExpr(scip, &expr, "log(<t>*<x>)", NULL, NULL, NULL));
   proof = SCIPtermwiseCertify(scip, expr, work, &curvature);
   CHECK(proof != NULL);
   CALL(SCIPcreateRowprep(scip, &row, SCIP_SIDETYPE_LEFT, FALSE));
   CALL(SCIPtermwiseEstimate(scip, proof, sol, row, &success));
   CHECK(success);
   CALL(SCIPaddRowprepTerm(scip, row, aux, -1.0));
   CHECK(SCIPtermwiseValidate(proof, aux, row));
   SCIPfreeRowprep(scip, &row);
   SCIPtermwiseFree(&proof);
   CALL(SCIPreleaseExpr(scip, &expr));
   /* A finite t premise can be a stored singleton row. Its relative
    * row tolerance must travel into the proof, including at a valid anchor. */
   {
      SCIP_CONS *premise = NULL;
      SCIP_Real coefficient = 1e8;
      CALL(SCIPchgVarUb(scip, t, SCIPinfinity(scip)));
      CALL(SCIPcreateConsBasicLinear(scip, &premise, "upper", 1, &t, &coefficient, -SCIPinfinity(scip), 2e8));
      CALL(SCIPaddCons(scip, premise));
      CALL(SCIPsetSolVal(scip, sol, t, 2.0 + 0.5 * SCIPfeastol(scip)));
      CALL(SCIPsetSolVal(scip, sol, x, 1.5));
      CALL(SCIPcheckSolOrig(scip, sol, &success, FALSE, TRUE));
      CHECK(success);
      CALL(SCIPparseExpr(scip, &expr, "log(10-<t>+(100+0.5*<t>)*<x>*(0.2+<x>)^(-1))", NULL, NULL, NULL));
      proof = SCIPtermwiseCertify(scip, expr, work, &curvature);
      CHECK(proof != NULL);
      CALL(SCIPcreateRowprep(scip, &row, SCIP_SIDETYPE_LEFT, FALSE));
      CALL(SCIPtermwiseEstimate(scip, proof, sol, row, &success));
      CHECK(success);
      CALL(SCIPaddRowprepTerm(scip, row, aux, -1.0));
      CHECK(SCIPtermwiseValidate(proof, aux, row));
      SCIPfreeRowprep(scip, &row);
      SCIPtermwiseFree(&proof);
      CALL(SCIPreleaseExpr(scip, &expr));
      CALL(SCIPreleaseCons(scip, &premise));
   }
   /* Retained zero products may not hide a pole from the exact producer.
    * The domain-zero exception stays off by default and never admits this. */
   {
      SCIP_NLHDLR *handler = SCIPfindNlhdlrNonlinear(SCIPfindConshdlr(scip, "nonlinear"), "convex");
      CALL(SCIPparseExpr(scip, &expr, "log(<t>*<x>+0*<x>)", NULL, NULL, NULL));
      proof = SCIPtermwiseCertify(scip, expr, work, &curvature);
      CHECK(proof != NULL);
      CHECK(!SCIPallowTermwiseDomainZeroConvex(scip, handler, expr, SCIP_NLHDLR_METHOD_NONE));
      SCIPtermwiseFree(&proof);
      CALL(SCIPreleaseExpr(scip, &expr));
      CALL(SCIPsetBoolParam(scip, "nlhdlr/convex/termwise", TRUE));
      CALL(SCIPparseExpr(scip, &expr, "log(<t>*<x>+0*(<x>-1)^(-1))", NULL, NULL, NULL));
      proof = SCIPtermwiseCertify(scip, expr, work, &curvature);
      CHECK(proof == NULL);
      CHECK(!SCIPallowTermwiseDomainZeroConvex(scip, handler, expr, SCIP_NLHDLR_METHOD_NONE));
      CALL(SCIPreleaseExpr(scip, &expr));
   }
   CALL(SCIPfreeSol(scip, &sol));
   SCIPtermwiseWorkFree(scip, &work);
   CALL(SCIPreleaseVar(scip, &x));
   CALL(SCIPreleaseVar(scip, &t));
   CALL(SCIPreleaseVar(scip, &aux));
   CALL(SCIPfree(&scip));
   puts("termwise exact certificates and checked rows: passed");
   return 0;
}
