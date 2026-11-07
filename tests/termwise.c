/* Standalone exact-certificate tests; Criterion is not required. */
#include "scip/termwise.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/nlhdlr_convex.h"
#include "scip/pub_misc_rowprep.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip_test.c"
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

static void conversion_regression(void)
{
   SCIP *s=NULL; SCIP_VAR *x=NULL,*t=NULL,*z=NULL,*tz=NULL;
   SCIP_EXPR *expr=NULL; SCIP_CONS *owner=NULL; SCIP_SOL *sol=NULL;
   SCIP_ROWPREP *prep=NULL; SCIP_ROW *stored=NULL; SCIP_Bool ok; SCIP_EXPRCURV curvature;
   void *work=SCIPtermwiseWorkCreate(), *proof=NULL;
   CALL(SCIPcreate(&s)); CALL(SCIPincludeDefaultPlugins(s)); CALL(SCIPcreateProbBasic(s,"conversion"));
   CALL(SCIPcreateVarBasic(s,&x,"x",1e6,1010000,0,SCIP_VARTYPE_CONTINUOUS)); CALL(SCIPaddVar(s,x));
   CALL(SCIPcreateVarBasic(s,&t,"t",1,1+5e-10,0,SCIP_VARTYPE_CONTINUOUS)); CALL(SCIPaddVar(s,t));
   CALL(SCIPcreateVarBasic(s,&z,"z",-1e15,1e15,0,SCIP_VARTYPE_CONTINUOUS)); CALL(SCIPaddVar(s,z));
   { SCIP_VAR* vars[]={x,t,z}; double coefs[]={1,1,1};
     CALL(SCIPcreateConsBasicLinear(s,&owner,"owner",3,vars,coefs,-1e15,1e15)); CALL(SCIPaddCons(s,owner)); }
   CALL(SCIPsetPresolving(s,SCIP_PARAMSETTING_OFF,TRUE));
   CALL(TESTscipSetStage(s,SCIP_STAGE_SOLVING,FALSE));
   CALL(SCIPgetTransformedVar(s,z,&tz));
   CALL(SCIPparseExpr(s,&expr,"<t_x>*log(<t_x>*<t_t>^(-1))",NULL,NULL,NULL));
   proof=SCIPtermwiseCertify(s,expr,work,&curvature); CHECK(proof!=NULL);
   CALL(SCIPcreateSol(s,&sol,NULL)); CALL(SCIPsetSolVal(s,sol,x,1e6)); CALL(SCIPsetSolVal(s,sol,t,1+5e-10));
   CALL(SCIPsetSolVal(s,sol,z,1e6*log(1e6/(1+5e-10))));
   CALL(SCIPcheckSolOrig(s,sol,&ok,FALSE,TRUE)); CHECK(ok);
   CALL(SCIPcreateRowprep(s,&prep,SCIP_SIDETYPE_RIGHT,FALSE));
   CALL(SCIPtermwiseEstimate(s,proof,sol,prep,&ok)); CHECK(ok);
   CALL(SCIPaddRowprepTerm(s,prep,tz,-1));
   CALL(SCIPcleanupRowprep2(s,prep,sol,SCIPgetHugeValue(s),&ok)); CHECK(ok);
   CHECK(SCIPtermwiseValidate(proof,tz,prep));
   CALL(SCIPgetRowprepRowCons(s,&stored,prep,owner));
   CHECK(SCIPgetRowSolFeasibility(s,stored,sol)<-1e-4);
   CHECK(!SCIPtermwiseValidateRow(proof,tz,stored));
   CALL(SCIPreleaseRow(s,&stored)); SCIPfreeRowprep(s,&prep);
   SCIPtermwiseFree(&proof); SCIPtermwiseWorkFree(s,&work);
   CALL(SCIPreleaseExpr(s,&expr)); CALL(SCIPfreeSol(s,&sol)); CALL(SCIPreleaseCons(s,&owner));
   CALL(SCIPreleaseVar(s,&x)); CALL(SCIPreleaseVar(s,&t)); CALL(SCIPreleaseVar(s,&z)); CALL(SCIPfree(&s));
}

static void integrated_regression(void)
{
   SCIP *s=NULL; SCIP_VAR *t=NULL,*x=NULL,*z=NULL; SCIP_EXPR *e=NULL; SCIP_CONS *c=NULL,*line=NULL;
   CALL(SCIPcreate(&s)); CALL(SCIPincludeDefaultPlugins(s)); CALL(SCIPcreateProbBasic(s,"protected log root"));
   CALL(SCIPsetBoolParam(s,"nlhdlr/convex/termwise",TRUE));
   CALL(SCIPsetPresolving(s,SCIP_PARAMSETTING_OFF,TRUE));
   CALL(SCIPsetLongintParam(s,"limits/nodes",1)); CALL(SCIPsetRealParam(s,"limits/time",10));
   CALL(SCIPcreateVarBasic(s,&t,"t",1,2,0,SCIP_VARTYPE_CONTINUOUS)); CALL(SCIPaddVar(s,t));
   CALL(SCIPcreateVarBasic(s,&x,"x",1,2,0,SCIP_VARTYPE_CONTINUOUS)); CALL(SCIPaddVar(s,x));
   CALL(SCIPcreateVarBasic(s,&z,"z",-100,100,-1,SCIP_VARTYPE_CONTINUOUS)); CALL(SCIPaddVar(s,z));
   { SCIP_VAR* vars[]={t,x}; double coefs[]={1,1};
     CALL(SCIPcreateConsBasicLinear(s,&line,"budget",2,vars,coefs,-SCIPinfinity(s),3)); CALL(SCIPaddCons(s,line)); }
   CALL(SCIPparseExpr(s,&e,"log(<t>*<x>+0*<x>)-<z>",NULL,NULL,NULL));
   CALL(SCIPcreateConsBasicNonlinear(s,&c,"epigraph",e,0,SCIPinfinity(s))); CALL(SCIPaddCons(s,c));
   CALL(SCIPsolve(s)); CHECK(SCIPgetNLPIterations(s)>0);
   CHECK(SCIPgetDualbound(s)>-0.82 && SCIPgetDualbound(s)<=-log(2.25)+1e-6);
   CALL(SCIPreleaseExpr(s,&e)); CALL(SCIPreleaseCons(s,&c)); CALL(SCIPreleaseCons(s,&line));
   CALL(SCIPreleaseVar(s,&x)); CALL(SCIPreleaseVar(s,&t)); CALL(SCIPreleaseVar(s,&z)); CALL(SCIPfree(&s));
}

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
   CALL(SCIPparseExpr(scip,&expr,"log(<t>*<x>*(1+0*<x>)^(-1))",NULL,NULL,NULL));
   proof=SCIPtermwiseCertify(scip,expr,work,&curvature); CHECK(proof!=NULL);
   SCIPtermwiseFree(&proof); CALL(SCIPreleaseExpr(scip,&expr));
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
   conversion_regression();
   integrated_regression();
   puts("termwise exact certificates and checked rows: passed");
   return 0;
}
