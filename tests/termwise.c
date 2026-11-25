/* Standalone exact-certificate tests; Criterion is not required. */
#include "scip/termwise.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/cons_varbound.h"
#include "scip/expr_exp.h"
#include "scip/expr_log.h"
#include "scip/nlhdlr_convex.h"
#include "scip/pub_misc_rowprep.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip_test.c"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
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

static void perspective_regression(SCIP_Bool termwise)
{
   SCIP* s = NULL;
   SCIP_VAR* inputs[2] = {NULL, NULL};
   SCIP_VAR* binary = NULL;
   SCIP_VAR* value = NULL;
   SCIP_VAR* expvalue = NULL;
   SCIP_CONS* cons = NULL;
   SCIP_CONS* expcons = NULL;
   SCIP_CONS* transformed;
   SCIP_EXPR* expr = NULL;
   SCIP_EXPR* logexpr = NULL;
   SCIP_EXPR* expexpr = NULL;
   SCIP_NLHDLR* convex;
   SCIP_NLHDLR* perspective;
   SCIP_CONSHDLR* nonlinear;

   CALL(SCIPcreate(&s));
   CALL(SCIPincludeDefaultPlugins(s));
   CALL(SCIPcreateProbBasic(s, "on-off log product"));
   CALL(SCIPsetBoolParam(s, "nlhdlr/convex/termwise", termwise));
   CALL(SCIPsetPresolving(s, SCIP_PARAMSETTING_OFF, TRUE));
   CALL(SCIPsetIntParam(s, "presolving/maxrounds", 1));
   CALL(SCIPsetIntParam(s, "constraints/varbound/maxprerounds", 1));
   CALL(SCIPsetLongintParam(s, "limits/nodes", 1));
   CALL(SCIPcreateVarBasic(s, &binary, "b", 0.0, 1.0, 0.0, SCIP_VARTYPE_BINARY));
   CALL(SCIPaddVar(s, binary));
   CALL(SCIPcreateVarBasic(s, &value, "v", -100.0, 100.0, -1.0, SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(s, value));
   for( int j = 0; j < 2; ++j )
   {
      SCIP_CONS* bound = NULL;
      CALL(SCIPcreateVarBasic(s, &inputs[j], j == 0 ? "x" : "t", 1.0, 3.0, 0.0, SCIP_VARTYPE_CONTINUOUS));
      CALL(SCIPaddVar(s, inputs[j]));
      /* Both inputs are fixed at 1 when b is off and lie in [2,3] otherwise. */
      CALL(SCIPcreateConsBasicVarbound(s, &bound, "on-off lower", inputs[j], binary, -1.0, 1.0, SCIPinfinity(s)));
      CALL(SCIPaddCons(s, bound));
      CALL(SCIPreleaseCons(s, &bound));
      CALL(SCIPcreateConsBasicVarbound(s, &bound, "on-off upper", inputs[j], binary, -2.0, -SCIPinfinity(s), 1.0));
      CALL(SCIPaddCons(s, bound));
      CALL(SCIPreleaseCons(s, &bound));
   }
   CALL(SCIPparseExpr(s, &expr, "log(<x>*<t>)-<v>", NULL, NULL, NULL));
   CALL(SCIPcreateConsBasicNonlinear(s, &cons, "hypograph", expr, 0.0, SCIPinfinity(s)));
   CALL(SCIPaddCons(s, cons));
   CALL(SCIPreleaseExpr(s, &expr));

   /* Ordinary convex expression using the same on-off bounds. */
   CALL(SCIPcreateVarBasic(s, &expvalue, "v2", 0.0, 100.0, 0.0, SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(s, expvalue));
   CALL(SCIPparseExpr(s, &expr, "exp(<x>)-<v2>", NULL, NULL, NULL));
   CALL(SCIPcreateConsBasicNonlinear(s, &expcons, "epigraph", expr, -SCIPinfinity(s), 0.0));
   CALL(SCIPaddCons(s, expcons));
   CALL(SCIPreleaseExpr(s, &expr));
   CALL(SCIPsolve(s));

   CALL(SCIPgetTransformedCons(s, cons, &transformed));
   SCIP_EXPR* root = SCIPgetExprNonlinear(transformed);
   for( int j = 0; j < SCIPexprGetNChildren(root); ++j )
   {
      SCIP_EXPR* child = SCIPexprGetChildren(root)[j];
      if( SCIPisExprLog(s, child) )
         logexpr = child;
   }
   CHECK(logexpr != NULL);
   nonlinear = SCIPfindConshdlr(s, "nonlinear");
   convex = SCIPfindNlhdlrNonlinear(nonlinear, "convex");
   perspective = SCIPfindNlhdlrNonlinear(nonlinear, "perspective");
   CHECK(SCIPusesTermwiseProofConvex(convex, SCIPgetNlhdlrExprDataNonlinear(convex, logexpr)) == termwise);
   CHECK((SCIPgetNlhdlrExprDataNonlinear(perspective, logexpr) == NULL) == termwise);

   CALL(SCIPgetTransformedCons(s, expcons, &transformed));
   root = SCIPgetExprNonlinear(transformed);
   for( int j = 0; j < SCIPexprGetNChildren(root); ++j )
   {
      SCIP_EXPR* child = SCIPexprGetChildren(root)[j];
      if( SCIPisExprExp(s, child) )
         expexpr = child;
   }
   CHECK(expexpr != NULL);
   CHECK(!SCIPusesTermwiseProofConvex(convex, SCIPgetNlhdlrExprDataNonlinear(convex, expexpr)));
   CHECK(SCIPgetNlhdlrExprDataNonlinear(perspective, expexpr) != NULL);

   CALL(SCIPreleaseCons(s, &expcons));
   CALL(SCIPreleaseCons(s, &cons));
   CALL(SCIPreleaseVar(s, &inputs[0]));
   CALL(SCIPreleaseVar(s, &inputs[1]));
   CALL(SCIPreleaseVar(s, &value));
   CALL(SCIPreleaseVar(s, &expvalue));
   CALL(SCIPreleaseVar(s, &binary));
   CALL(SCIPfree(&s));
}

/* Exhaustion must affect every proof and consumer, without allocating or
 * throwing again on repeated calls. CPU time avoids shared-machine scheduling
 * noise; the one-second threshold is deliberately much looser than the fast path. */
static void producer_budget_regression(void)
{
   SCIP *s = NULL;
   SCIP_VAR *t = NULL, *x = NULL, *z = NULL;
   SCIP_EXPR *e = NULL;
   SCIP_SOL *sol = NULL;
   SCIP_ROWPREP *row = NULL;
   SCIP_EXPRCURV curvature;
   SCIP_Bool ok = TRUE;
   void *work = SCIPtermwiseWorkCreate(), *proof = NULL, *second = NULL;
   clock_t begin, end;
   int attempts = 0;
   double cpu;

   CALL(SCIPcreate(&s));
   CALL(SCIPincludeDefaultPlugins(s));
   CALL(SCIPcreateProbBasic(s, "producer budget"));
   CALL(SCIPcreateVarBasic(s, &t, "t", 0.1, 0.9, 0, SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(s, t));
   CALL(SCIPcreateVarBasic(s, &x, "x", 1, 2, 0, SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(s, x));
   CALL(SCIPcreateVarBasic(s, &z, "z", -100, 100, 0, SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(s, z));
   CALL(SCIPparseExpr(s, &e, "log(1-<t>+(10+0.5*<t>)*<x>*(0.2+<x>)^(-1))", NULL, NULL, NULL));
   proof = SCIPtermwiseCertify(s, e, work, &curvature);
   second = SCIPtermwiseCertify(s, e, work, &curvature);
   CHECK(proof != NULL && second != NULL);
   CALL(SCIPcreateSol(s, &sol, NULL));
   CALL(SCIPsetSolVal(s, sol, t, 0.5));
   CALL(SCIPsetSolVal(s, sol, x, 1.5));
   while( ok && attempts < 200000 )
   {
      CALL(SCIPcreateRowprep(s, &row, SCIP_SIDETYPE_LEFT, FALSE));
      CALL(SCIPtermwiseEstimate(s, proof, sol, row, &ok));
      if( ok )
      {
         CALL(SCIPaddRowprepTerm(s, row, z, -1));
         ok = SCIPtermwiseValidate(proof, z, row);
      }
      SCIPfreeRowprep(s, &row);
      ++attempts;
   }
   CHECK(!ok && attempts > 1 && attempts < 200000);
   /* NULL rows pin the early return before inspecting arguments or constructing
    * producer work; the unused proof shares the same exhaustion latch. */
   CALL(SCIPtermwiseEstimate(s, second, sol, NULL, &ok));
   CHECK(!ok);
   CHECK(!SCIPtermwiseValidate(proof, z, NULL));
   CHECK(!SCIPtermwiseValidateRow(proof, z, NULL));
   begin = clock();
   CHECK(begin != (clock_t)-1);
   for( int k = 0; k < 1000000; ++k )
   {
      CALL(SCIPtermwiseEstimate(s, second, sol, NULL, &ok));
      CHECK(!ok);
      CHECK(!SCIPtermwiseValidate(proof, z, NULL));
      CHECK(!SCIPtermwiseValidateRow(proof, z, NULL));
   }
   end = clock();
   CHECK(end != (clock_t)-1);
   cpu = (double)(end - begin) / CLOCKS_PER_SEC;
   printf("exhausted producer: 3 million refusals in %.6f CPU seconds\n", cpu);
   CHECK(cpu < 1.0);
   SCIPtermwiseFree(&proof);
   SCIPtermwiseFree(&second);
   SCIPtermwiseWorkFree(s, &work);
   CALL(SCIPfreeSol(s, &sol));
   CALL(SCIPreleaseExpr(s, &e));
   CALL(SCIPreleaseVar(s, &t));
   CALL(SCIPreleaseVar(s, &x));
   CALL(SCIPreleaseVar(s, &z));
   CALL(SCIPfree(&s));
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
    * The domain-zero exception refuses all expressions when explicitly disabled. */
   {
      SCIP_NLHDLR *handler = SCIPfindNlhdlrNonlinear(SCIPfindConshdlr(scip, "nonlinear"), "convex");
      CALL(SCIPparseExpr(scip, &expr, "log(<t>*<x>+0*<x>)", NULL, NULL, NULL));
      proof = SCIPtermwiseCertify(scip, expr, work, &curvature);
      CHECK(proof != NULL);
      CALL(SCIPsetBoolParam(scip, "nlhdlr/convex/termwise", FALSE));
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
   producer_budget_regression();
   conversion_regression();
   integrated_regression();
   perspective_regression(TRUE);
   perspective_regression(FALSE);
   puts("termwise exact certificates and checked rows: passed");
   return 0;
}
