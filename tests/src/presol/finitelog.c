/** @file finitelog.c
 *  @brief finite logarithm images preserve original optimization and domain contracts
 */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/presol_finitelog.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include <string.h>
#include <stdio.h>
#include "scip/pub_presol.h"
#include "scip/struct_presol.h"
#include "include/scip_test.h"
#include <math.h>

static SCIP* scip;
static SCIP_VAR* x;
static SCIP_VAR* y;
static SCIP_VAR* z;

static void setup(void)
{
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   /* Allows this suite to be linked against the frozen library during local development. */
   if( SCIPgetParam(scip, "presolving/finitelog/enabled") == NULL )
      SCIP_CALL( SCIPincludePresolFinitelog(scip) );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetIntParam(scip, "lp/threads", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "parallel/maxnthreads", 1) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "finite_log_test") );
   x = NULL; y = NULL; z = NULL;
}
static void teardown(void)
{
   if( x != NULL ) SCIP_CALL( SCIPreleaseVar(scip, &x) );
   if( y != NULL ) SCIP_CALL( SCIPreleaseVar(scip, &y) );
   if( z != NULL ) SCIP_CALL( SCIPreleaseVar(scip, &z) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}
static void variables(SCIP_VARTYPE type, double lb, double ub, double xobj)
{
   SCIP_CALL( SCIPcreateVarBasic(scip, &x, "x", lb, ub, xobj, type) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &y, "y", lb, ub, xobj, type) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &z, "z", -200, 200, 1, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, x) );
   SCIP_CALL( SCIPaddVar(scip, y) );
   SCIP_CALL( SCIPaddVar(scip, z) );
}
static void row(const char* text)
{
   SCIP_CONS* cons;
   SCIP_Bool success;
   SCIP_CALL( SCIPparseCons(scip, &cons, text,
      TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
}
static void solve(SCIP_Bool enabled)
{
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/finitelog/enabled", enabled) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
}
static int additions(void)
{
   return SCIPpresolGetNAddConss(SCIPfindPresol(scip, "finitelog"));
}
TestSuite(finitelog, .init = setup, .fini = teardown);

#ifdef SCIP_WITH_FINITELOG
/** Isolated early-refusal boundary, before a synthetic Benders lifecycle. */
static void expectEarlyRefusal(void)
{
   SCIP_PRESOL* presol = SCIPfindPresol(scip, "finitelog");
   SCIP_RESULT result;
   int changes = 0;
   SCIP_CALL( presol->presolexec(scip, presol, 0, SCIP_PRESOLTIMING_FAST,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      &changes, &changes, &changes, &changes, &changes,
      &changes, &changes, &changes, &changes, &changes, &result) );
   cr_assert_eq(result, SCIP_DIDNOTRUN);
   cr_assert_eq(changes, 0);
}
Test(finitelog, disabled)
{
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 1);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) >= 0;");
   solve(FALSE);
   cr_assert_eq(additions(), 0);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 2-3*log(3), 1e-6);
}
Test(finitelog, convex_objective_interior)
{
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 1);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) >= 0;");
   solve(TRUE);
   cr_assert_eq(additions(), 5);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 2-3*log(3), 1e-6);
}
Test(finitelog, nonpositive_box_refuses)
{
   variables(SCIP_VARTYPE_INTEGER, -2, 2, 0);
   row("[nonlinear] <obj>: <z> - log(<x>+<y>) >= 0;");
   /* This tests refusal only. The baseline has a separately reported
    * endpoint/domain issue on this source, outside the table's scope. */
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/finitelog/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(additions(), 0);
}
Test(finitelog, negative_affine_coefficients)
{
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 0);
   row("[nonlinear] <obj>: <z> - log(10-<x>-2*<y>) >= 0;");
   solve(TRUE);
   cr_assert_eq(additions(), 5);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 0, 1e-6);
}
Test(finitelog, tiny_argument_refuses)
{
   variables(SCIP_VARTYPE_BINARY, 0, 1, 0);
   row("[nonlinear] <obj>: <z> - log(9.094947017729282379150390625e-13*(1+<x>+<y>)) >= 0;");
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/finitelog/enabled", TRUE) );
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(additions(), 0);
}
Test(finitelog, maximization)
{
   variables(SCIP_VARTYPE_BINARY, 0, 1, 0);
   SCIP_CALL( SCIPsetObjsense(scip, SCIP_OBJSENSE_MAXIMIZE) );
   row("[nonlinear] <obj>: <z> - log(1+<x>+<y>) <= 0;");
   solve(TRUE);
   cr_assert_eq(additions(), 5);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), log(3), 1e-6);
}
Test(finitelog, continuous_argument_refuses)
{
   variables(SCIP_VARTYPE_CONTINUOUS, 0, 3, 0);
   row("[nonlinear] <obj>: <z> - log(1+<x>+<y>) >= 0;");
   solve(TRUE);
   cr_assert_eq(additions(), 0);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 0, 1e-6);
}
Test(finitelog, large_image_refuses)
{
   variables(SCIP_VARTYPE_INTEGER, 0, 16, 0);
   row("[nonlinear] <obj>: <z> - log(1+<x>+<y>) >= 0;");
   solve(TRUE);
   cr_assert_eq(additions(), 0);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 0, 1e-6);
}
Test(finitelog, nonlinear_argument_refuses)
{
   variables(SCIP_VARTYPE_BINARY, 0, 1, 0);
   row("[nonlinear] <obj>: <z> - log(1+<x>*<y>) >= 0;");
   solve(TRUE);
   cr_assert_eq(additions(), 0);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 0, 1e-6);
}

Test(finitelog, reoptimization_refuses)
{
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 1);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) >= 0;");
   SCIP_CALL( SCIPenableReoptimization(scip, TRUE) );
   solve(TRUE);
   cr_assert_eq(additions(), 0);
}
static SCIP_DECL_PRICERREDCOST(noPricing)
{
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}
Test(finitelog, pricing_refuses)
{
   SCIP_PRICER* pricer;
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 1);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) >= 0;");
   SCIP_CALL( SCIPincludePricerBasic(scip, &pricer, "test", "test", 0, FALSE, noPricing, NULL, NULL) );
   SCIP_CALL( SCIPactivatePricer(scip, pricer) );
   solve(TRUE);
   cr_assert_eq(additions(), 0);
}

Test(finitelog, unrelated_nonlinear_row_refuses)
{
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 1);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) >= 0;");
   row("[nonlinear] <other>: <x>*<y> <= 4;");
   solve(TRUE);
   cr_assert_eq(additions(), 0);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 2-3*log(3), 1e-6);
}
Test(finitelog, mixed_unsupported_log_refuses_whole_model)
{
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 1);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) + log(1+<z>^2) >= 0;");
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/finitelog/enabled", TRUE) );
   SCIP_CALL( SCIPsetLongintParam(scip, "limits/nodes", 0) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(additions(), 0);
}

Test(finitelog, weakly_implied_continuous_arguments_refuse)
{
   SCIP_Bool infeasible;
   variables(SCIP_VARTYPE_CONTINUOUS, 0, 3, 1);
   SCIP_CALL( SCIPchgVarImplType(scip, x, SCIP_IMPLINTTYPE_WEAK, &infeasible) );
   cr_assert(!infeasible);
   SCIP_CALL( SCIPchgVarImplType(scip, y, SCIP_IMPLINTTYPE_WEAK, &infeasible) );
   cr_assert(!infeasible);
   cr_assert(SCIPvarIsIntegral(x));
   cr_assert_eq(SCIPvarGetType(x), SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) >= 0;");
   solve(TRUE);
   cr_assert_eq(additions(), 0);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 2-3*log(3), 1e-6);
}
Test(finitelog, stopped_solve_adds_nothing)
{
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 1);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) >= 0;");
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/finitelog/enabled", TRUE) );
   SCIP_CALL( SCIPsetRealParam(scip, "limits/time", 0.0) );
   expectEarlyRefusal();
   cr_assert_eq(additions(), 0);
}
Test(finitelog, active_benders_refuses)
{
   SCIP_BENDERS* benders;
   variables(SCIP_VARTYPE_INTEGER, 0, 3, 1);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) >= 0;");
   benders = SCIPfindBenders(scip, "default");
   cr_assert_not_null(benders);
   SCIP_CALL( SCIPactivateBenders(scip, benders, 0) );
   cr_assert_eq(SCIPgetNActiveBenders(scip), 1);
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/finitelog/enabled", TRUE) );
   expectEarlyRefusal();
   cr_assert_eq(additions(), 0);
   SCIP_CALL( SCIPdeactivateBenders(scip, benders) );
}

/** Invoke only this presolver on the current transformed source. */
static int runCurrent(void)
{
   SCIP_PRESOL* p;
   SCIP_RESULT result;
   int changes = 0;
   int added = 0;
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/finitelog/enabled", TRUE) );
   if( SCIPgetStage(scip) == SCIP_STAGE_PROBLEM ) SCIP_CALL( SCIPtransformProb(scip) );
   p = SCIPfindPresol(scip, "finitelog");
   SCIP_CALL( p->presolexec(scip,p,0,SCIP_PRESOLTIMING_FAST,
      0,0,0,0,0,0,0,0,0,0,&changes,&changes,&changes,&changes,&changes,
      &changes,&added,&changes,&changes,&changes,&result) );
   cr_assert_eq(changes,0);
   cr_assert(added ? result == SCIP_SUCCESS : (result == SCIP_DIDNOTFIND || result == SCIP_DIDNOTRUN));
   return added;
}
static SCIP_Bool liveMapChecked;
static void checkLiveMap(void)
{
   SCIP_VAR* tx;
   SCIP_VAR* ty;
   SCIP_VAR* tz;
   SCIP_SOL* sol;
   SCIP_CONS* original;
   SCIP_EXPR* originalexpr;
   int i,j,c;
   SCIP_CALL( SCIPgetTransformedVar(scip,x,&tx) );
   SCIP_CALL( SCIPgetTransformedVar(scip,y,&ty) );
   SCIP_CALL( SCIPgetTransformedVar(scip,z,&tz) );
   liveMapChecked = TRUE;
   original = SCIPfindCons(scip,"source");
   originalexpr = SCIPgetExprNonlinear(original);
   cr_assert_eq(runCurrent(),5);
   cr_assert_eq(SCIPgetNOrigVars(scip),3);
   cr_assert_eq(SCIPgetNOrigConss(scip),2);
   cr_assert_eq(SCIPgetNVars(scip),14); /* ten distinct images and one value */
   cr_assert_eq(SCIPgetNConss(scip),7);
   cr_assert_eq(SCIPfindCons(scip,"source"),original);
   cr_assert_eq(SCIPgetExprNonlinear(original),originalexpr);
   cr_assert_not_null(SCIPfindCons(scip,"side"));
   cr_assert_eq(SCIPgetOrigObjoffset(scip),7);
   cr_assert_eq(SCIPvarGetObj(x),-2);
   cr_assert_eq(SCIPvarGetObj(y),3);
   cr_assert_eq(SCIPvarGetLbGlobal(tx),-1);
   cr_assert_eq(SCIPvarGetUbGlobal(tx),2);
   SCIP_CALL( SCIPcreateSol(scip,&sol,NULL) );
   for( i = -1; i <= 2; ++i ) for( j = -1; j <= 2; ++j )
   {
      double v = log(10-0.5*i+0.25*j);
      SCIP_CALL( SCIPsetSolVal(scip,sol,tx,i) );
      SCIP_CALL( SCIPsetSolVal(scip,sol,ty,j) );
      SCIP_CALL( SCIPsetSolVal(scip,sol,tz,v) );
      for( c = 0; c < SCIPgetNVars(scip); ++c )
      {
         SCIP_VAR* var = SCIPgetVars(scip)[c];
         int image;
         if( sscanf(SCIPvarGetName(var),"finitelog_0_image_%d",&image) == 1 )
            SCIP_CALL( SCIPsetSolVal(scip,sol,var,image == -2*i+j+5) );
         else if( strcmp(SCIPvarGetName(var),"finitelog_0_value") == 0 )
            SCIP_CALL( SCIPsetSolVal(scip,sol,var,v) );
      }
      for( c = 0; c < SCIPgetNConss(scip); ++c )
      {
         SCIP_CONS* cons = SCIPgetConss(scip)[c];
         double activity = 0;
         int k;
         if( strncmp(SCIPconsGetName(cons),"finitelog_",10) != 0 ) continue;
         if( strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)),"linear") == 0 )
         {
            for( k = 0; k < SCIPgetNVarsLinear(scip,cons); ++k )
               activity += SCIPgetValsLinear(scip,cons)[k]*SCIPgetSolVal(scip,sol,SCIPgetVarsLinear(scip,cons)[k]);
            cr_assert(activity >= SCIPgetLhsLinear(scip,cons)-1e-12);
            cr_assert(activity <= SCIPgetRhsLinear(scip,cons)+1e-12);
         }
         else
         {
            SCIP_CALL( SCIPevalExpr(scip,SCIPgetExprNonlinear(cons),sol,0) );
            cr_assert(fabs(SCIPexprGetEvalValue(SCIPgetExprNonlinear(cons))) < 1e-12);
         }
      }
      cr_assert_float_eq(SCIPgetSolOrigObj(scip,sol),7-2*i+3*j+v,1e-10);
   }
   SCIP_CALL( SCIPfreeSol(scip,&sol) );
   cr_assert_eq(runCurrent(),0); /* done state prevents duplicate publication */
}
static SCIP_DECL_PRESOLEXEC(probeLiveMap)
{
   checkLiveMap();
   *result = SCIP_DIDNOTFIND;
   SCIP_CALL( SCIPinterruptSolve(scip) );
   return SCIP_OKAY;
}
Test(finitelog, complete_live_map_and_all_integer_lifts)
{
   SCIP_PRESOL* probe;
   variables(SCIP_VARTYPE_INTEGER,-1,2,-2);
   SCIP_CALL( SCIPchgVarObj(scip,y,3) );
   SCIP_CALL( SCIPaddOrigObjoffset(scip,7) );
   SCIP_CALL( SCIPsetObjsense(scip,SCIP_OBJSENSE_MAXIMIZE) );
   row("[nonlinear] <source>: <z> - log(10-0.5*<x>+0.25*<y>) <= 0;");
   row("[linear] <side>: <x> - <y> <= 1;");
   SCIP_CALL( SCIPincludePresolBasic(scip,&probe,"mapprobe","check current graph before other presolvers",
      10000000,1,SCIP_PRESOLTIMING_FAST,probeLiveMap,NULL) );
   liveMapChecked = FALSE;
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert(liveMapChecked);
}
Test(finitelog, copy_depth_and_permissions_keep_redundant_authority)
{
   SCIP* copy;
   SCIP_Bool valid;
   variables(SCIP_VARTYPE_INTEGER,0,3,1);
   row("[nonlinear] <obj>: <z> + 3*log(1+<x>+<y>) >= 0;");
   SCIP_CALL( SCIPsetBoolParam(scip,"presolving/finitelog/enabled",TRUE) );
   SCIP_CALL( SCIPsetBoolParam(scip,"misc/allowstrongdualreds",FALSE) );
   SCIP_CALL( SCIPsetBoolParam(scip,"misc/allowweakdualreds",FALSE) );
   SCIP_CALL( SCIPcreate(&copy) );
   SCIP_CALL( SCIPcopy(scip,copy,NULL,NULL,"copy",TRUE,FALSE,FALSE,FALSE,&valid) );
   cr_assert(valid);
   cr_assert_gt(SCIPgetSubscipDepth(copy),0);
   SCIP_CALL( SCIPsolve(copy) );
   cr_assert_eq(SCIPgetStatus(copy),SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPpresolGetNAddConss(SCIPfindPresol(copy,"finitelog")),5);
   cr_assert_float_eq(SCIPgetPrimalbound(copy),2-3*log(3),1e-6);
   SCIP_CALL( SCIPfree(&copy) );
   solve(TRUE);
   cr_assert_eq(additions(),5);
}
Test(finitelog, late_unsupported_argument_discards_all_plans)
{
   variables(SCIP_VARTYPE_INTEGER,0,3,1);
   /* The owner visits source roots in reverse insertion order. Queue the
    * valid plan first, then encounter the invalid argument. */
   row("[nonlinear] <invalid>: <z> + log(0.5+<x>) >= 0;");
   row("[nonlinear] <valid>: <z> + log(1+<x>+<y>) >= 0;");
   cr_assert_eq(runCurrent(),0);
   cr_assert_eq(SCIPgetNVars(scip),3);
   cr_assert_eq(SCIPgetNConss(scip),2);
}
Test(finitelog, modifiable_other_handler_refuses)
{
   SCIP_CONS* cons;
   variables(SCIP_VARTYPE_INTEGER,0,3,1);
   row("[nonlinear] <valid>: <z> + log(1+<x>+<y>) >= 0;");
   SCIP_CALL( SCIPcreateConsBasicLinear(scip,&cons,"modifiable",0,NULL,NULL,0,1) );
   SCIP_CALL( SCIPsetConsModifiable(scip,cons,TRUE) );
   SCIP_CALL( SCIPaddCons(scip,cons) );
   SCIP_CALL( SCIPreleaseCons(scip,&cons) );
   cr_assert_eq(runCurrent(),0);
   cr_assert_eq(SCIPgetNConss(scip),2);
}

Test(finitelog, current_inventory_cap_refuses_before_publication)
{
   int i;
   variables(SCIP_VARTYPE_INTEGER,0,3,1);
   row("[nonlinear] <valid>: <z> + log(1+<x>+<y>) >= 0;");
   for( i = 0; i < 126; ++i )
   {
      SCIP_VAR* extra;
      char name[32];
      snprintf(name,sizeof(name),"extra%d",i);
      SCIP_CALL( SCIPcreateVarBasic(scip,&extra,name,0,1,0,SCIP_VARTYPE_CONTINUOUS) );
      SCIP_CALL( SCIPaddVar(scip,extra) );
      SCIP_CALL( SCIPreleaseVar(scip,&extra) );
   }
   cr_assert_eq(runCurrent(),0);
   cr_assert_eq(SCIPgetNVars(scip),129);
   cr_assert_eq(SCIPgetNConss(scip),1);
}
#else
Test(finitelog, unavailable_enable_is_explicit)
{
   SCIP_Bool enabled;
   SCIP_CALL( SCIPgetBoolParam(scip, "presolving/finitelog/enabled", &enabled) );
   cr_assert(!enabled);
   cr_assert_eq(SCIPsetBoolParam(scip, "presolving/finitelog/enabled", TRUE), SCIP_INVALIDCALL);
   SCIP_CALL( SCIPgetBoolParam(scip, "presolving/finitelog/enabled", &enabled) );
   cr_assert(!enabled);
}
#endif
