/** Regression tests for exact integer quadratic presolving. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "include/scip_test.h"
#ifdef SCIP_WITH_INTEGERQUADRATIC

static SCIP* scip;
static void setup(void)
{
   SCIP_CALL_ABORT( SCIPcreate(&scip) );
   SCIP_CALL_ABORT( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL_ABORT( SCIPcreateProbBasic(scip,"integerquadratic") );
   SCIP_CALL_ABORT( SCIPsetIntParam(scip,"display/verblevel",0) );
   SCIP_CALL_ABORT( SCIPsetBoolParam(scip,"presolving/integerquadratic/enabled",TRUE) );
}
static void teardown(void)
{
   SCIP_CALL_ABORT( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(),0);
}
TestSuite(integerquadratic,.init=setup,.fini=teardown);

static void variable(const char* name,SCIP_Real lb,SCIP_Real ub,SCIP_Real objective,SCIP_VARTYPE type)
{
   SCIP_VAR* var;
   SCIP_CALL_ABORT( SCIPcreateVarBasic(scip,&var,name,lb,ub,objective,type) );
   SCIP_CALL_ABORT( SCIPaddVar(scip,var) );
   SCIP_CALL_ABORT( SCIPreleaseVar(scip,&var) );
}
static void row(const char* expression)
{
   SCIP_CONS* cons;
   SCIP_Bool success;
   SCIP_CALL_ABORT( SCIPparseCons(scip,&cons,expression,TRUE,TRUE,TRUE,TRUE,TRUE,FALSE,FALSE,FALSE,FALSE,FALSE,&success) );
   cr_assert(success);
   SCIP_CALL_ABORT( SCIPaddCons(scip,cons) );
   SCIP_CALL_ABORT( SCIPreleaseCons(scip,&cons) );
}
static void model(void)
{
   variable("x",0,4,0,SCIP_VARTYPE_INTEGER);
   variable("y",0,4,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 + <x>*<y> + 2*<y>^2 - 3.2*<x> - 5.4*<y> - <e> <= 0;");
}
static int fixings(void)
{
   return SCIPpresolGetNFixedVars(SCIPfindPresol(scip,"integerquadratic"));
}
Test(integerquadratic,dyadic_coefficients)
{
   model();
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),-4.6,1e-6);
   cr_assert_eq(fixings(),2);
}
Test(integerquadratic,original_row_excludes_box_minimum)
{
   model();
   row("[nonlinear] <restriction>: (<x>-1)^2 + (<y>-1)^2 >= 1;");
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),-3.8,1e-8);
   cr_assert_eq(fixings(),2);
}
Test(integerquadratic,disabled)
{
   model();
   SCIP_CALL_ABORT( SCIPsetBoolParam(scip,"presolving/integerquadratic/enabled",FALSE) );
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_float_eq(SCIPgetPrimalbound(scip),-4.6,1e-6);
   cr_assert_eq(fixings(),0);
}
Test(integerquadratic,wrong_carrier_direction)
{
   variable("x",0,4,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 - <e> >= 0;");
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
Test(integerquadratic,indefinite_declines)
{
   variable("x",0,4,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: -<x>^2 - <e> <= 0;");
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_float_eq(SCIPgetPrimalbound(scip),-16,1e-8);
   cr_assert_eq(fixings(),0);
}
Test(integerquadratic,extra_continuous_coordinate_declines)
{
   model();
   variable("z",0,1,0,SCIP_VARTYPE_CONTINUOUS);
   row("[linear] <extra>: <x> + <z> >= 1;");
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(fixings(),0);
}
Test(integerquadratic,dual_reductions_disabled)
{
   model();
   SCIP_CALL_ABORT( SCIPsetBoolParam(scip,"misc/allowstrongdualreds",FALSE) );
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(fixings(),0);
}
Test(integerquadratic,one_ulp_linear_preference)
{
   variable("x",0,1,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 - 1.0000000000000002*<x> - <e> <= 0;");
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(fixings(),1);
   cr_assert_float_eq(SCIPgetSolVal(scip,SCIPgetBestSol(scip),SCIPfindVar(scip,"x")),1.0,0.0);
}
Test(integerquadratic,maximization_carrier)
{
   variable("x",0,4,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   SCIP_CALL_ABORT( SCIPsetObjsense(scip,SCIP_OBJSENSE_MAXIMIZE) );
   row("[nonlinear] <objective>: -<x>^2 + 3.2*<x> - <e> >= 0;");
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(fixings(),1);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),2.4,1e-8);
}
Test(integerquadratic,carrier_in_another_row_declines)
{
   model();
   row("[linear] <othercarrier>: <e> >= -100;");
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(fixings(),0);
}

static SCIP_DECL_PRICERREDCOST(noColumns)
{
   (void)scip;
   (void)pricer;
   (void)lowerbound;
   (void)stopearly;
   *result=SCIP_SUCCESS;
   return SCIP_OKAY;
}
Test(integerquadratic,pricing_declines)
{
   model();
   SCIP_CALL_ABORT( SCIPincludePricerBasic(scip,NULL,"noColumns","active pricing scope test",0,FALSE,noColumns,NULL,NULL) );
   SCIP_CALL_ABORT( SCIPactivatePricer(scip,SCIPfindPricer(scip,"noColumns")) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}

static void oneCoordinate(SCIP_Real lower)
{
   variable("x",lower,2,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 - 0.8*<x> - <e> <= 0;");
   SCIP_CALL_ABORT( SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE) );
}
Test(integerquadratic,added_transformed_row_declines)
{
   SCIP_VAR* x;
   SCIP_CONS* cons;
   SCIP_Real coefficient=1;
   oneCoordinate(0);
   SCIP_CALL_ABORT( SCIPtransformProb(scip) );
   SCIP_CALL_ABORT( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"x"),&x) );
   SCIP_CALL_ABORT( SCIPcreateConsBasicLinear(scip,&cons,"added",1,&x,&coefficient,1,SCIPinfinity(scip)) );
   SCIP_CALL_ABORT( SCIPaddCons(scip,cons) );
   SCIP_CALL_ABORT( SCIPreleaseCons(scip,&cons) );
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),0.2,1e-6);
   cr_assert_eq(fixings(),0);
}
Test(integerquadratic,changed_transformed_row_declines)
{
   SCIP_CONS* transformed;
   oneCoordinate(0);
   row("[linear] <restriction>: <x> >= 0;");
   SCIP_CALL_ABORT( SCIPtransformProb(scip) );
   SCIP_CALL_ABORT( SCIPgetTransformedCons(scip,SCIPfindCons(scip,"restriction"),&transformed) );
   SCIP_CALL_ABORT( SCIPchgLhsLinear(scip,transformed,1) );
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),0.2,1e-6);
   cr_assert_eq(fixings(),0);
}
Test(integerquadratic,weakened_transformed_row_declines)
{
   SCIP_CONS* transformed;
   oneCoordinate(0);
   row("[linear] <restriction>: <x> >= 1;");
   SCIP_CALL_ABORT( SCIPtransformProb(scip) );
   SCIP_CALL_ABORT( SCIPgetTransformedCons(scip,SCIPfindCons(scip,"restriction"),&transformed) );
   SCIP_CALL_ABORT( SCIPchgLhsLinear(scip,transformed,0) );
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),0,1e-6);
   cr_assert_eq(fixings(),0);
}
Test(integerquadratic,weakened_transformed_box_declines)
{
   SCIP_VAR* transformed;
   oneCoordinate(1);
   SCIP_CALL_ABORT( SCIPtransformProb(scip) );
   SCIP_CALL_ABORT( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"x"),&transformed) );
   SCIP_CALL_ABORT( SCIPchgVarLbGlobal(scip,transformed,0) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}

static SCIP_DECL_PRESOLEXEC(relaxIntegrality)
{
   SCIP_VAR* transformed;
   SCIP_Bool infeasible;
   (void)presol; (void)nrounds; (void)presoltiming;
   (void)nnewfixedvars; (void)nnewaggrvars; (void)nnewchgvartypes; (void)nnewchgbds;
   (void)nnewholes; (void)nnewdelconss; (void)nnewaddconss; (void)nnewupgdconss;
   (void)nnewchgcoefs; (void)nnewchgsides;
   (void)nfixedvars; (void)naggrvars; (void)nchgbds; (void)naddholes;
   (void)ndelconss; (void)naddconss; (void)nupgdconss; (void)nchgcoefs; (void)nchgsides;
   SCIP_CALL( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"x"),&transformed) );
   SCIP_CALL( SCIPchgVarType(scip,transformed,SCIP_VARTYPE_CONTINUOUS,&infeasible) );
   cr_assert(!infeasible);
   ++*nchgvartypes;
   *result=SCIP_SUCCESS;
   return SCIP_OKAY;
}
Test(integerquadratic,relaxed_transformed_integrality_declines)
{
   SCIP_PRESOL* relaxer;
   variable("x",0,2,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 - 0.8*<x> - <e> <= 0;");
   SCIP_CALL_ABORT( SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE) );
   SCIP_CALL_ABORT( SCIPincludePresolBasic(scip,&relaxer,"relaxintegrality","test domain relaxation",20000000,1,
      SCIP_PRESOLTIMING_FAST,relaxIntegrality,NULL) );
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),-0.16,1e-6);
   cr_assert_eq(fixings(),0);
}
#else
Test(integerquadratic,unavailable_feature_rejected)
{
   SCIP* scip;
   SCIP_Bool enabled;
   SCIP_CALL_ABORT( SCIPcreate(&scip) );
   SCIP_CALL_ABORT( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL_ABORT( SCIPgetBoolParam(scip,"presolving/integerquadratic/enabled",&enabled) );
   cr_assert(!enabled);
   cr_assert_eq(SCIPsetBoolParam(scip,"presolving/integerquadratic/enabled",TRUE),SCIP_INVALIDCALL);
   SCIP_CALL_ABORT( SCIPfree(&scip) );
}
#endif
