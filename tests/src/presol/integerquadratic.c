/** Regression tests for exact integer quadratic presolving. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "include/scip_test.h"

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
