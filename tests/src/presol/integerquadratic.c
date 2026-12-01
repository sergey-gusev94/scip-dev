/** Regression tests for exact integer quadratic presolving. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "include/scip_test.h"
#ifdef SCIP_WITH_INTEGERQUADRATIC

#if defined(__x86_64__)
#include <fenv.h>
#include <xmmintrin.h>
#endif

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
#if defined(__x86_64__)
static void requireStandardArithmetic(unsigned int bits)
{
   unsigned int saved;
   SCIP_RETCODE result;
   model();
   saved = _mm_getcsr();
   _mm_setcsr(saved | bits);
   result = SCIPpresolve(scip);
   _mm_setcsr(saved);
   SCIP_CALL_ABORT( result );
   cr_assert_eq(fixings(),0);
}
Test(integerquadratic,flush_to_zero_declines)
{
   requireStandardArithmetic(0x8000);
}
Test(integerquadratic,denormals_are_zero_declines)
{
   requireStandardArithmetic(0x0040);
}
/* The rounding mode is set with fesetround(), which sets it in both the x87 and the SSE unit. Setting it only in
 * the SSE register is not a consistent state: fegetround() reads the x87 unit, and any rounding-mode save and
 * restore inside SCIP, such as an interval operation during transformation, writes the x87 mode back into SSE. */
Test(integerquadratic,round_down_declines)
{
   int saved;
   SCIP_RETCODE result;
   model();
   saved = fegetround();
   cr_assert_eq(fesetround(FE_DOWNWARD),0);
   result = SCIPpresolve(scip);
   cr_assert_eq(fesetround(saved),0);
   SCIP_CALL_ABORT( result );
   cr_assert_eq(fixings(),0);
}
#endif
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

Test(integerquadratic,public_subscip_depth_declines)
{
   model();
   SCIPsetSubscipDepth(scip,1);
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}

Test(integerquadratic,copied_plugin_declines_at_depth_zero_across_transforms)
{
   SCIP* original=scip;
   SCIP* copied;
   SCIP_Bool valid;
   SCIP_Bool enabled=FALSE;
   int iteration;
   SCIP_CALL_ABORT( SCIPcreate(&copied) );
   SCIP_CALL_ABORT( SCIPcopyPlugins(original,copied,
      TRUE,TRUE,TRUE,TRUE,TRUE,TRUE,TRUE,TRUE,TRUE,TRUE,
      TRUE,TRUE,TRUE,TRUE,TRUE,TRUE,TRUE,TRUE,TRUE,FALSE,&valid) );
   cr_assert(valid);
   SCIP_CALL_ABORT( SCIPcopyParamSettings(original,copied) );
   SCIP_CALL_ABORT( SCIPcreateProbBasic(copied,"copied-q03-depth-zero") );
   SCIP_CALL_ABORT( SCIPgetBoolParam(copied,"presolving/integerquadratic/enabled",&enabled) );
   cr_assert(enabled);
   cr_assert_eq(SCIPgetSubscipDepth(copied),0);
   scip=copied;
   model();
   SCIP_CALL_ABORT( SCIPsetPresolving(scip,SCIP_PARAMSETTING_OFF,TRUE) );
   SCIP_CALL_ABORT( SCIPsetIntParam(scip,"presolving/integerquadratic/maxrounds",1) );
   SCIP_CALL_ABORT( SCIPsetIntParam(scip,"presolving/maxrounds",1) );
   for( iteration=0; iteration<2; ++iteration )
   {
      SCIP_CALL_ABORT( SCIPpresolve(scip) );
      cr_assert_eq(fixings(),0);
      SCIP_CALL_ABORT( SCIPfreeTransform(scip) );
   }
   SCIP_CALL_ABORT( SCIPfree(&scip) );
   scip=original;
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
Test(integerquadratic,relative_side_zero_check_declines)
{
   model();
   SCIP_CALL_ABORT( SCIPsetBoolParam(scip,"constraints/linear/checkrelmaxabs",TRUE) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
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
Test(integerquadratic,tightened_transformed_box_excludes_winner)
{
   SCIP_VAR* transformed;
   oneCoordinate(0);
   SCIP_CALL_ABORT( SCIPtransformProb(scip) );
   SCIP_CALL_ABORT( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"x"),&transformed) );
   SCIP_CALL_ABORT( SCIPchgVarLbGlobal(scip,transformed,1) );
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),0.2,1e-6);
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
   /* Dual gap proves the optimum of the original rows, where x is integral, and would close at 0. The
    * relaxed transformed problem's value -0.16 shows that this presolver imposed no integrality. */
   SCIP_CALL_ABORT( SCIPsetBoolParam(scip,"constraints/dualgap/enabled",FALSE) );
   SCIP_CALL_ABORT( SCIPincludePresolBasic(scip,&relaxer,"relaxintegrality","test domain relaxation",20000000,1,
      SCIP_PRESOLTIMING_FAST,relaxIntegrality,NULL) );
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),-0.16,1e-6);
   cr_assert_eq(fixings(),0);
}

/* This handler owns a genuine constraint without any SCIP_CONS objects. */
static SCIP_VAR* hiddenVariable;
static SCIP_DECL_CONSINIT(initHiddenRestriction)
{
   (void)conshdlr; (void)conss; (void)nconss;
   SCIP_CALL( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"x"),&hiddenVariable) );
   SCIP_CALL( SCIPaddVarLocks(scip,hiddenVariable,1,1) );
   return SCIP_OKAY;
}
/* Match the explicit locks installed during transformed-problem setup. */
static SCIP_DECL_CONSEXIT(exitHiddenRestriction)
{
   (void)conshdlr; (void)conss; (void)nconss;
   SCIP_CALL( SCIPaddVarLocks(scip,hiddenVariable,-1,-1) );
   hiddenVariable=NULL;
   return SCIP_OKAY;
}
static SCIP_DECL_CONSCHECK(checkHiddenRestriction)
{
   (void)conshdlr; (void)conss; (void)nconss;
   (void)checkintegrality; (void)checklprows; (void)printreason; (void)completely;
   *result=SCIPgetSolVal(scip,sol,hiddenVariable)>=1 ? SCIP_FEASIBLE : SCIP_INFEASIBLE;
   return SCIP_OKAY;
}
static SCIP_RETCODE enforceHiddenRestriction(SCIP* instance,SCIP_RESULT* result)
{
   SCIP_Bool infeasible,tightened;
   if( SCIPvarGetLbLocal(hiddenVariable)>=1 ) { *result=SCIP_FEASIBLE; return SCIP_OKAY; }
   SCIP_CALL( SCIPtightenVarLb(instance,hiddenVariable,1,TRUE,&infeasible,&tightened) );
   *result=infeasible ? SCIP_CUTOFF : tightened ? SCIP_REDUCEDDOM : SCIP_INFEASIBLE;
   return SCIP_OKAY;
}
static SCIP_DECL_CONSENFOLP(enforceHiddenRestrictionLp)
{
   (void)conshdlr; (void)conss; (void)nconss; (void)nusefulconss; (void)solinfeasible;
   return enforceHiddenRestriction(scip,result);
}
static SCIP_DECL_CONSENFOPS(enforceHiddenRestrictionPs)
{
   (void)conshdlr; (void)conss; (void)nconss; (void)nusefulconss; (void)solinfeasible; (void)objinfeasible;
   return enforceHiddenRestriction(scip,result);
}
static SCIP_DECL_CONSLOCK(lockHiddenRestriction)
{
   (void)scip; (void)conshdlr; (void)cons; (void)locktype; (void)nlockspos; (void)nlocksneg;
   return SCIP_OKAY;
}
Test(integerquadratic,hidden_handler_without_constraint_objects_declines)
{
   SCIP_CONSHDLR* handler;
   variable("x",0,2,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 - <e> <= 0;");
   SCIP_CALL_ABORT( SCIPincludeConshdlrBasic(scip,&handler,"hidden-restriction","x >= 1 without constraint objects",
      1000000,1000000,1,FALSE,enforceHiddenRestrictionLp,enforceHiddenRestrictionPs,
      checkHiddenRestriction,lockHiddenRestriction,NULL) );
   SCIP_CALL_ABORT( SCIPsetConshdlrInit(scip,handler,initHiddenRestriction) );
   SCIP_CALL_ABORT( SCIPsetConshdlrExit(scip,handler,exitHiddenRestriction) );
   SCIP_CALL_ABORT( SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE) );
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),1,1e-6);
   cr_assert_eq(fixings(),0);
}
Test(integerquadratic,active_solution_counting_declines)
{
   oneCoordinate(0);
   SCIP_CALL_ABORT( SCIPsetBoolParam(scip,"constraints/countsols/active",TRUE) );
   cr_assert(SCIPallowStrongDualReds(scip));
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
Test(integerquadratic,disabled_transformed_source_row_declines)
{
   SCIP_CONS* transformed;
   oneCoordinate(0);
   row("[linear] <restriction>: <x> >= 1;");
   SCIP_CALL_ABORT( SCIPtransformProb(scip) );
   SCIP_CALL_ABORT( SCIPgetTransformedCons(scip,SCIPfindCons(scip,"restriction"),&transformed) );
   SCIP_CALL_ABORT( SCIPdisableCons(scip,transformed) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
Test(integerquadratic,native_clique_declines)
{
   SCIP_VAR* variables[2];
   SCIP_Bool infeasible;
   variable("x",0,1,0,SCIP_VARTYPE_BINARY);
   variable("y",0,1,0,SCIP_VARTYPE_BINARY);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 + <y>^2 - 1.4*<x> - 1.4*<y> - <e> <= 0;");
   row("[linear] <clique-source>: <x> + <y> <= 1;");
   SCIP_CALL_ABORT( SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE) );
   SCIP_CALL_ABORT( SCIPtransformProb(scip) );
   SCIP_CALL_ABORT( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"x"),&variables[0]) );
   SCIP_CALL_ABORT( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"y"),&variables[1]) );
   SCIP_CALL_ABORT( SCIPaddClique(scip,variables,NULL,2,FALSE,&infeasible,NULL) );
   cr_assert(!infeasible);
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),-0.4,1e-6);
   cr_assert_eq(fixings(),0);
}
Test(integerquadratic,implied_integer_carrier_declines)
{
   SCIP_Bool infeasible;
   oneCoordinate(0);
   SCIP_CALL_ABORT( SCIPchgVarImplType(scip,SCIPfindVar(scip,"e"),SCIP_IMPLINTTYPE_STRONG,&infeasible) );
   cr_assert(!infeasible);
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}


static SCIP_DECL_PRESOLEXEC(addTestVariableBound)
{
   SCIP_VAR* x;
   SCIP_VAR* y;
   SCIP_Bool infeasible;
   (void)presol; (void)nrounds; (void)presoltiming;
   (void)nnewfixedvars; (void)nnewaggrvars; (void)nnewchgvartypes; (void)nnewchgbds;
   (void)nnewholes; (void)nnewdelconss; (void)nnewaddconss; (void)nnewupgdconss;
   (void)nnewchgcoefs; (void)nnewchgsides;
   (void)nfixedvars; (void)naggrvars; (void)nchgvartypes; (void)naddholes;
   (void)ndelconss; (void)naddconss; (void)nupgdconss; (void)nchgcoefs; (void)nchgsides;
   SCIP_CALL( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"x"),&x) );
   SCIP_CALL( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"y"),&y) );
   SCIP_CALL( SCIPaddVarVub(scip,x,y,-1,2,&infeasible,nchgbds) );
   cr_assert(!infeasible);
   cr_assert_gt(SCIPvarGetNVubs(x),0);
   *result=SCIP_SUCCESS;
   return SCIP_OKAY;
}
Test(integerquadratic,native_variable_bound_declines)
{
   SCIP_PRESOL* injector;
   variable("x",0,2,0,SCIP_VARTYPE_INTEGER);
   variable("y",0,2,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 + <y>^2 - 2.8*<x> - 2.8*<y> - <e> <= 0;");
   row("[linear] <source>: <x> + <y> <= 2;");
   SCIP_CALL_ABORT( SCIPincludePresolBasic(scip,&injector,"addtestbound","test native variable bound",20000000,1,
      SCIP_PRESOLTIMING_FAST,addTestVariableBound,NULL) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
Test(integerquadratic,native_implication_declines)
{
   SCIP_VAR* x;
   SCIP_VAR* y;
   SCIP_Bool infeasible;
   variable("x",0,1,0,SCIP_VARTYPE_BINARY);
   variable("y",0,2,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 + <y>^2 - 1.2*<x> - 3.2*<y> - <e> <= 0;");
   row("[linear] <source>: <x> + <y> <= 2;");
   SCIP_CALL_ABORT( SCIPtransformProb(scip) );
   SCIP_CALL_ABORT( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"x"),&x) );
   SCIP_CALL_ABORT( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"y"),&y) );
   SCIP_CALL_ABORT( SCIPaddVarImplication(scip,x,TRUE,y,SCIP_BOUNDTYPE_UPPER,1,&infeasible,NULL) );
   cr_assert(!infeasible);
   cr_assert_gt(SCIPvarGetNImpls(x,TRUE),0);
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}

static SCIP_DECL_PRESOLEXEC(addTestFixedVariable)
{
   SCIP_VAR* extra;
   SCIP_Bool infeasible,fixed;
   (void)presol; (void)nrounds; (void)presoltiming;
   (void)nnewfixedvars; (void)nnewaggrvars; (void)nnewchgvartypes; (void)nnewchgbds;
   (void)nnewholes; (void)nnewdelconss; (void)nnewaddconss; (void)nnewupgdconss;
   (void)nnewchgcoefs; (void)nnewchgsides;
   (void)naggrvars; (void)nchgvartypes; (void)nchgbds; (void)naddholes;
   (void)ndelconss; (void)naddconss; (void)nupgdconss; (void)nchgcoefs; (void)nchgsides;
   SCIP_CALL( SCIPcreateVarBasic(scip,&extra,"extra-fixed",0,1,0,SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip,extra) );
   SCIP_CALL( SCIPfixVar(scip,extra,0,&infeasible,&fixed) );
   cr_assert(!infeasible);
   cr_assert_eq(SCIPvarGetStatus(extra),SCIP_VARSTATUS_FIXED);
   *nfixedvars+=fixed;
   SCIP_CALL( SCIPreleaseVar(scip,&extra) );
   *result=SCIP_SUCCESS;
   return SCIP_OKAY;
}
Test(integerquadratic,unknown_fixed_variable_declines)
{
   SCIP_PRESOL* injector;
   oneCoordinate(0);
   SCIP_CALL_ABORT( SCIPincludePresolBasic(scip,&injector,"addtestfixed","test unknown fixed variable",20000000,1,
      SCIP_PRESOLTIMING_FAST,addTestFixedVariable,NULL) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}

/* The observer reads the raw source at a legal early presolving stage. The
 * actual feature then runs through ordinary public SCIPpresolve dispatch; the
 * tests do not include or call private producer implementation functions. */
#include "scip/expr_sum.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include <math.h>
static SCIP_CONS* rawWitnessRow;
static SCIP_EXPR* rawWitnessChain;
static SCIP_Bool rawWitnessInvalid;
static SCIP_Bool rawWitnessLiveOnly;
static int rawWitnessObserved;

static SCIP_DECL_PRESOLEXEC(observeRawWitness)
{
   SCIP_SOL* solution;
   SCIP_CONS* transformed;
   SCIP_Real originalvalue,livevalue;
   *result=SCIP_DIDNOTRUN;
   if( nrounds!=0 || rawWitnessObserved ) return SCIP_OKAY;
   ++rawWitnessObserved;
   SCIP_CALL( SCIPgetTransformedCons(scip,rawWitnessRow,&transformed) );
   SCIP_CALL( SCIPcreateSol(scip,&solution,NULL) );
   SCIP_CALL( SCIPsetSolVal(scip,solution,SCIPfindVar(scip,"x"),2.0) );
   SCIP_CALL( SCIPsetSolVal(scip,solution,SCIPfindVar(scip,"e"),0.0) );
   SCIP_CALL( SCIPevalExpr(scip,rawWitnessChain,solution,0) );
   cr_assert_eq(SCIPexprGetEvalValue(rawWitnessChain)==SCIP_INVALID,rawWitnessInvalid);
   SCIP_CALL( SCIPevalExpr(scip,SCIPgetExprNonlinear(rawWitnessRow),solution,0) );
   originalvalue=SCIPexprGetEvalValue(SCIPgetExprNonlinear(rawWitnessRow));
   SCIP_CALL( SCIPgetTransformedCons(scip,rawWitnessRow,&transformed) );
   SCIP_CALL( SCIPevalExpr(scip,SCIPgetExprNonlinear(transformed),solution,0) );
   livevalue=SCIPexprGetEvalValue(SCIPgetExprNonlinear(transformed));
   if( rawWitnessInvalid || rawWitnessLiveOnly )
   {
      cr_assert_eq(originalvalue,rawWitnessLiveOnly ? 0.0 : SCIP_INVALID);
      cr_assert_eq(livevalue,SCIP_INVALID);
   }
   else
   {
      cr_assert_float_eq(originalvalue,0.0,0.0);
      cr_assert_float_eq(livevalue,0.0,0.0);
   }
   SCIP_CALL( SCIPfreeSol(scip,&solution) );
   SCIP_CALL( SCIPreleaseExpr(scip,&rawWitnessChain) );
   return SCIP_OKAY;
}

static void rawWitnessModel(SCIP_Bool invalid,SCIP_Bool liveonly)
{
   SCIP_EXPR* chain;
   SCIP_EXPR* wrapped;
   SCIP_EXPR* children[2];
   SCIP_Real coefficients[2]={1.0,0.0};
   SCIP_Real factor=invalid ? 5e307 : ldexp(1.0,299);
   SCIP_PRESOL* observer;
   variable("x",0,4,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: (<x>-2)^2 -<e> <= 0;");
   rawWitnessRow=SCIPfindCons(scip,"objective");
   /* Every stored scalar stays finite. Only evaluating the affine child at
    * the proposed x=2 overflows in the invalid case. */
   SCIP_CALL_ABORT( SCIPcreateExprVar(scip,&chain,SCIPfindVar(scip,"x"),NULL,NULL) );
   {
      SCIP_EXPR* affine;
      SCIP_CALL_ABORT( SCIPcreateExprSum(scip,&affine,1,&chain,&factor,invalid ? 1e308 : 0.0,NULL,NULL) );
      SCIP_CALL_ABORT( SCIPreleaseExpr(scip,&chain) );
      chain=affine;
   }
   rawWitnessChain=chain;
   rawWitnessLiveOnly=liveonly;
   children[0]=SCIPgetExprNonlinear(rawWitnessRow);
   children[1]=chain;
   SCIP_CALL_ABORT( SCIPcreateExprSum(scip,&wrapped,2,children,coefficients,0.0,NULL,NULL) );
   SCIP_CALL_ABORT( SCIPchgExprNonlinear(scip,rawWitnessRow,wrapped) );
   SCIP_CALL_ABORT( SCIPreleaseExpr(scip,&wrapped) );
   rawWitnessObserved=0;
   rawWitnessInvalid=invalid;
   SCIP_CALL_ABORT( SCIPincludePresolBasic(scip,&observer,"observerawwitness",
      "observe zero-scaled raw source before ordinary simplification",200000000,1,
      SCIP_PRESOLTIMING_FAST,observeRawWitness,NULL) );
   SCIP_CALL_ABORT( SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE) );
   if( liveonly )
   {
      SCIP_CONS* transformed;
      SCIP_EXPR* current;
      SCIP_CALL_ABORT( SCIPtransformProb(scip) );
      SCIP_CALL_ABORT( SCIPgetTransformedCons(scip,rawWitnessRow,&transformed) );
      current=SCIPexprGetChildren(SCIPgetExprNonlinear(transformed))[1];
      cr_assert_neq(current,SCIPexprGetChildren(SCIPgetExprNonlinear(rawWitnessRow))[1]);
      /* Change only finite scalar data, preserving the owned tree's shape. */
      cr_assert(SCIPisExprSum(scip,current));
      SCIPmultiplyByConstantExprSum(current,5e307/ldexp(1.0,299));
      SCIPsetConstantExprSum(current,1e308);
   }
}

Test(integerquadratic,zero_scaled_raw_overflow_declines_before_fixing)
{
   /* At x=2, 1e308 + 5e307*x overflows binary64. The zero outer coefficient
    * erases it only in exact algebra; native original/live replay must refuse. */
   rawWitnessModel(TRUE,FALSE);
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(rawWitnessObserved,1);
   cr_assert_eq(fixings(),0);
}

Test(integerquadratic,live_only_zero_scaled_raw_overflow_declines)
{
   /* Original replay alone passes: only the actual current AST overflows. */
   rawWitnessModel(FALSE,TRUE);
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(rawWitnessObserved,1);
   cr_assert_eq(fixings(),0);
}

Test(integerquadratic,zero_scaled_finite_raw_control_activates)
{
   /* At x=2, 2^299*x is below the replay range cap and has the same canonical polynomial. */
   rawWitnessModel(FALSE,FALSE);
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(rawWitnessObserved,1);
   cr_assert_eq(fixings(),1);
}
/* Inject a live objective change at a supported PRESOLVING API stage. */
static SCIP_DECL_PRESOLEXEC(changeTestObjective)
{
   SCIP_VAR* transformed;
   (void)presol; (void)nrounds; (void)presoltiming;
   (void)nnewfixedvars; (void)nnewaggrvars; (void)nnewchgvartypes; (void)nnewchgbds;
   (void)nnewholes; (void)nnewdelconss; (void)nnewaddconss; (void)nnewupgdconss;
   (void)nnewchgcoefs; (void)nnewchgsides;
   (void)nfixedvars; (void)naggrvars; (void)nchgvartypes; (void)nchgbds; (void)naddholes;
   (void)ndelconss; (void)naddconss; (void)nupgdconss; (void)nchgcoefs; (void)nchgsides;
   SCIP_CALL( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"x"),&transformed) );
   SCIP_CALL( SCIPchgVarObj(scip,transformed,-4.0) );
   *result=SCIP_SUCCESS;
   return SCIP_OKAY;
}

/* A source winner is not authoritative after the live objective changes. */
Test(integerquadratic,changed_live_objective_declines)
{
   SCIP_PRESOL* injector;
   oneCoordinate(0);
   SCIP_CALL_ABORT( SCIPincludePresolBasic(scip,&injector,"changetestobjective","test live objective change",20000000,1,
      SCIP_PRESOLTIMING_FAST,changeTestObjective,NULL) );
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_eq(fixings(),0);
   cr_assert_float_eq(SCIPgetSolVal(scip,SCIPgetBestSol(scip),SCIPfindVar(scip,"x")),2.0,0.0);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),-5.6,1e-6);
}

/* No feasible seed supplies no optimality or infeasibility certificate. The
 * ordinary solver must retain ownership of the eventual infeasible result. */
Test(integerquadratic,infeasible_source_has_no_fixing_certificate)
{
   oneCoordinate(0);
   row("[nonlinear] <impossible>: <x>^2 <= -1;");
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_INFEASIBLE);
   cr_assert_eq(fixings(),0);
   cr_assert_null(SCIPgetBestSol(scip));
}

static int testInterruptCalls;
static SCIP_DECL_PRESOLEXEC(interruptTestSolve)
{
   (void)presol; (void)nrounds; (void)presoltiming;
   (void)nnewfixedvars; (void)nnewaggrvars; (void)nnewchgvartypes; (void)nnewchgbds;
   (void)nnewholes; (void)nnewdelconss; (void)nnewaddconss; (void)nnewupgdconss;
   (void)nnewchgcoefs; (void)nnewchgsides;
   (void)nfixedvars; (void)naggrvars; (void)nchgvartypes; (void)nchgbds; (void)naddholes;
   (void)ndelconss; (void)naddconss; (void)nupgdconss; (void)nchgcoefs; (void)nchgsides;
   *result=SCIP_DIDNOTFIND;
   if( testInterruptCalls++ == 0 )
   {
      SCIP_CALL( SCIPinterruptSolve(scip) );
   }
   return SCIP_OKAY;
}

/* An interrupted attempt leaves the original model usable after its transform
 * is discarded. This exercises public dispatch and teardown, not a private
 * producer hook or a timing-dependent interrupt in rational arithmetic. */
Test(integerquadratic,interrupted_model_can_be_retransformed)
{
   SCIP_PRESOL* interrupter;
   model();
   testInterruptCalls=0;
   SCIP_CALL_ABORT( SCIPincludePresolBasic(scip,&interrupter,"testinterrupt","interrupt first presolve",20000000,1,
      SCIP_PRESOLTIMING_FAST,interruptTestSolve,NULL) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(testInterruptCalls,1);
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_USERINTERRUPT);
   cr_assert_eq(fixings(),0);
   SCIP_CALL_ABORT( SCIPfreeTransform(scip) );
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_eq(fixings(),2);
   cr_assert_eq(testInterruptCalls,2);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),-4.6,1e-6);
}

/* As exact binary64 values, 0.1*3 > 0.3 by 2.8e-17, but the solver accepts x=3.
 * Excluding it would certify x=2 with value 0.390625 instead of 0.140625. */
static void decimalRow(const char* expression)
{
   variable("x",0,5,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: (<x>-2.625)^2 - <e> <= 0;");
   row(expression);
}
Test(integerquadratic,row_within_tolerance_declines)
{
   decimalRow("[linear] <restriction>: 0.1<x> <= 0.3;");
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_eq(fixings(),0);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),0.140625,1e-6);
}
Test(integerquadratic,left_hand_side_within_tolerance_declines)
{
   decimalRow("[linear] <restriction>: -0.1<x> >= -0.3;");
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_eq(fixings(),0);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),0.140625,1e-6);
}
/* (2,1) satisfies the equality exactly and is a feasible seed, so only the
 * tolerance rule stops the search from discarding the better (3,0). */
Test(integerquadratic,false_equality_with_exact_seed_declines)
{
   variable("x",0,5,0,SCIP_VARTYPE_INTEGER);
   variable("y",0,1,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: (<x>-2.625)^2 + (<y>-0.4)^2 - <e> <= 0;");
   row("[linear] <restriction>: 0.1<x> +0.09999999999999998<y> == 0.3;");
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_eq(fixings(),0);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),0.300625,1e-6);
}
/* SCIP's comparison is relative: at x=3 a violation of 1 on activity 3e6 is within tolerance. */
Test(integerquadratic,relative_violation_within_tolerance_declines)
{
   decimalRow("[linear] <restriction>: 1000000<x> <= 2999999;");
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
/* The solver can accept x=3 here: 3 is at about the relative tolerance of 3e6, and x may also shift. */
Test(integerquadratic,right_hand_side_within_margin_declines)
{
   decimalRow("[linear] <restriction>: 1000000<x> <= 2999997;");
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
Test(integerquadratic,left_hand_side_within_margin_declines)
{
   decimalRow("[linear] <restriction>: -1000000<x> >= -2999997;");
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
/* (2,2) violates the row by 2, but SCIP accepts (2,2.0000002), which is integral within tolerance.
 * Excluding (2,2) would certify (2,3) with value 0.4. */
Test(integerquadratic,integrality_shift_within_margin_declines)
{
   variable("x",0,5,0,SCIP_VARTYPE_INTEGER);
   variable("y",0,5,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: (<x>-2.2)^2 + (<y>-2.4)^2 - <e> <= 0;");
   row("[linear] <restriction>: 10000000<x> -9999999<y> <= 0;");
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
/* At x=3 the violation is 5. The quadratic term moves by about 6 per unit of coefficient, so the
 * row can move by 9 under the shift, more than the sum of its coefficients would suggest. */
Test(integerquadratic,quadratic_shift_within_margin_declines)
{
   decimalRow("[nonlinear] <restriction>: 1000000*<x>^2 - 3000000*<x> <= -5;");
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
/* A violation beyond the margin still excludes the point. */
Test(integerquadratic,relative_violation_beyond_margin_excludes)
{
   decimalRow("[linear] <restriction>: 1000000<x> <= 2999990;");
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_eq(fixings(),1);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),0.390625,1e-6);
}
/* The exact row is x <= 2. Native evaluation loses x in (2^63 + x) - 2^63. */
Test(integerquadratic,cancelling_original_row_declines)
{
   SCIP_EXPR* x;
   SCIP_EXPR* inner;
   SCIP_EXPR* outer;
   SCIP_CONS* cons;
   SCIP_SOL* point;
   SCIP_Bool feasible;
   decimalRow("[linear] <control>: <x> <= 5;");
   SCIP_CALL_ABORT( SCIPcreateExprVar(scip,&x,SCIPfindVar(scip,"x"),NULL,NULL) );
   SCIP_CALL_ABORT( SCIPcreateExprSum(scip,&inner,1,&x,NULL,0x1p63,NULL,NULL) );
   SCIP_CALL_ABORT( SCIPcreateExprSum(scip,&outer,1,&inner,NULL,-0x1p63,NULL,NULL) );
   SCIP_CALL_ABORT( SCIPcreateConsBasicNonlinear(scip,&cons,"cancelling",outer,-SCIPinfinity(scip),2) );
   SCIP_CALL_ABORT( SCIPaddCons(scip,cons) );
   SCIP_CALL_ABORT( SCIPreleaseCons(scip,&cons) );
   SCIP_CALL_ABORT( SCIPreleaseExpr(scip,&outer) );
   SCIP_CALL_ABORT( SCIPreleaseExpr(scip,&inner) );
   SCIP_CALL_ABORT( SCIPreleaseExpr(scip,&x) );

   SCIP_CALL_ABORT( SCIPcreateOrigSol(scip,&point,NULL) );
   SCIP_CALL_ABORT( SCIPsetSolVal(scip,point,SCIPfindVar(scip,"x"),3) );
   SCIP_CALL_ABORT( SCIPsetSolVal(scip,point,SCIPfindVar(scip,"e"),0.140625) );
   SCIP_CALL_ABORT( SCIPcheckSolOrig(scip,point,&feasible,FALSE,TRUE) );
   cr_assert(feasible);
   SCIP_CALL_ABORT( SCIPfreeSol(scip,&point) );

   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
/* SCIP clamps the activity at x=3 to 1e20 and accepts the point. */
Test(integerquadratic,clamped_linear_activity_declines)
{
   SCIP_SOL* point;
   SCIP_Bool feasible;
   decimalRow("[linear] <restriction>: 4e19<x> <= 9.9999995e19;");
   SCIP_CALL_ABORT( SCIPcreateOrigSol(scip,&point,NULL) );
   SCIP_CALL_ABORT( SCIPsetSolVal(scip,point,SCIPfindVar(scip,"x"),3) );
   SCIP_CALL_ABORT( SCIPsetSolVal(scip,point,SCIPfindVar(scip,"e"),0.140625) );
   SCIP_CALL_ABORT( SCIPcheckSolOrig(scip,point,&feasible,FALSE,TRUE) );
   cr_assert(feasible);
   SCIP_CALL_ABORT( SCIPfreeSol(scip,&point) );

   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
/* min e with 2^27 (x^2 - x) <= e has the exact optimum 0 at x in {0,1}. SCIP accepts x = 2^-21, which is
 * integral within tolerance, with e = 2^-15 - 64. Fixing x at the exact winner would cut that point off. */
static void supplyIncumbent(SCIP_Real x)
{
   SCIP_SOL* sol;
   SCIP_Bool stored;
   variable("x",0,2,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: 134217728*<x>^2 - 134217728*<x> - <e> <= 0;");
   SCIP_CALL_ABORT( SCIPcreateSol(scip,&sol,NULL) );
   SCIP_CALL_ABORT( SCIPsetSolVal(scip,sol,SCIPfindVar(scip,"x"),x) );
   SCIP_CALL_ABORT( SCIPsetSolVal(scip,sol,SCIPfindVar(scip,"e"),134217728*(x*x-x)) );
   SCIP_CALL_ABORT( SCIPaddSolFree(scip,&sol,&stored) );
   cr_assert(stored);
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
}
Test(integerquadratic,supplied_incumbent_below_optimum_declines)
{
   supplyIncumbent(ldexp(1,-21));
   cr_assert_lt(SCIPgetSolOrigObj(scip,SCIPgetBestSol(scip)),-63);
   cr_assert_eq(fixings(),0);
}
/* A stored copy of the witness point is the stored witness. */
Test(integerquadratic,supplied_incumbent_at_optimum_fixes)
{
   supplyIncumbent(1);
   cr_assert_eq(fixings(),1);
}
/* An incumbent above the optimum is no reason to refuse; the stored witness becomes best. */
Test(integerquadratic,supplied_incumbent_above_optimum_fixes)
{
   supplyIncumbent(2);
   cr_assert_eq(fixings(),1);
}
/* min 3t with x^2 - 3t <= -2^28 has the optimum 2^28 at x = 0. The binary64 witness t rounds 2^28/3 down, so
 * its exact objective lies 1.5e-8 below the optimum, more than epsilon, although SCIP reports 2^28. */
Test(integerquadratic,witness_objective_off_by_more_than_epsilon_declines)
{
   variable("x",0,2,0,SCIP_VARTYPE_INTEGER);
   variable("t",-SCIPinfinity(scip),SCIPinfinity(scip),3,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 - 3*<t> <= -268435456;");
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
/* The optimum m = 30000000.029296878/3 lies 6.2e-10 below its binary64 witness, but the largest binary64
 * number at or below m is one ulp (1.9e-9) below the witness: SCIP's cutoff test would not close on it. */
Test(integerquadratic,open_cutoff_declines)
{
   variable("x",0,2,0,SCIP_VARTYPE_INTEGER);
   variable("t",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 - 3*<t> <= -30000000.029296878;");
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
/* After the publication, a root callback offers x = 0, t = -5e-7, which SCIP accepts (row violated by
 * 5e-7). The solve must end on the stored witness, so no node is processed and the point is never offered. */
static SCIP_Bool lateroffered;
static SCIP_DECL_EVENTINITSOL(catchFocus)
{
   SCIP_CALL( SCIPcatchEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, NULL, NULL) );
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXITSOL(dropFocus)
{
   SCIP_CALL( SCIPdropEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, NULL, -1) );
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXEC(offerLaterPoint)
{
   SCIP_SOL* sol;
   SCIP_Bool stored;
   lateroffered = TRUE;
   SCIP_CALL( SCIPcreateSol(scip, &sol, NULL) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "t"), -5e-7) );
   SCIP_CALL( SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored) );
   return SCIP_OKAY;
}
static void solveWithLaterPoint(void)
{
   SCIP_EVENTHDLR* hdlr;
   lateroffered = FALSE;
   SCIP_CALL_ABORT( SCIPincludeEventhdlrBasic(scip, &hdlr, "later", "offers a later root point", offerLaterPoint, NULL) );
   SCIP_CALL_ABORT( SCIPsetEventhdlrInitsol(scip, hdlr, catchFocus) );
   SCIP_CALL_ABORT( SCIPsetEventhdlrExitsol(scip, hdlr, dropFocus) );
   SCIP_CALL_ABORT( SCIPsetLongintParam(scip, "limits/nodes", 1) );
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_not(lateroffered);
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert_eq(SCIPgetPrimalbound(scip), 0.0);
}
Test(integerquadratic,solve_ends_on_witness)
{
   SCIP_CALL_ABORT( SCIPsetBoolParam(scip,"presolving/finitefibers/enabled",FALSE) );
   variable("x",0,2,0,SCIP_VARTYPE_INTEGER);
   variable("t",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 - <t> <= 0;");
   solveWithLaterPoint();
   cr_assert_eq(fixings(),1);
}
/* With the objective limit -5e-7, SCIP counts the witness 0 as meeting the limit within tolerance but reports
 * the limit as its primal bound, a value no stored point attains. The guard must refuse. */
Test(integerquadratic,objective_limit_below_witness_declines)
{
   SCIP_CALL_ABORT( SCIPsetBoolParam(scip,"presolving/finitefibers/enabled",FALSE) );
   variable("x",0,2,0,SCIP_VARTYPE_INTEGER);
   variable("t",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 - <t> <= 0;");
   SCIP_CALL_ABORT( SCIPsetObjlimit(scip,-5e-7) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
/* With feastol 8590.5 * 2^-33, SCIP's integrality arithmetic accepts the double below 999901 - feastol as
 * integral, and that point passes the bound check at ub = 999900.0000321843: a point next to 999901 is
 * accepted although 999901 - feastol itself fails the bound. */
Test(integerquadratic,integrality_rounding_tie_at_bound_declines)
{
   SCIP_CALL_ABORT( SCIPsetRealParam(scip,"numerics/feastol",ldexp(8590.5,-33)) );
   variable("x",999898,999900.0000321843,0,SCIP_VARTYPE_INTEGER);
   variable("t",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 - 1999802*<x> - <t> <= -999802009801;");
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
/* The original check keeps the declared bound 1.5e-6 and accepts x = 9e-7, integral within tolerance, with
 * t = 0; the search covers 1..2 only. */
Test(integerquadratic,fractional_bound_admits_point_below_box_declines)
{
   variable("x",1.5e-6,2,0,SCIP_VARTYPE_INTEGER);
   variable("t",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 - <t> <= 0;");
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
/* At lb = -999998 the binary64 point -999999 + 1e-6 is not integral within tolerance, and the next point that is
 * fails the bound check: no point near -999999 is accepted, and the feature acts. */
Test(integerquadratic,bound_neighbor_outside_tolerance_fixes)
{
   variable("x",-999998,-999996,0,SCIP_VARTYPE_INTEGER);
   variable("t",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 + 1999996*<x> - <t> <= -999996000004;");
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),1);
}
/* SCIP's bound check is relative: with ub = 1e6 it accepts x = 1e6 + 1, where (x - 1e6 - 1)^2 is smallest.
 * The search covers 999998..1e6 only, so fixing x = 1e6 would exclude an accepted better point. */
Test(integerquadratic,relative_upper_bound_admits_next_integer_declines)
{
   variable("x",999998,1000000,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 - 2000002*<x> - <e> <= 0;");
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
Test(integerquadratic,relative_lower_bound_admits_next_integer_declines)
{
   variable("x",-1000000,-999998,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 + 2000002*<x> - <e> <= 0;");
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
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
