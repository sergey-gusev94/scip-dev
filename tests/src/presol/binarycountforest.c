/** Exact binary interaction-count forest regression tests. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_sum.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "scip/pub_expr.h"
#include "include/scip_test.h"
#ifdef SCIP_WITH_BINARYCOUNTFOREST
static SCIP* scip;
static void setup(void)
{
   SCIP_CALL_ABORT( SCIPcreate(&scip) );
   SCIP_CALL_ABORT( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL_ABORT( SCIPcreateProbBasic(scip,"binarycountforest") );
   SCIP_CALL_ABORT( SCIPsetIntParam(scip,"display/verblevel",0) );
   SCIP_CALL_ABORT( SCIPsetBoolParam(scip,"presolving/binarycountforest/enabled",TRUE) );
   SCIP_CALL_ABORT( SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE) );
}
static void teardown(void)
{
   SCIP_CALL_ABORT( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(),0);
}
TestSuite(binarycountforest,.init=setup,.fini=teardown);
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
static int fixings(void) { return SCIPpresolGetNFixedVars(SCIPfindPresol(scip,"binarycountforest")); }
static void model(void)
{
   variable("x",0,1,0,SCIP_VARTYPE_BINARY);
   variable("y",0,1,0,SCIP_VARTYPE_BINARY);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: -1.25*<x> - 0.75*<y> + 0.5*<x>*<y> - <e> <= 0;");
}

/** Keep an original operand even when its coefficient is zero. */
static void zeroWeightedChain(SCIP_Real factor, SCIP_Bool invalid, SCIP_Bool cancellation)
{
   SCIP_CONS* cons=SCIPfindCons(scip,"objective");
   SCIP_EXPR* chain;
   SCIP_EXPR* wrapper;
   SCIP_EXPR* children[2];
   SCIP_Real coefficients[2]={1,0};
   SCIP_SOL* point;
   int i;
   SCIP_CALL_ABORT( SCIPcreateOrigSol(scip,&point,NULL) );
   SCIP_CALL_ABORT( SCIPsetSolVal(scip,point,SCIPfindVar(scip,"x"),1) );
   if( cancellation )
   {
      SCIP_EXPR* values[4];
      SCIP_Real scales[4]={576460752303423488.0,1,-576460752303423488.0,-1};
      for( i=0; i<4; ++i )
         SCIP_CALL_ABORT( SCIPcreateExprVar(scip,&values[i],SCIPfindVar(scip,"x"),NULL,NULL) );
      SCIP_CALL_ABORT( SCIPcreateExprSum(scip,&chain,4,values,scales,0,NULL,NULL) );
      for( i=0; i<4; ++i ) SCIP_CALL_ABORT( SCIPreleaseExpr(scip,&values[i]) );
      SCIP_CALL_ABORT( SCIPevalExpr(scip,chain,point,0) );
      /* At x=1 the exact sum is zero; ordered binary64 additions give -1.
       * Retaining a variable prevents constant-only simplification from
       * attempting to construct an infinity-valued literal. */
      cr_assert_eq(SCIPexprGetEvalValue(chain),-1);
   }
   else
      SCIP_CALL_ABORT( SCIPcreateExprVar(scip,&chain,SCIPfindVar(scip,"x"),NULL,NULL) );
   for( i=0; i<30; ++i )
   {
      SCIP_EXPR* next;
      SCIP_CALL_ABORT( SCIPcreateExprSum(scip,&next,1,&chain,&factor,0,NULL,NULL) );
      SCIP_CALL_ABORT( SCIPreleaseExpr(scip,&chain) );
      chain=next;
   }
   SCIP_CALL_ABORT( SCIPevalExpr(scip,chain,point,0) );
   cr_assert_eq(SCIPexprGetEvalValue(chain)==SCIP_INVALID,invalid);
   SCIP_CALL_ABORT( SCIPfreeSol(scip,&point) );
   children[0]=SCIPgetExprNonlinear(cons);
   children[1]=chain;
   SCIP_CALL_ABORT( SCIPcreateExprSum(scip,&wrapper,2,children,coefficients,0,NULL,NULL) );
   SCIP_CALL_ABORT( SCIPchgExprNonlinear(scip,cons,wrapper) );
   SCIP_CALL_ABORT( SCIPreleaseExpr(scip,&wrapper) );
   SCIP_CALL_ABORT( SCIPreleaseExpr(scip,&chain) );
}

static SCIP_Bool originalWitnessFeasible(void)
{
   SCIP_SOL* sol;
   SCIP_Bool feasible;
   SCIP_CALL_ABORT( SCIPcreateOrigSol(scip,&sol,NULL) );
   SCIP_CALL_ABORT( SCIPsetSolVal(scip,sol,SCIPfindVar(scip,"x"),1) );
   SCIP_CALL_ABORT( SCIPsetSolVal(scip,sol,SCIPfindVar(scip,"y"),1) );
   SCIP_CALL_ABORT( SCIPsetSolVal(scip,sol,SCIPfindVar(scip,"e"),-1.5) );
   SCIP_CALL_ABORT( SCIPcheckSolOrig(scip,sol,&feasible,FALSE,TRUE) );
   SCIP_CALL_ABORT( SCIPfreeSol(scip,&sol) );
   return feasible;
}

static void numericalWitnessModel(SCIP_Real factor, SCIP_Bool invalid, SCIP_Bool cancellation)
{
   model();
   zeroWeightedChain(factor,invalid,cancellation);
   SCIP_CALL_ABORT( SCIPsetSeparating(scip,SCIP_PARAMSETTING_OFF,TRUE) );
   SCIP_CALL_ABORT( SCIPsetPresolving(scip,SCIP_PARAMSETTING_OFF,TRUE) );
   SCIP_CALL_ABORT( SCIPsetIntParam(scip,"presolving/maxrounds",1) );
   SCIP_CALL_ABORT( SCIPsetIntParam(scip,"presolving/binarycountforest/maxrounds",1) );
   SCIP_CALL_ABORT( SCIPsetBoolParam(scip,"presolving/binarycountforest/enabled",TRUE) );
   SCIP_CALL_ABORT( SCIPsetLongintParam(scip,"limits/nodes",0) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
}

Test(binarycountforest,invalid_original_operand_under_zero_declines)
{
   numericalWitnessModel(549755813888.0,TRUE,FALSE); /* (2^39)^30 is outside binary64. */
   cr_assert(!originalWitnessFeasible());
   cr_assert_eq(fixings(),0);
}

Test(binarycountforest,finite_original_operand_under_zero_still_activates)
{
   numericalWitnessModel(2,FALSE,FALSE);
   cr_assert(originalWitnessFeasible());
   cr_assert_eq(fixings(),2);
}

Test(binarycountforest,canceled_original_sum_uses_binary64_evaluation)
{
   numericalWitnessModel(549755813888.0,TRUE,TRUE);
   cr_assert(!originalWitnessFeasible());
   cr_assert_eq(fixings(),0);
}
static void matrixModel(int n,const double* unary,const double* pair)
{
   SCIP_VAR* linvars[129];
   SCIP_Real lincoefs[129];
   SCIP_VAR* left[8256];
   SCIP_VAR* right[8256];
   SCIP_Real coefficients[8256];
   SCIP_CONS* cons;
   int i,j,terms=0;
   char name[32];
   cr_assert_leq(n,128);
   for( i=0; i<n; ++i )
   {
      SCIPsnprintf(name,sizeof(name),"x%d",i);
      variable(name,0,1,0,SCIP_VARTYPE_BINARY);
      linvars[i]=SCIPfindVar(scip,name); lincoefs[i]=unary[i];
   }
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   linvars[n]=SCIPfindVar(scip,"e"); lincoefs[n]=-1;
   for( i=0; i<n; ++i ) for( j=0; j<i; ++j ) if( pair[n*i+j]!=0 )
   {
      left[terms]=linvars[i]; right[terms]=linvars[j]; coefficients[terms++]=pair[n*i+j];
   }
   SCIP_CALL_ABORT( SCIPcreateConsBasicQuadraticNonlinear(scip,&cons,"objective",n+1,linvars,lincoefs,
      terms,left,right,coefficients,-SCIPinfinity(scip),0) );
   SCIP_CALL_ABORT( SCIPaddCons(scip,cons) );
   SCIP_CALL_ABORT( SCIPreleaseCons(scip,&cons) );
}
Test(binarycountforest,dense_unequal_unary_counts)
{
   double unary[32],pair[32*32]; int i;
   for( i=0; i<32; ++i ) unary[i]=i-16;
   for( i=0; i<32*32; ++i ) pair[i]=4;
   matrixModel(32,unary,pair);
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),-34,1e-8);
   cr_assert_eq(fixings(),32);
}
Test(binarycountforest,independent_small_binary_oracle)
{
   unsigned seed=217;
   int test;
   for( test=0; test<32; ++test )
   {
      double unary[8],pair[64],best=SCIPinfinity(scip);
      double internal[4],edge[3];
      int i,j,mask;
      if( test>0 ) { teardown(); setup(); }
      for( i=0; i<4; ++i ) { seed=1664525*seed+1013904223; internal[i]=((int)(seed%9)-4)*0.25; }
      for( i=0; i<3; ++i ) { seed=1664525*seed+1013904223; edge[i]=((int)(seed%7)-3)*0.5; }
      for( i=0; i<8; ++i )
      {
         seed=1664525*seed+1013904223; unary[i]=((int)(seed%17)-8)*0.25;
         for( j=0; j<8; ++j )
            pair[8*i+j]=i/2==j/2 ? internal[i/2] : abs(i/2-j/2)==1 ? edge[MIN(i/2,j/2)] : 0;
      }
      /* This enumeration uses original binary assignments, not group counts. */
      for( mask=0; mask<256; ++mask )
      {
         double value=0;
         for( i=0; i<8; ++i ) if( mask&(1<<i) )
         {
            value+=unary[i];
            for( j=0; j<i; ++j ) if( mask&(1<<j) ) value+=pair[8*i+j];
         }
         if( value<best ) best=value;
      }
      matrixModel(8,unary,pair);
      SCIP_CALL_ABORT( SCIPsolve(scip) );
      cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
      cr_assert_float_eq(SCIPgetPrimalbound(scip),best,1e-8,"case %d",test);
      cr_assert_eq(fixings(),8,"case %d",test);
   }
}
Test(binarycountforest,original_row_excludes_unconstrained_attainer)
{
   model(); row("[linear] <restriction>: <x> + <y> <= 1;");
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),-1.25,1e-8);
   cr_assert_eq(fixings(),0);
}
Test(binarycountforest,disabled)
{
   model(); SCIP_CALL_ABORT( SCIPsetBoolParam(scip,"presolving/binarycountforest/enabled",FALSE) );
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_float_eq(SCIPgetPrimalbound(scip),-1.5,1e-8); cr_assert_eq(fixings(),0);
}
Test(binarycountforest,maximization_scaled_carrier)
{
   variable("x",0,1,0,SCIP_VARTYPE_BINARY);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),2,SCIP_VARTYPE_CONTINUOUS);
   SCIP_CALL_ABORT( SCIPsetObjsense(scip,SCIP_OBJSENSE_MAXIMIZE) );
   row("[nonlinear] <objective>: 1.2*<x> - 3*<e> >= 0;");
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_float_eq(SCIPgetPrimalbound(scip),0.8,1e-8); cr_assert_eq(fixings(),1);
}
Test(binarycountforest,general_integer_declines)
{
   variable("x",0,2,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: -<x> - <e> <= 0;");
   SCIP_CALL_ABORT( SCIPpresolve(scip) ); cr_assert_eq(fixings(),0);
}
Test(binarycountforest,nonforest_quotient_declines)
{
   const int n=9; double unary[9],pair[81]; int i,j;
   for( i=0; i<n; ++i )
   {
      unary[i]=-1;
      for( j=0; j<n; ++j ) pair[n*i+j]=(i+1)%n==j || (j+1)%n==i ? 1 : 0;
   }
   matrixModel(n,unary,pair);
   SCIP_CALL_ABORT( SCIPpresolve(scip) ); cr_assert_eq(fixings(),0);
}
Test(binarycountforest,dual_reductions_disabled)
{
   model(); SCIP_CALL_ABORT( SCIPsetBoolParam(scip,"misc/allowstrongdualreds",FALSE) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) ); cr_assert_eq(fixings(),0);
}
Test(binarycountforest,reoptimization_declines)
{
   model();
   SCIP_CALL_ABORT( SCIPenableReoptimization(scip,TRUE) );
   cr_assert(!SCIPallowStrongDualReds(scip));
   SCIP_CALL_ABORT( SCIPpresolve(scip) ); cr_assert_eq(fixings(),0);
   /* Finish the solve and release reoptimization solve data before teardown.
    * The preceding presolve assertion is the feature refusal contract. */
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(fixings(),0);
   SCIP_CALL_ABORT( SCIPfreeReoptSolve(scip) );
}
Test(binarycountforest,unchecked_source_objective_declines)
{
   model();
   SCIP_CALL_ABORT( SCIPsetConsChecked(scip,SCIPfindCons(scip,"objective"),FALSE) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) ); cr_assert_eq(fixings(),0);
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
static SCIP_DECL_CONSEXIT(exitHiddenRestriction)
{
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
Test(binarycountforest,hidden_handler_without_constraint_objects_declines)
{
   SCIP_CONSHDLR* handler;
   variable("x",0,1,0,SCIP_VARTYPE_BINARY);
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
Test(binarycountforest,active_solution_counting_declines)
{
   model();
   SCIP_CALL_ABORT( SCIPsetBoolParam(scip,"constraints/countsols/active",TRUE) );
   cr_assert(SCIPallowStrongDualReds(scip));
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
Test(binarycountforest,disabled_transformed_source_row_declines)
{
   SCIP_CONS* transformed;
   model();
   row("[linear] <restriction>: <x> >= 1;");
   SCIP_CALL_ABORT( SCIPtransformProb(scip) );
   SCIP_CALL_ABORT( SCIPgetTransformedCons(scip,SCIPfindCons(scip,"restriction"),&transformed) );
   SCIP_CALL_ABORT( SCIPdisableCons(scip,transformed) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
Test(binarycountforest,native_clique_declines)
{
   SCIP_VAR* variables[2];
   SCIP_Bool infeasible;
   variable("x",0,1,0,SCIP_VARTYPE_BINARY);
   variable("y",0,1,0,SCIP_VARTYPE_BINARY);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 + <y>^2 - 1.4*<x> - 1.4*<y> - <e> <= 0;");
   row("[linear] <clique-source>: <x> + <y> <= 2;");
   SCIP_CALL_ABORT( SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE) );
   SCIP_CALL_ABORT( SCIPtransformProb(scip) );
   SCIP_CALL_ABORT( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"x"),&variables[0]) );
   SCIP_CALL_ABORT( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"y"),&variables[1]) );
   SCIP_CALL_ABORT( SCIPaddClique(scip,variables,NULL,2,FALSE,&infeasible,NULL) );
   cr_assert(!infeasible);
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
Test(binarycountforest,implied_integer_carrier_declines)
{
   SCIP_Bool infeasible;
   model();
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
   SCIP_CALL( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"e"),&x) );
   SCIP_CALL( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"x"),&y) );
   SCIP_CALL( SCIPaddVarVub(scip,x,y,1,100,&infeasible,nchgbds) );
   cr_assert(!infeasible);
   cr_assert_gt(SCIPvarGetNVubs(x),0);
   *result=SCIP_SUCCESS;
   return SCIP_OKAY;
}
Test(binarycountforest,native_variable_bound_declines)
{
   SCIP_PRESOL* injector;
   variable("x",0,1,0,SCIP_VARTYPE_INTEGER);
   variable("y",0,1,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 + <y>^2 - 2.8*<x> - 2.8*<y> - <e> <= 0;");
   row("[linear] <source>: <x> + <y> <= 2;");
   SCIP_CALL_ABORT( SCIPincludePresolBasic(scip,&injector,"addtestbound","test native variable bound",20000000,1,
      SCIP_PRESOLTIMING_FAST,addTestVariableBound,NULL) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
Test(binarycountforest,native_implication_declines)
{
   SCIP_VAR* x;
   SCIP_VAR* y;
   SCIP_Bool infeasible;
   variable("x",0,1,0,SCIP_VARTYPE_BINARY);
   variable("y",0,1,0,SCIP_VARTYPE_INTEGER);
   variable("e",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   row("[nonlinear] <objective>: <x>^2 + <y>^2 - 1.2*<x> - 3.2*<y> - <e> <= 0;");
   row("[linear] <source>: <x> + <y> <= 2;");
   SCIP_CALL_ABORT( SCIPtransformProb(scip) );
   SCIP_CALL_ABORT( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"x"),&x) );
   SCIP_CALL_ABORT( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"e"),&y) );
   SCIP_CALL_ABORT( SCIPaddVarImplication(scip,x,TRUE,y,SCIP_BOUNDTYPE_UPPER,100,&infeasible,NULL) );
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
Test(binarycountforest,unknown_fixed_variable_declines)
{
   SCIP_PRESOL* injector;
   model();
   SCIP_CALL_ABORT( SCIPincludePresolBasic(scip,&injector,"addtestfixed","test unknown fixed variable",20000000,1,
      SCIP_PRESOLTIMING_FAST,addTestFixedVariable,NULL) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}
Test(binarycountforest,added_transformed_row_declines)
{
   SCIP_VAR* x;
   SCIP_CONS* cons;
   SCIP_Real coefficient=1;
   model();
   SCIP_CALL_ABORT( SCIPtransformProb(scip) );
   SCIP_CALL_ABORT( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"x"),&x) );
   SCIP_CALL_ABORT( SCIPcreateConsBasicLinear(scip,&cons,"added",1,&x,&coefficient,-SCIPinfinity(scip),0) );
   SCIP_CALL_ABORT( SCIPaddCons(scip,cons) );
   SCIP_CALL_ABORT( SCIPreleaseCons(scip,&cons) );
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),-0.75,1e-6);
   cr_assert_eq(fixings(),0);
}

/** Isolate admission from ordinary presolvers that may remove the test row. */
static void isolateAdmission(void)
{
   SCIP_CALL_ABORT( SCIPsetPresolving(scip,SCIP_PARAMSETTING_OFF,TRUE) );
   SCIP_CALL_ABORT( SCIPsetIntParam(scip,"presolving/maxrounds",1) );
   SCIP_CALL_ABORT( SCIPsetIntParam(scip,"presolving/binarycountforest/maxrounds",1) );
   SCIP_CALL_ABORT( SCIPsetBoolParam(scip,"presolving/binarycountforest/enabled",TRUE) );
}

Test(binarycountforest,copied_original_has_independent_carrier_and_parameters)
{
   SCIP* copy;
   SCIP_Bool valid,enabled;
   model();
   SCIP_CALL_ABORT( SCIPaddOrigObjoffset(scip,7) );
   SCIP_CALL_ABORT( SCIPcreate(&copy) );
   SCIP_CALL_ABORT( SCIPcopyOrig(scip,copy,NULL,NULL,"copy",FALSE,FALSE,FALSE,&valid) );
   cr_assert(valid);
   cr_assert_eq(SCIPgetSubscipDepth(copy),SCIPgetSubscipDepth(scip)+1);
   SCIP_CALL_ABORT( SCIPgetBoolParam(copy,"presolving/binarycountforest/enabled",&enabled) );
   cr_assert(enabled);
   cr_assert_neq(SCIPfindVar(copy,"e"),SCIPfindVar(scip,"e"));
   SCIP_CALL_ABORT( SCIPsolve(copy) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(copy,"binarycountforest")),2);
   cr_assert_float_eq(SCIPgetPrimalbound(copy),5.5,1e-8);
   SCIP_CALL_ABORT( SCIPfree(&copy) );
   cr_assert_eq(SCIPgetStage(scip),SCIP_STAGE_PROBLEM);
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(fixings(),2);
   cr_assert_float_eq(SCIPgetPrimalbound(scip),5.5,1e-8);
}

Test(binarycountforest,changed_live_objective_declines_even_when_point_is_feasible)
{
   SCIP_VAR* x;
   model(); isolateAdmission();
   SCIP_CALL_ABORT( SCIPtransformProb(scip) );
   SCIP_CALL_ABORT( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"x"),&x) );
   SCIP_CALL_ABORT( SCIPchgVarObj(scip,x,10) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}

Test(binarycountforest,weakened_live_source_row_declines)
{
   SCIP_CONS* cons;
   model(); isolateAdmission();
   row("[linear] <retained>: <x> + <y> <= 2;");
   SCIP_CALL_ABORT( SCIPtransformProb(scip) );
   SCIP_CALL_ABORT( SCIPgetTransformedCons(scip,SCIPfindCons(scip,"retained"),&cons) );
   SCIP_CALL_ABORT( SCIPchgRhsLinear(scip,cons,3) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}

static SCIP_DECL_PRESOLEXEC(excludeTestAttainer)
{
   SCIP_VAR* y;
   SCIP_CALL( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"y"),&y) );
   SCIP_CALL( SCIPchgVarUb(scip,y,0) );
   ++*nchgbds;
   *result=SCIP_SUCCESS;
   return SCIP_OKAY;
}
Test(binarycountforest,live_bound_excludes_attainer_without_partial_fixing)
{
   SCIP_PRESOL* injector;
   model(); isolateAdmission();
   SCIP_CALL_ABORT( SCIPincludePresolBasic(scip,&injector,"excludeattainer","exclude cube winner",20000000,1,
      SCIP_PRESOLTIMING_FAST,excludeTestAttainer,NULL) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}

static SCIP_DECL_PRESOLEXEC(fixTestMappedCoordinate)
{
   SCIP_VAR* z;
   SCIP_Bool infeasible,fixed;
   SCIP_CALL( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"z"),&z) );
   SCIP_CALL( SCIPfixVar(scip,z,0,&infeasible,&fixed) );
   cr_assert(!infeasible && fixed);
   *nfixedvars+=fixed;
   *result=SCIP_SUCCESS;
   return SCIP_OKAY;
}
Test(binarycountforest,mapped_fixed_coordinate_keeps_original_authority)
{
   SCIP_PRESOL* injector;
   model();
   variable("z",0,1,0,SCIP_VARTYPE_BINARY);
   isolateAdmission();
   SCIP_CALL_ABORT( SCIPincludePresolBasic(scip,&injector,"fixmapped","fix a mapped coordinate",20000000,1,
      SCIP_PRESOLTIMING_FAST,fixTestMappedCoordinate,NULL) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),2);
}

Test(binarycountforest,stopped_attempt_does_not_poison_later_solve)
{
   model();
   SCIP_CALL_ABORT( SCIPsetRealParam(scip,"limits/time",0) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_TIMELIMIT);
   SCIP_CALL_ABORT( SCIPfreeTransform(scip) );
   SCIP_CALL_ABORT( SCIPsetRealParam(scip,"limits/time",20) );
   SCIP_CALL_ABORT( SCIPsolve(scip) );
   cr_assert_eq(fixings(),2);
   cr_assert_eq(SCIPgetStatus(scip),SCIP_STATUS_OPTIMAL);
}

Test(binarycountforest,overdepth_original_operand_declines_after_live_simplification)
{
   SCIP_EXPR* chain;
   SCIP_CONS* cons;
   int i;
   model(); isolateAdmission();
   cons=SCIPfindCons(scip,"objective");
   chain=SCIPgetExprNonlinear(cons);
   SCIPcaptureExpr(chain);
   for( i=0; i<65; ++i )
   {
      SCIP_EXPR* next;
      SCIP_Real coefficient=1;
      SCIP_CALL_ABORT( SCIPcreateExprSum(scip,&next,1,&chain,&coefficient,0,NULL,NULL) );
      SCIP_CALL_ABORT( SCIPreleaseExpr(scip,&chain) );
      chain=next;
   }
   SCIP_CALL_ABORT( SCIPchgExprNonlinear(scip,cons,chain) );
   SCIP_CALL_ABORT( SCIPreleaseExpr(scip,&chain) );
   SCIP_CALL_ABORT( SCIPpresolve(scip) );
   cr_assert_eq(fixings(),0);
}

#else
Test(binarycountforest,unavailable_feature_rejected)
{
   SCIP* scip;
   SCIP_Bool enabled;
   SCIP_CALL_ABORT( SCIPcreate(&scip) );
   SCIP_CALL_ABORT( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL_ABORT( SCIPgetBoolParam(scip,"presolving/binarycountforest/enabled",&enabled) );
   cr_assert(!enabled);
   cr_assert_eq(SCIPsetBoolParam(scip,"presolving/binarycountforest/enabled",TRUE),SCIP_INVALIDCALL);
   SCIP_CALL_ABORT( SCIPfree(&scip) );
}
#endif
