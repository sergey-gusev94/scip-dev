/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/expr_log.h"
#include "scip/expr_pow.h"
#include "scip/expr_product.h"
#include "scip/expr_sum.h"
#include "scip/expr_var.h"
/* Inject failures only into this translation unit's feature calls. The real
 * native presolver and all ordinary SCIP calls remain untouched. */
static int failureBoundary;
static int liveWitnesses;
/* The optional native allocation probes require the ordinary executable core
 * (not a shared-library interposition assumption) and GNU ld --wrap for
 * BMSallocBlockMemory_call and BMSreallocMemoryArray_call. The qualification
 * packet records the exact compile/link recipe. No native source is replaced. */
#ifdef CONCAVECARDINALITY_NATIVE_FAILURES
#include "scip/struct_scip.h"
#include "scip/struct_primal.h"
#include "scip/struct_sol.h"
#include "scip/misc.h"
static SCIP_Bool constructorArmed;
static int constructorAllocations;
static int allocationFailures;
static int incompleteFreeAttempts;
static int expressionCalls;
static int successfulFrees;
static SCIP_SOL* incompleteWitness;
static SCIP_SOL** registryAllocation;

void* __real_BMSallocBlockMemory_call(BMS_BLKMEM*, size_t, const char*, int);
void* __wrap_BMSallocBlockMemory_call(BMS_BLKMEM*, size_t, const char*, int);
void* __real_BMSreallocMemoryArray_call(void*, size_t, size_t, const char*, int);
void* __wrap_BMSreallocMemoryArray_call(void*, size_t, size_t, const char*, int);

void* __wrap_BMSallocBlockMemory_call(BMS_BLKMEM* mem, size_t size, const char* file, int line)
{
   if( constructorArmed )
   {
      ++constructorAllocations;
      /* Native SCIPsolCreate allocated its struct on call one; the next
       * two allocations are the real and Boolean array structures. */
      if( (failureBoundary == 3 && constructorAllocations == 2)
         || (failureBoundary == 4 && constructorAllocations == 3) )
      {
         ++allocationFailures;
         return NULL;
      }
   }
   return __real_BMSallocBlockMemory_call(mem,size,file,line);
}

void* __wrap_BMSreallocMemoryArray_call(void* ptr, size_t num, size_t size, const char* file, int line)
{
   if( constructorArmed && failureBoundary == 5 && ptr == registryAllocation
      && strstr(file,"primal.c") != NULL )
   {
      ++allocationFailures;
      return NULL;
   }
   return __real_BMSreallocMemoryArray_call(ptr,num,size,file,line);
}
#endif

static SCIP_RETCODE createdWitness(SCIP* scip, SCIP_SOL** sol, SCIP_HEUR* heur)
{
   SCIP_RETCODE code;
#ifdef CONCAVECARDINALITY_NATIVE_FAILURES
   constructorArmed = failureBoundary >= 3 && failureBoundary <= 5;
   constructorAllocations = 0;
   registryAllocation = scip->primal->existingsols;
#endif
   code = SCIPcreateSol(scip,sol,heur);
#ifdef CONCAVECARDINALITY_NATIVE_FAILURES
   constructorArmed = FALSE;
   if( code != SCIP_OKAY && failureBoundary >= 3 && failureBoundary <= 5 )
      incompleteWitness = *sol;
#endif
   if( code == SCIP_OKAY ) ++liveWitnesses;
   return code;
}
static SCIP_RETCODE freedWitness(SCIP* scip, SCIP_SOL** sol)
{
   SCIP_RETCODE code;
#ifdef CONCAVECARDINALITY_NATIVE_FAILURES
   /* A parent negative witness stops here, before the native destructor
    * would inspect uninitialized fields or dereference registry index -1. */
   if( *sol == incompleteWitness && incompleteWitness != NULL )
   {
      ++incompleteFreeAttempts;
      return SCIP_INVALIDDATA;
   }
#endif
   code = SCIPfreeSol(scip,sol);
   if( code == SCIP_OKAY )
   {
      --liveWitnesses;
#ifdef CONCAVECARDINALITY_NATIVE_FAILURES
      ++successfulFrees;
#endif
   }
   return code;
}
static SCIP_RETCODE mappedCons(SCIP* scip, SCIP_CONS* cons, SCIP_CONS** mapped)
{
   if( failureBoundary == 1 ) return SCIP_NOMEMORY;
   return SCIPgetTransformedCons(scip,cons,mapped);
}
static SCIP_RETCODE evaluatedExpr(SCIP* scip, SCIP_EXPR* expr, SCIP_SOL* sol, SCIP_Longint tag)
{
#ifdef CONCAVECARDINALITY_NATIVE_FAILURES
   ++expressionCalls;
#endif
   if( failureBoundary == 2 ) return SCIP_NOMEMORY;
   return SCIPevalExpr(scip,expr,sol,tag);
}
#define SCIPcreateSol createdWitness
#define SCIPfreeSol freedWitness
#define SCIPgetTransformedCons mappedCons
#undef SCIPevalExpr
#define SCIPevalExpr evaluatedExpr
#include "scip/presol_concavecardinality.c"
#undef SCIPcreateSol
#undef SCIPfreeSol
#undef SCIPevalExpr
#undef SCIPgetTransformedCons
#include "include/scip_test.h"

static SCIP* testscip;
static SCIP_VARTYPE coordinate_type;

static void setup(void)
{
   coordinate_type = SCIP_VARTYPE_BINARY;
   failureBoundary = 0;
   liveWitnesses = 0;
#ifdef CONCAVECARDINALITY_NATIVE_FAILURES
   constructorArmed = FALSE;
   allocationFailures = 0;
   incompleteFreeAttempts = 0;
   expressionCalls = 0;
   successfulFrees = 0;
   incompleteWitness = NULL;
#endif
   SCIP_CALL( SCIPcreate(&testscip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(testscip) );
   if( SCIPfindPresol(testscip,"concavecardinality") == NULL )
      SCIP_CALL( SCIPincludePresolConcavecardinality(testscip) );
   SCIP_CALL( SCIPcreateProbBasic(testscip,"concave-cardinality-test") );
   SCIP_CALL( SCIPsetIntParam(testscip,"display/verblevel",0) );
   SCIP_CALL( SCIPsetIntParam(testscip,"lp/threads",1) );
   SCIP_CALL( SCIPsetIntParam(testscip,"parallel/maxnthreads",1) );
}

static void teardown(void)
{
   SCIP_CALL( SCIPfree(&testscip) );
   cr_assert_eq(BMSgetMemoryUsed(),0);
}

TestSuite(concavecardinality,.init=setup,.fini=teardown);

static void addCardinality(int n, SCIP_Real lower, SCIP_Real upper)
{
   SCIP_CONS* cons;
   SCIP_Real coefficients[CC_MAXN];
   int i;
   for( i = 0; i < n; ++i ) coefficients[i] = 1.0;
   SCIP_CALL( SCIPcreateConsBasicLinear(testscip,&cons,"count",n,SCIPgetOrigVars(testscip),coefficients,lower,upper) );
   SCIP_CALL( SCIPaddCons(testscip,cons) );
   SCIP_CALL( SCIPreleaseCons(testscip,&cons) );
}

/* Input a/t describe the canonically minimized F=7+a'x-(t'x)^2.
 * The max spelling maximizes -F via a hypograph with the same free carrier. */
static void createModel(int n, const int64_t* a, const int64_t* t,
   SCIP_Real lower, SCIP_Real upper, int sign, SCIP_Bool factored)
{
   SCIP_VAR* variables[CC_MAXN];
   SCIP_VAR* carrier;
   SCIP_EXPR* terms[CC_MAXN * (CC_MAXN+1)/2 + CC_MAXN + 2];
   SCIP_Real coefficients[CC_MAXN * (CC_MAXN+1)/2 + CC_MAXN + 2];
   SCIP_EXPR* expression;
   SCIP_CONS* cons;
   int size = 0;
   int i;
   int j;
   for( i = 0; i < n; ++i )
   {
      char name[32];
      (void)SCIPsnprintf(name,sizeof(name),"x%d",i);
      SCIP_CALL( SCIPcreateVarBasic(testscip,&variables[i],name,
         coordinate_type == SCIP_VARTYPE_INTEGER ? -1.0 : 0.0,
         coordinate_type == SCIP_VARTYPE_INTEGER ? 2.0 : 1.0,0.0,coordinate_type) );
      SCIP_CALL( SCIPaddVar(testscip,variables[i]) );
      if( coordinate_type == SCIP_VARTYPE_INTEGER )
      {
         SCIP_CALL( SCIPchgVarLb(testscip,variables[i],0.0) );
         SCIP_CALL( SCIPchgVarUb(testscip,variables[i],1.0) );
      }
   }
   SCIP_CALL( SCIPcreateVarBasic(testscip,&carrier,"carrier",-SCIPinfinity(testscip),SCIPinfinity(testscip),1.0,SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(testscip,carrier) );
   if( sign < 0 ) SCIP_CALL( SCIPsetObjsense(testscip,SCIP_OBJSENSE_MAXIMIZE) );
   addCardinality(n,lower,upper);
   for( i = 0; i < n; ++i )
   {
      SCIP_CALL( SCIPcreateExprVar(testscip,&terms[size],variables[i],NULL,NULL) );
      coefficients[size++] = (SCIP_Real)(sign * a[i]);
   }
   if( factored )
   {
      SCIP_EXPR* children[CC_MAXN];
      SCIP_Real weights[CC_MAXN];
      SCIP_EXPR* sum;
      for( i = 0; i < n; ++i )
      {
         SCIP_CALL( SCIPcreateExprVar(testscip,&children[i],variables[i],NULL,NULL) );
         weights[i] = (SCIP_Real)t[i];
      }
      SCIP_CALL( SCIPcreateExprSum(testscip,&sum,n,children,weights,0.0,NULL,NULL) );
      SCIP_CALL( SCIPcreateExprPow(testscip,&terms[size],sum,2.0,NULL,NULL) );
      coefficients[size++] = (SCIP_Real)-sign;
      SCIP_CALL( SCIPreleaseExpr(testscip,&sum) );
      for( i = 0; i < n; ++i ) SCIP_CALL( SCIPreleaseExpr(testscip,&children[i]) );
   }
   else
      for( i = 0; i < n; ++i )
         for( j = i; j < n; ++j )
         {
            SCIP_EXPR* children[2];
            SCIP_CALL( SCIPcreateExprVar(testscip,&children[0],variables[i],NULL,NULL) );
            SCIP_CALL( SCIPcreateExprVar(testscip,&children[1],variables[j],NULL,NULL) );
            SCIP_CALL( SCIPcreateExprProduct(testscip,&terms[size],2,children,1.0,NULL,NULL) );
            coefficients[size++] = (SCIP_Real)(-sign * (i == j ? 1 : 2) * t[i] * t[j]);
            SCIP_CALL( SCIPreleaseExpr(testscip,&children[0]) );
            SCIP_CALL( SCIPreleaseExpr(testscip,&children[1]) );
         }
   SCIP_CALL( SCIPcreateExprVar(testscip,&terms[size],carrier,NULL,NULL) );
   coefficients[size++] = -1.0;
   SCIP_CALL( SCIPcreateExprSum(testscip,&expression,size,terms,coefficients,(SCIP_Real)(7*sign),NULL,NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(testscip,&cons,"objective",expression,
      sign > 0 ? -SCIPinfinity(testscip) : 0.0,sign > 0 ? 0.0 : SCIPinfinity(testscip)) );
   SCIP_CALL( SCIPaddCons(testscip,cons) );
   SCIP_CALL( SCIPreleaseCons(testscip,&cons) );
   SCIP_CALL( SCIPreleaseExpr(testscip,&expression) );
   for( i = 0; i < size; ++i ) SCIP_CALL( SCIPreleaseExpr(testscip,&terms[i]) );
   for( i = 0; i < n; ++i ) SCIP_CALL( SCIPreleaseVar(testscip,&variables[i]) );
   SCIP_CALL( SCIPreleaseVar(testscip,&carrier) );
}

static CC_WIDE exhaustive(const CC_PLAN* plan)
{
   CC_WIDE best = 0;
   SCIP_Bool have = FALSE;
   unsigned int mask;
   for( mask = 0; mask < (1U << plan->n); ++mask )
   {
      int count = 0;
      CC_WIDE value = plan->polynomial.constant;
      int i;
      int j;
      for( i = 0; i < plan->n; ++i )
         if( mask & (1U << i) )
         {
            ++count;
            value += plan->polynomial.linear[i] + plan->polynomial.quadratic[i][i];
            for( j = i+1; j < plan->n; ++j )
               if( mask & (1U << j) ) value += plan->polynomial.quadratic[i][j];
         }
      if( count >= plan->lower && count <= plan->upper && (!have || value < best) )
      {
         best = value;
         have = TRUE;
      }
   }
   cr_assert(have);
   return best * plan->denominator;
}

static CC_PLAN* planOfModel(SCIP_Bool* valid)
{
   CC_PLAN* plan;
   SCIP_CALL( SCIPallocClearBufferArray(testscip,&plan,1) );
   plan->scip = testscip;
   plan->started = SCIPgetSolvingTime(testscip);
   *valid = TRUE;
   SCIP_CALL( recognize(plan,valid) );
   return plan;
}

Test(concavecardinality, random_kernel_matches_every_binary_point)
{
   unsigned int state = 2691U;
   int trial;
   for( trial = 0; trial < 160; ++trial )
   {
      CC_PLAN* plan;
      int64_t t[CC_MAXN];
      int i;
      int j;
      SCIP_CALL( SCIPallocClearBufferArray(testscip,&plan,1) );
      plan->scip = testscip;
      plan->n = 1 + trial % 10;
      plan->lower = trial % (plan->n+1);
      plan->upper = plan->lower + (trial / 3) % (plan->n-plan->lower+1);
      plan->denominator = 1;
      plan->polynomial.constant = 7;
      for( i = 0; i < plan->n; ++i )
      {
         state = state * 1664525U + 1013904223U;
         t[i] = (int64_t)(state % 11U) - 5;
         state = state * 1664525U + 1013904223U;
         plan->polynomial.linear[i] = (int64_t)(state % 21U) - 10;
         plan->u[i] = t[i];
      }
      for( i = 0; i < plan->n; ++i )
         for( j = i; j < plan->n; ++j )
            plan->polynomial.quadratic[i][j] = -(i == j ? 1 : 2) * t[i] * t[j];
      cr_assert(sweep(plan),"trial %d",trial);
      cr_assert(plan->optimum == exhaustive(plan),"trial %d",trial);
      cr_assert(optimize(plan),"combined chord/sweep trial %d",trial);
      cr_assert(plan->optimum == exhaustive(plan),"combined chord/sweep trial %d",trial);
      SCIPfreeBufferArray(testscip,&plan);
   }
}

Test(concavecardinality, simultaneous_blocks_identical_lines_and_signed_slopes)
{
   const int64_t a[] = {0,0,0,5,5,0,11};
   const int64_t t[] = {-3,0,3,-2,2,0,0};
   CC_PLAN* plan;
   SCIP_Bool valid;
   createModel(7,a,t,2.0,4.0,1,TRUE);
   plan = planOfModel(&valid);
   cr_assert(valid);
   cr_assert(sweep(plan));
   cr_assert(plan->optimum == exhaustive(plan));
   SCIPfreeBufferArray(testscip,&plan);
}

Test(concavecardinality, factored_and_expanded_source_min_max)
{
   const int64_t a[] = {-3,8,2,11,0};
   const int64_t t[] = {-2,0,3,1,-1};
   int sign;
   for( sign = -1; sign <= 1; sign += 2 )
   {
      SCIP_Bool valid;
      CC_PLAN* plan;
      createModel(5,a,t,1.2,4.8,sign,sign > 0);
      plan = planOfModel(&valid);
      cr_assert(valid);
      cr_assert_eq(plan->lower,2);
      cr_assert_eq(plan->upper,4);
      cr_assert(sweep(plan));
      cr_assert(plan->optimum == exhaustive(plan));
      SCIPfreeBufferArray(testscip,&plan);
      SCIP_CALL( SCIPfreeProb(testscip) );
      SCIP_CALL( SCIPcreateProbBasic(testscip,"next") );
   }
}

Test(concavecardinality, actual_presolve_fixes_only_binary_coordinates)
{
   const int64_t a[] = {-3,8,2,11,0};
   const int64_t t[] = {-2,0,3,1,-1};
   SCIP_PRESOL* presolver;
   createModel(5,a,t,2.0,2.0,1,TRUE);
   SCIP_CALL( SCIPsetBoolParam(testscip,"presolving/concavecardinality/enabled",TRUE) );
   SCIP_CALL( SCIPsolve(testscip) );
   presolver = SCIPfindPresol(testscip,"concavecardinality");
   cr_assert_eq(SCIPpresolGetNFixedVars(presolver),5);
   cr_assert_eq(SCIPgetStatus(testscip),SCIP_STATUS_OPTIMAL);
   cr_assert(fabs(SCIPgetPrimalbound(testscip) - (-5.0)) < 1e-6);
}

Test(concavecardinality, actual_maximum_and_offset)
{
   const int64_t a[] = {-3,8,2,11,0};
   const int64_t t[] = {-2,0,3,1,-1};
   createModel(5,a,t,2.0,2.0,-1,FALSE);
   SCIP_CALL( SCIPaddOrigObjoffset(testscip,13.0) );
   SCIP_CALL( SCIPsetBoolParam(testscip,"presolving/concavecardinality/enabled",TRUE) );
   SCIP_CALL( SCIPsolve(testscip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(testscip,"concavecardinality")),5);
   cr_assert_eq(SCIPgetStatus(testscip),SCIP_STATUS_OPTIMAL);
   cr_assert(fabs(SCIPgetPrimalbound(testscip) - 18.0) < 1e-6);
}

Test(concavecardinality, native_nl_style_integer_domains_and_external_linear_objective)
{
   const int64_t zero[] = {0,0,0,0};
   const int64_t a[] = {3,-2,5,1};
   const int64_t t[] = {1,-2,3,0};
   int i;
   coordinate_type = SCIP_VARTYPE_INTEGER;
   createModel(4,zero,t,2.0,2.0,1,TRUE);
   for( i = 0; i < 4; ++i )
   {
      cr_assert_eq(SCIPvarGetType(SCIPgetOrigVars(testscip)[i]),SCIP_VARTYPE_INTEGER);
      SCIP_CALL( SCIPchgVarObj(testscip,SCIPgetOrigVars(testscip)[i],(SCIP_Real)a[i]) );
   }
   SCIP_CALL( SCIPsetBoolParam(testscip,"presolving/concavecardinality/enabled",TRUE) );
   SCIP_CALL( SCIPsolve(testscip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(testscip,"concavecardinality")),4);
   cr_assert_eq(SCIPgetStatus(testscip),SCIP_STATUS_OPTIMAL);
   cr_assert(fabs(SCIPgetPrimalbound(testscip) - (-1.0)) < 1e-6);
}

Test(concavecardinality, empty_selection_and_intersected_count_rows)
{
   const int64_t a[] = {10,20,30};
   const int64_t t[] = {1,1,1};
   CC_PLAN* plan;
   SCIP_Bool valid;
   createModel(3,a,t,0.0,3.0,1,TRUE);
   addCardinality(3,0.0,0.0);
   plan = planOfModel(&valid);
   cr_assert(valid);
   cr_assert(sweep(plan));
   cr_assert(plan->optimum == (CC_WIDE)7 * plan->denominator);
   cr_assert_eq(plan->point[0]+plan->point[1]+plan->point[2],0);
   SCIPfreeBufferArray(testscip,&plan);
}

Test(concavecardinality, rejects_fractional_coefficients)
{
   const int64_t a[] = {1,2,3};
   const int64_t t[] = {1,2,3};
   CC_PLAN* plan;
   SCIP_Bool valid;
   SCIP_EXPR* expression;
   createModel(3,a,t,1.0,2.0,1,FALSE);
   expression = SCIPgetExprNonlinear(SCIPgetOrigConss(testscip)[1]);
   SCIP_CALL( SCIPappendExprSumExpr(testscip,expression,SCIPexprGetChildren(expression)[3],0.5) );
   plan = planOfModel(&valid);
   cr_assert_not(valid);
   SCIPfreeBufferArray(testscip,&plan);
}

Test(concavecardinality, refuses_domain_restricted_zero_operand)
{
   const int64_t a[] = {1,2,3};
   const int64_t t[] = {1,2,3};
   SCIP_EXPR* variable;
   SCIP_EXPR* logarithm;
   SCIP_EXPR* expression;
   CC_PLAN* plan;
   SCIP_Bool valid;
   createModel(3,a,t,1.0,2.0,1,TRUE);
   SCIP_CALL( SCIPcreateExprVar(testscip,&variable,SCIPgetOrigVars(testscip)[0],NULL,NULL) );
   SCIP_CALL( SCIPcreateExprLog(testscip,&logarithm,variable,NULL,NULL) );
   expression = SCIPgetExprNonlinear(SCIPgetOrigConss(testscip)[1]);
   SCIP_CALL( SCIPappendExprSumExpr(testscip,expression,logarithm,0.0) );
   plan = planOfModel(&valid);
   cr_assert_not(valid);
   SCIPfreeBufferArray(testscip,&plan);
   SCIP_CALL( SCIPreleaseExpr(testscip,&logarithm) );
   SCIP_CALL( SCIPreleaseExpr(testscip,&variable) );
}

static int mutation;
static SCIP_Bool changed;

static SCIP_DECL_PRESOLEXEC(mutateEarlier)
{
   SCIP_VAR* x;
   SCIP_VAR* y;
   *result = SCIP_DIDNOTFIND;
   if( changed ) return SCIP_OKAY;
   changed = TRUE;
   SCIP_CALL( SCIPgetTransformedVar(scip,SCIPgetOrigVars(scip)[0],&x) );
   SCIP_CALL( SCIPgetTransformedVar(scip,SCIPgetOrigVars(scip)[1],&y) );
   if( mutation == 1 )
   {
      SCIP_CONS* row;
      SCIP_CALL( SCIPgetTransformedCons(scip,SCIPgetOrigConss(scip)[0],&row) );
      SCIP_CALL( SCIPchgLhsLinear(scip,row,0.0) );
   }
   else if( mutation == 2 ) SCIP_CALL( SCIPchgVarObj(scip,x,100.0) );
   else if( mutation == 3 )
   {
      SCIP_VAR* pair[2];
      SCIP_Bool values[2] = {TRUE,TRUE};
      SCIP_Bool infeasible;
      int nchanges;
      pair[0] = x;
      pair[1] = y;
      SCIP_CALL( SCIPaddClique(scip,pair,values,2,FALSE,&infeasible,&nchanges) );
      cr_assert_not(infeasible);
   }
   else if( mutation == 4 )
   {
      SCIP_Bool infeasible;
      int nchanges;
      SCIP_CALL( SCIPaddVarVlb(scip,x,y,1.0,0.0,&infeasible,&nchanges) );
      cr_assert_not(infeasible);
   }
   else
   {
      SCIP_Bool infeasible;
      SCIP_Bool fixed;
      SCIP_CALL( SCIPfixVar(scip,x,0.0,&infeasible,&fixed) );
      cr_assert_not(infeasible);
   }
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

static void solveWithMutation(int kind)
{
   const int64_t a[] = {-3,8,2,11,0};
   const int64_t t[] = {-2,0,3,1,-1};
   SCIP_PRESOL* earlier;
   mutation = kind;
   changed = FALSE;
   createModel(5,a,t,2.0,2.0,1,TRUE);
   SCIP_CALL( SCIPincludePresolBasic(testscip,&earlier,"earlier","legal mutation",110000000,1,
      SCIP_PRESOLTIMING_FAST,mutateEarlier,NULL) );
   SCIP_CALL( SCIPsetBoolParam(testscip,"presolving/concavecardinality/enabled",TRUE) );
   SCIP_CALL( SCIPpresolve(testscip) );
   cr_assert(changed);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(testscip,"concavecardinality")),0);
}

Test(concavecardinality, refuses_weakened_live_cardinality) { solveWithMutation(1); }
Test(concavecardinality, refuses_changed_live_objective) { solveWithMutation(2); }
Test(concavecardinality, refuses_hidden_clique) { solveWithMutation(3); }
Test(concavecardinality, refuses_hidden_variable_bound) { solveWithMutation(4); }
Test(concavecardinality, refuses_inactive_coordinate) { solveWithMutation(5); }


static SCIP_DECL_PRICERREDCOST(noPricing)
{
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

Test(concavecardinality, refuses_active_pricing)
{
   const int64_t a[] = {1,2,3};
   const int64_t t[] = {1,2,3};
   SCIP_PRICER* pricer;
   createModel(3,a,t,1.0,2.0,1,TRUE);
   SCIP_CALL( SCIPincludePricerBasic(testscip,&pricer,"foreign","empty active pricing",0,FALSE,noPricing,NULL,NULL) );
   SCIP_CALL( SCIPactivatePricer(testscip,pricer) );
   SCIP_CALL( SCIPsetBoolParam(testscip,"presolving/concavecardinality/enabled",TRUE) );
   SCIP_CALL( SCIPpresolve(testscip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(testscip,"concavecardinality")),0);
}

Test(concavecardinality, requires_strong_dual_permission)
{
   const int64_t a[] = {1,2,3};
   const int64_t t[] = {1,2,3};
   createModel(3,a,t,1.0,2.0,1,TRUE);
   SCIP_CALL( SCIPsetBoolParam(testscip,"misc/allowstrongdualreds",FALSE) );
   SCIP_CALL( SCIPsetBoolParam(testscip,"presolving/concavecardinality/enabled",TRUE) );
   SCIP_CALL( SCIPpresolve(testscip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(testscip,"concavecardinality")),0);
}

Test(concavecardinality, refuses_active_counting_even_with_strong_dual_permission)
{
   const int64_t a[] = {1,2,3};
   const int64_t t[] = {1,2,3};
   createModel(3,a,t,1.0,2.0,1,TRUE);
   SCIP_CALL( SCIPsetBoolParam(testscip,"constraints/countsols/active",TRUE) );
   SCIP_CALL( SCIPsetBoolParam(testscip,"misc/allowstrongdualreds",TRUE) );
   SCIP_CALL( SCIPsetBoolParam(testscip,"presolving/concavecardinality/enabled",TRUE) );
   SCIP_CALL( SCIPpresolve(testscip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(testscip,"concavecardinality")),0);
}

Test(concavecardinality, rejects_nonrank_quadratic)
{
   const int64_t a[] = {1,2,3};
   const int64_t t[] = {1,2,3};
   CC_PLAN* plan;
   SCIP_Bool valid;
   SCIP_EXPR* expression;
   createModel(3,a,t,1.0,2.0,1,FALSE);
   expression = SCIPgetExprNonlinear(SCIPgetOrigConss(testscip)[1]);
   SCIP_CALL( SCIPappendExprSumExpr(testscip,expression,SCIPexprGetChildren(expression)[3],1.0) );
   plan = planOfModel(&valid);
   cr_assert_not(valid);
   SCIPfreeBufferArray(testscip,&plan);
}

Test(concavecardinality, coefficient_boundary_and_full_selection_70)
{
   int64_t a[70];
   int64_t t[70];
   CC_PLAN* plan;
   SCIP_Bool valid;
   CC_WIDE expected = 7;
   CC_WIDE sum = 0;
   int i;
   for( i = 0; i < 70; ++i )
   {
      a[i] = i % 2 == 0 ? CC_LIMIT : -CC_LIMIT;
      t[i] = INT64_C(524288) + i;
      expected += a[i];
      sum += t[i];
   }
   createModel(70,a,t,70.0,70.0,1,TRUE);
   plan = planOfModel(&valid);
   cr_assert(valid);
   cr_assert(sweep(plan));
   cr_assert(plan->optimum == (expected - sum*sum)*plan->denominator);
   for( i = 0; i < 70; ++i ) cr_assert_eq(plan->point[i],1);
   SCIPfreeBufferArray(testscip,&plan);
}

Test(concavecardinality, default_off_and_work_budget)
{
   const int64_t a[] = {1,2,3};
   const int64_t t[] = {1,2,3};
   CC_PLAN* plan;
   SCIP_Bool valid;
   SCIP_Bool enabled;
   createModel(3,a,t,1.0,2.0,1,TRUE);
   SCIP_CALL( SCIPgetBoolParam(testscip,"presolving/concavecardinality/enabled",&enabled) );
   cr_assert_not(enabled);
   plan = planOfModel(&valid);
   cr_assert(valid);
   plan->work = CC_MAXWORK;
   cr_assert_not(sweep(plan));
   SCIPfreeBufferArray(testscip,&plan);
   SCIP_CALL( SCIPpresolve(testscip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(testscip,"concavecardinality")),0);
}

static SCIP_DECL_CONSCHECK(hiddenCheck)
{
   *result = SCIPgetSolVal(scip,sol,SCIPgetOrigVars(scip)[0]) > 0.5 ? SCIP_INFEASIBLE : SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSENFOLP(hiddenEnfolp)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSENFOPS(hiddenEnfops)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static SCIP_DECL_CONSLOCK(hiddenLocks)
{
   return SCIP_OKAY;
}

Test(concavecardinality, refuses_hidden_owner_without_constraint_objects)
{
   const int64_t a[] = {-3,8,2,11,0};
   const int64_t t[] = {-2,0,3,1,-1};
   SCIP_CONSHDLR* owner;
   SCIP_SOL* solution;
   SCIP_Bool feasible;
   int i;
   createModel(5,a,t,2.0,2.0,1,TRUE);
   SCIP_CALL( SCIPincludeConshdlrBasic(testscip,&owner,"foreign-owner","requires x0=0 without explicit rows",
      300000000,300000000,-1,FALSE,hiddenEnfolp,hiddenEnfops,hiddenCheck,hiddenLocks,NULL) );
   cr_assert_not(knownOwners(testscip));
   SCIP_CALL( SCIPtransformProb(testscip) );
   SCIP_CALL( SCIPcreateSol(testscip,&solution,NULL) );
   for( i = 0; i < 5; ++i ) SCIP_CALL( SCIPsetSolVal(testscip,solution,SCIPgetOrigVars(testscip)[i],i==0 || i==4) );
   SCIP_CALL( SCIPsetSolVal(testscip,solution,SCIPgetOrigVars(testscip)[5],100.0) );
   SCIP_CALL( SCIPcheckSol(testscip,solution,FALSE,TRUE,TRUE,TRUE,TRUE,&feasible) );
   cr_assert_not(feasible);
   SCIP_CALL( SCIPsetSolVal(testscip,solution,SCIPgetOrigVars(testscip)[0],0.0) );
   SCIP_CALL( SCIPsetSolVal(testscip,solution,SCIPgetOrigVars(testscip)[2],1.0) );
   SCIP_CALL( SCIPcheckSol(testscip,solution,FALSE,TRUE,TRUE,TRUE,TRUE,&feasible) );
   cr_assert(feasible);
   SCIP_CALL( SCIPfreeSol(testscip,&solution) );
   SCIP_CALL( SCIPsetBoolParam(testscip,"presolving/concavecardinality/enabled",TRUE) );
   SCIP_CALL( SCIPpresolve(testscip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(testscip,"concavecardinality")),0);
}

Test(concavecardinality, chord_endpoint_certificate_and_interior_fallback)
{
   const int64_t t[] = {-2,0,2};
   const int64_t a[] = {0,0,0};
   const int64_t interior[] = {100,0,100};
   CC_PLAN* plan;
   SCIP_Bool valid;
   SCIP_Bool certified;
   createModel(3,a,t,1.0,1.0,1,TRUE);
   plan = planOfModel(&valid);
   cr_assert(valid);
   cr_assert(chord(plan,&certified));
   cr_assert(certified);
   cr_assert(plan->optimum == exhaustive(plan));
   SCIPfreeBufferArray(testscip,&plan);
   SCIP_CALL( SCIPfreeProb(testscip) );
   SCIP_CALL( SCIPcreateProbBasic(testscip,"interior") );
   createModel(3,interior,t,1.0,1.0,1,TRUE);
   plan = planOfModel(&valid);
   cr_assert(valid);
   cr_assert(chord(plan,&certified));
   cr_assert_not(certified);
   cr_assert(optimize(plan));
   cr_assert_not(plan->usedchord);
   cr_assert(plan->optimum == (CC_WIDE)7 * plan->denominator);
   cr_assert(plan->optimum == exhaustive(plan));
   SCIPfreeBufferArray(testscip,&plan);
}

Test(concavecardinality, uniformly_negative_unit_row_normalizes_count_interval)
{
   const int64_t a[] = {1,2,3};
   const int64_t t[] = {1,2,3};
   SCIP_CONS* row;
   CC_PLAN* plan;
   SCIP_Bool valid;
   int i;
   createModel(3,a,t,1.0,2.0,1,TRUE);
   row = SCIPgetOrigConss(testscip)[0];
   for( i = 0; i < 3; ++i )
      SCIP_CALL( SCIPchgCoefLinear(testscip,row,SCIPgetOrigVars(testscip)[i],-1.0) );
   SCIP_CALL( SCIPchgLhsLinear(testscip,row,-2.0) );
   SCIP_CALL( SCIPchgRhsLinear(testscip,row,-1.0) );
   plan = planOfModel(&valid);
   cr_assert(valid);
   cr_assert_eq(plan->lower,1);
   cr_assert_eq(plan->upper,2);
   cr_assert(optimize(plan));
   cr_assert(plan->optimum == exhaustive(plan));
   SCIPfreeBufferArray(testscip,&plan);
   SCIP_CALL( SCIPsetBoolParam(testscip,"presolving/concavecardinality/enabled",TRUE) );
   SCIP_CALL( SCIPpresolve(testscip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(testscip,"concavecardinality")),3);
}

Test(concavecardinality, refuses_partial_extra_source_row)
{
   const int64_t a[] = {1,2,3};
   const int64_t t[] = {1,2,3};
   SCIP_VAR* variable;
   SCIP_Real coefficient = 1.0;
   SCIP_CONS* extra;
   CC_PLAN* plan;
   SCIP_Bool valid;
   createModel(3,a,t,1.0,2.0,1,TRUE);
   variable = SCIPgetOrigVars(testscip)[2];
   SCIP_CALL( SCIPcreateConsBasicLinear(testscip,&extra,"hidden-from-count",1,&variable,&coefficient,0.0,0.0) );
   SCIP_CALL( SCIPaddCons(testscip,extra) );
   SCIP_CALL( SCIPreleaseCons(testscip,&extra) );
   plan = planOfModel(&valid);
   cr_assert_not(valid);
   SCIPfreeBufferArray(testscip,&plan);
   SCIP_CALL( SCIPsetBoolParam(testscip,"presolving/concavecardinality/enabled",TRUE) );
   SCIP_CALL( SCIPpresolve(testscip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(testscip,"concavecardinality")),0);
}

Test(concavecardinality, shared_dag_under_zero_is_bounded_and_declined)
{
   const int64_t a[] = {1,2,3};
   const int64_t t[] = {1,2,3};
   SCIP_EXPR* previous;
   SCIP_EXPR* expression;
   CC_PLAN* plan;
   SCIP_Bool valid;
   int i;
   createModel(3,a,t,1.0,2.0,1,TRUE);
   SCIP_CALL( SCIPcreateExprVar(testscip,&previous,SCIPgetOrigVars(testscip)[0],NULL,NULL) );
   for( i = 0; i < 35; ++i )
   {
      SCIP_EXPR* children[2];
      SCIP_EXPR* next;
      children[0] = children[1] = previous;
      SCIP_CALL( SCIPcreateExprSum(testscip,&next,2,children,NULL,0.0,NULL,NULL) );
      SCIP_CALL( SCIPreleaseExpr(testscip,&previous) );
      previous = next;
   }
   expression = SCIPgetExprNonlinear(SCIPgetOrigConss(testscip)[1]);
   SCIP_CALL( SCIPappendExprSumExpr(testscip,expression,previous,0.0) );
   plan = planOfModel(&valid);
   cr_assert_not(valid);
   cr_assert_leq(plan->work,CC_MAXWORK+1);
   SCIPfreeBufferArray(testscip,&plan);
   SCIP_CALL( SCIPreleaseExpr(testscip,&previous) );
}


/* An earlier native callback invokes the included feature at a legal stage,
 * observes the injected error, and stops before ordinary presolve can mask it. */
static SCIP_DECL_PRESOLEXEC(checkFailedFeature)
{
   size_t before = BMSgetNUsedBufferMemory(SCIPbuffer(scip));
   SCIP_RESULT featureResult;
   int fixedbefore = *nfixedvars;
   SCIP_RETCODE code = presolExecConcavecardinality(scip,SCIPfindPresol(scip,PRESOL_NAME),
      nrounds,presoltiming,nnewfixedvars,nnewaggrvars,nnewchgvartypes,nnewchgbds,nnewholes,
      nnewdelconss,nnewaddconss,nnewupgdconss,nnewchgcoefs,nnewchgsides,
      nfixedvars,naggrvars,nchgvartypes,nchgbds,naddholes,ndelconss,naddconss,
      nupgdconss,nchgcoefs,nchgsides,&featureResult);
   cr_assert_eq(code,SCIP_NOMEMORY);
   cr_assert_eq(liveWitnesses,0);
   cr_assert_eq(BMSgetNUsedBufferMemory(SCIPbuffer(scip)),before);
   cr_assert_eq(*nfixedvars,fixedbefore);
   changed = TRUE;
   failureBoundary = 0;
   SCIP_CALL( SCIPinterruptSolve(scip) );
   *result = SCIP_DIDNOTFIND;
   return SCIP_OKAY;
}

static void solveWithFailedFeature(int boundary)
{
   const int64_t a[] = {-3,8,2,11,0};
   const int64_t t[] = {-2,0,3,1,-1};
   SCIP_PRESOL* earlier;
   createModel(5,a,t,2.0,2.0,1,TRUE);
   changed = FALSE;
   failureBoundary = boundary;
   SCIP_CALL( SCIPincludePresolBasic(testscip,&earlier,"failure-probe","native API error",110000000,1,
      SCIP_PRESOLTIMING_FAST,checkFailedFeature,NULL) );
   SCIP_CALL( SCIPsetBoolParam(testscip,"presolving/concavecardinality/enabled",TRUE) );
   SCIP_CALL( SCIPpresolve(testscip) );
   cr_assert(changed);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(testscip,PRESOL_NAME)),0);
}

Test(concavecardinality, mapped_row_error_releases_both_plans) { solveWithFailedFeature(1); }
Test(concavecardinality, expression_error_releases_witness_and_plan) { solveWithFailedFeature(2); }

Test(concavecardinality, duplicate_registration_has_no_unowned_data)
{
   SCIP_Longint before = SCIPgetMemUsed(testscip);
   cr_assert_eq(SCIPincludePresolConcavecardinality(testscip),SCIP_INVALIDDATA);
   cr_assert_eq(SCIPgetMemUsed(testscip),before);
}

Test(concavecardinality, original_copy_keeps_option_and_rechecks_its_own_model)
{
   const int64_t a[] = {-3,8,2,11,0};
   const int64_t t[] = {-2,0,3,1,-1};
   SCIP* copy;
   SCIP_Bool valid;
   SCIP_Bool enabled;
   createModel(5,a,t,2.0,2.0,1,TRUE);
   SCIP_CALL( SCIPaddOrigObjoffset(testscip,13.0) );
   SCIP_CALL( SCIPsetBoolParam(testscip,"presolving/concavecardinality/enabled",TRUE) );
   SCIP_CALL( SCIPcreate(&copy) );
   SCIP_CALL( SCIPcopyOrig(testscip,copy,NULL,NULL,"copy",FALSE,FALSE,FALSE,&valid) );
   cr_assert(valid);
   SCIP_CALL( SCIPgetBoolParam(copy,"presolving/concavecardinality/enabled",&enabled) );
   cr_assert(enabled);
   SCIP_CALL( SCIPsolve(copy) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(copy,PRESOL_NAME)),5);
   cr_assert_eq(SCIPgetStatus(copy),SCIP_STATUS_OPTIMAL);
   cr_assert_float_eq(SCIPgetPrimalbound(copy),8.0,1e-6);
   SCIP_CALL( SCIPfree(&copy) );
   cr_assert_eq(SCIPgetStage(testscip),SCIP_STAGE_PROBLEM);
}

Test(concavecardinality, depth_limit_refuses_even_zero_scaled_source)
{
   const int64_t a[] = {1,2,3};
   const int64_t t[] = {1,2,3};
   SCIP_EXPR* previous;
   CC_PLAN* plan;
   SCIP_Bool valid;
   int i;
   createModel(3,a,t,1.0,2.0,1,TRUE);
   SCIP_CALL( SCIPcreateExprVar(testscip,&previous,SCIPgetOrigVars(testscip)[0],NULL,NULL) );
   for( i = 0; i < 65; ++i )
   {
      SCIP_EXPR* next;
      SCIP_CALL( SCIPcreateExprPow(testscip,&next,previous,1.0,NULL,NULL) );
      SCIP_CALL( SCIPreleaseExpr(testscip,&previous) );
      previous = next;
   }
   SCIP_CALL( SCIPappendExprSumExpr(testscip,SCIPgetExprNonlinear(SCIPgetOrigConss(testscip)[1]),previous,0.0) );
   plan = planOfModel(&valid);
   cr_assert_not(valid);
   SCIPfreeBufferArray(testscip,&plan);
   SCIP_CALL( SCIPreleaseExpr(testscip,&previous) );
}

Test(concavecardinality, stop_and_clock_budget_cannot_authorize_a_partial_search)
{
   const int64_t a[] = {1,2,3};
   const int64_t t[] = {1,2,3};
   CC_PLAN* plan;
   SCIP_Bool valid;
   createModel(3,a,t,1.0,2.0,1,TRUE);
   plan = planOfModel(&valid);
   cr_assert(valid);
   plan->work = 63;
   plan->started = SCIPgetSolvingTime(testscip) - 1.0;
   cr_assert_not(optimize(plan));
   plan->started = SCIPgetSolvingTime(testscip);
   plan->work = 63;
   SCIP_CALL( SCIPtransformProb(testscip) );
   SCIP_CALL( SCIPinterruptSolve(testscip) );
   cr_assert_not(optimize(plan));
   SCIPfreeBufferArray(testscip,&plan);
}

Test(concavecardinality, zero_power_keeps_unsupported_operand_domain)
{
   const int64_t a[] = {1,2,3};
   const int64_t t[] = {1,2,3};
   SCIP_EXPR* variable;
   SCIP_EXPR* logarithm;
   SCIP_EXPR* zeroPower;
   CC_PLAN* plan;
   SCIP_Bool valid;
   createModel(3,a,t,1.0,2.0,1,TRUE);
   SCIP_CALL( SCIPcreateExprVar(testscip,&variable,SCIPgetOrigVars(testscip)[0],NULL,NULL) );
   SCIP_CALL( SCIPcreateExprLog(testscip,&logarithm,variable,NULL,NULL) );
   SCIP_CALL( SCIPcreateExprPow(testscip,&zeroPower,logarithm,0.0,NULL,NULL) );
   SCIP_CALL( SCIPappendExprSumExpr(testscip,SCIPgetExprNonlinear(SCIPgetOrigConss(testscip)[1]),zeroPower,1.0) );
   plan = planOfModel(&valid);
   cr_assert_not(valid);
   SCIPfreeBufferArray(testscip,&plan);
   SCIP_CALL( SCIPreleaseExpr(testscip,&zeroPower) );
   SCIP_CALL( SCIPreleaseExpr(testscip,&logarithm) );
   SCIP_CALL( SCIPreleaseExpr(testscip,&variable) );
}


Test(concavecardinality, changed_source_polynomial_cannot_reuse_a_captured_plan)
{
   const int64_t a[] = {-3,8,2,11,0};
   const int64_t t[] = {-2,0,3,1,-1};
   SCIP_VAR* mapped[CC_MAXN + 1];
   CC_PLAN* plan;
   SCIP_Bool valid;
   createModel(5,a,t,2.0,2.0,1,TRUE);
   plan = planOfModel(&valid);
   cr_assert(valid);
   /* This edit is legal only in PROBLEM, before native transformation. */
   SCIP_CALL( SCIPaddLinearVarNonlinear(testscip,SCIPgetOrigConss(testscip)[1],
      SCIPgetOrigVars(testscip)[0],100.0) );
   SCIP_CALL( SCIPtransformProb(testscip) );
   SCIP_CALL( liveMatches(plan,mapped,&valid) );
   cr_assert_not(valid);
   SCIPfreeBufferArray(testscip,&plan);
}

#ifdef CONCAVECARDINALITY_NATIVE_FAILURES
/* Recovery below belongs to these tests. Native constructors do not roll
 * back the partial object. Free only the subobjects known to have completed;
 * never inspect the other, uninitialized fields or register/free the object
 * through the public solution API. This is not a production rollback fix. */
static void recoverIncompleteWitness(SCIP* scip, int boundary)
{
   cr_assert_not_null(incompleteWitness);
   if( boundary >= 4 ) SCIP_CALL( SCIPrealarrayFree(&incompleteWitness->vals) );
   if( boundary == 5 ) SCIP_CALL( SCIPboolarrayFree(&incompleteWitness->valid) );
   BMSfreeBlockMemory(SCIPblkmem(scip),&incompleteWitness);
}

static SCIP_DECL_PRESOLEXEC(checkNativeConstructorFailure)
{
   SCIP_SOL* held[1024];
   SCIP_Real lower[CC_MAXN + 1];
   SCIP_Real upper[CC_MAXN + 1];
   size_t buffers = BMSgetNUsedBufferMemory(SCIPbuffer(scip));
   SCIP_RESULT featureResult;
   SCIP_RETCODE code;
   SCIP_Longint memory;
   int nheld = 0;
   int registered;
   int fixedbefore = *nfixedvars;
   int boundsbefore = *nchgbds;
   int boundary = failureBoundary;
   int attempts;
   int i;
   /* Fill the real native registry with successfully constructed solutions
    * so the next constructor must execute its actual registry-growth path. */
   if( boundary == 5 )
      while( scip->primal->nexistingsols < scip->primal->existingsolssize )
      {
         cr_assert_lt(nheld,1024);
         SCIP_CALL( SCIPcreateSol(scip,&held[nheld],NULL) );
         ++nheld;
      }
   registered = scip->primal->nexistingsols;
   memory = BMSgetBlockMemoryUsed(SCIPblkmem(scip));
   for( i = 0; i < SCIPgetNVars(scip); ++i )
   {
      lower[i] = SCIPvarGetLbGlobal(SCIPgetVars(scip)[i]);
      upper[i] = SCIPvarGetUbGlobal(SCIPgetVars(scip)[i]);
   }
   code = presolExecConcavecardinality(scip,SCIPfindPresol(scip,PRESOL_NAME),
      nrounds,presoltiming,nnewfixedvars,nnewaggrvars,nnewchgvartypes,nnewchgbds,nnewholes,
      nnewdelconss,nnewaddconss,nnewupgdconss,nnewchgcoefs,nnewchgsides,
      nfixedvars,naggrvars,nchgvartypes,nchgbds,naddholes,ndelconss,naddconss,
      nupgdconss,nchgcoefs,nchgsides,&featureResult);
   cr_assert_eq(code,SCIP_NOMEMORY,"first constructor error must survive cleanup");
   cr_assert_eq(allocationFailures,1,"must hit a native allocation, not an early wrapper return");
   cr_assert_not_null(incompleteWitness);
   cr_assert_eq(constructorAllocations,boundary == 3 ? 2 : 3);
   if( boundary == 3 ) cr_assert_null(incompleteWitness->vals);
   if( boundary == 4 ) cr_assert_null(incompleteWitness->valid);
   if( boundary == 5 )
   {
      cr_assert_not_null(incompleteWitness->vals);
      cr_assert_not_null(incompleteWitness->valid);
      cr_assert_eq(incompleteWitness->primalindex,-1);
      cr_assert_eq(scip->primal->existingsols,registryAllocation);
   }
   cr_assert_eq(scip->primal->nexistingsols,registered);
   cr_assert_eq(featureResult,SCIP_DIDNOTFIND);
   cr_assert_eq(expressionCalls,0);
   cr_assert_eq(successfulFrees,0);
   cr_assert_eq(liveWitnesses,0);
   cr_assert_eq(BMSgetNUsedBufferMemory(SCIPbuffer(scip)),buffers);
   cr_assert_eq(*nfixedvars,fixedbefore);
   cr_assert_eq(*nchgbds,boundsbefore);
   for( i = 0; i < SCIPgetNVars(scip); ++i )
   {
      cr_assert_eq(SCIPvarGetLbGlobal(SCIPgetVars(scip)[i]),lower[i]);
      cr_assert_eq(SCIPvarGetUbGlobal(SCIPgetVars(scip)[i]),upper[i]);
   }
   attempts = incompleteFreeAttempts;
   recoverIncompleteWitness(scip,boundary);
   cr_assert_eq(BMSgetBlockMemoryUsed(SCIPblkmem(scip)),memory);
   while( nheld > 0 ) SCIP_CALL( SCIPfreeSol(scip,&held[--nheld]) );
   changed = TRUE;
   failureBoundary = 0;
   SCIP_CALL( SCIPinterruptSolve(scip) );
   *result = SCIP_DIDNOTFIND;
   /* Assert after recovery so even the parent negative witness has disclosed,
    * clean teardown. No invalid native destructor is ever executed. */
   cr_expect_eq(attempts,0,"feature attempted public free of incomplete native constructor output");
   return SCIP_OKAY;
}

static void solveWithNativeConstructorFailure(int boundary)
{
   const int64_t a[] = {-3,8,2,11,0};
   const int64_t t[] = {-2,0,3,1,-1};
   SCIP_PRESOL* earlier;
   createModel(5,a,t,2.0,2.0,1,TRUE);
   changed = FALSE;
   failureBoundary = boundary;
   SCIP_CALL( SCIPincludePresolBasic(testscip,&earlier,"constructor-probe","native allocation error",110000000,1,
      SCIP_PRESOLTIMING_FAST,checkNativeConstructorFailure,NULL) );
   SCIP_CALL( SCIPsetBoolParam(testscip,"presolving/concavecardinality/enabled",TRUE) );
   SCIP_CALL( SCIPpresolve(testscip) );
   cr_assert(changed);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(testscip,PRESOL_NAME)),0);
}

Test(concavecardinality, native_value_array_failure_keeps_partial_output_private)
{
   solveWithNativeConstructorFailure(3);
}

Test(concavecardinality, native_valid_array_failure_keeps_partial_output_private)
{
   solveWithNativeConstructorFailure(4);
}

Test(concavecardinality, native_registry_failure_keeps_unregistered_output_private)
{
   solveWithNativeConstructorFailure(5);
}

Test(concavecardinality, completed_witness_is_freed_after_successful_fixings)
{
   const int64_t a[] = {-3,8,2,11,0};
   const int64_t t[] = {-2,0,3,1,-1};
   createModel(5,a,t,2.0,2.0,1,TRUE);
   SCIP_CALL( SCIPsetBoolParam(testscip,"presolving/concavecardinality/enabled",TRUE) );
   SCIP_CALL( SCIPpresolve(testscip) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(testscip,PRESOL_NAME)),5);
   cr_assert_eq(expressionCalls,1);
   cr_assert_eq(successfulFrees,1);
   cr_assert_eq(liveWitnesses,0);
   cr_assert_eq(incompleteFreeAttempts,0);
   cr_assert_eq(allocationFailures,0);
}
#endif
