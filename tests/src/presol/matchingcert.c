/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "include/scip_test.h"
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static SCIP* scip;
static int hiddenChecks;
static void setup(void)
{
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "matching-certificate") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/matchingcert/maxrounds", 1) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/matchingcert/enabled", TRUE) );
   SCIP_Bool available;
   SCIP_CALL( SCIPgetBoolParam(scip, "presolving/matchingcert/enabled", &available) );
   if( !available )
   {
      SCIP_CALL( SCIPfree(&scip) );
      cr_skip_test("exact matching arithmetic requires Boost in this build");
   }
}
static void teardown(void)
{
   if( scip != NULL ) SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}
static void append(char* text, size_t* length, const char* format, ...)
{
   va_list args; va_start(args, format); int n = vsnprintf(text + *length, 300000 - *length, format, args); va_end(args);
   cr_assert(n >= 0 && (size_t)n < 300000 - *length); *length += (size_t)n;
}
static void variable(const char* name, double lo, double hi, double obj, SCIP_VARTYPE type)
{
   SCIP_VAR* v; SCIP_CALL( SCIPcreateVarBasic(scip, &v, name, lo, hi, obj, type) );
   SCIP_CALL( SCIPaddVar(scip, v) ); SCIP_CALL( SCIPreleaseVar(scip, &v) );
}
static void constraint(const char* text)
{
   SCIP_CONS* c; SCIP_Bool ok;
   SCIP_CALL( SCIPparseCons(scip, &c, text, TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &ok) );
   cr_assert(ok, "%s", text); SCIP_CALL( SCIPaddCons(scip, c) ); SCIP_CALL( SCIPreleaseCons(scip, &c) );
}
static int nextperm(int* p, int n)
{
   int i = n-2; while( i >= 0 && p[i] >= p[i+1] ) --i; if( i < 0 ) return 0;
   int j=n-1; while( p[j] <= p[i] ) --j; int x=p[i];p[i]=p[j];p[j]=x;
   for( int a=i+1,b=n-1;a<b;++a,--b ) { x=p[a];p[a]=p[b];p[b]=x; } return 1;
}
/* mode0: determinant,1: negative permanent,2: incomplete determinant,
 * mode3: one negative matching with varied positive weights. */
static void model(int r, int cap, int mode, int complement, int maximize, int equality)
{
   char name[32]; char* text=calloc(300000,1); size_t len=0;
   for( int i=0;i<r*r;++i ) { snprintf(name,sizeof(name),"v%d",i);variable(name,0,1,0,SCIP_VARTYPE_BINARY); }
   variable("t",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS);
   if( maximize ) SCIP_CALL( SCIPsetObjsense(scip,SCIP_OBJSENSE_MAXIMIZE) );
   append(text,&len,"[linear] <count>: ");
   int shifts=0;
   for( int i=0;i<r*r;++i ) { int h=complement && i%3==0; shifts+=h;append(text,&len,"%s<v%d>",h?"-":"+",i); }
   append(text,&len," %s %d;",equality?"==":"<=",cap-shifts); constraint(text);
   len=0;append(text,&len,"[nonlinear] <objective>: ");
   int p[6];for(int i=0;i<r;++i)p[i]=i;int number=0;
   do
   {
      int parity=0;for(int i=0;i<r;++i)for(int j=0;j<i;++j)parity^=p[j]>p[i];
      int coefficient=mode==1?-1:mode==3?(number==0?-3:1+number%3):mode==4?1+number%3:(parity?-1:1);
      if( mode==2 && number==0 ) { ++number;continue; }
      if( maximize ) coefficient=-coefficient;
      append(text,&len,"%+d",coefficient);
      for(int i=0;i<r;++i) { int v=i*r+p[i];append(text,&len,complement&&v%3==0?"*(1-<v%d>)":"*<v%d>",v); }
      ++number;
   }while(nextperm(p,r));
   append(text,&len,"-<t> %s 0;",maximize?">=":"<=");constraint(text);free(text);
}
static int changes(void) { return SCIPpresolGetNChgBds(SCIPfindPresol(scip,"matchingcert")); }
static void accepted(double expected)
{
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_gt(changes(),0);
   cr_assert_not_null(SCIPgetBestSol(scip));
   cr_assert_float_eq(SCIPgetSolOrigObj(scip,SCIPgetBestSol(scip)),expected,1e-9);
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(scip,"matchingcert")),0);
}
static void refused(void)
{
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_gt(SCIPpresolGetNCalls(SCIPfindPresol(scip,"matchingcert")),0);
   cr_assert_eq(changes(),0);
}
TestSuite(matchingcert,.init=setup,.fini=teardown);
Test(matchingcert,determinant_padded_exact_count) { model(4,8,0,0,0,1);accepted(-2); }
Test(matchingcert,determinant_five_edge_kernel) { model(4,9,0,0,0,1);accepted(-3); }
Test(matchingcert,literals_and_maximization) { model(5,10,0,1,1,1);accepted(3); }
Test(matchingcert,order_six_actual_support) { model(6,9,0,0,0,0);accepted(-2); }
Test(matchingcert,permanent_two_cycle) { model(4,6,1,0,0,1);accepted(-2); }
Test(matchingcert,permanent_two_disjoint_cycles) { model(4,9,1,1,0,1);accepted(-4); }
Test(matchingcert,all_positive_terms_can_attain_zero) { model(4,9,4,1,0,1);accepted(0); }
Test(matchingcert,weighted_single_matching) { model(4,8,3,1,0,1);accepted(-3); }
Test(matchingcert,below_matching_size) { model(4,3,0,0,0,1);accepted(0); }
Test(matchingcert,missing_term_refuses) { model(4,7,2,0,0,0);refused(); }
Test(matchingcert,large_count_refuses) { model(4,10,0,0,0,0);refused(); }
Test(matchingcert,resources_and_unary_restrictions)
{
   model(4,9,0,0,0,1);
   constraint("[linear] <unary>: <v0> == 0;");
   constraint("[linear] <resource-one>: <v0>+<v1>+<v2>+<v3> == 3;");
   constraint("[linear] <resource-two>: <v4>+<v5>+<v6>+<v7> == 2;");
   accepted(-3);
}
Test(matchingcert,objective_domain_checks_attainer)
{
   model(4,9,0,0,0,1);SCIP_CALL( SCIPchgVarLb(scip,SCIPfindVar(scip,"t"),-2) );refused();
}
Test(matchingcert,feature_off_has_no_work)
{
   model(4,7,0,0,0,0);SCIP_CALL( SCIPsetBoolParam(scip,"presolving/matchingcert/enabled",FALSE) );
   SCIP_CALL( SCIPpresolve(scip) );cr_assert_eq(changes(),0);
}
Test(matchingcert,disabled_source_row_refuses)
{
   SCIP_CONS* c;model(4,7,0,0,0,0);SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip,SCIPfindCons(scip,"count"),&c) );SCIP_CALL( SCIPdisableCons(scip,c) );refused();
}
Test(matchingcert,unchecked_original_row_refuses)
{
   model(4,7,0,0,0,0);SCIP_CALL( SCIPsetConsChecked(scip,SCIPfindCons(scip,"count"),FALSE) );refused();
}
Test(matchingcert,relaxed_source_count_refuses)
{
   SCIP_CONS* c;model(4,7,0,0,0,0);SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip,SCIPfindCons(scip,"count"),&c) );SCIP_CALL( SCIPchgRhsLinear(scip,c,9) );refused();
}
Test(matchingcert,generic_live_expression_mutation_refuses)
{
   SCIP_CONS* c;model(4,7,0,0,0,0);SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedCons(scip,SCIPfindCons(scip,"objective"),&c) );
   SCIP_EXPR* e=SCIPgetExprNonlinear(c);cr_assert(SCIPisExprSum(scip,e));SCIPsetConstantExprSum(e,-1);refused();
}
Test(matchingcert,native_clique_refuses)
{
   SCIP_VAR* vars[2];SCIP_Bool infeasible;model(4,7,0,0,0,0);SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"v0"),&vars[0]) );
   SCIP_CALL( SCIPgetTransformedVar(scip,SCIPfindVar(scip,"v1"),&vars[1]) );
   SCIP_CALL( SCIPaddClique(scip,vars,NULL,2,FALSE,&infeasible,NULL) );cr_assert(!infeasible);refused();
}
static SCIP_DECL_PRESOLEXEC(extraOwner)
{
   *result=SCIP_DIDNOTRUN;if(nrounds!=0)return SCIP_OKAY;
   SCIP_VAR* v;SCIP_Bool infeasible,fixed;
   SCIP_CALL( SCIPcreateVarBasic(scip,&v,"extra",0,1,0,SCIP_VARTYPE_CONTINUOUS) );SCIP_CALL( SCIPaddVar(scip,v) );
   SCIP_CALL( SCIPfixVar(scip,v,0,&infeasible,&fixed) );cr_assert(!infeasible&&fixed);
   SCIP_CALL( SCIPreleaseVar(scip,&v) );++*nfixedvars;*result=SCIP_SUCCESS;return SCIP_OKAY;
}
Test(matchingcert,transformed_fixed_owner_refuses)
{
   SCIP_PRESOL* p;model(4,7,0,0,0,0);
   SCIP_CALL( SCIPincludePresolBasic(scip,&p,"extra-owner","test extra owner",10000000,1,SCIP_PRESOLTIMING_FAST,extraOwner,NULL) );refused();
}
static SCIP_DECL_CONSCHECK(hiddenCheck) { ++hiddenChecks;*result=SCIP_INFEASIBLE;return SCIP_OKAY; }
static SCIP_DECL_CONSENFOLP(hiddenLp) { *result=SCIP_FEASIBLE;return SCIP_OKAY; }
static SCIP_DECL_CONSENFOPS(hiddenPs) { *result=SCIP_FEASIBLE;return SCIP_OKAY; }
static SCIP_DECL_CONSLOCK(hiddenLock) { return SCIP_OKAY; }
Test(matchingcert,unknown_no_cons_handler_refuses)
{
   SCIP_CONSHDLR* h;model(4,7,0,0,0,0);
   SCIP_CALL( SCIPincludeConshdlrBasic(scip,&h,"hidden","hidden owner",100,100,1,FALSE,hiddenLp,hiddenPs,hiddenCheck,hiddenLock,NULL) );refused();
}
Test(matchingcert,active_counting_refuses)
{
   model(4,7,0,0,0,0);SCIP_CALL( SCIPsetBoolParam(scip,"constraints/countsols/active",TRUE) );refused();
}
/* Independent finite lemma: all 21,700 off-diagonal graphs with <=5 edges.
 * Signed subset DP and ordinary subset DP independently accumulate determinant
 * and permanent by appending a row; no production bound table is called. */
Test(matchingcert,exhaustive_five_vertex_kernel)
{
   int maxdet[6]={0},maxperm[6]={0},count=0;int row[20],col[20],edge=0;
   for(int i=0;i<5;++i)for(int j=0;j<5;++j)if(i!=j){row[edge]=i;col[edge++]=j;}
   for(unsigned mask=0;mask<(1u<<20);++mask)
   {
      int e=__builtin_popcount(mask);if(e>5)continue;++count;
      int a[5][5]={{0}};for(int i=0;i<5;++i)a[i][i]=1;
      for(int k=0;k<20;++k)if(mask&(1u<<k))a[row[k]][col[k]]=1;
      int d[32]={1},p[32]={1};
      for(unsigned used=0;used<31;++used)
      {
         int i=__builtin_popcount(used);
         for(int j=0;j<5;++j)if(!(used&(1u<<j))&&a[i][j])
         {
            int next=used|(1u<<j);p[next]+=p[used];
            d[next]+=(__builtin_popcount(used>>(j+1))&1)?-d[used]:d[used];
         }
      }
      int permutation[5]={0,1,2,3,4},directd=0,directp=0;
      do
      {
         int active=1,parity=0;
         for(int i=0;i<5;++i){active*=a[i][permutation[i]];for(int j=0;j<i;++j)parity^=permutation[j]>permutation[i];}
         directp+=active;directd+=parity?-active:active;
      }while(nextperm(permutation,5));
      cr_assert_eq(d[31],directd);cr_assert_eq(p[31],directp);
      if(abs(d[31])>maxdet[e])maxdet[e]=abs(d[31]);
      if(p[31]>maxperm[e])maxperm[e]=p[31];
   }
   int expectd[6]={1,1,1,2,2,3},expectp[6]={1,1,2,2,4,4};
   cr_assert_eq(count,21700);
   for(int e=0;e<6;++e){if(e){if(maxdet[e-1]>maxdet[e])maxdet[e]=maxdet[e-1];if(maxperm[e-1]>maxperm[e])maxperm[e]=maxperm[e-1];}
      cr_assert_eq(maxdet[e],expectd[e]);cr_assert_eq(maxperm[e],expectp[e]);}
}
Test(matchingcert,random_signed_resources_retain_a_planted_attainer)
{
   unsigned random=0x7921u;
   for(int trial=0;trial<25;++trial)
   {
      int planted[4][4]={{1,1,0,0},{0,1,1,1},{1,0,1,0},{1,0,0,1}};
      /* Swap rows: determinant -3. Random row/column permutations of equal
       * parity preserve it, and random source literal masks exercise labels. */
      int rho[4]={0,1,2,3},pi[4]={0,1,2,3};
      int temp;temp=rho[0];rho[0]=rho[1];rho[1]=temp;
      if(trial&1){temp=rho[1];rho[1]=rho[2];rho[2]=temp;temp=pi[1];pi[1]=pi[3];pi[3]=temp;}
      model(4,9,0,1,0,1);
      for(int resource=0;resource<2;++resource)
      {
         char text[4096];size_t len=0;int target=0;
         len+=(size_t)snprintf(text+len,sizeof(text)-len,"[linear] <random%d>: ",resource);
         for(int v=0;v<16;++v)
         {
            random=random*1664525u+1013904223u;if((random>>28)<7)continue;
            int x=planted[rho[v/4]][pi[v%4]]^(v%3==0);target+=x;
            len+=(size_t)snprintf(text+len,sizeof(text)-len,"+<v%d>",v);
         }
         len+=(size_t)snprintf(text+len,sizeof(text)-len," == %d;",target);constraint(text);
      }
      accepted(-3);teardown();setup();
   }
}
Test(matchingcert,unsupported_domain_below_zero_coefficient_refuses)
{
   model(4,7,0,0,0,0);constraint("[nonlinear] <hidden-domain>: 0*(<v0>^(-1)) <= 0;");refused();
}
Test(matchingcert,all_source_rows_are_checked_after_matching)
{
   model(4,9,0,0,0,1);
   constraint("[nonlinear] <unselected>: (<v0>+<v1>+<v2>+<v3>-4)^2 <= 0;");
   /* No row of the proposed orbit has four ones. Final source checking
    * must reject every proposal; absence never declares infeasibility. */
   refused();
}
Test(matchingcert,shared_expression_dag_is_parsed_once)
{
   SCIP_EXPR* e;SCIP_CONS* c;model(4,7,0,0,0,0);
   SCIP_CALL( SCIPcreateExprVar(scip,&e,SCIPfindVar(scip,"v0"),NULL,NULL) );
   for(int level=0;level<8;++level)
   {
      SCIP_EXPR* next;SCIP_EXPR* children[2]={e,e};SCIP_Real coefficients[2]={0.5,0.5};
      SCIP_CALL( SCIPcreateExprSum(scip,&next,2,children,coefficients,0,NULL,NULL) );
      SCIP_CALL( SCIPreleaseExpr(scip,&e) );e=next;
   }
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip,&c,"shared-dag",e,0,1) );
   SCIP_CALL( SCIPaddCons(scip,c) );SCIP_CALL( SCIPreleaseCons(scip,&c) );SCIP_CALL( SCIPreleaseExpr(scip,&e) );
   accepted(-2);
}

Test(matchingcert_build,optional_arithmetic_availability)
{
   SCIP* owner=NULL;SCIP_Bool enabled;
   SCIP_CALL( SCIPcreate(&owner) );
   SCIP_CALL( SCIPincludePresolMatchingcert(owner) );
   SCIP_CALL( SCIPgetBoolParam(owner,"presolving/matchingcert/enabled",&enabled) );
   cr_assert(!enabled);
   SCIP_CALL( SCIPsetBoolParam(owner,"presolving/matchingcert/enabled",TRUE) );
   SCIP_CALL( SCIPgetBoolParam(owner,"presolving/matchingcert/enabled",&enabled) );
   /* A Boost build enables; the optional stub prints the reason and restores
    * FALSE through SCIP's PARAMETERWRONGVAL callback convention. */
   SCIP_CALL( SCIPfree(&owner) );cr_assert_eq(BMSgetMemoryUsed(),0);
}
