/* Standalone feature tests: compile against libscip, no Criterion dependency.
 * cc -I src -I BUILD tests/sharedscalar.c -L BUILD/lib -Wl,-rpath,BUILD/lib -lscip -lm -o TEST
 */
#include "scip/scipdefplugins.h"
#include "scip/sepa_sharedscalar.c"
#include <stdio.h>
#include <stdlib.h>
#undef assert
#define assert(x) do { if(!(x)) { fprintf(stderr, "assertion failed at %s:%d: %s\n", __FILE__, __LINE__, #x); exit(1); } } while(0)
static int checks;
static void numerical(void)
{
   const double intervals[][2] = {{0,1},{-3,-1},{-2,3},{1,1.0009765625},{2,SCIP_INTERVAL_INFINITY},{-SCIP_INTERVAL_INFINITY,-1}};
   int k,side,r;
   for(k=0;k<6;++k)
   {
      SCIP_INTERVAL boxes[3];
      ssGraphBounds(intervals[k][0], intervals[k][1], boxes);
      for(side=0;side<2;++side)
      {
         double e=intervals[k][side];
         SCIP_INTERVAL c[4];
         double actual[3],lhs;
         int j;
         if(fabs(e)>=SCIP_INTERVAL_INFINITY) continue;
         assert(ssPolynomial(e,0.375,-0.625,side,c));
         for(j=0;j<3;++j)
            actual[j]=boxes[j].sup>=SCIP_INTERVAL_INFINITY ? c[j+1].sup : boxes[j].inf<=-SCIP_INTERVAL_INFINITY ? c[j+1].inf : (c[j+1].inf+c[j+1].sup)/2;
         assert(ssSide(c,boxes,actual,&lhs));
         for(r=0;r<=32;++r)
         {
            long double x;
            if(k==4) x=2+r;
            else if(k==5) x=-1-r;
            else x=intervals[k][0]+(intervals[k][1]-intervals[k][0])*r/32;
            assert(actual[0]*x+actual[1]*x*x+actual[2]*x*x*x-lhs>=-1e-15L);
            ++checks;
         }
      }
   }
   /* A singular second-moment matrix forces the third moment, including at zero. */
   for(k=0;k<3;++k)
   {
      double l=-2,u=3,s=k-1;
      for(r=-1;r<=1;++r)
      {
         double t=s*s*s+0.25*r;
         double a=s-l,b=s*s-l*s,c=t-l*s*s;
         double d=u-s,e=u*s-s*s,f=u*s*s-t;
         if(r==0) assert(a*c-b*b==0 && d*f-e*e==0);
         else assert(a*c-b*b<0 || d*f-e*e<0);
         ++checks;
      }
   }
   { double a,b; assert(ssDirection(.5,.25,0,&a,&b)); assert(.5*a*a+.5*a*b<0); ++checks; }
}

static void budgets(void)
{
   SCIP_SEPADATA d;
   memset(&d,0,sizeof(d));
   d.batches=1; d.allowance=1000; d.firstiters=10;
   assert(ssProgress(&d,0,11,1e-6));
   assert(ssProgress(&d,0,11,1e-6)); /* another callback without a new batch does not count */
   ++d.batches;
   assert(ssProgress(&d,0,12,1e-6));
   ++d.batches;
   assert(!ssProgress(&d,0,13,1e-6));
   assert(strcmp(d.reason,"stagnation")==0);
   memset(&d,0,sizeof(d));
   d.batches=1; d.allowance=1000; d.firstiters=10;
   assert(ssProgress(&d,1,11,1e-6));
   assert(!ssProgress(&d,2,1010,1e-6));
   assert(strcmp(d.reason,"lpwork")==0);
   checks+=7;
}
static void original_model(void)
{
   SCIP* s;
   SCIP_VAR *x,*v,*w;
   SCIP_CONS* c;
   SCIP_SOL* sol;
   SCIP_Bool success,feasible;
   const char* rows[] = {
      "[nonlinear] <square>: <x>^2 - <v> == 0;",
      "[nonlinear] <original>: 100000*<x>^3 + <w> == 0;"
   };
   int i;
   SCIP_CALL_ABORT(SCIPcreate(&s));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(s));
   SCIP_CALL_ABORT(SCIPsetIntParam(s,"display/verblevel",0));
   SCIP_CALL_ABORT(SCIPsetBoolParam(s,"separating/sharedscalar/enabled",TRUE));
   SCIP_CALL_ABORT(SCIPsetIntParam(s,"presolving/maxrounds",0));
   SCIP_CALL_ABORT(SCIPsetRealParam(s,"limits/time",10.0));
   SCIP_CALL_ABORT(SCIPcreateProbBasic(s,"original-amplification"));
   SCIP_CALL_ABORT(SCIPcreateVarBasic(s,&x,"x",0,1,0,SCIP_VARTYPE_CONTINUOUS));
   SCIP_CALL_ABORT(SCIPcreateVarBasic(s,&v,"v",0,1,-1,SCIP_VARTYPE_CONTINUOUS));
   SCIP_CALL_ABORT(SCIPcreateVarBasic(s,&w,"w",-1e5,0,-1e-5,SCIP_VARTYPE_CONTINUOUS));
   SCIP_CALL_ABORT(SCIPaddVar(s,x)); SCIP_CALL_ABORT(SCIPaddVar(s,v)); SCIP_CALL_ABORT(SCIPaddVar(s,w));
   for(i=0;i<2;++i)
   {
      SCIP_CALL_ABORT(SCIPparseCons(s,&c,rows[i],TRUE,TRUE,TRUE,TRUE,TRUE,FALSE,FALSE,FALSE,FALSE,FALSE,&success));
      assert(success);
      SCIP_CALL_ABORT(SCIPaddCons(s,c)); SCIP_CALL_ABORT(SCIPreleaseCons(s,&c));
   }
   SCIP_CALL_ABORT(SCIPsolve(s));
   sol=SCIPgetBestSol(s); assert(sol!=NULL);
   SCIP_CALL_ABORT(SCIPcheckSolOrig(s,sol,&feasible,FALSE,TRUE)); assert(feasible);
   assert(SCIPgetNOrigConss(s)==2);
   assert(fabs(SCIPgetPrimalbound(s)+4.0/27.0)<=1e-5);
   {
      double xx=SCIPgetSolVal(s,sol,x),vv=SCIPgetSolVal(s,sol,v),ww=SCIPgetSolVal(s,sol,w);
      assert(fabs(vv-xx*xx)<=1e-6);
      assert(fabs(1e5*xx*xx*xx+ww)<=1e-6);
      ++checks;
   }
   /* A small lifted cube residual amplified by a source coefficient is not
    * allowed to bypass the original constraint. This point violates it by 100. */
   SCIP_CALL_ABORT(SCIPcreateOrigSol(s,&sol,NULL));
   SCIP_CALL_ABORT(SCIPsetSolVal(s,sol,x,0));
   SCIP_CALL_ABORT(SCIPsetSolVal(s,sol,v,0));
   SCIP_CALL_ABORT(SCIPsetSolVal(s,sol,w,-100));
   SCIP_CALL_ABORT(SCIPcheckSolOrig(s,sol,&feasible,FALSE,TRUE)); assert(!feasible); ++checks;
   SCIP_CALL_ABORT(SCIPfreeSol(s,&sol));
   SCIP_CALL_ABORT(SCIPreleaseVar(s,&x)); SCIP_CALL_ABORT(SCIPreleaseVar(s,&v)); SCIP_CALL_ABORT(SCIPreleaseVar(s,&w));
   SCIP_CALL_ABORT(SCIPfree(&s));
   assert(BMSgetMemoryUsed()==0);
}
int main(void)
{
   numerical(); budgets(); original_model();
   printf("PASS %d shared-scalar assertions\n",checks);
   return 0;
}
