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
static SCIP_VAR *pendingx,*pendingv;
static int pendingtested;
static SCIP_DECL_SEPAEXECLP(pendingCut)
{
   SCIP_ROW* r;SCIP_Bool infeasible;
   *result=SCIP_DIDNOTRUN;
   if(pendingtested) return SCIP_OKAY;
   SCIP_CALL(SCIPcreateEmptyRowSepa(scip,&r,sepa,"pending-valid",-1,SCIPinfinity(scip),FALSE,FALSE,TRUE));
   SCIP_CALL(SCIPaddVarToRow(scip,r,pendingx,1));SCIP_CALL(SCIPaddVarToRow(scip,r,pendingv,1));
   SCIP_CALL(SCIPaddRow(scip,r,TRUE,&infeasible));SCIP_CALL(SCIPreleaseRow(scip,&r));
   *result=SCIP_SEPARATED;return SCIP_OKAY;
}
static SCIP_DECL_SEPAEXECLP(pendingObserver)
{
   *result=SCIP_DIDNOTFIND;
   if(!pendingtested && SCIPsepaGetData(SCIPfindSepa(scip,"sharedscalar"))->submitted>0)
   {
      assert(SCIPgetNCuts(scip)>0);
      pendingtested=1;checks+=2;
   }
   return SCIP_OKAY;
}
static void original_model(void)
{
   SCIP* s;
   SCIP_VAR *x,*v,*w;
   SCIP_SEPA* testsepa;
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
   pendingx=x;pendingv=v;
   SCIP_CALL_ABORT(SCIPincludeSepaBasic(s,&testsepa,"pendingcut","pending row",1000000,0,1,FALSE,FALSE,pendingCut,NULL,NULL));
   SCIP_CALL_ABORT(SCIPincludeSepaBasic(s,&testsepa,"pendingobserver","root schedule regression",-200000,0,1,FALSE,FALSE,pendingObserver,NULL,NULL));
   SCIP_CALL_ABORT(SCIPsolve(s));assert(pendingtested);
   assert(SCIPsepaGetData(SCIPfindSepa(s,"sharedscalar"))->submitted>0); ++checks;
   assert(SCIPgetDualbound(s)<=-4.0/27.0+1e-6); ++checks;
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
/* Exercise SCIP's actual merge/link/insert path, including a dropped tiny
 * coefficient whose carrier has no finite upper bound. */
static SCIP_VAR* storedorig[3];
static SCIP_ROW* storedrow;
static SS_STORED storedfingerprint;
static int storedcalls;
static SCIP_DECL_SEPAEXECLP(storedSeparate)
{
   SCIP_VAR* vars[3];
   SCIP_INTERVAL box[3];
   SCIP_INTERVAL c[4];
   SCIP_ROW* raw;
   SCIP_Bool infeasible;
   int j;
   *result=SCIP_DIDNOTFIND;
   if(storedcalls) return SCIP_OKAY;
   ++storedcalls;
   for(j=0;j<3;++j) SCIP_CALL(SCIPgetTransformedVar(scip,storedorig[j],&vars[j]));
   ssGraphBounds(-1,SCIP_INTERVAL_INFINITY,box);
   assert(ssPolynomial(-1,1,-1e-6,FALSE,c));
   SCIP_CALL(SCIPcreateEmptyRowSepa(scip,&raw,sepa,"unsafe-unbounded",0,SCIPinfinity(scip),FALSE,FALSE,TRUE));
   SCIP_CALL(SCIPcacheRowExtensions(scip,raw));
   for(j=0;j<3;++j) SCIP_CALL(SCIPaddVarToRow(scip,raw,vars[j],c[j+1].sup));
   SCIP_CALL(SCIPflushRowExtensions(scip,raw));
   {
      double actual[3]={0,0,0};
      long double x=1e6L,activity=1;
      for(j=0;j<SCIProwGetNNonz(raw);++j)
      {
         int k;
         for(k=0;k<3 && SCIPcolGetVar(SCIProwGetCols(raw)[j])!=vars[k];++k) {}
         assert(k<3); actual[k]=SCIProwGetVals(raw)[j];
      }
      assert(actual[2]==0); /* SCIP drops the 1e-12 cube coefficient. */
      activity+=actual[0]*x+actual[1]*x*x+actual[2]*x*x*x;
      assert(activity < -1); /* The uncorrected stored row excludes a graph point. */
      checks+=2;
   }
   SCIP_CALL(SCIPreleaseRow(scip,&raw));
   SCIP_CALL(ssRow(scip,sepa,vars,box,-1,1,-1e-6,FALSE,&raw));
   assert(raw==NULL); ++checks; /* infinite correction must refuse this row */
   SCIP_CALL(ssRow(scip,sepa,vars,box,-1,1,-1,FALSE,&storedrow));
   assert(storedrow!=NULL);
   storedfingerprint=ssStored(storedrow);
   SCIP_CALL(SCIPaddRow(scip,storedrow,TRUE,&infeasible));
   assert(!infeasible && ssSameStored(storedrow,&storedfingerprint)); ++checks;
   *result=SCIP_SEPARATED;
   return SCIP_OKAY;
}
static void stored_rows(void)
{
   SCIP* s;
   SCIP_SEPA* sepa;
   SCIP_CONS* c;
   SCIP_VAR* z[3];
   double lb[3]={-1,0,-1},obj[3]={0,1,1},ones[3]={1,1,1};
   const char* names[3]={"x","v","t"};
   int j;
   SCIP_CALL_ABORT(SCIPcreate(&s));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(s));
   SCIP_CALL_ABORT(SCIPsetIntParam(s,"display/verblevel",0));
   SCIP_CALL_ABORT(SCIPsetIntParam(s,"presolving/maxrounds",0));
   SCIP_CALL_ABORT(SCIPsetHeuristics(s,SCIP_PARAMSETTING_OFF,TRUE));
   SCIP_CALL_ABORT(SCIPsetLongintParam(s,"limits/nodes",1));
   SCIP_CALL_ABORT(SCIPsetRealParam(s,"limits/time",10));
   SCIP_CALL_ABORT(SCIPincludeSepaBasic(s,&sepa,"storedtest","stored row regression",1000000,1,1,FALSE,FALSE,storedSeparate,NULL,NULL));
   SCIP_CALL_ABORT(SCIPcreateProbBasic(s,"stored-row"));
   for(j=0;j<3;++j)
   {
      SCIP_CALL_ABORT(SCIPcreateVarBasic(s,&storedorig[j],names[j],lb[j],SCIPinfinity(s),obj[j],SCIP_VARTYPE_CONTINUOUS));
      SCIP_CALL_ABORT(SCIPaddVar(s,storedorig[j]));
   }
   for(j=0;j<3;++j)
   {
      char name[8]; snprintf(name,sizeof(name),"z%d",j);
      SCIP_CALL_ABORT(SCIPcreateVarBasic(s,&z[j],name,0,1,1,SCIP_VARTYPE_BINARY));
      SCIP_CALL_ABORT(SCIPaddVar(s,z[j]));
   }
   for(j=0;j<3;++j)
   {
      SCIP_VAR* pair[2]={z[j],z[(j+1)%3]};
      SCIP_CALL_ABORT(SCIPcreateConsBasicLinear(s,&c,"triangle",2,pair,ones,1,SCIPinfinity(s)));
      SCIP_CALL_ABORT(SCIPaddCons(s,c)); SCIP_CALL_ABORT(SCIPreleaseCons(s,&c));
   }
   SCIP_CALL_ABORT(SCIPcreateConsBasicLinear(s,&c,"coupling",3,storedorig,ones,1,SCIPinfinity(s)));
   SCIP_CALL_ABORT(SCIPaddCons(s,c)); SCIP_CALL_ABORT(SCIPreleaseCons(s,&c));
   SCIP_CALL_ABORT(SCIPsolve(s));
   assert(storedcalls==1 && storedrow!=NULL);
   assert(SCIProwIsInLP(storedrow) && ssSameStored(storedrow,&storedfingerprint)); ++checks;
   for(j=0;j<=32;++j)
   {
      long double x=-1+j,activity=-SCIProwGetLhs(storedrow);
      int k;
      for(k=0;k<storedfingerprint.n;++k)
      {
         SCIP_VAR* var=SCIPcolGetVar(storedfingerprint.cols[k]);
         int m;
         for(m=0;m<3 && SCIPvarGetTransVar(storedorig[m])!=var;++m) {}
         assert(m<3);
         activity+=storedfingerprint.vals[k]*(m==0?x:m==1?x*x:x*x*x);
      }
      assert(activity>=0); ++checks;
   }
   SCIP_CALL_ABORT(SCIPreleaseRow(s,&storedrow));
   for(j=0;j<3;++j) SCIP_CALL_ABORT(SCIPreleaseVar(s,&z[j]));
   for(j=0;j<3;++j) SCIP_CALL_ABORT(SCIPreleaseVar(s,&storedorig[j]));
   SCIP_CALL_ABORT(SCIPfree(&s));
   assert(BMSgetMemoryUsed()==0);
}
static void exact_refusal(void)
{
#ifdef SCIP_WITH_EXACTSOLVE
   SCIP* s;
   SCIP_ROW* row=(SCIP_ROW*)1;
   SCIP_VAR* vars[3]={NULL,NULL,NULL};
   SCIP_INTERVAL boxes[3];
   SCIP_CALL_ABORT(SCIPcreate(&s));
   SCIP_CALL_ABORT(SCIPenableExactSolving(s,TRUE));
   SCIP_CALL_ABORT(ssRow(s,NULL,vars,boxes,0,1,1,FALSE,&row));
   assert(row==NULL); ++checks;
   SCIP_CALL_ABORT(SCIPfree(&s));
#endif
}
/* Optional corpus regressions: TEST mathopt5_4.nl waterno2_06.nl. */
static void request_identity(const char* path)
{
   SCIP_Longint nodes[2],iters[2];
   SCIP_Real bound[2],primal[2];
   SCIP_STATUS status[2];
   int arm;
   for(arm=0;arm<2;++arm)
   {
      SCIP* s;
      SCIP_SEPADATA* d;
      SCIP_CONSHDLR* ch;
      int i;
      SCIP_CALL_ABORT(SCIPcreate(&s)); SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(s));
      SCIP_CALL_ABORT(SCIPsetIntParam(s,"display/verblevel",0));
      SCIP_CALL_ABORT(SCIPsetLongintParam(s,"limits/nodes",3000));
      SCIP_CALL_ABORT(SCIPsetRealParam(s,"limits/time",300));
      SCIP_CALL_ABORT(SCIPsetBoolParam(s,"separating/sharedscalar/enabled",arm!=0));
      SCIP_CALL_ABORT(SCIPsetBoolParam(s,"separating/sharedscalar/submit",FALSE));
      SCIP_CALL_ABORT(SCIPreadProb(s,path,NULL)); SCIP_CALL_ABORT(SCIPsolve(s));
      d=SCIPsepaGetData(SCIPfindSepa(s,"sharedscalar"));
      if(arm) assert(d->nblocks>0 && d->submitted==0);
      ch=SCIPfindConshdlr(s,"nonlinear");
      for(i=0;i<SCIPconshdlrGetNConss(ch);++i)
      {
         SCIP_EXPR* expr=SCIPgetExprNonlinear(SCIPconshdlrGetConss(ch)[i]); int k;
         for(k=0;k<SCIPgetExprNEnfosNonlinear(expr);++k)
         {
            SCIP_NLHDLR* h;
            SCIPgetExprEnfoDataNonlinear(expr,k,&h,NULL,NULL,NULL,NULL,NULL);
            assert(strcmp(SCIPnlhdlrGetName(h),"sharedscalar")!=0);
         }
      }
      nodes[arm]=SCIPgetNNodes(s);iters[arm]=SCIPgetNLPIterations(s);
      bound[arm]=SCIPgetDualbound(s);primal[arm]=SCIPgetPrimalbound(s);status[arm]=SCIPgetStatus(s);
      SCIP_CALL_ABORT(SCIPfree(&s));
   }
   assert(nodes[0]>1 && nodes[0]==nodes[1] && iters[0]==iters[1]);
   assert(bound[0]==bound[1] && primal[0]==primal[1] && status[0]==status[1]);checks+=5;
}
static void flat_integration(const char* path)
{
   SCIP* s; SCIP_SEPADATA* d; SCIP_VAR* z[3]; SCIP_CONS* c;
   SCIP_Real one[2]={1,1};int i;
   SCIP_CALL_ABORT(SCIPcreate(&s));SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(s));
   SCIP_CALL_ABORT(SCIPsetIntParam(s,"display/verblevel",0));
   SCIP_CALL_ABORT(SCIPsetLongintParam(s,"limits/nodes",1));
   SCIP_CALL_ABORT(SCIPsetRealParam(s,"limits/time",60));
   SCIP_CALL_ABORT(SCIPsetIntParam(s,"presolving/maxrounds",0));
   SCIP_CALL_ABORT(SCIPsetHeuristics(s,SCIP_PARAMSETTING_OFF,TRUE));
   SCIP_CALL_ABORT(SCIPsetSeparating(s,SCIP_PARAMSETTING_OFF,TRUE));
   SCIP_CALL_ABORT(SCIPsetIntParam(s,"separating/sharedscalar/freq",0));
   SCIP_CALL_ABORT(SCIPsetBoolParam(s,"separating/sharedscalar/enabled",TRUE));
   SCIP_CALL_ABORT(SCIPreadProb(s,path,NULL));
   for(i=0;i<SCIPgetNOrigVars(s);++i) SCIP_CALL_ABORT(SCIPchgVarObj(s,SCIPgetOrigVars(s)[i],0));
   for(i=0;i<3;++i)
   {
      char name[16];snprintf(name,sizeof(name),"flatz%d",i);
      SCIP_CALL_ABORT(SCIPcreateVarBasic(s,&z[i],name,0,1,1,SCIP_VARTYPE_BINARY));
      SCIP_CALL_ABORT(SCIPaddVar(s,z[i]));
   }
   for(i=0;i<3;++i)
   {
      SCIP_VAR* pair[2]={z[i],z[(i+1)%3]};
      SCIP_CALL_ABORT(SCIPcreateConsBasicLinear(s,&c,"triangle",2,pair,one,1,SCIPinfinity(s)));
      SCIP_CALL_ABORT(SCIPaddCons(s,c));SCIP_CALL_ABORT(SCIPreleaseCons(s,&c));
   }
   SCIP_CALL_ABORT(SCIPsolve(s));d=SCIPsepaGetData(SCIPfindSepa(s,"sharedscalar"));
   assert(d->submitted>0 && d->batches==3 && d->stopped && strcmp(d->reason,"stagnation")==0);checks+=4;
   for(i=0;i<3;++i) SCIP_CALL_ABORT(SCIPreleaseVar(s,&z[i]));
   SCIP_CALL_ABORT(SCIPfree(&s));assert(BMSgetMemoryUsed()==0);
}
int main(int argc, char** argv)
{
   numerical(); budgets(); exact_refusal(); stored_rows(); original_model();
   if(argc==3) {request_identity(argv[1]);flat_integration(argv[2]);}
   printf("PASS %d shared-scalar assertions\n",checks);
   return 0;
}
