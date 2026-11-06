/* Native regression checks without the optional Criterion dependency.
 * Run with run_allocation_projection.py and an existing CMake core build.
 */
#include "scip/scipdefplugins.h"
#include "scip/nlhdlr_perspective.c"
SCIP_RETCODE TESTscipSetStage(SCIP* scip, SCIP_STAGE stage, SCIP_Bool enableNLP);
void TESTsetTestfilename(char* filename, const char* file, const char* testfile);
#include "include/scip_test.c"
#include <stdio.h>
#include <stdlib.h>

#define CHECK(c) do { if( !(c) ) { fprintf(stderr,"check failed at %s:%d: %s\n",__FILE__,__LINE__,#c); exit(1); } } while(0)
#define CALL(c) CHECK((c)==SCIP_OKAY)

int main(void)
{
   SCIP* scip;
   SCIP_CONSHDLR* conshdlr;
   SCIP_VAR* x; SCIP_VAR* z; SCIP_VAR* w;
   SCIP_VAR* tx; SCIP_VAR* tz; SCIP_VAR* tw;
   SCIP_CONS* link; SCIP_CONS* cost;
   SCIP_CONS* translink;
   SCIP_NLHDLRDATA* data;
   SCIP_SOL* sol;
   ONLYCAND cand;
   SCIP_RESULT result;
   SCIP_Real cap;
   int k;
   const SCIP_Real prices[] = {1e-12,1e-5,0.5,1.0,2.0,1024.0};
   CALL(SCIPcreate(&scip)); CALL(SCIPincludeDefaultPlugins(scip)); CALL(SCIPcreateProbBasic(scip,"allocation_projection"));
   CALL(SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE)); CALL(SCIPsetPresolving(scip,SCIP_PARAMSETTING_OFF,TRUE));
   CALL(SCIPcreateVarBasic(scip,&x,"x",0,2,-0.5,SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPcreateVarBasic(scip,&z,"z",0,1,0.1,SCIP_VARTYPE_BINARY));
   CALL(SCIPcreateVarBasic(scip,&w,"w",0,SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(scip,x)); CALL(SCIPaddVar(scip,z)); CALL(SCIPaddVar(scip,w));
   { SCIP_VAR* vars[]={x,z}; SCIP_Real vals[]={1,-2};
     CALL(SCIPcreateConsBasicLinear(scip,&link,"link",2,vars,vals,-SCIPinfinity(scip),0)); }
   CALL(SCIPaddCons(scip,link));
   { SCIP_Real lin=-1,quad=1;
     CALL(SCIPcreateConsBasicQuadraticNonlinear(scip,&cost,"cost",1,&w,&lin,1,&x,&x,&quad,-SCIPinfinity(scip),0));
     CALL(SCIPaddCons(scip,cost)); CALL(SCIPreleaseCons(scip,&cost)); }

   CALL(TESTscipSetStage(scip,SCIP_STAGE_SOLVING,FALSE));
   CHECK(onlySourceLink(scip,link,&tx,&tz,&cap)); CHECK(cap==2);
   CALL(SCIPgetTransformedVar(scip,w,&tw)); CALL(SCIPgetTransformedCons(scip,link,&translink));
   conshdlr=SCIPfindConshdlr(scip,"nonlinear");
   cand.x=tx; cand.z=tz; cand.w=tw; cand.cap=2; cand.owner=translink;
   for(k=0;k<6;++k)
   {
      SCIP_ROW* row; SCIP_Real rhs; SCIP_Real a=0,b=0; int i,j;
      CALL(SCIPcreateEmptyRowConshdlr(scip,&row,conshdlr,"stored",-SCIPinfinity(scip),0,FALSE,FALSE,TRUE));
      CALL(SCIPcacheRowExtensions(scip,row));
      CALL(SCIPaddVarToRow(scip,row,tx,2*prices[k]));
      CALL(SCIPaddVarToRow(scip,row,tz,-prices[k]*prices[k]));
      CALL(SCIPaddVarToRow(scip,row,tw,-1)); CALL(SCIPflushRowExtensions(scip,row));
      if( !onlyCertifyRow(scip,row,&cand,1e-6,7e-6,1e-6,&rhs) )
      { CALL(SCIPprintRow(scip,row,NULL)); CHECK(FALSE); }
      for(i=0;i<SCIProwGetNNonz(row);++i)
      {
         SCIP_VAR* v=SCIPcolGetVar(SCIProwGetCols(row)[i]);
         if(v==tx)a=SCIProwGetVals(row)[i];
         if(v==tz)b=SCIProwGetVals(row)[i];
      }
      for(i=0;i<2;++i)for(j=-1;j<=1;++j)
      {
         long double zz=i+j*1e-6L;
         long double xx=i ? (long double)a/2 : 7e-6L;
         long double ww=xx*xx-1e-6L;
         CHECK((long double)a*xx+(long double)b*zz-ww<=(long double)rhs+1e-18L*(1+rhs));
      }
      CALL(SCIPreleaseRow(scip,&row));
   }
   { SCIP_ROW* row; SCIP_Real rhs;
     CALL(SCIPcreateEmptyRowConshdlr(scip,&row,conshdlr,"changed_carrier",-SCIPinfinity(scip),0,FALSE,FALSE,TRUE));
     CALL(SCIPaddVarToRow(scip,row,tw,-0.75));
     CHECK(!onlyCertifyRow(scip,row,&cand,1e-6,7e-6,1e-6,&rhs));
     CALL(SCIPreleaseRow(scip,&row)); }
   /* Directly exercise the missed violation at an ordinary-square-feasible point. */
   data=SCIPnlhdlrGetData(SCIPfindNlhdlrNonlinear(conshdlr,"perspective"));
   CALL(SCIPsetBoolParam(scip,"nlhdlr/perspective/separateonly",TRUE));
   data->onlyrun=SCIPgetNRuns(scip); data->onlynode=-1;
   CALL(SCIPallocBlockMemoryArray(scip,&data->onlycands,1));
   data->onlysize=1; data->nonly=1; data->onlymaxcands=1; data->onlycands[0]=cand;
   CALL(SCIPcaptureVar(scip,tx)); CALL(SCIPcaptureVar(scip,tz)); CALL(SCIPcaptureVar(scip,tw));
   CALL(SCIPcaptureCons(scip,translink));
   CALL(SCIPcreateSol(scip,&sol,NULL)); CALL(SCIPsetSolVal(scip,sol,tx,.5));
   CALL(SCIPsetSolVal(scip,sol,tz,.5)); CALL(SCIPsetSolVal(scip,sol,tw,.25));
   result=SCIP_DIDNOTFIND; CALL(SCIPseparatePerspectiveOnly(scip,conshdlr,NULL,0,sol,&result));
   CHECK(result==SCIP_SEPARATED); CHECK(data->onlyrows==1);
   data->onlypasses=ONLY_ROOT_PASSES;
   result=SCIP_DIDNOTFIND; CALL(SCIPseparatePerspectiveOnly(scip,conshdlr,NULL,0,sol,&result));
   CHECK(result==SCIP_DIDNOTFIND && data->onlypasslimit==1);
   CALL(SCIPfreeSol(scip,&sol)); CALL(SCIPreleaseCons(scip,&link));
   CALL(SCIPreleaseVar(scip,&x)); CALL(SCIPreleaseVar(scip,&z)); CALL(SCIPreleaseVar(scip,&w));
   CALL(SCIPfree(&scip));
   CHECK(BMSgetMemoryUsed()==0);
   puts("allocation projection native row, source-link and perspective-only checks passed");
   return 0;
}
