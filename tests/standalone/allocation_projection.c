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
   SCIP_VAR* x; SCIP_VAR* z; SCIP_VAR* w; SCIP_VAR* implied;
   SCIP_CONS* impliedlink; SCIP_CONS* mutablelink;
   SCIP_CONS* originalcost; SCIP_CONS* othercost; SCIP_CONS* crosscost;
   SCIP_VAR* alias;
   SCIP_Bool impliedempty;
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
   CALL(SCIPcreateVarBasic(scip,&x,"x",0,1024,-0.5,SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPcreateVarBasic(scip,&z,"z",0,1,0.1,SCIP_VARTYPE_BINARY));
   CALL(SCIPcreateVarBasic(scip,&w,"w",0,SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(scip,x)); CALL(SCIPaddVar(scip,z)); CALL(SCIPaddVar(scip,w));
   { SCIP_VAR* vars[]={x,z}; SCIP_Real vals[]={1,-1024};
     CALL(SCIPcreateConsBasicLinear(scip,&link,"link",2,vars,vals,-SCIPinfinity(scip),0)); }
   CALL(SCIPaddCons(scip,link));
   { SCIP_Real lin=-1,quad=1;
     CALL(SCIPcreateConsBasicQuadraticNonlinear(scip,&cost,"cost",1,&w,&lin,1,&x,&x,&quad,-SCIPinfinity(scip),0));
     CALL(SCIPaddCons(scip,cost)); originalcost=cost; CALL(SCIPreleaseCons(scip,&cost)); }

   CALL(SCIPcreateVarBasic(scip,&implied,"implied",0,1,0,SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(scip,implied));
   CALL(SCIPchgVarImplType(scip,implied,SCIP_IMPLINTTYPE_WEAK,&impliedempty));
   { SCIP_VAR* vars[]={x,implied}; SCIP_Real vals[]={1,-1};
     CALL(SCIPcreateConsBasicLinear(scip,&impliedlink,"impliedlink",2,vars,vals,-SCIPinfinity(scip),0)); }
   { SCIP_VAR* vars[]={x,z}; SCIP_Real vals[]={1,-1024};
     CALL(SCIPcreateConsLinear(scip,&mutablelink,"mutablelink",2,vars,vals,-SCIPinfinity(scip),0,
        TRUE,TRUE,TRUE,TRUE,TRUE,FALSE,TRUE,FALSE,FALSE,FALSE)); }
   CALL(SCIPcreateVarBasic(scip,&alias,"alias",0,1024,0,SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(scip,alias));
   { SCIP_Real lin=-1,quad=1;
     CALL(SCIPcreateConsBasicQuadraticNonlinear(scip,&othercost,"othercost",1,&w,&lin,1,&alias,&alias,&quad,-SCIPinfinity(scip),0));
     CALL(SCIPcreateConsBasicQuadraticNonlinear(scip,&crosscost,"crosscost",1,&w,&lin,1,&x,&alias,&quad,-SCIPinfinity(scip),0)); }
   CALL(TESTscipSetStage(scip,SCIP_STAGE_SOLVING,FALSE));
   {
      SCIP_CONS* currentcost;
      SCIP_Bool valid;
      int work=0;
      CALL(SCIPgetTransformedCons(scip,originalcost,&currentcost));
      CHECK(onlyCost(scip,currentcost));
      CALL(onlySourceCostMatch(scip,originalcost,currentcost,&work,&valid)); CHECK(valid);
      CALL(onlySourceCostMatch(scip,othercost,currentcost,&work,&valid)); CHECK(!valid);
      CALL(onlySourceCostMatch(scip,crosscost,currentcost,&work,&valid)); CHECK(!valid);
   }
   CALL(SCIPreleaseCons(scip,&othercost)); CALL(SCIPreleaseCons(scip,&crosscost));
   CALL(SCIPreleaseVar(scip,&alias));
   CHECK(SCIPconsIsModifiable(mutablelink));
   CHECK(!onlySourceLink(scip,mutablelink,&tx,&tz,&cap));
   CALL(SCIPreleaseCons(scip,&mutablelink));
   CHECK(SCIPvarIsBinary(implied));
   CHECK(!onlySourceLink(scip,impliedlink,&tx,&tz,&cap));
   CALL(SCIPreleaseCons(scip,&impliedlink)); CALL(SCIPreleaseVar(scip,&implied));
   CHECK(onlySourceLink(scip,link,&tx,&tz,&cap)); CHECK(cap==1024);
   CALL(SCIPgetTransformedVar(scip,w,&tw)); CALL(SCIPgetTransformedCons(scip,link,&translink));
   conshdlr=SCIPfindConshdlr(scip,"nonlinear");
   cand.sourceops=1; cand.x=tx; cand.z=tz; cand.w=tw; cand.cap=1024; cand.owner=translink;
   for(k=0;k<6;++k)
   {
      SCIP_ROW* row; SCIP_Real rhs; SCIP_Real a=0,b=0; int i,j;
      CALL(SCIPcreateEmptyRowConshdlr(scip,&row,conshdlr,"stored",-SCIPinfinity(scip),0,FALSE,FALSE,TRUE));
      CALL(SCIPcacheRowExtensions(scip,row));
      CALL(SCIPaddVarToRow(scip,row,tx,2*prices[k]));
      CALL(SCIPaddVarToRow(scip,row,tz,-prices[k]*prices[k]));
      CALL(SCIPaddVarToRow(scip,row,tw,-1)); CALL(SCIPflushRowExtensions(scip,row));
      if( !onlyCertifyRow(scip,row,&cand,1e-6,7e-6,1e-6,1.0,&rhs) )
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
     CHECK(!onlyCertifyRow(scip,row,&cand,1e-6,7e-6,1e-6,1.0,&rhs));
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
   /* An original point accepted at both the link and binary tolerances.
    * The unweakened large-coefficient cut rejects it; the published row must not.
    */
   {
      SCIP_SOL* near;
      SCIP_ROW* raw;
      SCIP_ROW* published;
      SCIP_Bool feasible;
      SCIP_Real eps=SCIPfeastol(scip);
      SCIP_Real nearz=0.9*eps;
      SCIP_Real nearx=1024*nearz+0.9*eps;
      CALL(SCIPsetSolVal(scip,sol,tx,128)); CALL(SCIPsetSolVal(scip,sol,tz,.5));
      CALL(SCIPsetSolVal(scip,sol,tw,128*128));
      result=SCIP_DIDNOTFIND; CALL(SCIPseparatePerspectiveOnly(scip,conshdlr,NULL,0,sol,&result));
      CHECK(result==SCIP_SEPARATED && data->onlyrows==2);
      published=SCIPgetCuts(scip)[SCIPgetNCuts(scip)-1];
      for( k=0; k<SCIProwGetNNonz(published); ++k )
         CHECK(REALABS(SCIProwGetVals(published)[k]) <= 2.0);
      CALL(SCIPcreateSol(scip,&near,NULL));
      CALL(SCIPsetSolVal(scip,near,tx,nearx)); CALL(SCIPsetSolVal(scip,near,tz,nearz));
      CALL(SCIPsetSolVal(scip,near,tw,nearx*nearx));
      CALL(SCIPcheckSolOrig(scip,near,&feasible,TRUE,TRUE)); CHECK(feasible);
      CALL(SCIPcreateEmptyRowConshdlr(scip,&raw,conshdlr,"unprotected",-SCIPinfinity(scip),0,FALSE,FALSE,TRUE));
      CALL(SCIPaddVarToRow(scip,raw,tx,512)); CALL(SCIPaddVarToRow(scip,raw,tz,-65536));
      CALL(SCIPaddVarToRow(scip,raw,tw,-1));
      CHECK(SCIPgetRowSolFeasibility(scip,raw,near)<-SCIPfeastol(scip));
      CHECK(SCIPgetRowSolFeasibility(scip,published,near)>=0);
      CALL(SCIPreleaseRow(scip,&raw)); CALL(SCIPfreeSol(scip,&near));
   }
   CHECK(!onlyInternalAux(tw));
   data->onlypasses=ONLY_ROOT_PASSES;
   result=SCIP_DIDNOTFIND; CALL(SCIPseparatePerspectiveOnly(scip,conshdlr,NULL,0,sol,&result));
   CHECK(result==SCIP_DIDNOTFIND && data->onlypasslimit==1);
   {
      int uses = SCIPvarGetNUses(tw);
      CALL(SCIPclearPerspectiveOnly(scip,conshdlr));
      CHECK(data->nonly == 0 && SCIPvarGetNUses(tw) == uses-1);
   }
   CALL(SCIPclearCuts(scip));
   CALL(SCIPfreeSol(scip,&sol)); CALL(SCIPreleaseCons(scip,&link));
   CALL(SCIPreleaseVar(scip,&x)); CALL(SCIPreleaseVar(scip,&z)); CALL(SCIPreleaseVar(scip,&w));
   CALL(SCIPfree(&scip));
   CHECK(BMSgetMemoryUsed()==0);
   puts("allocation projection native row, source-link and perspective-only checks passed");
   return 0;
}
