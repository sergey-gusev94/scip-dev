/* Source-tolerance regression. SPDX-License-Identifier: Apache-2.0 */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_sum.h"
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <boost/multiprecision/cpp_int.hpp>
using Q=boost::multiprecision::cpp_rational;
static SCIP_VAR* vars[5];
static SCIP_Bool checked=FALSE;
static int cancellation=0;
static SCIP_RETCODE verifyWitness(SCIP* scip,bool stored) {
   SCIP_SOL* sol=nullptr;SCIP_CALL(SCIPcreateOrigSol(scip,&sol,nullptr));
   const double regular[]={127.0-0.0001,127.0/128.0,0.0,1.0,0.0};
   const double off[]={0.0,0.6,0.0,0.0,0.0};
   const double packing[]={1.0,0.5,0.5,1.0,1.0};
   const double* values=(cancellation==1 || cancellation==3)?off:
      (cancellation==2 || cancellation==4)?packing:regular;
   for(int i=0;i<5;++i) {SCIP_CALL(SCIPsetSolVal(scip,sol,vars[i],values[i]));}
   SCIP_Bool feasible=FALSE;SCIP_CALL(SCIPcheckSolOrig(scip,sol,&feasible,TRUE,TRUE));
   std::printf("ORIGINAL_FEASIBLE=%d FEASTOL=%.17g\n",feasible,SCIPfeastol(scip));
   int rows=0;
   bool found=false;
   for(int i=0;stored && i<SCIPgetNCuts(scip);++i) {
      SCIP_ROW* row=SCIPgetCuts(scip)[i];
      if(std::strcmp(SCIProwGetName(row),"sharedservice")) continue;
      ++rows;
      Q exactactivity(SCIProwGetConstant(row));
      for(int j=0;j<SCIProwGetNNonz(row);++j)
         exactactivity+=Q(SCIProwGetVals(row)[j])*Q(SCIPgetSolVal(scip,sol,SCIPcolGetVar(SCIProwGetCols(row)[j])));
      double activity=exactactivity.convert_to<double>();
      if(exactactivity>Q(SCIProwGetRhs(row))) {
         std::printf("STORED_ROW_ACTIVITY=%.17g FEASIBILITY=%.17g\n",activity,SCIPgetRowSolFeasibility(scip,row,sol));
         SCIP_CALL(SCIPprintRow(scip,row,nullptr));found=true;
      }
   }
   std::printf("VIOLATED_SHARED_ROWS=%d\n",found);
   if(!feasible || found || (stored && cancellation==0 && rows==0) || (cancellation!=0 && rows!=0)) std::abort();
   SCIP_CALL(SCIPfreeSol(scip,&sol));return SCIP_OKAY;
}
static SCIP_DECL_SEPAEXECLP(probe) {
   *result=SCIP_DIDNOTRUN;
   if(!checked) { SCIP_CALL( verifyWitness(scip,true) );checked=TRUE; }
   return SCIP_OKAY;
}
static double scale=1;
int check() {
   SCIP* scip=nullptr;SCIP_CALL(SCIPcreate(&scip));SCIP_CALL(SCIPincludeDefaultPlugins(scip));SCIP_CALL(SCIPcreateProbBasic(scip,"tolerance"));
   const char* names[]={"s","t0","t1","y0","y1"};
   for(int i=0;i<5;++i) {
      SCIP_CALL(SCIPcreateVarBasic(scip,&vars[i],names[i],0.0,i==0?SCIPinfinity(scip):1.0,
         i==0?1.0:((cancellation==3 && i>=3)?-1.0:0.0),i<3?SCIP_VARTYPE_CONTINUOUS:SCIP_VARTYPE_BINARY));
      SCIP_CALL(SCIPaddVar(scip,vars[i]));
   }
   for(int i=0;i<2;++i) {
      SCIP_CONS* cons=nullptr;SCIP_VAR* vs[]={vars[1+i],vars[3+i]};SCIP_Real co[]={1,-1};
      if(cancellation==1) {
         char formula[256];std::snprintf(formula,sizeof(formula),
            "1152921504606846976*(1+8.6736173798840355e-19*(<t%d>-<y%d>))-1152921504606846976",i,i);
         SCIP_EXPR* expr=nullptr;SCIP_CALL(SCIPparseExpr(scip,&expr,formula,nullptr,nullptr,nullptr));
         SCIP_CALL(SCIPcreateConsBasicNonlinear(scip,&cons,"off-cancel",expr,-SCIPinfinity(scip),0));
         SCIP_CALL(SCIPreleaseExpr(scip,&expr));
      } else if(cancellation==3) {
         SCIP_VAR* repeated[]={vars[1+i],vars[1+i],vars[1+i],vars[3+i]};
         SCIP_Real coefficients[]={0x1p60,1.0,-0x1p60,-1.0};
         SCIP_CALL(SCIPcreateConsBasicLinear(scip,&cons,"off-duplicate",4,repeated,coefficients,-SCIPinfinity(scip),0));
      } else {SCIP_CALL(SCIPcreateConsBasicLinear(scip,&cons,"off",2,vs,co,-SCIPinfinity(scip),0));}
      SCIP_CALL(SCIPaddCons(scip,cons));SCIP_CALL(SCIPreleaseCons(scip,&cons));
      const char* formula=(cancellation==1 || cancellation==3)?
         (i==0?"<s>*<t0>+<t0>*<y0>-<s>*<y0>":"<s>*<t1>+<t1>*<y1>-<s>*<y1>"):
         (i==0?"<s>*<t0>+<t0>-<s>":"<s>*<t1>+<t1>-<s>");
      SCIP_EXPR* e=nullptr;SCIP_CALL(SCIPparseExpr(scip,&e,formula,nullptr,nullptr,nullptr));
      SCIP_EXPR* scaled=nullptr;SCIP_CALL(SCIPcreateExprSum(scip,&scaled,1,&e,&scale,0,nullptr,nullptr));
      SCIP_CALL(SCIPcreateConsBasicNonlinear(scip,&cons,"capacity",scaled,-SCIPinfinity(scip),0));SCIP_CALL(SCIPaddCons(scip,cons));SCIP_CALL(SCIPreleaseCons(scip,&cons));SCIP_CALL(SCIPreleaseExpr(scip,&scaled));SCIP_CALL(SCIPreleaseExpr(scip,&e));
   }
   {
      SCIP_CONS* cons=nullptr;SCIP_VAR* vs[]={vars[3],vars[4]};SCIP_Real co[]={1,1};
      if(cancellation==2) {
         SCIP_EXPR* expr=nullptr;
         SCIP_CALL(SCIPparseExpr(scip,&expr,"1152921504606846976*(1+8.6736173798840355e-19*(<y0>+<y1>))-1152921504606846976",nullptr,nullptr,nullptr));
         SCIP_CALL(SCIPcreateConsBasicNonlinear(scip,&cons,"packing-cancel",expr,-SCIPinfinity(scip),1));
         SCIP_CALL(SCIPreleaseExpr(scip,&expr));
      } else if(cancellation==4) {
         SCIP_VAR* repeated[]={vars[3],vars[3],vars[4],vars[3]};
         SCIP_Real coefficients[]={0x1p60,1.0,1.0,-0x1p60};
         SCIP_CALL(SCIPcreateConsBasicLinear(scip,&cons,"packing-duplicate",4,repeated,coefficients,-SCIPinfinity(scip),1));
      } else {SCIP_CALL(SCIPcreateConsBasicLinear(scip,&cons,"packing",2,vs,co,-SCIPinfinity(scip),1));}
      SCIP_CALL(SCIPaddCons(scip,cons));SCIP_CALL(SCIPreleaseCons(scip,&cons));
      SCIP_VAR* ts[]={vars[1],vars[2]};
      SCIP_CALL(SCIPcreateConsBasicLinear(scip,&cons,"demand",2,ts,co,0.53,SCIPinfinity(scip)));SCIP_CALL(SCIPaddCons(scip,cons));SCIP_CALL(SCIPreleaseCons(scip,&cons));
   }
   SCIP_SEPA* sep=nullptr;SCIP_CALL(SCIPincludeSepaBasic(scip,&sep,"toleranceprobe","probe",99999,0,1.0,FALSE,FALSE,probe,nullptr,nullptr));
   // This regression exercises the available broad mode explicitly.
   SCIP_CALL(SCIPsetBoolParam(scip,"separating/sharedservice/conditionalonly",FALSE));
   SCIP_CALL(SCIPsetBoolParam(scip,"separating/sharedservice/enabled",TRUE));SCIP_CALL(SCIPsetIntParam(scip,"presolving/maxrounds",0));SCIP_CALL(SCIPsetIntParam(scip,"display/verblevel",0));SCIP_CALL(SCIPsetLongintParam(scip,"limits/nodes",1));SCIP_CALL(SCIPsetRealParam(scip,"limits/time",15));SCIP_CALL(SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE));
   SCIP_CALL(SCIPsolve(scip));
   if(cancellation!=0) {
      SCIP_CALL( verifyWitness(scip,false) );
      if(SCIPsepaGetNCutsFound(SCIPfindSepa(scip,"sharedservice"))!=0) std::abort();
   } else if(!checked) std::abort();
   for(auto& var:vars){SCIP_CALL(SCIPreleaseVar(scip,&var));}SCIP_CALL(SCIPfree(&scip));return 0;
}

int main() {
   check();checked=FALSE;scale=0.001;check();
   for(cancellation=1;cancellation<=4;++cancellation) {checked=FALSE;scale=1;check();}
   return 0;
}
