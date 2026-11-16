/* Standalone feature checks; no Criterion/GMP build is required.
 * Build target: unittest-exclusive-regions. Run through agent-tools/solver.sh. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_var.h"
#include "scip/expr_sum.h"
#include "scip/expr_pow.h"
#include "scip/pub_message.h"
#include "scip/exclusive_regions.hpp"
#include <iostream>
#include <cstdio>
#include <stdexcept>
#include <string>
using namespace exclusive_regions;
static void verify(bool ok) { if(!ok)throw std::runtime_error("feature contract failed"); }
static void call(SCIP_RETCODE code) { if(code!=SCIP_OKAY)throw std::runtime_error("SCIP API failure"); }
static void row(SCIP*s,const char*name,std::vector<SCIP_VAR*>vars,std::vector<double>coef,double lo,double hi) {
   SCIP_CONS*c=nullptr;call(SCIPcreateConsBasicLinear(s,&c,name,static_cast<int>(vars.size()),vars.data(),coef.data(),lo,hi));call(SCIPaddCons(s,c));call(SCIPreleaseCons(s,&c));
}
static SCIP_VAR* variable(SCIP*s,const char*name,SCIP_VARTYPE type,double upper,double obj=0) {
   SCIP_VAR*v=nullptr;call(SCIPcreateVarBasic(s,&v,name,0,upper,obj,type));call(SCIPaddVar(s,v));return v;
}
static SCIP_DECL_MESSAGEINFO(collect_message) {
   (void)file;
   if(msg)*reinterpret_cast<std::string*>(SCIPmessagehdlrGetData(messagehdlr))+=msg;
}
static void rejected_dense_equality(bool grid) {
   SCIP*s=nullptr;call(SCIPcreate(&s));call(SCIPincludeDefaultPlugins(s));call(SCIPcreateProbBasic(s,"dense equality budget"));
   std::string messages;SCIP_MESSAGEHDLR*handler=nullptr;
   call(SCIPmessagehdlrCreate(&handler,FALSE,nullptr,FALSE,collect_message,collect_message,collect_message,nullptr,reinterpret_cast<SCIP_MESSAGEHDLRDATA*>(&messages)));
   call(SCIPsetMessagehdlr(s,handler));call(SCIPmessagehdlrRelease(&handler));
   call(SCIPsetIntParam(s,"presolving/maxrounds",0));call(SCIPsetIntParam(s,"misc/usesymmetry",0));
   call(SCIPsetHeuristics(s,SCIP_PARAMSETTING_OFF,TRUE));call(SCIPsetSeparating(s,SCIP_PARAMSETTING_OFF,TRUE));
   call(SCIPsetBoolParam(s,"presolving/exclusiveregions/enabled",TRUE));
   call(SCIPsetRealParam(s,"limits/time",10));call(SCIPsetLongintParam(s,"limits/nodes",1));
   std::vector<SCIP_VAR*> all,continuous;std::vector<double>coefficients;
   for(int j=0;j<5000;++j) {
      SCIP_VAR*v=nullptr;call(SCIPcreateVarBasic(s,&v,"continuous",-1,1,0,SCIP_VARTYPE_CONTINUOUS));call(SCIPaddVar(s,v));
      all.push_back(v);continuous.push_back(v);coefficients.push_back(1);
   }
   row(s,"dense equality",continuous,coefficients,0,0);
   if(grid) {
      SCIP_VAR*z[2][3];
      for(int i=0;i<2;++i) {
         for(int a=0;a<3;++a) {z[i][a]=variable(s,"selector",SCIP_VARTYPE_BINARY,1);all.push_back(z[i][a]);}
         row(s,"one hot",{z[i][0],z[i][1],z[i][2]},{1,1,1},1,1);
      }
      for(int a=0;a<3;++a)row(s,"capacity",{z[0][a],z[1][a]},{1,1},-SCIPinfinity(s),1);
   } else all.push_back(variable(s,"selector",SCIP_VARTYPE_BINARY,1));
   call(SCIPsolve(s));
   std::string prefix="[feature] name=exclusive-region-points applicable=0 acted=0 seconds=";
   size_t marker=messages.find(prefix);verify(marker!=std::string::npos);
   double seconds=std::stod(messages.substr(marker+prefix.size()));
   // The allocation is 0.1 s. Allow scheduling/primitive slack, while catching
   // the former unpolled quadratic scan (about 1.7 s on this fixture).
   verify(seconds<0.3);
   verify(messages.find("refusal=work/deadline")!=std::string::npos ||
      messages.find(grid?"refusal=complete selected ball grid":"refusal=nonempty exclusive grid")!=std::string::npos);
   int restarts=0;call(SCIPgetIntParam(s,"presolving/maxrestarts",&restarts));verify(restarts==-1);
   std::printf("dense equality refusal grid=%d seconds=%.9f\n",grid?1:0,seconds);
   for(SCIP_VAR*v:all)call(SCIPreleaseVar(s,&v));call(SCIPfree(&s));
}
static void model(bool enabled,bool scaled,bool aggregated,double weight=1,double offset=0,bool contradict=false,bool lower=false,bool dynamic=false,bool overflow=false) {
   SCIP*s=nullptr;call(SCIPcreate(&s));call(SCIPincludeDefaultPlugins(s));call(SCIPcreateProbBasic(s,"region certificate contract"));
   call(SCIPsetIntParam(s,"display/verblevel",0));call(SCIPsetIntParam(s,"presolving/maxrounds",aggregated?-1:0));
   call(SCIPsetHeuristics(s,SCIP_PARAMSETTING_OFF,TRUE));call(SCIPsetSeparating(s,SCIP_PARAMSETTING_OFF,TRUE));call(SCIPsetLongintParam(s,"limits/nodes",1));call(SCIPsetRealParam(s,"limits/time",10));
   call(SCIPsetBoolParam(s,"presolving/exclusiveregions/enabled",enabled));
   call(SCIPaddOrigObjoffset(s,offset));
   SCIP_VAR*x[2],*z[2][3];std::vector<SCIP_VAR*> all;
   for(int i=0;i<2;++i) {char name[32];std::snprintf(name,sizeof(name),"position_%d",i);x[i]=variable(s,name,SCIP_VARTYPE_CONTINUOUS,10);all.push_back(x[i]);
      for(int a=0;a<3;++a) {std::snprintf(name,sizeof(name),"assignment_%d_%d",i,a);z[i][a]=variable(s,name,SCIP_VARTYPE_BINARY,1);all.push_back(z[i][a]);}
      double factor=scaled?2.:1.;row(s,"one hot",{z[i][0],z[i][1],z[i][2]},{factor,factor,factor},factor,factor);
   }
   for(int a=0;a<3;++a)row(s,"capacity",{z[0][a],z[1][a]},{1,1},-SCIPinfinity(s),1);
   SCIP_VAR*t=variable(s,"distance",SCIP_VARTYPE_CONTINUOUS,10,weight);all.push_back(t);
   row(s,"positive epigraph",{x[0],x[1],t},{1,-1,-1},-SCIPinfinity(s),0);
   row(s,"negative epigraph",{x[0],x[1],t},{-1,1,-1},-SCIPinfinity(s),0);
   if(aggregated) {
      SCIP_VAR*alias=variable(s,"carrier alias",SCIP_VARTYPE_CONTINUOUS,20);all.push_back(alias);
      row(s,"aggregated carrier",{alias,t},{1,-2},0,0);
   }
   const double centers[3]={2,5,9};
   for(int i=0;i<2;++i)for(int a=0;a<3;++a) {
      SCIP_EXPR *v=nullptr,*shift=nullptr,*square=nullptr,*y=nullptr,*body=nullptr;SCIP_CONS*c=nullptr;
      call(SCIPcreateExprVar(s,&v,x[i],nullptr,nullptr));double unit=1;
      call(SCIPcreateExprSum(s,&shift,1,&v,&unit,-centers[a],nullptr,nullptr));call(SCIPcreateExprPow(s,&square,shift,2,nullptr,nullptr));
      call(SCIPcreateExprVar(s,&y,z[i][a],nullptr,nullptr));SCIP_EXPR*children[2]={square,y};double coeff[2]={1,200};
      if(lower){coeff[0]=-1;coeff[1]=-200;}
      call(SCIPcreateExprSum(s,&body,2,children,coeff,0,nullptr,nullptr));
      call(SCIPcreateConsBasicNonlinear(s,&c,"selected ball",body,lower?-201:-SCIPinfinity(s),lower?SCIPinfinity(s):201));
      if(dynamic)call(SCIPsetConsDynamic(s,c,TRUE));
      call(SCIPaddCons(s,c));call(SCIPreleaseCons(s,&c));
      for(SCIP_EXPR**e:{&body,&y,&square,&shift,&v})call(SCIPreleaseExpr(s,e));
   }
   call(SCIPsolve(s));
   // A valid tolerance-paid floor stays below the exact optimum 1.
   double bound=SCIPgetDualbound(s);verify(!std::isfinite(bound) || bound<=weight+offset+1e-9);
   if(enabled && !aggregated && !dynamic && !overflow) {
      verify(bound>.9*weight+offset);
      int restarts=-1;call(SCIPgetIntParam(s,"presolving/maxrestarts",&restarts));verify(restarts==0);
      // An accepted point outside the exact selected balls must remain above
      // the paid floor. This tests the native row check, not just the formula.
      SCIP_SOL*sol=nullptr;call(SCIPcreateSol(s,&sol,nullptr));
      for(SCIP_VAR*v:all)call(SCIPsetSolVal(s,sol,v,0));
      call(SCIPsetSolVal(s,sol,x[0],3+1e-7));call(SCIPsetSolVal(s,sol,x[1],4-1e-7));
      call(SCIPsetSolVal(s,sol,z[0][0],1));call(SCIPsetSolVal(s,sol,z[1][1],1));
      call(SCIPsetSolVal(s,sol,t,1-2e-7));
      SCIP_Bool feasible=FALSE;call(SCIPcheckSol(s,sol,FALSE,TRUE,TRUE,TRUE,TRUE,&feasible));
      verify(feasible && bound<=SCIPgetSolOrigObj(s,sol));call(SCIPfreeSol(s,&sol));
      if(contradict) {
         // Deliberately bypass feasibility with the unchecked native admission
         // API. A later contradiction must fail, never produce a claimed solve.
         call(SCIPcreateSol(s,&sol,nullptr));for(SCIP_VAR*v:all)call(SCIPsetSolVal(s,sol,v,0));
         SCIP_Bool stored=FALSE;SCIP_RETCODE code=SCIPaddSol(s,sol,&stored);
         verify(code==SCIP_INVALIDDATA);call(SCIPfreeSol(s,&sol));
      }
      call(SCIPfreeTransform(s));call(SCIPgetIntParam(s,"presolving/maxrestarts",&restarts));verify(restarts==-1);
   }
   if(dynamic || overflow){int restarts=0;call(SCIPgetIntParam(s,"presolving/maxrestarts",&restarts));verify(restarts==-1);}
   for(SCIP_VAR*v:all)call(SCIPreleaseVar(s,&v));call(SCIPfree(&s));
}
int main() {
   verify(Q(0.1)*10!=1);verify(floorint(Q(-3)/2)==-2);
   Q q=Q(7)/13,root=sqrtup(q);verify(root*root>=q);
   SCIP*comparison=nullptr;call(SCIPcreate(&comparison));
   for(double side:{-10000.,-1.,0.,1.,10000.}) {
      double lo=side,hi=side+4*SCIPfeastol(comparison)*std::max(1.,std::abs(side));
      for(int j=0;j<80;++j){double mid=lo+(hi-lo)/2;if(mid==lo||mid==hi)break;if(SCIPisFeasLE(comparison,mid,side))lo=mid;else hi=mid;}
      verify(number(lo)-number(side)<=relative_allowance(number(side),number(SCIPfeastol(comparison))));
   }
   call(SCIPfree(&comparison));
   Work w(1);Ball a{{Q(0)},Q(1)},b{{Q(5)},Q(1)};Q value=pairfloor(a,b,{Q(2)},w);verify(value<=6 && value>Q(599999)/100000);
   bool invalid=false;try{pairfloor(Ball{{Q(0)},Q(-1)},b,{Q(1)},w);}catch(const Refusal&){invalid=true;}verify(invalid);
   std::vector<std::vector<Q>> cost(4,std::vector<Q>(4));for(int i=0;i<4;++i)for(int j=0;j<4;++j)cost[i][j]=std::abs(i-j);
   Cover full=subsetfloor(cost,2,w);verify(full.floor==1);
   Work interrupted(1);interrupted.count=1000000-100;
   Cover partial=subsetfloor(cost,2,interrupted);verify(partial.floor<=1 && partial.expansions<full.expansions);
   bool refused=false;try{subsetfloor(cost,5,w);}catch(const Refusal&){refused=true;}verify(refused);
   model(true,false,false);model(true,true,false);model(true,true,true);model(false,false,false);model(true,true,false,.25,7);
   model(true,false,false,1,0,true);
   model(true,false,false,1,0,false,true);
   model(true,false,false,1,0,false,false,true);
   model(true,false,false,1,1e20,false,false,false,true);
   rejected_dense_equality(false);rejected_dense_equality(true);
   std::puts("exclusive-region certificate and native row checks passed");return 0;
}
