/* Native accepted points must survive every onehotfloor publication. */
#include "include/scip_test.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_var.h"
#include "scip/expr_sum.h"
#include "scip/expr_product.h"
#include <vector>
#include <initializer_list>

static void acceptedPoint(bool noise)
{
   SCIP* s=nullptr;
   SCIP_CALL( SCIPcreate(&s) );
   SCIP_CALL( SCIPincludeDefaultPlugins(s) );
   SCIP_CALL( SCIPcreateProbBasic(s,"source_acceptance") );
   SCIP_CALL( SCIPsetPresolving(s,SCIP_PARAMSETTING_OFF,TRUE) );
   SCIP_CALL( SCIPsetHeuristics(s,SCIP_PARAMSETTING_OFF,TRUE) );
   SCIP_CALL( SCIPsetBoolParam(s,"presolving/onehotfloor/enabled",TRUE) );
   SCIP_CALL( SCIPsetIntParam(s,"presolving/onehotfloor/maxrounds",1) );
   SCIP_CALL( SCIPsetIntParam(s,"presolving/maxrounds",1) );
   SCIP_CALL( SCIPsetLongintParam(s,"limits/nodes",0) );
   SCIP_CALL( SCIPsetRealParam(s,"limits/time",20) );
   if(noise) {
      SCIP_CALL( SCIPsetRealParam(s,"numerics/feastol",1e-17) );
      SCIP_CALL( SCIPsetBoolParam(s,"constraints/linear/checkrelmaxabs",TRUE) );
   }
   SCIP_VAR* x[5]; SCIP_EXPR* v[5]; std::vector<SCIP_EXPR*> nodes;
   const char* names[]={"a","b","c","d","z"};
   for(int i=0;i<5;++i) {
      SCIP_CALL( SCIPcreateVarBasic(s,&x[i],names[i],i==4?-SCIPinfinity(s):0,i==4?SCIPinfinity(s):1,
         i==4, i==4?SCIP_VARTYPE_CONTINUOUS:SCIP_VARTYPE_BINARY) );
      SCIP_CALL( SCIPaddVar(s,x[i]) );
      SCIP_CALL( SCIPcreateExprVar(s,&v[i],x[i],nullptr,nullptr) );nodes.push_back(v[i]);
   }
   const int indices[4][2]={{0,1},{2,3},{0,2},{1,3}};
   for(int k=0;k<4;++k) {
      SCIP_VAR* vars[]={x[indices[k][0]],x[indices[k][1]]};
      double cap=noise && k>=2?1125899906842624.0:1;
      double coefficients[]={k<2?1:cap,1};SCIP_CONS* row=nullptr;
      SCIP_CALL( SCIPcreateConsBasicLinear(s,&row,"row",2,vars,coefficients,k<2?1:-SCIPinfinity(s),cap) );
      SCIP_CALL( SCIPaddCons(s,row) );SCIP_CALL( SCIPreleaseCons(s,&row) );
   }
   auto sum=[&](std::initializer_list<SCIP_EXPR*> children,std::initializer_list<double> coefficients) {
      std::vector<SCIP_EXPR*> c(children);std::vector<double> a(coefficients);SCIP_EXPR* e=nullptr;
      SCIP_CALL( SCIPcreateExprSum(s,&e,int(c.size()),c.data(),a.empty()?nullptr:a.data(),0,nullptr,nullptr) );
      nodes.push_back(e);return e;
   };
   auto product=[&](SCIP_EXPR* a,SCIP_EXPR* b) {
      SCIP_EXPR* c[]={a,b};SCIP_EXPR* e=nullptr;
      SCIP_CALL( SCIPcreateExprProduct(s,&e,2,c,1,nullptr,nullptr) );nodes.push_back(e);return e;
   };
   auto ac=product(v[0],v[2]), ad=product(v[0],v[3]), bc=product(v[1],v[2]), bd=product(v[1],v[3]);
   auto grouped=product(sum({v[0],v[1]},{}),sum({v[2],v[3]},{}));
   auto expanded=sum({sum({ac,ad},{}),sum({bc,bd},{})},{});
   const double A=4503599627370495.0;
   auto root=noise?sum({ad,bc,v[4]},{1,1,-1}):sum({ad,bc,grouped,expanded,v[4]},{1,1,A,-A,-1});
   SCIP_CONS* cost=nullptr;
   SCIP_CALL( SCIPcreateConsBasicNonlinear(s,&cost,"cost",root,-SCIPinfinity(s),0) );
   SCIP_CALL( SCIPaddCons(s,cost) );SCIP_CALL( SCIPreleaseCons(s,&cost) );
   const double r=5.713745924566696e-7, t=7.812407764289671e-7;
   double point[]={1-r,r,t,1-t,.25};
   if(noise) {point[0]=point[2]=1;point[1]=point[3]=point[4]=0;}
   SCIP_SOL* solution=nullptr;SCIP_Bool feasible=FALSE;
   SCIP_CALL( SCIPcreateOrigSol(s,&solution,nullptr) );
   for(int i=0;i<5;++i)SCIP_CALL( SCIPsetSolVal(s,solution,x[i],point[i]) );
   SCIP_CALL( SCIPcheckSolOrig(s,solution,&feasible,FALSE,TRUE) );
   cr_assert(feasible,"the regression point must be accepted by the native original checker");
   SCIP_CALL( SCIPfreeSol(s,&solution) );
   SCIP_CALL( SCIPpresolve(s) );SCIP_VAR* z=nullptr;
   SCIP_CALL( SCIPgetTransformedVar(s,x[4],&z) );
   cr_assert(SCIPvarGetLbGlobal(z)<=point[4]);
   cr_assert(SCIPgetDualbound(s)<=point[4]);
   cr_assert_eq(SCIPpresolGetNChgBds(SCIPfindPresol(s,"onehotfloor")),0);
   for(auto& e:nodes)SCIP_CALL( SCIPreleaseExpr(s,&e) );
   for(auto& variable:x)SCIP_CALL( SCIPreleaseVar(s,&variable) );
   SCIP_CALL( SCIPfree(&s) );
   cr_assert_eq(BMSgetMemoryUsed(),0);
}
Test(onehot_source, noise_branch) { acceptedPoint(true); }
Test(onehot_source, nested_cancellation) { acceptedPoint(false); }
