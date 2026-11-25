/* Native accepted points must survive every onehotfloor publication. */
#include "include/scip_test.h"
#include "scip/scipdefplugins.h"
#include "scip/presol_onehotfloor.h"
#include "scip/solution_adoption.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_var.h"
#include "scip/expr_sum.h"
#include "scip/expr_product.h"
#include "scip/struct_scip.h"
#include "scip/struct_prob.h"
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <unistd.h>
#include <vector>
#include <initializer_list>

/* Copies SCIP's messages to a temporary log file and returns them. */
struct LogCapture
{
   char path[64]="/tmp/onehot-source-XXXXXX";
   explicit LogCapture(SCIP* s)
   {
      int fd=mkstemp(path);cr_assert(fd>=0);close(fd);
      SCIPsetMessagehdlrLogfile(s,path);
   }
   std::string text(SCIP* s)
   {
      SCIPsetMessagehdlrLogfile(s,nullptr);
      std::ifstream in(path);std::stringstream buffer;buffer<<in.rdbuf();
      unlink(path);
      return buffer.str();
   }
};

/* Adds a transformed objective offset, so the objective map is no longer the identity. */
static SCIP_DECL_PRESOLEXEC(addObjectiveOffset)
{
   SCIP_CALL( SCIPaddObjoffset(scip,1.0) );
   *result=SCIP_SUCCESS;
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXITPRE(submitBelowPublishedOptimum)
{
   SCIP_SOL* best=SCIPgetBestSol(scip);
   cr_assert_not_null(best);
   cr_assert_eq(SCIPgetSolOrigObj(scip,best),3.0);
   SCIP_SOL* crossing=nullptr;
   SCIP_CALL( SCIPcreateOrigSol(scip,&crossing,nullptr) );
   for(int j=0;j<SCIPgetNOrigVars(scip);++j)
   {
      SCIP_VAR* var=SCIPgetOrigVars(scip)[j];
      SCIP_CALL( SCIPsetSolVal(scip,crossing,var,SCIPgetSolVal(scip,best,var)-SCIPvarGetObj(var)) );
   }
   SCIP_Bool stored=FALSE;
   SCIP_CALL( SCIPaddSolFree(scip,&crossing,&stored) );
   cr_assert(stored);
   return SCIP_OKAY;
}

/* Stops the solve once the root LP is solved, so the open tree can be inspected. */
static SCIP_DECL_EVENTEXEC(stopAtRoot)
{
   SCIP_CALL( SCIPinterruptSolve(scip) );
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINITSOL(catchRoot)
{
   SCIP_CALL( SCIPcatchEvent(scip,SCIP_EVENTTYPE_FIRSTLPSOLVED,eventhdlr,nullptr,nullptr) );
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXITSOL(dropRoot)
{
   SCIP_CALL( SCIPdropEvent(scip,SCIP_EVENTTYPE_FIRSTLPSOLVED,eventhdlr,nullptr,-1) );
   return SCIP_OKAY;
}

static void acceptedPoint(bool noise, bool audit=false, bool grid=false, bool offset=false)
{
   SCIP* s=nullptr;
   SCIP_CALL( SCIPcreate(&s) );
   SCIP_CALL( SCIPincludeDefaultPlugins(s) );
   SCIP_CALL( SCIPcreateProbBasic(s,"source_acceptance") );
   SCIP_CALL( SCIPsetPresolving(s,SCIP_PARAMSETTING_OFF,TRUE) );
   SCIP_CALL( SCIPsetHeuristics(s,SCIP_PARAMSETTING_OFF,TRUE) );
   SCIP_CALL( SCIPsetBoolParam(s,"presolving/onehotfloor/enabled",TRUE) );
   SCIP_CALL( SCIPsetBoolParam(s,"presolving/onehotfloor/gridbound",grid) );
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
   const int arcIndices[4][2]={{0,1},{0,2},{1,3},{2,3}};
   for(int k=0;k<4;++k) {
      const auto& rowvars=audit ? arcIndices[k] : indices[k];
      SCIP_VAR* vars[]={x[rowvars[0]],x[rowvars[1]]};
      double cap=noise && k>=2?1125899906842624.0:1;
      double coefficients[]={k<2?1:cap,1};SCIP_CONS* row=nullptr;
      double lhs=k<2?1:-SCIPinfinity(s), rhs=cap;
      if(audit)
      {
         coefficients[0]=k==0 ? 1 : -1;
         coefficients[1]=k==3 ? -1 : 1;
         lhs=rhs=k==0 ? 1 : k==3 ? -1 : 0;
      }
      SCIP_CALL( SCIPcreateConsBasicLinear(s,&row,"row",2,vars,coefficients,lhs,rhs) );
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
   auto root=audit ? sum({v[0],v[1],v[2],v[3],ac,bd,v[4]},{2,5,3,1,2,-3,-1})
      : noise ? sum({ad,bc,v[4]},{1,1,-1}) : sum({ad,bc,grouped,expanded,v[4]},{1,1,A,-A,-1});
   SCIP_CONS* cost=nullptr;
   SCIP_CALL( SCIPcreateConsBasicNonlinear(s,&cost,"cost",root,-SCIPinfinity(s),0) );
   SCIP_CALL( SCIPaddCons(s,cost) );SCIP_CALL( SCIPreleaseCons(s,&cost) );
   if(audit)
   {
      SCIP_PRESOL* observer=nullptr;
      SCIP_CALL( SCIPincludePresolBasic(s,&observer,"onehot-audit-fixture","submit a crossing after publication",
            0,0,SCIP_PRESOLTIMING_FAST,nullptr,nullptr) );
      SCIP_CALL( SCIPsetPresolExitpre(s,observer,submitBelowPublishedOptimum) );
      SCIP_RETCODE code=SCIPpresolve(s);
      cr_assert_eq(code,SCIP_INVALIDDATA);
      cr_assert_eq(SCIPgetStatus(s),SCIP_STATUS_UNKNOWN);
   }
   else if(grid)
   {
      // The paid grid bound must lie below this accepted point although its
      // evaluation cancels; it is installed at the root with the adoption check.
      const double r=5.713745924566696e-7, t=7.812407764289671e-7;
      double point[]={1-r,r,t,1-t,.25};
      SCIP_SOL* solution=nullptr;SCIP_Bool stored=FALSE;
      SCIP_CALL( SCIPcreateOrigSol(s,&solution,nullptr) );
      for(int i=0;i<5;++i)SCIP_CALL( SCIPsetSolVal(s,solution,x[i],point[i]) );
      SCIP_CALL( SCIPaddSolFree(s,&solution,&stored) );
      cr_assert(stored);
      SCIP_EVENTHDLR* stop=nullptr;
      SCIP_CALL( SCIPincludeEventhdlrBasic(s,&stop,"onehot-stop-at-root","interrupt after the root LP",stopAtRoot,nullptr) );
      SCIP_CALL( SCIPsetEventhdlrInitsol(s,stop,catchRoot) );
      SCIP_CALL( SCIPsetEventhdlrExitsol(s,stop,dropRoot) );
      SCIP_CALL( SCIPsetLongintParam(s,"limits/nodes",10) );
      if(offset)
      {
         SCIP_PRESOL* shift=nullptr;
         SCIP_CALL( SCIPincludePresolBasic(s,&shift,"onehot-offset-fixture","add a transformed objective offset",
               0,1,SCIP_PRESOLTIMING_FAST,addObjectiveOffset,nullptr) );
         LogCapture log(s);
         SCIP_CALL( SCIPsolve(s) );
         const std::string text=log.text(s);
         cr_assert(SCIPgetTransObjoffset(s)!=0);
         cr_assert(text.find("pending=1")!=std::string::npos,"%s",text.c_str());
         cr_assert(text.find("installed=0 reason=nonidentity objective transport")!=std::string::npos,"%s",text.c_str());
         cr_assert(!SCIPonehotGridBoundActive(s));
         cr_assert_eq(SCIPgetNAdoptionChecks(s),0);
         SCIP_CALL( SCIPfreeTransform(s) );
         for(auto& e:nodes)SCIP_CALL( SCIPreleaseExpr(s,&e) );
         for(auto& variable:x)SCIP_CALL( SCIPreleaseVar(s,&variable) );
         SCIP_CALL( SCIPfree(&s) );
         cr_assert_eq(BMSgetMemoryUsed(),0);
         return;
      }
      SCIP_CALL( SCIPsolve(s) );
      cr_assert(SCIPgetPrimalbound(s)<=point[4]);
      cr_assert_eq(SCIPgetStage(s),SCIP_STAGE_SOLVING);
      cr_assert(SCIPonehotGridBoundActive(s));
      cr_assert_eq(SCIPgetNAdoptionChecks(s),1);
      const double bound=SCIPgetDualbound(s);
      cr_assert(bound>-1e6 && bound<=point[4],"paid bound %.17g",bound);
      // A point below the bound that only an unchecked route would store.
      SCIP_SOL* crossing=nullptr;
      SCIP_CALL( SCIPcreateOrigSol(s,&crossing,nullptr) );
      const double binary[]={1,0,0,1};
      for(int i=0;i<4;++i)SCIP_CALL( SCIPsetSolVal(s,crossing,x[i],binary[i]) );
      SCIP_CALL( SCIPsetSolVal(s,crossing,x[4],bound-1) );
      SCIP_CALL( SCIPaddSolFree(s,&crossing,&stored) );
      cr_assert(!stored);
      cr_assert(SCIPgetPrimalbound(s)>=bound);
      // A user restart resumes the same tree, so the bound never passes through
      // SCIP's floating-point objective conversions.
      const double rootbound=SCIPnodeGetLowerbound(SCIPgetRootNode(s));
      cr_assert(rootbound>=bound);
      SCIP_CALL( SCIPrestartSolve(s) );
      SCIP_CALL( SCIPsetLongintParam(s,"limits/nodes",1) );
      SCIP_CALL( SCIPsolve(s) );
      cr_assert_eq(SCIPgetNRuns(s),1);
      cr_assert(SCIPonehotGridBoundActive(s));
      cr_assert(SCIPgetDualbound(s)>=bound);
      if(SCIPgetRootNode(s)!=nullptr)
         cr_assert(SCIPnodeGetLowerbound(SCIPgetRootNode(s))>=rootbound);
      // An explicit restart frees the tree without copying its bound into the problem.
      cr_assert(s->transprob->dualbound==SCIP_INVALID);
      SCIP_CALL( SCIPfreeSolve(s,TRUE) );
      cr_assert_eq(SCIPgetStage(s),SCIP_STAGE_TRANSFORMED);
      cr_assert(!SCIPonehotGridBoundActive(s));
      cr_assert_eq(SCIPgetNAdoptionChecks(s),1);
      cr_assert(s->transprob->dualbound==SCIP_INVALID);
      SCIP_CALL( SCIPfreeTransform(s) );
      cr_assert(!SCIPonehotGridBoundActive(s));
      cr_assert_eq(SCIPgetNAdoptionChecks(s),0);
   }
   else
   {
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
      cr_assert(!SCIPonehotGridBoundActive(s));
      cr_assert_eq(SCIPgetNAdoptionChecks(s),0);
   }
   for(auto& e:nodes)SCIP_CALL( SCIPreleaseExpr(s,&e) );
   for(auto& variable:x)SCIP_CALL( SCIPreleaseVar(s,&variable) );
   SCIP_CALL( SCIPfree(&s) );
   cr_assert_eq(BMSgetMemoryUsed(),0);
}
Test(onehot_source, noise_branch) { acceptedPoint(true); }
Test(onehot_source, nested_cancellation) { acceptedPoint(false); }
Test(onehot_source, crossing_after_publication) { acceptedPoint(false,true); }
Test(onehot_source, paid_grid_bound) { acceptedPoint(false,false,true); }
Test(onehot_source, grid_bound_needs_identity_transport) { acceptedPoint(false,false,true,true); }

/* A 2x2 grid whose bin rows reach numerics/infinity. SCIP clips the row activity there,
 * so with a small infinity it accepts a=c=1, z=0 although the bin row is violated by 1. */
static void clippedActivity(bool clipped)
{
   SCIP* s=nullptr;
   SCIP_CALL( SCIPcreate(&s) );
   SCIP_CALL( SCIPincludeDefaultPlugins(s) );
   SCIP_CALL( SCIPcreateProbBasic(s,"clipped_activity") );
   SCIP_CALL( SCIPsetPresolving(s,SCIP_PARAMSETTING_OFF,TRUE) );
   SCIP_CALL( SCIPsetHeuristics(s,SCIP_PARAMSETTING_OFF,TRUE) );
   SCIP_CALL( SCIPsetBoolParam(s,"presolving/onehotfloor/gridbound",TRUE) );
   SCIP_CALL( SCIPsetIntParam(s,"presolving/onehotfloor/maxrounds",1) );
   SCIP_CALL( SCIPsetIntParam(s,"presolving/maxrounds",1) );
   SCIP_CALL( SCIPsetLongintParam(s,"limits/nodes",1) );
   SCIP_CALL( SCIPsetRealParam(s,"limits/time",20) );
   SCIP_CALL( SCIPsetRealParam(s,"numerics/feastol",3e-11) );
   if(clipped) SCIP_CALL( SCIPsetRealParam(s,"numerics/infinity",10000000001.25) );
   SCIP_VAR* x[5]; SCIP_EXPR* v[5];
   const char* names[]={"a","b","c","d","z"};
   for(int i=0;i<5;++i) {
      SCIP_CALL( SCIPcreateVarBasic(s,&x[i],names[i],i==4?-SCIPinfinity(s):0,i==4?SCIPinfinity(s):1,
         i==4, i==4?SCIP_VARTYPE_CONTINUOUS:SCIP_VARTYPE_BINARY) );
      SCIP_CALL( SCIPaddVar(s,x[i]) );
      SCIP_CALL( SCIPcreateExprVar(s,&v[i],x[i],nullptr,nullptr) );
   }
   // Items: a,b place item 1 in bin 1 or 2; c,d place item 2.
   const int rows[4][2]={{0,1},{2,3},{0,2},{1,3}};
   for(int k=0;k<4;++k) {
      SCIP_VAR* vars[]={x[rows[k][0]],x[rows[k][1]]};
      const double w=k<2?1:5000000001.0;
      double coefficients[]={w,w};SCIP_CONS* row=nullptr;
      SCIP_CALL( SCIPcreateConsBasicLinear(s,&row,"row",2,vars,coefficients,k<2?1:-SCIPinfinity(s),
         k<2?1:10000000001.0) );
      SCIP_CALL( SCIPaddCons(s,row) );SCIP_CALL( SCIPreleaseCons(s,&row) );
   }
   SCIP_EXPR* ad=nullptr,*bc=nullptr,*root=nullptr;
   SCIP_EXPR* adchildren[]={v[0],v[3]}, *bcchildren[]={v[1],v[2]};
   SCIP_CALL( SCIPcreateExprProduct(s,&ad,2,adchildren,1,nullptr,nullptr) );
   SCIP_CALL( SCIPcreateExprProduct(s,&bc,2,bcchildren,1,nullptr,nullptr) );
   SCIP_EXPR* children[]={ad,bc,v[4]}; double coefficients[]={10,10,-1};
   SCIP_CALL( SCIPcreateExprSum(s,&root,3,children,coefficients,0,nullptr,nullptr) );
   SCIP_CONS* cost=nullptr;
   SCIP_CALL( SCIPcreateConsBasicNonlinear(s,&cost,"cost",root,-SCIPinfinity(s),0) );
   SCIP_CALL( SCIPaddCons(s,cost) );SCIP_CALL( SCIPreleaseCons(s,&cost) );
   if(clipped)
   {
      SCIP_SOL* solution=nullptr;SCIP_Bool stored=FALSE;
      const double point[]={1,0,1,0,0};
      SCIP_CALL( SCIPcreateOrigSol(s,&solution,nullptr) );
      for(int i=0;i<5;++i)SCIP_CALL( SCIPsetSolVal(s,solution,x[i],point[i]) );
      SCIP_CALL( SCIPaddSolFree(s,&solution,&stored) );
      cr_assert(stored,"SCIP accepts the clipped point");
   }
   LogCapture log(s);
   SCIP_CALL( SCIPsolve(s) );
   const std::string text=log.text(s);
   if(clipped)
   {
      cr_assert(text.find("paid_bound_refused=1")!=std::string::npos,"%s",text.c_str());
      cr_assert(text.find("pending=1")==std::string::npos,"%s",text.c_str());
      cr_assert(text.find("installed=1")==std::string::npos,"%s",text.c_str());
      cr_assert_eq(SCIPgetPrimalbound(s),0.0);
      cr_assert(SCIPgetDualbound(s)<=0.0);
   }
   else
   {
      // Without clipping the same grid installs its bound.
      cr_assert(text.find("installed=1 reason=installed")!=std::string::npos,"%s",text.c_str());
      cr_assert(SCIPgetDualbound(s)>0.0);
   }
   SCIP_CALL( SCIPfreeTransform(s) );
   cr_assert(!SCIPonehotGridBoundActive(s));
   SCIP_CALL( SCIPreleaseExpr(s,&root) );
   SCIP_CALL( SCIPreleaseExpr(s,&bc) );
   SCIP_CALL( SCIPreleaseExpr(s,&ad) );
   for(int i=0;i<5;++i) { SCIP_CALL( SCIPreleaseExpr(s,&v[i]) ); SCIP_CALL( SCIPreleaseVar(s,&x[i]) ); }
   SCIP_CALL( SCIPfree(&s) );
   cr_assert_eq(BMSgetMemoryUsed(),0);
}
Test(onehot_source, grid_refuses_clipped_activity) { clippedActivity(true); }
Test(onehot_source, grid_installs_without_clipping) { clippedActivity(false); }
