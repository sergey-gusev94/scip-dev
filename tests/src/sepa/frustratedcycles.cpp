/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
/** @file frustratedcycles.cpp
 *  @brief Native acceptance and certificate regressions, without Criterion.
 */
#include "scip/frustratedcycles_model.hpp"
#include "scip/frustratedcycles_acceptance.hpp"
#include "scip/frustratedcycles_native.hpp"
#include "scip/frustratedcycles_lattice.hpp"
#include <boost/multiprecision/cpp_int.hpp>
#include "scip/scipdefplugins.h"
#include "scip/sepa_frustratedcycles.h"
#include "scip/cons_and.h"
#include "scip/cons_varbound.h"
#include "scip/pub_message.h"
#include "scip/struct_scip.h"
#include "scip/struct_stat.h"
#include "scip/clock.h"
#include "scip/interrupt.h"
#include "scip/struct_event.h"
#include "scip/struct_sepa.h"
#include <chrono>
#if defined(__SSE2__)
#include <xmmintrin.h>
#endif
#include <csignal>
#include <cstring>
#include <iostream>
#include <iomanip>

using namespace frustratedcycles;
static void check(bool ok, const char* reason) { if( !ok ) throw std::runtime_error(reason); }
static void call(SCIP_RETCODE result) { if( result != SCIP_OKAY ) throw std::runtime_error("SCIP API failed"); }
static SCIP_VAR* variable(SCIP* scip,const char* name,double lo,double hi,SCIP_VARTYPE type)
{
   SCIP_VAR* var = nullptr;
   call(SCIPcreateVarBasic(scip,&var,name,lo,hi,0.0,type)); call(SCIPaddVar(scip,var));
   return var;
}

#include "frustratedcycles_rows.hpp"

static void graphTests()
{
   std::vector<Atom> atoms{{0,1,.5,true},{1,2,.5,true},{0,2,.5,true}};
   Graph graph(atoms); std::uint64_t scans = 0; std::size_t prefix = 0;
   Packing shortpack = graph.shortPacking(scans);
   check(scans <= 50000000 && shortpack.size()==1,"short packing work or support");
   check(graph.certify(Interval(-1.5),shortpack,prefix).lo()==-1.0,"short bound");
   Packing overloaded{{{0,1,2},16.0}};
   check(graph.certify(Interval(-1.5),overloaded,prefix).lo()==-1.0,"load repair");
   bool refused = false;
   try { graph.certify(Interval(-1.5),Packing{{{0,1},1.0}},prefix); }
   catch( const Refusal& ) { refused = true; }
   check(refused,"corrupt support accepted");
   scans = 0; Packing longpack = graph.longPacking(scans,10000);
   check(scans <= 10000,"long arc budget");
   check(graph.certify(Interval(-1.5),longpack,prefix).lo()<=-1.0,"inward long certificate");
   // The odd unit triangle attains the cap: its packing is worth exactly W/3, and no packing is worth more.
   Model triangle; triangle.atoms=atoms; triangle.constant=Interval(-1.5);
   check(packingCap(triangle)==-1.0,"triangle cap is not constant plus W/3");
   // Finite capacities whose sum exceeds the binary64 range give no cap, rather than an exception.
   Model huge; huge.constant=Interval(0.0);
   for( int i=0; i<6; ++i ) huge.atoms.push_back({i,i+1,std::numeric_limits<double>::max(),true});
   check(packingCap(huge)==std::numeric_limits<double>::infinity(),"overflowing cap was not unbounded");
   for( const Packing* p : {&shortpack,&overloaded,&longpack} ) check(graph.certify(Interval(-1.5),*p,prefix).lo()<=packingCap(triangle),"packing above the cap");
   // A search ended by its stop test after it found a support keeps the supports found so far: their certified
   // prefix is nonempty and raises the bound. The stop is allowed one more poll each time until a support is found.
   std::vector<Atom> complete;
   for( int u=0; u<6; ++u ) for( int v=u+1; v<6; ++v ) complete.push_back({u,v,1.0,true});
   Graph k6(complete); int fullpolls=0; std::uint64_t fullscans=0;
   Packing full = k6.longPacking(fullscans,100000000,[&fullpolls]() { ++fullpolls; return false; });
   Packing stopped;
   for( int allowed=1; allowed<=fullpolls && stopped.empty(); ++allowed )
   {
      int polls=0; scans=0;
      stopped = k6.longPacking(scans,100000000,[&polls,allowed]() { return ++polls>allowed; });
   }
   check(!stopped.empty() && stopped.size()<full.size(),"stop test did not end the long search after a support");
   double stoppedbound=k6.certify(Interval(-15.0),stopped,prefix).lo();
   check(prefix>0 && stoppedbound>-15.0,"stopped long packing lost its certified supports");
   // One search that scans more than 4096 arcs polls its stop test inside the search. On an even complete graph
   // the odd target is unreachable, so without that poll the search scans all 70*69 arcs.
   std::vector<Atom> even;
   for( int u=0; u<70; ++u ) for( int v=u+1; v<70; ++v ) even.push_back({u,v,1.0,false});
   Graph k70(even); int innerpolls=0; scans=0;
   Cycle none=k70.shortest(0,std::vector<double>(even.size(),.001),false,1.0,scans,100000000,[&innerpolls]() { ++innerpolls; return true; });
   check(none.empty() && scans==4096 && innerpolls==1,"search did not poll its stop test within one call");
   for( int pattern=0; pattern<8; ++pattern )
   {
      double x[3] = {double(pattern&1),double((pattern>>1)&1),double((pattern>>2)&1)};
      double value = -x[0]-x[1]-x[2]+x[0]*x[1]+x[0]*x[2]+x[1]*x[2];
      check(value>=-1.0,"full-box corner oracle");
   }
}

static void arithmeticTests()
{
   using boost::multiprecision::cpp_rational;
   using boost::multiprecision::cpp_int;
   cpp_rational huge(cpp_int(1)<<60);
   check(huge+1-huge==1,"header-only exact arithmetic lost a unit");
   check(cpp_rational(0.1)*10!=1,"binary64-to-rational conversion was rounded");
   checkPlatform();
   Model lattice; lattice.boxes={{0,1},{0,1},{0,1}};
   for(int i=0;i<3;++i) lattice.polynomial[{i,-1}]=Interval(-1);
   for(auto pair:{Monomial{0,1},Monomial{0,2},Monomial{1,2}}) lattice.polynomial[pair]=Interval(1);
   check(latticeBound(lattice,-1.4)==-1,"full-box vertex lattice was not used");
   Model projected;projected.boxes={{0,1},{0,1},{0,1}};projected.original=lattice.polynomial;
   double radius=1e-6;
   double movement=gradientMovement(projected,{radius,radius,radius});
   check(movement<4*radius,"signed projection gradient lost its cancellation");
   for(int bits=0;bits<8;++bits) for(int signs=0;signs<8;++signs)
   {
      cpp_rational atvertex=0,perturbed=0;
      for(const auto& t:projected.original)
      {
         int i=t.first.first,j=t.first.second;
         cpp_rational bi((bits>>i)&1),xi=bi+cpp_rational((signs>>i)&1 ? radius : -radius);
         cpp_rational exact=t.second.lo(),nearby=exact;
         exact*=bi;nearby*=xi;
         if(j>=0)
         {cpp_rational bj((bits>>j)&1);exact*=bj;nearby*=bj+cpp_rational((signs>>j)&1 ? radius : -radius);}
         atvertex+=exact;perturbed+=nearby;
      }
      check(abs(perturbed-atvertex)<=cpp_rational(movement),"expanded-corner movement escaped the gradient enclosure");
   }
   // The inversion divides by 1 + beta, or by 1 - beta for a negative endpoint; that divisor must be an enclosure.
   // With these errors, a divisor rounded to nearest gives a quotient above the exact one.
   for( double bound : {1.0,-1.0} )
   {
      Interval residualrelative(32.25*std::ldexp(1.,-52)), objectiverelative(gammaBound(24));
      double beta=((residualrelative+objectiverelative)/(Interval(1)-objectiverelative)).hi();
      double inverted=invertPrice(bound,Interval(),Interval(),residualrelative,Interval(),objectiverelative,Interval());
      cpp_rational exactinversion=cpp_rational(bound)/(bound>=0 ? 1+cpp_rational(beta) : 1-cpp_rational(beta));
      check(cpp_rational(inverted)<=exactinversion,"price inversion rounded its divisor inward");
   }
   lattice.boxes[0]={0,2};
   check(latticeBound(lattice,-1.4)==-1.4,"nonunit product lattice was accepted");
   Envelope tiny=times(Envelope(Interval(std::numeric_limits<double>::denorm_min())),Envelope(Interval(.5)));
   Envelope amplified=times(tiny,Envelope(Interval(std::ldexp(1.,1000))));
   Envelope error=evaluationError(amplified,8);
   cpp_rational exact=cpp_rational(std::numeric_limits<double>::denorm_min())/2*cpp_rational(std::ldexp(1.,1000));
   check(cpp_rational(error.absolute.hi())>=exact,"scaled underflow escaped the evaluation enclosure");
   cpp_rational eps(SCIP_DEFAULT_FEASTOL);
   for(double side:{0.,-91.,82.,std::ldexp(1.,60)})
   {
      Interval payment=relativeAllowance(side,SCIP_DEFAULT_FEASTOL);
      cpp_rational exactpayment=eps*std::max(cpp_rational(1),cpp_rational(abs(cpp_rational(side))))/(1-eps);
      check(cpp_rational(payment.hi())>=exactpayment,"relative allowance rounded inward");
   }
}

static void andTests()
{
   SCIP* scip = nullptr; call(SCIPcreate(&scip)); call(SCIPincludeDefaultPlugins(scip)); call(SCIPcreateProbBasic(scip,"AND acceptance"));
   SCIP_VAR* x = variable(scip,"x",0,1,SCIP_VARTYPE_BINARY);
   SCIP_VAR* y = variable(scip,"y",0,1,SCIP_VARTYPE_BINARY);
   SCIP_VAR* w = variable(scip,"w",0,1,SCIP_VARTYPE_BINARY);
   SCIP_VAR* operands[2] = {x,y}; SCIP_CONS* cons = nullptr;
   call(SCIPcreateConsBasicAnd(scip,&cons,"product",w,2,operands)); call(SCIPaddCons(scip,cons)); call(SCIPreleaseCons(scip,&cons));
   double eps = SCIPfeastol(scip), rho = eps*(1.0-1e-7);
   int checked = 0;
   for( int a=0; a<2; ++a ) for( int b=0; b<2; ++b )
      for( double dx : {-rho,0.0,rho} ) for( double dy : {-rho,0.0,rho} )
      {
         double vx=a+dx, vy=b+dy;
         double lower=std::max(-rho,vx+vy-1.0-rho), upper=std::min(1.0+rho,std::min(vx,vy)+rho);
         if( lower>upper ) continue;
         for( double vw : {lower,(lower+upper)/2.0,upper} )
         {
            Interval cornererror=Interval(vw)-Interval(vx)*Interval(vy);
            check(cornererror.magnitude()<=andCornerDeviation(rho,rho,rho,eps).hi(),"continuous Fortet corner outside refined enclosure");
            SCIP_SOL* sol = nullptr; call(SCIPcreateOrigSol(scip,&sol,nullptr));
            call(SCIPsetSolVal(scip,sol,x,vx)); call(SCIPsetSolVal(scip,sol,y,vy)); call(SCIPsetSolVal(scip,sol,w,vw));
            SCIP_Bool feasible = FALSE;
            call(SCIPcheckSolOrig(scip,sol,&feasible,FALSE,TRUE));
            if( feasible )
            {
               Interval deviation = andDeviation(rho,rho,rho,eps);
               Interval actual = Interval(vw)-Interval(vx)*Interval(vy);
               check(actual.magnitude()<=deviation.hi(),"accepted AND point outside enclosure");
               check(actual.magnitude()<=andCornerDeviation(rho,rho,rho,eps).hi(),"accepted AND corner outside refined enclosure"); ++checked;
            }
            call(SCIPfreeSol(scip,&sol));
         }
      }
   check(checked>=40,"AND tolerance corners not exercised");
   call(SCIPreleaseVar(scip,&x)); call(SCIPreleaseVar(scip,&y)); call(SCIPreleaseVar(scip,&w)); call(SCIPfree(&scip));
}

static void factorTests(bool negate)
{
   SCIP* scip = nullptr; call(SCIPcreate(&scip)); call(SCIPincludeDefaultPlugins(scip)); call(SCIPcreateProbBasic(scip,"factor acceptance"));
   double eps = SCIPfeastol(scip), rho = eps*(1.0-1e-7);
   std::vector<double> coefficients{-35.0,40.0,-56.0,10.0/3.0,23.0/3.0,31.0};
   double a=0.0,b=0.0;
   for( double c : coefficients ) { a+=std::min(c,0.0); b+=std::max(c,0.0); }
   SCIP_VAR* x = variable(scip,"factor",0,1,SCIP_VARTYPE_BINARY);
   SCIP_VAR* w = variable(scip,"auxiliary",a,b,SCIP_VARTYPE_CONTINUOUS);
   std::vector<SCIP_VAR*> partners;
   for( int i=0; i<6; ++i ) partners.push_back(variable(scip,("v"+std::to_string(i)).c_str(),0,1,SCIP_VARTYPE_BINARY));
   SCIP_CONS* cons = nullptr;
   call(SCIPcreateConsBasicVarbound(scip,&cons,"upper",w,x,-b,-SCIPinfinity(scip),0.0)); call(SCIPaddCons(scip,cons)); call(SCIPreleaseCons(scip,&cons));
   call(SCIPcreateConsBasicVarbound(scip,&cons,"lower",w,x,-a,0.0,SCIPinfinity(scip))); call(SCIPaddCons(scip,cons)); call(SCIPreleaseCons(scip,&cons));
   for( int side=0; side<2; ++side )
   {
      std::vector<SCIP_VAR*> vars=partners; vars.push_back(w); vars.push_back(x);
      std::vector<double> coefs=coefficients; coefs.push_back(-1.0); coefs.push_back(side==0 ? a : b);
      double lhs=side==0 ? a : -SCIPinfinity(scip), rhs=side==0 ? SCIPinfinity(scip) : b;
      if( negate && side==0 )
      { for( double& c : coefs ) c=-c; double old=lhs; lhs=-rhs; rhs=-old; }
      call(SCIPcreateConsBasicLinear(scip,&cons,side==0 ? "bigM_lower" : "bigM_upper",static_cast<int>(vars.size()),vars.data(),coefs.data(),lhs,rhs));
      call(SCIPaddCons(scip,cons)); call(SCIPreleaseCons(scip,&cons));
   }
   std::vector<double> values{0.0,1.0,0.0,0.0,1.0,1.0};
   double sum=0.0; for( int i=0; i<6; ++i ) sum+=coefficients[i]*values[i];
   double e0=relativeAllowance(0,eps).hi(), e1=std::max(relativeAllowance(a,eps).hi(),relativeAllowance(b,eps).hi());
   Interval deviation=factorDeviation(a,b,coefficients,rho,std::vector<double>(6,rho),e0,e1);
   for( int rounded : {0,1} )
   {
      double vx=rounded==0 ? rho : 1.0-rho;
      // Each point lies just inside an actual defining-row tolerance endpoint.
      double vw=rounded==0 ? b*vx+rho : sum+a*(vx-1.0)+relativeAllowance(a,eps).lo()*(1.0-1e-7);
      SCIP_SOL* sol=nullptr; call(SCIPcreateOrigSol(scip,&sol,nullptr));
      call(SCIPsetSolVal(scip,sol,x,vx)); call(SCIPsetSolVal(scip,sol,w,vw));
      for( int i=0; i<6; ++i ) call(SCIPsetSolVal(scip,sol,partners[i],values[i]));
      SCIP_Bool feasible=FALSE; call(SCIPcheckSolOrig(scip,sol,&feasible,FALSE,TRUE));
      check(feasible,"factorized endpoint was not natively accepted");
      Interval actual=Interval(vw)-Interval(vx)*Interval(sum);
      check(actual.magnitude()<=deviation.hi(),"accepted factorized point outside enclosure");
      if( rounded==1 ) check(actual.magnitude()>200.0*eps,"big-M endpoint did not exercise amplified tolerance");
      call(SCIPfreeSol(scip,&sol));
   }
   check(relativeAllowance(a,eps).lo()==relativeAllowance(-a,eps).lo(),"negation changed the relative allowance");
   for( SCIP_VAR*& var : partners ) call(SCIPreleaseVar(scip,&var));
   call(SCIPreleaseVar(scip,&x)); call(SCIPreleaseVar(scip,&w)); call(SCIPfree(&scip));
}

static SCIP_VAR* pricevariables[5];
static SCIP_DECL_EVENTEXEC(priceInjection)
{
   SCIP_SOL* sol=nullptr; SCIP_CALL(SCIPcreateOrigSol(scip,&sol,nullptr));
   SCIP_CALL(SCIPsetSolVal(scip,sol,pricevariables[0],1));
   SCIP_CALL(SCIPsetSolVal(scip,sol,pricevariables[4],1));
   SCIP_CALL(SCIPsetSolVal(scip,sol,pricevariables[0],0));
   SCIP_CALL(SCIPsetSolVal(scip,sol,pricevariables[3],1));
   check(SCIPgetSolOrigObj(scip,sol)==0,"cache regression did not exercise cancellation");
   SCIP_Bool feasible=FALSE,stored=FALSE;
   SCIP_CALL(SCIPcheckSolOrig(scip,sol,&feasible,FALSE,TRUE));
   check(feasible,"cache regression point was not natively feasible");
   SCIP_CALL(SCIPtrySol(scip,sol,FALSE,TRUE,TRUE,TRUE,TRUE,&stored));
   check(SCIPgetSolOrigObj(scip,sol)==1,"admitted point retained its trial-history price");
   check(SCIPgetPrimalbound(scip)>=1,"cache corrupted the primal cutoff");
   SCIP_VAR* activevar=nullptr; SCIP_CALL(SCIPgetTransformedVar(scip,pricevariables[0],&activevar));
   for(double coefficient:{3e-10,1.-5e-10})
   {
      SCIP_ROW* row=nullptr;
      SCIP_CALL(SCIPcreateEmptyRowUnspec(scip,&row,"native_storage",0,SCIPinfinity(scip),FALSE,FALSE,TRUE));
      SCIP_CALL(SCIPaddVarToRow(scip,row,activevar,coefficient));
      double stored=nativeRowCoefficient(scip,coefficient);
      check(SCIProwGetNNonz(row)==(stored==0 ? 0 : 1),"native row dropped an unpriced coefficient");
      if(stored!=0) check(SCIProwGetVals(row)[0]==stored,"native integer snap was not predicted");
      Interval box=stored==0 ? Interval(0,1e10) : Interval(-1e10,0);
      Interval payment=(Interval(stored)-Interval(coefficient))*box;
      check(payment.lo()<-2.9,"native storage change was not paid over the column box");
      SCIP_CALL(SCIPreleaseRow(scip,&row));
   }
   SCIP_CALL(SCIPfreeSol(scip,&sol));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINITSOL(priceStart)
{ SCIP_CALL(SCIPcatchEvent(scip,SCIP_EVENTTYPE_NODEFOCUSED,eventhdlr,nullptr,nullptr)); return SCIP_OKAY; }
static SCIP_DECL_EVENTEXITSOL(priceStop)
{ SCIP_CALL(SCIPdropEvent(scip,SCIP_EVENTTYPE_NODEFOCUSED,eventhdlr,nullptr,-1)); return SCIP_OKAY; }
static void pricingTest()
{
   SCIP* scip=nullptr; call(SCIPcreate(&scip)); call(SCIPincludeDefaultPlugins(scip)); call(SCIPcreateProbBasic(scip,"point pricing"));
   call(SCIPsetIntParam(scip,"display/verblevel",0));
   call(SCIPsetBoolParam(scip,"separating/frustratedcycles/enabled",TRUE));
   call(SCIPsetBoolParam(scip,"separating/frustratedcycles/bounds",TRUE));
   call(SCIPsetIntParam(scip,"presolving/maxrounds",0));
   pricevariables[0]=variable(scip,"large_cost",0,1,SCIP_VARTYPE_CONTINUOUS);
   call(SCIPchgVarObj(scip,pricevariables[0],std::ldexp(1.0,60)));
   for(int i=1;i<=3;++i) pricevariables[i]=variable(scip,("b"+std::to_string(i)).c_str(),0,1,SCIP_VARTYPE_BINARY);
   pricevariables[4]=variable(scip,"z",0,2,SCIP_VARTYPE_CONTINUOUS); call(SCIPchgVarObj(scip,pricevariables[4],1));
   SCIP_VAR* linear[4]={pricevariables[1],pricevariables[2],pricevariables[3],pricevariables[4]};
   double lincoef[4]={1,1,1,1},quadcoef[3]={-1,-1,-1};
   SCIP_VAR* left[3]={pricevariables[1],pricevariables[1],pricevariables[2]};
   SCIP_VAR* right[3]={pricevariables[2],pricevariables[3],pricevariables[3]};
   SCIP_CONS* cons=nullptr;
   call(SCIPcreateConsBasicQuadraticNonlinear(scip,&cons,"carrier",4,linear,lincoef,3,left,right,quadcoef,2,SCIPinfinity(scip)));
   call(SCIPaddCons(scip,cons)); call(SCIPreleaseCons(scip,&cons));
   SCIP_EVENTHDLR* handler=nullptr; call(SCIPincludeEventhdlrBasic(scip,&handler,"priceinjection","candidate construction",priceInjection,nullptr));
   call(SCIPsetEventhdlrInitsol(scip,handler,priceStart)); call(SCIPsetEventhdlrExitsol(scip,handler,priceStop));
   call(SCIPsolve(scip)); check(SCIPgetPrimalbound(scip)>=1,"incorrect optimum from a stale cache");
   for(SCIP_VAR*& var:pricevariables) call(SCIPreleaseVar(scip,&var));
   call(SCIPfree(&scip));
}

// The events the frustratedcycles handler has caught in the global event filter, as a mask, and how many entries.
static int caughtEntries(SCIP* scip,SCIP_EVENTTYPE& mask)
{
   SCIP_EVENTHDLR* h=SCIPfindEventhdlr(scip,"frustratedcycles"); int n=0; mask=SCIP_EVENTTYPE_DISABLED;
   for(int i=0;scip->eventfilter && i<scip->eventfilter->len;++i)
      if(scip->eventfilter->eventhdlrs[i]==h && scip->eventfilter->eventtypes[i]!=SCIP_EVENTTYPE_DISABLED) { mask|=scip->eventfilter->eventtypes[i]; ++n; }
   return n;
}
static SCIP_VAR* x[3];static bool requested=false;static int observed=0;static Model* original=nullptr;static double mathematical=-1;static bool changedpresolve=false;static bool outsidemode=false;static bool switchBeforeRestart=false,restartActive=false;
static SCIP_DECL_EVENTEXEC(restartRecordRoot)
{
 if(SCIPgetDepth(scip)!=0) return SCIP_OKAY;
 ++observed;
 if(SCIPgetNRuns(scip)>1 && !changedpresolve) SCIP_CALL(SCIPchgVarLbGlobal(scip,x[0],1));
 if(SCIPgetNRuns(scip)>1){SCIP_EVENTTYPE mask;restartActive=caughtEntries(scip,mask)>=1;}
 double endpoint=-SCIPinfinity(scip);bool supported=true;
 try {endpoint=Native(scip,*original,{}).endpoint(mathematical);}catch(const Refusal& e){supported=false;std::printf("adapter_refusal=%s\n",e.what());}
 if(changedpresolve && SCIPgetNRuns(scip)>1) endpoint=Native(scip,*original,{},true).endpoint(mathematical,true);
 double internal=SCIPgetNodeLowerbound(scip,SCIPgetCurrentNode(scip));
 double ext=SCIPretransformObj(scip,internal);
 if(!outsidemode && SCIPgetOrigObjoffset(scip)==0 && supported) check(internal<=endpoint+SCIPepsilon(scip),"restart floor exceeded its new witness beyond cutoff epsilon");
 if(!outsidemode && SCIPgetNRuns(scip)==1 && SCIPgetOrigObjoffset(scip)>=1048576) check(SCIPisInfinity(scip,-internal),"large cancelling offsets did not refuse first publication");
 std::printf("root run=%d endpoint_supported=%d endpoint=%.17g internal=%.17g original=%.17g epsilon=%.17g\n",SCIPgetNRuns(scip),supported,endpoint,internal,ext,SCIPepsilon(scip));
 if(!requested){requested=true;if(changedpresolve) SCIP_CALL(SCIPsetIntParam(scip,"presolving/maxrounds",-1));if(switchBeforeRestart) SCIP_CALL(SCIPsetBoolParam(scip,"separating/frustratedcycles/bounds",FALSE));SCIP_CALL(SCIPrestartSolve(scip));}
 return SCIP_OKAY;
}
static SCIP_DECL_EVENTINITSOL(restartStart){SCIP_CALL(SCIPcatchEvent(scip,SCIP_EVENTTYPE_NODEFOCUSED,eventhdlr,nullptr,nullptr));return SCIP_OKAY;}
static SCIP_DECL_EVENTEXITSOL(restartStop){SCIP_CALL(SCIPdropEvent(scip,SCIP_EVENTTYPE_NODEFOCUSED,eventhdlr,nullptr,-1));return SCIP_OKAY;}
static void restartTest(double offset,bool change=false,bool outside=false)
{
 requested=false;observed=0;restartActive=false;changedpresolve=change;outsidemode=outside;SCIP*s=nullptr;SCIP_CALL_ABORT(SCIPcreate(&s));SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(s));SCIP_CALL_ABORT(SCIPcreateProbBasic(s,"native restart"));
 SCIP_CALL_ABORT(SCIPsetBoolParam(s,"separating/frustratedcycles/enabled",TRUE));SCIP_CALL_ABORT(SCIPsetBoolParam(s,"separating/frustratedcycles/bounds",TRUE));SCIP_CALL_ABORT(SCIPsetIntParam(s,"display/verblevel",0));SCIP_CALL_ABORT(SCIPsetIntParam(s,"presolving/maxrounds",0));SCIP_CALL_ABORT(SCIPsetRealParam(s,"limits/time",30));
 if(outside){SCIP_CALL_ABORT(SCIPsetBoolParam(s,"separating/frustratedcycles/outsidetree",TRUE));SCIP_CALL_ABORT(SCIPsetBoolParam(s,"separating/frustratedcycles/cuts",FALSE));}
 for(int i=0;i<3;++i){char name[8];std::snprintf(name,8,"x%d",i);SCIP_CALL_ABORT(SCIPcreateVarBasic(s,&x[i],name,0,1,0,SCIP_VARTYPE_BINARY));SCIP_CALL_ABORT(SCIPaddVar(s,x[i]));}
 SCIP_CALL_ABORT(SCIPsetHeuristics(s,SCIP_PARAMSETTING_OFF,TRUE));
 SCIP_CALL_ABORT(SCIPsetSeparating(s,SCIP_PARAMSETTING_OFF,TRUE));
 SCIP_VAR*z=nullptr;SCIP_CALL_ABORT(SCIPcreateVarBasic(s,&z,"z",-offset-10,-offset+10,1,SCIP_VARTYPE_CONTINUOUS));SCIP_CALL_ABORT(SCIPaddVar(s,z));SCIP_CALL_ABORT(SCIPaddOrigObjoffset(s,offset));
 SCIP_VAR* vars[4]={z,x[0],x[1],x[2]};double lin[4]={1,1,1,1};SCIP_VAR* left[3]={x[0],x[0],x[1]};SCIP_VAR* right[3]={x[1],x[2],x[2]};double quad[3]={-1,-1,-1};SCIP_CONS*c=nullptr;
 SCIP_CALL_ABORT(SCIPcreateConsBasicQuadraticNonlinear(s,&c,"carrier",4,vars,lin,3,left,right,quad,-offset,SCIPinfinity(s)));SCIP_CALL_ABORT(SCIPaddCons(s,c));SCIP_CALL_ABORT(SCIPreleaseCons(s,&c));
 Model data=Reader(s).capture();original=&data;
 SCIP_EVENTHDLR*h=nullptr;SCIP_CALL_ABORT(SCIPincludeEventhdlrBasic(s,&h,"restartmeasurement","forced restart with a changed binary witness",restartRecordRoot,nullptr));SCIP_CALL_ABORT(SCIPsetEventhdlrInitsol(s,h,restartStart));SCIP_CALL_ABORT(SCIPsetEventhdlrExitsol(s,h,restartStop));SCIP_CALL_ABORT(SCIPsolve(s));
 std::printf("summary offset=%.17g observed_roots=%d runs=%d primal=%.17g dual=%.17g\n",offset,observed,SCIPgetNRuns(s),SCIPgetPrimalbound(s),SCIPgetDualbound(s));
 // Outside the tree a restart discards the floor; the new run publishes its own without a retained-floor check.
 if(outside) check(SCIPgetStatus(s)==SCIP_STATUS_OPTIMAL && SCIPgetNRuns(s)>=2 && SCIPgetReportedDualbound(s)==SCIPgetPrimalbound(s),"outside-tree floor broke the restarted solve");
 for(auto&v:x)SCIP_CALL_ABORT(SCIPreleaseVar(s,&v));SCIP_CALL_ABORT(SCIPreleaseVar(s,&z));SCIP_CALL_ABORT(SCIPfree(&s));check(observed>=2,"forced restart did not reach its second root");
}

// Outside the tree, under a finite time limit T, the long packing waits for the final reserve, from
// T - min(5 s, T/12) on: on a small model it never runs, unless the solve reaches the reserve, when a later
// checkpoint runs it. Reaching only past half of the limit, the old trigger, no longer runs it. The tests move SCIP's
// solving clock instead of waiting: with T = 30 s the reserve starts at 27.5 s.
// With a cancelling objective offset large enough that publish() refuses every floor, the packing is skipped
// outside the tree without cuts; with cuts the packing runs and publish() refuses, so the skip drops no floor.
// Scaling the objective instead, with no offset, makes the floor itself large: the cap -scale then decides. At
// scale 2^20 it skips; at 2^18 its least allowance stays below the cutoff epsilon, the packing runs, and publish()
// refuses the floor, whose own magnitudes are larger.
// Without a finite limit outside the tree, and in the tree under one, the long packing runs at the root at once;
// with cuts off, the counters' arcs count only its work. A finite limit set after the solve started counts.
// In the reserve, a separator probing with a changed objective coefficient runs a separation round and its pass of
// delayed separators: that checkpoint neither runs the long packing nor publishes, and the next one after probing
// does both.
// A checkpoint after the time limit, after Ctrl-C, or after a termination request skips the long packing and offers
// nothing. A termination request raised at root focus, before frustratedcycles handles it, stops the root packing
// and its offer. Outside the tree without a finite limit, a termination request raised by the root's own publication
// stops the long packing the root would then run. (In the tree the root publishes only after its long packing.)
// Every separation round starts with a checkpoint, also when other separators' cuts mean SCIP does not call the
// delayed frustratedcycles separator: root rounds that all find cuts, with the clock moved into the reserve and then
// past the limit, run the long packing in the reserve. SCIP reports the root LP only after its last round.
// In the tree no floor is published while SCIP processes an event: SCIPupdateLocalLowerbound() would process a dual
// bound event inside it. The root's floor waits for its first separation round, also when an LP event handler calls
// SCIPseparateSol(), which calls the frustratedcycles separator inside that event. A handler caught first counts the
// dual bound events processed inside node focus and LP events; with separation off, the root LP stays below the
// floor, so a publication raises the dual bound.
// Outside the tree node focus and LP solves are caught at INITSOL, never while SCIP processes an event, and rows
// added to the separation storage are not caught: a handler of the first LP solve that adds a row does not make SCIP
// process the row's event inside that one.
// Any switch changed after INIT turns the feature off at once, and the change takes effect at the next transform:
// outside-tree bounds switched off at the root LP solve stop the long packing that would run there; bounds switched
// off, outside-tree bounds switched on, or the feature disabled after INITSOL leave that solve without packing or
// publication. Disabled during the solve, the feature leaves no event caught, and the next solve runs.
static int latePackings=0,skippedPackings=0,skippedLate=0,publications=0,conversionRefusals=0;
static unsigned long long packingArcs=0;
static bool terminateAtPublication=false;
static SCIP_DECL_MESSAGEINFO(countLatePackings)
{
   (void)messagehdlr,(void)file;
   if(!msg) return;
   if(terminateAtPublication && std::strstr(msg,"frustratedcycles publication:")) SCIPtryTerminate();
   if(std::strstr(msg,"frustratedcycles counters:")) std::sscanf(std::strstr(msg,"arcs="),"arcs=%llu",&packingArcs);
   if(std::strstr(msg,"frustratedcycles long packing:")) ++latePackings;
   if(std::strstr(msg,"frustratedcycles long packing skipped:")) ++skippedLate;
   if(std::strstr(msg,"frustratedcycles packing skipped:")) ++skippedPackings;
   if(std::strstr(msg,"frustratedcycles publication:")) ++publications;
   if(std::strstr(msg,"objective conversion excursion exceeds cutoff epsilon")) ++conversionRefusals;
}
// startLimit, startClock and the parameter startSwitch, when not negative or null, are set after the separators'
// INITSOL and before the root is focused, startSwitch to startValue; rootClock is set by a separator that runs just
// before frustratedcycles in the first root round. With startSwitch the model is then solved again, and first*
// record the first solve.
static double startLimit=-1,startClock=-1,rootClock=-1;static bool disableAtRoot=false,rootSeparated=false;
static const char* startSwitch=nullptr;static SCIP_Bool startValue=FALSE;
static int firstLate=-1,firstPublications=-1;static unsigned long long firstArcs=0;
static SCIP_EVENTTYPE initsolMask,rootMask;static int initsolEntries=-1,rootEntries=-1;
static bool probeInReserve=false;static SCIP_VAR* probeVars[2];static int probeLate=-1,probePublications=-1,probeBefore=-1,probeCalls=0;
// Counts the calls of the frustratedcycles separator in probing, which returns DIDNOTRUN without cuts.
static SCIP_DECL_SEPAEXECLP((*frustratedExecLp))=nullptr;
static SCIP_DECL_SEPAEXECLP(countProbingCalls)
{
   if(SCIPinProbing(scip)) ++probeCalls;
   return frustratedExecLp(scip,sepa,result,allowlocal,depth);
}
static SCIP_DECL_SEPAEXECLP(moveRootClock)
{
   (void)sepa,(void)allowlocal,(void)depth;
   *result=SCIP_DIDNOTRUN;
   if(rootSeparated || SCIPgetDepth(scip)!=0 || SCIPgetNRuns(scip)!=1) return SCIP_OKAY;
   rootSeparated=true;
   if(rootClock>=0) SCIPclockSetTime(scip->stat->solvingtime,rootClock);
   rootEntries=caughtEntries(scip,rootMask);
   if(disableAtRoot) SCIP_CALL(SCIPsetBoolParam(scip,"separating/frustratedcycles/enabled",FALSE));
   probeBefore=publications;
   if(probeInReserve)
   {
      // A separation round in probing, with its pass of delayed separators, calls frustratedcycles before it runs in
      // this round; its rows are discarded.
      SCIP_VAR* t; SCIP_CALL(SCIPgetTransformedVar(scip,probeVars[0],&t));
      SCIP_SEPA* fc=SCIPfindSepa(scip,"frustratedcycles"); frustratedExecLp=fc->sepaexeclp; fc->sepaexeclp=countProbingCalls;
      SCIP_Bool lperror=FALSE,cutoff=FALSE,delayed=FALSE;
      SCIP_CALL(SCIPstartProbing(scip)); SCIP_CALL(SCIPnewProbingNode(scip)); SCIP_CALL(SCIPchgVarObjProbing(scip,t,2*SCIPvarGetObj(t)));
      SCIP_CALL(SCIPsolveProbingLP(scip,-1,&lperror,&cutoff)); check(!lperror && !cutoff,"probing LP failed");
      SCIP_CALL(SCIPseparateSol(scip,nullptr,TRUE,FALSE,FALSE,&delayed,&cutoff));
      if(delayed) SCIP_CALL(SCIPseparateSol(scip,nullptr,TRUE,FALSE,TRUE,&delayed,&cutoff));
      fc->sepaexeclp=frustratedExecLp; probeLate=latePackings; probePublications=publications;
      SCIP_CALL(SCIPclearCuts(scip)); SCIP_CALL(SCIPendProbing(scip));
   }
   return SCIP_OKAY;
}
// At the first root event of type triggerAt, this handler raises a termination request or Ctrl-C, expires the time
// limit, or switches outside-tree bounds off. Caught at INIT, it precedes frustratedcycles in the global event filter,
// so frustratedcycles then handles the same event before SCIP's next limit check records the stop. At an LP solve it
// also moves the clock into the reserve, which makes that LP solve a due checkpoint.
enum class Trigger { terminate, ctrlC, expire, intoTree };
static SCIP_EVENTTYPE triggerAt=SCIP_EVENTTYPE_DISABLED;static Trigger triggerAction=Trigger::terminate;static bool triggered=false;
// With watchNesting, inEvent marks SCIP's processing of a node focus or LP event, from this handler, first in the
// filter, to the handler caught at INITSOL, after frustratedcycles; a dual bound event processed in between is nested
// in it. With separateAtFirstLp, this handler also separates the first root LP, which calls the frustratedcycles
// separator inside the event; separatedInEvent counts those calls.
static bool watchNesting=false,separateAtFirstLp=false,inEvent=false;static int nestedBoundEvents=0,separatedInEvent=0;
static SCIP_DECL_SEPAEXECLP(countEventCalls)
{
   if(inEvent) ++separatedInEvent;
   return frustratedExecLp(scip,sepa,result,allowlocal,depth);
}
static SCIP_DECL_EVENTEXEC(triggerStop)
{
   (void)eventhdlr,(void)eventdata;
   if(SCIPeventGetType(event)==SCIP_EVENTTYPE_DUALBOUNDIMPROVED) { if(inEvent) ++nestedBoundEvents; return SCIP_OKAY; }
   if(watchNesting) inEvent=true;
   if(separateAtFirstLp && SCIPeventGetType(event)==SCIP_EVENTTYPE_FIRSTLPSOLVED && SCIPgetDepth(scip)==0)
   {
      SCIP_SEPA* fc=SCIPfindSepa(scip,"frustratedcycles"); frustratedExecLp=fc->sepaexeclp; fc->sepaexeclp=countEventCalls;
      SCIP_Bool delayed=FALSE,cutoff=FALSE;
      SCIP_CALL(SCIPseparateSol(scip,nullptr,TRUE,FALSE,FALSE,&delayed,&cutoff));
      if(delayed && !cutoff) SCIP_CALL(SCIPseparateSol(scip,nullptr,TRUE,FALSE,TRUE,&delayed,&cutoff));
      fc->sepaexeclp=frustratedExecLp; SCIP_CALL(SCIPclearCuts(scip));
   }
   if(triggered || SCIPgetDepth(scip)!=0 || SCIPeventGetType(event)!=triggerAt) return SCIP_OKAY;
   triggered=true;
   if(triggerAt==SCIP_EVENTTYPE_LPSOLVED) SCIPclockSetTime(scip->stat->solvingtime,triggerAction==Trigger::expire ? 31 : 28);
   if(triggerAction==Trigger::terminate) SCIPtryTerminate();
   else if(triggerAction==Trigger::ctrlC) std::raise(SIGINT);
   else if(triggerAction==Trigger::intoTree) SCIP_CALL(SCIPsetBoolParam(scip,"separating/frustratedcycles/outsidetree",FALSE));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT(catchTrigger)
{
   SCIP_EVENTTYPE mask=triggerAt;
   if(watchNesting) mask|=SCIP_EVENTTYPE_NODEFOCUSED|SCIP_EVENTTYPE_LPEVENT|SCIP_EVENTTYPE_DUALBOUNDIMPROVED;
   SCIP_CALL(SCIPcatchEvent(scip,mask,eventhdlr,nullptr,nullptr));return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXEC(leaveEvent){(void)scip,(void)eventhdlr,(void)event,(void)eventdata;inEvent=false;return SCIP_OKAY;}
static SCIP_DECL_EVENTINITSOL(catchEventLast){SCIP_CALL(SCIPcatchEvent(scip,SCIP_EVENTTYPE_NODEFOCUSED|SCIP_EVENTTYPE_LPEVENT,eventhdlr,nullptr,nullptr));return SCIP_OKAY;}
static SCIP_DECL_EVENTEXITSOL(dropEventLast){SCIP_CALL(SCIPdropEvent(scip,SCIP_EVENTTYPE_NODEFOCUSED|SCIP_EVENTTYPE_LPEVENT,eventhdlr,nullptr,-1));return SCIP_OKAY;}
// In each root round of the first run, while roundClocks lasts, this separator sets the solving clock to the round's
// value and forces a valid row into the LP, so that every round finds a cut. roundPackings records the long packings
// that had run when each round started.
static std::vector<double> roundClocks;static std::vector<int> roundPackings;
static SCIP_DECL_SEPAEXECLP(productiveRound)
{
   (void)allowlocal;
   *result=SCIP_DIDNOTRUN;
   if(depth!=0 || SCIPgetNRuns(scip)!=1 || roundPackings.size()>=roundClocks.size()) return SCIP_OKAY;
   roundPackings.push_back(latePackings);
   SCIPclockSetTime(scip->stat->solvingtime,roundClocks[roundPackings.size()-1]);
   SCIP_VAR* t[2]; for(int i=0;i<2;++i) SCIP_CALL(SCIPgetTransformedVar(scip,probeVars[i],&t[i]));
   SCIP_ROW* row=nullptr; SCIP_CALL(SCIPcreateEmptyRowSepa(scip,&row,sepa,"productive_round",-20.0-roundPackings.size(),SCIPinfinity(scip),FALSE,FALSE,TRUE));
   SCIP_CALL(SCIPaddVarToRow(scip,row,t[0],1)); SCIP_CALL(SCIPaddVarToRow(scip,row,t[1],1));
   SCIP_Bool infeasible=FALSE; SCIP_CALL(SCIPaddRow(scip,row,TRUE,&infeasible)); SCIP_CALL(SCIPreleaseRow(scip,&row));
   *result=SCIP_SEPARATED;
   return SCIP_OKAY;
}
// A handler of the first LP solve that adds a row to the separation storage, as a plugin may. It discards the row,
// since SCIP expects the storage to be empty after the first LP.
static bool rowAtFirstLp=false;static int firstLpRows=0;
static SCIP_DECL_EVENTEXEC(addRowAtFirstLp)
{
   (void)eventhdlr,(void)event,(void)eventdata;
   SCIP_VAR* t[2]; for(int i=0;i<2;++i) SCIP_CALL(SCIPgetTransformedVar(scip,probeVars[i],&t[i]));
   SCIP_ROW* row=nullptr; SCIP_CALL(SCIPcreateEmptyRowUnspec(scip,&row,"first_lp_row",-100,SCIPinfinity(scip),FALSE,FALSE,TRUE));
   SCIP_CALL(SCIPaddVarToRow(scip,row,t[0],1)); SCIP_CALL(SCIPaddVarToRow(scip,row,t[1],1));
   SCIP_Bool infeasible=FALSE; SCIP_CALL(SCIPaddRow(scip,row,TRUE,&infeasible)); SCIP_CALL(SCIPreleaseRow(scip,&row));
   SCIP_CALL(SCIPclearCuts(scip)); ++firstLpRows;
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT(catchFirstLp){SCIP_CALL(SCIPcatchEvent(scip,SCIP_EVENTTYPE_FIRSTLPSOLVED,eventhdlr,nullptr,nullptr));return SCIP_OKAY;}
static SCIP_DECL_EVENTEXEC(ignoreEvent){(void)scip,(void)eventhdlr,(void)event,(void)eventdata;return SCIP_OKAY;}
static SCIP_DECL_EVENTINITSOL(startTiming)
{
   (void)eventhdlr;
   if(startLimit>=0) SCIP_CALL(SCIPsetRealParam(scip,"limits/time",startLimit));
   if(startClock>=0) SCIPclockSetTime(scip->stat->solvingtime,startClock);
   if(startSwitch) SCIP_CALL(SCIPsetBoolParam(scip,startSwitch,startValue));
   initsolEntries=caughtEntries(scip,initsolMask);
   return SCIP_OKAY;
}
// The odd unit triangle min z s.t. z >= sum of scale*y_i*y_j - scale*y_i - offset over its edges, with objective offset
// offset; its floor is -scale.
static void carrierModel(SCIP* s,SCIP_VAR* y[3],SCIP_VAR*& z,double offset,double scale)
{
 for(int i=0;i<3;++i){char name[8];std::snprintf(name,8,"x%d",i);call(SCIPcreateVarBasic(s,&y[i],name,0,1,0,SCIP_VARTYPE_BINARY));call(SCIPaddVar(s,y[i]));}
 call(SCIPcreateVarBasic(s,&z,"z",-offset-10*scale,-offset+10*scale,1,SCIP_VARTYPE_CONTINUOUS));call(SCIPaddVar(s,z));call(SCIPaddOrigObjoffset(s,offset));
 SCIP_VAR* vars[4]={z,y[0],y[1],y[2]};double lin[4]={1,scale,scale,scale};SCIP_VAR* left[3]={y[0],y[0],y[1]};SCIP_VAR* right[3]={y[1],y[2],y[2]};double quad[3]={-scale,-scale,-scale};SCIP_CONS*c=nullptr;
 call(SCIPcreateConsBasicQuadraticNonlinear(s,&c,"carrier",4,vars,lin,3,left,right,quad,-offset,SCIPinfinity(s)));call(SCIPaddCons(s,c));call(SCIPreleaseCons(s,&c));
}
static int latePackingTest(double timelimit,double rootclock,double offset=0,bool cuts=false,double scale=1,bool outside=true)
{
 rootClock=rootclock;rootSeparated=false;probeCalls=0;firstLpRows=0;initsolEntries=-1;rootEntries=-1;
 latePackings=0;skippedPackings=0;skippedLate=0;publications=0;conversionRefusals=0;packingArcs=0;SCIP*s=nullptr;call(SCIPcreate(&s));call(SCIPincludeDefaultPlugins(s));
 SCIP_MESSAGEHDLR* messages=nullptr;
 call(SCIPmessagehdlrCreate(&messages,FALSE,nullptr,FALSE,nullptr,nullptr,countLatePackings,nullptr,nullptr));
 call(SCIPsetMessagehdlr(s,messages));call(SCIPmessagehdlrRelease(&messages));
 call(SCIPcreateProbBasic(s,"late long packing"));
 call(SCIPsetBoolParam(s,"separating/frustratedcycles/enabled",TRUE));call(SCIPsetBoolParam(s,"separating/frustratedcycles/bounds",TRUE));
 call(SCIPsetBoolParam(s,"separating/frustratedcycles/cuts",cuts));call(SCIPsetBoolParam(s,"separating/frustratedcycles/outsidetree",outside));
 call(SCIPsetIntParam(s,"presolving/maxrounds",0));call(SCIPsetRealParam(s,"limits/time",timelimit));call(SCIPsetHeuristics(s,SCIP_PARAMSETTING_OFF,TRUE));
 SCIP_VAR* y[3];SCIP_VAR*z=nullptr;carrierModel(s,y,z,offset,scale);
 probeVars[0]=z;probeVars[1]=y[0];
 bool rootplugin=rootclock>=0 || disableAtRoot || probeInReserve;
 if(rootplugin){SCIP_SEPA* sepa=nullptr;call(SCIPincludeSepaBasic(s,&sepa,"rootclock","moves the solving clock in the first root round",-10000,0,1.0,FALSE,FALSE,moveRootClock,nullptr,nullptr));}
 if(startLimit>=0 || startClock>=0 || startSwitch || rootplugin){SCIP_EVENTHDLR*h=nullptr;call(SCIPincludeEventhdlrBasic(s,&h,"starttiming","sets the limit, clock and mode after INITSOL",ignoreEvent,nullptr));call(SCIPsetEventhdlrInitsol(s,h,startTiming));}
 bool trigger=triggerAt!=SCIP_EVENTTYPE_DISABLED;
 triggered=false;inEvent=false;nestedBoundEvents=0;separatedInEvent=0;
 if(trigger || watchNesting){SCIP_EVENTHDLR*h=nullptr;call(SCIPincludeEventhdlrBasic(s,&h,"triggerstop","stops the solve at a root event",triggerStop,nullptr));call(SCIPsetEventhdlrInit(s,h,catchTrigger));}
 if(watchNesting){SCIP_EVENTHDLR*h=nullptr;call(SCIPincludeEventhdlrBasic(s,&h,"eventlast","marks the end of an event",leaveEvent,nullptr));call(SCIPsetEventhdlrInitsol(s,h,catchEventLast));call(SCIPsetEventhdlrExitsol(s,h,dropEventLast));}
 roundPackings.clear();
 if(!roundClocks.empty()){SCIP_SEPA* sepa=nullptr;call(SCIPincludeSepaBasic(s,&sepa,"productive","finds a cut in each root round",100000,0,1.0,FALSE,FALSE,productiveRound,nullptr,nullptr));}
 if(rowAtFirstLp){SCIP_EVENTHDLR*h=nullptr;call(SCIPincludeEventhdlrBasic(s,&h,"firstlprow","adds a row at the first LP solve",addRowAtFirstLp,nullptr));call(SCIPsetEventhdlrInit(s,h,catchFirstLp));}
 call(SCIPsolve(s));
 if(rootplugin) check(rootSeparated,"the root clock separator did not run");
 if(trigger) check(triggered,"the stopping event did not occur at the root");
 if(rowAtFirstLp) check(firstLpRows>=1,"no row was added at the first LP solve");
 if(!roundClocks.empty()) check(roundPackings.size()==roundClocks.size() && SCIPgetStatus(s)==SCIP_STATUS_TIMELIMIT,"root rounds did not all find a cut before the time limit");
 else if(trigger && triggerAction==Trigger::expire) check(SCIPgetStatus(s)==SCIP_STATUS_TIMELIMIT,"moved clock did not reach the time limit");
 else if(trigger && triggerAction==Trigger::ctrlC) check(SCIPgetStatus(s)==SCIP_STATUS_USERINTERRUPT,"Ctrl-C did not interrupt the solve");
 else if((trigger && triggerAction!=Trigger::intoTree) || terminateAtPublication) { SCIPresetInterrupted(); check(SCIPgetStatus(s)==SCIP_STATUS_TERMINATE,"the termination request did not stop the solve"); }
 else check(SCIPgetStatus(s)==SCIP_STATUS_OPTIMAL && SCIPgetReportedDualbound(s)==SCIPgetPrimalbound(s),"late long packing broke the solve");
 if(startSwitch)
 {
  // The switch takes effect at the next solve. Freeing the transformed problem reports the first solve's counters.
  call(SCIPfreeTransform(s)); firstLate=latePackings; firstPublications=publications; firstArcs=packingArcs;
  latePackings=0; skippedLate=0; publications=0; packingArcs=0; rootSeparated=false;
  call(SCIPsolve(s)); check(SCIPgetStatus(s)==SCIP_STATUS_OPTIMAL,"the solve after the switch failed");
 }
 if(disableAtRoot)
 {
  // The feature was disabled during the solve: once the solve is freed, no event stays caught, and enabled again it
  // solves the model afresh.
  SCIP_EVENTTYPE mask; call(SCIPfreeSolve(s,FALSE)); check(caughtEntries(s,mask)==0,"an event stayed caught after the solve");
  call(SCIPfreeTransform(s)); call(SCIPsetBoolParam(s,"separating/frustratedcycles/enabled",TRUE));
  disableAtRoot=false; rootSeparated=false; call(SCIPsolve(s)); disableAtRoot=true;
  check(SCIPgetStatus(s)==SCIP_STATUS_OPTIMAL,"the solve after re-enabling failed");
  call(SCIPfreeSolve(s,FALSE)); check(caughtEntries(s,mask)==0,"an event stayed caught after the second solve");
 }
 for(auto&v:y)call(SCIPreleaseVar(s,&v));call(SCIPreleaseVar(s,&z));call(SCIPfree(&s));
 return latePackings;
}
static void latePackingTests()
{
 check(latePackingTest(1e20,-1)==0 && packingArcs>0,"long packing waited without a time limit");
 check(latePackingTest(30,-1,0,false,1,false)==0 && packingArcs>0,"long packing waited in the tree");
 check(latePackingTest(30,-1)==0 && skippedPackings==0 && publications==1,"root did not offer its floor exactly once");
 check(latePackingTest(30,20)==0,"long packing ran after half of the time limit");
 check(latePackingTest(30,28)==1,"long packing did not run in the final reserve");
 check(skippedPackings==0 && publications>=1,"small objective skipped its packing");
 // The root itself in the reserve offers its floor once: the long packing it runs cannot raise the bound of the odd
 // unit triangle, which already attains the cap.
 startClock=28; check(latePackingTest(30,-1)==1 && publications==1,"root in the reserve offered an unchanged floor twice"); startClock=-1;
 // A finite limit set after INITSOL, before the root packs, defers the long packing.
 startLimit=30; check(latePackingTest(1e20,28)==1,"long packing ignored a time limit set after INITSOL"); startLimit=-1;
 probeInReserve=true; latePackingTest(30,28); probeInReserve=false;
 check(probeCalls>=1,"frustratedcycles was not called while probing");
 check(probeBefore>=1 && probeLate==0 && probePublications==probeBefore,"checkpoint acted while probing changed the objective");
 check(latePackings==1 && publications>probePublications,"long packing did not run after probing");
 triggerAt=SCIP_EVENTTYPE_LPSOLVED;
 triggerAction=Trigger::expire; int afterlimit=latePackingTest(30,-1);
 check(afterlimit==0 && skippedLate==1 && publications==1,"expired checkpoint offered the floor again");
 triggerAction=Trigger::ctrlC; int afterctrlc=latePackingTest(30,-1);
 check(afterctrlc==0 && skippedLate==1 && publications==1,"long packing ran after Ctrl-C");
 triggerAction=Trigger::terminate; int afterterm=latePackingTest(30,-1);
 check(afterterm==0 && skippedLate==1 && publications==1,"long packing ran after a termination request");
 // With the root in the reserve, the root packing would also start its long packing.
 triggerAt=SCIP_EVENTTYPE_NODEFOCUSED; startClock=28; latePackingTest(30,-1); startClock=-1; triggerAt=SCIP_EVENTTYPE_DISABLED;
 check(publications==0 && latePackings==0 && skippedLate==0,"root packed or published after a termination request at its focus");
 // The root's publication raises a termination request: the long packing that runs at once, without a finite limit
 // outside the tree, does not start.
 terminateAtPublication=true;
 latePackingTest(1e20,-1); check(publications==1 && packingArcs==0,"long packing ran after a termination request outside the tree");
 terminateAtPublication=false;
 // Root rounds that all find cuts: the clock reaches the reserve in the first and passes the limit in the third.
 roundClocks={28,29,31};
 check(latePackingTest(30,-1)==1 && roundPackings==std::vector<int>({0,1,1}),"productive root rounds did not run the long packing in the reserve");
 roundClocks.clear();
 // In the tree root focus defers its offer, which would raise the dual bound from minus infinity; the root's
 // separation rounds publish it.
 watchNesting=true;
 latePackingTest(30,-1,0,false,1,false); check(nestedBoundEvents==0 && publications==1,"root focus published into the tree inside its event");
 // A handler of the first root LP calls the separator inside that event, which keeps the root's offer waiting.
 separateAtFirstLp=true;
 latePackingTest(30,-1,0,false,1,false); check(separatedInEvent>=1 && nestedBoundEvents==0 && publications==1,"the separator published into the tree inside an LP event");
 separateAtFirstLp=false;
 // Outside-tree bounds switched off at the root LP solve, which moves the clock into the reserve: the feature is off
 // at once, so the long packing due there does not run and only the root's floor is published.
 triggerAt=SCIP_EVENTTYPE_LPSOLVED; triggerAction=Trigger::intoTree;
 check(latePackingTest(30,-1)==0 && nestedBoundEvents==0 && publications==1,"switching outside-tree bounds off did not turn the feature off");
 triggerAt=SCIP_EVENTTYPE_DISABLED; triggerAction=Trigger::terminate; watchNesting=false;
 // Node focus and LP solves are caught at INITSOL, rows added to the separation storage are not, and the root
 // packing, which defers the long packing, catches nothing.
 latePackingTest(30,20);
 check(initsolEntries>=1 && initsolMask==(SCIP_EVENTTYPE_NODEFOCUSED|SCIP_EVENTTYPE_LPEVENT),"checkpoints caught at INITSOL are not node focus and LP solves");
 check(rootEntries==initsolEntries && rootMask==initsolMask,"an event was caught during the solve");
 // A row added at the first LP solve, with and without a time limit; assertions in SCIP's event filter check that
 // its event is not processed inside the LP event.
 rowAtFirstLp=true; latePackingTest(1e20,-1); latePackingTest(30,-1); rowAtFirstLp=false;
 // Outside-tree bounds switched on after INITSOL: that solve neither packs nor publishes; the next, outside the tree,
 // defers its long packing. Bounds switched off after INITSOL: that solve neither packs nor publishes, nor does the
 // next.
 startSwitch="separating/frustratedcycles/outsidetree"; startValue=TRUE;
 check(latePackingTest(30,-1,0,false,1,false)==0 && firstLate==0 && firstArcs==0 && firstPublications==0,"outside-tree bounds switched on after INITSOL did not turn the feature off");
 check(packingArcs==0 && publications==1,"outside-tree bounds switched on did not take effect at the next transform");
 startSwitch="separating/frustratedcycles/bounds"; startValue=FALSE;
 check(latePackingTest(30,28)==0 && firstLate==0 && firstPublications==0,"bounds switched off after INITSOL did not turn the feature off");
 check(publications==0 && skippedLate==0,"bounds switched off did not take effect at the next transform");
 // The feature disabled after INITSOL, with its events caught: that solve packs and publishes nothing.
 startSwitch="separating/frustratedcycles/enabled"; startValue=FALSE;
 latePackingTest(30,-1); check(firstPublications==0 && firstArcs==0 && firstLate==0,"the feature disabled after INITSOL packed or published");
 startSwitch=nullptr;
 disableAtRoot=true; latePackingTest(30,-1); disableAtRoot=false;
 latePackingTest(30,-1,0,false,std::ldexp(1.,20)); check(skippedPackings==1 && publications==0 && conversionRefusals==0,"cap did not skip a large floor");
 latePackingTest(30,-1,0,true,std::ldexp(1.,20)); check(skippedPackings==0 && publications==0 && conversionRefusals>=1,"cap skipped a floor publish() would accept");
 latePackingTest(30,-1,0,false,std::ldexp(1.,18)); check(skippedPackings==0 && publications==0 && conversionRefusals>=1,"near-boundary floor did not fall through to publish()");
 latePackingTest(30,-1,std::ldexp(1.,30)); check(skippedPackings==1 && publications==0 && conversionRefusals==0,"certain refusal did not skip the packing");
 latePackingTest(30,-1,std::ldexp(1.,30),true); check(skippedPackings==0 && publications==0 && conversionRefusals>=1,"skipped packing would have published a floor");
}

// A solve on a transformed problem that SCIPpresolve(), and possibly a solve under a zero node limit that stops in
// SCIP_STAGE_SOLVING, already used. That solve is freed with the transform kept (freed), or as SCIP's newstart does,
// which marks a restart (newstart). With the switches unchanged the feature runs; with any switch changed it
// subscribes to no event and publishes nothing.
enum class Kept { presolved, freed, newstart };
static void staleSnapshotTest(bool outside,Kept kept,const char* change,SCIP_Bool value)
{
 publications=0;SCIP*s=nullptr;call(SCIPcreate(&s));call(SCIPincludeDefaultPlugins(s));
 SCIP_MESSAGEHDLR* messages=nullptr;
 call(SCIPmessagehdlrCreate(&messages,FALSE,nullptr,FALSE,nullptr,nullptr,countLatePackings,nullptr,nullptr));
 call(SCIPsetMessagehdlr(s,messages));call(SCIPmessagehdlrRelease(&messages));
 call(SCIPcreateProbBasic(s,"stale snapshot"));
 call(SCIPsetBoolParam(s,"separating/frustratedcycles/enabled",TRUE));call(SCIPsetBoolParam(s,"separating/frustratedcycles/bounds",TRUE));
 call(SCIPsetBoolParam(s,"separating/frustratedcycles/outsidetree",outside));call(SCIPsetBoolParam(s,"separating/frustratedcycles/cuts",!outside));
 call(SCIPsetIntParam(s,"presolving/maxrounds",0));call(SCIPsetHeuristics(s,SCIP_PARAMSETTING_OFF,TRUE));
 SCIP_VAR* y[3];SCIP_VAR*z=nullptr;carrierModel(s,y,z,0,1);
 call(SCIPpresolve(s));
 if(kept!=Kept::presolved)
 {
  call(SCIPsetLongintParam(s,"limits/nodes",0));call(SCIPsolve(s));
  SCIP_EVENTTYPE mask;
  check(SCIPgetStage(s)==SCIP_STAGE_SOLVING && SCIPgetStatus(s)==SCIP_STATUS_NODELIMIT && caughtEntries(s,mask)>=1 && publications==0,"the zero node limit solve did not stop in SOLVING before the root");
  call(SCIPfreeSolve(s,kept==Kept::newstart));call(SCIPsetLongintParam(s,"limits/nodes",-1));
  check(caughtEntries(s,mask)==0,"an event stayed caught after the zero node limit solve");
 }
 if(change) call(SCIPsetBoolParam(s,change,value));
 call(SCIPsolve(s));
 check(SCIPgetStatus(s)==SCIP_STATUS_OPTIMAL,"the solve on the kept transform failed");
 SCIP_EVENTTYPE mask;int entries=caughtEntries(s,mask);
 if(change) check(entries==0 && publications==0,"a solve after its switches changed subscribed or published");
 else check(entries>=1 && publications>=1,"a solve with unchanged switches did not run the feature");
 for(auto&v:y)call(SCIPreleaseVar(s,&v));call(SCIPreleaseVar(s,&z));call(SCIPfree(&s));
}
static void staleSnapshotTests()
{
 for(Kept kept : {Kept::presolved,Kept::freed,Kept::newstart}) for(bool outside : {false,true})
 {
  staleSnapshotTest(outside,kept,nullptr,FALSE);
  staleSnapshotTest(outside,kept,"separating/frustratedcycles/enabled",FALSE);
  staleSnapshotTest(outside,kept,"separating/frustratedcycles/outsidetree",!outside);
  staleSnapshotTest(outside,kept,"separating/frustratedcycles/bounds",FALSE);
 }
}

#if defined(__SSE2__)
// A kept transform, then a switch changed (or none): in the next presolve's INITPRE a probe reads the basic-powers
// hook and submits the feasible point y = 0, z = 0 with flush-to-zero and denormals-are-zero set, which the feature's
// admission check refuses. The transform is kept by SCIPpresolve() and SCIPfreeSolve(FALSE), or, with published, by a
// tree solve stopped at its floor's publication and freed by SCIPfreeSolve(TRUE), which keeps the floor. A changed
// switch makes the hooks behave as if the feature were absent: the point is stored and the solve finishes. After a
// publication the hooks stay on: the point is refused and the solve interrupted.
static bool admissionArmed=false,admissionPowers=false,admissionStored=false;static SCIP_VAR* admissionVars[4];
static SCIP_DECL_PRESOLINITPRE(probeAdmission)
{
 (void)presol;
 if(!admissionArmed) return SCIP_OKAY;
 admissionPowers=SCIPfrustratedcyclesBasicPowers(scip);
 SCIP_SOL* sol=nullptr; SCIP_CALL(SCIPcreateSol(scip,&sol,nullptr));
 for(SCIP_VAR* v : admissionVars){SCIP_VAR* tv=nullptr;SCIP_CALL(SCIPgetTransformedVar(scip,v,&tv));SCIP_CALL(SCIPsetSolVal(scip,sol,tv,0.0));}
 unsigned int csr=_mm_getcsr(); _mm_setcsr(csr|0x8040u);
 SCIP_Bool stored=FALSE; SCIP_RETCODE result=SCIPtrySolFree(scip,&sol,FALSE,FALSE,TRUE,TRUE,TRUE,&stored);
 _mm_setcsr(csr); SCIP_CALL(result); admissionStored=stored;
 return SCIP_OKAY;
}
static void admissionTest(bool published,const char* change,SCIP_Bool value)
{
 publications=0;SCIP*s=nullptr;call(SCIPcreate(&s));call(SCIPincludeDefaultPlugins(s));
 SCIP_MESSAGEHDLR* messages=nullptr;
 call(SCIPmessagehdlrCreate(&messages,FALSE,nullptr,FALSE,nullptr,nullptr,countLatePackings,nullptr,nullptr));
 call(SCIPsetMessagehdlr(s,messages));call(SCIPmessagehdlrRelease(&messages));
 call(SCIPcreateProbBasic(s,"admission after a switch change"));
 call(SCIPsetBoolParam(s,"separating/frustratedcycles/enabled",TRUE));call(SCIPsetBoolParam(s,"separating/frustratedcycles/bounds",TRUE));
 call(SCIPsetIntParam(s,"presolving/maxrounds",0));call(SCIPsetHeuristics(s,SCIP_PARAMSETTING_OFF,TRUE));
 SCIP_VAR* y[3];SCIP_VAR*z=nullptr;carrierModel(s,y,z,0,1);admissionVars[0]=z;for(int i=0;i<3;++i)admissionVars[i+1]=y[i];
 SCIP_PRESOL* presol=nullptr;call(SCIPincludePresolBasic(s,&presol,"admissionprobe","submits a candidate at INITPRE",0,0,SCIP_PRESOLTIMING_FAST,nullptr,nullptr));
 call(SCIPsetPresolInitpre(s,presol,probeAdmission));
 admissionArmed=false;admissionPowers=false;admissionStored=false;
 if(published)
 {
  terminateAtPublication=true; call(SCIPsolve(s)); terminateAtPublication=false; SCIPresetInterrupted();
  check(SCIPgetStage(s)==SCIP_STAGE_SOLVING && publications==1 && SCIPgetDualbound(s)>-1.00002,"the tree solve did not stop at its floor's publication");
  call(SCIPfreeSolve(s,TRUE));
 }
 else { call(SCIPpresolve(s)); call(SCIPfreeSolve(s,FALSE)); }
 if(change) call(SCIPsetBoolParam(s,change,value));
 admissionArmed=true;call(SCIPsolve(s));admissionArmed=false;
 if(change && !published) check(!admissionPowers && admissionStored && SCIPgetStatus(s)==SCIP_STATUS_OPTIMAL,"the hooks acted before INITSOL after a switch changed");
 else check(admissionPowers && !admissionStored && SCIPgetStatus(s)==SCIP_STATUS_USERINTERRUPT,"the admission check did not refuse the candidate");
 for(auto&v:y)call(SCIPreleaseVar(s,&v));call(SCIPreleaseVar(s,&z));call(SCIPfree(&s));
}
static void admissionTests()
{
 admissionTest(false,nullptr,FALSE);
 admissionTest(false,"separating/frustratedcycles/enabled",FALSE);
 admissionTest(false,"separating/frustratedcycles/bounds",FALSE);
 admissionTest(true,"separating/frustratedcycles/enabled",FALSE);
}
#else
static void admissionTests() {}
#endif

// A native substitution must hold globally. At a node below the root, an AND w = x*y added for the focused subtree
// only gives no priced product for the edge (x,y); the same AND added globally does.
static SCIP_VAR* andvars[3];static bool localAnd=false,andExercised=false,andMapped=false;
static SCIP_DECL_EVENTEXEC(addAndBelowRoot)
{
   (void)eventhdlr,(void)event,(void)eventdata;
   if(andExercised || SCIPgetDepth(scip)<1) return SCIP_OKAY;
   andExercised=true;
   SCIP_VAR* t[3]; for(int i=0;i<3;++i) SCIP_CALL(SCIPgetTransformedVar(scip,andvars[i],&t[i]));
   SCIP_CONS* c=nullptr;
   SCIP_CALL(SCIPcreateConsAnd(scip,&c,"subtree_and",t[2],2,t,TRUE,TRUE,TRUE,TRUE,TRUE,localAnd,FALSE,FALSE,FALSE,FALSE));
   SCIP_CALL(SCIPaddCons(scip,c));
   check(SCIPconsIsLocal(c)==(localAnd ? TRUE : FALSE) && SCIPconsIsActive(c) && SCIPconsIsChecked(c),"AND premise not added as intended");
   SCIP_CALL(SCIPreleaseCons(scip,&c));
   Model source; source.variables={andvars[0],andvars[1]};
   double payment=0;
   try { Native(scip,source,{}).disagreement({0,1,1,true},payment); andMapped=true; }
   catch(const Refusal& e) { check(std::strcmp(e.what(),"missing native cycle product")==0,"unexpected AND premise refusal"); }
   SCIP_CALL(SCIPinterruptSolve(scip));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT(catchAndFocus){SCIP_CALL(SCIPcatchEvent(scip,SCIP_EVENTTYPE_NODEFOCUSED,eventhdlr,nullptr,nullptr));return SCIP_OKAY;}
static bool globalPremiseTest(bool local)
{
   localAnd=local;andExercised=false;andMapped=false;
   SCIP* s=nullptr;call(SCIPcreate(&s));call(SCIPincludeDefaultPlugins(s));call(SCIPcreateProbBasic(s,"subtree AND"));
   call(SCIPsetIntParam(s,"display/verblevel",0));call(SCIPsetIntParam(s,"presolving/maxrounds",0));
   call(SCIPsetHeuristics(s,SCIP_PARAMSETTING_OFF,TRUE));call(SCIPsetSeparating(s,SCIP_PARAMSETTING_OFF,TRUE));
   // Strong branching and a restart would close this small model at the root; pseudo-cost branching reaches depth 1.
   call(SCIPsetIntParam(s,"presolving/maxrestarts",0));call(SCIPsetIntParam(s,"branching/pscost/priority",1000000));
   const char* names[3]={"x","y","w"};
   for(int i=0;i<3;++i) andvars[i]=variable(s,names[i],0,1,SCIP_VARTYPE_BINARY);
   SCIP_VAR* z=variable(s,"z",0,1,SCIP_VARTYPE_BINARY);
   SCIP_VAR* knap[3]={andvars[0],andvars[1],z};double weights[3]={2,2,2};
   for(SCIP_VAR* v:knap) call(SCIPchgVarObj(s,v,-1));
   SCIP_CONS* c=nullptr;call(SCIPcreateConsBasicLinear(s,&c,"fractional",3,knap,weights,-SCIPinfinity(s),3));call(SCIPaddCons(s,c));call(SCIPreleaseCons(s,&c));
   SCIP_EVENTHDLR* h=nullptr;call(SCIPincludeEventhdlrBasic(s,&h,"subtreeand","adds an AND below the root",addAndBelowRoot,nullptr));call(SCIPsetEventhdlrInit(s,h,catchAndFocus));
   call(SCIPsolve(s));
   check(andExercised,"no node below the root was focused");
   for(auto*& v:andvars) call(SCIPreleaseVar(s,&v));call(SCIPreleaseVar(s,&z));call(SCIPfree(&s));
   return andMapped;
}

// The floor bounds the objective over the current columns only, so with an active pricer nothing is published, in
// the tree as outside it.
static SCIP_DECL_PRICERREDCOST(priceNothing){(void)scip,(void)pricer,(void)lowerbound,(void)stopearly;*result=SCIP_SUCCESS;return SCIP_OKAY;}
static int pricerTest(bool pricer,bool outside)
{
 publications=0;SCIP*s=nullptr;call(SCIPcreate(&s));call(SCIPincludeDefaultPlugins(s));
 SCIP_MESSAGEHDLR* messages=nullptr;
 call(SCIPmessagehdlrCreate(&messages,FALSE,nullptr,FALSE,nullptr,nullptr,countLatePackings,nullptr,nullptr));
 call(SCIPsetMessagehdlr(s,messages));call(SCIPmessagehdlrRelease(&messages));
 call(SCIPcreateProbBasic(s,"pricer guard"));
 call(SCIPsetBoolParam(s,"separating/frustratedcycles/enabled",TRUE));call(SCIPsetBoolParam(s,"separating/frustratedcycles/bounds",TRUE));
 call(SCIPsetBoolParam(s,"separating/frustratedcycles/outsidetree",outside));
 call(SCIPsetIntParam(s,"presolving/maxrounds",0));call(SCIPsetHeuristics(s,SCIP_PARAMSETTING_OFF,TRUE));
 if(pricer){SCIP_PRICER* p=nullptr;call(SCIPincludePricerBasic(s,&p,"nothing","never adds a column",0,FALSE,priceNothing,nullptr,nullptr));call(SCIPactivatePricer(s,p));}
 SCIP_VAR* y[3];
 for(int i=0;i<3;++i){char name[8];std::snprintf(name,8,"x%d",i);call(SCIPcreateVarBasic(s,&y[i],name,0,1,0,SCIP_VARTYPE_BINARY));call(SCIPaddVar(s,y[i]));}
 SCIP_VAR*z=nullptr;call(SCIPcreateVarBasic(s,&z,"z",-10,10,1,SCIP_VARTYPE_CONTINUOUS));call(SCIPaddVar(s,z));
 SCIP_VAR* vars[4]={z,y[0],y[1],y[2]};double lin[4]={1,1,1,1};SCIP_VAR* left[3]={y[0],y[0],y[1]};SCIP_VAR* right[3]={y[1],y[2],y[2]};double quad[3]={-1,-1,-1};SCIP_CONS*c=nullptr;
 call(SCIPcreateConsBasicQuadraticNonlinear(s,&c,"carrier",4,vars,lin,3,left,right,quad,0,SCIPinfinity(s)));call(SCIPaddCons(s,c));call(SCIPreleaseCons(s,&c));
 call(SCIPsolve(s));
 check(SCIPgetStatus(s)==SCIP_STATUS_OPTIMAL,"pricer guard broke the solve");
 for(auto&v:y)call(SCIPreleaseVar(s,&v));call(SCIPreleaseVar(s,&z));call(SCIPfree(&s));
 return publications;
}

// The refusal-only screen refuses a linear row on unit and fixed variables that fails at 1/2, accepts a model whose
// rows hold there, and leaves a row with a variable of another box to the half-point predictor.
static std::string screenTest(double lhs,double rhs,bool wide)
{
 SCIP*s=nullptr;call(SCIPcreate(&s));call(SCIPincludeDefaultPlugins(s));call(SCIPcreateProbBasic(s,"screen"));
 SCIP_VAR* y[3];
 for(int i=0;i<3;++i){char name[8];std::snprintf(name,8,"x%d",i);y[i]=variable(s,name,0,1,SCIP_VARTYPE_BINARY);}
 SCIP_VAR* z=variable(s,"z",-10,10,SCIP_VARTYPE_CONTINUOUS);call(SCIPchgVarObj(s,z,1));
 SCIP_VAR* f=variable(s,"f",1,1,SCIP_VARTYPE_CONTINUOUS);
 SCIP_VAR* w=variable(s,"w",0,2,SCIP_VARTYPE_CONTINUOUS);
 SCIP_VAR* vars[4]={z,y[0],y[1],y[2]};double lin[4]={1,1,1,1};SCIP_VAR* left[3]={y[0],y[0],y[1]};SCIP_VAR* right[3]={y[1],y[2],y[2]};double quad[3]={-1,-1,-1};SCIP_CONS*c=nullptr;
 call(SCIPcreateConsBasicQuadraticNonlinear(s,&c,"carrier",4,vars,lin,3,left,right,quad,0,SCIPinfinity(s)));call(SCIPaddCons(s,c));call(SCIPreleaseCons(s,&c));
 SCIP_VAR* side[4]={y[0],y[1],f,wide ? w : y[2]};double ones[4]={1,1,1,1};
 call(SCIPcreateConsBasicLinear(s,&c,"side",4,side,ones,lhs,rhs));call(SCIPaddCons(s,c));call(SCIPreleaseCons(s,&c));
 std::string reason;
 try { Reader(s).capture(true); } catch(const Refusal& r) { reason=r.what(); }
 for(auto&v:y)call(SCIPreleaseVar(s,&v));call(SCIPreleaseVar(s,&z));call(SCIPreleaseVar(s,&f));call(SCIPreleaseVar(s,&w));call(SCIPfree(&s));
 return reason;
}
// The screen can refuse a model the predictor accepts: a linear-only unit variable y with a positive objective
// coefficient sits at 0 in the predictor, where the side row y <= 1/4 holds, but at 1/2 in the screen. The screen
// runs only outside the tree without cuts, so the cycle-row mode still accepts this model.
static bool screenApplicable=false;
static SCIP_DECL_MESSAGEINFO(checkApplicable)
{
   (void)messagehdlr,(void)file;
   if(msg && std::strstr(msg,"[feature] name=frustrated-cycles applicable=1")) screenApplicable=true;
}
static bool screenModeTest(bool outside)
{
 screenApplicable=false;
 SCIP*s=nullptr;call(SCIPcreate(&s));call(SCIPincludeDefaultPlugins(s));
 SCIP_MESSAGEHDLR* messages=nullptr;
 call(SCIPmessagehdlrCreate(&messages,FALSE,nullptr,FALSE,nullptr,nullptr,checkApplicable,nullptr,nullptr));
 call(SCIPsetMessagehdlr(s,messages));call(SCIPmessagehdlrRelease(&messages));
 call(SCIPcreateProbBasic(s,"screen scope"));
 call(SCIPsetBoolParam(s,"separating/frustratedcycles/enabled",TRUE));call(SCIPsetBoolParam(s,"separating/frustratedcycles/bounds",TRUE));
 call(SCIPsetBoolParam(s,"separating/frustratedcycles/outsidetree",outside));call(SCIPsetBoolParam(s,"separating/frustratedcycles/cuts",!outside));
 call(SCIPsetIntParam(s,"presolving/maxrounds",0));call(SCIPsetLongintParam(s,"limits/nodes",1));
 SCIP_VAR* y[3];
 for(int i=0;i<3;++i){char name[8];std::snprintf(name,8,"x%d",i);y[i]=variable(s,name,0,1,SCIP_VARTYPE_BINARY);}
 SCIP_VAR* z=variable(s,"z",-10,10,SCIP_VARTYPE_CONTINUOUS);call(SCIPchgVarObj(s,z,1));
 SCIP_VAR* u=variable(s,"u",0,1,SCIP_VARTYPE_CONTINUOUS);call(SCIPchgVarObj(s,u,1));
 SCIP_VAR* vars[4]={z,y[0],y[1],y[2]};double lin[4]={1,1,1,1};SCIP_VAR* left[3]={y[0],y[0],y[1]};SCIP_VAR* right[3]={y[1],y[2],y[2]};double quad[3]={-1,-1,-1};SCIP_CONS*c=nullptr;
 call(SCIPcreateConsBasicQuadraticNonlinear(s,&c,"carrier",4,vars,lin,3,left,right,quad,0,SCIPinfinity(s)));call(SCIPaddCons(s,c));call(SCIPreleaseCons(s,&c));
 double one=1;call(SCIPcreateConsBasicLinear(s,&c,"side",1,&u,&one,-SCIPinfinity(s),.25));call(SCIPaddCons(s,c));call(SCIPreleaseCons(s,&c));
 bool predicted=true; try { Reader(s).capture(); } catch(const Refusal&) { predicted=false; }
 check(predicted,"predictor refused the screen's control model");
 call(SCIPsolve(s));call(SCIPfreeTransform(s));
 for(auto&v:y)call(SCIPreleaseVar(s,&v));call(SCIPreleaseVar(s,&z));call(SCIPreleaseVar(s,&u));call(SCIPfree(&s));
 return screenApplicable;
}
static void screenTests()
{
 check(screenTest(2.6,1e20,false)=="half-point affine screen","screen kept a row failing at 1/2");
 check(screenTest(-1e20,2.5,false).empty(),"screen or predictor refused a row holding at 1/2");
 check(screenTest(2.6,1e20,true)=="half-point side-row predictor","screen read a row with a non-unit variable");
 check(!screenModeTest(true),"screen accepted its control model outside the tree");
 check(screenModeTest(false),"screen changed the cycle-row mode's eligibility");
}

static bool refusalMarkerSeen=false;
static SCIP_DECL_MESSAGEINFO(checkRefusalMarker)
{
   double seconds; char ending;
   if(msg && std::sscanf(msg,"[feature] name=frustrated-cycles applicable=0 acted=0 seconds=%lf%c",&seconds,&ending)==2
      && ending=='\n' && std::isfinite(seconds) && seconds>=0) refusalMarkerSeen=true;
}
static void refusalMarkerTest()
{
   refusalMarkerSeen=false;
   SCIP* s=nullptr;call(SCIPcreate(&s));call(SCIPincludeDefaultPlugins(s));
   SCIP_MESSAGEHDLR* messages=nullptr;
   call(SCIPmessagehdlrCreate(&messages,FALSE,nullptr,FALSE,nullptr,nullptr,checkRefusalMarker,nullptr,nullptr));
   call(SCIPsetMessagehdlr(s,messages));call(SCIPmessagehdlrRelease(&messages));
   call(SCIPcreateProbBasic(s,"linear gate refusal"));
   SCIP_VAR* x=variable(s,"x",0,1,SCIP_VARTYPE_CONTINUOUS);call(SCIPchgVarObj(s,x,1));
   call(SCIPsetBoolParam(s,"separating/frustratedcycles/enabled",TRUE));
   call(SCIPsolve(s));call(SCIPfreeTransform(s));
   check(refusalMarkerSeen,"declined gate did not report a parseable measured cost");
   call(SCIPreleaseVar(s,&x));call(SCIPfree(&s));
}

int main(int argc,char** argv)
{
   try
   {
      if( argc==3 && std::strcmp(argv[1],"--capture")==0 )
      {
         SCIP* scip=nullptr; call(SCIPcreate(&scip)); call(SCIPincludeDefaultPlugins(scip));
         call(SCIPsetIntParam(scip,"display/verblevel",0)); call(SCIPreadProb(scip,argv[2],nullptr));
         try
         {
            Model data=Reader(scip).capture();
            std::cout<<std::setprecision(17)<<"frustrated-cycles applicable=1 atoms="<<data.atoms.size()<<" K="<<data.constant.lo()<<" H="<<data.half.hi()<<"\n";
         }
         catch( const Refusal& reason ) { std::cout<<"frustrated-cycles applicable=0 reason="<<reason.what()<<"\n"; }
         call(SCIPfree(&scip));
      }
      else { fcRegression::exactAndOperandsTest(); check(std::abs(fcRegression::factorAdapterTest(false)-fcRegression::factorAdapterTest(true))<1e-10,"negated stored side changed payment"); fcRegression::storedCycleTest(false); fcRegression::storedCycleTest(true); fcRegression::storedCycleTest(true,true); arithmeticTests(); graphTests(); andTests(); factorTests(false); factorTests(true); pricingTest(); refusalMarkerTest(); restartTest(0); restartTest(0,true); restartTest(std::ldexp(1.,20)); restartTest(std::ldexp(1.,53)); restartTest(0,false,true); restartTest(0,true,true); restartTest(0,false,true); check(restartActive,"a restart turned the unchanged feature off"); switchBeforeRestart=true; restartTest(0,false,true); switchBeforeRestart=false; check(!restartActive,"a restart kept the feature after a switch changed"); screenTests(); latePackingTests(); staleSnapshotTests(); admissionTests(); check(globalPremiseTest(false) && !globalPremiseTest(true),"local AND premise priced into a native substitution"); check(pricerTest(false,false)>=1 && pricerTest(false,true)>=1,"pricer guard control published nothing"); check(pricerTest(true,false)==0 && pricerTest(true,true)==0,"floor published with an active pricer"); std::cout<<"frustrated-cycle native tests passed\n"; }
      return 0;
   }
   catch( const std::exception& reason ) { std::cerr<<reason.what()<<"\n"; return 1; }
}
