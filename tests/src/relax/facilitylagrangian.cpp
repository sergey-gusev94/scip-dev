/** Standalone regression checks of facility pricing and root objective mapping.
 * Compile this translation unit with SCIP's ordinary library dependencies.
 */
#include "scip/relax_facilitylagrangian.cpp"
/* Not every plugin header declares C linkage itself. */
extern "C" {
#include "scip/scipdefplugins.h"
}
#include "scip/pub_heur.h"
#include "scip/pub_message.h"
#include "scip/pub_presol.h"
#include "scip/pub_relax.h"
#include <iostream>
#include <random>

/* The default plugins without this relaxator, for the registration check. */
#define SCIPincludeDefaultPlugins facilityBaselinePlugins
#define SCIPincludeRelaxFacilitylagrangian(scip) SCIP_OKAY
/* The benchmark has CONOPT off; its unexported include routine is a no-op. */
#ifndef SCIP_WITH_CONOPT
#define SCIPincludeNlpSolverConopt(scip) SCIP_OKAY
#endif
#include "scip/scipdefplugins.c"
#undef SCIPincludeDefaultPlugins
#undef SCIPincludeRelaxFacilitylagrangian
#ifndef SCIP_WITH_CONOPT
#undef SCIPincludeNlpSolverConopt
#endif

static void checkImpl(bool value,int line) { if(!value) throw std::runtime_error("facility regression failed at line "+std::to_string(line)); }
#define check(value) checkImpl((value),__LINE__)
static bool cutoffseen=false;
static SCIP_DECL_RELAXEXEC(fixAssignmentByCutoff)
{
   using namespace facility;
   *result=SCIP_DIDNOTRUN;
   if(cutoffseen) return SCIP_OKAY;
   auto state=facilityData(SCIPfindRelax(scip,"facilitylagrangian"));
   check(state->structure!=nullptr);
   auto& structure=*state->structure;
   // The known incumbent has objective 2, equal to this fixture's exact
   // optimum. A cutoff-conditioned reduction may discard tied optima.
   check(SCIPgetPrimalbound(scip)<=2.0);
   Q before=structure.certify({100.0});
   int original=structure.blocks[0].z.at(0).convert_to<int>();
   SCIP_VAR* transformed=nullptr;
   SCIP_CALL(SCIPgetTransformedVar(scip,structure.d.vars[original],&transformed));
   SCIP_Bool infeasible=FALSE,tightened=FALSE;
   SCIP_CALL(SCIPtightenVarUbGlobal(scip,transformed,0.0,TRUE,&infeasible,&tightened));
   check(!infeasible && tightened);
   check(structure.d.ub[original]==1 && structure.certify({100.0})==before);
   cutoffseen=true;
   return SCIP_OKAY;
}
static void cutoffRegression()
{
   SCIP* scip=nullptr; check(SCIPcreate(&scip)==SCIP_OKAY);
   check(SCIPincludeDefaultPlugins(scip)==SCIP_OKAY);
   check(SCIPsetBoolParam(scip,"relaxing/facilitylagrangian/enabled",TRUE)==SCIP_OKAY);
   check(SCIPsetIntParam(scip,"presolving/maxrounds",0)==SCIP_OKAY);
   check(SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE)==SCIP_OKAY);
   SCIP_RELAX* test=nullptr;
   check(SCIPincludeRelaxBasic(scip,&test,"cutofffixture","cutoff fixing before facility pricing",3,0,fixAssignmentByCutoff,nullptr)==SCIP_OKAY);
   check(SCIPcreateProbBasic(scip,"cutoff-fixed-assignment")==SCIP_OKAY);
   SCIP_VAR* vv[7];
   for(int i=0;i<7;++i)
   {
      std::string name="v"+std::to_string(i);
      check(SCIPcreateVarBasic(scip,&vv[i],name.c_str(),i==6 ? -SCIPinfinity(scip):0,
         i==6 ? SCIPinfinity(scip):(i<4 ? 1:10),i<2 || i==6 ? 1:0,
         i<4 ? SCIP_VARTYPE_BINARY:SCIP_VARTYPE_CONTINUOUS)==SCIP_OKAY);
      check(SCIPaddVar(scip,vv[i])==SCIP_OKAY);
   }
   std::vector<facility::Row> rows={facility::row({{2,1},{3,1}},true,1),
      facility::row({{2,1},{0,-1}},false,0),facility::row({{3,1},{1,-1}},false,0),
      facility::row({{4,1},{2,-1}},true,0),facility::row({{5,1},{3,-1}},true,0)};
   for(auto& r:rows)
   {
      std::vector<SCIP_VAR*> vars; std::vector<double> co;
      for(auto& p:r.a) { vars.push_back(vv[p.first]); co.push_back(p.second.convert_to<double>()); }
      SCIP_CONS* c=nullptr;
      check(SCIPcreateConsBasicLinear(scip,&c,"row",(int)vars.size(),vars.data(),co.data(),
         r.eq ? r.rhs.convert_to<double>():-SCIPinfinity(scip),r.rhs.convert_to<double>())==SCIP_OKAY);
      check(SCIPaddCons(scip,c)==SCIP_OKAY); check(SCIPreleaseCons(scip,&c)==SCIP_OKAY);
   }
   SCIP_EXPR* children[3];
   for(int j=0;j<2;++j)
   {
      SCIP_EXPR* v=nullptr; check(SCIPcreateExprVar(scip,&v,vv[4+j],nullptr,nullptr)==SCIP_OKAY);
      check(SCIPcreateExprPow(scip,&children[j],v,0.5,nullptr,nullptr)==SCIP_OKAY);
      check(SCIPreleaseExpr(scip,&v)==SCIP_OKAY);
   }
   check(SCIPcreateExprVar(scip,&children[2],vv[6],nullptr,nullptr)==SCIP_OKAY);
   double co[3]={1,1,-1}; SCIP_EXPR* expr=nullptr;
   check(SCIPcreateExprSum(scip,&expr,3,children,co,0,nullptr,nullptr)==SCIP_OKAY);
   SCIP_CONS* c=nullptr; check(SCIPcreateConsBasicNonlinear(scip,&c,"objective",expr,-SCIPinfinity(scip),0)==SCIP_OKAY);
   check(SCIPaddCons(scip,c)==SCIP_OKAY); check(SCIPreleaseCons(scip,&c)==SCIP_OKAY);
   check(SCIPreleaseExpr(scip,&expr)==SCIP_OKAY);
   for(auto& child:children) check(SCIPreleaseExpr(scip,&child)==SCIP_OKAY);
   SCIP_SOL* sol=nullptr; check(SCIPcreateOrigSol(scip,&sol,nullptr)==SCIP_OKAY);
   for(int i:{0,2,4,6}) check(SCIPsetSolVal(scip,sol,vv[i],1)==SCIP_OKAY);
   SCIP_Bool stored=FALSE; check(SCIPaddSolFree(scip,&sol,&stored)==SCIP_OKAY); check(stored);
   check(SCIPsolve(scip)==SCIP_OKAY); check(cutoffseen);
   auto state=facilityData(SCIPfindRelax(scip,"facilitylagrangian")); check(state->valid);
   for(auto& v:vv) check(SCIPreleaseVar(scip,&v)==SCIP_OKAY);
   check(SCIPfree(&scip)==SCIP_OKAY);
}
struct ServiceFixture
{
   facility::Data d;
   int y,ell,net=-1,aggregate,carrier;
   std::vector<int> suppliers,z,items;
   int var(bool binary=false, double upper=100)
   {
      int v=(int)d.vars.size(); d.vars.push_back(nullptr); d.lb.push_back(0); d.ub.push_back(upper);
      if(binary) d.binaries.insert(v); return v;
   }
   ServiceFixture(bool flow)
   {
      using namespace facility;
      y=var(true,1); suppliers={var(true,1),var(true,1)}; z={var(true,1),var(true,1)};
      ell=var(false,10); items={var(),var()}; aggregate=var();
      if(!flow) net=var(false,10);
      d.linear[y]=1;
      d.rows.push_back(row({{suppliers[0],1},{suppliers[1],1},{y,-1}},true,0));
      Coeffs ag{{aggregate,1}};
      for(int k=0;k<2;++k)
      {
         d.roots[items[k]]={1,0}; d.rows.push_back(row({{z[k],1}},true,1));
         d.rows.push_back(row({{z[k],1},{y,-1}},false,0));
         int w=var(),wp=var();
         d.rows.push_back(row({{w,1},{wp,1},{ell,-1}},true,0));
         d.rows.push_back(row({{w,1},{z[k],-10}},false,0));
         d.rows.push_back(row({{wp,1},{z[k],10}},false,10));
         d.rows.push_back(row({{items[k],-1},{w,1},{z[k],k+1}},false,0));
         if(flow) ag[w]=k+1;
         else
         {
            int nw=var(),np=var();
            d.rows.push_back(row({{nw,1},{np,1},{net,-1}},true,0));
            d.rows.push_back(row({{nw,1},{z[k],-10}},false,0));
            d.rows.push_back(row({{np,1},{z[k],10}},false,10)); ag[nw]=-(k+1);
            for(int x:suppliers)
            {
               int a=var(false,1); d.linear[a]=1;
               d.rows.push_back(row({{a,1},{x,-1}},false,0));
               d.rows.push_back(row({{a,1},{z[k],-1}},false,0));
               d.rows.push_back(row({{x,1},{z[k],1},{a,-1}},false,1));
            }
         }
      }
      if(flow) for(int sys=0;sys<2;++sys)
      {
         Coeffs balance{{z[0],-(sys+1)},{z[1],-(sys+2)}};
         int M=2*sys+3;
         for(int i=0;i<2;++i)
         {
            int f=var(); balance[f]=1;
            d.rows.push_back(row({{f,1},{suppliers[i],-M}},false,0));
            if(sys==0) ag[f]=-(6+2*i);
            else d.linear[f]=1;
         }
         int slack=var(); balance[slack]=1;
         d.rows.push_back(row(balance,true,0));
         d.rows.push_back(row({{slack,1},{y,M}},false,M));
      }
      else d.rows.push_back(row({{ell,-1},{net,-1},{suppliers[0],6},{suppliers[1],8}},false,0));
      d.rows.push_back(row(ag,true,0)); d.roots[aggregate]={1,0};
      carrier=var(false,1e20); d.carrier=carrier; d.lb[carrier]=-Q(1e20);
   }
};
static SCIP* nativeFixture(ServiceFixture& f)
{
   using namespace facility;
   SCIP* scip=nullptr; check(SCIPcreate(&scip)==SCIP_OKAY); check(SCIPincludeDefaultPlugins(scip)==SCIP_OKAY);
   check(SCIPcreateProbBasic(scip,"service-fixture")==SCIP_OKAY);
   for(int v=0;v<(int)f.d.vars.size();++v)
   {
      SCIP_VAR* var=nullptr; std::string name="v"+std::to_string(v);
      check(SCIPcreateVarBasic(scip,&var,name.c_str(),down(f.d.lb[v]),up(f.d.ub[v]),v==f.carrier ? 1:down(get(f.d.linear,v)),f.d.binaries.count(v) ? SCIP_VARTYPE_BINARY:SCIP_VARTYPE_CONTINUOUS)==SCIP_OKAY);
      check(SCIPaddVar(scip,var)==SCIP_OKAY); f.d.vars[v]=var; check(SCIPreleaseVar(scip,&var)==SCIP_OKAY);
   }
   for(auto& r:f.d.rows)
   {
      std::vector<SCIP_VAR*> vars; std::vector<double> co;
      for(auto& p:r.a) { vars.push_back(f.d.vars[p.first]); co.push_back(down(p.second)); }
      SCIP_CONS* cons=nullptr;
      check(SCIPcreateConsBasicLinear(scip,&cons,"row",(int)vars.size(),vars.data(),co.data(),r.eq ? down(r.rhs):-SCIPinfinity(scip),down(r.rhs))==SCIP_OKAY);
      check(SCIPaddCons(scip,cons)==SCIP_OKAY); check(SCIPreleaseCons(scip,&cons)==SCIP_OKAY);
   }
   std::vector<SCIP_EXPR*> children; std::vector<double> coefficients;
   for(auto& r:f.d.roots)
   {
      SCIP_EXPR* var=nullptr,*rootexpr=nullptr; check(SCIPcreateExprVar(scip,&var,f.d.vars[r.first],nullptr,nullptr)==SCIP_OKAY);
      check(SCIPcreateExprPow(scip,&rootexpr,var,0.5,nullptr,nullptr)==SCIP_OKAY); check(SCIPreleaseExpr(scip,&var)==SCIP_OKAY);
      children.push_back(rootexpr); coefficients.push_back(down(r.second.first));
   }
   SCIP_EXPR* carrier=nullptr,*expr=nullptr; check(SCIPcreateExprVar(scip,&carrier,f.d.vars[f.carrier],nullptr,nullptr)==SCIP_OKAY);
   children.push_back(carrier); coefficients.push_back(-1);
   check(SCIPcreateExprSum(scip,&expr,(int)children.size(),children.data(),coefficients.data(),0,nullptr,nullptr)==SCIP_OKAY);
   SCIP_CONS* c=nullptr; check(SCIPcreateConsBasicNonlinear(scip,&c,"objective",expr,-SCIPinfinity(scip),0)==SCIP_OKAY);
   check(SCIPaddCons(scip,c)==SCIP_OKAY); check(SCIPreleaseCons(scip,&c)==SCIP_OKAY); check(SCIPreleaseExpr(scip,&expr)==SCIP_OKAY);
   for(auto& e:children) check(SCIPreleaseExpr(scip,&e)==SCIP_OKAY);
   return scip;
}
enum class AuditCase { RestartValid, RestartCrossing, SearchCrossing, RootGuardCrossing };
struct AuditFixture
{
   AuditCase mode;
   ServiceFixture& model;
   facility::Witness witness;
   bool restarted=false, submitted=false;
};

static SCIP_RETCODE submitAuditPoint(SCIP* scip, AuditFixture& fixture)
{
   using namespace facility;
   auto state=facilityData(SCIPfindRelax(scip,"facilitylagrangian"));
   check(state->publications==1 && state->paidok && !state->closed);
   check(!fixture.submitted);
   SCIP_SOL* sol=nullptr;
   SCIP_CALL(SCIPcreateOrigSol(scip,&sol,nullptr));
   for(int v=0;v<(int)fixture.model.d.vars.size();++v)
      SCIP_CALL(SCIPsetSolVal(scip,sol,fixture.model.d.vars[v],down(fixture.witness.point[v])));
   SCIP_VAR* carrier=fixture.model.d.vars[fixture.model.carrier];
   SCIP_Bool stored=FALSE;
   if(fixture.mode==AuditCase::RestartValid)
   {
      SCIP_CALL(SCIPsetSolVal(scip,sol,carrier,up(fixture.witness.submittedupper
         -fixture.model.d.linear[fixture.model.y]-2)));
      double transformed=SCIPgetSolTransObj(scip,sol);
      check(Q(SCIPgetSolOrigObj(scip,sol))>=state->paid);
      check(transformed>=originalBoundToInternal(scip,state->paid) && transformed<state->lastpublished);
      SCIP_CALL(SCIPtrySolFree(scip,&sol,FALSE,TRUE,TRUE,TRUE,TRUE,&stored));
   }
   else
   {
      // Inject a point through an unchecked route to exercise the audit
      // independently of the original-model adoption check.
      SCIPremoveAdoptionCheck(scip,facilityAdoption,state);
      SCIP_CALL(SCIPsetSolVal(scip,sol,carrier,-100.0));
      check(Q(SCIPgetSolOrigObj(scip,sol))<state->paid);
      SCIP_CALL(SCIPaddSolFree(scip,&sol,&stored));
   }
   check(stored);
   fixture.submitted=true;
   return SCIP_OKAY;
}

static SCIP_DECL_RELAXEXEC(restartFixture)
{
   *result=SCIP_DIDNOTRUN;
   auto& fixture=*reinterpret_cast<AuditFixture*>(SCIPrelaxGetData(relax));
   auto facilityrelax=SCIPfindRelax(scip,"facilitylagrangian");
   auto state=facilityData(facilityrelax);
   if(state->publications==0 || fixture.restarted || fixture.submitted)
      return SCIP_OKAY;
   if(fixture.mode==AuditCase::RootGuardCrossing)
   {
      check(state->filterpos>=0);
      SCIP_CALL(eventExitFacility(scip,SCIPfindEventhdlr(scip,"facilitylagrangian")));
      SCIP_CALL(submitAuditPoint(scip,fixture));
      check(state->contractfailures==0);
      SCIP_Real bound;
      SCIP_RESULT guardresult;
      // Exercise the next root check without generating another solution event.
      SCIP_CALL(relaxExecFacility(scip,facilityrelax,&bound,&guardresult));
      check(guardresult==SCIP_DIDNOTRUN && state->publications==1);
      return SCIP_OKAY;
   }
   if(fixture.mode==AuditCase::SearchCrossing)
      return submitAuditPoint(scip,fixture);
   fixture.restarted=true;
   SCIP_CALL(SCIPrestartSolve(scip));
   SCIP_CALL(SCIPinterruptSolve(scip));
   *result=SCIP_SUSPENDED;
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(restartPresolve)
{
   *result=SCIP_DIDNOTFIND;
   auto& fixture=*reinterpret_cast<AuditFixture*>(SCIPpresolGetData(presol));
   if(SCIPgetNRuns(scip)!=2 || fixture.submitted)
      return SCIP_OKAY;
   if(fixture.mode==AuditCase::RestartCrossing)
      return submitAuditPoint(scip,fixture);
   SCIP_VAR* opening=nullptr;
   SCIP_CALL(SCIPgetTransformedVar(scip,fixture.model.d.vars[fixture.model.y],&opening));
   SCIP_Bool infeasible=FALSE, fixed=FALSE;
   double offset=SCIPgetTransObjoffset(scip);
   SCIP_CALL(SCIPfixVar(scip,opening,1.0,&infeasible,&fixed));
   check(fixed && !infeasible && SCIPgetTransObjoffset(scip)>offset);
   ++*nfixedvars;
   *result=SCIP_SUCCESS;
   return SCIP_OKAY;
}

static SCIP_DECL_HEUREXEC(secondRoot)
{
   *result=SCIP_DIDNOTRUN;
   auto& fixture=*reinterpret_cast<AuditFixture*>(SCIPheurGetData(heur));
   if(SCIPgetNRuns(scip)==2 && !fixture.submitted)
   {
      SCIP_CALL(submitAuditPoint(scip,fixture));
      *result=SCIP_FOUNDSOL;
   }
   return SCIP_OKAY;
}

static SCIP_DECL_RELAXEXEC(storeUncoveredPoint)
{
   *result=SCIP_DIDNOTRUN;
   auto& model=*reinterpret_cast<ServiceFixture*>(SCIPrelaxGetData(relax));
   if(SCIPgetDepth(scip)!=0 || SCIPgetNSols(scip)!=0)
      return SCIP_OKAY;
   SCIP_SOL* sol=nullptr;
   SCIP_CALL(SCIPcreateOrigSol(scip,&sol,nullptr));
   SCIP_CALL(SCIPsetSolVal(scip,sol,model.d.vars[model.y],0.5));
   SCIP_CALL(SCIPsetSolVal(scip,sol,model.d.vars[model.carrier],1000.0));
   SCIP_Bool stored=FALSE;
   SCIP_CALL(SCIPaddSolFree(scip,&sol,&stored));
   check(stored);
   return SCIP_OKAY;
}

static void storedAdoptionRegression()
{
   using namespace facility;
   ServiceFixture f(false);
   f.d.linear[f.y]=100;
   f.d.roots[f.aggregate].first=Q(1)/10;
   f.d.ub[f.aggregate]=5;
   SCIP* scip=nativeFixture(f);
   check(SCIPsetPresolving(scip,SCIP_PARAMSETTING_OFF,TRUE)==SCIP_OKAY);
   check(SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE)==SCIP_OKAY);
   check(SCIPsetLongintParam(scip,"limits/nodes",1)==SCIP_OKAY);
   SCIP_RELAX* injector=nullptr;
   check(SCIPincludeRelaxBasic(scip,&injector,"uncoveredpoint","store a point above the paid bound",3,0,
      storeUncoveredPoint,reinterpret_cast<SCIP_RELAXDATA*>(&f))==SCIP_OKAY);
   check(SCIPsolve(scip)==SCIP_OKAY);
   auto state=facilityData(SCIPfindRelax(scip,"facilitylagrangian"));
   check(state->paidok && state->storedadoptionrefusals>0 && state->publications==0);
   check(SCIPgetNAdoptionChecks(scip)==0);
   check(SCIPfree(&scip)==SCIP_OKAY);
}

static SCIP_DECL_MESSAGEINFO(captureAuditLog)
{
   if(msg)
      *reinterpret_cast<std::string*>(SCIPmessagehdlrGetData(messagehdlr))+=msg;
}

static void auditRegressions()
{
   using namespace facility;
   for(AuditCase mode:{AuditCase::RestartValid,AuditCase::RestartCrossing,AuditCase::SearchCrossing,
                      AuditCase::RootGuardCrossing})
   {
      ServiceFixture f(false);
      f.d.linear[f.y]=100;
      f.d.roots[f.aggregate].first=Q(1)/10;
      f.d.ub[f.aggregate]=5;
      Work work; work.end=std::chrono::steady_clock::now()+std::chrono::seconds(30);
      Structure structure(f.d,work);
      auto& options=structure.blocks[0].options;
      auto option=std::find_if(options.begin(),options.end(),[](const auto& o) { return o.ell==6 && o.nu==0; });
      check(option!=options.end());
      AuditFixture fixture{mode,f,witness(structure,{{0,int(option-options.begin()),{0,1},0}})};
      SCIP* scip=nativeFixture(f);
      std::string messages;
      if(mode==AuditCase::RootGuardCrossing)
      {
         SCIP_MESSAGEHDLR* handler=nullptr;
         check(SCIPmessagehdlrCreate(&handler,FALSE,nullptr,FALSE,nullptr,nullptr,captureAuditLog,nullptr,
            reinterpret_cast<SCIP_MESSAGEHDLRDATA*>(&messages))==SCIP_OKAY);
         check(SCIPsetMessagehdlr(scip,handler)==SCIP_OKAY);
         check(SCIPmessagehdlrRelease(&handler)==SCIP_OKAY);
      }
      check(SCIPsetBoolParam(scip,"relaxing/facilitylagrangian/enabled",TRUE)==SCIP_OKAY);
      check(SCIPsetPresolving(scip,SCIP_PARAMSETTING_OFF,TRUE)==SCIP_OKAY);
      check(SCIPsetIntParam(scip,"presolving/maxrounds",1)==SCIP_OKAY);
      check(SCIPsetIntParam(scip,"presolving/maxrestarts",2)==SCIP_OKAY);
      check(SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE)==SCIP_OKAY);
      SCIP_RELAX* restart=nullptr;
      check(SCIPincludeRelaxBasic(scip,&restart,"restartfixture","exercise the audit after publication",1,0,
         restartFixture,reinterpret_cast<SCIP_RELAXDATA*>(&fixture))==SCIP_OKAY);
      const bool expectsRestart=mode==AuditCase::RestartValid || mode==AuditCase::RestartCrossing;
      if(expectsRestart)
      {
         SCIP_PRESOL* presol=nullptr;
         check(SCIPincludePresolBasic(scip,&presol,"restartpresolve","exercise the audit in restart presolve",0,2,
            SCIP_PRESOLTIMING_FAST,restartPresolve,reinterpret_cast<SCIP_PRESOLDATA*>(&fixture))==SCIP_OKAY);
      }
      if(mode==AuditCase::RestartValid)
      {
         SCIP_HEUR* heur=nullptr;
         check(SCIPincludeHeurBasic(scip,&heur,"secondroot","submit a valid point after the offset changes",'x',
            100000000,1,0,0,SCIP_HEURTIMING_BEFORENODE,FALSE,secondRoot,
            reinterpret_cast<SCIP_HEURDATA*>(&fixture))==SCIP_OKAY);
      }
      SCIP_RETCODE code=SCIPsolve(scip);
      if(code==SCIP_OKAY && SCIPgetStatus(scip)==SCIP_STATUS_USERINTERRUPT)
         code=SCIPsolve(scip);
      check(fixture.submitted && fixture.restarted==expectsRestart);
      auto state=facilityData(SCIPfindRelax(scip,"facilitylagrangian"));
      if(mode==AuditCase::RestartValid)
      {
         check(code==SCIP_OKAY && SCIPgetStatus(scip)==SCIP_STATUS_OPTIMAL);
         check(state->publications>=2 && state->contractfailures==0);
      }
      else
      {
         check(code==SCIP_INVALIDDATA && SCIPgetStatus(scip)==SCIP_STATUS_UNKNOWN);
         check(state->contractfailures==1);
         if(mode==AuditCase::RootGuardCrossing)
            check(messages.find("[facility-lagrangian] contract_failure root_guard")!=std::string::npos);
      }
      check(SCIPfree(&scip)==SCIP_OKAY);
   }
}

static void serviceRegressions()
{
   using namespace facility;
   for(bool flow:{false,true})
   {
      ServiceFixture f(flow); Work work; work.end=std::chrono::steady_clock::now()+std::chrono::seconds(30);
      Structure s(f.d,work); auto& b=s.blocks[0]; check(b.options.size()==4);
      check(allowance(s)>0);
      {
         // A supplier row stored as 1e-7 (x0 + x1 - y) = 0 is recognized, but
         // SCIP then accepts x0 = x1 = y = 1, which rounds to two suppliers:
         // the rounding margin is negative, so the paid bound refuses.
         auto scaled=f.d;
         for(auto& r:scaled.rows) if(r.eq && r.a.count(f.suppliers[0]) && r.a.count(f.y))
            for(auto& p:r.a) p.second/=10000000;
         Structure tiny(scaled,work); bool paidrefused=false;
         try { allowance(tiny); } catch(const Refuse&) { paidrefused=true; }
         check(paidrefused);
      }
      for(auto& o:b.options)
      {
         std::vector<Q> lam{2,3}; auto value=s.price(b,o,lam).first; Q brute; bool found=false;
         for(int mask=0;mask<4;++mask)
         {
            Q a=o.fixed,w=0;
            for(int k=0;k<2;++k) if(mask&(1<<k)) { a+=o.alpha.at(k).first-lam[k]; w+=o.weights.at(k); }
            Q cost=a+root(w).first; if(!found || cost<brute) { brute=cost; found=true; }
         }
         check(value==brute);
      }
      // Supplier and endpoint search independently enumerated on a fine grid.
      auto limited=master(s,1);
      check(limited.stop=="iterations" && limited.lower>s.certify({0,0}) && limited.lower==s.certify(limited.prices));
      auto m=master(s); auto w=witness(s,m.witness); check(w.upper-m.lower<Q(1)/1000000000);
      double endpoint=up(w.upper);
      for(int i=0;i<2;++i) for(int t=0;t<=100;++t)
      {
         double ell=(6+2*i)*t/100.0,nu=6+2*i-ell;
         double value=1+(flow ? 5:2)+std::sqrt(ell+1)+std::sqrt(ell+2)+std::sqrt(3*nu);
         check(endpoint<=value+1e-12);
      }
      auto equality=f.d; equality.ub[f.items[0]]=9; Structure atcap(equality,work);
      auto bad=f.d; bad.ub[f.items[0]]=Q(std::nextafter(9.0,0.0));
      bool refused=false; try { Structure no(bad,work); } catch(const Refuse&) { refused=true; } check(refused);
      bad=f.d; bad.ub[f.aggregate]=Q(std::nextafter(18.0,0.0)); Structure capped(bad,work);
      refused=false; try { witness(capped,{{0,0,{0,1},0}}); } catch(const Refuse&) { refused=true; } check(refused);
      // Tied suppliers, fixed supplier and endpoint clamps are input premises.
      bad=f.d; bad.lb[f.suppliers[1]]=bad.ub[f.suppliers[1]]=1;
      Structure fixed(bad,work); for(auto& o:fixed.blocks[0].options) check(o.supplier==f.suppliers[1]);
      bad=f.d; bad.ub[f.ell]=2; Structure upperclamp(bad,work);
      check(upperclamp.blocks[0].options[1].ell==2);
      if(!flow) {
         bad=f.d; bad.lb[f.net]=2; Structure lowernet(bad,work);
         check(lowernet.blocks[0].options[1].ell==4 && lowernet.blocks[0].options[1].nu==2);
      }
      else for(auto& o:b.options) if(o.ell==6 || o.ell==8)
         for(auto& v:o.weights) check(v.second==0);
      bad=f.d; bad.lb[f.ell]=9; Structure clamp(bad,work);
      check(clamp.blocks[0].options[0].ell==9 && clamp.blocks[0].options[0].nu==0);
      bad=f.d;
      for(auto& r:bad.rows) {
         if(r.a.count(f.suppliers[1]) && abs(get(r.a,f.suppliers[1]))==8)
            r.a[f.suppliers[1]]=get(r.a,f.suppliers[1])<0 ? -6:6;
         if(flow) for(auto& ff:b.flows) if(ff.x==f.suppliers[1] && get(r.a,ff.v)==-8)
            r.a[ff.v]=-6;
      }
      Structure ties(bad,work);
      check(ties.blocks[0].options[1].ell==6 && ties.blocks[0].options[3].ell==6);
      // Capture rejects flags, repeated stored columns, ranged and infinite sides.
      for(int kind=0;kind<4;++kind)
      {
         SCIP* scip=nativeFixture(f); SCIP_CONS* c=SCIPgetOrigConss(scip)[0];
         if(kind==0) check(SCIPsetConsModifiable(scip,c,TRUE)==SCIP_OKAY);
         if(kind==1) {
            SCIP_VAR* vv[2]={f.d.vars[f.y],f.d.vars[f.y]}; double cc[2]={1,2}; SCIP_CONS* repeated=nullptr;
            check(SCIPcreateConsBasicLinear(scip,&repeated,"repeated",2,vv,cc,-SCIPinfinity(scip),3)==SCIP_OKAY);
            check(SCIPaddCons(scip,repeated)==SCIP_OKAY); check(SCIPreleaseCons(scip,&repeated)==SCIP_OKAY);
         }
         if(kind==2) check(SCIPchgLhsLinear(scip,c,-0.5)==SCIP_OKAY);
         if(kind==3) { check(SCIPchgLhsLinear(scip,c,SCIPinfinity(scip))==SCIP_OKAY); check(SCIPchgRhsLinear(scip,c,SCIPinfinity(scip))==SCIP_OKAY); }
         refused=false; try { capture(scip,work); } catch(const Refuse&) { refused=true; } check(refused);
         check(SCIPfree(&scip)==SCIP_OKAY);
      }
   }
   ServiceFixture f(false); SCIP* scip=nativeFixture(f);
   check(SCIPsetBoolParam(scip,"relaxing/facilitylagrangian/enabled",TRUE)==SCIP_OKAY);
   check(SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE)==SCIP_OKAY);
   check(SCIPsolve(scip)==SCIP_OKAY);
   auto state=facilityData(SCIPfindRelax(scip,"facilitylagrangian"));
   check(state->closed && state->valid && SCIPgetStatus(scip)==SCIP_STATUS_OPTIMAL);
   check(abs(Q(SCIPgetPrimalbound(scip))-state->bound)<=Q(SCIPepsilon(scip)));
   int fixed=0,multi=0;
   for(auto var:f.d.vars) { SCIP_VAR* tr=nullptr; check(SCIPgetTransformedVar(scip,var,&tr)==SCIP_OKAY); if(SCIPvarGetStatus(tr)==SCIP_VARSTATUS_FIXED) ++fixed; if(SCIPvarGetStatus(tr)==SCIP_VARSTATUS_MULTAGGR) ++multi; }
   check(fixed>0 && multi>0);
   // The exception closed the root at D itself, not at the cutoff value.
   check(state->lastpublished==originalBoundToInternal(scip,state->bound));
   // The paid bound is below D. Square roots with zero shift lose up to
   // sqrt(delta) near zero, about 1e-3 per root at unit scale.
   check(state->paidok && state->paid<state->bound && state->bound-state->paid<Q(1)/20);
   check(state->guardrefusals==0 && state->contractfailures==0);
   check(SCIPfree(&scip)==SCIP_OKAY);
}

static bool restrictwitness=false;
static bool witnessguard=false;
static SCIP_VAR* guardedcarrier=nullptr;
static double guardedfloor=0;
static SCIP_DECL_CONSENFOLP(guardEnfoLP) { *result=SCIP_FEASIBLE; return SCIP_OKAY; }
static SCIP_DECL_CONSENFOPS(guardEnfoPS) { *result=SCIP_FEASIBLE; return SCIP_OKAY; }
static SCIP_DECL_CONSLOCK(guardLock) { return SCIP_OKAY; }
static SCIP_DECL_CONSCHECK(guardCheck)
{
   *result=witnessguard && SCIPgetSolVal(scip,sol,guardedcarrier)<guardedfloor
      ? SCIP_INFEASIBLE:SCIP_FEASIBLE;
   return SCIP_OKAY;
}
static SCIP_DECL_RELAXEXEC(restrictWitness)
{
   *result=SCIP_DIDNOTRUN;
   if(!restrictwitness) return SCIP_OKAY;
   restrictwitness=false;
   // An additional native checker rejects this witness while the pre-stored
   // worse incumbent satisfies it. Dropping a constraint only weakens D, so
   // this does not invalidate the captured certificate. Activate the checker
   // only around the real facility callback; ordinary search is unchanged.
   witnessguard=true;
   SCIP_RETCODE code=relaxExecFacility(scip,SCIPfindRelax(scip,"facilitylagrangian"),lowerbound,result);
   witnessguard=false;
   return code;
}
static void incumbentRegressions()
{
   using namespace facility;
   // All cases exercise the real relaxator. Scenario 0 supplies an accepted
   // incumbent whose carrier lies 2^-21 below the exact witness, scenario 3
   // one that lowers a large-cost AND variable by its row tolerance; neither
   // may close on the unpaid D, and the paid bound must stay below both.
   // Scenario 1 rejects the witness natively, scenario 2 supplies it as a
   // duplicate; only scenario 2 closes, under the exception.
   for(int scenario=0;scenario<4;++scenario)
   {
      ServiceFixture f(false); Work work;
      if(scenario==3) for(auto& term:f.d.linear) if(term.first!=f.y) term.second=1000000;
      work.end=std::chrono::steady_clock::now()+std::chrono::seconds(30);
      Structure structure(f.d,work); auto m=master(structure); auto w=witness(structure,m.witness);
      Q linear=0; for(auto& term:f.d.linear) linear+=term.second*w.point[term.first];
      double carrier=up(w.submittedupper-linear);
      w.point[f.carrier]=Q(carrier);
      int lowered=-1;
      if(scenario==3)
         for(auto& b:structure.blocks) for(auto& a:b.ands) if(w.point[a.v]==1) lowered=a.v;
      check(scenario!=3 || lowered>=0);
      SCIP* scip=nativeFixture(f);
      check(SCIPsetBoolParam(scip,"relaxing/facilitylagrangian/enabled",TRUE)==SCIP_OKAY);
      check(SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE)==SCIP_OKAY);
      check(SCIPsetPresolving(scip,SCIP_PARAMSETTING_OFF,TRUE)==SCIP_OKAY);
      if(scenario==1) {
         restrictwitness=true; guardedcarrier=f.d.vars[f.carrier]; guardedfloor=carrier+1e-4;
         check(SCIPincludeConshdlrBasic(scip,nullptr,"witnessguard","test native witness rejection",-1,100000,1,FALSE,
            guardEnfoLP,guardEnfoPS,guardCheck,guardLock,nullptr)==SCIP_OKAY);
         SCIP_RELAX* restriction=nullptr;
         check(SCIPincludeRelaxBasic(scip,&restriction,"witnessrestriction","test current-model witness refusal",3,0,restrictWitness,nullptr)==SCIP_OKAY);
      }
      check(SCIPtransformProb(scip)==SCIP_OKAY);
      SCIP_SOL* sol=nullptr; check(SCIPcreateOrigSol(scip,&sol,nullptr)==SCIP_OKAY);
      for(int v=0;v<(int)f.d.vars.size();++v) {
         double value=down(w.point[v]);
         if(v==f.carrier) value+=scenario==0 ? -std::ldexp(1.0,-21):(scenario==1 ? 1e-3:0);
         if(v==lowered) value=1-9e-7;
         check(SCIPsetSolVal(scip,sol,f.d.vars[v],value)==SCIP_OKAY);
      }
      SCIP_Bool stored=FALSE;
      check(SCIPtrySolFree(scip,&sol,FALSE,TRUE,TRUE,TRUE,TRUE,&stored)==SCIP_OKAY); check(stored);
      double supplied=SCIPgetSolOrigObj(scip,SCIPgetBestSol(scip));
      check(SCIPsolve(scip)==SCIP_OKAY);
      auto data=facilityData(SCIPfindRelax(scip,"facilitylagrangian"));
      check(data->valid && data->paidok && data->guardrefusals==0 && data->contractfailures==0);
      if(scenario==0) check(Q(supplied)<data->bound-Q(1)/1000000000);
      if(scenario==3) check(Q(supplied)<data->bound-Q(1)/2);
      if(scenario!=2) {
         // Refused closing; the paid bound reached the search instead.
         check(!data->closed && data->publications>0);
         check(data->lastpublished==originalBoundToInternal(scip,data->paid));
         check(data->paid<=Q(supplied));
         check(SCIPgetStatus(scip)==SCIP_STATUS_OPTIMAL);
         if(scenario!=1) check(SCIPgetPrimalbound(scip)<=supplied);
         if(scenario==1) check(data->witnessrefusals==1 && data->rejectedwitnesses==1 && data->duplicatewitnesses==0);
         else check(data->witnessrefusals==1);
      }
      else {
         check(data->closed && data->lastpublished==originalBoundToInternal(scip,data->bound));
         check(data->witnessrefusals==0 && data->duplicatewitnesses==1);
      }
      check(SCIPfree(&scip)==SCIP_OKAY);
   }
}

// The carrier enters the epigraph through 50 nested sums 128 + h with
// A = 2^60: at t = -A every addition rounds back, so SCIP accepts
// z = y = s = 1, t = -A although the exact optimum is -A + 6401. The paid
// bound must stay below that accepted objective (reviewer reproducer; the
// error taken as a difference of two rounded estimates gave -A + 2048).
static void carrierErrorRegression()
{
   using namespace facility;
   SCIP* scip=nullptr; check(SCIPcreate(&scip)==SCIP_OKAY); check(SCIPincludeDefaultPlugins(scip)==SCIP_OKAY);
   check(SCIPsetBoolParam(scip,"relaxing/facilitylagrangian/enabled",TRUE)==SCIP_OKAY);
   check(SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE)==SCIP_OKAY);
   check(SCIPsetPresolving(scip,SCIP_PARAMSETTING_OFF,TRUE)==SCIP_OKAY);
   check(SCIPsetLongintParam(scip,"limits/nodes",1)==SCIP_OKAY);
   check(SCIPcreateProbBasic(scip,"carrier-error")==SCIP_OKAY);
   double A=std::ldexp(1.0,60);
   SCIP_VAR *z,*y,*s,*t;
   check(SCIPcreateVarBasic(scip,&z,"z",0,1,0,SCIP_VARTYPE_BINARY)==SCIP_OKAY);
   check(SCIPcreateVarBasic(scip,&y,"y",0,1,0,SCIP_VARTYPE_BINARY)==SCIP_OKAY);
   check(SCIPcreateVarBasic(scip,&s,"s",0,2,0,SCIP_VARTYPE_CONTINUOUS)==SCIP_OKAY);
   check(SCIPcreateVarBasic(scip,&t,"t",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS)==SCIP_OKAY);
   for(auto v:{z,y,s,t}) check(SCIPaddVar(scip,v)==SCIP_OKAY);
   auto linear=[&](std::vector<SCIP_VAR*> vars,std::vector<double> co,double lhs,double rhs) {
      SCIP_CONS* c=nullptr;
      check(SCIPcreateConsBasicLinear(scip,&c,"row",(int)vars.size(),vars.data(),co.data(),lhs,rhs)==SCIP_OKAY);
      check(SCIPaddCons(scip,c)==SCIP_OKAY); check(SCIPreleaseCons(scip,&c)==SCIP_OKAY); };
   linear({z},{1},1,1); linear({z,y},{1,-1},-SCIPinfinity(scip),0); linear({s,z},{1,-1},0,0);
   SCIP_EXPR *te=nullptr,*h=nullptr,*se=nullptr,*root=nullptr,*expr=nullptr;
   check(SCIPcreateExprVar(scip,&te,t,nullptr,nullptr)==SCIP_OKAY);
   double minus=-1; check(SCIPcreateExprSum(scip,&h,1,&te,&minus,0,nullptr,nullptr)==SCIP_OKAY);
   for(int i=0;i<50;++i)
   {
      SCIP_EXPR* next=nullptr; double one=1;
      check(SCIPcreateExprSum(scip,&next,1,&h,&one,128,nullptr,nullptr)==SCIP_OKAY);
      check(SCIPreleaseExpr(scip,&h)==SCIP_OKAY); h=next;
   }
   check(SCIPcreateExprVar(scip,&se,s,nullptr,nullptr)==SCIP_OKAY);
   check(SCIPcreateExprPow(scip,&root,se,0.5,nullptr,nullptr)==SCIP_OKAY);
   SCIP_EXPR* children[2]={root,h}; double co[2]={1,1};
   check(SCIPcreateExprSum(scip,&expr,2,children,co,A,nullptr,nullptr)==SCIP_OKAY);
   SCIP_CONS* c=nullptr; check(SCIPcreateConsBasicNonlinear(scip,&c,"epigraph",expr,-SCIPinfinity(scip),2*A)==SCIP_OKAY);
   check(SCIPaddCons(scip,c)==SCIP_OKAY); check(SCIPreleaseCons(scip,&c)==SCIP_OKAY);
   for(auto e:{expr,root,se,h,te}) check(SCIPreleaseExpr(scip,&e)==SCIP_OKAY);
   // The accepted point is not supplied, so the relaxator publishes first.
   check(SCIPsolve(scip)==SCIP_OKAY);
   auto data=facilityData(SCIPfindRelax(scip,"facilitylagrangian"));
   std::cerr<<"carrier test valid="<<data->valid<<" paidok="<<data->paidok<<" bound="<<down(data->bound)+A<<" paid="<<down(data->paid)+A<<" guardrefusals="<<data->guardrefusals<<std::endl;
   // SCIP accepts z = y = s = 1, t = -A (objective -A), so no published bound
   // may exceed -A.
   check(data->valid && !data->closed && data->publications>0);
   check(data->paidok && data->paid<=Q(-A) && Q(data->lastpublished)<=Q(-A));
   check(data->guardrefusals==0 && data->contractfailures==0);
   for(auto v:{z,y,s,t}) { SCIP_VAR* w=v; check(SCIPreleaseVar(scip,&w)==SCIP_OKAY); }
   check(SCIPfree(&scip)==SCIP_OKAY);
}

static SCIP_Bool toggleto=FALSE;
static bool toggled=false,subscribed=false;
static SCIP_DECL_RELAXEXEC(toggleFacility)
{
   *result=SCIP_DIDNOTRUN;
   if(toggled) return SCIP_OKAY;
   subscribed=facilityData(SCIPfindRelax(scip,"facilitylagrangian"))->filterpos>=0;
   SCIP_CALL(SCIPsetBoolParam(scip,"relaxing/facilitylagrangian/enabled",toggleto)); toggled=true;
   return SCIP_OKAY;
}
// The switch changes between transform, INITSOL and the root, on a model the
// relaxator captures when its switch is on at transform. The audit follows the
// capture. Turned on at the root without a capture, there is no
// subscription. A subscription persists until the transformation is freed.
static void subscriptionRegression()
{
   // Switch at transform, at INITSOL, and at the root.
   const SCIP_Bool cases[3][3]={{FALSE,FALSE,TRUE},{TRUE,TRUE,FALSE},{TRUE,FALSE,TRUE}};
   for(auto& c : cases)
   {
      ServiceFixture f(false); SCIP* scip=nativeFixture(f);
      check(SCIPsetIntParam(scip,"display/verblevel",0)==SCIP_OKAY);
      check(SCIPsetBoolParam(scip,"relaxing/facilitylagrangian/enabled",c[0])==SCIP_OKAY);
      // Without presolve and heuristics the root reaches the relaxators.
      check(SCIPsetIntParam(scip,"presolving/maxrounds",0)==SCIP_OKAY);
      check(SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE)==SCIP_OKAY);
      SCIP_RELAX* toggle=nullptr;
      check(SCIPincludeRelaxBasic(scip,&toggle,"togglefixture","facility switch change at the root",3,0,toggleFacility,nullptr)==SCIP_OKAY);
      check(SCIPtransformProb(scip)==SCIP_OKAY);
      check(SCIPsetBoolParam(scip,"relaxing/facilitylagrangian/enabled",c[1])==SCIP_OKAY);
      toggleto=c[2]; toggled=false; subscribed=false;
      check(SCIPsolve(scip)==SCIP_OKAY);
      check(toggled && subscribed==(bool)c[0] && SCIPgetStatus(scip)==SCIP_STATUS_OPTIMAL);
      check(SCIPfreeSolve(scip,FALSE)==SCIP_OKAY);
      auto state=facilityData(SCIPfindRelax(scip,"facilitylagrangian"));
      check((state->filterpos>=0)==(bool)c[0]);
      check(SCIPfreeTransform(scip)==SCIP_OKAY);
      check(state->filterpos<0);
      check(SCIPfree(&scip)==SCIP_OKAY);
   }
}
// A reused SCIP solves a facility model with the switch on, then a cover
// problem transformed with the switch off and solved with it on. The first
// model publishes its paid bound without closing; that bound must not reach
// the second, whose optimum is 1.
static void staleCertificateRegression()
{
   ServiceFixture f(false); f.d.roots[f.aggregate].first=facility::Q(1)/10; f.d.ub[f.aggregate]=5;
   SCIP* scip=nativeFixture(f);
   check(SCIPsetIntParam(scip,"display/verblevel",0)==SCIP_OKAY);
   check(SCIPsetBoolParam(scip,"relaxing/facilitylagrangian/enabled",TRUE)==SCIP_OKAY);
   check(SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE)==SCIP_OKAY);
   check(SCIPsolve(scip)==SCIP_OKAY);
   auto state=facilityData(SCIPfindRelax(scip,"facilitylagrangian"));
   check(state->valid && state->paidok && !state->closed && state->publications>0);
   check(SCIPfreeProb(scip)==SCIP_OKAY);
   check(SCIPcreateProbBasic(scip,"cover")==SCIP_OKAY);
   SCIP_VAR* vars[2];
   for(int i=0;i<2;++i)
   {
      std::string name="x"+std::to_string(i);
      check(SCIPcreateVarBasic(scip,&vars[i],name.c_str(),0,1,1,SCIP_VARTYPE_BINARY)==SCIP_OKAY);
      check(SCIPaddVar(scip,vars[i])==SCIP_OKAY);
   }
   double ones[2]={1,1}; SCIP_CONS* cover=nullptr;
   check(SCIPcreateConsBasicLinear(scip,&cover,"cover",2,vars,ones,1,SCIPinfinity(scip))==SCIP_OKAY);
   check(SCIPaddCons(scip,cover)==SCIP_OKAY); check(SCIPreleaseCons(scip,&cover)==SCIP_OKAY);
   // Without presolve the root reaches the relaxators.
   check(SCIPsetIntParam(scip,"presolving/maxrounds",0)==SCIP_OKAY);
   check(SCIPsetBoolParam(scip,"relaxing/facilitylagrangian/enabled",FALSE)==SCIP_OKAY);
   check(SCIPtransformProb(scip)==SCIP_OKAY);
   check(SCIPsetBoolParam(scip,"relaxing/facilitylagrangian/enabled",TRUE)==SCIP_OKAY);
   check(SCIPsolve(scip)==SCIP_OKAY);
   check(SCIPgetStatus(scip)==SCIP_STATUS_OPTIMAL && SCIPisEQ(scip,SCIPgetPrimalbound(scip),1));
   check(state->attempted && state->publications==0);
   for(auto& var : vars) check(SCIPreleaseVar(scip,&var)==SCIP_OKAY);
   check(SCIPfree(&scip)==SCIP_OKAY);
}

// The aggregate row is stored with coefficients doubled and presolved
// divided by 2, so the presolved check accepts a residual of 1e-6 where the
// original check accepts only 5e-7. After the paid bound is published, a
// solution whose unit-coefficient term in that row is raised by 8e-7 passes
// the presolved checks but not the original ones the allowance pays for, so
// it must not be stored.
static std::vector<facility::Q> scaledpoint;
static ServiceFixture* scaledfixture=nullptr;
static int scaledvar=-1;
static bool scaledoffered=false;
static SCIP_Bool scaledpresolved=FALSE,scaledoriginal=TRUE,scaledstored=TRUE;
static SCIP_DECL_RELAXEXEC(offerPresolvedOnly)
{
   using namespace facility;
   *result=SCIP_DIDNOTRUN;
   auto state=facilityData(SCIPfindRelax(scip,"facilitylagrangian"));
   if(scaledoffered || state->publications==0) return SCIP_OKAY;
   scaledoffered=true;
   auto& f=*scaledfixture;
   SCIP_VAR* ta=nullptr,*tv=nullptr;
   SCIP_CALL(SCIPgetTransformedVar(scip,f.d.vars[f.aggregate],&ta));
   SCIP_CALL(SCIPgetTransformedVar(scip,f.d.vars[scaledvar],&tv));
   check(SCIPvarIsActive(ta) && SCIPvarIsActive(tv));
   // Premise: presolve divided the stored row by 2.
   int normalized=0;
   for(int i=0;i<SCIPgetNConss(scip);++i)
   {
      SCIP_CONS* c=SCIPgetConss(scip)[i];
      if(strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(c)),"linear")!=0) continue;
      for(int j=0;j<SCIPgetNVarsLinear(scip,c);++j)
         if(SCIPgetVarsLinear(scip,c)[j]==ta)
         {
            check(std::fabs(SCIPgetValsLinear(scip,c)[j])==1 && SCIPgetLhsLinear(scip,c)==0 && SCIPgetRhsLinear(scip,c)==0);
            ++normalized;
         }
   }
   check(normalized==1);
   SCIP_SOL* sol=nullptr; SCIP_CALL(SCIPcreateSol(scip,&sol,nullptr));
   for(int v=0;v<(int)f.d.vars.size();++v)
   {
      SCIP_VAR* tv=nullptr; SCIP_CALL(SCIPgetTransformedVar(scip,f.d.vars[v],&tv));
      if(SCIPvarIsActive(tv)) SCIP_CALL(SCIPsetSolVal(scip,sol,tv,down(scaledpoint[v])));
   }
   SCIP_CALL(SCIPsetSolVal(scip,sol,tv,SCIPgetSolVal(scip,sol,tv)+8e-7));
   SCIP_CALL(SCIPcheckSol(scip,sol,FALSE,TRUE,TRUE,TRUE,TRUE,&scaledpresolved));
   SCIP_CALL(SCIPcheckSolOrig(scip,sol,&scaledoriginal,FALSE,TRUE));
   SCIP_CALL(SCIPtrySolFree(scip,&sol,FALSE,TRUE,TRUE,TRUE,TRUE,&scaledstored));
   return SCIP_OKAY;
}
static void presolvedOnlyRegression()
{
   using namespace facility;
   ServiceFixture f(false);
   for(auto& r:f.d.rows)
      if(r.eq && get(r.a,f.aggregate)==1)
         for(auto& p:r.a) { p.second*=2; if(p.second==-2) scaledvar=p.first; }
   check(scaledvar>=0);
   Work work; work.end=std::chrono::steady_clock::now()+std::chrono::seconds(30);
   Witness w;
   { Structure structure(f.d,work); auto m=master(structure); w=witness(structure,m.witness); }
   Q linear=0; for(auto& term:f.d.linear) linear+=term.second*w.point[term.first];
   w.point[f.carrier]=Q(up(w.submittedupper-linear));
   scaledpoint=w.point; scaledfixture=&f;
   SCIP* scip=nativeFixture(f);
   check(SCIPsetIntParam(scip,"display/verblevel",0)==SCIP_OKAY);
   check(SCIPsetBoolParam(scip,"relaxing/facilitylagrangian/enabled",TRUE)==SCIP_OKAY);
   check(SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE)==SCIP_OKAY);
   // Only the linear handler presolves, without aggregation or dual
   // reductions, so the row is normalized and its variables stay active.
   check(SCIPsetPresolving(scip,SCIP_PARAMSETTING_OFF,TRUE)==SCIP_OKAY);
   check(SCIPsetIntParam(scip,"presolving/maxrounds",1)==SCIP_OKAY);
   check(SCIPsetIntParam(scip,"constraints/linear/maxprerounds",1)==SCIP_OKAY);
   check(SCIPsetBoolParam(scip,"constraints/linear/aggregatevariables",FALSE)==SCIP_OKAY);
   check(SCIPsetBoolParam(scip,"constraints/linear/dualpresolving",FALSE)==SCIP_OKAY);
   check(SCIPsetBoolParam(scip,"misc/allowstrongdualreds",FALSE)==SCIP_OKAY);
   check(SCIPsetBoolParam(scip,"misc/allowweakdualreds",FALSE)==SCIP_OKAY);
   check(SCIPsetBoolParam(scip,"presolving/donotaggr",TRUE)==SCIP_OKAY);
   check(SCIPsetBoolParam(scip,"presolving/donotmultaggr",TRUE)==SCIP_OKAY);
   SCIP_RELAX* offer=nullptr;
   check(SCIPincludeRelaxBasic(scip,&offer,"presolvedonly","offer a presolved-only point after publication",1,0,offerPresolvedOnly,nullptr)==SCIP_OKAY);
   // As in incumbentRegressions, an accepted incumbent 2^-21 below the
   // witness refuses the closing route, so the paid bound reaches the search.
   check(SCIPtransformProb(scip)==SCIP_OKAY);
   SCIP_SOL* incumbent=nullptr; check(SCIPcreateOrigSol(scip,&incumbent,nullptr)==SCIP_OKAY);
   for(int v=0;v<(int)f.d.vars.size();++v)
      check(SCIPsetSolVal(scip,incumbent,f.d.vars[v],down(w.point[v])-(v==f.carrier ? std::ldexp(1.0,-21):0))==SCIP_OKAY);
   SCIP_Bool stored=FALSE;
   check(SCIPtrySolFree(scip,&incumbent,FALSE,TRUE,TRUE,TRUE,TRUE,&stored)==SCIP_OKAY); check(stored);
   check(SCIPsolve(scip)==SCIP_OKAY);
   auto state=facilityData(SCIPfindRelax(scip,"facilitylagrangian"));
   check(state->paidok && !state->closed && state->publications>0 && state->contractfailures==0);
   check(scaledoffered && scaledpresolved && !scaledoriginal && !scaledstored);
   check(SCIPgetStatus(scip)==SCIP_STATUS_OPTIMAL);
   // Every stored solution passes the original checks.
   for(int i=0;i<SCIPgetNSols(scip);++i)
   {
      SCIP_Bool feasible=FALSE; check(SCIPcheckSolOrig(scip,SCIPgetSols(scip)[i],&feasible,FALSE,TRUE)==SCIP_OKAY);
      check(feasible);
   }
   check(SCIPfree(&scip)==SCIP_OKAY);
   scaledfixture=nullptr;
}
int main()
{
   using namespace facility;
   Work work; work.end=std::chrono::steady_clock::now()+std::chrono::seconds(60);
   for(Q x : {Q(0),Q(4),Q(2),Q(1)/Q(Z(1)<<1074)})
   { auto b=root(x); check(b.first*b.first<=x && b.second*b.second>=x); }
   check(down(Q(Z(1)<<60)-1-Q(Z(1)<<60))==-1);
   // The oracle is checked against every subset, independently of LP output.
   std::mt19937 rng(731);

   for(int trial=0;trial<100;++trial)
   {
      Data d; d.vars.resize(7,nullptr); d.lb.assign(7,0); d.ub.assign(7,1);
      d.carrier=6; d.lb[6]=-Q(1e20); d.ub[6]=Q(1e20);
      d.binaries={0,1,2,3}; d.linear={{0,1},{1,1}};
      d.roots={{4,{1,0}},{5,{1,0}}};
      d.rows={row({{2,1},{3,1}},true,1), row({{2,1},{0,-1}},false,0),
         row({{3,1},{1,-1}},false,0), row({{4,1},{2,-1}},true,0),row({{5,1},{3,-1}},true,0)};
      Structure s(d,work); auto& block=s.blocks[0]; Option o;
      o.fixed=-2;
      for(int k=0;k<5;++k) { Q a=(int)(rng()%15)-8; o.alpha[k]={a,a}; o.weights[k]=rng()%5; block.z[k]=2; }
      std::vector<Q> prices(5,0); auto priced=s.price(block,o,prices); Q best; bool found=false;
      for(int mask=0;mask<32;++mask)
      {
         Q a=o.fixed,b=0;
         for(int k=0;k<5;++k) if(mask&(1<<k)) { a+=o.alpha[k].first; b+=o.weights[k]; }
         Q value=a+root(b).first;
         if(!found || value<best) { best=value; found=true; }
      }
      check(priced.first==best);
      if(trial==0)
      {
         auto m=master(s); // s.blocks is intentionally unchanged by local oracle data.
         check(m.lower<=Q(2));
         Data unsupported=d; unsupported.rows.push_back(row({{0,1}},false,0));
         bool refused=false;
         try { Structure invalid(unsupported,work); } catch(const Refuse&) { refused=true; }
         check(refused);
         Data capacitated=d; capacitated.ub[4]=0;
         Structure capped(capacitated,work);
         refused=false;
         try { witness(capped,{{0,0,{0},2},{1,-1,{},0}}); } catch(const Refuse&) { refused=true; }
         check(refused && capped.certify({2.0})<=2);
         Work exhausted; exhausted.end=work.end; exhausted.visits=20000000;
         refused=false;
         try { Structure limited(d,exhausted); } catch(const Refuse&) { refused=true; }
         check(refused);
      }
   }
   {
      Data sparse; sparse.vars.resize(9,nullptr); sparse.lb.assign(9,0); sparse.ub.assign(9,1);
      sparse.carrier=8; sparse.lb[8]=-Q(1e20); sparse.ub[8]=Q(1e20);
      sparse.ub[6]=sparse.ub[7]=10; sparse.binaries={0,1,2,3,4,5};
      sparse.linear={{0,1},{1,1}}; sparse.roots={{6,{1,0}},{7,{1,0}}};
      sparse.rows={row({{2,1}},true,1),row({{3,1},{4,1}},true,1),row({{5,1}},true,1),
         row({{2,1},{0,-1}},false,0),row({{3,1},{0,-1}},false,0),
         row({{4,1},{1,-1}},false,0),row({{5,1},{1,-1}},false,0),
         row({{6,1},{2,-1},{3,-1}},true,0),row({{7,1},{4,-1},{5,-1}},true,0)};
      Structure s(sparse,work); auto m=master(s);
      check(m.phaseoneused);
      auto optimum=root(Q(2));
      check(m.lower<=3+optimum.second && m.lower>=3+optimum.first-Q(1)/1000000000);
      auto w=witness(s,{{0,0,{0,1},0},{1,0,{2},0}});
      check(w.upper-m.lower<Q(1)/1000000000);
   }
   SCIP* scip=nullptr; check(SCIPcreate(&scip)==SCIP_OKAY); check(SCIPincludeDefaultPlugins(scip)==SCIP_OKAY);
   // Registration adds only this relaxator and keeps the order of the others.
   {
      SCIP* baseline=nullptr;
      check(SCIPcreate(&baseline)==SCIP_OKAY); check(facilityBaselinePlugins(baseline)==SCIP_OKAY);
      check(SCIPfindRelax(baseline,"facilitylagrangian")==nullptr && SCIPfindRelax(scip,"facilitylagrangian")!=nullptr);
      std::vector<std::string> expected, others;
      for(int i=0;i<SCIPgetNRelaxs(baseline);++i) expected.push_back(SCIPrelaxGetName(SCIPgetRelaxs(baseline)[i]));
      auto relaxs=SCIPgetRelaxs(scip);
      for(int i=0;i<SCIPgetNRelaxs(scip);++i)
         if(std::string(SCIPrelaxGetName(relaxs[i]))!="facilitylagrangian") others.push_back(SCIPrelaxGetName(relaxs[i]));
      check(SCIPgetNRelaxs(scip)==SCIPgetNRelaxs(baseline)+1 && others==expected);
      check(SCIPfree(&baseline)==SCIP_OKAY);
   }
   check(SCIPcreateProbBasic(scip,"offset-scale")==SCIP_OKAY);
   SCIP_VAR* x=nullptr;
   check(SCIPcreateVarBasic(scip,&x,"x",2,3,6,SCIP_VARTYPE_INTEGER)==SCIP_OKAY);
   check(SCIPaddVar(scip,x)==SCIP_OKAY); check(SCIPaddOrigObjoffset(scip,17)==SCIP_OKAY);
   check(SCIPpresolve(scip)==SCIP_OKAY);
   check(SCIPgetTransObjoffset(scip)!=0 || SCIPgetTransObjscale(scip)!=1);
   for(Q bound : {Q(29),Q(1)/3,Q(Z(1)<<60)+1})
   {
      Q exact=(bound-Q(SCIPgetOrigObjoffset(scip)))/Q(SCIPgetTransObjscale(scip))-Q(SCIPgetTransObjoffset(scip));
      double mapped=originalBoundToInternal(scip,bound);
      check(Q(mapped)<=exact);
   }
   check(SCIPreleaseVar(scip,&x)==SCIP_OKAY); check(SCIPfree(&scip)==SCIP_OKAY);
   // A separate fixture retains an integer objective so presolve changes its
   // scale. The preceding fixture covers the changed transformed offset.
   check(SCIPcreate(&scip)==SCIP_OKAY); check(SCIPincludeDefaultPlugins(scip)==SCIP_OKAY);
   check(SCIPcreateProbBasic(scip,"scaled-offset")==SCIP_OKAY);
   check(SCIPsetIntParam(scip,"presolving/maxrounds",0)==SCIP_OKAY);
   SCIP_VAR* fixed=nullptr;
   check(SCIPcreateVarBasic(scip,&x,"x",0,3,6,SCIP_VARTYPE_INTEGER)==SCIP_OKAY);
   check(SCIPcreateVarBasic(scip,&fixed,"fixed",2,2,12,SCIP_VARTYPE_INTEGER)==SCIP_OKAY);
   check(SCIPaddVar(scip,x)==SCIP_OKAY); check(SCIPaddVar(scip,fixed)==SCIP_OKAY);
   check(SCIPaddOrigObjoffset(scip,17)==SCIP_OKAY);
   check(SCIPpresolve(scip)==SCIP_OKAY);
   check(SCIPgetTransObjscale(scip)!=1);
   for(Q bound : {Q(41),Q(1)/3,Q(Z(1)<<60)+1})
   {
      Q expected=(bound-17)/Q(SCIPgetTransObjscale(scip))-Q(SCIPgetTransObjoffset(scip));
      check(Q(originalBoundToInternal(scip,bound))<=expected);
   }
   check(SCIPreleaseVar(scip,&x)==SCIP_OKAY); check(SCIPreleaseVar(scip,&fixed)==SCIP_OKAY);
   check(SCIPfree(&scip)==SCIP_OKAY);
   cutoffRegression();
   serviceRegressions();
   auditRegressions();
   storedAdoptionRegression();
   incumbentRegressions();
   carrierErrorRegression();
   subscriptionRegression();
   staleCertificateRegression();
   presolvedOnlyRegression();
   std::cout << "facility regression checks passed\n";
   return 0;
}
