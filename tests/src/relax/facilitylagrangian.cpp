/** Standalone regression checks of facility pricing and root objective mapping.
 * Compile this translation unit with SCIP's ordinary library dependencies.
 */
#include "scip/relax_facilitylagrangian.cpp"
#include "scip/scipdefplugins.h"
#include <iostream>
#include <random>

static void check(bool value) { if(!value) throw std::runtime_error("facility regression failed"); }
static bool cutoffseen=false;
static SCIP_DECL_RELAXEXEC(fixAssignmentByCutoff)
{
   using namespace facility;
   *result=SCIP_DIDNOTRUN;
   if(cutoffseen) return SCIP_OKAY;
   auto state=SCIPrelaxGetData(SCIPfindRelax(scip,"facilitylagrangian"));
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
   auto state=SCIPrelaxGetData(SCIPfindRelax(scip,"facilitylagrangian")); check(state->valid);
   for(auto& v:vv) check(SCIPreleaseVar(scip,&v)==SCIP_OKAY);
   check(SCIPfree(&scip)==SCIP_OKAY);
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
   // Registration preserves the original relaxator order after removing ours.
   std::vector<std::string> old;
   auto relaxs=SCIPgetRelaxs(scip);
   for(int i=0;i<SCIPgetNRelaxs(scip);++i)
      if(std::string(SCIPrelaxGetName(relaxs[i]))!="facilitylagrangian") old.push_back(SCIPrelaxGetName(relaxs[i]));
   check(old==std::vector<std::string>{"benders"});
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
   std::cout << "facility regression checks passed\n";
   return 0;
}
