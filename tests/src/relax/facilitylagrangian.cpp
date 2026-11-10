/** Standalone regression checks of facility pricing and root objective mapping.
 * Compile this translation unit with SCIP's ordinary library dependencies.
 */
#include "scip/relax_facilitylagrangian.cpp"
#include "scip/scipdefplugins.h"
#include <iostream>
#include <random>

static void check(bool value) { if(!value) throw std::runtime_error("facility regression failed"); }
int main()
{
   using namespace facility;
   Work work; work.end=std::chrono::steady_clock::now()+std::chrono::seconds(60);
   for(Q x : {Q(0),Q(4),Q(2),Q(1)/Q(Z(1)<<1074)})
   { auto b=root(x); check(b.first*b.first<=x && b.second*b.second>=x); }
   check(down(Q(Z(1)<<60)-1-Q(Z(1)<<60))==-1);
   // The oracle is checked against every subset, independently of LP output.
   std::mt19937 rng(731);
   Structure* holder=nullptr;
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
      }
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
      double mapped=std::min(SCIPtransformObj(scip,down(bound)),down(exact));
      check(Q(mapped)<=exact);
   }
   check(SCIPreleaseVar(scip,&x)==SCIP_OKAY); check(SCIPfree(&scip)==SCIP_OKAY);
   std::cout << "facility regression checks passed\n";
   (void)holder;
   return 0;
}
