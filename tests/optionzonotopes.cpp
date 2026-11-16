/* Standalone certificate regressions; also runs without Criterion or GMP.
 * Includes the owner to exercise its native envelope without a search tree. */
#include "scip/sepa_optionzonotopes.cpp"
#include <iostream>

static void require(bool value, const char* message)
{
   if( !value ) throw std::runtime_error(message);
}

static void row(SCIP* scip, const std::vector<SCIP_VAR*>& vars,
   const std::vector<double>& vals, double lhs, double rhs)
{
   SCIP_CONS* cons = nullptr;
   checked(SCIPcreateConsBasicLinear(scip, &cons, "premise", vars.size(),
      const_cast<SCIP_VAR**>(vars.data()), const_cast<double*>(vals.data()), lhs, rhs));
   checked(SCIPaddCons(scip, cons));
   checked(SCIPreleaseCons(scip, &cons));
}

struct Fixture
{
   SCIP* scip = nullptr;
   std::vector<SCIP_VAR*> vars;
   Data data;
   Fixture(bool clipping = false, bool shared = false, double scale = 1.)
   {
      checked(SCIPcreate(&scip));
      checked(SCIPincludeDefaultPlugins(scip));
      checked(SCIPsetIntParam(scip, "display/verblevel", 0));
      checked(SCIPcreateProbBasic(scip, "certificate"));
      int n = shared ? 5 : 4;
      for( int i = 0; i < n; ++i )
      {
         SCIP_VAR* v = nullptr;
         bool binary = i >= n-2;
         checked(SCIPcreateVarBasic(scip, &v, ("v"+std::to_string(i)).c_str(),
            0., binary ? 1. : clipping ? 1e19 : shared ? 1. : i == 0 ? 10. : 20.,
            0., binary ? SCIP_VARTYPE_BINARY : SCIP_VARTYPE_CONTINUOUS));
         checked(SCIPaddVar(scip,v)); vars.push_back(v);
      }
      double inf = SCIPinfinity(scip);
      auto x=vars[0], z=vars[1], a=vars[n-2], b=vars[n-1];
      row(scip,{a,b},{scale,scale},scale,scale);
      if( shared )
      {
         // sol1's norm-infinity counterexample: the true capacity is linear.
         auto w=x, u=z, v=vars[2];
         row(scip,{v,a},{1,1},-inf,1); row(scip,{u,b},{1,1},-inf,1);
         row(scip,{w,u,a},{1,1,1},-inf,2); row(scip,{w,v,b},{1,1,1},-inf,2);
      }
      else
      {
         double c=clipping ? 1e12 : 1.;
         double M=clipping ? double(1e20*(1.-5e-7)) : 40.;
         if( clipping ) {row(scip,{x},{c},-inf,M);row(scip,{z},{c},-inf,M);}
         for( int k=0; k<2; ++k ) for( int sign : {1,-1} )
            row(scip,{x,z,k==0?a:b},{-sign*c*(k+1),sign*c,M},-inf,M);
      }
      checked(SCIPtransformProb(scip));
      capture(scip,data);
   }
   ~Fixture()
   {
      for(auto*&v:data.vars) SCIPreleaseVar(scip,&v);
      for(auto*&v:vars) SCIPreleaseVar(scip,&v);
      SCIPfree(&scip);
   }
   bool accepted(const std::vector<double>& point)
   {
      SCIP_SOL* sol=nullptr; SCIP_Bool feasible=FALSE;
      checked(SCIPcreateOrigSol(scip,&sol,nullptr));
      for(size_t i=0;i<vars.size();++i) checked(SCIPsetSolVal(scip,sol,vars[i],point[i]));
      checked(SCIPcheckSolOrig(scip,sol,&feasible,FALSE,TRUE));
      checked(SCIPfreeSol(scip,&sol));return feasible;
   }
   std::vector<Cut> cuts()
   {
      auto rows=nativeRows(scip,data.work);std::vector<Cut> all;
      for(auto&comp:data.comps) {auto cuts=certify(scip,data,comp,rows);all.insert(all.end(),cuts.begin(),cuts.end());}
      return all;
   }
   Q activity(const Cut& cut, const std::vector<double>& point)
   {
      std::map<SCIP_VAR*,Q> values;
      for(size_t i=0;i<vars.size();++i) {SCIP_VAR*t=nullptr;checked(SCIPgetTransformedVar(scip,vars[i],&t));values[t]=exact(point[i]);}
      Q v=0;for(auto&kv:cut.a) v+=exact(kv.second)*values.at(kv.first);return v;
   }
};

int main()
{
   try
   {
      require(exact(.1)==Q(Z("3602879701896397"))/Q(Z("36028797018963968")),"exact dyadic arithmetic");
      Work work; Mat inv;
      require(!invert({{1,2},{2,4}},inv,work),"singular basis");
      Fixture ordinary;
      require(!ordinary.data.comps.empty(),"native capture");
      auto cuts=ordinary.cuts();require(!cuts.empty(),"native certificate activation");
      std::vector<double> near={2.,2.+5e-7,1.-2e-7,2e-7};
      require(ordinary.accepted(near),"native near-tolerance point is accepted");
      bool excludes=false;
      for(auto&c:cuts)
      {
         require(c.a.size()>=2,"no single-column bound publication");
         require(ordinary.activity(c,near)<=exact(c.rhs),"accepted point containment");
         excludes|=ordinary.activity(c,{0,10,.5,.5})>exact(c.rhs);
      }
      require(excludes,"joint hull improves the source relaxation");
      Fixture shared(false,true); bool normExcluded=false;
      for(auto&c:shared.cuts()) normExcluded|=shared.activity(c,{.5,.5,.5,.5,.5})>exact(c.rhs);
      require(normExcluded,"nonlinear psi counterexample");
      Fixture clipping(true);
      require(clipping.accepted({1e19,1e19,1,0}),"native clamped-activity counterexample is accepted");
      bool refused=false;
      try {clipping.cuts();} catch(const Refusal&e) {refused=std::string(e.what())=="clipped premise";}
      require(refused,"independent box must refuse clipped premises");
      Fixture scaled(false,false,1e-12);bool ambiguous=scaled.data.comps.empty();
      try {ambiguous|=scaled.cuts().empty();} catch(const Refusal&e) {ambiguous=std::string(e.what())=="partition acceptance envelope";}
      require(ambiguous,"loosely scaled partition refusal");
      Work empty;empty.left=0;bool exhausted=false;
      try {empty.charge();} catch(const Refusal&) {exhausted=true;}
      require(exhausted,"counted work refusal");
      std::cout << "optionzonotopes: all certificate regressions passed\n";
      return 0;
   }
   catch(const std::exception&e) {std::cerr<<e.what()<<'\n';return 1;}
}
