/* Exact signed certificates, independently compared with complete enumeration. */
#ifdef NDEBUG
#undef NDEBUG
#endif
#include "scip/conditioned_assignment.hpp"
#include <cassert>
#include <random>
using namespace conditioned_assignment;
static void certificates()
{
   Budget work;
   std::vector<std::vector<Rational>> costs{{Rational(-3)/2,4},{2,-1}};
   assert(assignment(costs,work)==Rational(-5)/2);
   std::vector<std::pair<int,int>> edges{{0,1},{0,1},{0,2},{1,2},{1,4},{2,4},{3,4}};
   std::mt19937 rng(19);
   for(int trial=0;trial<100;++trial)
   {
      Model m; m.linear.resize(edges.size()); m.pair.assign(edges.size(),std::vector<Cost>(edges.size()));
      m.rows.resize(5);
      for(int a=0;a<5;++a) m.rows[a].lower=m.rows[a].upper=(a==0)-(a==4);
      for(int h=0;h<int(edges.size());++h)
      {
         m.rows[edges[h].first].entries[h]=1; m.rows[edges[h].second].entries[h]=-1;
         m.linear[h]=int(rng()%11)-5;
         for(int j=0;j<h;++j) m.pair[h][j]=m.pair[j][h]=int(rng()%11)-5;
      }
      auto d=dag(m,work); assert(d);
      std::optional<Cost> optimum; std::vector<int> prefix;
      std::function<void(int)> enumerate=[&](int a)
      {
         if(a==d->sink) { auto value=pathValue(m,prefix,*d); if(!optimum || value<*optimum) optimum=value; }
         for(int h:d->outgoing[a]) { prefix.push_back(h); enumerate(d->head[h]); prefix.pop_back(); }
      };
      enumerate(d->source);
      auto answer=search(m,*d,work);
      assert(answer.completed && answer.optimum==optimum && answer.lower==*optimum);
      assert(pathValue(m,answer.winner,*d)==*optimum);
      m.linear[0]=int64_t(1)<<62;
      bool refused=false;
      try { (void)search(m,*d,work); } catch(const Refusal&) { refused=true; }
      assert(refused);
   }
   for(int trial=0;trial<30;++trial)
   {
      // Independently enumerate matchings and binary grid assignments with signs.
      std::vector<std::vector<Rational>> a(4,std::vector<Rational>(4));
      for(auto& row:a) for(auto& value:row) value=Rational(int(rng()%21)-10)/(1+rng()%4);
      std::vector<int> permutation{0,1,2,3}; std::optional<Rational> best;
      do {
         Rational value=0; for(int i=0;i<4;++i) value+=a[i][permutation[i]];
         if(!best || value<*best) best=value;
      } while(std::next_permutation(permutation.begin(),permutation.end()));
      assert(assignment(a,work)==*best);
      Model gridmodel; gridmodel.linear.resize(6); gridmodel.pair.assign(6,std::vector<Cost>(6));
      for(int k=0;k<3;++k) { Row row;row.entries={{2*k,1},{2*k+1,1}};row.lower=row.upper=1;gridmodel.rows.push_back(row); }
      Row left,right;left.entries={{0,2},{2,1},{4,1}};left.upper=1;
      right.entries={{1,2},{3,1},{5,1}};right.upper=4;
      gridmodel.rows.push_back(left);gridmodel.rows.push_back(right);
      for(int i=0;i<6;++i) {
         gridmodel.linear[i]=int(rng()%7)-3;
         for(int j=i+1;j<6;++j) gridmodel.pair[i][j]=gridmodel.pair[j][i]=int(rng()%11)-5;
      }
      auto grouping=grid(gridmodel,work);assert(grouping);
      auto floor=gridFloor(gridmodel,*grouping,work);assert(floor.omitted==1);
      std::optional<Cost> exact;
      for(int mask=0;mask<8;++mask) {
         std::vector<int> x(6,0);for(int k=0;k<3;++k)x[2*k+((mask>>k)&1)]=1;
         if(2*x[0]+x[2]+x[4]>1 || 2*x[1]+x[3]+x[5]>4)continue;
         Cost value=0;
         for(int i=0;i<6;++i) {
            value+=gridmodel.linear[i]*x[i];
            for(int j=i+1;j<6;++j)value+=gridmodel.pair[i][j]*x[i]*x[j];
         }
         if(!exact || value<*exact)exact=value;
      }
      assert(exact && ceil(floor.lower)<=*exact);
      left.upper=0;right.upper=0;gridmodel.rows[3]=left;gridmodel.rows[4]=right;
      grouping=grid(gridmodel,work);assert(grouping);
      bool empty=false;try { (void)gridFloor(gridmodel,*grouping,work); }catch(const Refusal&){empty=true;}
      assert(empty);
   }
   Model m; m.linear.assign(4,0); m.pair.assign(4,std::vector<Cost>(4));
   Row a,b,c,d;
   a.entries={{0,1},{1,1}};a.lower=a.upper=1;
   b.entries={{2,1},{3,1}};b.lower=b.upper=1;
   c.entries={{0,2},{2,1}};c.upper=1;
   d.entries={{1,2},{3,1}};d.upper=3;
   m.rows={a,b,c,d};m.pair[0][1]=m.pair[1][0]=1000000;
   auto g=grid(m,work);assert(g);
   auto answer=gridFloor(m,*g,work);assert(answer.omitted==1 && answer.lower==0);
   m.rows[3].entries.clear();assert(!grid(m,work));
   assert(ceil(Rational(-3)/2)==-1 && ceil(Rational(3)/2)==2);
   Rational x=Rational(Integer(1)<<100)/3;
   assert(x*3==Rational(Integer(1)<<100));
}
#ifdef CONDITIONED_STANDALONE
int main() { certificates(); }
#else
#include "include/scip_test.h"
Test(onehotfloor, conditioned_certificates) { certificates(); }
#include "scip/onehot_conditioned.cpp"
#include "scip/scipdefplugins.h"
#include "scip/expr_var.h"
#include "scip/expr_value.h"
#include "scip/expr_sum.h"
#include "scip/expr_product.h"
extern "C" SCIP_Bool SCIPonehotUnitCarrier(SCIP*, SCIP_EXPR*, SCIP_VAR*);
Test(onehotfloor, native_unit_carrier)
{
   SCIP* scip=nullptr; SCIP_VAR* z=nullptr;
   assert(SCIPcreate(&scip)==SCIP_OKAY);
   assert(SCIPincludeDefaultPlugins(scip)==SCIP_OKAY);
   assert(SCIPcreateProbBasic(scip,"carrier_source_audit")==SCIP_OKAY);
   assert(SCIPcreateVarBasic(scip,&z,"z",-SCIPinfinity(scip),SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS)==SCIP_OKAY);
   assert(SCIPaddVar(scip,z)==SCIP_OKAY);
   SCIP_EXPR* variable=nullptr; SCIP_EXPR* safe=nullptr;
   assert(SCIPcreateExprVar(scip,&variable,z,nullptr,nullptr)==SCIP_OKAY);
   double negative=-1;
   assert(SCIPcreateExprSum(scip,&safe,1,&variable,&negative,0,nullptr,nullptr)==SCIP_OKAY);
   assert(SCIPonehotUnitCarrier(scip,safe,z));
   // The exact constant multiplier is -1, but its written magnitude is huge.
   // It cannot use the error envelope for a literal unit carrier occurrence.
   SCIP_EXPR* values[4]; double constants[4]={9007199254740992.0,1,-9007199254740992.0,-2};
   for(int i=0;i<4;++i)assert(SCIPcreateExprValue(scip,&values[i],constants[i],nullptr,nullptr)==SCIP_OKAY);
   SCIP_EXPR* factor=nullptr; SCIP_EXPR* amplified=nullptr;
   assert(SCIPcreateExprSum(scip,&factor,4,values,nullptr,0,nullptr,nullptr)==SCIP_OKAY);
   SCIP_EXPR* factors[2]={variable,factor};
   assert(SCIPcreateExprProduct(scip,&amplified,2,factors,1,nullptr,nullptr)==SCIP_OKAY);
   assert(!SCIPonehotUnitCarrier(scip,amplified,z));
   assert(SCIPreleaseExpr(scip,&amplified)==SCIP_OKAY);
   assert(SCIPreleaseExpr(scip,&factor)==SCIP_OKAY);
   for(auto& value:values)assert(SCIPreleaseExpr(scip,&value)==SCIP_OKAY);
   assert(SCIPreleaseExpr(scip,&safe)==SCIP_OKAY);
   assert(SCIPreleaseExpr(scip,&variable)==SCIP_OKAY);
   assert(SCIPreleaseVar(scip,&z)==SCIP_OKAY);
   assert(SCIPfree(&scip)==SCIP_OKAY);
}

Test(onehotfloor, large_objective_late_incumbent_audit)
{
   SCIP* scip=nullptr; SCIP_VAR* z=nullptr;
   assert(SCIPcreate(&scip)==SCIP_OKAY);
   assert(SCIPincludeDefaultPlugins(scip)==SCIP_OKAY);
   assert(SCIPcreateProbBasic(scip,"late_incumbent")==SCIP_OKAY);
   assert(SCIPcreateVarBasic(scip,&z,"z",0,SCIPinfinity(scip),1,SCIP_VARTYPE_CONTINUOUS)==SCIP_OKAY);
   assert(SCIPaddVar(scip,z)==SCIP_OKAY);
   const double bound=1073741827.0;
   const double upper=std::nextafter(bound,-INFINITY);
   assert(bound-upper>SCIPepsilon(scip));
   SCIP_SOL* sol=nullptr; SCIP_Bool stored=FALSE;
   assert(SCIPcreateOrigSol(scip,&sol,nullptr)==SCIP_OKAY);
   assert(SCIPsetSolVal(scip,sol,z,upper)==SCIP_OKAY);
   assert(SCIPaddSolFree(scip,&sol,&stored)==SCIP_OKAY && stored);
   SCIP_EVENTHDLR* handler=SCIPfindEventhdlr(scip,"onehotfloorcheck");
   assert(handler);
   auto* audit=reinterpret_cast<Audit*>(SCIPeventhdlrGetData(handler));
   audit->bound=bound;
   assert(auditSolution(scip,audit,SCIPgetBestSol(scip))==SCIP_OKAY);
   assert(audit->below==1);
   // Equal external values must not be marked by internal bound conversions.
   audit->bound=upper;
   assert(auditSolution(scip,audit,SCIPgetBestSol(scip))==SCIP_OKAY);
   assert(audit->below==1);
   assert(SCIPreleaseVar(scip,&z)==SCIP_OKAY);
   assert(SCIPfree(&scip)==SCIP_OKAY);
   assert(BMSgetMemoryUsed()==0);
}

Test(onehotfloor, fixed_live_witness_values)
{
   SCIP* scip=nullptr; SCIP_VAR* x=nullptr;
   assert(SCIPcreate(&scip)==SCIP_OKAY);
   assert(SCIPincludeDefaultPlugins(scip)==SCIP_OKAY);
   assert(SCIPcreateProbBasic(scip,"fixed_witness")==SCIP_OKAY);
   assert(SCIPcreateVarBasic(scip,&x,"x",1,1,0,SCIP_VARTYPE_BINARY)==SCIP_OKAY);
   assert(SCIPaddVar(scip,x)==SCIP_OKAY);
   assert(SCIPpresolve(scip)==SCIP_OKAY);
   bool supported=false;
   assert(liveWitnessValue(scip,x,1,supported)==SCIP_OKAY && supported);
   assert(liveWitnessValue(scip,x,0,supported)==SCIP_OKAY && !supported);
   assert(SCIPreleaseVar(scip,&x)==SCIP_OKAY);
   assert(SCIPfree(&scip)==SCIP_OKAY);
   assert(BMSgetMemoryUsed()==0);
}

Test(onehotfloor, supplied_equal_objective_point_is_not_a_witness)
{
   SCIP* scip=nullptr; SCIP_VAR* x=nullptr; SCIP_VAR* z=nullptr;
   assert(SCIPcreate(&scip)==SCIP_OKAY);
   assert(SCIPincludeDefaultPlugins(scip)==SCIP_OKAY);
   assert(SCIPcreateProbBasic(scip,"supplied_witness")==SCIP_OKAY);
   assert(SCIPcreateVarBasic(scip,&x,"x",0,1,0,SCIP_VARTYPE_BINARY)==SCIP_OKAY);
   assert(SCIPcreateVarBasic(scip,&z,"z",0,10,1,SCIP_VARTYPE_CONTINUOUS)==SCIP_OKAY);
   assert(SCIPaddVar(scip,x)==SCIP_OKAY && SCIPaddVar(scip,z)==SCIP_OKAY);
   SCIP_SOL* supplied=nullptr; SCIP_SOL* exact=nullptr;
   assert(SCIPcreateOrigSol(scip,&supplied,nullptr)==SCIP_OKAY);
   assert(SCIPsetSolVal(scip,supplied,x,0.9999995)==SCIP_OKAY);
   assert(SCIPsetSolVal(scip,supplied,z,3)==SCIP_OKAY);
   SCIP_Bool feasible=FALSE, stored=FALSE;
   assert(SCIPcheckSolOrig(scip,supplied,&feasible,FALSE,TRUE)==SCIP_OKAY && feasible);
   assert(SCIPaddSolFree(scip,&supplied,&stored)==SCIP_OKAY && stored);
   assert(SCIPcreateOrigSol(scip,&exact,nullptr)==SCIP_OKAY);
   assert(SCIPsetSolVal(scip,exact,x,1)==SCIP_OKAY);
   assert(SCIPsetSolVal(scip,exact,z,3)==SCIP_OKAY);
   assert(SCIPgetSolOrigObj(scip,SCIPgetBestSol(scip))==SCIPgetSolOrigObj(scip,exact));
   assert(SCIPoptimumBestWithValues(scip,exact)==nullptr);
   assert(SCIPfreeSol(scip,&exact)==SCIP_OKAY);
   assert(SCIPreleaseVar(scip,&x)==SCIP_OKAY && SCIPreleaseVar(scip,&z)==SCIP_OKAY);
   assert(SCIPfree(&scip)==SCIP_OKAY);
   assert(BMSgetMemoryUsed()==0);
}

#endif
