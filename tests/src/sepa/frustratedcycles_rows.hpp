/* Native accepted-point regressions for the stored cut, not its proposal. */
#include "scip/cons_nonlinear.h"
#include "scip/expr_product.h"
namespace fcRegression
{
using boost::multiprecision::cpp_rational;
static Model geometry;
static SCIP_VAR* axes[4];
static SCIP_VAR* carrier;
static SCIP_VAR* conjunctions[6];
static const int ends[6][2]={{0,1},{1,2},{2,3},{0,3},{0,2},{1,3}};
static bool continuous;
static bool exercised;
static SCIP_DECL_EVENTEXEC(checkStoredCycles)
{
   if(exercised) return SCIP_OKAY;
   exercised=true;
   Native adapter(scip,geometry,{});
   auto refuses=[&](const Cycle& mask,const char* reason)
   {
      bool rejected=false;
      try { adapter.cycleRow(mask); }
      catch(const Refusal& error) { rejected=std::strcmp(error.what(),reason)==0; }
      check(rejected,reason);
   };
   refuses({{0,true},{1,true},{4,false}},"invalid cycle odd mask");
   refuses({{0,true},{1,false},{2,false}},"invalid cycle incidence");
   std::vector<SCIP_ROW*> rows;
   for(const std::vector<int>& support : {std::vector<int>{0,1,4},std::vector<int>{0,1,2,3}})
      for(unsigned bits=0;bits<(1u<<support.size());++bits)
      {
         unsigned parity=0; for(unsigned b=bits;b;b>>=1) parity^=b&1;
         if(!parity) continue;
         Cycle mask; for(unsigned j=0;j<support.size();++j) mask.push_back({support[j],bool((bits>>j)&1)});
         auto paid=adapter.cycleRow(mask);
         SCIP_ROW* row=nullptr;
         SCIP_CALL(SCIPcreateEmptyRowUnspec(scip,&row,"paid_cycle",paid.second,SCIPinfinity(scip),FALSE,FALSE,TRUE));
         for(const auto& term:paid.first) SCIP_CALL(SCIPaddVarToRow(scip,row,term.first,term.second));
         check(SCIProwGetConstant(row)==0 && SCIProwGetLhs(row)==paid.second,
            "stored cycle changed its paid side");
         check(SCIProwGetNNonz(row)==int(paid.first.size()),"stored cycle changed its support");
         for(int j=0;j<SCIProwGetNNonz(row);++j)
         {
            auto term=std::find_if(paid.first.begin(),paid.first.end(),[&](const auto& entry)
               { return entry.first==SCIPcolGetVar(SCIProwGetCols(row)[j]); });
            check(term!=paid.first.end() && term->second==SCIProwGetVals(row)[j],
               "stored cycle changed its paid coefficient");
         }
         rows.push_back(row);
      }
   check(rows.size()==12,"triangle/four-cycle odd masks missing");
   std::map<SCIP_VAR*,SCIP_EXPR*> products;
   SCIP_CONSHDLR* handler=SCIPfindConshdlr(scip,"nonlinear");
   std::vector<SCIP_EXPR*> pending;
   for(int i=0;handler && i<SCIPconshdlrGetNConss(handler);++i)
      pending.push_back(SCIPgetExprNonlinear(SCIPconshdlrGetConss(handler)[i]));
   while(!pending.empty())
   {
      SCIP_EXPR* e=pending.back(); pending.pop_back();
      for(int i=0;i<SCIPexprGetNChildren(e);++i) pending.push_back(SCIPexprGetChildren(e)[i]);
      SCIP_VAR* aux=SCIPgetExprAuxVarNonlinear(e);
      if(aux && SCIPvarIsRelaxationOnly(aux) && std::strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(e)),"prod")==0)
         products.emplace(aux,e);
   }
   if(continuous) check(products.size()>=6,"continuous product completion not exercised");
   int accepted=0;
   double e=.9*SCIPfeastol(scip);
   for(int corner=0;corner<16;++corner) for(int directions=0;directions<16;++directions)
      for(int resultmotion=-1;resultmotion<=1;++resultmotion)
      {
         if(continuous && resultmotion!=0) continue;
         SCIP_SOL* point=nullptr; SCIP_CALL(SCIPcreateOrigSol(scip,&point,nullptr));
         double values[4],price=0;
         for(int i=0;i<4;++i)
         {
            values[i]=double((corner>>i)&1)+(((directions>>i)&1)?e:-e);
            SCIP_CALL(SCIPsetSolVal(scip,point,axes[i],values[i])); price-=1.5*values[i];
         }
         for(int j=0;j<6;++j)
         {
            int a=ends[j][0],b=ends[j][1];
            double value=continuous ? values[a]*values[b] : double(((corner>>a)&1)*((corner>>b)&1))+resultmotion*e;
            if(!continuous) SCIP_CALL(SCIPsetSolVal(scip,point,conjunctions[j],value));
            price+=value;
         }
         SCIP_CALL(SCIPsetSolVal(scip,point,carrier,price+.25));
         SCIP_Bool feasible=FALSE; SCIP_CALL(SCIPcheckSolOrig(scip,point,&feasible,FALSE,TRUE));
         if(feasible)
         {
            ++accepted;
            for(SCIP_ROW* row:rows)
            {
               cpp_rational activity(SCIProwGetConstant(row));
               for(int j=0;j<SCIProwGetNNonz(row);++j)
               {
                  SCIP_VAR* v=SCIPcolGetVar(SCIProwGetCols(row)[j]);
                  cpp_rational value;
                  auto known=products.find(v);
                  if(known==products.end()) value=cpp_rational(SCIPgetSolVal(scip,point,v));
                  else
                  {
                     SCIP_EXPR* expr=known->second; value=cpp_rational(SCIPgetCoefExprProduct(expr));
                     for(int k=0;k<SCIPexprGetNChildren(expr);++k)
                     {
                        SCIP_EXPR* child=SCIPexprGetChildren(expr)[k];
                        check(std::strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(child)),"var")==0,"unexpected product child");
                        value*=cpp_rational(SCIPgetSolVal(scip,point,SCIPgetVarExprVar(child)));
                     }
                  }
                  activity+=cpp_rational(SCIProwGetVals(row)[j])*value;
               }
               check(activity>=cpp_rational(SCIProwGetLhs(row)),"stored cycle excludes accepted tolerance point");
            }
         }
         SCIP_CALL(SCIPfreeSol(scip,&point));
      }
   check(accepted>=200,"accepted cycle tolerance witnesses missing");
   for(SCIP_ROW*& row:rows) SCIP_CALL(SCIPreleaseRow(scip,&row));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINITSOL(startCycles)
{SCIP_CALL(SCIPcatchEvent(scip,SCIP_EVENTTYPE_FIRSTLPSOLVED,eventhdlr,nullptr,nullptr));return SCIP_OKAY;}
static SCIP_DECL_EVENTEXITSOL(stopCycles)
{SCIP_CALL(SCIPdropEvent(scip,SCIP_EVENTTYPE_FIRSTLPSOLVED,eventhdlr,nullptr,-1));return SCIP_OKAY;}
static void storedCycleTest(bool box,bool production=false)
{
   continuous=box;exercised=false;geometry=Model();
   SCIP* s=nullptr;call(SCIPcreate(&s));call(SCIPincludeDefaultPlugins(s));call(SCIPcreateProbBasic(s,"stored cycles"));
   call(SCIPsetIntParam(s,"display/verblevel",0));call(SCIPsetIntParam(s,"presolving/maxrounds",0));
   call(SCIPsetHeuristics(s,SCIP_PARAMSETTING_OFF,TRUE));
   if(!production) call(SCIPsetSeparating(s,SCIP_PARAMSETTING_OFF,TRUE));
   else
   {
      call(SCIPsetBoolParam(s,"separating/frustratedcycles/enabled",TRUE));
      for(int i=0;i<SCIPgetNSepas(s);++i)
      {
         const char* name=SCIPsepaGetName(SCIPgetSepas(s)[i]);
         if(std::strcmp(name,"frustratedcycles")==0) continue;
         call(SCIPsetIntParam(s,(std::string("separating/")+name+"/freq").c_str(),-1));
      }
   }
   call(SCIPsetLongintParam(s,"limits/nodes",1));
   for(int i=0;i<4;++i)
   {
      axes[i]=variable(s,("axis"+std::to_string(i)).c_str(),0,1,box?SCIP_VARTYPE_CONTINUOUS:SCIP_VARTYPE_BINARY);
      geometry.variables.push_back(axes[i]);geometry.boxes.push_back({0,1});geometry.binary.push_back(!box);
   }
   carrier=variable(s,"price",-10,10,SCIP_VARTYPE_CONTINUOUS);call(SCIPchgVarObj(s,carrier,1));
   std::vector<SCIP_VAR*> linear{carrier};std::vector<double> coefficients{1};
   for(auto* v:axes){linear.push_back(v);coefficients.push_back(1.5);}
   SCIP_VAR* left[6];SCIP_VAR* right[6];double costs[6];
   for(int j=0;j<6;++j)
   {
      geometry.atoms.push_back({ends[j][0],ends[j][1],.5,true});
      left[j]=axes[ends[j][0]];right[j]=axes[ends[j][1]];costs[j]=-1;
      if(!box)
      {
         conjunctions[j]=variable(s,("and"+std::to_string(j)).c_str(),0,1,SCIP_VARTYPE_BINARY);
         SCIP_VAR* operands[2]={left[j],right[j]};SCIP_CONS* c=nullptr;
         call(SCIPcreateConsBasicAnd(s,&c,"and_premise",conjunctions[j],2,operands));call(SCIPaddCons(s,c));call(SCIPreleaseCons(s,&c));
         linear.push_back(conjunctions[j]);coefficients.push_back(-1);
      }
   }
   SCIP_CONS* row=nullptr;
   if(box) call(SCIPcreateConsBasicQuadraticNonlinear(s,&row,"price_row",5,linear.data(),coefficients.data(),6,left,right,costs,0,SCIPinfinity(s)));
   else call(SCIPcreateConsBasicLinear(s,&row,"price_row",int(linear.size()),linear.data(),coefficients.data(),0,SCIPinfinity(s)));
   call(SCIPaddCons(s,row));call(SCIPreleaseCons(s,&row));
   if(!production)
   {
      SCIP_EVENTHDLR* event=nullptr;call(SCIPincludeEventhdlrBasic(s,&event,"storedcycles","native stored-row acceptance",checkStoredCycles,nullptr));
      call(SCIPsetEventhdlrInitsol(s,event,startCycles));call(SCIPsetEventhdlrExitsol(s,event,stopCycles));
   }
   call(SCIPsolve(s));
   if(production) check(SCIPsepaGetNCutsAdded(SCIPfindSepa(s,"frustratedcycles"))>0,"production cycle admission added no row");
   else check(exercised,"stored-row event did not run");
   for(auto*& v:axes)call(SCIPreleaseVar(s,&v));if(!box)for(auto*& v:conjunctions)call(SCIPreleaseVar(s,&v));
   call(SCIPreleaseVar(s,&carrier));call(SCIPfree(&s));
}
}
namespace fcRegression
{
static double factorAdapterTest(bool negated)
{
   SCIP* s=nullptr;call(SCIPcreate(&s));call(SCIPincludeDefaultPlugins(s));call(SCIPcreateProbBasic(s,"factor adapter"));
   call(SCIPsetIntParam(s,"display/verblevel",0));
   Factor block;block.lower=-91;block.upper=83;block.coefficients={40};
   block.factor=variable(s,"factor",0,1,SCIP_VARTYPE_BINARY);
   block.partners={variable(s,"partner",0,1,SCIP_VARTYPE_BINARY)};
   block.auxiliary=variable(s,"auxiliary",-91,83,SCIP_VARTYPE_CONTINUOUS);
   for(int i=0;i<4;++i)
   {
      SCIP_CONS* row=nullptr;
      if(i<2) call(SCIPcreateConsBasicVarbound(s,&row,"factor_box",block.auxiliary,block.factor,-(i?block.lower:block.upper),i?0:-SCIPinfinity(s),i?SCIPinfinity(s):0));
      else
      {
         SCIP_VAR* vars[3]={block.partners[0],block.auxiliary,block.factor};double vals[3]={40,-1,i==2?block.lower:block.upper};
         double lhs=i==2?block.lower:-SCIPinfinity(s),rhs=i==2?SCIPinfinity(s):block.upper;
         if(negated){for(double& v:vals)v=-v;double old=lhs;lhs=-rhs;rhs=-old;}
         call(SCIPcreateConsBasicLinear(s,&row,"factor_bigM",3,vars,vals,lhs,rhs));
      }
      call(SCIPaddCons(s,row));block.rows[i]=row;call(SCIPreleaseCons(s,&row));
   }
   const double eps=SCIPfeastol(s), excursion=.9*relativeAllowance(-91,eps).lo();
   SCIP_SOL* point=nullptr;call(SCIPcreateOrigSol(s,&point,nullptr));
   call(SCIPsetSolVal(s,point,block.factor,1));call(SCIPsetSolVal(s,point,block.partners[0],0));call(SCIPsetSolVal(s,point,block.auxiliary,excursion));
   SCIP_Bool accepted=FALSE;call(SCIPcheckSolOrig(s,point,&accepted,FALSE,TRUE));check(accepted,"exact-one factor endpoint rejected by SCIP");
   // The factor and partner are exact: their displacement radii really are 0.
   auto d=factorDeviation(-91,83,{40},0,{0},relativeAllowance(0,eps).hi(),relativeAllowance(-91,eps).hi());
   check(d.hi()>=excursion,"one-side factor residual payment missing");
   call(SCIPfreeSol(s,&point));call(SCIPtransformProb(s));
   for(auto*& row:block.rows){SCIP_CONS* transformed=nullptr;call(SCIPgetTransformedCons(s,row,&transformed));row=transformed;}
   Model source;source.variables={block.factor,block.partners[0]};
   Native adapter(s,source,{block});double payment=0;
   auto mapped=adapter.disagreement({0,1,1,true},payment);
   check(!mapped.empty() && payment>2*relativeAllowance(-91,eps).lo()/40,"native factor adapter lost its big-M side");
   call(SCIPreleaseVar(s,&block.factor));call(SCIPreleaseVar(s,&block.partners[0]));call(SCIPreleaseVar(s,&block.auxiliary));call(SCIPfree(&s));return payment;
}
static void exactAndOperandsTest()
{
   SCIP* s=nullptr;call(SCIPcreate(&s));call(SCIPincludeDefaultPlugins(s));call(SCIPcreateProbBasic(s,"exact AND operands"));
   auto* a=variable(s,"a",0,1,SCIP_VARTYPE_BINARY);auto* b=variable(s,"b",0,1,SCIP_VARTYPE_BINARY);auto* y=variable(s,"y",0,1,SCIP_VARTYPE_BINARY);
   SCIP_VAR* operands[2]={a,b};SCIP_CONS* c=nullptr;call(SCIPcreateConsBasicAnd(s,&c,"AND",y,2,operands));call(SCIPaddCons(s,c));call(SCIPreleaseCons(s,&c));
   double e=.9*SCIPfeastol(s);
   for(double da:{0.,e})for(double db:{0.,-e})
   {
      SCIP_SOL* point=nullptr;call(SCIPcreateOrigSol(s,&point,nullptr));call(SCIPsetSolVal(s,point,a,da));call(SCIPsetSolVal(s,point,b,db));call(SCIPsetSolVal(s,point,y,-e));
      SCIP_Bool accepted=FALSE;call(SCIPcheckSolOrig(s,point,&accepted,FALSE,TRUE));check(accepted,"unequal AND radii point rejected");
      cpp_rational actual=abs(cpp_rational(-e)-cpp_rational(da)*cpp_rational(db));
      check(actual<=cpp_rational(andDeviation(std::abs(da),std::abs(db),e,SCIPfeastol(s)).hi()),"AND resultant payment missing for exact operands");
      call(SCIPfreeSol(s,&point));
   }
   call(SCIPreleaseVar(s,&a));call(SCIPreleaseVar(s,&b));call(SCIPreleaseVar(s,&y));call(SCIPfree(&s));
}
}
