#include "scip/presol_pedigreelift.cpp"
#include "scip/scipdefplugins.h"
#include "scip/var.h"
#include <iostream>
#undef NDEBUG
#include <cassert>
// Checks actual stored constraints and the first LP after power-of-two export.
static int currentk;
static SCIP_DECL_EVENTEXEC(rowsInLP) {
 int checked=0;
 for(int i=0;i<SCIPgetNConss(scip);i++){
  auto c=SCIPgetConss(scip)[i];if(strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(c)),"linear"))continue;
  auto row=SCIPgetRowLinear(scip,c);if(!row)continue;
  auto rv=SCIProwGetVals(row);auto rc=SCIProwGetCols(row);int nn=SCIProwGetNNonz(row);
  auto cv=SCIPgetValsLinear(scip,c);auto vs=SCIPgetVarsLinear(scip,c);int cn=SCIPgetNVarsLinear(scip,c);
  if(nn!=cn)return SCIP_ERROR;
  for(int j=0;j<nn;j++){bool found=false;for(int z=0;z<cn;z++)if(vs[z]==SCIPcolGetVar(rc[j]) && rational(rv[j])==rational(cv[z]))found=true;if(!found)return SCIP_ERROR;}
  if(SCIProwGetConstant(row)!=0 || rational(SCIProwGetRhs(row))<rational(SCIPgetRhsLinear(scip,c)))return SCIP_ERROR;
  if(SCIPgetLhsLinear(scip,c)==SCIPgetRhsLinear(scip,c) && SCIProwGetLhs(row)!=SCIProwGetRhs(row))return SCIP_ERROR;
  checked++;
 }
 if(checked==0)return SCIP_ERROR;
 std::cout<<"PASS LP readback k="<<currentk<<" rows="<<checked<<"\n";return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT(catchRows) {SCIP_CALL(SCIPcatchEvent(scip,SCIP_EVENTTYPE_FIRSTLPSOLVED,eventhdlr,nullptr,nullptr));return SCIP_OKAY;}
static SCIP_DECL_PRESOLINITPRE(probe) {
 int k=currentk;SCIP*s=scip;
 std::vector<SCIP_VAR*> vs;for(int i=0;i<k+2;i++)vs.push_back(SCIPfindVar(s,("t_x"+std::to_string(i)).c_str()));
 std::map<Pair,Q> p;for(int i=0;i<k+2;i++)p[{i,i}]=1;for(int i=2;i<k+2;i++){p[{0,i}]=1;p[{1,i}]=1;for(int j=i+1;j<k+2;j++)p[{i,j}]=1;}
 Budget b(30);auto lift=certify(p,std::vector<bool>(k+2,true),Q(k*k/2+2),rational(1e-6),rational(1e-6),0,b);
 SCIP_CALL(addLift(s,lift,vs));
 for(auto count:lift.counts){
  auto v=SCIPfindVar(s,("pedigree_count_"+std::to_string(count.first-(k+2))).c_str());
  if(!v || !SCIPvarDoNotAggr(v) || !SCIPvarDoNotMultaggr(v) || SCIPvarGetType(v)!=SCIP_VARTYPE_CONTINUOUS || SCIPvarGetLbGlobal(v)>-upper(Q(count.second.size())*rational(1e-6)/2) || SCIPvarGetUbGlobal(v)<upper(Q(count.second.size())*(1+rational(1e-6))/2))return SCIP_ERROR;
 }
 auto cs=SCIPgetConss(s);int nc=SCIPgetNConss(s);if(nc!=int(lift.rows.size())){std::cerr<<"row count "<<nc<<" vs "<<lift.rows.size()<<"\n";return SCIP_ERROR;}
 for(int i=0;i<nc;i++){
  auto c=cs[i];SCIP_CONS*upgraded=nullptr;SCIP_CALL(SCIPupgradeConsLinear(s,c,&upgraded));if(upgraded){SCIP_CALL(SCIPreleaseCons(s,&upgraded));}
  auto &row=lift.rows[i];auto sv=SCIPgetVarsLinear(s,c);auto co=SCIPgetValsLinear(s,c);int n=SCIPgetNVarsLinear(s,c);
  if(n!=int(row.a.size())){std::cerr<<"DROPPED COEFFICIENT\n";return SCIP_ERROR;}
  Q ratio=0;for(int j=0;j<n;j++){
   int ix=-1;for(int a=0;a<int(vs.size());a++)if(sv[j]==vs[a])ix=a;
   if(ix<0) ix=k+2+std::stoi(std::string(SCIPvarGetName(sv[j])).substr(std::string(SCIPvarGetName(sv[j])).rfind('_')+1));
   // Match each epigraph by its generated index, including the budget row.
   int val=row.a.at(ix);
   Q r=rational(co[j])/val;if(ratio==0)ratio=r;else if(r!=ratio){std::cerr<<"coefficient ratio k="<<k<<" row="<<i<<" col="<<j<<" value="<<r<<" expected="<<ratio<<"\n";return SCIP_ERROR;}
  }
  Q side=i+1==nc?lift.side:Q(row.side);
  if(row.equality && (SCIPgetLhsLinear(s,c)!=SCIPgetRhsLinear(s,c) || rational(SCIPgetLhsLinear(s,c))!=ratio*side))return SCIP_ERROR;
  if(rational(SCIPgetRhsLinear(s,c)) < ratio*side){std::cerr<<"invalid side k="<<k<<" row="<<i<<"\n";return SCIP_ERROR;}
 }
 std::cout<<"PASS stored coefficients and outward sides k="<<k<<" rows="<<nc<<" Delta="<<upper(lift.delta)<<"\n";
 return SCIP_OKAY;
}
static SCIP_RETCODE run(int k){
 currentk=k;SCIP*s=nullptr;SCIP_CALL(SCIPcreate(&s));SCIP_CALL(SCIPincludeDefaultPlugins(s));SCIP_CALL(SCIPcreateProbBasic(s,"stored"));
 for(int i=0;i<k+2;i++){SCIP_VAR*v;SCIP_CALL(SCIPcreateVarBasic(s,&v, ("x"+std::to_string(i)).c_str(),0,1,-1,SCIP_VARTYPE_BINARY));SCIP_CALL(SCIPaddVar(s,v));SCIP_CALL(SCIPreleaseVar(s,&v));}
 SCIP_PRESOL*pr=nullptr;SCIP_CALL(SCIPincludePresolBasic(s,&pr,"probe","stored probe",10000000,0,SCIP_PRESOLTIMING_FAST,execPedigree,nullptr));SCIP_CALL(SCIPsetPresolInitpre(s,pr,probe));
 SCIP_EVENTHDLR*eh=nullptr;SCIP_CALL(SCIPincludeEventhdlrBasic(s,&eh,"readback","row readback",rowsInLP,nullptr));SCIP_CALL(SCIPsetEventhdlrInit(s,eh,catchRows));
 SCIP_CALL(SCIPsetIntParam(s,"presolving/maxrounds",0));SCIP_CALL(SCIPsetHeuristics(s,SCIP_PARAMSETTING_OFF,TRUE));SCIP_CALL(SCIPsetIntParam(s,"lp/threads",1));SCIP_CALL(SCIPsetRealParam(s,"limits/time",10));SCIP_CALL(SCIPsetLongintParam(s,"limits/nodes",1));SCIP_CALL(SCIPsetIntParam(s,"misc/usesymmetry",0));SCIP_CALL(SCIPsolve(s));SCIP_CALL(SCIPfree(&s));return SCIP_OKAY;
}
static SCIP_RETCODE filter(int flag) {
 SCIP *s=nullptr;SCIP_CALL(SCIPcreate(&s));SCIP_CALL(SCIPincludeDefaultPlugins(s));
 SCIP_CALL(SCIPcreateProbBasic(s,"filter"));
 for(int i=0;i<3;++i){SCIP_VAR *v;SCIP_CALL(SCIPcreateVarBasic(s,&v,("x"+std::to_string(i)).c_str(),0,1,0,SCIP_VARTYPE_BINARY));SCIP_CALL(SCIPaddVar(s,v));SCIP_CALL(SCIPreleaseVar(s,&v));}
 SCIP_EXPR *expr=nullptr;
 SCIP_CALL(SCIPparseExpr(s,&expr,"<x0>^2+<x1>^2+<x2>^2+<x0>*<x2>+<x1>*<x2>",nullptr,nullptr,nullptr));
 SCIP_CONS *c=nullptr;SCIP_CALL(SCIPcreateConsBasicNonlinear(s,&c,"q",expr,-SCIPinfinity(s),1));
 if(flag==1) SCIP_CALL(SCIPsetConsChecked(s,c,FALSE));
 if(flag==2) SCIP_CALL(SCIPsetConsEnforced(s,c,FALSE));
 if(flag==3) SCIP_CALL(SCIPsetConsModifiable(s,c,TRUE));
 SCIP_CALL(SCIPaddCons(s,c));SCIP_CALL(SCIPreleaseCons(s,&c));SCIP_CALL(SCIPreleaseExpr(s,&expr));
 SCIP_CALL(SCIPsetBoolParam(s,"presolving/pedigreelift/enabled",TRUE));
 SCIP_CALL(SCIPsetIntParam(s,"presolving/maxrounds",0));SCIP_CALL(SCIPpresolve(s));
 int added=0;for(int i=0;i<SCIPgetNConss(s);++i) if(std::string(SCIPconsGetName(SCIPgetConss(s)[i])).find("pedigree_lift_")==0)++added;
 if((added>0)!=(flag==0))return SCIP_ERROR;
 std::cout<<"PASS constraint filter flag="<<flag<<" rows="<<added<<"\n";
 SCIP_CALL(SCIPfree(&s));return SCIP_OKAY;
}
static SCIP_VAR *halfCounts[2];
static SCIP_DECL_PRESOLINITPRE(halfProbe) {
 std::vector<SCIP_VAR*> vars;
 for(int i=0;i<4;++i)vars.push_back(SCIPfindVar(scip,("t_x"+std::to_string(i)).c_str()));
 std::map<Pair,Q> p;
 for(int i=0;i<4;++i)p[{i,i}]=1;
 for(int i=2;i<4;++i)p[{0,i}]=p[{1,i}]=1;
 p[{2,3}]=1;Budget b(10);
 auto lift=certify(p,{true,true,true,true},4,rational(1e-6),rational(1e-6),0,b);
 SCIP_CALL(addLift(scip,lift,vars));
 int j=0;
 for(auto count:lift.counts){halfCounts[j]=SCIPfindVar(scip,("pedigree_count_"+std::to_string(count.first-4)).c_str());SCIP_CALL(SCIPcaptureVar(scip,halfCounts[j]));++j;}
 if(j!=2)return SCIP_ERROR;
 return SCIP_OKAY;
}
static SCIP_RETCODE halfWitness() {
 SCIP *s=nullptr;SCIP_CALL(SCIPcreate(&s));SCIP_CALL(SCIPincludeDefaultPlugins(s));SCIP_CALL(SCIPcreateProbBasic(s,"half witness"));
 for(int i=0;i<4;++i){SCIP_VAR *v;double bound=i==2?1:0;SCIP_CALL(SCIPcreateVarBasic(s,&v,("x"+std::to_string(i)).c_str(),bound,bound,0,SCIP_VARTYPE_BINARY));SCIP_CALL(SCIPaddVar(s,v));SCIP_CALL(SCIPreleaseVar(s,&v));}
 SCIP_PRESOL *p=nullptr;SCIP_CALL(SCIPincludePresolBasic(s,&p,"halfprobe","half-integer count witness",10000000,0,SCIP_PRESOLTIMING_FAST,execPedigree,nullptr));SCIP_CALL(SCIPsetPresolInitpre(s,p,halfProbe));
 // Full default presolve must retain the half-integer count, even if fixed.
 SCIP_CALL(SCIPsolve(s));
 if(SCIPgetStatus(s)!=SCIP_STATUS_OPTIMAL || !SCIPgetBestSol(s))return SCIP_ERROR;
 for(int i=0;i<2;++i){if(SCIPvarGetType(halfCounts[i])!=SCIP_VARTYPE_CONTINUOUS || SCIPgetSolVal(s,SCIPgetBestSol(s),halfCounts[i])!=0.5)return SCIP_ERROR;SCIP_CALL(SCIPreleaseVar(s,&halfCounts[i]));}
 std::cout<<"PASS half-integer count witness through default presolve\n";
 SCIP_CALL(SCIPfree(&s));return SCIP_OKAY;
}
int main(){if(halfWitness()!=SCIP_OKAY)return 1;for(int flag=0;flag<4;++flag)if(filter(flag)!=SCIP_OKAY)return 1;for(int k:{1,2,10,100,300})if(run(k)!=SCIP_OKAY)return 1;}
