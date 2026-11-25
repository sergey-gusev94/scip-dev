/* Exclusive shared-service perspective separation. SPDX-License-Identifier: Apache-2.0 */
#include "scip/sepa_sharedservice.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/cons_setppc.h"
#include "scip/cons_varbound.h"
#include "scip/expr_var.h"
#include "scip/expr_value.h"
#include "scip/expr_sum.h"
#include "scip/expr_product.h"
#include "scip/expr_pow.h"
#include "scip/pub_lp.h"
#include "scip/premise_lp.h"
#include <cstring>
#include <cstdint>
#include <functional>
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

#include "scip/shared_service_structure.hpp"
namespace {
using namespace service_structure;
struct Mode { SCIP_VAR *s,*t,*y; Q c,alpha; int source=0,link=0; Q offerror=0,activeerror=0,ds=0,dy=0,dt=0,upper=0; bool conditional=false; };
struct VariableState { SCIP_VAR* var; double lower,upper; SCIP_VARTYPE type; };
struct PremiseState { SCIP_CONS* cons; std::vector<std::uint64_t> program; std::vector<VariableState> variables; };
struct Group : std::vector<Mode> {
   using std::vector<Mode>::vector;
   std::vector<PremiseState> premises;
   Q epsilon=0;
   Q rowepsilon=0;
};
struct Side { Poly p; SCIP_CONS* cons=nullptr; };
// Exact interval bounds, including the forward error of binary64 evaluation.
struct Interval {
   Q lo,hi;
   Interval(Q l=0,Q h=0):lo(l),hi(h) {}
   Q mag() const { return std::max(abs(lo),abs(hi)); }
};
Interval operator+(const Interval& a,const Interval& b) {return {a.lo+b.lo,a.hi+b.hi};}
Interval operator*(const Interval& a,const Interval& b) {
   Q v[]={a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi};
   return {*std::min_element(v,v+4),*std::max_element(v,v+4)};
}
const Q unit=Q(1)/Q(boost::multiprecision::cpp_int(1)<<52);
const Q subnormal=Q(1)/Q(boost::multiprecision::cpp_int(1)<<1074);
struct Evaluation {
   Interval value;
   Q error;
   Evaluation(Interval v,Q e):value(v),error(e) {
      if(value.mag()+error>Q(std::numeric_limits<double>::max())) throw Decline();
   }
};
Evaluation operator+(const Evaluation& a,const Evaluation& b) {
   return {a.value+b.value,a.error+b.error+unit*(a.value.mag()+b.value.mag()+a.error+b.error)+subnormal};
}
Evaluation operator*(const Evaluation& a,const Evaluation& b) {
   Q ma=a.value.mag(),mb=b.value.mag();
   return {a.value*b.value,ma*b.error+mb*a.error+a.error*b.error+unit*(ma+a.error)*(mb+b.error)+subnormal};
}
Evaluation inverse(const Evaluation& a) {
   if(a.value.lo<=0 && a.value.hi>=0) throw Decline();
   Q low=std::min(abs(a.value.lo),abs(a.value.hi));
   if(low<=a.error) throw Decline();
   return {{1/a.value.hi,1/a.value.lo},a.error/(low*(low-a.error))+unit/(low-a.error)+subnormal};
}
using Box=std::map<SCIP_VAR*,Interval,VarLess>;
Evaluation evaluate(SCIP* scip,SCIP_EXPR* expr,const Box& box,int& count,Parser* budget=nullptr) {
   if(budget) budget->charge();
   if(++count>256) throw Decline();
   if(SCIPisExprVar(scip,expr)) return {box.at(SCIPgetVarExprVar(expr)),0};
   if(SCIPisExprValue(scip,expr)) {Q v(SCIPgetValueExprValue(expr));return {{v,v},0};}
   auto children=SCIPexprGetChildren(expr);int n=SCIPexprGetNChildren(expr);
   if(SCIPisExprSum(scip,expr)) {
      Q c(SCIPgetConstantExprSum(expr));Evaluation v{{c,c},0};
      for(int i=0;i<n;++i) {Q a(SCIPgetCoefsExprSum(expr)[i]);v=v+Evaluation{{a,a},0}*evaluate(scip,children[i],box,count,budget);}
      return v;
   }
   if(SCIPisExprProduct(scip,expr)) {
      Q c(SCIPgetCoefExprProduct(expr));Evaluation v{{c,c},0};
      for(int i=0;i<n;++i) v=v*evaluate(scip,children[i],box,count,budget);
      return v;
   }
   if(SCIPisExprPower(scip,expr) && n==1) {
      auto a=evaluate(scip,children[0],box,count,budget);double power=SCIPgetExponentExprPow(expr);
      if(power==1.0) return a;
      if(power==2.0) return a*a;
      if(power==-1.0) return inverse(a);
   }
   throw Decline();
}
Interval polynomial(const Poly& p,const Box& box) {
   Interval v;
   for(const auto& term:p) {
      Interval t(term.second,term.second);
      for(auto x:term.first) t=t*box.at(x);
      v=v+t;
   }
   return v;
}
Q projectionError(const Poly& p,const Box& box,const std::map<SCIP_VAR*,Q,VarLess>& deltas) {
   Q error=0;
   for(const auto& delta:deltas) {
      Poly derivative;
      for(const auto& term:p) for(size_t i=0;i<term.first.size();++i) if(term.first[i]==delta.first) {
         Key key=term.first;key.erase(key.begin()+i);derivative[key]+=term.second;
      }
      error+=polynomial(derivative,box).mag()*delta.second;
   }
   return error;
}
Q affineAllowance(SCIP* scip,const Poly& p,const Box& box,const Q& eps,Parser* budget=nullptr) {
   Q ratio=eps/(1-eps),magnitude=1,displacement=0,substitution=0,rowepsilon(SCIPepsilon(scip));
   for(const auto& term:p) {
      if(budget) budget->charge(1+(int)term.first.size());
      Q weight=abs(term.second);
      if(term.first.empty()) magnitude+=weight;
      else {
         auto* var=term.first.front();
         Q mag=box.at(var).mag();
         magnitude+=weight*mag;
         displacement+=weight*ratio*std::max(Q(1),mag);
         if(!SCIPvarIsIntegral(var)) substitution+=rowepsilon*(weight+1);
      }
   }
   Q n=2*p.size()+4,error=n*unit/(1-n*unit)*magnitude+4*n*subnormal;
   if(magnitude+error>=Q(SCIPinfinity(scip))) throw Decline();
   // Use the common activity scale for the checked and deleted routes.
   return rowepsilon+ratio*(magnitude+error)+error+displacement+substitution;
}
struct Source { Poly p,d; SCIP_EXPR* expr; double bound; Q q; SCIP_CONS* cons=nullptr; };
struct Premise { Poly p; };
Q lowerMargin(SCIP_VAR* v,const Q& eps) {
   Q lb(SCIPvarGetLbGlobal(v));return std::max(Q(0),Q(-lb+eps/(1-eps)*std::max(Q(1),Q(abs(lb)))));
}
/** EPSFLOOR adds feastol before floor; its rounding near binary one also
 *  belongs to the accepted integrality set. Enclose that absolute ulp error. */
Q acceptanceTolerance(SCIP* scip) {
   return Q(SCIPfeastol(scip))+8*unit+8*subnormal;
}

void qualify(SCIP* scip,Group& group,const std::vector<Source>& sources,const std::vector<Premise>& links,const Poly& pack,int& work,Parser* budget=nullptr) {
   auto charge=[&](int n=1) {if(budget) budget->charge(n);};
   charge((int)group.size()+(int)pack.size());
   Q eps=acceptanceTolerance(scip);if(eps<=0 || eps>=Q(1)/100) throw Decline();
   Box box;Q ds=lowerMargin(group[0].s,eps),dy=eps;
   auto bounds=[&](SCIP_VAR* v) {
      double upper=SCIPvarGetUbGlobal(v),lower=SCIPvarGetLbGlobal(v);
      if(SCIPisInfinity(scip,std::abs(upper)) || SCIPisInfinity(scip,std::abs(lower))) throw Decline();
      Q l(lower),u(upper);
      return Interval(l-eps/(1-eps)*std::max(Q(1),Q(abs(l))),u+eps/(1-eps)*std::max(Q(1),Q(abs(u))));
   };
   for(size_t i=0;i<group.size();++i) {
      charge();auto& m=group[i];const auto& p=links[i].p;
      Q a=get(p,{m.t}),b=abs(get(p,{m.y})),constant=abs(get(p,{}));
      Q n(2*p.size()+4),gamma=n*unit/(1-n*unit),rho=eps/(1-eps)*(1+gamma)+gamma;
      if(a<=rho*a) throw Decline();
      // The same inequality bounds the maximizing t at a node where SCIP
      // deletes the link. Allow its redundancy comparison and then expand
      // that bound by the relative bound tolerance.
      Q rowepsilon(SCIPepsilon(scip)),substitution=0;
      if(!SCIPvarIsIntegral(m.t)) substitution=rowepsilon*(a+1);
      Q hi=(b*(1+dy)+constant+rowepsilon+substitution+rho*(1+b*(1+dy)+constant)+4*n*subnormal)/(a-rho*a);
      hi+=eps/(1-eps)*std::max(Q(1),hi);
      if(!SCIPisInfinity(scip,SCIPvarGetUbGlobal(m.t))) hi=std::min(hi,bounds(m.t).hi);
      Q lb(SCIPvarGetLbGlobal(m.t));
      box[m.t]={lb-eps/(1-eps)*std::max(Q(1),Q(abs(lb))),hi};
      box[m.y]={-dy,1+dy};m.upper=hi;
   }
   for(const auto& t:pack) for(auto v:t.first) {charge();if(!box.count(v)) box[v]=bounds(v);}
   Q lower=get(pack,{})+2*get(pack,{group[0].y});
   for(const auto& t:pack) {charge();if(!t.first.empty()) lower+=t.second*box.at(t.first[0]).lo;}
   if(lower<=affineAllowance(scip,pack,box,eps,budget)) throw Decline();
   Q radius=ds;
   for(const auto& m:group) {charge();radius+=Q(16384)*m.c/m.alpha*box[m.t].hi+Q(16129)*m.c*dy;}
   for(size_t i=0;i<group.size();++i) {
      auto& m=group[i];const auto& src=sources[i];const auto& off=links[i].p;
      Box b=box;
      Q offerror=Q((affineAllowance(scip,off,box,eps,budget)-get(off,{})+abs(get(off,{m.y}))*dy)/get(off,{m.t}));
      m.offerror=std::max(Q(0),offerror);m.activeerror=0;m.ds=ds;m.dy=dy;m.dt=lowerMargin(m.t,eps);
      Q left=0,right=std::min(m.c,radius);
      for(int bin=0;;++bin) {
         charge();if(bin>=128) throw Decline();
         b[m.s]={left==0?-ds:left,right};b[m.y]={1-dy,1+dy};
         b[m.t].lo=std::min(Q(0),b[m.t].lo);
         int count=0;auto eval=evaluate(scip,src.expr,b,count,budget);
         work+=count;if(work>20000) throw Decline();
         auto den=polynomial(src.d,b);
         if(den.lo<=0) throw Decline();
         Q error=den.hi*(eps+eval.error+unit*(eval.value.mag()+abs(Q(src.bound)))+subnormal);
         error+=projectionError(src.p,b,{{m.s,ds},{m.t,m.dt},{m.y,dy}});
         m.activeerror=std::max(m.activeerror,Q(error/(src.q*(m.c+left))));
         if(right>=radius) break;
         left=right;right=std::min(Q(2*right),radius);
      }
   }
}


bool activeVariable(SCIP_VAR* var) {
   return var && (SCIPvarGetStatus(var)==SCIP_VARSTATUS_COLUMN ||
                  SCIPvarGetStatus(var)==SCIP_VARSTATUS_LOOSE) && SCIPvarGetLbGlobal(var)>=0.;
}

bool proportional(const Poly& actual,const Poly& expected,Parser& work) {
   if(actual.empty() || actual.size()!=expected.size()) return false;
   Q scale=actual.begin()->second/expected.begin()->second;
   if(scale<=0) return false;
   auto other=expected.begin();
   for(const auto& term:actual) {
      work.charge(1+(int)term.first.size());
      if(term.first!=other->first || term.second!=scale*other->second) return false;
      ++other;
   }
   return true;
}

PremiseState premiseState(SCIP* scip,SCIP_CONS* cons,Parser& work) {
   if(!SCIPconsIsActive(cons) || !SCIPconsIsEnabled(cons) || !SCIPconsIsChecked(cons) ||
      !SCIPconsIsEnforced(cons) || SCIPconsIsModifiable(cons) || SCIPconsIsLocal(cons)) throw Decline();
   PremiseState state;state.cons=cons;
   std::set<SCIP_VAR*,VarLess> variables;
   auto token=[&](std::uint64_t value) {work.charge();state.program.push_back(value);};
   auto scalar=[&](double value) {std::uint64_t bits;static_assert(sizeof bits==sizeof value,"binary64");std::memcpy(&bits,&value,sizeof bits);token(bits);};
   auto variable=[&](SCIP_VAR* var) {
      if(!activeVariable(var)) throw Decline();
      token((std::uint64_t)reinterpret_cast<std::uintptr_t>(var));
      work.charge();variables.insert(var);
   };
   std::function<void(SCIP_EXPR*,int)> expression=[&](SCIP_EXPR* expr,int depth) {
      if(depth>128 || ++work.visits>100000) throw Budget();
      work.charge();
      int n=SCIPexprGetNChildren(expr);auto children=SCIPexprGetChildren(expr);
      if(SCIPisExprVar(scip,expr)) {token(1);variable(SCIPgetVarExprVar(expr));return;}
      if(SCIPisExprValue(scip,expr)) {token(2);scalar(SCIPgetValueExprValue(expr));return;}
      if(SCIPisExprSum(scip,expr)) {
         token(3);token(n);scalar(SCIPgetConstantExprSum(expr));
         auto coefs=SCIPgetCoefsExprSum(expr);
         for(int i=0;i<n;++i) {scalar(coefs[i]);expression(children[i],depth+1);}
      } else if(SCIPisExprProduct(scip,expr)) {
         token(4);token(n);scalar(SCIPgetCoefExprProduct(expr));
         for(int i=0;i<n;++i) expression(children[i],depth+1);
      } else if(SCIPisExprPower(scip,expr) && n==1) {
         token(5);scalar(SCIPgetExponentExprPow(expr));expression(children[0],depth+1);
      } else throw Decline();
   };
   const char* kind=SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
   if(!strcmp(kind,"linear")) {
      token(1);scalar(SCIPgetLhsLinear(scip,cons));scalar(SCIPgetRhsLinear(scip,cons));
      int n=SCIPgetNVarsLinear(scip,cons);token(n);
      auto vars=SCIPgetVarsLinear(scip,cons);auto coefs=SCIPgetValsLinear(scip,cons);
      for(int i=0;i<n;++i) {variable(vars[i]);scalar(coefs[i]);}
   } else if(!strcmp(kind,"varbound")) {
      token(2);scalar(SCIPgetLhsVarbound(scip,cons));scalar(SCIPgetRhsVarbound(scip,cons));
      variable(SCIPgetVarVarbound(scip,cons));variable(SCIPgetVbdvarVarbound(scip,cons));scalar(SCIPgetVbdcoefVarbound(scip,cons));
   } else if(!strcmp(kind,"setppc")) {
      token(3);token(SCIPgetTypeSetppc(scip,cons));int n=SCIPgetNVarsSetppc(scip,cons);token(n);
      auto vars=SCIPgetVarsSetppc(scip,cons);for(int i=0;i<n;++i) variable(vars[i]);
   } else if(!strcmp(kind,"nonlinear")) {
      token(4);scalar(SCIPgetLhsNonlinear(cons));scalar(SCIPgetRhsNonlinear(cons));
      expression(SCIPgetExprNonlinear(cons),0);
   } else throw Decline();
   work.charge((int)variables.size());
   for(auto var:variables) state.variables.push_back({var,SCIPvarGetLbGlobal(var),SCIPvarGetUbGlobal(var),SCIPvarGetType(var)});
   return state;
}

bool premisesUnchanged(SCIP* scip,const Group& group,Parser& work) {
   if(acceptanceTolerance(scip)>group.epsilon || Q(SCIPepsilon(scip))>group.rowepsilon) return false;
   for(const auto& before:group.premises) {
      auto now=premiseState(scip,before.cons,work);
      if(now.program!=before.program || now.variables.size()!=before.variables.size()) return false;
      for(size_t i=0;i<now.variables.size();++i) {
         work.charge();const auto& a=before.variables[i];const auto& b=now.variables[i];
         if(a.var!=b.var || a.type!=b.type || b.lower<a.lower || b.upper>a.upper) return false;
      }
   }
   return true;
}

void readRows(SCIP* scip, SCIP_CONS** conss, int nconss, Parser& parser,
              std::vector<Side>& affine, std::vector<Source>& nonlinear) {
   for(int i=0;i<nconss;++i) {
      parser.charge();
      SCIP_CONS* cons=conss[i];
      if(!SCIPconsIsChecked(cons) || !SCIPconsIsEnforced(cons) || SCIPconsIsModifiable(cons) || SCIPconsIsLocal(cons)) continue;
      const char* name=SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      RationalPoly rf; double lhs=-SCIPinfinity(scip),rhs=SCIPinfinity(scip);
      try {
         if(strcmp(name,"nonlinear")==0) {
            rf=parser.expr(scip,SCIPgetExprNonlinear(cons)); lhs=SCIPgetLhsNonlinear(cons); rhs=SCIPgetRhsNonlinear(cons);
         } else {
            Poly p;
            if(strcmp(name,"linear")==0) {
               auto vs=SCIPgetVarsLinear(scip,cons); auto cs=SCIPgetValsLinear(scip,cons); int nv=SCIPgetNVarsLinear(scip,cons);
               if(!SCIPconsIsOriginal(cons) && !SCIPpremiseRowLPStable(scip,nv,cs)) throw Decline();
               // The original check sums stored entries before presolve merges
               // columns. Exact merging would lose their evaluation error.
               for(int j=0;j<nv;++j) {
                  parser.charge();
                  if(!p.emplace(Key{vs[j]},Q(cs[j])).second) throw Decline();
               }
               lhs=SCIPgetLhsLinear(scip,cons); rhs=SCIPgetRhsLinear(scip,cons);
            } else if(strcmp(name,"varbound")==0) {
               if(SCIPgetVarVarbound(scip,cons)==SCIPgetVbdvarVarbound(scip,cons)) throw Decline();
               double a=SCIPgetVbdcoefVarbound(scip,cons);
               if(!SCIPconsIsOriginal(cons) && !SCIPpremiseRowLPStable(scip,1,&a)) throw Decline();
               p[{SCIPgetVarVarbound(scip,cons)}]+=1; p[{SCIPgetVbdvarVarbound(scip,cons)}]+=Q(a);
               lhs=SCIPgetLhsVarbound(scip,cons); rhs=SCIPgetRhsVarbound(scip,cons);
            } else if(strcmp(name,"setppc")==0) {
               auto vs=SCIPgetVarsSetppc(scip,cons); int nv=SCIPgetNVarsSetppc(scip,cons);
               for(int j=0;j<nv;++j) {parser.charge();if(!p.emplace(Key{vs[j]},Q(1)).second) throw Decline();}
               auto type=SCIPgetTypeSetppc(scip,cons);
               if(type!=SCIP_SETPPCTYPE_COVERING
                  && SCIPisFeasLE(scip,1+2*SCIPfeastol(scip),1)) throw Decline();
               if(type!=SCIP_SETPPCTYPE_COVERING) rhs=1.0;
               if(type!=SCIP_SETPPCTYPE_PACKING) lhs=1.0;
            } else continue;
            // Wide affine rows remain safe premises; no polynomial expansion.
            rf={p,{{{},Q(1)}}};
         }
         for(int sign:{1,-1}) {
            double bound=sign==1?rhs:lhs;
            if(SCIPisInfinity(scip,std::abs(bound))) continue;
            Poly p=rf.n;
            for(const auto& d:rf.d) p[d.first]-=Q(bound)*d.second;
            if(sign==-1) for(auto& t:p) t.second=-t.second;
            for(auto it=p.begin();it!=p.end();) {if(it->second==0) it=p.erase(it);else ++it;}
            bool linear=true; for(const auto& t:p) if(t.first.size()>1) linear=false;
            // Affine-handler rows are evaluated from their stored coefficient
            // table. A nonlinear expression may cancel to this polynomial but
            // have a very different floating evaluation: it is not a premise.
            if(linear && strcmp(name,"nonlinear")!=0 && rf.d.size()==1 && get(rf.d,{})==1)
               affine.push_back({p,cons});
            else if(!linear && p.size()<=4) nonlinear.push_back({p,rf.d,SCIPgetExprNonlinear(cons),bound,Q(0),cons});
         }
      } catch(const Decline&) { continue; }
   }
}

std::vector<Group> discover(SCIP* scip, bool conditionalonly=false, Parser* shared=nullptr) {
   int certificatework=0,attempts=0;
   Parser local;local.timed=true;local.deadline=std::chrono::steady_clock::now()+std::chrono::seconds(2);
   Parser& parser=shared?*shared:local;
   std::vector<Side> affine,currentAffine;std::vector<Source> nonlinear,currentNonlinear;
   bool currentRead=false;
   readRows(scip,SCIPgetOrigConss(scip),SCIPgetNOrigConss(scip),parser,affine,nonlinear);
   std::map<SCIP_VAR*,std::map<SCIP_VAR*,int,VarLess>,VarLess> gates;
   std::vector<Poly> packs;
   for(size_t index=0;index<affine.size();++index) {
      const auto& p=affine[index].p; parser.charge(1+(int)p.size()); std::vector<std::pair<SCIP_VAR*,Q>> terms;
      for(const auto& t:p) if(t.first.size()==1) terms.push_back({t.first[0],t.second});
      if(terms.size()==2 && get(p,{})>=0) for(int k=0;k<2;++k) {
         auto a=terms[k],b=terms[1-k];
         if(a.second>0 && b.second<0 && !binary(a.first) && SCIPvarGetLbGlobal(a.first)>=0.0 && binary(b.first)) gates[a.first].emplace(b.first,(int)index);
      }
      bool positive=!terms.empty(); for(const auto& t:terms) if(t.second<=0 || SCIPvarGetLbGlobal(t.first)<0.0) positive=false;
      if(positive) packs.push_back(p);
   }
   std::vector<Mode> modes;
   for(size_t index=0;index<nonlinear.size();++index) for(const auto& term:nonlinear[index].p) {
      const auto& p=nonlinear[index].p;
      if(term.first.size()!=2 || term.first[0]==term.first[1] || term.second<=0) continue;
      for(int k=0;k<2;++k) {
         SCIP_VAR *s=term.first[k],*t=term.first[1-k];
         if(binary(s) || SCIPvarGetLbGlobal(s)<0.0 || gates.find(t)==gates.end()) continue;
         for(auto link:gates[t]) {
            auto y=link.first;
            parser.charge();
            Poly a;
            for(const auto& m:p) { Key key; for(auto v:m.first) if(v!=y) key.push_back(v); a[key]+=m.second; }
            for(auto it=a.begin();it!=a.end();) {if(it->second==0) it=a.erase(it);else ++it;}
            Q c=get(a,{t}), al=-get(a,{s}),q=term.second;
            Poly expected{{mon(s,t),q},{{t},c},{{s},-al}};
            if(c>0 && al>0 && a==expected) {
               bool duplicate=false;
               for(const auto& m:modes) {parser.charge(); if(m.s==s && m.t==t && m.y==y && m.c==c/q && m.alpha==al/q) duplicate=true;}
               if(!duplicate) {
                  modes.push_back({s,t,y,c/q,al/q,(int)index,link.second});
                  // Test the complete source polynomial before y=1 substitution.
                  Poly first{{mon(s,t),q},{{t},c},{mon(s,y),-al}};
                  Poly second{{mon(s,t),q},{mon(t,y),c},{mon(s,y),-al}};
                  modes.back().conditional=(p==first || p==second);
               }
               if(modes.size()>4096) throw Budget();
            }
         }
      }
   }
   std::vector<Group> groups; std::set<Key,KeyLess> signatures;
   for(const auto& pack:packs) {
      parser.charge((int)modes.size());
      std::map<SCIP_VAR*,Group,VarLess> byservice;
      Q side=-get(pack,{});
      for(const auto& m:modes) if(get(pack,{m.y})>0 && get(pack,{m.y})>=side) byservice[m.s].push_back(m);
      for(auto& entry:byservice) {
         auto& g=entry.second; if(g.size()<2) continue;
         Q coefficient=get(pack,{g[0].y}); bool valid=true; Key key{entry.first};
         std::set<SCIP_VAR*,VarLess> selectors;
         for(auto& m:g) {
            if(conditionalonly && !m.conditional) valid=false;
            if(get(pack,{m.y})!=coefficient || !selectors.insert(m.y).second) valid=false;
            key.push_back(m.t);key.push_back(m.y);
         }
         if(!valid || !signatures.insert(key).second) continue;
         if(attempts++>=16) return groups;
         try {
            if(!currentRead) {
               readRows(scip,SCIPgetConss(scip),SCIPgetNConss(scip),parser,currentAffine,currentNonlinear);
               currentRead=true;
            }
            auto mapped=[&](const Poly& original) {
               Poly p;parser.charge((int)original.size());
               for(const auto& term:original) {
                  Key key;parser.charge((int)term.first.size());
                  for(auto v:term.first) {
                     SCIP_VAR* t=nullptr;
                     if(SCIPgetTransformedVar(scip,v,&t)!=SCIP_OKAY || !activeVariable(t)) throw Decline();
                     key.push_back(t);
                  }
                  std::sort(key.begin(),key.end(),VarLess());
                  if(!p.emplace(key,term.second).second) throw Decline();
               }
               return p;
            };
            auto sideFor=[&](const Poly& expected)->const Side& {
               for(const auto& side:currentAffine) {
                  parser.charge();
                  if(SCIPconsIsActive(side.cons) && SCIPconsIsEnabled(side.cons) && proportional(side.p,expected,parser)) return side;
               }
               throw Decline();
            };
            auto sourceFor=[&](const Poly& expected)->Source {
               for(const auto& source:currentNonlinear) {
                  parser.charge();
                  if(SCIPconsIsActive(source.cons) && SCIPconsIsEnabled(source.cons) && proportional(source.p,expected,parser)) return source;
               }
               throw Decline();
            };
            Group live=g;
            for(auto& mode:live) for(SCIP_VAR** v:{&mode.s,&mode.t,&mode.y}) {
               SCIP_VAR* t=nullptr;parser.charge();
               if(SCIPgetTransformedVar(scip,*v,&t)!=SCIP_OKAY || !activeVariable(t) ||
                  (v==&mode.y && !binary(t))) throw Decline();
               *v=t;
            }
            std::set<SCIP_VAR*,VarLess> roles;
            for(const auto& mode:live) {roles.insert(mode.t);roles.insert(mode.y);}
            if(roles.size()!=2*live.size() || roles.count(live[0].s)) throw Decline();
            const auto& packing=sideFor(mapped(pack));
            std::vector<Source> sources;std::vector<Premise> links;
            std::set<SCIP_CONS*> premises{packing.cons};
            for(size_t i=0;i<g.size();++i) {
               auto source=sourceFor(mapped(nonlinear[g[i].source].p));
               source.q=get(source.p,mon(live[i].s,live[i].t));
               sources.push_back(source);
               const auto& link=sideFor(mapped(affine[g[i].link].p));
               links.push_back({link.p});
               premises.insert(source.cons);premises.insert(link.cons);
            }
            qualify(scip,live,sources,links,packing.p,certificatework,&parser);
            live.epsilon=acceptanceTolerance(scip);
            live.rowepsilon=Q(SCIPepsilon(scip));
            for(auto cons:premises) live.premises.push_back(premiseState(scip,cons,parser));
            groups.push_back(std::move(live));
         } catch(const Budget&) {throw;} catch(...) {continue;}
         if(groups.size()>=16) return groups;
      }
   }
   return groups;
}

double downward(const Q& q) {
   double a=q.convert_to<double>();
   if(!std::isfinite(a) || std::abs(a)>1e12) throw Decline();
   if(Q(a)>q) a=std::nextafter(a,-INFINITY);
   if(Q(a)>q) throw Decline();
   return a;
}
double reference(double t,double y,double alpha) {
   if(!std::isfinite(t) || !std::isfinite(y) || !std::isfinite(alpha) || y<=1e-9 || alpha<=0.0) return 1.0;
   double tau=std::min(std::max(t/y,0.0),alpha*(127.0/128.0));
   if(tau>=alpha) return 128.0;
   return std::min(128.0,std::max(1.0,alpha/(alpha-tau)));
}
using Row=std::map<SCIP_VAR*,double,VarLess>;
Row coefficients(const Group& group,const std::vector<double>& anchors) {
   std::map<SCIP_VAR*,Q,VarLess> exact;
   for(size_t i=0;i<group.size();++i) {
      const auto& m=group[i];Q k(anchors[i]);
      exact[m.t]+=m.c/m.alpha*k*k/2; exact[m.y]-=m.c*(k-1)*(k-1)/2;
   }
   Row row;for(const auto& t:exact) row[t.first]=downward(t.second);
   if(row.count(group[0].s)) throw Decline();
   row[group[0].s]=-0.5;return row;
}

double allowance(SCIP* scip,const Group& group,const std::vector<double>& anchors,const Row& row) {
   Q side=group[0].ds/2;
   for(size_t i=0;i<group.size();++i) {
      const auto& m=group[i];Q k(anchors[i]);
      Q a=m.c/m.alpha*k*k/2,b=m.c*(k-1)*(k-1)/2;
      side+=a*(m.offerror+m.activeerror)+b*m.dy;
      side+=(a-Q(row.at(m.t)))*m.dt+(-b-Q(row.at(m.y)))*m.dy;
   }
   Q radius=group[0].ds,magnitude=0;
   for(const auto& m:group) {
      Q hi=m.upper;
      radius+=2*(Q(row.at(m.t))*hi+abs(Q(row.at(m.y)))*m.dy);
      magnitude+=abs(Q(row.at(m.t)))*std::max(hi,m.dt)+abs(Q(row.at(m.y)))*(1+m.dy);
   }
   magnitude+=2*std::max(Q(0),radius)+1+side;
   Q n(2*row.size()+4),gamma=n*unit/(1-n*unit);
   side+=2*gamma*magnitude+2*n*subnormal;
   double upper=-downward(-side);
   return upper;
}

// This certifies the actual row after SCIPvarAddToRow has converted variables
// and possibly removed coefficients. Every participating column is nonnegative.
bool storedRowIsValid(SCIP* scip, SCIP_ROW* row, const Row& desired, SCIP_VAR* service, double side=0.0) {
   if(SCIProwGetLhs(row)!=-SCIPinfinity(scip) || SCIProwGetRhs(row)<side || SCIProwGetConstant(row)!=0.0)
      return false;
   Row stored;
   for(int j=0;j<SCIProwGetNNonz(row);++j) {
      SCIP_VAR* var=SCIPcolGetVar(SCIProwGetCols(row)[j]);
      double value=SCIProwGetVals(row)[j];
      if(!std::isfinite(value) || desired.find(var)==desired.end()) return false;
      stored[var]=value;
   }
   if(stored[service]!=desired.at(service)) return false;
   for(const auto& x:desired)
      if(SCIPvarGetLbGlobal(x.first)<0.0 || stored[x.first]!=x.second) return false;
   return true;
}

/** Insert only a row that retains its coefficient and tolerance certificates. */
SCIP_RETCODE addCertifiedRow(SCIP* scip,SCIP_SEPA* sepa,const Row& coeffs,
   double side,SCIP_VAR* service,bool force,bool& added,SCIP_Bool& infeasible) {
   added=false;
   for(const auto& x:coeffs)
      if((SCIPvarGetStatus(x.first)!=SCIP_VARSTATUS_COLUMN && SCIPvarGetStatus(x.first)!=SCIP_VARSTATUS_LOOSE) || SCIPvarGetLbGlobal(x.first)<0.0)
         return SCIP_OKAY;
   SCIP_ROW* row=nullptr;
   struct RowOwner {
      SCIP* scip;
      SCIP_ROW*& row;
      ~RowOwner() { if(row!=nullptr) (void)SCIPreleaseRow(scip,&row); }
   } owner{scip,row};
   SCIP_CALL( SCIPcreateEmptyRowSepa(scip,&row,sepa,"sharedservice",-SCIPinfinity(scip),side,FALSE,FALSE,FALSE) );
   for(const auto& x:coeffs) {SCIP_CALL( SCIPaddVarToRow(scip,row,x.first,x.second) );}
   if(storedRowIsValid(scip,row,coeffs,service,side) && (force || SCIPisCutEfficacious(scip,nullptr,row))) {
      SCIProwLock(row);
      SCIP_RETCODE retcode=SCIPaddRow(scip,row,TRUE,&infeasible);
      SCIProwUnlock(row);
      SCIP_CALL( retcode );
      bool found=false;
      for(int j=0;j<SCIPgetNCuts(scip);++j) if(SCIPgetCuts(scip)[j]==row) found=true;
      if(!found || !storedRowIsValid(scip,row,coeffs,service,side)) {
         SCIP_CALL( SCIPreleaseRow(scip,&row) );
         return SCIP_INVALIDDATA;
      }
      added=true;
   }
   SCIP_CALL( SCIPreleaseRow(scip,&row) );
   return SCIP_OKAY;
}

}

struct RowLess {
   bool operator()(const Row& a,const Row& b) const {
      return std::lexicographical_compare(a.begin(),a.end(),b.begin(),b.end(),
         [](const Row::value_type& x,const Row::value_type& y) {
            int i=SCIPvarGetIndex(x.first),j=SCIPvarGetIndex(y.first);
            return i!=j?i<j:x.second<y.second;
         });
   }
};
static thread_local SCIP* activeMain=nullptr;

/** A completed SCIP may remain allocated while an independent solve starts. */
static bool mainAvailable(SCIP* scip) {
   return activeMain==nullptr || activeMain==scip || SCIPgetStage(activeMain)==SCIP_STAGE_SOLVED;
}

// The data type has a name of its own: a second C++ definition of
// SCIP_SepaData in the program would break the one-definition rule.
namespace {
struct SharedserviceData {
   bool main=false;
   bool replay=false;
   struct Saved {Row row;double side;SCIP_VAR* service;const Group* group;};
   std::vector<Saved> saved;
   SCIP_Bool enabled=TRUE;
   SCIP_Bool conditionalonly=TRUE;
   bool tried=false;
   int rounds=0,rows=0;
   double seconds=0.0;
   std::vector<Group> groups;
   std::set<Row,RowLess> seen;
   Parser premiseWork;
};
SharedserviceData* sharedserviceData(SCIP_SEPA* sepa) {
   return reinterpret_cast<SharedserviceData*>(SCIPsepaGetData(sepa));
}
}

static SCIP_RETCODE releaseGroups(SCIP* scip, SharedserviceData* data) {
   data->saved.clear();
   data->seen.clear();
   for(auto& group:data->groups) for(auto& premise:group.premises) {
      SCIP_CALL( SCIPreleaseCons(scip,&premise.cons) );
   }
   for(auto& group:data->groups) for(auto& mode:group)
      for(SCIP_VAR** var:{&mode.s,&mode.t,&mode.y}) {
         SCIP_CALL( SCIPreleaseVar(scip,var) );
      }
   data->groups.clear();return SCIP_OKAY;
}

static SCIP_DECL_SEPAINITSOL(initsolSharedservice) {
   auto d=sharedserviceData(sepa);
   if(!d->main && d->enabled && SCIPgetSubscipDepth(scip)==0 && mainAvailable(scip)) {
      d->main=true;activeMain=scip;
   }
   if(d->main) d->replay=!d->saved.empty();
   return SCIP_OKAY;
}
static SCIP_DECL_SEPAINIT(initSharedservice) {
   auto d=sharedserviceData(sepa);
   d->main=d->enabled && SCIPgetSubscipDepth(scip)==0 && mainAvailable(scip);
   if(d->main) activeMain=scip;
   // A new transformed problem cannot replay rows owning the old columns.
   d->saved.clear();d->replay=false;
   SCIP_CALL( releaseGroups(scip,d) ); d->tried=false; d->rounds=0; d->rows=0; d->seconds=0.0;d->premiseWork=Parser();d->groups.clear();d->seen.clear();return SCIP_OKAY;
}
static SCIP_DECL_SEPAEXIT(exitSharedservice) {
   auto d=sharedserviceData(sepa);
   if(d->enabled && d->main) SCIPinfoMessage(scip,nullptr,"[feature] name=%s applicable=%d acted=%d seconds=%.6f\n",d->conditionalonly?"shared-service-conditional":"shared-service-perspective",(!d->groups.empty() || d->rows>0),d->rows>0,d->seconds);
   SCIP_CALL( releaseGroups(scip,d) );
   if(activeMain==scip) activeMain=nullptr;
   return SCIP_OKAY;
}
static SCIP_DECL_SEPAFREE(freeSharedservice) {
   if(activeMain==scip) activeMain=nullptr;
   SCIP_CALL( releaseGroups(scip,sharedserviceData(sepa)) );
   delete sharedserviceData(sepa);SCIPsepaSetData(sepa,nullptr);return SCIP_OKAY;
}
static SCIP_DECL_SEPACOPY(copySharedservice) {return SCIPincludeSepaSharedservice(scip);}
static SCIP_DECL_SEPAEXECLP(execSharedservice) {
   auto d=sharedserviceData(sepa);*result=SCIP_DIDNOTRUN;
   if(!d->enabled || !d->main || SCIPgetDepth(scip)!=0 || SCIPgetSubscipDepth(scip)!=0 || ((d->rounds>=16 || d->rows>=128) && !d->replay) || SCIPisExact(scip)) return SCIP_OKAY;
   if(!SCIPpremiseLPChecks(scip)) return SCIP_OKAY;
   auto start=std::chrono::steady_clock::now();
   try {
      double remaining=2.-d->seconds;
      if(remaining<=0) throw Budget();
      auto& work=d->premiseWork;work.timed=true;work.nexttimecheck=work.ops;
      work.deadline=start+std::chrono::duration_cast<std::chrono::steady_clock::duration>(std::chrono::duration<double>(remaining));
      work.charge(0);
      if(!d->tried) {
         d->tried=true;d->groups=discover(scip,d->conditionalonly,&work);
         // Keep cached variables alive even when a restart removes their columns.
         for(const auto& group:d->groups) for(const auto& mode:group)
            for(auto var:{mode.s,mode.t,mode.y}) { SCIP_CALL( SCIPcaptureVar(scip,var) ); }
         for(const auto& group:d->groups) for(const auto& premise:group.premises) {
            SCIP_CALL( SCIPcaptureCons(scip,premise.cons) );
         }
      }
      // Integrality metadata is not an integrality check. Revalidate the live
      // selectors on every call, including replay after a root restart.
      for(const auto& group:d->groups) for(const auto& mode:group)
         if(!binary(mode.y)) {d->saved.clear();d->replay=false;throw Decline();}
      *result=SCIP_DIDNOTFIND;
      auto insert=[&](const Group& group,const std::vector<double>& anchors,bool seed)->SCIP_RETCODE {
         if(d->rows>=128) return SCIP_OKAY;
         if(!premisesUnchanged(scip,group,work)) throw Decline();
         // A root restart can run presolve again after discovery. Do not let
         // SCIP silently substitute a cached column with uncertified arithmetic.
         for(const auto& m:group) for(auto v:{m.s,m.t,m.y})
            if((SCIPvarGetStatus(v)!=SCIP_VARSTATUS_COLUMN && SCIPvarGetStatus(v)!=SCIP_VARSTATUS_LOOSE) || SCIPvarGetLbGlobal(v)<0.0)
               return SCIP_OKAY;
         Row coeffs=coefficients(group,anchors);
         double side=allowance(scip,group,anchors,coeffs);
         if(d->seen.count(coeffs)) return SCIP_OKAY;
         // Evaluate the stored row exactly on the stored LP values. An uncertain
         // or tolerance-sized violation supplies no refinement.
         if(!seed) {
            Q activity=0;
            for(const auto& x:coeffs) {double value=SCIPgetSolVal(scip,nullptr,x.first);if(!std::isfinite(value)) return SCIP_OKAY;activity+=Q(x.second)*Q(value);}
            if(activity<=Q(side)+Q(SCIPfeastol(scip))) return SCIP_OKAY;
         }
         bool added=false;SCIP_Bool infeasible=FALSE;
         SCIP_CALL( addCertifiedRow(scip,sepa,coeffs,side,group[0].s,seed,added,infeasible) );
         if(added) {
            d->seen.insert(coeffs);d->saved.push_back({coeffs,side,group[0].s,&group});
            ++d->rows;*result=infeasible?SCIP_CUTOFF:SCIP_SEPARATED;
         }
         return SCIP_OKAY;
      };
      if(d->replay) {
         d->replay=false;
         for(const auto& saved:d->saved) {
            if(!premisesUnchanged(scip,*saved.group,work)) throw Decline();
            bool added=false;SCIP_Bool infeasible=FALSE;
            SCIP_CALL( addCertifiedRow(scip,sepa,saved.row,saved.side,saved.service,true,added,infeasible) );
            if(added) *result=infeasible?SCIP_CUTOFF:SCIP_SEPARATED;
            if(infeasible) break;
         }
         d->seconds+=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
         return SCIP_OKAY;
      }
      if(d->rounds==0) {
         for(double k:{1.,2.,4.,8.,16.,32.,64.,128.}) {
            for(const auto& g:d->groups) {
               try {SCIP_CALL(insert(g,std::vector<double>(g.size(),k),true));} catch(const Decline&) {}
               if(*result==SCIP_CUTOFF) break;
            }
            if(*result==SCIP_CUTOFF) break;
         }
      } else for(const auto& g:d->groups) {
         std::vector<double> anchors;
         for(const auto& m:g) anchors.push_back(reference(SCIPgetSolVal(scip,nullptr,m.t),SCIPgetSolVal(scip,nullptr,m.y),m.alpha.convert_to<double>()));
         try {SCIP_CALL(insert(g,anchors,false));} catch(const Decline&) {}
         if(*result==SCIP_CUTOFF) break;
      }
      ++d->rounds;
      if(*result==SCIP_DIDNOTFIND) d->rounds=16;
   } catch(...) {SCIP_CALL( releaseGroups(scip,d) );d->rounds=16;}
   d->seconds+=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
   return SCIP_OKAY;
}

SCIP_RETCODE SCIPincludeSepaSharedservice(SCIP* scip) {
   SCIP_SEPA* sepa=nullptr;auto data=new SharedserviceData;
   SCIP_CALL( SCIPincludeSepaBasic(scip,&sepa,"sharedservice","exclusive shared-service perspective cuts",100000,0,1.0,FALSE,FALSE,execSharedservice,nullptr,reinterpret_cast<SCIP_SEPADATA*>(data)) );
   SCIP_CALL( SCIPsetSepaInit(scip,sepa,initSharedservice) );
   SCIP_CALL( SCIPsetSepaInitsol(scip,sepa,initsolSharedservice) );
   SCIP_CALL( SCIPsetSepaExit(scip,sepa,exitSharedservice) );
   SCIP_CALL( SCIPsetSepaFree(scip,sepa,freeSharedservice) );
   SCIP_CALL( SCIPsetSepaCopy(scip,sepa,copySharedservice) );
   SCIP_CALL( SCIPaddBoolParam(scip,"separating/sharedservice/enabled","enable exclusive shared-service perspective cuts",&data->enabled,FALSE,TRUE,nullptr,nullptr) );
   SCIP_CALL( SCIPaddBoolParam(scip,"separating/sharedservice/conditionalonly","require the source -alpha*s*y monomial in every retained mode",&data->conditionalonly,FALSE,TRUE,nullptr,nullptr) );
   return SCIP_OKAY;
}
