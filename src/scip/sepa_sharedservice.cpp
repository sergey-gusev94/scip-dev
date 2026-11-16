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
#include <cstring>
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

namespace {
using Q = boost::multiprecision::cpp_rational;
struct VarLess {
   bool operator()(SCIP_VAR* a, SCIP_VAR* b) const { return SCIPvarGetIndex(a)<SCIPvarGetIndex(b); }
};
using Key = std::vector<SCIP_VAR*>;
struct KeyLess {
   bool operator()(const Key& a, const Key& b) const {
      return std::lexicographical_compare(a.begin(), a.end(), b.begin(), b.end(), VarLess());
   }
};
using Poly = std::map<Key, Q, KeyLess>;
struct Decline {};
struct Budget {};
Key mon(SCIP_VAR* a, SCIP_VAR* b) {
   Key k{a,b}; std::sort(k.begin(), k.end(), VarLess()); return k;
}
Q get(const Poly& p, const Key& k) { auto i=p.find(k); return i==p.end() ? Q(0) : i->second; }
bool binary(SCIP_VAR* v) {
   return SCIPvarGetType(v)!=SCIP_VARTYPE_CONTINUOUS && SCIPvarGetLbGlobal(v)>=0.0 && SCIPvarGetUbGlobal(v)<=1.0;
}
struct RationalPoly { Poly n,d; };
struct Parser {
   int visits=0, ops=0;
   void charge(int n=1) { ops+=n; if(ops>200000) throw Budget(); }
   Poly clean(Poly p) {
      charge((int)p.size());
      for(auto i=p.begin(); i!=p.end();) {
         if(i->second==0) i=p.erase(i);
         else {
            if(i->first.size()>2) throw Decline();
            auto n=numerator(i->second); if(n<0) n=-n;
            if((n!=0 && boost::multiprecision::msb(n)>2048) || boost::multiprecision::msb(denominator(i->second))>2048) throw Budget();
            ++i;
         }
      }
      if(p.size()>32) throw Decline();
      return p;
   }
   Poly add(Poly a,const Poly& b) { for(const auto& t:b) a[t.first]+=t.second; return clean(a); }
   Poly scale(Poly a,const Q& b) { for(auto& t:a) t.second*=b; return clean(a); }
   Poly mul(const Poly& a,const Poly& b) {
      charge((int)(a.size()*b.size())); Poly p;
      for(const auto& x:a) for(const auto& y:b) {
         Key k=x.first; k.insert(k.end(),y.first.begin(),y.first.end());
         std::sort(k.begin(),k.end(),VarLess()); p[k]+=x.second*y.second;
      }
      return clean(p);
   }
   bool positive(const Poly& p) {
      if(get(p,{})<=0) return false;
      for(const auto& t:p) if(!t.first.empty() && (t.first.size()!=1 || t.second<=0 || SCIPvarGetLbGlobal(t.first[0])<0.0)) return false;
      return true;
   }
   RationalPoly expr(SCIP* scip,SCIP_EXPR* e,int depth=0) {
      if(++visits>100000) throw Budget();
      if(depth>128) throw Decline();
      if(SCIPisExprVar(scip,e)) return {{{{SCIPgetVarExprVar(e)},Q(1)}}, {{{},Q(1)}}};
      if(SCIPisExprValue(scip,e) && !std::isfinite(SCIPgetValueExprValue(e))) throw Decline();
      if(SCIPisExprValue(scip,e)) return {{{{},Q(SCIPgetValueExprValue(e))}}, {{{},Q(1)}}};
      int nc=SCIPexprGetNChildren(e); auto ch=SCIPexprGetChildren(e);
      if(SCIPisExprSum(scip,e)) {
         RationalPoly p{{{{},Q(SCIPgetConstantExprSum(e))}}, {{{},Q(1)}}};
         auto co=SCIPgetCoefsExprSum(e);
         for(int i=0;i<nc;++i) {
            auto q=expr(scip,ch[i],depth+1);
            p={add(mul(p.n,q.d),scale(mul(q.n,p.d),Q(co[i]))),mul(p.d,q.d)};
         }
         return p;
      }
      if(SCIPisExprProduct(scip,e)) {
         RationalPoly p{{{{},Q(SCIPgetCoefExprProduct(e))}}, {{{},Q(1)}}};
         for(int i=0;i<nc;++i) { auto q=expr(scip,ch[i],depth+1); p={mul(p.n,q.n),mul(p.d,q.d)}; }
         return p;
      }
      if(SCIPisExprPower(scip,e) && nc==1) {
         auto p=expr(scip,ch[0],depth+1); double exponent=SCIPgetExponentExprPow(e);
         if(exponent==1.0) return p;
         if(exponent==2.0) return {mul(p.n,p.n),mul(p.d,p.d)};
         if(exponent==-1.0 && positive(p.n)) return {p.d,p.n};
      }
      throw Decline();
   }
};
struct Mode { SCIP_VAR *s,*t,*y; Q c,alpha; int source=0,link=0; Q offerror=0,activeerror=0,ds=0,dy=0,dt=0,upper=0; bool conditional=false; };
using Group=std::vector<Mode>;
struct Side { Poly p; };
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
Evaluation evaluate(SCIP* scip,SCIP_EXPR* expr,const Box& box,int& count) {
   if(++count>256) throw Decline();
   if(SCIPisExprVar(scip,expr)) return {box.at(SCIPgetVarExprVar(expr)),0};
   if(SCIPisExprValue(scip,expr)) {Q v(SCIPgetValueExprValue(expr));return {{v,v},0};}
   auto children=SCIPexprGetChildren(expr);int n=SCIPexprGetNChildren(expr);
   if(SCIPisExprSum(scip,expr)) {
      Q c(SCIPgetConstantExprSum(expr));Evaluation v{{c,c},0};
      for(int i=0;i<n;++i) {Q a(SCIPgetCoefsExprSum(expr)[i]);v=v+Evaluation{{a,a},0}*evaluate(scip,children[i],box,count);}
      return v;
   }
   if(SCIPisExprProduct(scip,expr)) {
      Q c(SCIPgetCoefExprProduct(expr));Evaluation v{{c,c},0};
      for(int i=0;i<n;++i) v=v*evaluate(scip,children[i],box,count);
      return v;
   }
   if(SCIPisExprPower(scip,expr) && n==1) {
      auto a=evaluate(scip,children[0],box,count);double power=SCIPgetExponentExprPow(expr);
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
Q affineAllowance(const Poly& p,const Box& box,const Q& eps) {
   Evaluation value{{0,0},0};Q magnitude=1;
   for(const auto& term:p) {
      Evaluation t{{term.second,term.second},0};
      for(auto x:term.first) t=t*Evaluation{box.at(x),0};
      value=value+t;magnitude+=t.value.mag();
   }
   // Covers relative activity/side tests, including checkrelmaxabs, and
   // subtraction roundoff. The nonlinear handler instead uses absolute eps.
   return eps/(1-eps)*(magnitude+value.error)+value.error;
}
struct Source { Poly p,d; SCIP_EXPR* expr; double bound; Q q; };
struct Premise { Poly p; };
Q lowerMargin(SCIP_VAR* v,const Q& eps) {
   Q lb(SCIPvarGetLbGlobal(v));return std::max(Q(0),Q(-lb+eps/(1-eps)*std::max(Q(1),Q(abs(lb)))));
}
/** EPSFLOOR adds feastol before floor; its rounding near binary one also
 *  belongs to the accepted integrality set. Enclose that absolute ulp error. */
Q acceptanceTolerance(SCIP* scip) {
   return Q(SCIPfeastol(scip))+8*unit+8*subnormal;
}

void qualify(SCIP* scip,Group& group,const std::vector<Source>& sources,const std::vector<Premise>& links,const Poly& pack,int& work) {
   Q eps=acceptanceTolerance(scip);if(eps<=0 || eps>=Q(1)/100) throw Decline();
   Box box;Q ds=lowerMargin(group[0].s,eps),dy=eps;
   auto bounds=[&](SCIP_VAR* v) {
      double upper=SCIPvarGetUbGlobal(v),lower=SCIPvarGetLbGlobal(v);
      if(SCIPisInfinity(scip,std::abs(upper)) || SCIPisInfinity(scip,std::abs(lower))) throw Decline();
      Q l(lower),u(upper);
      return Interval(l-eps/(1-eps)*std::max(Q(1),Q(abs(l))),u+eps/(1-eps)*std::max(Q(1),Q(abs(u))));
   };
   for(size_t i=0;i<group.size();++i) {
      auto& m=group[i];const auto& p=links[i].p;
      Q a=get(p,{m.t}),b=abs(get(p,{m.y})),constant=abs(get(p,{}));
      Q n(2*p.size()+4),gamma=n*unit/(1-n*unit),rho=eps/(1-eps)*(1+gamma)+gamma;
      if(a<=rho*a) throw Decline();
      Q hi=(b*(1+dy)+constant+eps/(1-eps)+2*n*subnormal+rho*(b*(1+dy)+constant))/(a-rho*a);
      if(!SCIPisInfinity(scip,SCIPvarGetUbGlobal(m.t))) hi=std::min(hi,bounds(m.t).hi);
      Q lb(SCIPvarGetLbGlobal(m.t));
      box[m.t]={lb-eps/(1-eps)*std::max(Q(1),Q(abs(lb))),hi};
      box[m.y]={-dy,1+dy};m.upper=hi;
   }
   for(const auto& t:pack) for(auto v:t.first) if(!box.count(v)) box[v]=bounds(v);
   Q lower=get(pack,{})+2*get(pack,{group[0].y});
   for(const auto& t:pack) if(!t.first.empty()) lower+=t.second*box.at(t.first[0]).lo;
   if(lower<=affineAllowance(pack,box,eps)) throw Decline();
   Q radius=ds;
   for(const auto& m:group) radius+=Q(16384)*m.c/m.alpha*box[m.t].hi+Q(16129)*m.c*dy;
   for(size_t i=0;i<group.size();++i) {
      auto& m=group[i];const auto& src=sources[i];const auto& off=links[i].p;
      Box b=box;b[m.s]={-ds,radius};b[m.y]={-dy,dy};
      Q offerror=Q((affineAllowance(off,b,eps)-get(off,{})+abs(get(off,{m.y}))*dy)/get(off,{m.t}));
      m.offerror=std::max(Q(0),offerror);m.activeerror=0;m.ds=ds;m.dy=dy;m.dt=lowerMargin(m.t,eps);
      Q left=0,right=std::min(m.c,radius);
      for(int bin=0;;++bin) {
         if(bin>=128) throw Decline();
         b[m.s]={left==0?-ds:left,right};b[m.y]={1-dy,1+dy};
         b[m.t].lo=std::min(Q(0),b[m.t].lo);
         int count=0;auto eval=evaluate(scip,src.expr,b,count);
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


std::vector<Group> discover(SCIP* scip, bool conditionalonly=false) {
   int certificatework=0,attempts=0;
   Parser parser; std::vector<Side> affine; std::vector<Source> nonlinear;
   auto conss=SCIPgetOrigConss(scip); int nconss=SCIPgetNOrigConss(scip);
   for(int i=0;i<nconss;++i) {
      parser.charge();
      SCIP_CONS* cons=conss[i];
      if(!SCIPconsIsChecked(cons) || !SCIPconsIsEnforced(cons) || SCIPconsIsModifiable(cons)) continue;
      const char* name=SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      RationalPoly rf; double lhs=-SCIPinfinity(scip),rhs=SCIPinfinity(scip);
      try {
         if(strcmp(name,"nonlinear")==0) {
            rf=parser.expr(scip,SCIPgetExprNonlinear(cons)); lhs=SCIPgetLhsNonlinear(cons); rhs=SCIPgetRhsNonlinear(cons);
         } else {
            Poly p;
            if(strcmp(name,"linear")==0) {
               auto vs=SCIPgetVarsLinear(scip,cons); auto cs=SCIPgetValsLinear(scip,cons); int nv=SCIPgetNVarsLinear(scip,cons);
               // The original check sums stored entries before presolve merges
               // columns. Exact merging would lose their evaluation error.
               for(int j=0;j<nv;++j) {
                  parser.charge();
                  if(!p.emplace(Key{vs[j]},Q(cs[j])).second) throw Decline();
               }
               lhs=SCIPgetLhsLinear(scip,cons); rhs=SCIPgetRhsLinear(scip,cons);
            } else if(strcmp(name,"varbound")==0) {
               p[{SCIPgetVarVarbound(scip,cons)}]+=1; p[{SCIPgetVbdvarVarbound(scip,cons)}]+=Q(SCIPgetVbdcoefVarbound(scip,cons));
               lhs=SCIPgetLhsVarbound(scip,cons); rhs=SCIPgetRhsVarbound(scip,cons);
            } else if(strcmp(name,"setppc")==0) {
               auto vs=SCIPgetVarsSetppc(scip,cons); int nv=SCIPgetNVarsSetppc(scip,cons);
               for(int j=0;j<nv;++j) {parser.charge();p[{vs[j]}]+=1;}
               auto type=SCIPgetTypeSetppc(scip,cons);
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
               affine.push_back({p});
            else if(!linear && p.size()<=4) nonlinear.push_back({p,rf.d,SCIPgetExprNonlinear(cons),bound,Q(0)});
         }
      } catch(const Decline&) { continue; }
   }
   std::map<SCIP_VAR*,std::map<SCIP_VAR*,int,VarLess>,VarLess> gates;
   std::vector<Poly> packs;
   for(size_t index=0;index<affine.size();++index) {
      const auto& p=affine[index].p; std::vector<std::pair<SCIP_VAR*,Q>> terms;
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
               for(const auto& m:modes) if(m.s==s && m.t==t && m.y==y && m.c==c/q && m.alpha==al/q) duplicate=true;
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
            std::vector<Source> sources;std::vector<Premise> links;
            for(const auto& m:g) {
               auto source=nonlinear[m.source];source.q=get(source.p,mon(m.s,m.t));
               sources.push_back(source);links.push_back({affine[m.link].p});
            }
            qualify(scip,g,sources,links,pack,certificatework);
         } catch(...) {continue;}
         // A transformed pointer is insufficient: refuse aggregation and negation.
         for(auto& m:g) for(SCIP_VAR** v:{&m.s,&m.t,&m.y}) {
            SCIP_VAR* mapped=nullptr;
            if(SCIPgetTransformedVar(scip,*v,&mapped)!=SCIP_OKAY || mapped==nullptr ||
               (SCIPvarGetStatus(mapped)!=SCIP_VARSTATUS_COLUMN && SCIPvarGetStatus(mapped)!=SCIP_VARSTATUS_LOOSE) || SCIPvarGetLbGlobal(mapped)<0.0) { valid=false; break; }
            *v=mapped;
         }
         std::set<SCIP_VAR*,VarLess> roles;
         for(const auto& m:g) {roles.insert(m.t);roles.insert(m.y);}
         if(roles.size()!=2*g.size() || roles.count(g[0].s)) valid=false;
         if(valid) groups.push_back(g);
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

struct SCIP_SepaData {
   bool main=false;
   bool replay=false;
   struct Saved {Row row;double side;SCIP_VAR* service;};
   std::vector<Saved> saved;
   SCIP_Bool enabled=FALSE;
   SCIP_Bool conditionalonly=FALSE;
   bool tried=false;
   int rounds=0,rows=0;
   double seconds=0.0;
   std::vector<Group> groups;
   std::set<Row,RowLess> seen;
};

static SCIP_RETCODE releaseGroups(SCIP* scip, SCIP_SEPADATA* data) {
   data->saved.clear();
   data->seen.clear();
   for(auto& group:data->groups) for(auto& mode:group)
      for(SCIP_VAR** var:{&mode.s,&mode.t,&mode.y}) {
         SCIP_CALL( SCIPreleaseVar(scip,var) );
      }
   data->groups.clear();return SCIP_OKAY;
}

static SCIP_DECL_SEPAINITSOL(initsolSharedservice) {
   auto d=SCIPsepaGetData(sepa);
   if(!d->main && d->enabled && SCIPgetSubscipDepth(scip)==0 && mainAvailable(scip)) {
      d->main=true;activeMain=scip;
   }
   if(d->main) d->replay=!d->saved.empty();
   return SCIP_OKAY;
}
static SCIP_DECL_SEPAINIT(initSharedservice) {
   auto d=SCIPsepaGetData(sepa);
   d->main=d->enabled && SCIPgetSubscipDepth(scip)==0 && mainAvailable(scip);
   if(d->main) activeMain=scip;
   SCIP_CALL( releaseGroups(scip,d) ); d->tried=false; d->rounds=0; d->rows=0; d->seconds=0.0;d->groups.clear();d->seen.clear();return SCIP_OKAY;
}
static SCIP_DECL_SEPAEXIT(exitSharedservice) {
   auto d=SCIPsepaGetData(sepa);
   if(d->enabled && d->main) SCIPinfoMessage(scip,nullptr,"[feature] name=shared-service-perspective applicable=%d acted=%d seconds=%.6f\n",!d->groups.empty(),d->rows>0,d->seconds);
   SCIP_CALL( releaseGroups(scip,d) );
   if(activeMain==scip) activeMain=nullptr;
   return SCIP_OKAY;
}
static SCIP_DECL_SEPAFREE(freeSharedservice) {
   if(activeMain==scip) activeMain=nullptr;
   SCIP_CALL( releaseGroups(scip,SCIPsepaGetData(sepa)) );
   delete SCIPsepaGetData(sepa);SCIPsepaSetData(sepa,nullptr);return SCIP_OKAY;
}
static SCIP_DECL_SEPACOPY(copySharedservice) {return SCIPincludeSepaSharedservice(scip);}
static SCIP_DECL_SEPAEXECLP(execSharedservice) {
   auto d=SCIPsepaGetData(sepa);*result=SCIP_DIDNOTRUN;
   if(!d->enabled || !d->main || SCIPgetDepth(scip)!=0 || SCIPgetSubscipDepth(scip)!=0 || ((d->rounds>=16 || d->rows>=128) && !d->replay) || SCIPisExact(scip)) return SCIP_OKAY;
   auto start=std::chrono::steady_clock::now();
   try {
      if(!d->tried) {
         d->tried=true;d->groups=discover(scip,d->conditionalonly);
         // Keep cached variables alive even when a restart removes their columns.
         for(const auto& group:d->groups) for(const auto& mode:group)
            for(auto var:{mode.s,mode.t,mode.y}) { SCIP_CALL( SCIPcaptureVar(scip,var) ); }
      }
      *result=SCIP_DIDNOTFIND;
      auto insert=[&](const Group& group,const std::vector<double>& anchors,bool seed)->SCIP_RETCODE {
         if(d->rows>=128) return SCIP_OKAY;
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
            d->seen.insert(coeffs);d->saved.push_back({coeffs,side,group[0].s});
            ++d->rows;*result=infeasible?SCIP_CUTOFF:SCIP_SEPARATED;
         }
         return SCIP_OKAY;
      };
      if(d->replay) {
         d->replay=false;
         for(const auto& saved:d->saved) {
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
   SCIP_SEPA* sepa=nullptr;auto data=new SCIP_SepaData;
   SCIP_CALL( SCIPincludeSepaBasic(scip,&sepa,"sharedservice","exclusive shared-service perspective cuts",100000,0,1.0,FALSE,FALSE,execSharedservice,nullptr,data) );
   SCIP_CALL( SCIPsetSepaInit(scip,sepa,initSharedservice) );
   SCIP_CALL( SCIPsetSepaInitsol(scip,sepa,initsolSharedservice) );
   SCIP_CALL( SCIPsetSepaExit(scip,sepa,exitSharedservice) );
   SCIP_CALL( SCIPsetSepaFree(scip,sepa,freeSharedservice) );
   SCIP_CALL( SCIPsetSepaCopy(scip,sepa,copySharedservice) );
   SCIP_CALL( SCIPaddBoolParam(scip,"separating/sharedservice/enabled","enable exclusive shared-service perspective cuts",&data->enabled,FALSE,FALSE,nullptr,nullptr) );
   SCIP_CALL( SCIPaddBoolParam(scip,"separating/sharedservice/conditionalonly","require the source -alpha*s*y monomial in every retained mode",&data->conditionalonly,FALSE,FALSE,nullptr,nullptr) );
   return SCIP_OKAY;
}
