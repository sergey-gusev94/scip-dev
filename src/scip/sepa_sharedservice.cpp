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
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

namespace {
using Q = boost::multiprecision::cpp_rational;
using Key = std::vector<SCIP_VAR*>;
struct KeyLess {
   bool operator()(const Key& a, const Key& b) const {
      return std::lexicographical_compare(a.begin(), a.end(), b.begin(), b.end(), std::less<SCIP_VAR*>());
   }
};
using Poly = std::map<Key, Q, KeyLess>;
struct Decline {};
struct Budget {};
Key mon(SCIP_VAR* a, SCIP_VAR* b) {
   Key k{a,b}; std::sort(k.begin(), k.end(), std::less<SCIP_VAR*>()); return k;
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
         std::sort(k.begin(),k.end(),std::less<SCIP_VAR*>()); p[k]+=x.second*y.second;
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
struct Mode { SCIP_VAR *s,*t,*y; Q c,alpha; };
using Group=std::vector<Mode>;
struct Side { Poly p; };

std::vector<Group> discover(SCIP* scip) {
   Parser parser; std::vector<Side> affine; std::vector<Poly> nonlinear;
   auto conss=SCIPgetOrigConss(scip); int nconss=SCIPgetNOrigConss(scip);
   for(int i=0;i<nconss;++i) {
      parser.charge();
      SCIP_CONS* cons=conss[i]; const char* name=SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      RationalPoly rf; double lhs=-SCIPinfinity(scip),rhs=SCIPinfinity(scip);
      try {
         if(strcmp(name,"nonlinear")==0) {
            rf=parser.expr(scip,SCIPgetExprNonlinear(cons)); lhs=SCIPgetLhsNonlinear(cons); rhs=SCIPgetRhsNonlinear(cons);
         } else {
            Poly p;
            if(strcmp(name,"linear")==0) {
               auto vs=SCIPgetVarsLinear(scip,cons); auto cs=SCIPgetValsLinear(scip,cons); int nv=SCIPgetNVarsLinear(scip,cons);
               for(int j=0;j<nv;++j) {parser.charge();p[{vs[j]}]+=Q(cs[j]);}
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
            if(linear && rf.d.size()==1 && get(rf.d,{})==1) affine.push_back({p});
            else if(!linear && p.size()<=4) nonlinear.push_back(p);
         }
      } catch(const Decline&) { continue; }
   }
   std::map<SCIP_VAR*,std::set<SCIP_VAR*>> gates;
   std::vector<Poly> packs;
   for(const auto& side:affine) {
      const auto& p=side.p; std::vector<std::pair<SCIP_VAR*,Q>> terms;
      for(const auto& t:p) if(t.first.size()==1) terms.push_back({t.first[0],t.second});
      if(terms.size()==2 && get(p,{})>=0) for(int k=0;k<2;++k) {
         auto a=terms[k],b=terms[1-k];
         if(a.second>0 && b.second<0 && !binary(a.first) && SCIPvarGetLbGlobal(a.first)>=0.0 && binary(b.first)) gates[a.first].insert(b.first);
      }
      bool positive=!terms.empty(); for(const auto& t:terms) if(t.second<=0 || SCIPvarGetLbGlobal(t.first)<0.0) positive=false;
      if(positive) packs.push_back(p);
   }
   std::vector<Mode> modes;
   for(const auto& p:nonlinear) for(const auto& term:p) {
      if(term.first.size()!=2 || term.first[0]==term.first[1] || term.second<=0) continue;
      for(int k=0;k<2;++k) {
         SCIP_VAR *s=term.first[k],*t=term.first[1-k];
         if(binary(s) || SCIPvarGetLbGlobal(s)<0.0 || gates.find(t)==gates.end()) continue;
         for(auto y:gates[t]) {
            parser.charge();
            Poly a;
            for(const auto& m:p) { Key key; for(auto v:m.first) if(v!=y) key.push_back(v); a[key]+=m.second; }
            for(auto it=a.begin();it!=a.end();) {if(it->second==0) it=a.erase(it);else ++it;}
            Q c=get(a,{t}), al=-get(a,{s}),q=term.second;
            Poly expected{{mon(s,t),q},{{t},c},{{s},-al}};
            if(c>0 && al>0 && a==expected) {
               bool duplicate=false;
               for(const auto& m:modes) if(m.s==s && m.t==t && m.y==y && m.c==c/q && m.alpha==al/q) duplicate=true;
               if(!duplicate) modes.push_back({s,t,y,c/q,al/q});
               if(modes.size()>4096) throw Budget();
            }
         }
      }
   }
   std::vector<Group> groups; std::set<Key,KeyLess> signatures;
   for(const auto& pack:packs) {
      parser.charge((int)modes.size());
      std::map<SCIP_VAR*,Group> byservice;
      Q side=-get(pack,{});
      for(const auto& m:modes) if(get(pack,{m.y})>0 && get(pack,{m.y})>=side) byservice[m.s].push_back(m);
      for(auto& entry:byservice) {
         auto& g=entry.second; if(g.size()<2) continue;
         Q coefficient=get(pack,{g[0].y}); bool valid=true; Key key{entry.first};
         std::set<SCIP_VAR*> selectors;
         for(auto& m:g) {
            if(get(pack,{m.y})!=coefficient || !selectors.insert(m.y).second) valid=false;
            key.push_back(m.t);key.push_back(m.y);
         }
         if(!valid || !signatures.insert(key).second) continue;
         // A transformed pointer is insufficient: refuse aggregation and negation.
         for(auto& m:g) for(SCIP_VAR** v:{&m.s,&m.t,&m.y}) {
            SCIP_VAR* mapped=nullptr;
            if(SCIPgetTransformedVar(scip,*v,&mapped)!=SCIP_OKAY || mapped==nullptr ||
               (SCIPvarGetStatus(mapped)!=SCIP_VARSTATUS_COLUMN && SCIPvarGetStatus(mapped)!=SCIP_VARSTATUS_LOOSE) || SCIPvarGetLbGlobal(mapped)<0.0) { valid=false; break; }
            *v=mapped;
         }
         std::set<SCIP_VAR*> roles;
         for(const auto& m:g) {roles.insert(m.t);roles.insert(m.y);}
         if(roles.size()!=2*g.size() || roles.count(g[0].s)) valid=false;
         if(valid) groups.push_back(g);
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
using Row=std::map<SCIP_VAR*,double>;
Row coefficients(const Group& group,const std::vector<double>& anchors) {
   std::map<SCIP_VAR*,Q> exact;
   for(size_t i=0;i<group.size();++i) {
      const auto& m=group[i];Q k(anchors[i]);
      exact[m.t]+=m.c/m.alpha*k*k; exact[m.y]-=m.c*(k-1)*(k-1);
   }
   Row row;for(const auto& t:exact) row[t.first]=downward(t.second);
   if(row.count(group[0].s)) throw Decline();
   row[group[0].s]=-1.0;return row;
}

// This certifies the actual row after SCIPvarAddToRow has converted variables
// and possibly removed coefficients. Every participating column is nonnegative.
bool storedRowIsValid(SCIP* scip, SCIP_ROW* row, const Row& desired, SCIP_VAR* service) {
   if(SCIProwGetLhs(row)!=-SCIPinfinity(scip) || SCIProwGetRhs(row)!=0.0 || SCIProwGetConstant(row)!=0.0)
      return false;
   Row stored;
   for(int j=0;j<SCIProwGetNNonz(row);++j) {
      SCIP_VAR* var=SCIPcolGetVar(SCIProwGetCols(row)[j]);
      double value=SCIProwGetVals(row)[j];
      if(!std::isfinite(value) || desired.find(var)==desired.end()) return false;
      stored[var]=value;
   }
   if(stored[service]!=-1.0) return false;
   for(const auto& x:desired)
      if(SCIPvarGetLbGlobal(x.first)<0.0 || stored[x.first]>x.second) return false;
   return true;
}

}

struct SCIP_SepaData {
   SCIP_Bool enabled=FALSE;
   bool tried=false;
   int rounds=0,rows=0;
   double seconds=0.0;
   std::vector<Group> groups;
   std::set<Row> seen;
};

static SCIP_RETCODE releaseGroups(SCIP* scip, SCIP_SEPADATA* data) {
   data->seen.clear();
   for(auto& group:data->groups) for(auto& mode:group)
      for(SCIP_VAR** var:{&mode.s,&mode.t,&mode.y}) {
         SCIP_CALL( SCIPreleaseVar(scip,var) );
      }
   data->groups.clear();return SCIP_OKAY;
}

static SCIP_DECL_SEPAINIT(initSharedservice) {
   auto d=SCIPsepaGetData(sepa);
   SCIP_CALL( releaseGroups(scip,d) ); d->tried=false; d->rounds=0; d->rows=0; d->seconds=0.0;d->groups.clear();d->seen.clear();return SCIP_OKAY;
}
static SCIP_DECL_SEPAEXIT(exitSharedservice) {
   auto d=SCIPsepaGetData(sepa);
   if(d->enabled && SCIPgetSubscipDepth(scip)==0) SCIPinfoMessage(scip,nullptr,"[feature] name=shared-service-perspective applicable=%d acted=%d seconds=%.6f\n",!d->groups.empty(),d->rows>0,d->seconds);
   SCIP_CALL( releaseGroups(scip,d) );return SCIP_OKAY;
}
static SCIP_DECL_SEPAFREE(freeSharedservice) {
   SCIP_CALL( releaseGroups(scip,SCIPsepaGetData(sepa)) );
   delete SCIPsepaGetData(sepa);SCIPsepaSetData(sepa,nullptr);return SCIP_OKAY;
}
static SCIP_DECL_SEPACOPY(copySharedservice) {return SCIPincludeSepaSharedservice(scip);}
static SCIP_DECL_SEPAEXECLP(execSharedservice) {
   auto d=SCIPsepaGetData(sepa);*result=SCIP_DIDNOTRUN;
   if(!d->enabled || SCIPgetDepth(scip)!=0 || SCIPgetSubscipDepth(scip)!=0 || d->rounds>=16 || d->rows>=128 || SCIPisExact(scip)) return SCIP_OKAY;
   auto start=std::chrono::steady_clock::now();
   try {
      if(!d->tried) {
         d->tried=true;d->groups=discover(scip);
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
         if(d->seen.count(coeffs)) return SCIP_OKAY;
         // Evaluate the stored row exactly on the stored LP values. An uncertain
         // or tolerance-sized violation supplies no refinement.
         if(!seed) {
            Q activity=0;
            for(const auto& x:coeffs) {double value=SCIPgetSolVal(scip,nullptr,x.first);if(!std::isfinite(value)) return SCIP_OKAY;activity+=Q(x.second)*Q(value);}
            if(activity<=Q(SCIPfeastol(scip))) return SCIP_OKAY;
         }
         SCIP_ROW* row=nullptr;SCIP_Bool infeasible=FALSE;
         SCIP_CALL( SCIPcreateEmptyRowSepa(scip,&row,sepa,"sharedservice",-SCIPinfinity(scip),0.0,FALSE,FALSE,FALSE) );
         // One coefficient per active column, no scaling or merging afterward.
         for(const auto& x:coeffs) {SCIP_CALL( SCIPaddVarToRow(scip,row,x.first,x.second) );}
         if(storedRowIsValid(scip,row,coeffs,group[0].s) && (seed || SCIPisCutEfficacious(scip,nullptr,row))) {
            // No rowprep cleanup or scaling is used. In non-exact mode the
            // pinned sepastore captures this same row and LP application locks
            // it without changing coefficients. Lock during insertion as well.
            SCIProwLock(row);
            SCIP_RETCODE retcode=SCIPaddRow(scip,row,TRUE,&infeasible);
            SCIProwUnlock(row);
            SCIP_CALL( retcode );
            bool found=false;
            for(int j=0;j<SCIPgetNCuts(scip);++j) if(SCIPgetCuts(scip)[j]==row) found=true;
            if(!found || !storedRowIsValid(scip,row,coeffs,group[0].s)) {
               SCIPerrorMessage("sharedservice: stored row changed during insertion\n");
               SCIP_CALL( SCIPreleaseRow(scip,&row) );
               return SCIP_INVALIDDATA;
            }
            d->seen.insert(coeffs);++d->rows;*result=infeasible?SCIP_CUTOFF:SCIP_SEPARATED;
         }
         SCIP_CALL( SCIPreleaseRow(scip,&row) );return SCIP_OKAY;
      };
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
   } catch(const Budget&) {d->groups.clear();d->rounds=16;}
   d->seconds+=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
   return SCIP_OKAY;
}

SCIP_RETCODE SCIPincludeSepaSharedservice(SCIP* scip) {
   SCIP_SEPA* sepa=nullptr;auto data=new SCIP_SepaData;
   SCIP_CALL( SCIPincludeSepaBasic(scip,&sepa,"sharedservice","exclusive shared-service perspective cuts",100000,0,1.0,FALSE,FALSE,execSharedservice,nullptr,data) );
   SCIP_CALL( SCIPsetSepaInit(scip,sepa,initSharedservice) );
   SCIP_CALL( SCIPsetSepaExit(scip,sepa,exitSharedservice) );
   SCIP_CALL( SCIPsetSepaFree(scip,sepa,freeSharedservice) );
   SCIP_CALL( SCIPsetSepaCopy(scip,sepa,copySharedservice) );
   SCIP_CALL( SCIPaddBoolParam(scip,"separating/sharedservice/enabled","enable exclusive shared-service perspective cuts",&data->enabled,FALSE,FALSE,nullptr,nullptr) );
   return SCIP_OKAY;
}
