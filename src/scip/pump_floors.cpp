/* Certified affinity-law pump prices and fixed station-friction tangents.
 * Exact arithmetic is header-only Boost: scip::Rational is a stub in GMP-off builds.
 * See minlp-bench/report/topics/pump-floors/method.tex for the numerical contract.
 */
#include "scip/pump_floors.h"
#include "scip/scip.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_var.h"
#include "scip/expr_value.h"
#include "scip/expr_sum.h"
#include "scip/expr_product.h"
#include "scip/expr_pow.h"
#include "scip/pub_expr.h"
#include "scip/pub_misc.h"
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <deque>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#if defined(__GLIBC__)
#include <gnu/libc-version.h>
#endif

namespace {
using Q = boost::multiprecision::cpp_rational;
using Z = boost::multiprecision::cpp_int;
using Mon = std::vector<int>;
using Poly = std::map<Mon,Q>;
using Coeff = std::map<int,Q>;
struct Refusal : std::runtime_error { using std::runtime_error::runtime_error; };
struct Exhausted : std::runtime_error { using std::runtime_error::runtime_error; };
Q absq(const Q& x) { return x<0 ? -x : x; }
Q maxq(const Q& a,const Q& b) { return a>b?a:b; }
Q minq(const Q& a,const Q& b) { return a<b?a:b; }
Q rational(double x) {
   if(!std::isfinite(x)) throw Refusal("nonfinite exact input");
   int e; double f=std::frexp(x,&e);
   Q q(static_cast<int64_t>(std::ldexp(f,53))); e-=53;
   return e>=0 ? Q(q*(Z(1)<<e)) : Q(q/(Z(1)<<-e));
}
Q power(Q a,int n) { Q out=1; for(int i=0;i<n;++i) out*=a; return out; }
struct Budget {
   long work=0; double deadline;
   void pay(long n=1) {
      work+=n;
      if(work>1000000 || now()>deadline) throw Exhausted("work/deadline");
   }
   static double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
   void check(const Q& q) {
      Z a=numerator(q); if(a<0)a=-a; Z b=denominator(q);
      if((a!=0 && boost::multiprecision::msb(a)>4095) || boost::multiprecision::msb(b)>4095)
         throw Exhausted("exact bit size");
   }
};
struct Box {
   bool finite=false; Q lo=0,hi=0;
   Box()=default;
   Box(Q l,Q h):finite(true),lo(l),hi(h){}
   Q mag() const { if(!finite)throw Refusal("unbounded premise"); return maxq(absq(lo),absq(hi)); }
};
Poly add(Poly p,const Poly& r,Q scale=1) {
   for(const auto& t:r) { p[t.first]+=scale*t.second; if(p[t.first]==0)p.erase(t.first); }
   if(p.size()>64)throw Refusal("term count"); return p;
}
Poly mul(const Poly& p,const Poly& r) {
   Poly out;
   for(const auto& a:p)for(const auto& b:r) {
      Mon m=a.first;m.insert(m.end(),b.first.begin(),b.first.end());std::sort(m.begin(),m.end());
      if(m.size()>4)throw Refusal("degree");out[m]+=a.second*b.second;
   }
   if(out.size()>64)throw Refusal("term count");return out;
}
Q magnitude(const Poly& p,const std::vector<Box>& box) {
   Q out=0;for(const auto& t:p) {Q v=absq(t.second);for(int j:t.first)v*=box[j].mag();out+=v;}return out;
}
struct Node {
   enum Kind { VAR, VALUE, SUM, PRODUCT, POWER } kind;
   int var=-1; int exponent=0;Q constant=0;
   std::vector<std::pair<int,Q>> children;
};
struct Row {
   Poly p; Q side; bool eq=false,linear=false; std::vector<Node> nodes;
   Q band=0; bool hasband=false;
};
struct Definition { Poly p; int row; Q coefficient; };
struct State { SCIP_Bool enabled=FALSE; std::vector<SCIP_CONS*> rows; };
struct Model {
   SCIP* scip;Budget budget;Q eps,delta;std::vector<SCIP_VAR*> vars;
   std::map<SCIP_VAR*,int> index;std::vector<Box> box,original;
   std::vector<Row> rows;std::map<int,Definition> defs;std::set<int> binary;
   std::vector<std::vector<int>> bycol;
   int visits=0;
   Model(SCIP* s):scip(s),eps(0),delta(0) {}
   Poly parse(SCIP_EXPR* expr,std::vector<Node>& nodes,int depth=0) {
      budget.pay();if(++visits>100000 || depth>64)throw Refusal("expression visits/depth");
      Poly p;Node node;
      if(SCIPisExprVar(scip,expr)) {node.kind=Node::VAR;node.var=index.at(SCIPgetVarExprVar(expr));p[{node.var}]=1;}
      else if(SCIPisExprValue(scip,expr)) {node.kind=Node::VALUE;node.constant=rational(SCIPgetValueExprValue(expr));p[{}]=node.constant;}
      else if(SCIPisExprSum(scip,expr)) {
         node.kind=Node::SUM;node.constant=rational(SCIPgetConstantExprSum(expr));p[{}]=node.constant;
         for(int i=0;i<SCIPexprGetNChildren(expr);++i) {
            Poly child=parse(SCIPexprGetChildren(expr)[i],nodes,depth+1);Q coef=rational(SCIPgetCoefsExprSum(expr)[i]);
            node.children.push_back({nodes.size()-1,coef});p=add(p,child,coef);
         }
      } else if(SCIPisExprProduct(scip,expr)) {
         node.kind=Node::PRODUCT;node.constant=rational(SCIPgetCoefExprProduct(expr));p[{}]=node.constant;
         for(int i=0;i<SCIPexprGetNChildren(expr);++i) {
            Poly child=parse(SCIPexprGetChildren(expr)[i],nodes,depth+1);
            node.children.push_back({nodes.size()-1,1});p=mul(p,child);
         }
      } else if(SCIPisExprPower(scip,expr)) {
         double e=SCIPgetExponentExprPow(expr);if(e<0 || e>3 || e!=std::floor(e))throw Refusal("power");
         node.kind=Node::POWER;node.exponent=(int)e;
         Poly child=parse(SCIPexprGetChildren(expr)[0],nodes,depth+1);node.children.push_back({nodes.size()-1,1});p[{}]=1;
         for(int i=0;i<e;++i)p=mul(p,child);
      } else throw Refusal("operator");
      budget.pay(p.size());for(const auto& t:p)budget.check(t.second);nodes.push_back(node);return p;
   }
   /* Absolute exact residual band alpha+theta*|unknown|. The latter permits
    * deriving finite accepted bounds for a free lift, without a guessed box.
    * glibc 2.39 dbl-64/e_pow.c gives 0.54 ULP for pow; 256u per stored node
    * also covers scalar arithmetic, side subtraction and comparison here.
    */
   std::pair<Q,Q> band(const Row& row,int unknown=-1) {
      // Unsimplified source graph, including ordered sums: cancelled exact
      // polynomials cannot bound floating evaluation error after amplification.
      using Aff=std::array<Q,2>;using Value=std::pair<Aff,Aff>;
      auto plus=[](const Aff& a,const Aff& b)->Aff{return {{a[0]+b[0],a[1]+b[1]}};};
      auto scale=[](const Aff& a,Q c)->Aff{return {{a[0]*c,a[1]*c}};};
      auto times=[](const Aff& a,const Aff& b)->Aff {
         if(a[1]*b[1]!=0)throw Refusal("self dependence");
         return {{a[0]*b[0],a[0]*b[1]+a[1]*b[0]}};
      };
      const Aff zero{{0,0}},one{{1,0}};const Q u=Q(1)/(Z(1)<<53),eta=Q(1)/(Z(1)<<1074);
      auto product=[&](const Value& a,const Value& b)->Value {
         Aff error=plus(plus(times(a.first,b.second),times(b.first,a.second)),times(a.second,b.second));
         error=plus(error,plus(scale(times(plus(a.first,a.second),plus(b.first,b.second)),u),Aff{{eta,0}}));
         return {times(a.first,b.first),error};
      };
      std::vector<Value> values;
      for(const auto& node:row.nodes) {
         budget.pay(4);Value value;
         if(node.kind==Node::VAR)value={node.var==unknown?Aff{{0,1}}:Aff{{box[node.var].mag(),0}},zero};
         else if(node.kind==Node::VALUE)value={Aff{{absq(node.constant),0}},zero};
         else if(node.kind==Node::SUM) {
            value={Aff{{absq(node.constant),0}},zero};
            for(const auto& item:node.children) {
               Value child=product(Value{Aff{{absq(item.second),0}},zero},values[item.first]);
               Aff err=plus(value.second,child.second);
               err=plus(err,plus(scale(plus(plus(value.first,child.first),err),u),Aff{{eta,0}}));
               value={plus(value.first,child.first),err};
            }
         } else if(node.kind==Node::PRODUCT) {
            value={Aff{{absq(node.constant),0}},zero};
            for(const auto& item:node.children)value=product(value,values[item.first]);
         } else {
            value={one,zero};for(int i=0;i<node.exponent;++i)value=product(value,values[node.children[0].first]);
            value.second=plus(value.second,plus(scale(value.first,2*u),Aff{{2*eta,0}}));
         }
         for(auto* pair:{&value.first,&value.second})for(auto& q:*pair) {
            double f=q.convert_to<double>();if(!std::isfinite(f))throw Refusal("evaluation overflow");
            if(rational(f)<q)f=std::nextafter(f,INFINITY);q=rational(f);budget.check(q);
         }
         values.push_back(value);
      }
      Aff error=values.back().second;
      error[0]+=row.linear ? eps*maxq(1,absq(row.side))/(1-eps) : eps;
      budget.check(error[0]);budget.check(error[1]);return {error[0],error[1]};
   }

   Q residual(int r) {if(!rows[r].hasband) {rows[r].band=band(rows[r]).first;rows[r].hasband=true;}return rows[r].band;}
   void capture() {
      eps=rational(SCIPfeastol(scip))+Q(8)/(Z(1)<<53);delta=eps/(1-eps);
      if(eps<=0 || eps>=Q(1)/100)throw Refusal("tolerance");
      SCIP_VAR** vv=SCIPgetOrigVars(scip);int n=SCIPgetNOrigVars(scip);
      if(n>100000)throw Refusal("capture size");
      for(int i=0;i<n;++i) {
         vars.push_back(vv[i]);index[vv[i]]=i;
         double l=SCIPvarGetLbOriginal(vv[i]),h=SCIPvarGetUbOriginal(vv[i]);
         if(SCIPvarGetType(vv[i])==SCIP_VARTYPE_BINARY)binary.insert(i);
         if(SCIPisInfinity(scip,-l) || SCIPisInfinity(scip,h)) {box.emplace_back();original.emplace_back();}
         else {
            Q L=rational(l),H=rational(h);original.emplace_back(L,H);
            box.emplace_back(L-eps*maxq(1,absq(L))/(1-eps),H+eps*maxq(1,absq(H))/(1-eps));
         }
      }
      int nr=SCIPgetNOrigConss(scip);SCIP_CONS** conss=SCIPgetOrigConss(scip);
      if(nr>100000)throw Refusal("row capture");
      for(int j=0;j<nr;++j) {
         SCIP_CONS* cons=conss[j];if(!SCIPconsIsChecked(cons))continue;
         std::string type=SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
         Row row;double lhs,rhs;
         try {
            if(type=="linear") {
               row.linear=true;lhs=SCIPgetLhsLinear(scip,cons);rhs=SCIPgetRhsLinear(scip,cons);
               SCIP_VAR** v=SCIPgetVarsLinear(scip,cons);double* a=SCIPgetValsLinear(scip,cons);
               if(SCIPgetNVarsLinear(scip,cons)>64)throw Refusal("term count");
               Node sum;sum.kind=Node::SUM;
               for(int i=0;i<SCIPgetNVarsLinear(scip,cons);++i) {
                  int k=index.at(v[i]);if(row.p.count({k}))throw Refusal("repeated column");
                  row.p[{k}]=rational(a[i]);Node var;var.kind=Node::VAR;var.var=k;row.nodes.push_back(var);
                  sum.children.push_back({row.nodes.size()-1,rational(a[i])});
               }
               row.nodes.push_back(sum);
            } else if(type=="nonlinear") {
               lhs=SCIPgetLhsNonlinear(cons);rhs=SCIPgetRhsNonlinear(cons);
               row.p=parse(SCIPgetExprNonlinear(cons),row.nodes);
            } else continue;
         } catch(const Refusal&) {continue;}
         bool lfinite=!SCIPisInfinity(scip,-lhs),rfinite=!SCIPisInfinity(scip,rhs);
         row.eq=lfinite&&rfinite&&lhs==rhs;
         Q constant=row.p.count({})?row.p.at({}):Q(0);row.p.erase(Mon{});
         if(rfinite) {row.side=rational(rhs)-constant;rows.push_back(row);}
         if(lfinite && !row.eq) {
            for(auto& t:row.p)t.second=-t.second;row.side=constant-rational(lhs);rows.push_back(row);
         }
      }
      for(int j=0;j<(int)rows.size();++j) {
         const Row& r=rows[j];if(!r.eq || r.side!=0 || r.p.size()!=2)continue;
         int output=-1;Mon mon;Q a,b;
         for(const auto& t:r.p) {if(t.first.size()==1){output=t.first[0];a=t.second;}else if(t.first.size()>1){mon=t.first;b=t.second;}}
         if(output>=0 && !mon.empty() && std::find(mon.begin(),mon.end(),output)==mon.end())
            defs[output]={Poly{{mon,-b/a}},j,absq(a)};
      }
      for(int pass=0;pass<8;++pass)for(int j=0;j<(int)rows.size();++j) {
         const Row& r=rows[j];if(!r.eq || r.side!=0 || r.p.size()!=2)continue;
         auto a=r.p.begin(),b=std::next(a);if(a->first.size()!=1 || b->first.size()!=1)continue;
         int u=a->first[0],v=b->first[0];
         if(defs.count(u) && !defs.count(v))defs[v]={Poly{{Mon{u},-a->second/b->second}},j,absq(b->second)};
         else if(defs.count(v) && !defs.count(u))defs[u]={Poly{{Mon{v},-b->second/a->second}},j,absq(a->second)};
      }
      for(int pass=0;pass<9;++pass)for(const auto& d:defs)if(!box[d.first].finite) {
         try {
            Q B=magnitude(d.second.p,box);auto bt=band(rows[d.second.row],d.first);Q a=d.second.coefficient;
            if(bt.second>=a)continue;Q bound=(a*B+bt.first)/(a-bt.second);budget.check(bound);box[d.first]=Box(-bound,bound);
         } catch(const Refusal&) {}
      }
      bycol.resize(n);
      for(int j=0;j<(int)rows.size();++j) {
         bool linear=true;for(const auto& t:rows[j].p)if(t.first.size()!=1)linear=false;
         if(linear)for(const auto& t:rows[j].p)bycol[t.first[0]].push_back(j);
      }
   }
   std::pair<Poly,Q> expand(const Poly& p,int gate=-1,int depth=0,std::set<int> trail={}) {
      if(depth>8)throw Refusal("composition depth");Poly out;Q error=0;
      for(const auto& t:p) {
         Poly product{{Mon{},Q(1)}};Q err=0;
         for(int v:t.first) {
            budget.pay();Poly ideal;Q e=0;
            if(v==gate){ideal[{}]=1;e=delta;}
            else if(defs.count(v)) {
               if(trail.count(v))throw Refusal("definition cycle");auto next=trail;next.insert(v);
               auto part=expand(defs.at(v).p,gate,depth+1,next);ideal=part.first;
               e=part.second+residual(defs.at(v).row)/defs.at(v).coefficient;
            } else ideal[{v}]=1;
            Q B=magnitude(product,box),C=magnitude(ideal,box);err=B*e+C*err+err*e;product=mul(product,ideal);
         }
         out=add(out,product,t.second);error+=absq(t.second)*err;
      }
      budget.check(error);return {out,error};
   }
   std::vector<Box> bounds(bool accepted) {
      auto b=accepted?box:original;
      for(int pass=0;pass<3;++pass)for(int j=0;j<(int)rows.size();++j) {
         const Row& row=rows[j];bool lin=true;for(const auto& t:row.p)if(t.first.size()!=1)lin=false;if(!lin)continue;
         Q band=0;try {if(accepted)band=residual(j);}catch(const Refusal&){continue;}
         for(int sign:row.eq?std::vector<int>{1,-1}:std::vector<int>{1})for(const auto& t:row.p) {
            budget.pay(row.p.size());int v=t.first[0];if(!b[v].finite)continue;Q rem=0;bool ok=true;
            for(const auto& u:row.p)if(u.first!=t.first) {
               int k=u.first[0];if(!b[k].finite){ok=false;break;}Q a=sign*u.second;rem+=a*(a>0?b[k].lo:b[k].hi);
            }
            if(ok) {Q a=sign*t.second,val=(sign*row.side+band-rem)/a;budget.check(val);
               if(a>0)b[v].hi=minq(b[v].hi,val);else b[v].lo=maxq(b[v].lo,val);}
         }
      }
      return b;
   }
};
Q evaluate(const std::array<Q,4>& p,Q x) {Q v=0;for(int j=3;j>=0;--j)v=v*x+p[j];return v;}
Q lower(const std::array<Q,4>& p,Q l,Q h) {
   Q m=(l+h)/2,r=(h-l)/2;
   std::array<Q,4> c{{evaluate(p,m),p[1]+2*p[2]*m+3*p[3]*m*m,p[2]+3*p[3]*m,p[3]}};
   return c[0]-absq(c[1])*r+minq(0,c[2])*r*r-absq(c[3])*r*r*r;
}
bool certify(const std::array<Q,4>& a,const std::array<Q,3>& b,Q c,Q d,Q ql,Q qu,Q wl,Q wu,Q k,Budget& budget) {
   if(ql<0 || ql>qu || wl<=0 || wl>wu || d<=0 || k<=0)return false;
   if(qu==0)return true;
   std::array<Q,4> f{{a[0],a[1]-k*c*b[0],a[2]-k*c*b[1],a[3]-k*c*b[2]}};
   Q lo=ql/wu,hi=qu/wl,split=qu/wu;std::set<Q> points{lo,split,hi};
   struct Part {Q l,h;std::array<Q,4> negphi;};std::vector<Part> todo;
   auto append=[&](Q l,Q h) { std::array<Q,4> p=h<=split ? std::array<Q,4>{{d-wu*wu*b[0],-wu*wu*b[1],-wu*wu*b[2],0}}
      :std::array<Q,4>{{-qu*qu*b[0],-qu*qu*b[1],d-qu*qu*b[2],0}};todo.push_back({l,h,p});};
   if(lo==hi)append(lo,hi);else for(auto it=points.begin();std::next(it)!=points.end();++it)append(*it,*std::next(it));
   int work=0;
   while(!todo.empty()) {
      auto p=todo.back();todo.pop_back();budget.pay(64);
      if(lower(p.negphi,p.l,p.h)>0 || lower(f,p.l,p.h)>=0)continue;
      if(p.l==p.h || ++work>=4096)return false;
      Q mid=(p.l+p.h)/2;budget.check(mid);todo.push_back({p.l,mid,p.negphi});todo.push_back({mid,p.h,p.negphi});
   }
   return true;
}
struct Pump {int P,q,w,y,D;Q k,d,qu,qp,off,beta,ep,c,eh,el,A;};
struct Output {Coeff co;Q side;};
struct Head {int H;std::set<int> pair;std::array<Q,3> b;Q error;};
std::vector<Output> derive(Model& m,int& npumps,int& nstations) {
   std::vector<Output> out;std::vector<Pump> pumps;std::vector<Head> heads;
   for(const auto& d:m.defs) {
      try {auto p=m.expand(d.second.p);if(p.first.size()!=1)continue;const auto& t=*p.first.begin();
         if(t.first.size()==2 && t.first[0]==t.first[1] && t.second>0) {
            Q e=p.second+m.residual(d.second.row)/d.second.coefficient;int v=d.first;
            if(m.box[v].finite)m.box[v].lo=maxq(m.box[v].lo,-e);
            if(m.original[v].finite)m.original[v].lo=maxq(m.original[v].lo,0);
         }
      }catch(const Refusal&){}
   }
   auto exact=m.bounds(false),accepted=m.bounds(true);
   for(int j=0;j<(int)m.rows.size();++j) {
      const Row& r=m.rows[j];if(!r.eq || r.side!=0)continue;
      try {
         auto p=m.expand(r.p);int H=-1;Q scale;std::set<int> pair;bool ok=true;
         for(const auto& t:p.first) {
            if(t.first.size()==1){if(H>=0)ok=false;H=t.first[0];scale=t.second;}
            else if(t.first.size()==2)pair.insert(t.first.begin(),t.first.end());else ok=false;
         }
         if(!ok || H<0 || pair.size()!=2)continue;
         Head head;head.H=H;head.pair=pair;head.error=(p.second+m.residual(j))/absq(scale);
         // The array is filled once q/w orientation is known below; keep both
         // coefficients indexed by the smaller pair member for now.
         int q=*pair.begin();head.b={{0,0,0}};
         for(const auto& t:p.first)if(t.first.size()==2)head.b[std::count(t.first.begin(),t.first.end(),q)]-=t.second/scale;
         heads.push_back(head);
      }catch(const Refusal&){}
   }
   std::map<std::vector<Q>,Q> cache;
   for(int rowidx=0;rowidx<(int)m.rows.size();++rowidx) {
      const Row& row=m.rows[rowidx];if(row.eq || row.side!=0)continue;
      int P=-1;Q c;bool lin=true;
      for(const auto& t:row.p) {if(t.first.size()!=1){lin=false;break;}
         int v=t.first[0];if(SCIPvarGetObj(m.vars[v])>0 && t.second<0){if(P>=0){lin=false;break;}P=v;c=-t.second;}}
      if(!lin || P<0)continue;
      Poly remaining=row.p;remaining.erase({P});Poly expanded;
      try {expanded=m.expand(remaining).first;}catch(const Refusal&){continue;}
      std::set<int> gates,pair;bool valid=true;
      for(const auto& t:expanded)for(int v:t.first)if(m.binary.count(v))gates.insert(v);else pair.insert(v);
      if(gates.size()!=1 || pair.size()!=2)continue;int y=*gates.begin();
      for(const auto& t:expanded) {int n=std::count(t.first.begin(),t.first.end(),y);if(n>1 || t.first.size()-n!=3)valid=false;}
      if(!valid)continue;
      for(int q:pair) {
         int w=*pair.begin()==q?*std::next(pair.begin()):*pair.begin();
         int lr=-1,ur=-1;Q ql=0,qu=0,la=0,ua=0;
         for(int j:m.bycol[q]) {
            m.budget.pay(m.rows[j].p.size());const Row& r=m.rows[j];
            if(r.side!=0 || r.p.size()!=2 || !r.p.count({y}) || r.eq)continue;
            Q a=r.p.at({q}),b=r.p.at({y});if(a*b>=0)continue;
            if(a<0 && (lr<0 || -b/a>ql)){lr=j;ql=-b/a;la=-a;}
            if(a>0 && (ur<0 || -b/a<qu)){ur=j;qu=-b/a;ua=a;}
         }
         if(lr<0 || ur<0 || ql<0 || qu<=0 || !m.original[w].finite || m.original[w].lo<=0)continue;
         std::vector<Head> hm;for(const auto& h:heads)if(h.pair==pair)hm.push_back(h);if(hm.size()!=1)continue;
         Head h=hm[0];if(q!=*pair.begin())std::reverse(h.b.begin(),h.b.end());
         int D=-1,linkidx=-1;Q linkscale=0,M=0;
         for(int j:m.bycol[h.H]) {
            m.budget.pay(m.rows[j].p.size());const Row& r=m.rows[j];
            if(r.p.size()!=3 || !r.p.count({y}) || r.p.at({h.H})>=0 || r.p.at({y})<=0 || r.side!=r.p.at({y}))continue;
            for(const auto& t:r.p)if(t.first[0]!=y && t.first[0]!=h.H && t.second==-r.p.at({h.H})) {
               if(D>=0){D=-1;break;}D=t.first[0];linkidx=j;linkscale=t.second;M=r.p.at({y})/linkscale;
            }
         }
         if(D<0 || !exact[D].finite || !accepted[D].finite || exact[D].lo<=0)continue;
         try {
            auto p=m.expand(remaining,y);std::array<Q,4> a{{0,0,0,0}};
            for(const auto& t:p.first)a[std::count(t.first.begin(),t.first.end(),q)]+=t.second;
            Q d=exact[D].lo,eh=h.error,ep=p.second+m.residual(rowidx),el=m.residual(linkidx)/linkscale+M*m.delta;
            Q E=eh+el+maxq(0,d-accepted[D].lo),lowq=maxq(0,ql*(1-m.delta)-m.residual(lr)/la);
            Q highq=minq(m.box[q].hi,qu*(1+m.delta)+m.residual(ur)/ua),wl=m.box[w].lo,wu=m.box[w].hi;
            if(d<=E || highq<=0 || wl<=0)continue;
            std::vector<Q> key(a.begin(),a.end());key.insert(key.end(),h.b.begin(),h.b.end());
            for(Q x:std::vector<Q>{c,d-E,lowq,highq,wl,wu})key.push_back(x);
            Q k;
            if(cache.count(key))k=cache.at(key);
            else {
               double proposal=INFINITY;
               // A bounded grid proposes a constant only; exact subdivision
               // independently checks disconnected reachable pieces and boundaries.
               for(int j=0;j<=256;++j) {
                  double ratio=(lowq/wu).convert_to<double>()+j*((highq/wl-lowq/wu).convert_to<double>())/256;
                  if(ratio<=0)continue;Q s=rational(ratio),hv=h.b[0]+h.b[1]*s+h.b[2]*s*s;
                  Q speed=minq(wu,highq/s);if(hv<=0 || speed*speed*hv<d-E)continue;
                  proposal=std::min(proposal,(evaluate(a,s)/(c*s*hv)).convert_to<double>());
               }
               if(!std::isfinite(proposal) || proposal<=0)continue;
               k=rational(std::floor(proposal*(1-1e-4)*std::ldexp(1.,36)))/Q(Z(1)<<36);
               bool ok=false;for(int attempt=0;attempt<3;++attempt) {
                  if(certify(a,h.b,c,d-E,lowq,highq,wl,wu,k,m.budget)){ok=true;break;}k/=2;
               }
               if(!ok)continue;cache[key]=k;
            }
            Q beta=maxq(0,-m.box[P].lo),off=maxq(0,qu*m.delta+m.residual(ur)/ua);
            Q A=maxq(beta,maxq(k*highq*E+ep/c,k*d*off+beta));
            if(A>k*d*qu/100)continue;
            pumps.push_back({P,q,w,y,D,k,d,qu,highq,off,beta,ep,c,eh,el,A});
         }catch(const Refusal&){}
         break;
      }
   }
   for(const auto& p:pumps)out.push_back({Coeff{{p.P,1},{p.q,-p.k*p.d}},-p.A});
   npumps=pumps.size();
   std::vector<int> parent(m.vars.size());for(int j=0;j<(int)parent.size();++j)parent[j]=j;
   auto root=[&](int v){while(parent[v]!=v)v=parent[v];return v;};
   for(const auto& r:m.rows)if(r.eq && r.side==0 && r.p.size()==2) {
      auto a=r.p.begin(),b=std::next(a);
      if(a->first.size()==1 && b->first.size()==1 && absq(a->second)==1 && a->second==-b->second)
         parent[root(a->first[0])]=root(b->first[0]);
   }
   struct Loss {int L,X;Q r,e;};std::map<int,std::vector<Loss>> losses;
   for(const auto& d:m.defs)try {
      auto p=m.expand(d.second.p);if(p.first.size()!=1)continue;const auto& t=*p.first.begin();
      if(t.first.size()==2 && t.first[0]==t.first[1] && t.second>0)
         losses[root(t.first[0])].push_back({d.first,t.first[0],t.second,p.second+m.residual(d.second.row)/d.second.coefficient});
   }catch(const Refusal&){}
   std::map<int,std::vector<Pump>> groups;for(const auto& p:pumps)groups[p.D].push_back(p);
   for(const auto& entry:groups) {
      int D=entry.first;const auto& group=entry.second;std::set<int> qs;for(const auto& p:group)qs.insert(p.q);
      struct Witness {Loss loss;Q RX,TL,Es;};std::vector<Witness> witnesses;
      for(int j=0;j<(int)m.rows.size();++j) {
         const Row& total=m.rows[j];m.budget.pay(total.p.size());
         if(!total.eq || total.side!=0 || total.p.size()!=qs.size()+1)continue;
         int V=-1;bool ok=true;for(const auto& t:total.p) {
            if(t.first.size()!=1){ok=false;break;}if(!qs.count(t.first[0])){if(V>=0)ok=false;V=t.first[0];}
         }
         if(!ok || V<0)continue;
         for(int q:qs)if(!total.p.count({q}) || total.p.at({q})!=-total.p.at({V}))ok=false;
         if(!ok)continue;
         for(const auto& loss:losses[root(V)]) {
            Q RX=-1;std::deque<std::pair<int,Q>> aliases{{V,Q(0)}};std::set<int> seen;
            while(!aliases.empty()) {
               auto item=aliases.front();aliases.pop_front();int v=item.first;
               if(v==loss.X){RX=item.second+m.residual(j)/absq(total.p.at({V}));break;}
               if(!seen.insert(v).second)continue;
               for(int k:m.bycol[v]) {
                  const Row& r=m.rows[k];if(!r.eq || r.side!=0 || r.p.size()!=2)continue;
                  auto a=r.p.begin(),b=std::next(a);if(absq(a->second)!=1 || a->second!=-b->second)continue;
                  int u=a->first[0]==v?b->first[0]:a->first[0];aliases.push_back({u,item.second+m.residual(k)});
               }
            }
            if(RX<0)continue;
            struct Path {Coeff co;Q z,e;int depth;};std::deque<Path> todo{{Coeff{{D,1},{loss.L,-1}},Q(0),Q(0),0}};
            std::set<std::pair<Coeff,Q>> visited;bool found=false;Q best=0,Es=0;
            while(!todo.empty()) {
               Path p=todo.front();todo.pop_front();m.budget.pay(p.co.size());
               if(!visited.insert({p.co,p.z}).second)continue;
               if(!p.co.count(D) && !p.co.count(loss.L)) {
                  Q nom=p.z,acc=p.z-p.e;bool finite=true;
                  for(const auto& t:p.co) {
                     if(!exact[t.first].finite || !accepted[t.first].finite){finite=false;break;}
                     nom+=t.second*(t.second>0?exact[t.first].lo:exact[t.first].hi);
                     acc+=t.second*(t.second>0?accepted[t.first].lo:accepted[t.first].hi);
                  }
                  if(finite && nom>0 && (!found || nom>best)){best=nom;Es=maxq(0,nom-acc)+loss.e;found=true;}
               }
               if(p.depth>=3)continue;
               for(const auto& t:p.co)for(int k:m.bycol[t.first]) {
                  const Row& r=m.rows[k];if(!r.eq)continue;
                  Q scale=t.second/r.p.at({t.first});Coeff co=p.co;
                  for(const auto& u:r.p){co[u.first[0]]-=scale*u.second;if(co[u.first[0]]==0)co.erase(u.first[0]);}
                  if(co.size()<=4)todo.push_back({co,p.z+scale*r.side,p.e+absq(scale)*m.residual(k),p.depth+1});
               }
            }
            if(found)witnesses.push_back({loss,RX,best,Es});
         }
      }
      if(witnesses.empty())continue;
      auto wit=*std::max_element(witnesses.begin(),witnesses.end(),[](const Witness& a,const Witness& b){return a.loss.r<b.loss.r;});
      Q r=wit.loss.r,TL=wit.TL,nu=0,U=0,U0=0,Bs=0;
      Q BD=m.box[D].mag(),BX=m.box[wit.loss.X].mag();
      for(const auto& p:group) {
         Q ni=maxq(0,-m.box[p.q].lo);nu+=ni;U+=p.qp;U0+=p.qu;
         Bs+=maxq(p.qp*(p.eh+p.el)+p.ep/(p.c*p.k),p.beta/p.k+BD*maxq(ni,p.off));
      }
      Q BQ=maxq(nu,U),C=maxq(U*(wit.Es+r*wit.RX*(BX+BQ)),nu*(BD+absq(TL)+r*nu*nu));
      Q A=Bs+C+r*nu*nu*nu;if(A>(TL*U0+r*U0*U0*U0)/100)continue;
      for(int j=0;j<9;++j) {
         Q t=j*U0/8;Coeff co;
         for(const auto& p:group){co[p.P]+=1/p.k;co[p.q]-=TL+3*r*t*t;}
         out.push_back({co,-2*r*t*t*t-A});
      }
      ++nstations;
   }
   return out;
}
State* state(SCIP* scip) {
   SCIP_PARAM* p=SCIPgetParam(scip,"constraints/nonlinear/pumpfloors");
   return p?reinterpret_cast<State*>(SCIPparamGetData(p)):nullptr;
}
SCIP_RETCODE clear(SCIP* scip,State* s) {
   for(auto& cons:s->rows) {
      SCIP_CONS** original=SCIPgetOrigConss(scip);int n=SCIPgetNOrigConss(scip);
      if(std::find(original,original+n,cons)!=original+n)SCIP_CALL( SCIPdelCons(scip,cons) );
      SCIP_CALL( SCIPreleaseCons(scip,&cons) );
   }
   s->rows.clear();return SCIP_OKAY;
}
SCIP_RETCODE publish(SCIP* scip,State* s,Model& m,const Output& output,int number) {
   Q max=0;for(const auto& t:output.co)max=maxq(max,absq(t.second));int exponent;
   std::frexp(max.convert_to<double>(),&exponent);Q scale=exponent>=0?Q(Z(1)<<exponent):Q(1)/Q(Z(1)<<-exponent);
   std::vector<SCIP_VAR*> vars;std::vector<double> vals;Coeff target;
   for(const auto& t:output.co) {vars.push_back(m.vars[t.first]);Q a=t.second/scale;double v=a.convert_to<double>();
      if(!std::isfinite(v) || (a!=0 && v==0))return SCIP_OKAY;vals.push_back(v);target[t.first]=a;}
   Q side=output.side/scale,error=0;
   for(const auto& t:target)error+=absq(rational(vals[std::distance(target.begin(),target.find(t.first))])-t.second)*m.box[t.first].mag();
   double lhs=(side-error).convert_to<double>();if(rational(lhs)>side-error)lhs=std::nextafter(lhs,-INFINITY);
   SCIP_CONS* cons=nullptr;std::string name="pumpfloors_"+std::to_string(number);
   SCIP_CALL( SCIPcreateConsLinear(scip,&cons,name.c_str(),vars.size(),vars.data(),vals.data(),lhs,SCIPinfinity(scip),
      TRUE,TRUE,FALSE,FALSE,TRUE,FALSE,FALSE,FALSE,FALSE,FALSE) );
   /* Certify precisely what createConsLinear stored. Refuse any support change,
    * duplicate, underflow, or inward side/coefficients without a covered bound.
    */
   bool good=SCIPgetNVarsLinear(scip,cons)==(int)vars.size();Coeff actual;
   for(int j=0;j<SCIPgetNVarsLinear(scip,cons);++j) {
      int v=m.index.at(SCIPgetVarsLinear(scip,cons)[j]);
      if(actual.count(v))good=false;actual[v]+=rational(SCIPgetValsLinear(scip,cons)[j]);
   }
   Q charge=0;for(const auto& t:target)charge+=absq(actual[t.first]-t.second)*m.box[t.first].mag();
   for(const auto& t:actual)if(!target.count(t.first))good=false;
   if(rational(SCIPgetLhsLinear(scip,cons))>side-charge)good=false;
   if(good) {
      SCIP_CALL( SCIPaddCons(scip,cons) );s->rows.push_back(cons); // retain owning reference
   } else SCIP_CALL( SCIPreleaseCons(scip,&cons) );
   return SCIP_OKAY;
}
} // namespace

extern "C" SCIP_RETCODE SCIPincludePumpFloors(SCIP* scip, void** data) {
   State* s=new State;
   SCIP_RETCODE code=SCIPaddBoolParam(scip,"constraints/nonlinear/pumpfloors",
      "add certified pump flow prices and fixed station-friction tangents",&s->enabled,FALSE,FALSE,nullptr,reinterpret_cast<SCIP_PARAMDATA*>(s));
   if(code!=SCIP_OKAY)delete s;else *data=s;return code;
}
extern "C" SCIP_RETCODE SCIPfreePumpFloors(SCIP* scip, void** data) {
   State* s=static_cast<State*>(*data);if(!s)return SCIP_OKAY;
   for(auto& cons:s->rows)SCIP_CALL( SCIPreleaseCons(scip,&cons) );delete s;*data=nullptr;return SCIP_OKAY;
}
extern "C" SCIP_RETCODE SCIPapplyPumpFloors(SCIP* scip) {
   State* s=state(scip);if(!s)return SCIP_OKAY;
   if(!s->enabled && s->rows.empty())return SCIP_OKAY;
   SCIP_CALL( clear(scip,s) );if(!s->enabled)return SCIP_OKAY;
   double start=Budget::now();int pumps=0,stations=0;const char* refusal="none";
   try {
      SCIP_Bool relative=FALSE;SCIP_CALL( SCIPgetBoolParam(scip,"constraints/linear/checkrelmaxabs",&relative) );
      if(relative || SCIPisExact(scip) || SCIPgetSubscipDepth(scip)>0)throw Refusal("unsupported acceptance mode");
#if defined(__GLIBC__) && defined(__x86_64__)
      if(std::strcmp(gnu_get_libc_version(),"2.39")!=0)throw Refusal("unverified native power evaluation");
#else
      throw Refusal("unverified native power evaluation");
#endif
      Model m(scip);
      SCIP_Real limit;SCIP_CALL( SCIPgetRealParam(scip,"limits/time",&limit) );
      m.budget.deadline=start+std::max(0.,limit-SCIPgetSolvingTime(scip));m.capture();
      auto rows=derive(m,pumps,stations);for(int j=0;j<(int)rows.size();++j)SCIP_CALL( publish(scip,s,m,rows[j],j) );
   }catch(const Refusal& e){refusal="unsupported premise";}catch(const Exhausted& e){refusal="work/arithmetic budget";}
   SCIPinfoMessage(scip,nullptr,"[feature] name=pumpfloors applicable=%d acted=%d seconds=%.9f\n",pumps>0,!s->rows.empty(),Budget::now()-start);
   SCIPinfoMessage(scip,nullptr,"[pumpfloors] pumps=%d stations=%d rows=%zu refusal=%s conshdlrs=%d presolvers=%d separators=%d nlhdlrs=%d\n",
      pumps,stations,s->rows.size(),refusal,SCIPgetNConshdlrs(scip),SCIPgetNPresols(scip),SCIPgetNSepas(scip),SCIPgetNNlhdlrsNonlinear(SCIPfindConshdlr(scip,"nonlinear")));
   return SCIP_OKAY;
}
