/* Copyright (c) 2026 Zuse Institute Berlin. Licensed under Apache-2.0. */
/** @file presol_fractional.cpp
 * Certified common-denominator bounds. The LP supplies multiplier proposals;
 * exact rational residual evaluation supplies the bound. Original rows remain.
 */
#include "scip/presol_fractional.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_exp.h"
#include "lpi/lpi.h"
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <limits>
#include <map>
#include <stdexcept>
#include <vector>

namespace {
using Q = boost::multiprecision::cpp_rational;
using Z = boost::multiprecision::cpp_int;
using Clock = std::chrono::steady_clock;
constexpr long VISITS = 8000000;
constexpr int NONZEROS = 2000000;
constexpr int PIVOTS = 100000;
struct Refuse {};
Q q(double x)
{
   if( !std::isfinite(x) ) throw Refuse();
   if( x == 0. ) return Q(0);
   int e; double f = std::frexp(x, &e);
   Q a(static_cast<int64_t>(std::ldexp(f, 53))); e -= 53;
   return e >= 0 ? Q(a * (Z(1) << e)) : Q(a / (Z(1) << -e));
}
Q ab(const Q& a) { return a < 0 ? Q(-a) : a; }
Q mx(const Q& a, const Q& b) { return a > b ? a : b; }
Q mn(const Q& a, const Q& b) { return a < b ? a : b; }
double down(const Q& a)
{
   double f = a.convert_to<double>();
   if( !std::isfinite(f) ) throw Refuse();
   return q(f) > a ? std::nextafter(f, -INFINITY) : f;
}
double up(const Q& a) { return -down(-a); }
Q gamma(long n)
{
   Q v = n*q(std::numeric_limits<double>::epsilon());
   if( v >= Q(1)/100 ) throw Refuse();
   return v/(1-v);
}
struct Work {
   long visits = 0;
   Clock::time_point deadline;
   void tick(long n = 1) { visits += n; if( visits > VISITS || Clock::now() >= deadline ) throw Refuse(); }
};
struct Aff {
   std::map<int,Q> a, w;
   Q c = 0, ca = 0;
   long ops = 1;
   void add(const Aff& b, const Q& s) {
      for( const auto& v : b.a ) a[v.first] += s*v.second;
      for( const auto& v : b.w ) w[v.first] += ab(s)*v.second;
      c += s*b.c; ca += ab(s)*b.ca; ops += b.ops+2;
   }
};
struct Term { SCIP_EXPR* e; Q c; };
struct Row { Aff a; Q b, tol; };  // a*x <= b + tol + evaluator debt
struct Reward { int t, n; Q beta, weight; };
struct Packet {
   SCIP* scip; Work& work;
   std::map<SCIP_VAR*,int> index;
   std::vector<SCIP_VAR*> vars;
   std::vector<Q> lo, hi;
   std::vector<bool> haslo, hashi;
   std::vector<Row> rows;
   std::vector<Reward> rewards;
   Aff num, den;
   int carrier = -1, sign = 1;
   Q alpha = 1, offset = 0, rho = 1, debt = 0, dl, du;
   bool product = false;
   long objops = 1;
   Packet(SCIP* s, Work& w) : scip(s), work(w) {}
   int variable(SCIP_EXPR* e) {
      if( !SCIPisExprVar(scip,e) ) throw Refuse();
      auto it=index.find(SCIPgetVarExprVar(e)); if( it==index.end() ) throw Refuse(); return it->second;
   }
   bool contains(SCIP_EXPR* e, int j) {
      work.tick(); if( SCIPisExprVar(scip,e) ) return variable(e)==j;
      for( int k=0; k<SCIPexprGetNChildren(e); ++k ) if( contains(SCIPexprGetChildren(e)[k],j) ) return true;
      return false;
   }
   void terms(SCIP_EXPR* e, Q c, std::vector<Term>& out, int depth=0) {
      work.tick(); if( depth>512 ) throw Refuse();
      if( SCIPisExprSum(scip,e) ) {
         double v=SCIPgetConstantExprSum(e); if( v!=0. ) out.push_back({nullptr,c*q(v)});
         for( int k=0; k<SCIPexprGetNChildren(e); ++k ) terms(SCIPexprGetChildren(e)[k],c*q(SCIPgetCoefsExprSum(e)[k]),out,depth+1);
      } else if( SCIPisExprProduct(scip,e) && SCIPexprGetNChildren(e)==1 )
         terms(SCIPexprGetChildren(e)[0],c*q(SCIPgetCoefExprProduct(e)),out,depth+1);
      else if( SCIPisExprValue(scip,e) ) out.push_back({nullptr,c*q(SCIPgetValueExprValue(e))});
      else out.push_back({e,c});
   }
   Aff affine(SCIP_EXPR* e) {
      Aff a; std::vector<Term> ts; terms(e,1,ts); a.ops=8*ts.size()+8;
      for( const auto& t : ts ) {
         if( t.e==nullptr ) { a.c+=t.c; a.ca+=ab(t.c); }
         else { int j=variable(t.e); a.a[j]+=t.c; a.w[j]+=ab(t.c); }
      }
      return a;
   }
   void ratio(SCIP_EXPR* e, Q c, std::vector<Term>& numerator, Aff& denominator, Q& constant) {
      std::vector<Term> ts; terms(e,c,ts); bool found=false;
      for( const auto& t : ts ) {
         if( t.e==nullptr ) { constant+=t.c; continue; }
         SCIP_EXPR* p=t.e;
         if( found || !SCIPisExprProduct(scip,p) || SCIPexprGetNChildren(p)!=2 ) throw Refuse();
         SCIP_EXPR** ch=SCIPexprGetChildren(p); int k=-1;
         for( int i=0;i<2;++i ) if( SCIPisExprPower(scip,ch[i]) && SCIPgetExponentExprPow(ch[i])==-1. ) k=i;
         if( k<0 ) throw Refuse();
         denominator=affine(SCIPexprGetChildren(ch[k])[0]);
         terms(ch[1-k],t.c*q(SCIPgetCoefExprProduct(p)),numerator); found=true;
      }
      if( !found ) throw Refuse();
   }
   void numerator(const std::vector<Term>& ts) {
      for( const auto& t : ts ) {
         if( t.e==nullptr ) { num.c+=t.c; num.ca+=ab(t.c); continue; }
         try { num.add(affine(t.e),t.c); continue; } catch( const Refuse& ) {}
         // Match every child of n*(a+b*exp(-beta*t/n)); no subtree matches.
         SCIP_EXPR* e=t.e;
         if( !SCIPisExprProduct(scip,e) || SCIPexprGetNChildren(e)!=2 ) throw Refuse();
         SCIP_EXPR** ch=SCIPexprGetChildren(e); int k=SCIPisExprVar(scip,ch[0])?0:1;
         int n=variable(ch[k]); std::vector<Term> inner; terms(ch[1-k],1,inner);
         Q c0=0, ec=0; SCIP_EXPR* arg=nullptr;
         for( const auto& v : inner ) {
            if( v.e==nullptr ) c0+=v.c;
            else if( SCIPisExprExp(scip,v.e) && arg==nullptr ) { ec=v.c;arg=SCIPexprGetChildren(v.e)[0]; }
            else throw Refuse();
         }
         if( !arg ) throw Refuse();
         std::vector<Term> nt; Aff d; Q off=0; ratio(arg,1,nt,d,off);
         Aff a;
         for( const auto& v : nt ) { if(!v.e){a.c+=v.c;continue;} a.add(affine(v.e),v.c); }
         if( off!=0 || a.c!=0 || a.a.size()!=1 || d.c!=0 || d.a.size()!=1 || d.a.begin()->first!=n ) throw Refuse();
         int tj=a.a.begin()->first; Q beta=-a.a.begin()->second/d.a.begin()->second;
         Q weight=t.c*q(SCIPgetCoefExprProduct(e))*ec;
         if( beta<=0 || weight<0 ) throw Refuse();
         Q linear=t.c*q(SCIPgetCoefExprProduct(e))*(c0+ec);
         num.a[n]+=linear;num.w[n]+=ab(linear);
         rewards.push_back({tj,n,beta,weight});
      }
   }
   Q mag(int j) const { return mx(ab(lo[j]),ab(hi[j])); }
   Q magnitude(const Aff& a) const {
      Q v=a.ca;for(const auto& p:a.w)v+=p.second*mag(p.first);return v;
   }
   Q eval(const Aff& a, bool upper) const {
      Q v=a.c;
      for(const auto& p:a.a) v+=p.second*((p.second>0)==upper?hi[p.first]:lo[p.first]);
      return v;
   }
   void propagate() {
      for(int sweep=0;sweep<12;++sweep) {
         bool changed=false;
         for(const auto& r:rows) {
            work.tick(r.a.a.size()); Q g=gamma(r.a.ops), total=0;
            std::map<int,Q> minimum;int missing=0;
            for(const auto& v:r.a.a) {
               int j=v.first;Q w=g*r.a.w.at(j);
               if(v.second==0 || ab(v.second)<=w || !(v.second>0?haslo[j]:hashi[j])) {++missing;continue;}
               Q edge=v.second>0?lo[j]:hi[j];minimum[j]=v.second*edge-w*ab(edge);total+=minimum[j];
            }
            for(const auto& v:r.a.a) {
               int j=v.first;Q w=g*r.a.w.at(j);
               if(v.second==0 || ab(v.second)<=w || missing-(minimum.count(j)?0:1)>0)continue;
               Q c=r.b+r.tol+g*(r.a.ca+1)-total+(minimum.count(j)?minimum[j]:Q(0));
               Q t=w/ab(v.second);Q b=c/(c>=0?Q(1-t):Q(1+t))/v.second;
               if(v.second>0 && (!hashi[j]||b<hi[j])){hi[j]=q(up(b));hashi[j]=true;changed=true;}
               if(v.second<0 && (!haslo[j]||b>lo[j])){lo[j]=q(down(b));haslo[j]=true;changed=true;}
            }
         }
         if(!changed)break;
      }
   }
   void read() {
      SCIP_Bool relative=FALSE;
      if(SCIPgetBoolParam(scip,"constraints/linear/checkrelmaxabs",&relative)!=SCIP_OKAY || relative)throw Refuse();
      sign=SCIPgetObjsense(scip)==SCIP_OBJSENSE_MINIMIZE?1:-1;
      offset=sign*q(SCIPgetOrigObjoffset(scip));
      SCIP_VAR** vv=SCIPgetOrigVars(scip);int nv=SCIPgetNOrigVars(scip);
      for(int j=0;j<nv;++j){index[vv[j]]=j;vars.push_back(vv[j]);if(SCIPvarGetObj(vv[j])!=0.){if(carrier>=0)throw Refuse();carrier=j;alpha=q(SCIPvarGetObj(vv[j]));}}
      if(carrier<0||alpha<=0)throw Refuse();
      Q eps=q(SCIPfeastol(scip)), bt=eps/(1-eps);
      for(int j=0;j<nv;++j){double l=SCIPvarGetLbOriginal(vv[j]),u=SCIPvarGetUbOriginal(vv[j]);haslo.push_back(!SCIPisInfinity(scip,-l));hashi.push_back(!SCIPisInfinity(scip,u));lo.push_back(haslo.back()?Q(q(l)-bt*mx(1,ab(q(l)))):Q(0));hi.push_back(hashi.back()?Q(q(u)+bt*mx(1,ab(q(u)))):Q(0));}
      SCIP_CONS* carriercons=nullptr;SCIP_CONS** cc=SCIPgetOrigConss(scip);int nc=SCIPgetNOrigConss(scip);
      for(int i=0;i<nc;++i){SCIP_CONS* con=cc[i];std::string h=SCIPconshdlrGetName(SCIPconsGetHdlr(con));
         if(h=="nonlinear"&&contains(SCIPgetExprNonlinear(con),carrier)){if(carriercons)throw Refuse();carriercons=con;continue;}
         Aff a;double l,u;bool nonlinear=false;
         if(h=="linear") {
            int n=SCIPgetNVarsLinear(scip,con);SCIP_VAR** vs=SCIPgetVarsLinear(scip,con);double* co=SCIPgetValsLinear(scip,con);a.ops=8*n+8;
            for(int k=0;k<n;++k){int j=index.at(vs[k]);if(j==carrier)throw Refuse();a.a[j]+=q(co[k]);a.w[j]+=ab(q(co[k]));}
            l=SCIPgetLhsLinear(scip,con);u=SCIPgetRhsLinear(scip,con);
         } else if(h=="nonlinear") {
            nonlinear=true;try{a=affine(SCIPgetExprNonlinear(con));}catch(const Refuse&){continue;}
            l=SCIPgetLhsNonlinear(con);u=SCIPgetRhsNonlinear(con);
         } else throw Refuse();
         for(int sense:{1,-1}){double b=sense==1?u:-l;if(SCIPisInfinity(scip,b))continue;
            Aff ar;ar.add(a,sense);Q tolerance=nonlinear?eps:Q(bt*mx(1,ab(q(b))));rows.push_back({ar,q(b)-ar.c,tolerance});}
      }
      if(!carriercons)throw Refuse();
      SCIP_EXPR* e=SCIPgetExprNonlinear(carriercons);std::vector<Term> ts,nt;terms(e,1,ts);Aff d;Q zc=0;bool hasproduct=false;
      for(const auto& t:ts){if(!t.e||!contains(t.e,carrier)){nt.push_back(t);continue;}
         if(SCIPisExprVar(scip,t.e)){zc+=t.c;continue;}
         if(!SCIPisExprProduct(scip,t.e)||SCIPexprGetNChildren(t.e)!=2)throw Refuse();
         SCIP_EXPR** ch=SCIPexprGetChildren(t.e);int k=SCIPisExprVar(scip,ch[0])&&variable(ch[0])==carrier?0:1;
         if(variable(ch[k])!=carrier)throw Refuse();d.add(affine(ch[1-k]),t.c*q(SCIPgetCoefExprProduct(t.e)));hasproduct=true;
      }
      double lhs=SCIPgetLhsNonlinear(carriercons),rhs=SCIPgetRhsNonlinear(carriercons);Q side;
      if(hasproduct){if(lhs!=rhs)throw Refuse();side=q(rhs);d.c+=zc;d.ca+=ab(zc);den=d;product=true;for(auto& t:nt)t.c=-t.c;nt.push_back({nullptr,side});}
      else {
         if(zc==0)throw Refuse();
         if(lhs==rhs)side=q(rhs);
         else if(sign==1&&zc<0&&!SCIPisInfinity(scip,rhs)&&SCIPisInfinity(scip,-lhs))side=q(rhs);
         else if(sign==-1&&zc<0&&!SCIPisInfinity(scip,-lhs)&&SCIPisInfinity(scip,rhs))side=q(lhs);
         else if(sign==1&&zc>0&&!SCIPisInfinity(scip,-lhs)&&SCIPisInfinity(scip,rhs))side=q(lhs);
         else if(sign==-1&&zc>0&&!SCIPisInfinity(scip,rhs)&&SCIPisInfinity(scip,-lhs))side=q(rhs);
         else throw Refuse();
         rho=ab(zc);std::vector<Term> numerator;Q off=0;bool found=false;
         for(const auto& t:nt){if(!t.e){off+=-t.c/zc;continue;}if(found)throw Refuse();ratio(t.e,-t.c/zc,numerator,den,off);found=true;}
         if(!found)throw Refuse();off+=side/zc;offset+=sign*alpha*off;nt=numerator;
      }
      if(den.a.empty()||den.a.count(carrier))throw Refuse();
      bool needs=false;for(int j=0;j<nv;++j)if(j!=carrier&&(!haslo[j]||!hashi[j]))needs=true;
      if(needs)propagate();
      for(int j=0;j<nv;++j)if(j!=carrier&&(!haslo[j]||!hashi[j]||lo[j]>hi[j]))throw Refuse();
      dl=eval(den,false);du=eval(den,true);
      if(du<0){Aff nd;nd.add(den,-1);den=nd;Q old=dl;dl=-du;du=-old;for(auto& t:nt)t.c=-t.c;}
      if(dl<=0)throw Refuse();
      for(auto& t:nt)t.c*=sign*alpha;
      numerator(nt);objops=32+num.ops+8*den.ops+64*rewards.size();
      for(const auto& r:rewards)if(lo[r.n]<=0||r.beta*mx(0,-lo[r.t])/lo[r.n]>1)throw Refuse();
      Q nm=magnitude(num);for(const auto& r:rewards)nm+=8*r.weight*(mag(r.n)+r.beta*mag(r.t));
      Q dm=magnitude(den),g=gamma(8*objops+64),de=g*dm;
      if(de>=dl/2)throw Refuse();
      debt=g*(nm+nm*dm/dl)/(dl-de)+q(std::numeric_limits<double>::denorm_min())*(objops+1);
      debt+=alpha*eps/(product?dl:rho);
      // Row evaluation includes the carrier. Eliminate its |z| term when
      // converting the independently proved ratio floor to objective units.
      debt+=g*(ab(side)+1)*alpha/(product?dl:rho);
   }
};
struct LP {
   SCIP* scip;Work& work;std::vector<double> lo,hi;std::vector<Q> cost;
   std::vector<std::map<int,double>> rows;std::vector<double> lhs,rhs;
   int var(Q l,Q u,Q c=0){lo.push_back(down(l));hi.push_back(up(u));cost.push_back(c);return lo.size()-1;}
   void row(const std::map<int,Q>& a,Q l,Q u,bool hasl,bool hasu){
      Q err=0;std::map<int,double>b;
      for(const auto& v:a){double x=v.second.convert_to<double>();if(!std::isfinite(x))throw Refuse();b[v.first]=x;err+=ab(v.second-q(x))*mx(ab(q(lo[v.first])),ab(q(hi[v.first])));}
      rows.push_back(b);lhs.push_back(hasl?down(l-err):-1e100);rhs.push_back(hasu?up(u+err):1e100);
   }
   Q solve(std::vector<double>& x) {
      work.tick();int n=lo.size(),m=rows.size();std::vector<std::vector<std::pair<int,double>>> cols(n);
      for(int i=0;i<m;++i)for(const auto& v:rows[i])cols[v.first].push_back({i,v.second});
      std::vector<int>beg,ind;std::vector<double>val,c(n),pi(m);for(int j=0;j<n;++j){beg.push_back(ind.size());c[j]=cost[j].convert_to<double>();for(auto v:cols[j]){ind.push_back(v.first);val.push_back(v.second);}}
      if(ind.size()>NONZEROS)throw Refuse();
      SCIP_LPI* raw=nullptr;if(SCIPlpiCreate(&raw,SCIPgetMessagehdlr(scip),"fractional",SCIP_OBJSEN_MINIMIZE)!=SCIP_OKAY)throw Refuse();
      struct Owner{SCIP_LPI*& p;~Owner(){if(p)SCIPlpiFree(&p);}}owner{raw};
      if(SCIPlpiLoadColLP(raw,SCIP_OBJSEN_MINIMIZE,n,c.data(),lo.data(),hi.data(),nullptr,m,lhs.data(),rhs.data(),nullptr,ind.size(),beg.data(),ind.data(),val.data())!=SCIP_OKAY)throw Refuse();
      SCIPlpiSetIntpar(raw,SCIP_LPPAR_THREADS,1);SCIPlpiSetIntpar(raw,SCIP_LPPAR_LPITLIM,PIVOTS);
      SCIPlpiSetRealpar(raw,SCIP_LPPAR_LPTILIM,std::max(.001,std::chrono::duration<double>(work.deadline-Clock::now()).count()));
      if(SCIPlpiSolveDual(raw)!=SCIP_OKAY||!SCIPlpiIsOptimal(raw))throw Refuse();x.resize(n);
      if(SCIPlpiGetSol(raw,nullptr,x.data(),pi.data(),nullptr,nullptr)!=SCIP_OKAY)throw Refuse();
      // Exact rational recomputation of arbitrary signed dual and ALL residuals.
      Q b=0;std::vector<Q>res=cost;
      for(int i=0;i<m;++i){work.tick(rows[i].size());Q p=q(pi[i]);double side=p>=0?lhs[i]:rhs[i];if(std::abs(side)>=1e20)p=0;else b+=p*q(side);for(const auto& v:rows[i])res[v.first]-=p*q(v.second);}
      for(int j=0;j<n;++j)b+=res[j]*(res[j]>=0?q(lo[j]):q(hi[j]));
      return b;
   }
};
Q expupper(Q a) { Q t=1,s=1;for(int k=1;k<=96;++k){t=t*a/k;s+=t;}return s+t*a/97/(1-a/98); }
Q explower(Q a) { Q t=1,s=1;for(int k=1;k<=96;++k){t=t*a/k;s+=t;}return s; }
Q bound(Packet& p) {
   LP r{p.scip,p.work,{},{},{},{},{},{}};Q L=1/p.du,U=1/p.dl;std::vector<int>mp(p.vars.size(),-1);
   for(int j=0;j<(int)p.vars.size();++j)if(j!=p.carrier)mp[j]=r.var(mn(p.lo[j]*L,p.lo[j]*U),mx(p.hi[j]*L,p.hi[j]*U),p.num.a[j]);
   int s=r.var(L,U,p.num.c);std::map<int,Q>d;for(const auto&v:p.den.a)d[mp[v.first]]=v.second;d[s]=p.den.c;r.row(d,1,1,true,true);
   for(int j=0;j<(int)mp.size();++j)if(mp[j]>=0){r.row({{mp[j],1},{s,-p.lo[j]}},0,0,true,false);r.row({{mp[j],1},{s,-p.hi[j]}},0,0,false,true);}
   for(const auto&row:p.rows){p.work.tick(row.a.a.size());Q eta=row.tol+gamma(row.a.ops)*(p.magnitude(row.a)+1);std::map<int,Q>a;for(const auto&v:row.a.a)a[mp[v.first]]=v.second;a[s]=-row.b-eta;r.row(a,0,0,false,true);}
   struct R{int h,t,n;Q beta;};std::vector<R>rr;
   auto tangent=[&](const R&v,Q a){
      if(a<0||a>=32)throw Refuse();Q el=1/expupper(a),eu=1/explower(a);Q aa=1-(1+a)*el,bb=v.beta*eu;
      Q debt=(eu-el)*v.beta*mx(0,-q(r.lo[v.t]));r.row({{v.h,1},{v.n,-aa},{v.t,-bb}},0,debt,false,true);
   };
   for(const auto&v:p.rewards){int h=r.var(-2*v.beta*mx(0,-p.lo[v.t])*U,p.hi[v.n]*U,-v.weight);R a{h,mp[v.t],mp[v.n],v.beta};rr.push_back(a);r.row({{h,1},{a.n,-1}},0,0,false,true);for(int k=0;k<=16;++k)tangent(a,Q(k)/2);}
   std::vector<double>x;Q best=r.solve(x);
   for(int k=0;k<8&&!rr.empty();++k){for(const auto&v:rr)if(x[v.n]>0){double a=std::min(31.,std::max(0.,v.beta.convert_to<double>()*x[v.t]/x[v.n]));tangent(v,q(std::round(a*1048576.)/1048576.));}best=mx(best,r.solve(x));}
   Q g=gamma(8*p.objops+64),bb=best-p.debt;
   // v >= bb - g*|v|; solve both half-lines, then restore outside offset.
   return p.offset+mn(bb,mn(bb/(1-g),bb/(1+g)));
}
struct Data { SCIP_Bool enabled=FALSE;bool ready=false,published=false;double bound=0,seconds=0;long visits=0; };
static SCIP_DECL_PRESOLEXEC(execute) { *result=SCIP_DIDNOTRUN;return SCIP_OKAY; }
static SCIP_DECL_PRESOLINITPRE(prepare) {
   auto*d=reinterpret_cast<Data*>(SCIPpresolGetData(presol));d->ready=false;d->published=false;if(!d->enabled)return SCIP_OKAY;
   auto start=Clock::now();double limit;SCIP_CALL(SCIPgetRealParam(scip,"limits/time",&limit));
   Work work{0,start+std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(std::min(3600.,std::max(0.,limit-SCIPgetSolvingTime(scip)))))};
   bool applicable=false;
   try{Packet p(scip,work);p.read();applicable=true;Q b=bound(p);d->bound=p.sign==1?down(b):up(-b);d->ready=std::isfinite(d->bound)&&!SCIPisInfinity(scip,std::abs(d->bound));}
   catch(const Refuse&){}catch(const std::exception&){}
   d->seconds=std::chrono::duration<double>(Clock::now()-start).count();d->visits=work.visits;
   SCIPinfoMessage(scip,nullptr,"[feature] name=fractional-homogenization applicable=%d acted=0 seconds=%.6f visits=%ld\n",applicable?1:0,d->seconds,d->visits);
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXEC(publish) {
   auto*d=reinterpret_cast<Data*>(SCIPeventhdlrGetData(eventhdlr));
   if(!d->enabled||!d->ready||d->published||SCIPgetDepth(scip)!=0)return SCIP_OKAY;
   assert(SCIPgetStage(scip)==SCIP_STAGE_SOLVING);d->published=true;
   SCIP_CALL(SCIPupdateLocalDualbound(scip,d->bound));
   SCIPinfoMessage(scip,nullptr,"[feature] name=fractional-homogenization applicable=1 acted=1 seconds=%.6f bound=%.17g visits=%ld\n",d->seconds,d->bound,d->visits);
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINITSOL(startEvents){SCIP_CALL(SCIPcatchEvent(scip,SCIP_EVENTTYPE_NODEFOCUSED,eventhdlr,nullptr,nullptr));return SCIP_OKAY;}
static SCIP_DECL_EVENTEXITSOL(stopEvents){SCIP_CALL(SCIPdropEvent(scip,SCIP_EVENTTYPE_NODEFOCUSED,eventhdlr,nullptr,-1));return SCIP_OKAY;}
static SCIP_DECL_PRESOLFREE(destroy){delete reinterpret_cast<Data*>(SCIPpresolGetData(presol));SCIPpresolSetData(presol,nullptr);return SCIP_OKAY;}
}
extern "C" SCIP_RETCODE SCIPincludePresolFractional(SCIP* scip) {
   auto*d=new Data;SCIP_PRESOL*p=nullptr;SCIP_EVENTHDLR*h=nullptr;
   SCIP_CALL(SCIPincludePresolBasic(scip,&p,"fractional","certified common-denominator root bound",1000001,0,SCIP_PRESOLTIMING_FAST,execute,reinterpret_cast<SCIP_PRESOLDATA*>(d)));
   SCIP_CALL(SCIPsetPresolFree(scip,p,destroy));SCIP_CALL(SCIPsetPresolInitpre(scip,p,prepare));
   SCIP_CALL(SCIPincludeEventhdlrBasic(scip,&h,"fractional-root","publish certified original-space root bound",publish,reinterpret_cast<SCIP_EVENTHDLRDATA*>(d)));
   SCIP_CALL(SCIPsetEventhdlrInitsol(scip,h,startEvents));SCIP_CALL(SCIPsetEventhdlrExitsol(scip,h,stopEvents));
   SCIP_CALL(SCIPaddBoolParam(scip,"presolving/fractional/enabled","compute a certified common-denominator root bound",&d->enabled,FALSE,FALSE,nullptr,nullptr));return SCIP_OKAY;
}
