/** Root Lagrangian certificates for concave facility assignment models.
 * LP computations propose prices; exact dyadic arithmetic certifies them.
 */
#include "scip/fp_environment.hpp"
#include "scip/relax_facilitylagrangian.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_sum.h"
#include "scip/expr_product.h"
#include "scip/expr_pow.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "scip/pub_expr.h"
#include "scip/solution_adoption.h"
#include "lpi/lpi.h"
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <limits>
#if defined(__GLIBC__) && defined(__x86_64__)
#include <gnu/libc-version.h>
#endif
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

namespace facility {
using Q = boost::multiprecision::cpp_rational;
using Z = boost::multiprecision::cpp_int;
using Coeffs = std::map<int,Q>;
struct Refuse : std::runtime_error { using std::runtime_error::runtime_error; };
static void checked(bool ok, int line) { if( !ok ) throw Refuse("structure-line-"+std::to_string(line)); }
#define require(ok) checked((ok),__LINE__)
static Q exact(const Q& x)
{
   Z n = numerator(x); if( n < 0 ) n = -n;
   Z d = denominator(x);
   if( (n != 0 && boost::multiprecision::msb(n) >= 4096) || boost::multiprecision::msb(d) >= 4096 )
      throw Refuse("arithmetic");
   return x;
}
static std::pair<Q,Q> root(const Q& x)
{
   require(x >= 0); exact(x);
   Z m = sqrt(Z((numerator(x) << 220) / denominator(x)));
   Q low = Q(m) / Q(Z(1) << 110);
   return {low, low*low == x ? low : Q(m+1)/Q(Z(1)<<110)};
}
static double down(const Q& x)
{
   double v = x.convert_to<double>(); require(std::isfinite(v));
   return Q(v) > x ? std::nextafter(v,-INFINITY) : v;
}
static double up(const Q& x) { return -down(-x); }
static double originalBoundToInternal(SCIP* scip,const Q& bound)
{
   Q scale=Q(SCIPgetTransObjscale(scip)); require(scale>0);
   Q internal=(bound-Q(SCIPgetOrigObjoffset(scip)))/scale-Q(SCIPgetTransObjoffset(scip));
   return std::min(SCIPtransformObj(scip,down(bound)),down(internal));
}
// The exception's objective tolerance: min(numerics/epsilon, 1e-9).
static Q objectiveEpsilon(SCIP* scip) { return std::min(Q(SCIPepsilon(scip)),Q(1)/1000000000); }
/** Exception conditions 3-5 for an unpaid certificate D, checked after the
 * caller established that the native-checked witness is the best stored
 * solution. Every comparison is exact, in both objective units, and the root
 * must close on SCIP's own cutoff test. On success, bound is D mapped
 * outward into transformed units. */
static bool exceptionCloses(SCIP* scip,const Q& D,double& bound)
{
   SCIP_SOL* best=SCIPgetBestSol(scip); if(best==nullptr) return false;
   Q eps=objectiveEpsilon(scip); double m=originalBoundToInternal(scip,D);
   if(Q(SCIPgetSolTransObj(scip,best))-Q(m)>eps || Q(SCIPgetSolOrigObj(scip,best))-D>eps) return false;
   SCIP_SOL** sols=SCIPgetSols(scip);
   for(int i=0;i<SCIPgetNSols(scip);++i)
      if(Q(SCIPgetSolTransObj(scip,sols[i]))<Q(m)-eps || Q(SCIPgetSolOrigObj(scip,sols[i]))<D-eps) return false;
   if(!SCIPisGE(scip,m,SCIPgetCutoffbound(scip))) return false;
   bound=m; return true;
}
/** Incumbent guard of a paid bound P (original units) published as bound
 * (transformed units): refuse if any stored solution lies below it. */
static bool paidGuard(SCIP* scip,const Q& P,double bound)
{
   SCIP_SOL** sols=SCIPgetSols(scip);
   for(int i=0;i<SCIPgetNSols(scip);++i)
      if(Q(SCIPgetSolTransObj(scip,sols[i]))<Q(bound) || Q(SCIPgetSolOrigObj(scip,sols[i]))<P) return false;
   return true;
}

struct Work
{
   std::chrono::steady_clock::time_point end;
   long long visits = 0, maxvisits = 20000000;
   void charge(long long n=1)
   {
      visits += n;
      if( visits > maxvisits ) throw Refuse("work-visits");
      if( std::chrono::steady_clock::now() >= end ) throw Refuse("safety-cap");
   }
};
struct Row
{
   Coeffs a;
   bool eq;
   Q rhs;
};
static Row row(Coeffs a, bool eq, Q rhs)
{
   for( auto it = a.begin(); it != a.end(); )
      if( it->second == 0 ) it = a.erase(it); else ++it;
   if( eq && !a.empty() && a.begin()->second < 0 )
   { for( auto& p : a ) p.second = -p.second; rhs = -rhs; }
   return {a,eq,rhs};
}
static Q get(const Coeffs& a, int v)
{ auto it=a.find(v); return it == a.end() ? Q(0) : it->second; }
struct Product { int P,z,w,wp; Q M; };
struct Option
{
   int supplier;
   Q ell,nu,fixed;
   std::map<int,std::pair<Q,Q>> alpha;
   Coeffs weights;
};
struct Flow { int v,x; Coeffs weights; int system=-1; };
// Rows of one flow system, kept for the acceptance allowance.
struct FlowSystem { int balance=-1; Q scale=1; int slack=-1,cap=-1; std::map<int,int> mapping,bigm; Coeffs weights; };
struct And { int v,x,k; };
struct Block
{
   int y,s,ell=-1,net=-1;
   Coeffs z,travel;
   std::vector<int> suppliers;
   std::vector<Option> options;
   std::vector<Product> products;
   std::vector<Flow> flows;
   std::vector<And> ands;
   bool closed=false;
   std::pair<Q,Q> closedcost;
   // Recognized rows and data that the acceptance allowance reads again.
   int kind=0,aggrow=-1,leadrow=-1,variance=-1;
   Coeffs sigma,lead;
   std::vector<FlowSystem> systems;
};
struct Data
{
   std::vector<SCIP_VAR*> vars;
   std::map<SCIP_VAR*,int> index;
   std::vector<Q> lb,ub;
   std::set<int> binaries;
   std::vector<Row> rows;
   Coeffs linear;
   std::map<int,std::pair<Q,Q>> roots;
   Q constant=0;
   int carrier=-1;
   // Inputs of the acceptance allowance. Capture fills them from the stored
   // model; hand-built test data keeps the defaults (no epigraph error).
   Q tau=Q(1)/1000000, infinity=Q(1e20), offset=0, epirhs=0;
   std::vector<std::pair<int,Q>> objective;
   std::vector<std::pair<Q,Q>> fixedterms;
   bool epiok=true; std::string epireason; Q epie0=0,epikappa=0,epirmax=0;
};
static void expression(SCIP* scip, SCIP_EXPR* initialexpr, Q factor, Coeffs& linear,
   std::map<int,std::pair<Q,Q>>& roots, Q& constant, const Data& d, Work& work, bool allowroot)
{
   std::vector<std::pair<SCIP_EXPR*,Q>> pending{{initialexpr,factor}};
   int count=0;
   while( !pending.empty() )
   {
      auto p=pending.back(); pending.pop_back(); auto e=p.first; Q f=p.second;
      work.charge(); require(++count <= 100000); exact(f);
      const char* name=SCIPexprhdlrGetName(SCIPexprGetHdlr(e));
      int n=SCIPexprGetNChildren(e); auto children=SCIPexprGetChildren(e);
      if( strcmp(name,"var")==0 )
      {
         auto it=d.index.find(SCIPgetVarExprVar(e)); require(it != d.index.end());
         require(!linear.count(it->second)); linear[it->second]=f;
      }
      else if( strcmp(name,"val")==0 ) constant=exact(constant+f*Q(SCIPgetValueExprValue(e)));
      else if( strcmp(name,"sum")==0 )
      {
         constant=exact(constant+f*Q(SCIPgetConstantExprSum(e)));
         for( int i=0;i<n;++i ) pending.push_back({children[i],exact(f*Q(SCIPgetCoefsExprSum(e)[i]))});
      }
      else if( strcmp(name,"prod")==0 )
      {
         Q coeff=f*Q(SCIPgetCoefExprProduct(e)); SCIP_EXPR* child=nullptr;
         for(int i=0;i<n;++i)
         {
            if(strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(children[i])),"val")==0)
               coeff=exact(coeff*Q(SCIPgetValueExprValue(children[i])));
            else { require(child==nullptr); child=children[i]; }
         }
         if(child) pending.push_back({child,coeff}); else constant=exact(constant+coeff);
      }
      else if( allowroot && strcmp(name,"pow")==0 && n==1 && SCIPgetExponentExprPow(e)==0.5 )
      {
         Coeffs a; std::map<int,std::pair<Q,Q>> rr; Q shift=0;
         expression(scip,children[0],1,a,rr,shift,d,work,false);
         require(a.size()==1 && a.begin()->second==1 && shift>=0 && f>=0);
         int k=a.begin()->first; require(!roots.count(k)); roots[k]={f,shift};
      }
      else throw Refuse("expression");
   }
}
// ---------------------------------------------------------------------------
// Acceptance allowance (numerical-safety section, paid bound).
// SCIP's original-model checks: linear rows and bounds are relative with
// threshold tau, the nonlinear epigraph row is absolute, an integer value is
// accepted within iota of an integer. Every allowance below is an exact
// rational upper bound derived from these checks over a certified finite box.
static const Q unit=Q(1)/Q(Z(1)<<53);           // u, binary64 unit roundoff
static const Q tiny=Q(1)/Q(Z(1)<<1074);         // gradual-underflow term
static Q gammaN(long long n)
{
   Q nu=Q(n)*unit; require(nu<Q(1)/2); return nu/(1-nu);
}
static Q absq(const Q& x) { return x<0 ? Q(-x):x; }
// An upper bound with a binary64 value, which keeps error terms small.
static Q ceilq(const Q& x) { return Q(up(x)); }
// glibc 2.34--2.39 dbl-64/e_pow.c states a 0.54-ulp worst-case bound for
// pow, which SCIP uses for the square roots of the epigraph. The same
// premise, checked the same way, is used by trim-loss-cells and
// neighborhood-tours; the error is charged as 64u.
static bool powPlatform()
{
#if defined(__GLIBC__) && defined(__x86_64__) && !defined(__FAST_MATH__)
   unsigned major=0,minor=0;
   if(std::sscanf(gnu_get_libc_version(),"%u.%u",&major,&minor)!=2 || major!=2 || minor<34 || minor>39) return false;
   return scip_fp::binary64Environment();
#else
   return false;
#endif
}
// Effective threshold of SCIP's computed relative comparison, and the
// allowance of Lemma "relative" for a side or bound b.
static Q threshold(const Data& d) { require(d.tau>0 && d.tau<Q(1)/1000); return d.tau*(1+4*unit); }
static Q relative(const Data& d,const Q& b) { Q t=threshold(d); return t*std::max(Q(1),absq(b))/(1-t); }
static bool finite(const Data& d,const Q& b) { return absq(b)<d.infinity; }
// A box containing every accepted point: stored bounds widened by their
// allowance, and, for an infinite bound, a bound implied by one row whose
// other variables are already boxed. X[v] bounds |x_v|; the carrier gets 0.
static std::vector<Q> box(const Data& d,Work& work)
{
   int n=(int)d.vars.size(); std::vector<Q> lo(n),hi(n); std::vector<bool> hasLo(n),hasHi(n);
   for(int v=0;v<n;++v)
   {
      if(v==d.carrier) { hasLo[v]=hasHi[v]=true; continue; }
      hasLo[v]=finite(d,d.lb[v]); hasHi[v]=finite(d,d.ub[v]);
      if(hasLo[v]) lo[v]=-ceilq(-(d.lb[v]-relative(d,d.lb[v])));
      if(hasHi[v]) hi[v]=ceilq(d.ub[v]+relative(d,d.ub[v]));
   }
   auto magnitude=[&](int v) { return std::max(absq(lo[v]),absq(hi[v])); };
   for(bool changed=true;changed;)
   {
      changed=false;
      for(auto& r:d.rows) for(int side=0;side<(r.eq ? 2:1);++side)
      {
         // side 0: a.x <= rhs; side 1 (equalities): -a.x <= -rhs.
         work.charge(r.a.size()+1);
         Q sign=side==0 ? 1:-1, b=sign*r.rhs; int open=-1; bool usable=true; Q K=0;
         for(auto& p:r.a)
         {
            Q a=sign*p.second; bool need=a>0 ? !hasHi[p.first]:!hasLo[p.first];
            if(!hasLo[p.first] || !hasHi[p.first])
            { if(open>=0 || !need) usable=false; open=p.first; }
            else K+=absq(a)*magnitude(p.first);
         }
         if(!usable || open<0) continue;
         // a_v x_v <= b + tau'' + K + gamma_n (|a_v x_v| + K); for x_v >= 0
         // this gives the bound below, and for x_v < 0 the bound 0 holds.
         Q a=sign*get(r.a,open), g=gammaN((long long)r.a.size());
         Q bound=std::max(Q(0),ceilq((b+relative(d,b)+(1+g)*K)/(absq(a)*(1-g))));
         if(a>0) { hi[open]=bound; hasHi[open]=true; } else { lo[open]=-bound; hasLo[open]=true; }
         changed=true;
      }
   }
   std::vector<Q> X(n,0);
   for(int v=0;v<n;++v) if(v!=d.carrier) { require(hasLo[v] && hasHi[v]); X[v]=magnitude(v); }
   return X;
}
// Error of SCIP's evaluation of the epigraph expression, propagated node by
// node in SCIP's evaluation order (expr_sum, expr_product, expr_pow) over the
// box. Square roots are taken of max(0,.). The carrier's magnitude B is not
// boxed, so every bound is carried as an affine function c + s B, B >= 0,
// with both coefficients rounded up; the carrier may enter only linearly.
struct Affine { Q c=0,s=0; };
struct Bound { Affine m,e; };   // |exact| <= m(B), |computed-exact| <= e(B)
static Affine add(const Affine& a,const Affine& b) { return {a.c+b.c,a.s+b.s}; }
static Affine scale(const Q& k,const Affine& a) { return {k*a.c,k*a.s}; }
static Affine outward(const Affine& a) { return {ceilq(a.c),ceilq(a.s)}; }
static bool constant(const Bound& a) { return a.m.s==0 && a.e.s==0; }
static Bound evaluate(SCIP_EXPR* e,const Data& d,const std::vector<Q>& X,Work& work,int depth)
{
   require(depth<=64); work.charge();
   const char* name=SCIPexprhdlrGetName(SCIPexprGetHdlr(e));
   int n=SCIPexprGetNChildren(e); auto children=SCIPexprGetChildren(e);
   // One rounded product of a carrier-free factor a and any factor b:
   // |fl(a'b')-ab| <= ma eb + mb ea + ea eb + u (ma+ea)(mb+eb) + tiny.
   auto times=[&](Bound a,Bound b) {
      if(!constant(a)) std::swap(a,b);
      require(constant(a));
      Q ma=a.m.c,ea=a.e.c; Bound r;
      r.m=outward(scale(ma,b.m));
      r.e=outward(add(add(scale(ma,b.e),scale(ea,b.m)),add(scale(ea,b.e),
         add(scale(unit*(ma+ea),add(b.m,b.e)),Affine{tiny,0}))));
      return r; };
   auto plus=[&](const Bound& a,const Bound& b) {
      Bound r; r.m=outward(add(a.m,b.m));
      r.e=outward(add(add(a.e,b.e),add(scale(unit,add(add(a.m,b.m),add(a.e,b.e))),Affine{tiny,0})));
      return r; };
   auto number=[](const Q& v) { Bound r; r.m.c=absq(v); return r; };
   if(strcmp(name,"var")==0)
   {
      auto it=d.index.find(SCIPgetVarExprVar(e)); require(it!=d.index.end());
      Bound r; if(it->second==d.carrier) r.m.s=1; else r.m.c=X[it->second];
      return r;
   }
   if(strcmp(name,"val")==0) return number(Q(SCIPgetValueExprValue(e)));
   if(strcmp(name,"sum")==0)
   {
      Bound value=number(Q(SCIPgetConstantExprSum(e)));
      for(int i=0;i<n;++i)
         value=plus(value,times(number(Q(SCIPgetCoefsExprSum(e)[i])),evaluate(children[i],d,X,work,depth+1)));
      return value;
   }
   if(strcmp(name,"prod")==0)
   {
      Bound value=number(Q(SCIPgetCoefExprProduct(e)));
      for(int i=0;i<n;++i) value=times(value,evaluate(children[i],d,X,work,depth+1));
      return value;
   }
   if(strcmp(name,"pow")==0 && n==1 && SCIPgetExponentExprPow(e)==0.5)
   {
      auto a=evaluate(children[0],d,X,work,depth+1); require(constant(a));
      // |pow(A',.5)-sqrt(max(0,A))| <= sqrt(|A'-A|) + 64u sqrt(m+e) + tiny.
      Bound r; r.m.c=ceilq(root(a.m.c).second);
      r.e.c=ceilq(root(a.e.c).second+64*unit*root(a.m.c+a.e.c).second+tiny);
      return r;
   }
   throw Refuse("epigraph-expression");
}
static void epigraphError(SCIP_EXPR* expr,Data& d,Work& work)
{
   require(expr!=nullptr && powPlatform());
   auto X=box(d,work);
   auto b=evaluate(expr,d,X,work,0);
   d.epie0=b.e.c; d.epikappa=b.e.s; d.epirmax=b.m.c;
   require(d.epikappa<Q(1)/2);
}
static Data capture(SCIP* scip, Work& work)
{
   require(SCIPgetObjsense(scip)==SCIP_OBJSENSE_MINIMIZE && SCIPgetOrigObjscale(scip)==1.0);
   require(SCIPgetNActivePricers(scip)==0);
   auto cons=SCIPgetOrigConss(scip); int nc=SCIPgetNOrigConss(scip);
   int nonlinear=0;
   for(int i=0;i<nc;++i)
      if(strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons[i])),"nonlinear")==0) ++nonlinear;
   require(nonlinear==1);
   Data d;
   auto vars=SCIPgetOrigVars(scip); int nv=SCIPgetNOrigVars(scip);
   work.charge(nv);
   for( int i=0;i<nv;++i )
   {
      d.vars.push_back(vars[i]); d.index[vars[i]]=i;
      double lo=SCIPvarGetLbOriginal(vars[i]), hi=SCIPvarGetUbOriginal(vars[i]);
      // Finite sentinels remain exact stored bounds. They are only used where
      // the structural grammar requires a finite service interval.
      d.lb.push_back(Q(lo)); d.ub.push_back(Q(hi));
      if( SCIPvarGetType(vars[i]) != SCIP_VARTYPE_CONTINUOUS )
      { require(lo>=0 && hi<=1); d.binaries.insert(i); }
      double c=SCIPvarGetObj(vars[i]); if(c!=0) { d.linear[i]=Q(c); d.objective.push_back({i,Q(c)}); }
   }
   long long entries=0; bool carrierfound=false; SCIP_EXPR* epigraph=nullptr;
   std::vector<int> order;
   for(int pass=0;pass<2;++pass) for(int i=0;i<nc;++i)
      if((strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons[i])),"nonlinear")==0)==(pass==0)) order.push_back(i);
   for( int i:order )
   {
      require(SCIPconsIsChecked(cons[i]) && !SCIPconsIsModifiable(cons[i]) && !SCIPconsIsLocal(cons[i]));
      const char* name=SCIPconshdlrGetName(SCIPconsGetHdlr(cons[i]));
      if( strcmp(name,"linear")==0 )
      {
         int n=SCIPgetNVarsLinear(scip,cons[i]); auto vv=SCIPgetVarsLinear(scip,cons[i]); auto cc=SCIPgetValsLinear(scip,cons[i]);
         entries+=n; require(entries<=1000000); work.charge(n);
         Coeffs a;
         for(int t=0;t<n;++t) { auto it=d.index.find(vv[t]); require(it!=d.index.end() && !a.count(it->second)); a[it->second]=Q(cc[t]); }
         double l=SCIPgetLhsLinear(scip,cons[i]), u=SCIPgetRhsLinear(scip,cons[i]);
         bool lf=!SCIPisInfinity(scip,std::abs(l)), uf=!SCIPisInfinity(scip,std::abs(u));
         if(lf && uf && l==u) d.rows.push_back(row(a,true,Q(l)));
         else
         {
            require(lf != uf);
            if(lf) { for(auto& p:a) p.second=-p.second; d.rows.push_back(row(a,false,Q(-l))); }
            else d.rows.push_back(row(a,false,Q(u)));
         }
      }
      else if( strcmp(name,"nonlinear")==0 )
      {
         require(!carrierfound); carrierfound=true; epigraph=SCIPgetExprNonlinear(cons[i]);
         Coeffs a; std::map<int,std::pair<Q,Q>> rr; Q c=0;
         expression(scip,SCIPgetExprNonlinear(cons[i]),1,a,rr,c,d,work,true);
         double l=SCIPgetLhsNonlinear(cons[i]), u=SCIPgetRhsNonlinear(cons[i]);
         require(SCIPisInfinity(scip,-l) && !SCIPisInfinity(scip,u));
         std::vector<int> carriers;
         for(auto& p:a)
            if(p.second==-1 && get(d.linear,p.first)==1 && SCIPisInfinity(scip,-d.lb[p.first].convert_to<double>()) && SCIPisInfinity(scip,d.ub[p.first].convert_to<double>())) carriers.push_back(p.first);
         require(carriers.size()==1 && !rr.empty());
         d.carrier=carriers[0]; a.erase(d.carrier); d.linear.erase(d.carrier);
         for(auto& p:a) { require(!d.linear.count(p.first)); d.linear[p.first]=p.second; }
         d.roots=rr; d.constant+=c-Q(u); d.epirhs=Q(u);
      }
      else throw Refuse("constraint-handler");
   }
   require(carrierfound);
   // The NL reader may materialize a fixed objective constant as a variable.
   for(auto it=d.linear.begin();it!=d.linear.end();)
      if(d.lb[it->first]==d.ub[it->first])
      { d.constant+=it->second*d.lb[it->first]; d.fixedterms.push_back({it->second,d.lb[it->first]}); it=d.linear.erase(it); }
      else ++it;
   d.constant+=Q(SCIPgetOrigObjoffset(scip));
   d.offset=Q(SCIPgetOrigObjoffset(scip)); d.tau=Q(SCIPfeastol(scip)); d.infinity=Q(SCIPinfinity(scip));
   // The paid bound needs the error of SCIP's evaluation of this row. A
   // failure here only withholds the paid bound, never the capture.
   try { epigraphError(epigraph,d,work); }
   catch(const Refuse& e) { d.epiok=false; d.epireason=e.what(); }
   // The row allowances assume SCIP's default relative check of linear rows.
   SCIP_Bool relmax=TRUE;
   if(SCIPgetBoolParam(scip,"constraints/linear/checkrelmaxabs",&relmax)!=SCIP_OKAY || relmax)
   { d.epiok=false; d.epireason="checkrelmaxabs"; }
   return d;
}
struct Structure
{
   Data d;
   Work* work;
   std::vector<std::set<int>> incidence;
   std::set<int> used,roles;
   Coeffs cost;
   std::vector<Block> blocks;
   std::vector<int> items,attrrows;
   int K=0;
   long long optionentries=0;
   Structure(Data input, Work& budget) : d(std::move(input)), work(&budget), cost(d.linear)
   {
      incidence.resize(d.vars.size());
      for(int i=0;i<(int)d.rows.size();++i)
      {
         work->charge(d.rows[i].a.size()+1);
         for(auto& p:d.rows[i].a) incidence[p.first].insert(i);
      }
      recognize();
   }
   int find(Coeffs a,bool eq,Q rhs) const
   {
      Row r=row(a,eq,rhs);
      if(r.a.empty()) return -1;
      int v=r.a.begin()->first;
      for(int i:incidence[v])
         if(d.rows[i].a==r.a && d.rows[i].eq==eq && d.rows[i].rhs==r.rhs) return i;
      return -1;
   }
   void take(Coeffs a,bool eq,Q rhs) { int i=find(a,eq,rhs); require(i>=0); used.insert(i); }
   void role(int v) { require(roles.insert(v).second); }
   Q linear(int v) { Q c=get(cost,v); cost.erase(v); return c; }
   bool allowed(int v,int value) const { return d.lb[v]<=value && d.ub[v]>=value; }
   void zero(int v) { require(d.lb[v]==0); }
   std::vector<Product> triplets(int z) const
   {
      std::vector<Product> found;
      for(int i:incidence[z])
      {
         auto& r=d.rows[i]; auto& a=r.a; work->charge(a.size()+1);
         if(r.eq || r.rhs!=0 || a.size()!=2 || get(a,z)>=0) continue;
         int w=a.begin()->first==z ? a.rbegin()->first:a.begin()->first;
         if(get(a,w)!=1 || d.binaries.count(w)) continue;
         Q M=-get(a,z);
         for(int ei:incidence[w])
         {
            auto& e=d.rows[ei]; work->charge(e.a.size()+1);
            if(!e.eq || e.rhs!=0 || e.a.size()!=3) continue;
            for(auto& p:e.a)
            {
               int P=p.first; if(P==w || p.second!=-get(e.a,w)) continue;
               int wp=-1; for(auto& q:e.a) if(q.first!=P && q.first!=w) wp=q.first;
               if(get(e.a,wp)==get(e.a,w) && find({{wp,1},{z,M}},false,M)>=0) found.push_back({P,z,w,wp,M});
            }
         }
      }
      return found;
   }
   int product(Block& b,int P,int z,const std::map<int,std::vector<Product>>& pp)
   {
      std::vector<Product> matches;
      work->charge(pp.at(z).size()+1);
      for(auto& p:pp.at(z)) if(p.P==P) matches.push_back(p);
      require(matches.size()==1); auto p=matches[0];
      take({{p.w,1},{p.wp,1},{P,-1}},true,0);
      take({{p.w,1},{z,-p.M}},false,0); take({{p.wp,1},{z,p.M}},false,p.M);
      for(int v:{p.w,p.wp}) { role(v); zero(v); require(linear(v)==0); }
      b.products.push_back(p); return p.w;
   }
   void recognize()
   {
      std::vector<Coeffs> assignment; std::set<int> zall;
      for(int i=0;i<(int)d.rows.size();++i)
      {
         auto& r=d.rows[i]; work->charge(r.a.size()+1); bool ok=r.eq && r.rhs==1 && !r.a.empty();
         for(auto& p:r.a) if(!d.binaries.count(p.first) || p.second!=1) ok=false;
         if(ok)
         {
            assignment.push_back(r.a); used.insert(i);
            for(auto& p:r.a) require(zall.insert(p.first).second);
         }
      }
      require(!assignment.empty()); K=(int)assignment.size();
      std::map<int,int> links; std::set<int> ys;
      for(int z:zall)
      {
         std::vector<int> choices;
         for(int i:incidence[z])
         {
            auto& r=d.rows[i]; work->charge(r.a.size()+1);
            if(!r.eq && r.rhs==0 && r.a.size()==2 && get(r.a,z)==1)
               for(auto& p:r.a)
                  if(p.first!=z && p.second==-1 && d.binaries.count(p.first) && !zall.count(p.first)) choices.push_back(p.first);
         }
         require(choices.size()==1); links[z]=choices[0]; ys.insert(choices[0]);
         take({{z,1},{choices[0],-1}},false,0); role(z);
      }
      std::vector<int> attributeRows;
      for(auto& a:assignment)
      {
         std::vector<std::pair<int,int>> matches;
         for(auto& sq:d.roots)
         {
            work->charge();
            for(int i:incidence[sq.first])
            {
               auto& r=d.rows[i]; work->charge(r.a.size()+a.size()+1); bool ok=!r.eq && r.rhs==0 && get(r.a,sq.first)==-1;
               for(auto& p:a) if(!r.a.count(p.first)) ok=false;
               if(ok) matches.push_back({sq.first,i});
            }
         }
         if(!matches.empty())
         {
            require(matches.size()==1); items.push_back(matches[0].first); attributeRows.push_back(matches[0].second);
         }
      }
      require(items.empty() || (int)items.size()==K);
      attrrows=attributeRows;
      for(int k=0;k<(int)items.size();++k)
      {
         int v=items[k]; role(v); require(linear(v)==0 && d.lb[v]>=-d.roots.at(v).second);
         used.insert(attributeRows[k]);
      }
      for(int y:ys)
      {
         work->charge(); Block b; b.y=y; role(y); Q fixed=linear(y); Coeffs base;
         for(int k=0;k<K;++k)
            for(auto& p:assignment[k]) if(links[p.first]==y)
            { require(!b.z.count(k)); b.z[k]=p.first; base[k]=linear(p.first); }
         for(int i:incidence[y])
         {
            auto& r=d.rows[i]; work->charge(r.a.size()+1);
            if(!r.eq || r.rhs!=0) continue;
            bool ok=r.a.size()>1;
            for(auto& p:r.a)
               if(p.first!=y && (!d.binaries.count(p.first) || zall.count(p.first) || ys.count(p.first) || p.second!=-get(r.a,y))) ok=false;
            if(ok)
            {
               require(b.suppliers.empty()); used.insert(i);
               for(auto& p:r.a) if(p.first!=y) { b.suppliers.push_back(p.first); role(p.first); }
            }
         }
         if(b.suppliers.empty()) b.suppliers.push_back(-1);
         std::map<int,std::vector<Product>> pp; Coeffs tw;
         for(auto& p:b.z) pp[p.second.convert_to<int>()]=triplets(p.second.convert_to<int>());
         if(!items.empty())
         {
            for(auto& p:b.z)
            {
               int k=p.first,z=p.second.convert_to<int>(); auto& a=d.rows[attributeRows[k]].a;
               b.travel[k]=get(a,z); require(b.travel[k]>=0);
               std::vector<Product> matches;
               for(auto& t:pp[z]) if(get(a,t.w)==1) matches.push_back(t);
               require(matches.size()==1); int P=matches[0].P;
               if(b.ell<0) { b.ell=P; role(P); require(d.lb[P]>=0 && d.ub[P]<Q(1e20) && linear(P)==0); }
               require(P==b.ell); tw[k]=product(b,P,z,pp);
            }
         }
         struct Match { int s,ri,kind; Coeffs a; };
         std::vector<Match> matches;
         for(auto& sq:d.roots)
         {
            work->charge(items.size()+1);
            int s=sq.first; if(std::find(items.begin(),items.end(),s)!=items.end()) continue;
            for(int i:incidence[s])
            {
               auto& r=d.rows[i]; work->charge(r.a.size()+4*b.z.size()+2*tw.size()+1); if(!r.eq || r.rhs!=0) continue;
               Coeffs a=r.a; Q scale=get(a,s); for(auto& p:a) p.second/=scale;
               if(items.empty())
               {
                  bool ok=a.size()==b.z.size()+1;
                  for(auto& p:b.z) if(!a.count(p.second.convert_to<int>()) || get(a,p.second.convert_to<int>())>0) ok=false;
                  if(ok) matches.push_back({s,i,0,a});
               }
               else
               {
                  bool flow=true;
                  for(auto& p:tw) if(!a.count(p.second.convert_to<int>())) flow=false;
                  if(flow) matches.push_back({s,i,2,a});
                  else
                  {
                     bool prod=false;
                     for(auto& zz:pp) for(auto& t:zz.second) if(t.P!=b.ell && a.count(t.w)) prod=true;
                     if(prod) matches.push_back({s,i,1,a});
                  }
               }
            }
         }
         require(matches.size()==1); auto match=matches[0]; b.s=match.s; auto ag=match.a;
         role(b.s); zero(b.s); require(linear(b.s)==0); used.insert(match.ri);
         b.kind=match.kind; b.aggrow=match.ri;
         Coeffs weights,lead;
         std::map<std::pair<int,int>,Q> transport;
         if(match.kind==0)
         {
            require(b.suppliers.size()==1 && b.suppliers[0]<0);
            for(auto& p:b.z) weights[p.first]=-get(ag,p.second.convert_to<int>());
            lead[-1]=0;
         }
         else if(match.kind==1)
         {
            std::set<int> possible;
            for(auto& zz:pp) for(auto& t:zz.second) if(t.P!=b.ell && ag.count(t.w)) possible.insert(t.P);
            require(possible.size()==1); b.net=*possible.begin(); role(b.net); require(d.lb[b.net]>=0 && linear(b.net)==0);
            Coeffs expected{{b.s,1}};
            for(auto& p:b.z)
            {
               int w=product(b,b.net,p.second.convert_to<int>(),pp);
               weights[p.first]=-get(ag,w); expected[w]=-weights[p.first];
            }
            require(row(expected,true,0).a==row(ag,true,0).a);
            for(int i:incidence[b.net])
            {
               auto& r=d.rows[i]; work->charge(r.a.size()+b.suppliers.size()+1); bool ok=!r.eq && r.rhs==0 && get(r.a,b.net)==-1 && get(r.a,b.ell)==-1 && r.a.size()==b.suppliers.size()+2;
               for(int x:b.suppliers) if(!r.a.count(x) || get(r.a,x)<0) ok=false;
               if(ok) { require(lead.empty()); for(int x:b.suppliers) lead[x]=get(r.a,x); used.insert(i); b.leadrow=i; }
            }
            require(!lead.empty());
            for(int x:b.suppliers) for(auto& p:b.z)
            {
               int k=p.first,z=p.second.convert_to<int>(); std::vector<int> aa;
               for(int i:incidence[z])
               {
                  auto& r=d.rows[i]; work->charge(r.a.size()+1);
                  if(!r.eq && r.rhs==1 && r.a.size()==3 && get(r.a,z)==1 && get(r.a,x)==1)
                     for(auto& v:r.a) if(v.first!=z && v.first!=x && v.second==-1) aa.push_back(v.first);
               }
               require(aa.size()==1); int v=aa[0]; role(v); zero(v); require(d.ub[v]==1);
               take({{v,1},{x,-1}},false,0); take({{v,1},{z,-1}},false,0); take({{x,1},{z,1},{v,-1}},false,1);
               transport[{x,k}]=linear(v); b.ands.push_back({v,x,k});
            }
         }
         else
         {
            for(auto& p:tw) weights[p.first]=get(ag,p.second.convert_to<int>());
            struct System { std::map<int,int> mapping; Coeffs weights; FlowSystem rows; };
            std::vector<System> systems;
            int firstz=b.z.begin()->second.convert_to<int>();
            for(int i:incidence[firstz])
            {
               auto& r=d.rows[i]; work->charge(r.a.size()+4*b.z.size()+2*tw.size()+1); if(!r.eq || r.rhs!=0) continue;
               bool ok=true; std::set<int> zz; for(auto& p:b.z) { int z=p.second.convert_to<int>(); zz.insert(z); if(!r.a.count(z)) ok=false; }
               if(!ok) continue;
               std::vector<int> ff; for(auto& p:r.a) if(!zz.count(p.first)) ff.push_back(p.first);
               if(ff.size()!=b.suppliers.size()+1) continue;
               Q scale=get(r.a,ff[0]); Coeffs a=r.a; for(auto& p:a) p.second/=scale;
               for(int v:ff) if(get(a,v)!=1) ok=false;
               for(int z:zz) if(get(a,z)>0) ok=false;
               if(!ok) continue;
               System system; std::vector<int> slack; system.rows.balance=i; system.rows.scale=scale;
               for(int v:ff)
               {
                  std::vector<std::pair<int,int>> found;
                  for(int x:b.suppliers) for(int ii:incidence[v])
                  {
                     auto& rr=d.rows[ii]; work->charge(rr.a.size()+1);
                     if(!rr.eq && rr.rhs==0 && rr.a.size()==2 && get(rr.a,v)==1 && get(rr.a,x)<0) found.push_back({x,ii});
                  }
                  if(found.empty()) slack.push_back(v);
                  else { require(found.size()==1 && !system.mapping.count(found[0].first)); system.mapping[found[0].first]=v; used.insert(found[0].second); system.rows.bigm[found[0].first]=found[0].second; }
               }
               require(system.mapping.size()==b.suppliers.size() && slack.size()==1);
               int sv=slack[0]; std::vector<int> caps;
               for(int ii:incidence[sv])
               { auto& rr=d.rows[ii]; if(!rr.eq && rr.a.size()==2 && get(rr.a,sv)==1 && get(rr.a,y)==rr.rhs && rr.rhs>=0) caps.push_back(ii); }
               require(caps.size()==1); used.insert(caps[0]); used.insert(i);
               system.rows.slack=sv; system.rows.cap=caps[0];
               for(auto& p:b.z) system.weights[p.first]=-get(a,p.second.convert_to<int>());
               for(int v:ff) { role(v); zero(v); if(v==sv) require(linear(v)==0); }
               for(auto& p:system.mapping)
               {
                  int x=p.first,v=p.second; Q c=linear(v); b.flows.push_back({v,x,system.weights,(int)systems.size()});
                  for(auto& k:b.z) transport[{x,k.first}]+=c*system.weights[k.first];
               }
               system.rows.mapping=system.mapping; system.rows.weights=system.weights;
               b.systems.push_back(system.rows); systems.push_back(system);
            }
            require(systems.size()==2); std::vector<System> variance;
            for(auto& system:systems)
            { bool ok=true; for(auto& p:system.mapping) if(!ag.count(p.second)) ok=false; if(ok) variance.push_back(system); }
            require(variance.size()==1 && variance[0].weights==weights); auto& system=variance[0];
            for(int v=0;v<(int)systems.size();++v) if(systems[v].mapping==system.mapping) b.variance=v;
            Coeffs expected{{b.s,1}};
            for(auto& p:tw) expected[p.second.convert_to<int>()]=weights[p.first];
            for(auto& p:system.mapping) { lead[p.first]=-get(ag,p.second); require(lead[p.first]>=0); expected[p.second]=-lead[p.first]; }
            require(row(expected,true,0).a==row(ag,true,0).a);
         }
         for(auto& p:weights) require(p.second>=0);
         b.sigma=weights; b.lead=lead;
         Coeffs effective;
         for(auto& p:b.products)
         {
            if(!effective.count(p.P)) effective[p.P]=d.ub[p.P];
            effective[p.P]=std::min(effective[p.P],p.M);
         }
         for(auto& p:b.products) require(d.lb[p.P]<=effective[p.P] && d.ub[p.w]>=effective[p.P] && d.ub[p.wp]>=effective[p.P]);
         for(int x:b.suppliers)
         {
            Q suppliercost=x<0 ? Q(0):linear(x);
            if(!allowed(y,1) || (x>=0 && !allowed(x,1))) continue;
            bool available=true;
            for(int other:b.suppliers) if(other>=0 && other!=x && !allowed(other,0)) available=false;
            if(!available) continue;
            work->charge(b.z.size()+b.products.size()+1);
            Q T=lead[x]; std::vector<std::pair<Q,Q>> ends;
            if(b.ell<0) ends.push_back({0,1});
            else if(b.net>=0)
            {
               Q a=std::max(d.lb[b.ell],Q(T-effective[b.net]));
               Q bb=std::min(effective[b.ell],std::max(a,Q(T-d.lb[b.net])));
               if(a<=bb) { ends.push_back({a,std::max(d.lb[b.net],Q(T-a))}); if(a!=bb) ends.push_back({bb,std::max(d.lb[b.net],Q(T-bb))}); }
            }
            else
            {
               Q a=d.lb[b.ell],bb=std::min(effective[b.ell],T);
               if(a>bb) ends.push_back({a,0});
               else { ends.push_back({a,T-a}); if(a!=bb) ends.push_back({bb,T-bb}); }
            }
            for(auto& end:ends)
            {
               optionentries+=(long long)b.z.size();
               if(optionentries>1000000) throw Refuse("option-storage");
               Option o; o.supplier=x; o.ell=end.first; o.nu=end.second; o.fixed=fixed+suppliercost;
               bool valid=true;
               for(auto& p:b.z)
               {
                  int k=p.first,z=p.second.convert_to<int>();
                  if(!allowed(z,1) || (match.kind==2 && o.ell>T && weights[k]>0)) { if(!allowed(z,0)) valid=false; continue; }
                  Q low=base[k]+transport[{x,k}], high=low;
                  if(b.ell>=0)
                  {
                     int item=items[k]; Q attribute=o.ell+b.travel[k];
                     require(d.lb[item]<=attribute && d.ub[item]>=attribute);
                     auto rr=root(d.roots.at(item).second+attribute); Q c=d.roots.at(item).first;
                     low+=c*rr.first; high+=c*rr.second;
                  }
                  o.alpha[k]={low,high}; o.weights[k]=o.nu*weights[k];
               }
               if(valid) b.options.push_back(o);
            }
         }
         b.closed=allowed(y,0);
         for(auto& p:b.z) if(!allowed(p.second.convert_to<int>(),0)) b.closed=false;
         for(int x:b.suppliers) if(x>=0 && !allowed(x,0)) b.closed=false;
         if(b.closed) { auto rr=root(d.roots.at(b.s).second); b.closedcost={d.roots.at(b.s).first*rr.first,d.roots.at(b.s).first*rr.second}; }
         require(b.closed || !b.options.empty()); blocks.push_back(b);
      }
      for(int k=0;k<(int)items.size();++k)
      {
         Coeffs expected{{items[k],-1}};
         for(auto& b:blocks) if(b.z.count(k))
         {
            int z=b.z.at(k).convert_to<int>(); expected[z]=b.travel.at(k);
            work->charge(b.products.size()+1);
            for(auto& p:b.products) if(p.P==b.ell && p.z==z) expected[p.w]=1;
         }
         require(row(expected,false,0).a==d.rows[attributeRows[k]].a);
      }
      Coeffs open; for(int y:ys) open[y]=-1;
      int i=find(open,false,-1); if(i>=0) used.insert(i);
      require(used.size()==d.rows.size() && cost.empty());
      std::set<int> expectedroots(items.begin(),items.end());
      for(auto& b:blocks) expectedroots.insert(b.s);
      require(expectedroots.size()==d.roots.size());
      for(auto& p:d.roots) require(expectedroots.count(p.first));
      std::set<int> allowedbinary=zall;
      allowedbinary.insert(ys.begin(),ys.end());
      for(auto& b:blocks) for(int x:b.suppliers) if(x>=0) allowedbinary.insert(x);
      for(int v:d.binaries) require(allowedbinary.count(v));
      roles.insert(d.carrier);
      for(int v=0;v<(int)d.vars.size();++v) if(d.lb[v]==d.ub[v]) roles.insert(v);
      require(roles.size()==d.vars.size());
   }
   std::pair<Q,std::vector<int>> price(const Block& b,const Option& o,const std::vector<Q>& prices)
   {
      Coeffs aa; std::vector<int> order,chosen,bestset; Q av=o.fixed,bv=0;
      for(auto& p:o.alpha)
      {
         int k=p.first; aa[k]=p.second.first-prices[k];
         if(!allowed(b.z.at(k).convert_to<int>(),0)) { chosen.push_back(k); av+=aa[k]; bv+=o.weights.at(k); }
         else if(aa[k]<0) order.push_back(k);
      }
      std::sort(order.begin(),order.end(),[&](int k,int l) {
         work->charge();
         Q bk=o.weights.at(k),bl=o.weights.at(l);
         if(bk==0 || bl==0) return bk!=bl ? bk==0:k<l;
         Q cross=exact(aa[k]*bl-aa[l]*bk); return cross!=0 ? cross<0:k<l;
      });
      Q q=d.roots.at(b.s).first,eps=d.roots.at(b.s).second;
      Q best=av+q*root(eps+bv).first; bestset=chosen;
      for(int k:order)
      {
         work->charge(); av=exact(av+aa[k]); bv=exact(bv+o.weights.at(k)); chosen.push_back(k);
         Q value=av+q*root(eps+bv).first;
         if(value<best) { best=value; bestset=chosen; }
      }
      std::sort(bestset.begin(),bestset.end()); return {best,bestset};
   }
   Q certify(const std::vector<double>& prices)
   {
      std::vector<Q> lam; Q value=d.constant;
      for(double v:prices) { require(std::isfinite(v)); lam.push_back(Q(v)); value+=Q(v); }
      for(auto& b:blocks)
      {
         work->charge();
         Q best; bool found=false;
         if(b.closed) { best=b.closedcost.first; found=true; }
         for(auto& o:b.options) { auto p=price(b,o,lam); if(!found || p.first<best) best=p.first; found=true; }
         require(found); value=exact(value+best);
      }
      return value;
   }
};
// sup over A >= m of sqrt(A) - sqrt(max(0,A-delta)), as an exact upper bound.
static Q rootLoss(const Q& m,const Q& delta)
{
   require(m>=0 && delta>=0);
   if(delta<=m) return exact(root(m).second-root(m-delta).first);
   return root(delta).second;
}
/** Paid-bound allowance (numerical-safety section, Lemma "rounding").
 *
 * Let x be accepted. Rounding its binaries gives an exact 0/1 point: every
 * all-binary row with integer data keeps a positive rounding margin, so the
 * assignment, opening and supplier rows hold exactly and the rounded binaries
 * are a pattern p_j of every block, with one block per item. The prices then
 * cancel, L(lambda) <= c + sum_j C_j(p_j), for every lambda.
 *
 * It remains to bound f(x) >= c + sum_j C_j(p_j) - allowance. Each derived
 * quantity of a block deviates from its exact completion at the rounded
 * binaries by at most the deltas computed here, from the row allowances, the
 * bound allowances and iota: an AND variable from x z, a product w from P z,
 * a flow from its assigned total, the aggregate from nu(ell) sigma(S), an
 * item attribute from ell + t. The accepted service time lies within e of
 * the exact interval [a, ub]; clamping it there costs at most e in each
 * attribute and e sigma in the aggregate, and on the exact interval the
 * endpoint lemma applies. Linear costs lose |c| delta, square roots lose
 * q rootLoss(min argument, delta). The epigraph row and fixed objective
 * variables add their own allowances. The result is independent of lambda.
 */
static Q allowance(const Structure& s)
{
   const Data& d=s.d; Work& work=*s.work;
   if(!d.epiok) throw Refuse("epigraph-"+d.epireason);
   require(powPlatform());
   auto X=box(d,work);
   std::vector<Q> eps(d.rows.size());
   for(int i=0;i<(int)d.rows.size();++i)
   {
      auto& r=d.rows[i]; Q sum=0; work.charge(r.a.size()+1);
      for(auto& p:r.a) sum+=absq(p.second)*X[p.first];
      eps[i]=ceilq(relative(d,r.rhs)+gammaN((long long)r.a.size())*sum+Q((long long)r.a.size())*tiny);
   }
   auto rowOf=[&](Coeffs a,bool eq,Q rhs) { int i=s.find(a,eq,rhs); require(i>=0); return eps[i]; };
   auto lower=[&](int v) { require(finite(d,d.lb[v])); return relative(d,d.lb[v]); };
   auto upper=[&](int v) { require(finite(d,d.ub[v])); return relative(d,d.ub[v]); };
   Q bx=0; for(int v:d.binaries) bx=std::max(bx,X[v]);
   Q iota=ceilq(d.tau*(1+2*unit)+unit*(bx+1));
   // Rounding margins of every all-binary row (Lemma "rounding"). The
   // recognized ones (assignment, opening, supplier) may be stored with any
   // common scale c, so their residuals at 0/1 points lie in c Z.
   for(int i=0;i<(int)d.rows.size();++i)
   {
      auto& r=d.rows[i]; bool binary=!r.a.empty(); Q shift=0;
      for(auto& p:r.a) { if(!d.binaries.count(p.first)) binary=false; shift+=absq(p.second)*iota; }
      if(!binary) continue;
      Q c=absq(r.a.begin()->second);
      for(auto& p:r.a) require(absq(p.second)==c);
      require(denominator(Q(r.rhs/c))==1 && c-eps[i]-shift>0);
   }
   Q total=0;
   // Products w = P z: |w - P zhat| <= delta, and P <= M + rowsum.
   auto productDelta=[&](const Product& p) {
      Q e1=rowOf({{p.w,1},{p.z,-p.M}},false,0), e2=rowOf({{p.wp,1},{p.z,p.M}},false,p.M), e3=rowOf({{p.w,1},{p.wp,1},{p.P,-1}},true,0);
      return std::make_pair(std::max({exact(p.M*iota+e2+e3),exact(lower(p.wp)+e3),exact(p.M*iota+e1),lower(p.w)}),exact(e1+e2+e3));
   };
   auto productOf=[&](const Block& b,int P,int z)->const Product& {
      for(auto& p:b.products) if(p.P==P && p.z==z) return p;
      throw Refuse("allowance-product");
   };
   // Extension e of the exact interval of P's effective upper bound.
   auto extension=[&](const Block& b,int P) {
      Q e=finite(d,d.ub[P]) ? upper(P):Q(0);
      for(auto& p:b.products) if(p.P==P) e=std::max(e,productDelta(p).second);
      return e;
   };
   auto effective=[&](const Block& b,int P) {
      Q eff=d.ub[P]; for(auto& p:b.products) if(p.P==P) eff=std::min(eff,p.M); return eff;
   };
   std::vector<Q> blockExtension(s.blocks.size(),0);
   for(int j=0;j<(int)s.blocks.size();++j)
   {
      auto& b=s.blocks[j]; work.charge(b.z.size()+b.products.size()+b.flows.size()+1);
      // Binary costs.
      Q loss=absq(get(d.linear,b.y));
      for(int x:b.suppliers) if(x>=0) loss+=absq(get(d.linear,x));
      for(auto& p:b.z) loss+=absq(get(d.linear,p.second.convert_to<int>()));
      loss*=iota;
      // AND variables v = x z.
      for(auto& a:b.ands)
      {
         int z=b.z.at(a.k).convert_to<int>();
         Q e1=rowOf({{a.v,1},{a.x,-1}},false,0), e2=rowOf({{a.v,1},{z,-1}},false,0), e3=rowOf({{a.x,1},{z,1},{a.v,-1}},false,1);
         Q delta=std::max({exact(2*iota+e3),exact(iota+e1),exact(iota+e2),lower(a.v),upper(a.v)});
         loss+=absq(get(d.linear,a.v))*delta;
      }
      // Flows: one bound per system covers selected and unselected flows.
      std::vector<Q> systemDelta;
      for(auto& f:b.systems)
      {
         require(f.balance>=0 && f.cap>=0 && f.scale!=0);
         Q delta=eps[f.balance]/absq(f.scale);
         for(auto& w:f.weights) delta+=absq(w.second)*iota;
         for(auto& m:f.mapping)
         {
            int v=m.second,i=f.bigm.at(m.first); Q M=-get(d.rows[i].a,m.first); require(M>=0);
            delta+=std::max(exact(M*iota+eps[i]),lower(v));
         }
         Q c=d.rows[f.cap].rhs; require(c>=0);
         delta+=std::max(exact(c*iota+eps[f.cap]),lower(f.slack));
         systemDelta.push_back(exact(delta));
      }
      for(auto& f:b.flows) loss+=absq(get(d.linear,f.v))*systemDelta.at(f.system);
      // Service-time extension and aggregate deviation.
      Q e=0,delta=0,sigma=0; for(auto& p:b.sigma) sigma+=p.second;
      Q aggregate=eps.at(b.aggrow)/absq(get(d.rows[b.aggrow].a,b.s));
      if(b.kind==0)
      {
         for(auto& p:b.sigma) delta+=p.second*iota;
         delta+=aggregate;
      }
      else if(b.kind==1)
      {
         require(b.leadrow>=0 && b.ell>=0 && b.net>=0);
         Q lead=eps[b.leadrow]; for(auto& p:b.lead) lead+=p.second*iota;
         Q dn=std::max(lower(b.net),exact(lead));
         e=std::max(lower(b.ell),exact(extension(b,b.net)+lead));
         e=std::max(e,extension(b,b.ell));
         for(auto& p:b.sigma)
         {
            auto& u=productOf(b,b.net,b.z.at(p.first).convert_to<int>());
            delta+=p.second*(e+dn+productDelta(u).first);
         }
         delta+=aggregate;
         // Every available supplier needs a nonempty exact interval [a,ub].
         for(int x:b.suppliers) if(x>=0 && s.allowed(x,1))
            require(std::max(d.lb[b.ell],Q(b.lead.at(x)-effective(b,b.net)))<=effective(b,b.ell));
      }
      else
      {
         require(b.kind==2 && b.ell>=0 && b.variance>=0);
         e=std::max(lower(b.ell),extension(b,b.ell));
         auto& v=b.systems.at(b.variance); Q T=0,spread=0;
         for(auto& p:b.lead) { T=std::max(T,p.second); spread+=p.second*lower(v.mapping.at(p.first)); }
         delta=T*systemDelta.at(b.variance)+spread+aggregate+e*sigma+lower(b.s);
         for(auto& p:b.sigma) delta+=p.second*productDelta(productOf(b,b.ell,b.z.at(p.first).convert_to<int>())).first;
         // A supplier whose lead time lies below the service floor has
         // zero-variance options only; accepted points need not round there.
         for(int x:b.suppliers) if(x>=0 && s.allowed(x,1)) require(d.lb[b.ell]<=b.lead.at(x));
      }
      blockExtension[j]=e;
      auto& root=d.roots.at(b.s);
      loss+=root.first*rootLoss(root.second,exact(delta));
      total+=exact(loss);
   }
   // Item attributes a_k >= ell + t - delta_k.
   for(int k=0;k<(int)s.items.size();++k)
   {
      Q delta=eps.at(s.attrrows.at(k)),e=0,m=-1;
      auto& root=d.roots.at(s.items[k]);
      for(int j=0;j<(int)s.blocks.size();++j)
      {
         auto& b=s.blocks[j]; if(!b.z.count(k)) continue;
         int z=b.z.at(k).convert_to<int>();
         delta+=b.travel.at(k)*iota+productDelta(productOf(b,b.ell,z)).first;
         e=std::max(e,blockExtension[j]);
         Q floor=root.second+d.lb[b.ell]+b.travel.at(k);
         if(m<0 || floor<m) m=floor;
      }
      total+=root.first*rootLoss(std::max(Q(0),m),exact(delta+e));
   }
   // Fixed objective variables, then the epigraph row (absolute check).
   for(auto& t:d.fixedterms) total+=absq(t.first)*relative(d,t.second);
   Q absolute=d.tau/(1-unit), w=d.epirmax+absq(d.epirhs)+absolute+d.epie0;
   total+=absolute+d.epie0+d.epikappa/(1-d.epikappa)*w;
   return exact(total);
}
/** The paid bound for a certified D: D less the allowance and the error of
 * SCIP's objective evaluation, gammaN(|P| + 2 sum|c_j| X_j + 2|offset|). */
static Q paidBound(const Structure& s,const Q& D,const Q& allowed)
{
   auto X=box(s.d,*s.work);
   Q P=D-allowed, MB=0;
   for(auto& t:s.d.objective) if(t.first!=s.d.carrier) MB+=absq(t.second)*X[t.first];
   return exact(P-gammaN(4*(long long)s.d.vars.size()+16)*(absq(P)+2*MB+2*absq(s.d.offset)));
}
struct Pattern { int block,option; std::vector<int> items; double cost; };
struct MasterResult
{
   Q lower;
   std::vector<double> prices;
   std::vector<Pattern> witness;
   int iterations=0,columns=0;
   std::string stop="iterations";
   bool phaseoneused=false;
};
static void lpicall(SCIP_RETCODE code) { if(code!=SCIP_OKAY) throw Refuse("master-error"); }
static MasterResult master(Structure& s, int maxiterations=1000)
{
   struct LP { SCIP_LPI* p=nullptr; ~LP() { if(p) (void)SCIPlpiFree(&p); } } lp;
   lpicall(SCIPlpiCreate(&lp.p,nullptr,"facility-patterns",SCIP_OBJSEN_MINIMIZE));
   // SoPlex is single-threaded and does not expose the THREADS parameter.
   if(std::string(SCIPlpiGetSolverName()).find("SoPlex")==std::string::npos)
      lpicall(SCIPlpiSetIntpar(lp.p,SCIP_LPPAR_THREADS,1));
   lpicall(SCIPlpiSetIntpar(lp.p,SCIP_LPPAR_LPITLIM,1000000));
   int J=(int)s.blocks.size(),K=s.K;
   std::vector<double> sides(J+K,1);
   // Rows only: the LP is empty and already minimizes, and SCIPlpiLoadColLP
   // requires non-null column arrays even for zero columns.
   lpicall(SCIPlpiAddRows(lp.p,J+K,sides.data(),sides.data(),nullptr,0,nullptr,nullptr,nullptr));
   std::vector<Pattern> cols; std::set<std::tuple<int,int,std::vector<int>>> seen;
   auto add=[&](int j,int oi,std::vector<int> S) {
      std::sort(S.begin(),S.end());
      if(!seen.insert({j,oi,S}).second) return;
      if(cols.size()>=100000) throw Refuse("columns");
      auto& b=s.blocks[j]; double c;
      if(oi<0) c=b.closedcost.first.convert_to<double>();
      else
      {
         auto& o=b.options[oi]; Q av=o.fixed,bv=s.d.roots.at(b.s).second;
         for(int k:S) { av+=o.alpha.at(k).first; bv+=o.weights.at(k); }
         c=av.convert_to<double>()+s.d.roots.at(b.s).first.convert_to<double>()*std::sqrt(bv.convert_to<double>());
      }
      require(std::isfinite(c));
      cols.push_back({j,oi,S,c});
   };
   for(int j=0;j<J;++j)
   {
      auto& b=s.blocks[j]; if(b.closed) add(j,-1,{});
      for(int oi=0;oi<(int)b.options.size();++oi)
      {
         std::vector<int> all,forced;
         for(auto& p:b.options[oi].alpha) { all.push_back(p.first); if(!s.allowed(b.z.at(p.first).convert_to<int>(),0)) forced.push_back(p.first); }
         add(j,oi,all); add(j,oi,forced);
      }
   }
   MasterResult result; result.prices.assign(K,0); result.lower=s.certify(result.prices);
   int loaded=0,artificialbase=-1; bool phaseone=false;
   auto realid=[&](int i) { return i+(artificialbase>=0 && i>=artificialbase ? J+K:0); };
   auto finalend=s.work->end; auto finalvisits=s.work->maxvisits;
   struct Restore { Work* w; std::chrono::steady_clock::time_point end; long long visits;
      ~Restore() { w->end=end; w->maxvisits=visits; } } restore{s.work,finalend,finalvisits};
   auto now=std::chrono::steady_clock::now();
   s.work->end=now+(finalend-now)*3/5;
   s.work->maxvisits=s.work->visits+(finalvisits-s.work->visits)*3/5;
   std::vector<double> checkpoint=result.prices;
   double checkpointscore=down(result.lower);
   try { for(int iteration=0;iteration<maxiterations;++iteration)
   {
      s.work->charge(); result.iterations=iteration+1;
      std::vector<double> obj,lo,hi,val; std::vector<int> beg,ind;
      for(int i=loaded;i<(int)cols.size();++i)
      {
         auto& c=cols[i]; obj.push_back(phaseone ? 0:c.cost); lo.push_back(0); hi.push_back(SCIPlpiInfinity(lp.p));
         beg.push_back((int)ind.size()); ind.push_back(c.block); val.push_back(1);
         for(int k:c.items) { ind.push_back(J+k); val.push_back(1); }
      }
      if(!obj.empty())
         lpicall(SCIPlpiAddCols(lp.p,(int)obj.size(),obj.data(),lo.data(),hi.data(),nullptr,(int)ind.size(),beg.data(),ind.data(),val.data()));
      loaded=(int)cols.size();
      double remaining=std::chrono::duration<double>(s.work->end-std::chrono::steady_clock::now()).count();
      lpicall(SCIPlpiSetRealpar(lp.p,SCIP_LPPAR_LPTILIM,std::max(0.001,remaining)));
      lpicall(SCIPlpiSolveDual(lp.p));
      if(!SCIPlpiIsOptimal(lp.p))
      {
         if(iteration==0 && SCIPlpiIsPrimalInfeasible(lp.p))
         {
            artificialbase=loaded; phaseone=true; result.phaseoneused=true;
            std::vector<int> ids(loaded); std::vector<double> zero(loaded,0);
            for(int i=0;i<loaded;++i) ids[i]=i;
            lpicall(SCIPlpiChgObj(lp.p,loaded,ids.data(),zero.data()));
            std::vector<double> one(J+K,1),lb(J+K,0),ub(J+K,SCIPlpiInfinity(lp.p));
            std::vector<int> starts(J+K),rows(J+K);
            for(int i=0;i<J+K;++i) starts[i]=rows[i]=i;
            lpicall(SCIPlpiAddCols(lp.p,J+K,one.data(),lb.data(),ub.data(),nullptr,J+K,starts.data(),rows.data(),one.data()));
            continue;
         }
         result.stop="master-status"; break;
      }
      std::vector<double> primal(cols.size()+(artificialbase>=0 ? J+K:0)),dual(J+K); double objective;
      lpicall(SCIPlpiGetSol(lp.p,&objective,primal.data(),dual.data(),nullptr,nullptr));
      if(phaseone)
      {
         double artificial=0;
         for(int i=0;i<J+K;++i) artificial+=primal[artificialbase+i];
         if(artificial<=1e-7)
         {
            std::vector<int> ids(J+K); std::vector<double> zero(J+K,0);
            for(int i=0;i<J+K;++i) ids[i]=artificialbase+i;
            lpicall(SCIPlpiChgBounds(lp.p,J+K,ids.data(),zero.data(),zero.data()));
            std::vector<int> realids(cols.size()); std::vector<double> costs;
            for(int i=0;i<(int)cols.size();++i) { realids[i]=realid(i); costs.push_back(cols[i].cost); }
            lpicall(SCIPlpiChgObj(lp.p,(int)cols.size(),realids.data(),costs.data()));
            phaseone=false; continue;
         }
         int old=(int)cols.size();
         for(int j=0;j<J;++j)
         {
            auto& b=s.blocks[j];
            for(int oi=0;oi<(int)b.options.size();++oi)
            {
               std::vector<int> selected; double value=0;
               for(auto& p:b.options[oi].alpha)
                  if(dual[J+p.first]>0 || !s.allowed(b.z.at(p.first).convert_to<int>(),0))
                  { selected.push_back(p.first); value-=dual[J+p.first]; }
               s.work->charge((long long)b.options[oi].alpha.size());
               if(value<dual[j]-1e-7) add(j,oi,selected);
            }
         }
         if((int)cols.size()==old) { result.stop="phase-one-refusal"; break; }
         continue;
      }
      for(int k=0;k<K;++k) { require(std::isfinite(dual[J+k])); result.prices[k]=dual[J+k]; }
      std::vector<Pattern> candidate; bool integral=true; std::set<int> selectedblocks;
      for(int i=0;i<(int)cols.size();++i) if(primal[realid(i)]>1e-7)
      {
         if(std::abs(primal[realid(i)]-1)>1e-7 || !selectedblocks.insert(cols[i].block).second) integral=false;
         candidate.push_back(cols[i]);
      }
      if(integral && (int)candidate.size()==J)
      { std::sort(candidate.begin(),candidate.end(),[](const Pattern&a,const Pattern&b){return a.block<b.block;}); result.witness=candidate; }
      int old=(int)cols.size();
      double estimate=down(s.d.constant); for(double p:result.prices) estimate+=p;
      for(int j=0;j<J;++j)
      {
         auto& b=s.blocks[j];
         double blockestimate=b.closed ? down(b.closedcost.first):INFINITY;
         for(int oi=0;oi<(int)b.options.size();++oi)
         {
            auto& o=b.options[oi]; std::map<int,double> aa,bb;
            std::vector<int> order,chosen,bestset; double av=o.fixed.convert_to<double>(),bv=0;
            for(auto& p:o.alpha)
            {
               int k=p.first; aa[k]=p.second.first.convert_to<double>()-result.prices[k]; bb[k]=o.weights.at(k).convert_to<double>();
               if(!s.allowed(b.z.at(k).convert_to<int>(),0)) { chosen.push_back(k); av+=aa[k]; bv+=bb[k]; }
               else if(aa[k]<0) order.push_back(k);
            }
            s.work->charge((long long)aa.size());
            std::sort(order.begin(),order.end(),[&](int k,int l) {
               double rk=bb[k]==0 ? -INFINITY:aa[k]/bb[k],rl=bb[l]==0 ? -INFINITY:aa[l]/bb[l];
               return rk!=rl ? rk<rl:k<l;
            });
            double q=s.d.roots.at(b.s).first.convert_to<double>(),eps=s.d.roots.at(b.s).second.convert_to<double>();
            double best=av+q*std::sqrt(eps+bv); bestset=chosen;
            for(int k:order)
            {
               chosen.push_back(k); av+=aa[k]; bv+=bb[k]; double value=av+q*std::sqrt(eps+bv);
               if(value<best) { best=value; bestset=chosen; }
            }
            blockestimate=std::min(blockestimate,best);
            if(best<dual[j]-1e-7) add(j,oi,bestset);
         }
         estimate+=blockestimate;
      }
      if(std::isfinite(estimate) && estimate>checkpointscore) { checkpoint=result.prices; checkpointscore=estimate; }
      if((int)cols.size()==old) { result.stop="converged"; break; }
   }
   } catch(const Refuse& e) {
      // Stable strings only: e.what() belongs to a temporary exception.
      result.stop=e.what();
   }
   s.work->end=finalend; s.work->maxvisits=finalvisits;
   if(std::string(result.stop)!="converged") result.prices=checkpoint;
   Q checked=result.lower;
   try { checked=s.certify(result.prices); }
   catch(const Refuse&) { result.prices.assign(K,0); result.stop="certificate-cap"; }
   if(checked>=result.lower) result.lower=checked;
   else result.prices.assign(K,0);
   result.columns=(int)cols.size(); return result;
}
struct Witness { std::vector<Q> point; Q lower,upper,submittedlower,submittedupper; };
static Witness witness(Structure& s,const std::vector<Pattern>& patterns)
{
   require(patterns.size()==s.blocks.size()); Witness w; auto& d=s.d;
   w.point.assign(d.vars.size(),Q(0));
   for(int v=0;v<(int)d.vars.size();++v) if(d.lb[v]==d.ub[v]) w.point[v]=d.lb[v];
   for(int j=0;j<(int)s.blocks.size();++j)
   {
      auto& b=s.blocks[j]; auto& p=patterns[j]; require(p.block==j);
      if(p.option<0)
      { if(b.ell>=0) w.point[b.ell]=d.lb[b.ell]; if(b.net>=0) w.point[b.net]=d.lb[b.net]; }
      else
      {
         auto& o=b.options[p.option]; std::set<int> selected(p.items.begin(),p.items.end());
         w.point[b.y]=1; if(o.supplier>=0) w.point[o.supplier]=1;
         if(b.ell>=0) w.point[b.ell]=o.ell; if(b.net>=0) w.point[b.net]=o.nu;
         for(int k:p.items)
         {
            w.point[b.z.at(k).convert_to<int>()]=1; w.point[b.s]+=o.weights.at(k);
            if(!s.items.empty()) w.point[s.items[k]]=o.ell+b.travel.at(k);
         }
         for(auto& f:b.flows) if(f.x==o.supplier) for(int k:p.items) w.point[f.v]+=f.weights.at(k);
         for(auto& a:b.ands) w.point[a.v]=(a.x==o.supplier && selected.count(a.k)) ? 1:0;
      }
      for(auto& p:b.products) { w.point[p.w]=w.point[p.P]*w.point[p.z]; w.point[p.wp]=w.point[p.P]*(1-w.point[p.z]); }
   }
   for(auto& r:d.rows)
   {
      s.work->charge((int)r.a.size()); Q value=0;
      for(auto& p:r.a) value+=p.second*w.point[p.first];
      require(r.eq ? value==r.rhs:value<=r.rhs);
   }
   for(int v=0;v<(int)d.vars.size();++v)
      if(v!=d.carrier) require(d.lb[v]<=w.point[v] && d.ub[v]>=w.point[v]);
   for(int v:d.binaries) require(w.point[v]==0 || w.point[v]==1);
   auto objective=[&](const std::vector<Q>& point) {
      Q low=d.constant,high;
      for(auto& p:d.linear) low+=p.second*point[p.first]; high=low;
      for(auto& p:d.roots) { auto rr=root(p.second.second+point[p.first]); low+=p.second.first*rr.first; high+=p.second.first*rr.second; }
      return std::make_pair(low,high);
   };
   auto exact=objective(w.point); w.lower=exact.first; w.upper=exact.second;
   std::vector<Q> rounded;
   for(auto& v:w.point) rounded.push_back(Q(v.convert_to<double>()));
   auto submitted=objective(rounded); w.submittedlower=submitted.first; w.submittedupper=submitted.second;
   return w;
}
} // namespace facility

// The data type has a name of its own: a second C++ definition of
// SCIP_RelaxData in the program would break the one-definition rule.
namespace {
struct FacilityData
{
   SCIP_Bool enabled=TRUE;
   facility::Structure* structure=nullptr;
   facility::Work work;
   bool attempted=false,valid=false;
   facility::Q bound=0;
   std::vector<double> prices;
   double seconds=0;
   int witnessrefusals=0, duplicatewitnesses=0, rejectedwitnesses=0;
   // Last returned bound for publication diagnostics; the audit maps paid afresh.
   double lastpublished=-SCIP_REAL_MAX;
   bool closed=false; int publications=0;
   // Paid bound in original units, its allowance, the feasibility tolerance
   // the allowance pays for, and guard counters.
   bool paidok=false; facility::Q paid=0,allowed=0; double paidfeastol=0; std::string paidreason;
   int guardrefusals=0,storedadoptionrefusals=0,contractfailures=0;
   // SOLFOUND filter position of the audit, or -1 without a subscription.
   int filterpos=-1;
};
FacilityData* facilityData(SCIP_RELAX* relax)
{
   return reinterpret_cast<FacilityData*>(SCIPrelaxGetData(relax));
}
} // namespace

// The paid bound covers the points that pass SCIP's checks of the original
// model. Presolve can make the presolved checks accept more, so every solution
// stored while the bound is installed must pass the original checks.
static SCIP_Bool facilityAdoption(SCIP* scip,SCIP_SOL* sol,void* ptr)
{
   return SCIPadoptionAcceptedByOriginal(scip,sol,static_cast<FacilityData*>(ptr)->paidfeastol,FALSE);
}
static SCIP_DECL_RELAXINIT(relaxInitFacility)
{
   auto data=facilityData(relax);
   // Reset even when disabled: the switch may be turned on before the root,
   // and no certificate of an earlier problem may reach this one.
   data->attempted=false; data->valid=false; data->paidok=false; data->paidreason.clear(); data->guardrefusals=0; data->contractfailures=0; data->witnessrefusals=0; data->duplicatewitnesses=0; data->rejectedwitnesses=0; data->lastpublished=-SCIP_REAL_MAX; data->closed=false; data->publications=0; data->work.visits=0; data->seconds=0;
   data->storedadoptionrefusals=0;
   if(!data->enabled) return SCIP_OKAY;
   if(SCIPisExact(scip) || SCIPisReoptEnabled(scip) || SCIPgetSubscipDepth(scip)>0) return SCIP_OKAY;
   auto start=std::chrono::steady_clock::now();
   double limit; SCIP_CALL(SCIPgetRealParam(scip,"limits/time",&limit));
   data->work.end=start+std::chrono::duration_cast<std::chrono::steady_clock::duration>(std::chrono::duration<double>(std::min(10.0,0.2*std::max(0.0,limit-SCIPgetSolvingTime(scip)))));
   try { data->structure=new facility::Structure(facility::capture(scip,data->work),data->work); }
   catch(const facility::Refuse& e) { SCIPinfoMessage(scip,nullptr,"[facility-lagrangian] capture=%s\n",e.what()); }
   catch(const std::bad_alloc&) { SCIPinfoMessage(scip,nullptr,"[facility-lagrangian] capture=memory\n"); }
   catch(const std::exception&) { SCIPinfoMessage(scip,nullptr,"[facility-lagrangian] capture=exception\n"); }
   catch(...) { SCIPinfoMessage(scip,nullptr,"[facility-lagrangian] capture=exception\n"); }
   data->seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
   // Capture is measured even if presolve finishes before the first root call.
   SCIPinfoMessage(scip,nullptr,"[feature] name=facility-lagrangian applicable=%d acted=0 seconds=%.9f\n",data->structure!=nullptr,data->seconds);
   data->seconds=0;
   return SCIP_OKAY;
}
static SCIP_DECL_RELAXEXIT(relaxExitFacility)
{
   auto data=facilityData(relax); delete data->structure; data->structure=nullptr;
   SCIPremoveAdoptionCheck(scip,facilityAdoption,data);
   return SCIP_OKAY;
}
static SCIP_DECL_RELAXFREE(relaxFreeFacility)
{
   auto data=facilityData(relax); delete data->structure; delete data; SCIPrelaxSetData(relax,nullptr);
   return SCIP_OKAY;
}
static SCIP_DECL_RELAXEXEC(relaxExecFacility)
{
   using namespace facility;
   auto data=facilityData(relax); *result=SCIP_DIDNOTRUN;
   if(!data->enabled || SCIPgetDepth(scip)!=0) return SCIP_OKAY;
   if(!data->attempted)
   {
      data->attempted=true; auto start=std::chrono::steady_clock::now();
      std::string stop="structure"; bool closing=false,finishattempt=false,witnessbest=false; double gap=-1,incumbentgap=-1,masterseconds=0;
      auto masterstart=start; bool masterrunning=false;
      if(data->structure)
      {
         auto& s=*data->structure;
         double limit; SCIP_CALL(SCIPgetRealParam(scip,"limits/time",&limit));
         double cap=std::min(10.0,0.2*std::max(0.0,limit-SCIPgetSolvingTime(scip)));
         data->work.end=start+std::chrono::duration_cast<std::chrono::steady_clock::duration>(std::chrono::duration<double>(cap));
         try
         {
            // This is a proof on the original model. No transformed bounds
            // or rows enter capture, pricing, or the exact certificate.
            data->prices.assign(s.K,0);
            Q initial=s.certify(data->prices);
            require(!SCIPisInfinity(scip,std::abs(down(initial))));
            data->bound=initial; data->valid=true;
            masterstart=std::chrono::steady_clock::now(); masterrunning=true;
            auto m=master(s);
            masterseconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-masterstart).count();
            masterrunning=false;
            require(!SCIPisInfinity(scip,std::abs(down(m.lower))));
            if(m.lower>=data->bound) { data->bound=m.lower; data->prices=m.prices; }
            stop=m.stop;
            SCIPinfoMessage(scip,nullptr,"[facility-lagrangian] iterations=%d columns=%d lower=%.17g stop=%s phase_one=%d\n",m.iterations,m.columns,down(data->bound),stop.c_str(),(int)m.phaseoneused);
            // The paid bound pays every allowance; it may be published to a
            // continuing search. Without it nothing but the exception closes.
            try { data->allowed=allowance(s); data->paid=paidBound(s,data->bound,data->allowed); data->paidfeastol=s.d.tau.convert_to<double>(); data->paidok=true; }
            catch(const Refuse& e) { data->paidreason=e.what(); }
            if(!m.witness.empty())
            {
               try
               {
                  auto w=witness(s,m.witness);
                  Q certifiedgap=std::max(w.upper,w.submittedupper)-data->bound;
                  gap=up(certifiedgap);
                  Q scale=Q(SCIPgetTransObjscale(scip)); require(scale>0);
                  if(certifiedgap/scale<=objectiveEpsilon(scip))
                  {
                     finishattempt=true;
                     struct OwnedSol { SCIP* scip; SCIP_SOL* sol=nullptr;
                        ~OwnedSol() { if(sol) (void)SCIPfreeSol(scip,&sol); } } owned{scip};
                     SCIP_SOL*& sol=owned.sol;
                     SCIP_CALL(SCIPcreateOrigSol(scip,&sol,nullptr));
                     // Set the NL objective epigraph outward at both the exact
                     // and the submitted point, so the one carrier value meets
                     // the row at each. It excludes original linear coefficients.
                     Q carrier=w.submittedupper-Q(SCIPgetOrigObjoffset(scip)),exactcarrier=w.upper-Q(SCIPgetOrigObjoffset(scip));
                     for(int v=0;v<(int)s.d.vars.size();++v)
                        if(v!=s.d.carrier)
                        {
                           carrier-=Q(SCIPvarGetObj(s.d.vars[v]))*Q(w.point[v].convert_to<double>());
                           exactcarrier-=Q(SCIPvarGetObj(s.d.vars[v]))*w.point[v];
                        }
                     w.point[s.d.carrier]=Q(up(std::max(carrier,exactcarrier)));
                     for(int v=0;v<(int)s.d.vars.size();++v) SCIP_CALL(SCIPsetSolVal(scip,sol,s.d.vars[v],w.point[v].convert_to<double>()));
                     SCIP_Bool orig=FALSE,current=FALSE,stored=FALSE;
                     SCIP_CALL(SCIPcheckSolOrig(scip,sol,&orig,FALSE,TRUE));
                     SCIP_CALL(SCIPcheckSol(scip,sol,FALSE,TRUE,TRUE,TRUE,TRUE,&current));
                     double native=SCIPgetSolOrigObj(scip,sol);
                     // Representation error is computed from the complete
                     // objective, not a relative finishing tolerance.
                     Q linearvalue=Q(SCIPgetOrigObjoffset(scip));
                     Q magnitude=abs(linearvalue);
                     for(int v=0;v<(int)s.d.vars.size();++v)
                     {
                        Q term=Q(SCIPvarGetObj(s.d.vars[v]))*Q(w.point[v].convert_to<double>());
                        linearvalue+=term; magnitude+=abs(term);
                     }
                     Q operations=4*s.d.vars.size()+4;
                     Q rounding=operations/(Q(Z(1)<<52)-operations)*magnitude;
                     rounding+=Q(operations)/Q(Z(1)<<1074);
                     bool agrees=Q(native)>=linearvalue-rounding && Q(native)<=linearvalue+rounding
                        && abs(Q(native)-linearvalue)/scale<=objectiveEpsilon(scip);
                     Q finalupper=std::max(std::max(w.upper,linearvalue),Q(native));
                     bool closes=(finalupper-data->bound)/scale<=objectiveEpsilon(scip);
                     if(orig && current && agrees && closes)
                     {
                        SCIP_CALL(SCIPtrySol(scip,sol,FALSE,TRUE,TRUE,TRUE,TRUE,&stored));
                        if(!stored)
                        {
                           if(SCIPgetBestSol(scip)!=nullptr && SCIPareSolsEqual(scip,sol,SCIPgetBestSol(scip)))
                              ++data->duplicatewitnesses;
                           else ++data->rejectedwitnesses;
                        }
                        // Condition 4: the checked witness is the stored best
                        // solution, coordinate by coordinate. SCIPareSolsEqual
                        // compares within epsilon and could admit another point.
                        witnessbest=SCIPgetBestSol(scip)!=nullptr;
                        for(int v=0;witnessbest && v<(int)s.d.vars.size();++v)
                           witnessbest=SCIPgetSolVal(scip,SCIPgetBestSol(scip),s.d.vars[v])==SCIPgetSolVal(scip,sol,s.d.vars[v]);
                        gap=up(finalupper-data->bound);
                     }
                     else ++data->rejectedwitnesses;

                  }
               }
               catch(const Refuse&) { }
            }
         }
         catch(const Refuse& e) { stop=e.what(); }
         catch(const std::bad_alloc&) { stop="memory"; delete data->structure; data->structure=nullptr; }
         catch(const std::exception&) { stop="exception"; }
         catch(...) { stop="exception"; }
      }
      double closingbound=0;
      if(data->valid)
      {
         try {
            if(SCIPgetBestSol(scip)!=nullptr)
               incumbentgap=up(Q(SCIPgetSolTransObj(scip,SCIPgetBestSol(scip)))-Q(originalBoundToInternal(scip,data->bound)));
            closing=witnessbest && exceptionCloses(scip,data->bound,closingbound);
         }
         catch(const std::exception&) { closing=false; stop="objective-map"; }
         catch(...) { closing=false; stop="objective-map"; }
         if(finishattempt && !closing) ++data->witnessrefusals;
         SCIPinfoMessage(scip,nullptr,"[facility-lagrangian] prices=");
         for(double p:data->prices) SCIPinfoMessage(scip,nullptr," %.17g",p);
         SCIPinfoMessage(scip,nullptr,"\n");
         if(data->paidok) SCIPinfoMessage(scip,nullptr,"[facility-lagrangian] paid=%.17g allowance=%.17g\n",down(data->paid),up(data->allowed));
         else SCIPinfoMessage(scip,nullptr,"[facility-lagrangian] paid=refused reason=%s\n",data->paidreason.c_str());
      }
      if(masterrunning) masterseconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-masterstart).count();
      SCIPinfoMessage(scip,nullptr,"[facility-lagrangian] master_seconds=%.9f\n",masterseconds);
      data->seconds+=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
      SCIPinfoMessage(scip,nullptr,"[facility-lagrangian] stop=%s gap=%.17g closing=%d witness_objective_refusals=%d duplicate_witnesses=%d rejected_witnesses=%d incumbent_gap=%.17g\n",stop.c_str(),gap,(int)closing,data->witnessrefusals,data->duplicatewitnesses,data->rejectedwitnesses,incumbentgap);
      SCIPinfoMessage(scip,nullptr,"[feature] name=facility-lagrangian applicable=%d acted=%d seconds=%.9f\n",data->structure!=nullptr,(int)(closing || data->paidok),data->seconds);
      // Exception: the stored best witness closes the root on SCIP's own
      // cutoff test, so the unpaid D never reaches a continuing search.
      if(closing) { data->closed=true; ++data->publications; *lowerbound=closingbound; data->lastpublished=*lowerbound; *result=SCIP_SUCCESS; return SCIP_OKAY; }
   }
   if(data->valid && data->paidok && !data->closed)
   {
      // SCIP's original-to-transformed map, with outward arithmetic, the
      // incumbent guard against every stored solution, and the adoption check
      // that keeps later stored solutions in the original model's accepted set.
      // Recheck stored solutions since SCIP can re-price them without an event.
      double published=std::numeric_limits<double>::quiet_NaN();
      bool accepted=false;
      try {
         published=originalBoundToInternal(scip,data->paid);
         accepted=paidGuard(scip,data->paid,published);
      } catch(...) { }
      if(!accepted)
      {
         if(data->publications>0)
         {
            SCIPmarkBoundAuditFailed(scip);
            ++data->contractfailures;
            SCIPinfoMessage(scip,nullptr,"[facility-lagrangian] contract_failure root_guard transformed_paid=%.17g\n",published);
         }
         if(++data->guardrefusals==1)
            SCIPinfoMessage(scip,nullptr,"[facility-lagrangian] guard=refused paid=%.17g\n",published);
      }
      else
      {
         bool adopt=SCIPadoptionPremisesHold(scip,data->paidfeastol,FALSE);
         if(adopt)
         {
            for(int i=0;i<SCIPgetNSols(scip);++i)
            {
               if(facilityAdoption(scip,SCIPgetSols(scip)[i],data))
                  continue;
               adopt=false;
               ++data->storedadoptionrefusals;
               SCIPinfoMessage(scip,nullptr,"[facility-lagrangian] stored_adoption_refusals=%d\n",data->storedadoptionrefusals);
               break;
            }
         }
         if(!adopt || !SCIPaddAdoptionCheck(scip,facilityAdoption,data))
         {
            if(++data->guardrefusals==1)
               SCIPinfoMessage(scip,nullptr,"[facility-lagrangian] guard=refused reason=adoption\n");
         }
         else
         { *lowerbound=published; data->lastpublished=published; ++data->publications; *result=SCIP_SUCCESS; }
      }
   }
   return SCIP_OKAY;
}
// Every later stored solution is compared with the published paid bound, in
// both objective units. A crossing contradicts the allowance and stops the solve.
static SCIP_DECL_EVENTEXEC(eventExecFacility)
{
   auto data=reinterpret_cast<FacilityData*>(SCIPeventhdlrGetData(eventhdlr));
   SCIP_SOL* sol=SCIPeventGetSol(event);
   if(data==nullptr || sol==nullptr || !data->paidok || data->publications==0 || data->closed)
      return SCIP_OKAY;

   double original=SCIPgetSolOrigObj(scip,sol), transformed=SCIPgetSolTransObj(scip,sol);
   double paid=std::numeric_limits<double>::quiet_NaN(), published=paid;
   try
   {
      paid=facility::down(data->paid);
      published=facility::originalBoundToInternal(scip,data->paid);
      if(std::isfinite(original) && std::isfinite(transformed)
         && facility::Q(original)>=data->paid && transformed>=published)
         return SCIP_OKAY;
   }
   catch(...) { }

   SCIPmarkBoundAuditFailed(scip);
   ++data->contractfailures;
   SCIPinfoMessage(scip,nullptr,"[facility-lagrangian] contract_failure incumbent=%.17g paid=%.17g transformed_incumbent=%.17g transformed_paid=%.17g\n",
      original,paid,transformed,published);
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINITSOL(eventInitsolFacility)
{
   auto data=reinterpret_cast<FacilityData*>(SCIPeventhdlrGetData(eventhdlr));
   // Audit whenever this transform captured a model or kept a paid, unclosed
   // certificate, the only cases in which the relaxator can publish, even if
   // the switch changes later.
   if(data->filterpos<0 && (data->structure!=nullptr || (data->paidok && !data->closed))) SCIP_CALL(SCIPcatchEvent(scip,SCIP_EVENTTYPE_SOLFOUND,eventhdlr,nullptr,&data->filterpos));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(eventExitFacility)
{
   auto data=reinterpret_cast<FacilityData*>(SCIPeventhdlrGetData(eventhdlr));
   // The drop follows the stored subscription, not the current switch.
   if(data->filterpos>=0)
   {
      SCIP_CALL(SCIPdropEvent(scip,SCIP_EVENTTYPE_SOLFOUND,eventhdlr,nullptr,data->filterpos));
      data->filterpos=-1;
   }
   return SCIP_OKAY;
}
extern "C" SCIP_RETCODE SCIPincludeRelaxFacilitylagrangian(SCIP* scip)
{
   auto data=new FacilityData; SCIP_RELAX* relax=nullptr; SCIP_EVENTHDLR* eventhdlr=nullptr;
   SCIP_CALL(SCIPincludeEventhdlrBasic(scip,&eventhdlr,"facilitylagrangian","facility Lagrangian later-incumbent audit",eventExecFacility,reinterpret_cast<SCIP_EVENTHDLRDATA*>(data)));
   SCIP_CALL(SCIPsetEventhdlrInitsol(scip,eventhdlr,eventInitsolFacility));
   SCIP_CALL(SCIPsetEventhdlrExit(scip,eventhdlr,eventExitFacility));
   SCIP_CALL(SCIPincludeRelaxBasic(scip,&relax,"facilitylagrangian","certified concave facility pattern master",2,0,relaxExecFacility,reinterpret_cast<SCIP_RELAXDATA*>(data)));
   SCIP_CALL(SCIPsetRelaxInit(scip,relax,relaxInitFacility));
   SCIP_CALL(SCIPsetRelaxExit(scip,relax,relaxExitFacility));
   SCIP_CALL(SCIPsetRelaxFree(scip,relax,relaxFreeFacility));
   SCIP_CALL(SCIPaddBoolParam(scip,"relaxing/facilitylagrangian/enabled","enable root facility Lagrangian certificates",&data->enabled,FALSE,TRUE,nullptr,nullptr));
   return SCIP_OKAY;
}
