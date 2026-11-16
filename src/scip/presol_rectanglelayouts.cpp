/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#include "scip/presol_rectanglelayouts.h"
#include "scip/scipdefplugins.h"
#include "scip/scip_exact.h"
#include "scip/rectangle_layouts.hpp"
#include <map>
#include <set>
#include <string>

namespace
{
using namespace rectanglelayouts;
using Key=std::vector<int>;
using Poly=std::map<Key,Q>;
struct Linear{std::map<int,Q>a;bool eq=false;Q rhs=0;};
struct Copy{int binary=-1,center=-1;Q cap=0;};
struct Capture
{
   SCIP* scip;
   Budget& budget;
   std::vector<SCIP_VAR*>vars;
   std::map<SCIP_VAR*,int>indices;
   std::vector<double>lo,hi,obj;
   std::vector<Linear>rows;
   Poly objective,nonlinear;
   std::set<int>binaries,centers,used;
   std::map<int,Copy>copies;
   std::vector<std::vector<int>>partitions;
   std::map<int,int>group,centerindex;
   std::map<int,Row>relations;
   std::map<int,std::pair<int,int>>absvars;
   std::vector<int>centerorig;
   int epi=-1,visits=0;
   explicit Capture(SCIP*s,Budget&b):scip(s),budget(b){}
   void require(bool yes){if(!yes)throw Refusal();}
   Q number(double d){require(std::isfinite(d)&&std::abs(d)<=std::ldexp(1.0,40));return Q(d);}
   double exactdouble(const Q&q){double d=finite(q);require(Q(d)==q);return d;}
   void add(Poly&to,const Poly&from,const Q&scale)
   {
      for(const auto&t:from){to[t.first]+=scale*t.second;budget.exact(to[t.first]);if(to[t.first]==0)to.erase(t.first);}
      require(to.size()<=4096);
   }
   Poly multiply(const Poly&a,const Poly&b)
   {
      require(a.size()*b.size()<=4096);Poly r;
      for(const auto&x:a)for(const auto&y:b)
      {
         Key k=x.first;k.insert(k.end(),y.first.begin(),y.first.end());std::sort(k.begin(),k.end());require(k.size()<=2);
         r[k]+=x.second*y.second;budget.exact(r[k]);if(r[k]==0)r.erase(k);
      }
      return r;
   }
   Poly parse(SCIP_EXPR*e,int depth=0)
   {
      require(depth<=64&&++visits<=32768);budget.check();
      if(SCIPisExprValue(scip,e))return {{{},number(SCIPgetValueExprValue(e))}};
      if(SCIPisExprVar(scip,e)){auto f=indices.find(SCIPgetVarExprVar(e));require(f!=indices.end());return {{{f->second},1}};}
      int n=SCIPexprGetNChildren(e);require(n<=4096);std::vector<Poly> children;
      for(int k=0;k<n;++k)children.push_back(parse(SCIPexprGetChildren(e)[k],depth+1));
      if(SCIPisExprSum(scip,e))
      {
         Poly r{{{},number(SCIPgetConstantExprSum(e))}};
         for(int k=0;k<n;++k)add(r,children[k],number(SCIPgetCoefsExprSum(e)[k]));return r;
      }
      if(SCIPisExprProduct(scip,e))
      {
         Poly r{{{},number(SCIPgetCoefExprProduct(e))}};for(const auto&c:children)r=multiply(r,c);return r;
      }
      if(SCIPisExprPower(scip,e)&&n==1)
      {
         double ex=SCIPgetExponentExprPow(e);require(ex==0||ex==1||ex==2);
         if(ex==0)return {{{},1}};if(ex==1)return children[0];return multiply(children[0],children[0]);
      }
      throw Refusal();
   }
   static Q coefficient(const std::map<int,Q>&r,int i){auto f=r.find(i);return f==r.end()?Q(0):f->second;}
   void capture()
   {
      require(SCIPgetObjsense(scip)==SCIP_OBJSENSE_MINIMIZE&&SCIPgetNOrigVars(scip)<=4096&&SCIPgetNOrigConss(scip)<=8192);
      require(SCIPgetNVars(scip)==SCIPgetNOrigVars(scip)&&SCIPgetNConss(scip)==SCIPgetNOrigConss(scip));
      int n=SCIPgetNOrigVars(scip);vars.assign(SCIPgetOrigVars(scip),SCIPgetOrigVars(scip)+n);
      for(int i=0;i<n;++i)
      {
         indices[vars[i]]=i;lo.push_back(SCIPvarGetLbOriginal(vars[i]));hi.push_back(SCIPvarGetUbOriginal(vars[i]));obj.push_back(SCIPvarGetObj(vars[i]));
         auto type=SCIPvarGetType(vars[i]);require(type==SCIP_VARTYPE_BINARY||type==SCIP_VARTYPE_CONTINUOUS);
         if(type==SCIP_VARTYPE_BINARY){require(lo[i]==0&&hi[i]==1);binaries.insert(i);}
      }
      require(!binaries.empty());int entries=0,nl=0;
      for(int k=0;k<SCIPgetNOrigConss(scip);++k)
      {
         budget.check();SCIP_CONS*c=SCIPgetOrigConss(scip)[k];std::string h=SCIPconshdlrGetName(SCIPconsGetHdlr(c));
         if(h=="nonlinear")
         {
            require(++nl==1&&SCIPisInfinity(scip,-SCIPgetLhsNonlinear(c))&&SCIPgetRhsNonlinear(c)==0);
            nonlinear=parse(SCIPgetExprNonlinear(c));continue;
         }
         require(h=="linear");int nv=SCIPgetNVarsLinear(scip,c);entries+=nv;require(entries<=32768);
         double l=SCIPgetLhsLinear(scip,c),u=SCIPgetRhsLinear(scip,c);Linear row;
         bool fl=!SCIPisInfinity(scip,-l),fu=!SCIPisInfinity(scip,u);require(fl||fu);row.eq=fl&&fu&&l==u;
         require(row.eq||fl!=fu);row.rhs=number(fu?u:-l);
         for(int j=0;j<nv;++j)
         {
            auto it=indices.find(SCIPgetVarsLinear(scip,c)[j]);require(it!=indices.end()&&!row.a.count(it->second));
            Q v=number(SCIPgetValsLinear(scip,c)[j]);require(v!=0);row.a[it->second]=fu?v:-v;
         }
         rows.push_back(std::move(row));
      }
      require(nl==1);
      for(int i=0;i<n;++i)if(obj[i]==1&&SCIPisInfinity(scip,-lo[i])&&SCIPisInfinity(scip,hi[i]))
      {
         auto it=nonlinear.find({i});if(it!=nonlinear.end()&&it->second==-1){require(epi<0);epi=i;}
      }
      require(epi>=0);objective=nonlinear;objective.erase({epi});objective[{}]+=number(SCIPgetOrigObjoffset(scip));
      for(int i=0;i<n;++i)if(i!=epi&&obj[i]!=0)objective[{i}]+=number(obj[i]);
      for(const auto&t:objective)if(t.first.size()==2){require(t.first[0]==t.first[1]&&t.second>0);centers.insert(t.first[0]);}
      require(!centers.empty()&&centers.size()<=32&&!centers.count(epi));
      for(int i:centers){require(!SCIPisInfinity(scip,std::abs(lo[i]))&&!SCIPisInfinity(scip,std::abs(hi[i])));number(lo[i]);number(hi[i]);}
      for(size_t k=0;k<rows.size();++k)
      {
         const auto&r=rows[k];bool all=r.a.size()==4&&r.eq;Q a=r.a.empty()?Q(0):r.a.begin()->second;
         for(const auto&t:r.a)all=all&&binaries.count(t.first)&&t.second==a;
         if(all&&a!=0&&r.rhs==a)
         {
            std::vector<int>bs;for(const auto&t:r.a){require(!group.count(t.first));group[t.first]=int(partitions.size());bs.push_back(t.first);}partitions.push_back(bs);used.insert(int(k));
         }
      }
      require(group.size()==binaries.size()&&partitions.size()<=120);
      for(size_t k=0;k<rows.size();++k)if(!used.count(int(k)))
      {
         const auto&r=rows[k];if(r.a.size()!=2||r.eq||r.rhs!=0)continue;
         int b=-1,v=-1;for(const auto&t:r.a){if(binaries.count(t.first))b=t.first;else v=t.first;}
         if(b>=0&&v>=0&&!centers.count(v)&&coefficient(r.a,v)>0&&coefficient(r.a,b)<0)
         {
            require(!copies.count(v)&&lo[v]==0);copies[v]={b,-1,-coefficient(r.a,b)/coefficient(r.a,v)};used.insert(int(k));
         }
      }
      std::map<int,std::vector<Q>> caps;
      for(size_t k=0;k<rows.size();++k)if(!used.count(int(k)))
      {
         const auto&r=rows[k];if(!r.eq||r.rhs!=0||r.a.size()!=5)continue;
         int v=-1;for(const auto&t:r.a)if(centers.count(t.first)){require(v<0);v=t.first;}
         if(v<0)continue;Q a=coefficient(r.a,v);std::set<int>bs;std::vector<Q>uc,link;
         for(const auto&t:r.a)if(t.first!=v)
         {
            require(copies.count(t.first)&&t.second==-a);auto&cp=copies[t.first];require(cp.center<0);cp.center=v;bs.insert(cp.binary);link.push_back(cp.cap);
            uc.push_back(SCIPisInfinity(scip,hi[t.first])?cp.cap:std::min(cp.cap,Q(hi[t.first])));
         }
         require(bs.size()==4);int g=group[*bs.begin()];for(int b:bs)require(group[b]==g);
         for(size_t z=1;z<4;++z)require(uc[z]==uc[0]&&link[z]==link[0]);
         caps[v].push_back(uc[0]);used.insert(int(k));
      }
      for(const auto&cp:copies)require(cp.second.center>=0);
      for(int v:centers)
      {
         if(caps.count(v)){lo[v]=std::max(0.0,lo[v]);for(const Q&cap:caps[v])hi[v]=std::min(hi[v],exactdouble(cap));}
         require(lo[v]<=hi[v]);centerindex[v]=int(centerorig.size());centerorig.push_back(v);
      }
      for(size_t k=0;k<rows.size();++k)if(!used.count(int(k)))
      {
         const auto&r=rows[k];if(r.eq||r.a.size()!=3)continue;
         int b=-1,u=-1,v=-1;for(const auto&t:r.a)if(binaries.count(t.first)){require(b<0);b=t.first;}
         if(b<0)continue;
         for(const auto&t:r.a)if(t.first!=b){if(t.second>0)u=t.first;else v=t.first;}
         require(u>=0&&v>=0&&coefficient(r.a,u)==-coefficient(r.a,v)&&!relations.count(b));
         Q a=coefficient(r.a,u),d;
         if(centers.count(u)&&centers.count(v))
         {
            require(coefficient(r.a,b)>0);d=(coefficient(r.a,b)-r.rhs)/a;
            require(r.rhs>=a*(Q(hi[u])-Q(lo[v])));
         }
         else
         {
            require(copies.count(u)&&copies.count(v)&&copies[u].binary==b&&copies[v].binary==b&&r.rhs==0);
            d=coefficient(r.a,b)/a;u=copies[u].center;v=copies[v].center;
         }
         require(d>0);relations[b]={centerindex[u],centerindex[v],exactdouble(d)};used.insert(int(k));
      }
      require(relations.size()==binaries.size());
      std::map<int,std::vector<std::map<int,Q>>> absrows;
      for(size_t k=0;k<rows.size();++k)if(!used.count(int(k)))
      {
         const auto&r=rows[k];require(!r.eq&&r.rhs==0&&r.a.size()==3);int s=-1;
         for(const auto&t:r.a)if(!centers.count(t.first)){require(s<0);s=t.first;}
         require(s>=0&&!binaries.count(s)&&!copies.count(s)&&s!=epi&&coefficient(r.a,s)<0);
         std::map<int,Q>a;for(const auto&t:r.a)if(t.first!=s)a[t.first]=t.second/(-coefficient(r.a,s));
         require(a.size()==2&&a.begin()->second==-a.rbegin()->second&&(a.begin()->second==1||a.begin()->second==-1));
         absrows[s].push_back(a);used.insert(int(k));
      }
      for(const auto&kv:absrows)
      {
         int s=kv.first;const auto&rr=kv.second;require(rr.size()==2&&lo[s]<=0&&SCIPisInfinity(scip,hi[s]));
         for(const auto&t:rr[0])require(coefficient(rr[1],t.first)==-t.second);
         auto it=objective.find({s});require(it!=objective.end()&&it->second>=0);
         absvars[s]={rr[0].begin()->first,rr[0].rbegin()->first};
      }
      require(used.size()==rows.size());
      for(int i=0;i<n;++i)
      {
         require(i==epi||centers.count(i)||binaries.count(i)||copies.count(i)||absvars.count(i));
         if(binaries.count(i)||copies.count(i))require(!objective.count({i})||objective[{i}]==0);
      }
      for(const auto&t:rows)require(!t.a.count(epi));
   }
   Problem problem()
   {
      Problem p;p.n=int(centerorig.size());p.constant=exactdouble(objective[{}]);
      for(int v:centerorig){p.lo.push_back(lo[v]);p.hi.push_back(hi[v]);p.c.push_back(exactdouble(objective[{v,v}]));p.e.push_back(exactdouble(objective[{v}]));}
      for(const auto&kv:absvars)p.edges.push_back({centerindex[kv.second.first],centerindex[kv.second.second],exactdouble(objective[{kv.first}])});
      std::vector<int>par(p.n);for(int i=0;i<p.n;++i)par[i]=i;
      std::function<int(int)>find=[&](int i){return par[i]==i?i:par[i]=find(par[i]);};
      auto join=[&](int i,int j){par[find(i)]=find(j);};
      for(const auto&e:p.edges)join(e.i,e.j);
      std::vector<std::array<Row,4>>groups;
      for(const auto&bs:partitions)
      {
         std::map<std::pair<int,int>,std::vector<Row>>pairs;
         for(int b:bs){auto r=relations[b];pairs[{std::min(r.s,r.t),std::max(r.s,r.t)}].push_back(r);join(r.s,r.t);}
         require(pairs.size()==2);std::array<Row,4>a;int j=0;std::set<int>vars;
         for(const auto&kv:pairs){require(kv.second.size()==2);auto r=kv.second[0],s=kv.second[1];require(r.s==s.t&&r.t==s.s&&r.d==s.d);a[j++]=r;a[j++]=s;vars.insert(r.s);vars.insert(r.t);}
         require(vars.size()==4);groups.push_back(a);
      }
      std::vector<std::set<int>>graph(p.n);for(const auto&a:groups){int x=find(a[0].s),y=find(a[2].s);require(x!=y);graph[x].insert(y);graph[y].insert(x);}
      std::vector<int>color(p.n,-1);
      for(int i=0;i<p.n;++i)if(find(i)==i&&color[i]<0)
      {
         color[i]=0;std::vector<int>stack{i};while(!stack.empty()){int v=stack.back();stack.pop_back();for(int u:graph[v]){if(color[u]<0){color[u]=1-color[v];stack.push_back(u);}else require(color[u]!=color[v]);}}
      }
      int counts[2]={0,0};for(int i=0;i<p.n;++i)++counts[color[find(i)]];require(counts[0]<=16&&counts[1]<=16);
      for(auto a:groups){if(color[find(a[0].s)]==1){std::swap(a[0],a[2]);std::swap(a[1],a[3]);}p.groups.push_back(a);}
      return p;
   }
   Q eval(const Poly&p,const std::vector<Q>&x)
   {
      Q v=0;for(const auto&t:p){Q z=t.second;for(int i:t.first)z*=x[i];v+=z;budget.exact(v);}return v;
   }
   std::vector<double> lift(const Problem&p,const Answer&a)
   {
      std::vector<double>x(vars.size(),0);for(int i=0;i<p.n;++i)x[centerorig[i]]=a.point[i];
      std::set<int>selected;
      for(const auto&bs:partitions)
      {
         bool found=false;for(int b:bs){auto r=relations[b];if(Q(a.point[r.t])-Q(a.point[r.s])>=Q(r.d)){x[b]=1;selected.insert(b);found=true;break;}}require(found);
      }
      for(const auto&kv:copies)x[kv.first]=selected.count(kv.second.binary)?x[kv.second.center]:0;
      for(const auto&kv:absvars){Q d=Q(x[kv.second.first])-Q(x[kv.second.second]);x[kv.first]=up(d<0?-d:d);}
      std::vector<Q>q;for(double v:x)q.emplace_back(v);
      Poly expression=nonlinear;expression.erase({epi});x[epi]=up(eval(expression,q));q[epi]=Q(x[epi]);
      for(size_t i=0;i<x.size();++i)
      {
         require((SCIPisInfinity(scip,-lo[i])||q[i]>=Q(lo[i]))&&(SCIPisInfinity(scip,hi[i])||q[i]<=Q(hi[i])));
         if(binaries.count(int(i)))require(x[i]==0||x[i]==1);
      }
      for(const auto&r:rows){Q v=0;for(const auto&t:r.a)v+=t.second*q[t.first];require(r.eq?v==r.rhs:v<=r.rhs);}
      require(eval(nonlinear,q)<=0);return x;
   }
};

static SCIP_DECL_PRESOLEXEC(execRectanglelayouts)
{
   *result=SCIP_DIDNOTRUN;SCIP_Bool enabled=FALSE;
   SCIP_CALL(SCIPgetBoolParam(scip,"presolving/rectanglelayouts/enabled",&enabled));
   if(!enabled)return SCIP_OKAY;
   if(nrounds!=0||SCIPgetSubscipDepth(scip)>0||SCIPisExact(scip))return SCIP_OKAY;
   auto start=Budget::Clock::now();bool applicable=false,acted=false;int maps=0,qps=0;
   *result=SCIP_DIDNOTFIND;
   try
   {
      Budget budget(1);budget.stopped=[&](){return SCIPisStopped(scip)!=FALSE;};
      Capture cap(scip,budget);cap.capture();Problem p=cap.problem();applicable=true;
      Answer answer=search(p,budget);maps=answer.maps;qps=answer.qps;
      if(!answer.complete||!answer.haspoint)throw Refusal();
      auto x=cap.lift(p,answer);std::vector<Q>q;for(double d:x)q.emplace_back(d);
      Q v=Q(SCIPgetOrigObjoffset(scip));for(size_t i=0;i<x.size();++i)v+=Q(cap.obj[i])*q[i];
      double bound=down(answer.lower),upper=up(v);
      /* Transport through SCIP's actual affine map. Enclose its evaluation
       * independently on both endpoints, then use the native predicate too. */
      double bl=SCIPtransformObj(scip,bound),vu=SCIPtransformObj(scip,upper);
      if(!std::isfinite(bl)||!std::isfinite(vu))throw Refusal();
      Q gap=Q(std::nextafter(vu,INFINITY))-Q(std::nextafter(bl,-INFINITY));
      double eps=std::min(SCIPepsilon(scip),1e-9);
      if(gap<0||gap>Q(eps)||!SCIPisGE(scip,bl,vu))throw Refusal();
      if(SCIPgetBestSol(scip)&&SCIPisLT(scip,SCIPtransformObj(scip,SCIPgetPrimalbound(scip)),bl))throw Refusal();
      SCIP_SOL*sol=nullptr;SCIP_CALL(SCIPcreateSol(scip,&sol,nullptr));
      SCIP_Bool ok=TRUE;
      for(size_t i=0;i<x.size();++i)
      {
         SCIP_VAR*t=nullptr;SCIP_CALL(SCIPgetTransformedVar(scip,cap.vars[i],&t));
         if(t==nullptr||!SCIPvarIsActive(t)){ok=FALSE;break;}
         SCIP_CALL(SCIPsetSolVal(scip,sol,t,x[i]));
      }
      if(ok)SCIP_CALL(SCIPcheckSolOrig(scip,sol,&ok,FALSE,TRUE));
      if(ok)SCIP_CALL(SCIPcheckSol(scip,sol,FALSE,TRUE,TRUE,TRUE,TRUE,&ok));
      if(ok)
      {
         double native=SCIPgetSolOrigObj(scip,sol);
         if(!SCIPisGE(scip,bl,SCIPtransformObj(scip,native)))ok=FALSE;
      }
      if(ok)
      {
         SCIP_Bool stored=FALSE;SCIP_CALL(SCIPtrySol(scip,sol,FALSE,TRUE,TRUE,TRUE,TRUE,&stored));
         if(stored&&SCIPisGE(scip,bl,SCIPtransformObj(scip,SCIPgetPrimalbound(scip))))
         {
            SCIP_CALL(SCIPupdateLocalDualbound(scip,bound));acted=true;
            SCIPinfoMessage(scip,nullptr,"rectanglelayouts: optimal within objective-comparison precision, lower=%.17g upper=%.17g\n",bound,upper);
         }
      }
      SCIP_CALL(SCIPfreeSol(scip,&sol));
   }
   catch(const Refusal&){}
   catch(const std::exception&){}
   double seconds=std::chrono::duration<double>(Budget::Clock::now()-start).count();
   SCIPinfoMessage(scip,nullptr,"[rectanglelayouts] maps=%d qps=%d precision_certificate=%d\n",maps,qps,acted?1:0);
   SCIPinfoMessage(scip,nullptr,"[feature] name=rectanglelayouts applicable=%d acted=%d seconds=%.6f\n",applicable?1:0,acted?1:0,seconds);
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLCOPY(copyRectanglelayouts){SCIP_CALL(SCIPincludePresolRectanglelayouts(scip));return SCIP_OKAY;}
}
extern "C" SCIP_RETCODE SCIPincludePresolRectanglelayouts(SCIP*scip)
{
   SCIP_PRESOL*presol=nullptr;
   SCIP_CALL(SCIPincludePresolBasic(scip,&presol,"rectanglelayouts","certified fixed-separation rectangle layout search",1000000000,1,SCIP_PRESOLTIMING_FAST,execRectanglelayouts,nullptr));
   SCIP_CALL(SCIPsetPresolCopy(scip,presol,copyRectanglelayouts));
   SCIP_CALL(SCIPaddBoolParam(scip,"presolving/rectanglelayouts/enabled","enable certified fixed-separation layout search",nullptr,FALSE,FALSE,nullptr,nullptr));
   return SCIP_OKAY;
}
