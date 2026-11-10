/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
/** Root carrier bounds for complete planar separation blocks. Original rows are retained. */
#include "scip/event_packingfloors.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/cons_varbound.h"
#include "scip/expr_var.h"
#include "scip/expr_value.h"
#include "scip/expr_sum.h"
#include "scip/expr_product.h"
#include "scip/expr_pow.h"
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstring>
#include <limits>
#include <map>
#include <memory>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace {
const double inf = std::numeric_limits<double>::infinity();
struct Refuse {};
struct Budget { int left; explicit Budget(int n):left(n){} void use(int n=1){left-=n;if(left<0)throw Refuse();} };
double dn(double x){if(!std::isfinite(x))throw Refuse();return std::nextafter(x,-inf);}
double up(double x){if(!std::isfinite(x))throw Refuse();return std::nextafter(x,inf);}
struct I {
   double l,h;
   I(double x=0):l(x),h(x){} I(double a,double b):l(a),h(b){}
   double mag()const{return std::max(std::abs(l),std::abs(h));}
};
I operator+(I a,I b){return I(dn(a.l+b.l),up(a.h+b.h));}
I operator-(I a){return I(-a.h,-a.l);}
I operator-(I a,I b){return a+-b;}
I operator*(I a,I b){double v[]={a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h};return I(dn(*std::min_element(v,v+4)),up(*std::max_element(v,v+4)));}
I operator/(I a,I b){if(b.l<=0&&b.h>=0)throw Refuse();return a*I(dn(1/b.h),up(1/b.l));}
I positive(I a){return I(std::max(0.,a.l),std::max(0.,a.h));}
I root(I a){if(a.h<0)throw Refuse();double l=std::sqrt(std::max(0.,a.l)),h=std::sqrt(std::max(0.,a.h));for(int k=0;k<4;++k){l=std::max(0.,dn(l));h=up(h);}return I(l,h);}
double exadd(double a,double b){double s=a+b,z=s-a,e=(a-(s-z))+(b-z);if(!std::isfinite(s)||e!=0)throw Refuse();return s;}
double exmul(double a,double b){double s=a*b;if(!std::isfinite(s)||(a!=0&&b!=0&&std::abs(s)<1e-290)||std::fma(a,b,-s)!=0)throw Refuse();return s;}
// (-1,-1) is the constant; (-2,-1) is a single top-level root.
using Key=std::pair<int,int>;
using Poly=std::map<Key,double>;
Key key(int a,int b=-1){return b<0?Key(a,-1):Key(std::min(a,b),std::max(a,b));}
void add(Poly& p,Key k,double v,Budget& b){b.use();double s=exadd(p[k],v);if(s==0)p.erase(k);else p[k]=s;if(p.size()>8)throw Refuse();}
Poly scale(Poly p,double c,Budget& b){Poly q;for(auto t:p)add(q,t.first,exmul(t.second,c),b);return q;}
Poly plus(Poly p,const Poly& q,Budget& b){for(auto t:q)add(p,t.first,t.second,b);return p;}
Poly times(const Poly& p,const Poly& q,Budget& b){Poly r;for(auto a:p)for(auto c:q){b.use();std::vector<int> ids;for(int i:{a.first.first,a.first.second,c.first.first,c.first.second})if(i!=-1){if(i<0)throw Refuse();ids.push_back(i);}if(ids.size()>2)throw Refuse();Key k=ids.empty()?key(-1):ids.size()==1?key(ids[0]):key(ids[0],ids[1]);add(r,k,exmul(a.second,c.second),b);}return r;}
struct Tree { char op; double value=0; int var=-1; std::vector<std::shared_ptr<Tree>> ch; std::vector<double> coefs; };
using T=std::shared_ptr<Tree>;
T leaf(char op,double value,int var=-1){T t=std::make_shared<Tree>();t->op=op;t->value=value;t->var=var;return t;}
struct Row { Poly p,rad;double l,h;T tree;SCIP_CONS* cons=nullptr;bool linear=false; };
struct Reader {
   SCIP* scip;Budget budget{100000};std::unordered_map<SCIP_VAR*,int> ids;std::vector<SCIP_VAR*> vars;
   explicit Reader(SCIP* s):scip(s){}
   int index(SCIP_VAR* v){auto it=ids.find(v);if(it!=ids.end())return it->second;budget.use();int i=(int)vars.size();vars.push_back(v);ids[v]=i;return i;}
   T tree(SCIP_EXPR* e,int depth=0){budget.use();if(depth>256)throw Refuse();const char* name=SCIPexprhdlrGetName(SCIPexprGetHdlr(e));
      if(!std::strcmp(name,"var"))return leaf('v',0,index(SCIPgetVarExprVar(e)));
      if(!std::strcmp(name,"val"))return leaf('c',SCIPgetValueExprValue(e));
      T t=leaf('?',0);int n=SCIPexprGetNChildren(e);SCIP_EXPR** ch=SCIPexprGetChildren(e);
      if(!std::strcmp(name,"sum")){t->op='+';t->value=SCIPgetConstantExprSum(e);for(int i=0;i<n;++i)t->coefs.push_back(SCIPgetCoefsExprSum(e)[i]);}
      else if(!std::strcmp(name,"prod")){t->op='*';t->value=SCIPgetCoefExprProduct(e);}
      else if(!std::strcmp(name,"pow")){t->op='^';t->value=SCIPgetExponentExprPow(e);}
      else throw Refuse();
      for(int i=0;i<n;++i)t->ch.push_back(tree(ch[i],depth+1));return t;
   }
   Poly expand(T t,Poly& rad){budget.use();if(t->op=='v')return {{key(t->var),1}};if(t->op=='c')return t->value==0?Poly():Poly{{key(-1),t->value}};
      if(t->op=='^'){Poly p=expand(t->ch[0],rad);if(t->value==.5&&rad.empty()){rad=p;return {{key(-2),1}};}if(t->value==0)return {{key(-1),1}};if(t->value==1)return p;if(t->value==2)return times(p,p,budget);throw Refuse();}
      Poly p;if(t->op=='+'){if(t->value!=0)p[key(-1)]=t->value;for(size_t i=0;i<t->ch.size();++i)p=plus(p,scale(expand(t->ch[i],rad),t->coefs[i],budget),budget);}
      else {p[key(-1)]=t->value;for(T ch:t->ch)p=times(p,expand(ch,rad),budget);}return p;
   }
   Row row(SCIP_CONS* c){Row r; r.cons=c;const char* name=SCIPconshdlrGetName(SCIPconsGetHdlr(c));T t;
      if(!std::strcmp(name,"linear")||!std::strcmp(name,"varbound")){
         r.linear=true;t=leaf('+',0);std::set<SCIP_VAR*> seen;
         if(!std::strcmp(name,"linear")){r.l=SCIPgetLhsLinear(scip,c);r.h=SCIPgetRhsLinear(scip,c);int n=SCIPgetNVarsLinear(scip,c);auto vs=SCIPgetVarsLinear(scip,c);auto cs=SCIPgetValsLinear(scip,c);for(int i=0;i<n;++i){budget.use();if(!seen.insert(vs[i]).second)throw Refuse();t->ch.push_back(leaf('v',0,index(vs[i])));t->coefs.push_back(cs[i]);}}
         else {r.l=SCIPgetLhsVarbound(scip,c);r.h=SCIPgetRhsVarbound(scip,c);t->ch={leaf('v',0,index(SCIPgetVarVarbound(scip,c))),leaf('v',0,index(SCIPgetVbdvarVarbound(scip,c)))};t->coefs={1,SCIPgetVbdcoefVarbound(scip,c)};}
      } else if(!std::strcmp(name,"nonlinear")){r.l=SCIPgetLhsNonlinear(c);r.h=SCIPgetRhsNonlinear(c);t=tree(SCIPgetExprNonlinear(c));}else throw Refuse();
      r.tree=t;r.p=expand(t,r.rad);double constant=r.p[key(-1)];r.p.erase(key(-1));r.l=SCIPisInfinity(scip,-r.l)?-inf:exadd(r.l,-constant);r.h=SCIPisInfinity(scip,r.h)?inf:exadd(r.h,-constant);return r;
   }
};
struct Eval {I value;double error;};
Eval eval(T t,const std::vector<I>& boxes,const std::vector<double>& inputerr){
   if(t->op=='v')return {boxes[t->var],inputerr[t->var]};if(t->op=='c')return {I(t->value),0};
   if(t->op=='^'){Eval a=eval(t->ch[0],boxes,inputerr);if(t->value==0)return {I(1),0};if(t->value==1)return a;
      if(t->value==.5){I v=root(positive(a.value));return {v,up(std::sqrt(a.error)+8*2.2204460492503131e-16*v.mag()+8.9002954340288055e-308)};}
      I v=a.value*a.value;double e=(I(2)*a.value.mag()*a.error+I(a.error)*a.error+I(8*2.2204460492503131e-16)*(I(a.value.mag())+a.error)*(I(a.value.mag())+a.error)+8.9002954340288055e-308).h;return {v,e};}
   Eval r={I(t->value),0};for(size_t i=0;i<t->ch.size();++i){Eval a=eval(t->ch[i],boxes,inputerr);
      if(t->op=='+'){double c=t->coefs[i];I v=a.value*c;a.error=(I(std::abs(c))*a.error+I(8*2.2204460492503131e-16)*v.mag()+8.9002954340288055e-308).h;a.value=v;double e=(I(r.error)+a.error+I(8*2.2204460492503131e-16)*(I(r.value.mag())+a.value.mag()+r.error+a.error)+8.9002954340288055e-308).h;r={r.value+a.value,e};}
      else {I v=r.value*a.value;double e=(I(r.value.mag())*a.error+I(a.value.mag())*r.error+I(r.error)*a.error+I(8*2.2204460492503131e-16)*(I(r.value.mag())+r.error)*(I(a.value.mag())+a.error)+8.9002954340288055e-308).h;r={v,e};}}
   return r;
}
std::vector<Key> distance(const Poly& p){std::set<int>s;std::vector<Key> edges;if(p.size()!=6)return {};for(auto t:p){int a=t.first.first,b=t.first.second;if(b<0)return {};if(a==b&&t.second==1)s.insert(a);else if(a!=b&&t.second==-2)edges.push_back(t.first);else return {};}std::set<int> cross;for(auto e:edges){cross.insert(e.first);cross.insert(e.second);}return s.size()==4&&edges.size()==2&&s==cross?edges:std::vector<Key>();}
struct Pair {std::vector<Key> edges;int row;double sep;};
struct Block {std::vector<int>x,y;std::map<Key,std::pair<int,double>> pairs;int mode,carrier,sign=1,W=-1,H=-1,product=-1,link=-1;std::vector<double>r;std::vector<int>walls;double offset=0;};
std::vector<Block> recognize(Reader& rd,const std::vector<Row>& rows){
   std::map<std::pair<int,int>,std::vector<Pair>> groups; // mode plus signed carrier (area uses zero)
   for(size_t i=0;i<rows.size();++i){const Row&r=rows[i];Poly q,lin;for(auto t:r.p)(t.first.second<0?lin:q).insert(t);std::vector<Key> edges;int mode=0,carrier=-1,sign=1;double sep=0;
      if(lin.empty()&&r.rad.empty()){if(std::isfinite(r.l)){sep=r.l;edges=distance(q);}else{sep=-r.h;edges=distance(scale(q,-1,rd.budget));}if(sep>0&&!edges.empty())mode=1;}
      else if(r.h==0){if(!r.rad.empty()){auto it=lin.find(key(-2));if(it==lin.end()||it->second!=-1)continue;lin.erase(it);if(!q.empty())continue;edges=distance(r.rad);mode=3;}else{edges=distance(scale(q,-1,rd.budget));mode=2;}
         if(lin.size()!=1||std::abs(lin.begin()->second)!=1||lin.begin()->first.first<0)continue;carrier=lin.begin()->first.first;sign=(int)lin.begin()->second;}
      if(mode&&!edges.empty())groups[{mode,mode==1?0:sign*(carrier+1)}].push_back({edges,(int)i,sep});
   }
   std::vector<Block> result;
   for(auto& group:groups){auto& es=group.second;std::map<int,std::set<int>>adj;for(auto e:es)for(auto k:e.edges){adj[k.first].insert(k.second);adj[k.second].insert(k.first);}std::set<int>seen;std::vector<std::set<int>> comps;
      for(auto entry:adj){if(seen.count(entry.first))continue;std::set<int> comp;std::vector<int> todo{entry.first};while(!todo.empty()){rd.budget.use();int u=todo.back();todo.pop_back();if(!comp.insert(u).second)continue;for(int v:adj[u])if(!comp.count(v))todo.push_back(v);}seen.insert(comp.begin(),comp.end());bool complete=comp.size()>=3;for(int v:comp)complete=complete&&adj[v].size()==comp.size()-1;if(complete)comps.push_back(comp);}
      for(size_t ci=0;ci<comps.size();++ci)for(size_t cj=ci+1;cj<comps.size();++cj){rd.budget.use();auto& cx=comps[ci];auto& cy=comps[cj];if(cx.size()!=cy.size())continue;std::vector<Pair> used;for(auto e:es){bool ok=true;for(auto k:e.edges)for(int v:{k.first,k.second})ok=ok&&(cx.count(v)||cy.count(v));if(ok)used.push_back(e);}int n=(int)cx.size();if(used.size()!=size_t(n*(n-1)/2))continue;
         std::map<int,int> pairing;for(int x:cx){std::set<int> common=cy;for(auto e:used){rd.budget.use();bool incident=false;for(auto k:e.edges)incident=incident||k.first==x||k.second==x;if(!incident)continue;std::set<int> hit;for(auto k:e.edges)for(int v:{k.first,k.second})if(cy.count(v))hit.insert(v);std::set<int> next;std::set_intersection(common.begin(),common.end(),hit.begin(),hit.end(),std::inserter(next,next.begin()));common=next;}if(common.size()==1)pairing[x]=*common.begin();}
         std::set<int> ys;for(auto p:pairing)ys.insert(p.second);if(pairing.size()!=cx.size()||ys.size()!=cy.size())continue;
         Block b;b.mode=group.first.first;b.carrier=std::abs(group.first.second)-1;b.sign=group.first.second<0?-1:1;b.x.assign(cx.begin(),cx.end());for(int x:b.x)b.y.push_back(pairing[x]);bool ok=true;
         for(auto e:used){Key xe(-1,-1),ye(-1,-1);for(auto k:e.edges){if(cx.count(k.first)&&cx.count(k.second))xe=k;if(cy.count(k.first)&&cy.count(k.second))ye=k;}if(xe.first<0||ye.first<0||key(pairing[xe.first],pairing[xe.second])!=ye){ok=false;break;}int i=(int)(std::find(b.x.begin(),b.x.end(),xe.first)-b.x.begin()),j=(int)(std::find(b.x.begin(),b.x.end(),xe.second)-b.x.begin());b.pairs[key(i,j)]={e.row,e.sep};}
         if(!ok||b.pairs.size()!=used.size())continue;if(b.mode!=1){if(!cx.count(b.carrier)&&!cy.count(b.carrier))result.push_back(b);continue;}
         std::map<int,std::vector<std::pair<int,int>>> walls;for(size_t ri=0;ri<rows.size();++ri){const Row&r=rows[ri];if(r.p.size()!=2||!r.rad.empty()||!std::isfinite(r.h))continue;int v=-1,w=-1;for(auto t:r.p)if(t.first.second==-1){if(t.second==1)v=t.first.first;if(t.second==-1)w=t.first.first;}if(v>=0&&w>=0&&(cx.count(v)||cy.count(v))&&!cx.count(w)&&!cy.count(w))walls[v].push_back({w,(int)ri});}
         for(int i=0;i<n;++i){int x=b.x[i],y=b.y[i];if(walls[x].size()!=1||walls[y].size()!=1){ok=false;break;}auto wx=walls[x][0],wy=walls[y][0];double r=-rows[wx.second].h;if(r<0||r!=-rows[wy.second].h||(i&&(b.W!=wx.first||b.H!=wy.first))){ok=false;break;}b.W=wx.first;b.H=wy.first;b.r.push_back(r);b.walls.push_back(wx.second);b.walls.push_back(wy.second);}if(!ok)continue;
         for(size_t pi=0;pi<rows.size();++pi){const Row&p=rows[pi];if(p.l!=0||p.h!=0||!p.rad.empty()||p.p.size()!=2)continue;auto it=p.p.find(key(b.W,b.H));if(it==p.p.end()||it->second!=-1)continue;int area=-1;for(auto t:p.p)if(t.first.second==-1&&t.second==1)area=t.first.first;if(area<0)continue;
            for(size_t li=0;li<rows.size();++li){const Row&l=rows[li];if(!std::isfinite(l.l)||l.l!=l.h||!l.rad.empty()||l.p.size()!=2)continue;auto ai=l.p.find(key(area));if(ai==l.p.end()||ai->second!=-1)continue;int z=-1;for(auto t:l.p)if(t.first.second==-1&&t.second==1)z=t.first.first;if(z<0||SCIPgetObjsense(rd.scip)!=SCIP_OBJSENSE_MINIMIZE||SCIPvarGetObj(rd.vars[z])!=1)continue;bool objective=true;for(int vi=0;vi<SCIPgetNOrigVars(rd.scip);++vi){SCIP_VAR*v=SCIPgetOrigVars(rd.scip)[vi];if(v!=rd.vars[z]&&SCIPvarGetObj(v)!=0)objective=false;}if(!objective)continue;b.carrier=z;b.product=(int)pi;b.link=(int)li;b.offset=-l.l;result.push_back(b);}
         }
      }
   }
   return result;
}

double window(double s,double e,int t){I S(s),E(std::max(0.,e));if(t!=2)return root(positive(S-(E/t)*(E/t))).l;if(s<=0)return 0;I d=root(S),D=E/d,junction=root(I(3))/2;std::vector<double> v;if(D.l<=junction.h)v.push_back((I(2)*root(positive(S-E*E))).l);if(D.h>=junction.l&&D.l<=1){I c(std::max(D.l,junction.l),std::min(D.h,1.));v.push_back((d*(root(positive(I(1)-c*c))/2+root(I(3))*c/2)).l);}if(D.h>=1&&D.l<=2)v.push_back(root(positive(S-E*E/4)).l);if(D.h>=2)v.push_back(0);return std::max(0.,*std::min_element(v.begin(),v.end()));}
double composition(int n,double s,double e,Budget& b){std::vector<double>w(n),L(n);for(int t=1;t<n;++t){b.use();w[t]=window(s,e,t);}for(int k=1;k<n;++k)for(int t=1;t<=k;++t){b.use();L[k]=std::max(L[k],dn(L[k-t]+w[t]));}return std::max(0.,L.back());}
struct Geometry {
   std::vector<double> r;std::vector<std::vector<double>>s;std::vector<I> xb,yb;double a,b;Budget& budget;std::vector<std::vector<int>> orders;
   Geometry(std::vector<double> R,std::vector<std::vector<double>> S,std::vector<I>X,std::vector<I>Y,double A,double B,Budget& bu):r(R),s(S),xb(X),yb(Y),a(A),b(B),budget(bu){
      std::vector<std::vector<int>> classes;int n=(int)r.size();for(int i=0;i<n;++i){bool found=false;for(auto& g:classes){int j=g[0];bool same=r[i]==r[j];for(int k=0;k<n;++k)if(k!=i&&k!=j)same=same&&s[i][k]==s[j][k];if(same){g.push_back(i);found=true;break;}}if(!found)classes.push_back({i});}
      // Generate at most 17 complete class sequences; 17 means omit all.
      std::vector<int> counts(classes.size()),order;enumerate(classes,counts,order);if(orders.size()>16)orders.clear();
   }
   void enumerate(const std::vector<std::vector<int>>& classes,std::vector<int>&counts,std::vector<int>&order){if(orders.size()>16)return;if(order.size()==r.size()){orders.push_back(order);return;}for(size_t c=0;c<classes.size();++c)if(counts[c]<(int)classes[c].size()){order.push_back(classes[c][counts[c]++]);enumerate(classes,counts,order);--counts[c];order.pop_back();if(orders.size()>16)return;}}
   double requirement(double height,bool swap=false){int n=(int)r.size();double A=swap?b:a,B=swap?a:b;auto& X=swap?yb:xb;auto& Y=swap?xb:yb;double lower=(I(A)+I(2)*(*std::max_element(r.begin(),r.end()))).l;for(int i=0;i<n;++i)lower=std::max(lower,dn(X[i].l+r[i]));
      std::set<double> thresholds(r.begin(),r.end());for(double rho:thresholds){std::vector<int> subset;for(int i=0;i<n;++i)if(r[i]>=rho)subset.push_back(i);if(subset.size()<2)continue;double sep=inf;for(int i:subset)for(int j:subset)if(i<j)sep=std::min(sep,s[i][j]);double strip=(I(height)-B-I(2)*rho).h;lower=std::max(lower,(I(A)+I(2)*rho+composition((int)subset.size(),sep,strip,budget)).l);}
      double sequence=inf;for(auto order:orders){std::vector<double>D(n);for(int j=1;j<n;++j)for(int i=0;i<j;++i){budget.use();double sep=inf,rho=inf;for(int k=i;k<=j;++k){rho=std::min(rho,r[order[k]]);for(int l=k+1;l<=j;++l)sep=std::min(sep,s[order[k]][order[l]]);}double strip=j==i+1?(I(height)-B-r[order[i]]-r[order[j]]).h:(I(height)-B-I(2)*rho).h;D[j]=std::max(D[j],dn(D[i]+window(sep,strip,j-i)));}sequence=std::min(sequence,(I(A)+r[order[0]]+D.back()+r[order.back()]).l);}if(!orders.empty())lower=std::max(lower,sequence);
      size_t transitions=n<20?size_t(n)*(n-1)*(size_t(1)<<(n-2)):size_t(budget.left)+1,states=n<20?size_t(n)*(size_t(1)<<(n-1)):100001;
      if(transitions<=size_t(std::min(budget.left/4,100000))&&states<=100000){budget.use((int)(transitions+states));std::vector<std::vector<double>>q(n,std::vector<double>(n));std::vector<double>upper(n);for(int i=0;i<n;++i)upper[i]=std::min(Y[i].h,(I(height)-r[i]).h);for(int i=0;i<n;++i)for(int j=0;j<i;++j){double e=std::max((I(upper[i])-Y[j].l).h,(I(upper[j])-Y[i].l).h);q[i][j]=q[j][i]=window(s[i][j],e,1);}size_t masks=size_t(1)<<n;std::vector<double> table(masks*n,inf);for(size_t mask=1;mask<masks;++mask){double bound=inf;for(int j=0;j<n;++j)if(mask&(size_t(1)<<j)){size_t rest=mask^(size_t(1)<<j);double value=X[j].l;if(rest){value=inf;for(int i=0;i<n;++i)if(rest&(size_t(1)<<i))value=std::min(value,dn(table[rest*n+i]+q[i][j]));}table[mask*n+j]=value;bound=std::min(bound,dn(value+r[j]));}lower=std::max(lower,bound);}}
      return lower;
   }
};
struct Map {SCIP_VAR* var;double scalar,constant,error;};
Map mapping(SCIP* scip,SCIP_VAR* original){SCIP_VAR*v=nullptr;if(SCIPgetTransformedVar(scip,original,&v)!=SCIP_OKAY||!v)throw Refuse();double a=1,c=0;int depth=0;while(!SCIPvarIsActive(v)){if(++depth>128)throw Refuse();SCIP_VARSTATUS status=SCIPvarGetStatus(v);if(status==SCIP_VARSTATUS_FIXED){double fixed=SCIPvarGetLbGlobal(v);c=exadd(c,exmul(a,fixed));a=0;break;}if(status==SCIP_VARSTATUS_AGGREGATED){c=exadd(c,exmul(a,SCIPvarGetAggrConstant(v)));a=exmul(a,SCIPvarGetAggrScalar(v));v=SCIPvarGetAggrVar(v);}else if(status==SCIP_VARSTATUS_NEGATED){c=exadd(c,exmul(a,SCIPvarGetNegationConstant(v)));a=-a;v=SCIPvarGetNegatedVar(v);}else throw Refuse();}
   double mag=a==0?0:std::max(std::abs(SCIPvarGetLbGlobal(v)),std::abs(SCIPvarGetUbGlobal(v)));if(a!=0&&(SCIPisInfinity(scip,mag)||!std::isfinite(mag))){if(a==1&&c==0)return {v,a,c,0};throw Refuse();}double error=(I(16*2.2204460492503131e-16*(depth+1))*(I(std::abs(a))*mag+std::abs(c))+8.9002954340288055e-308).h;return {v,a,c,error};}
I nativebox(SCIP* scip,SCIP_VAR*v,double f){double l=SCIPvarGetLbGlobal(v),h=SCIPvarGetUbGlobal(v);if(SCIPisInfinity(scip,-l)||SCIPisInfinity(scip,h))return I(-inf,inf);double e=(I(f)*std::max({1.,std::abs(l),std::abs(h)})/(I(1)-f)).h;return I(dn(l-e),up(h+e));}
struct Envelope {Reader&rd;std::vector<Map> maps;std::vector<I>boxes;std::vector<double>errors;double f;
   Envelope(Reader&R):rd(R){double fac=1;if(SCIPgetRealParam(rd.scip,"numerics/checkfeastolfac",&fac)!=SCIP_OKAY)throw Refuse();f=up(SCIPfeastol(rd.scip)*std::max(1.,fac));if(f>=.01)throw Refuse();for(auto v:rd.vars){Map m;try{m=mapping(rd.scip,v);}catch(Refuse&){m={v,1,0,inf};}maps.push_back(m);I box;try{box=m.scalar==0?I(m.constant):I(m.scalar)*nativebox(rd.scip,m.var,f)+m.constant;box=box+I(-m.error,m.error);boxes.push_back(box);errors.push_back(m.error);}catch(Refuse&){boxes.push_back(I(-inf,inf));errors.push_back(inf);}}}
   Poly substitute(const Poly&p){Poly result;for(auto term:p){if(term.first.first==-2){add(result,key(-2),term.second,rd.budget);continue;}Poly v{{key(-1),term.second}};for(int id:{term.first.first,term.first.second})if(id!=-1){if(id==-2){v=times(v,{{key(-2),1}},rd.budget);continue;}const Map&m=maps[id];Poly factor;if(m.scalar!=0)factor[key(rd.index(m.var))]=m.scalar;if(m.constant!=0)factor[key(-1)]=m.constant;v=times(v,factor,rd.budget);}result=plus(result,v,rd.budget);}return result;}
   double allowance(const Row&row){
      // Trace the actual transformed check, including varbound upgrades and exact
      // elimination. A changed scale or unsupported presolve representation refuses.
      SCIP_CONS* tc=nullptr;if(SCIPgetTransformedCons(rd.scip,row.cons,&tc)!=SCIP_OKAY)throw Refuse();Poly expected=substitute(row.p),rad=substitute(row.rad);double constant=expected[key(-1)];expected.erase(key(-1));double l=std::isfinite(row.l)?exadd(row.l,-constant):-inf,h=std::isfinite(row.h)?exadd(row.h,-constant):inf;
      double scale=std::max({1.,std::isfinite(row.l)?std::abs(row.l):0.,std::isfinite(row.h)?std::abs(row.h):0.});double transformederror=0;
      if(expected.empty()&&rad.empty()){if(!(l<=0&&h>=0))throw Refuse();}
      else {
         if(!tc||SCIPconsIsDeleted(tc))throw Refuse();Row tr=rd.row(tc);if(tr.p!=expected||tr.rad!=rad||tr.l!=l||tr.h!=h)throw Refuse();
         // The reader may have inserted active transformed variables. Their
         // boxes require no reconstruction and are used only for evaluator error.
         while(boxes.size()<rd.vars.size()){SCIP_VAR*v=rd.vars[boxes.size()];I box=nativebox(rd.scip,v,f);if(!std::isfinite(box.l)||!std::isfinite(box.h)){for(size_t j=0;j<maps.size();++j)if(maps[j].var==v&&maps[j].scalar!=0&&std::isfinite(boxes[j].l)&&std::isfinite(boxes[j].h)){box=(boxes[j]-maps[j].constant)/maps[j].scalar;break;}}boxes.push_back(box);errors.push_back(0);}
         transformederror=eval(tr.tree,boxes,errors).error;
         if(tr.linear){Eval a=eval(tr.tree,boxes,errors);scale=std::max(scale,a.value.mag());}
         if(std::isfinite(l))scale=std::max(scale,std::abs(l));if(std::isfinite(h))scale=std::max(scale,std::abs(h));
      }
      // A relative envelope also dominates nonlinear's absolute comparison.
      Eval original=eval(row.tree,boxes,errors);scale=std::max(scale,original.value.mag());return (I(f)*scale/(I(1)-f)+original.error+transformederror).h;
   }
};
int carrierdepth(T t,int id){if(t->op=='v')return t->var==id?0:-1;if(t->op=='c')return -1;int found=-1;for(size_t i=0;i<t->ch.size();++i){int d=carrierdepth(t->ch[i],id);if(d>=0){if(found>=0||t->op!='+'||std::abs(t->coefs[i])!=1)throw Refuse();found=d+1;}}return found;}
struct Certificate {int carrier;double lower,upper;};
Certificate certificate(Reader&rd,const std::vector<Row>&rows,const Block&block,Envelope&env){
   int n=(int)block.x.size();Budget budget(2000000);std::vector<I>xb,yb;for(int i:block.x)xb.push_back(env.boxes[i]);for(int i:block.y)yb.push_back(env.boxes[i]);double eps=0;
   if(block.mode!=1){double xl=inf,xh=-inf,yl=inf,yh=-inf;for(I x:xb){xl=std::min(xl,x.l);xh=std::max(xh,x.h);}for(I y:yb){yl=std::min(yl,y.l);yh=std::max(yh,y.h);}double W=(I(xh)-xl).h,H=(I(yh)-yl).h;double geom=block.mode==2?(I(W)*W+I(H)*H).h:root(I(W)*W+I(H)*H).h;env.boxes[block.carrier]=I(0);env.errors[block.carrier]=0;double coarse=0;for(auto pair:block.pairs){const Row&r=rows[pair.second.first];int depth=carrierdepth(r.tree,block.carrier);if(depth<0)throw Refuse();double alpha=up(16*2.2204460492503131e-16*(depth+1));double base=eval(r.tree,env.boxes,env.errors).error;double scale=std::max({1.,std::abs(std::isfinite(r.l)?r.l:0),std::abs(std::isfinite(r.h)?r.h:0),eval(r.tree,env.boxes,env.errors).value.mag()});coarse=std::max(coarse,((I(geom)+base+I(env.f)*scale)/(I(1)-env.f-alpha)).h);}env.boxes[block.carrier]=block.sign==1?I(0,coarse):I(-coarse,0);}
   for(auto p:block.pairs)eps=std::max(eps,env.allowance(rows[p.second.first]));
   if(block.mode!=1){double xl=inf,xh=-inf,yl=inf,yh=-inf;for(I x:xb){xl=std::min(xl,x.l);xh=std::max(xh,x.h);}for(I y:yb){yl=std::min(yl,y.l);yh=std::max(yh,y.h);}double W=(I(xh)-xl).h,H=(I(yh)-yl).h;double lo=0,hi=root(I(W)*W+I(H)*H).h;double oler=((I(W)+H+root((I(W)+H)*(I(W)+H)+I(8*(n-1))*W*H/root(I(3))))/(2*(n-1))).h;hi=std::min(hi,oler);for(int k=0;k<48;++k){double m=lo+(hi-lo)/2;double s=(I(m)*m).l;if(composition(n,s,H,budget)>W||composition(n,s,W,budget)>H)hi=m;else lo=m;}double cap=block.mode==2?(I(hi)*hi+eps).h:(I(hi)+eps).h;return {block.carrier,block.sign==1?-inf:-cap,block.sign==1?cap:inf};}
   double wall=0;for(int i:block.walls)wall=std::max(wall,env.allowance(rows[i]));for(int i:block.x)wall=std::max(wall,up(std::abs(env.boxes[i].l-SCIPvarGetLbOriginal(rd.vars[i]))));for(int i:block.y)wall=std::max(wall,up(std::abs(env.boxes[i].l-SCIPvarGetLbOriginal(rd.vars[i]))));std::vector<double>r;for(double v:block.r)r.push_back((I(v)-wall).l);std::vector<std::vector<double>>s(n,std::vector<double>(n));for(auto pair:block.pairs){int i=pair.first.first,j=pair.first.second;s[i][j]=s[j][i]=std::max(0.,(I(pair.second.second)-env.allowance(rows[pair.second.first])).l);}
   double a=inf,b=inf;for(int i=0;i<n;++i){a=std::min(a,(I(SCIPvarGetLbOriginal(rd.vars[block.x[i]]))-block.r[i]).l);b=std::min(b,(I(SCIPvarGetLbOriginal(rd.vars[block.y[i]]))-block.r[i]).l);}I W=env.boxes[block.W],H=env.boxes[block.H];for(int i=0;i<n;++i){W.l=std::max(W.l,dn(xb[i].l+r[i]));H.l=std::max(H.l,dn(yb[i].l+r[i]));}if(W.l<0||H.l<0||W.l>W.h||H.l>H.h)throw Refuse();Geometry g(r,s,xb,yb,a,b,budget);double area;
   if(block.W==block.H){double lo=std::max(W.l,H.l),hi=std::min(W.h,H.h);for(int k=0;k<48;++k){double mid=lo+(hi-lo)/2;if(std::max(g.requirement(mid),g.requirement(mid,true))>mid)lo=mid;else hi=mid;}area=(I(lo)*lo).l;}
   else {struct Cell{double l,h,value;};std::vector<Cell>cells{{H.l,H.h,(I(W.l)*H.l).l}};while(cells.size()<128&&budget.left>1000){auto it=std::min_element(cells.begin(),cells.end(),[](Cell x,Cell y){return x.value<y.value;});Cell c=*it;cells.erase(it);double mid=c.l+(c.h-c.l)/2;if(mid==c.l||mid==c.h){cells.push_back(c);break;}for(Cell v:{Cell{c.l,mid,0},Cell{mid,c.h,0}}){double bound=(I(W.l)*v.l).l;try{double req=g.requirement(v.h),l=W.l,h=W.h;for(int k=0;k<12;++k){double m=l+(h-l)/2;if(g.requirement(m,true)>v.h)l=m;else h=m;}bound=std::max(bound,(I(std::max({W.l,req,l}))*v.l).l);}catch(Refuse&){}v.value=std::max(c.value,bound);cells.push_back(v);}}area=inf;for(Cell c:cells)area=std::min(area,c.value);}
   double error=(I(env.allowance(rows[block.product]))+env.allowance(rows[block.link])).h;return {block.carrier,(I(area)-block.offset-error).l,inf};
}
struct Data {SCIP_Bool enabled=FALSE;int filter=-1;bool done=false;std::unique_ptr<Reader>reader;std::vector<Row>rows;std::vector<Block>blocks;};
SCIP_DECL_EVENTINIT(init){auto*d=reinterpret_cast<Data*>(SCIPeventhdlrGetData(eventhdlr));if(!d->enabled)return SCIP_OKAY;d->done=false;d->reader.reset(new Reader(scip));d->rows.clear();d->blocks.clear();try{auto cs=SCIPgetOrigConss(scip);int n=SCIPgetNOrigConss(scip);if(n>100000)throw Refuse();for(int i=0;i<n;++i){try{d->rows.push_back(d->reader->row(cs[i]));}catch(Refuse&){if(d->reader->budget.left<0)throw;}}d->blocks=recognize(*d->reader,d->rows);}catch(Refuse&){d->blocks.clear();}SCIP_CALL(SCIPcatchEvent(scip,SCIP_EVENTTYPE_NODEFOCUSED,eventhdlr,nullptr,&d->filter));return SCIP_OKAY;}
SCIP_DECL_EVENTEXEC(execute){auto*d=reinterpret_cast<Data*>(SCIPeventhdlrGetData(eventhdlr));if(d->done||SCIPgetDepth(scip)!=0)return SCIP_OKAY;d->done=true;auto start=std::chrono::steady_clock::now();bool acted=false;
   for(const Block& b:d->blocks){try{Envelope env(*d->reader);Certificate c=certificate(*d->reader,d->rows,b,env);if(b.mode==1&&c.lower+SCIPgetOrigObjoffset(scip)<=SCIPgetDualbound(scip))continue;Map m=mapping(scip,d->reader->vars[c.carrier]);if(m.scalar==0){if(m.constant<c.lower||m.constant>c.upper)throw Refuse();continue;}double lower=c.lower,upper=c.upper;if(std::isfinite(lower))lower=((I(lower)-m.constant-I(-m.error,m.error))/m.scalar).l;if(std::isfinite(upper))upper=((I(upper)-m.constant-I(-m.error,m.error))/m.scalar).h;if(m.scalar<0){std::swap(lower,upper); // Recompute the endpoint directions after reversing the affine map.
            lower=std::isfinite(c.upper)?((I(c.upper)-m.constant-I(-m.error,m.error))/m.scalar).l:-inf;upper=std::isfinite(c.lower)?((I(c.lower)-m.constant-I(-m.error,m.error))/m.scalar).h:inf;}
         if(lower>SCIPvarGetUbGlobal(m.var)||upper<SCIPvarGetLbGlobal(m.var))throw Refuse();if(std::isfinite(lower)&&SCIPisGT(scip,lower,SCIPvarGetLbGlobal(m.var))){SCIP_CALL(SCIPchgVarLbGlobal(scip,m.var,lower));acted=true;}if(std::isfinite(upper)&&SCIPisLT(scip,upper,SCIPvarGetUbGlobal(m.var))){SCIP_CALL(SCIPchgVarUbGlobal(scip,m.var,upper));acted=true;}
      }catch(Refuse&){}
   }
   double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();SCIPinfoMessage(scip,nullptr,"[feature] name=packingfloors applicable=%d acted=%d seconds=%.9f\n",!d->blocks.empty(),acted,seconds);return SCIP_OKAY;
}
SCIP_DECL_EVENTINITSOL(startSolve){auto*d=reinterpret_cast<Data*>(SCIPeventhdlrGetData(eventhdlr));d->done=false;return SCIP_OKAY;}
SCIP_DECL_EVENTEXIT(exitEvent){auto*d=reinterpret_cast<Data*>(SCIPeventhdlrGetData(eventhdlr));if(d->filter>=0){SCIP_CALL(SCIPdropEvent(scip,SCIP_EVENTTYPE_NODEFOCUSED,eventhdlr,nullptr,d->filter));d->filter=-1;}d->reader.reset();d->rows.clear();d->blocks.clear();return SCIP_OKAY;}
SCIP_DECL_EVENTFREE(freeEvent){delete reinterpret_cast<Data*>(SCIPeventhdlrGetData(eventhdlr));return SCIP_OKAY;}
} // namespace
extern "C" SCIP_RETCODE SCIPincludeEventhdlrPackingfloors(SCIP* scip){SCIP_EVENTHDLR*h=nullptr;Data*d=new Data;SCIP_CALL(SCIPincludeEventhdlrBasic(scip,&h,"packingfloors","certified planar packing carrier bounds",execute,reinterpret_cast<SCIP_EVENTHDLRDATA*>(d)));SCIP_CALL(SCIPsetEventhdlrInit(scip,h,init));SCIP_CALL(SCIPsetEventhdlrExit(scip,h,exitEvent));SCIP_CALL(SCIPsetEventhdlrInitsol(scip,h,startSolve));SCIP_CALL(SCIPsetEventhdlrFree(scip,h,freeEvent));SCIP_CALL(SCIPaddBoolParam(scip,"constraints/packingfloors/enabled","enable certified planar packing carrier bounds",&d->enabled,FALSE,FALSE,nullptr,nullptr));return SCIP_OKAY;}
