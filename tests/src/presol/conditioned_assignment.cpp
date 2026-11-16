/* Exact signed certificates, independently compared with complete enumeration. */
#ifdef NDEBUG
#undef NDEBUG
#endif
#include "scip/conditioned_assignment.hpp"
#include <cassert>
#include <random>
using namespace conditioned_assignment;
static void certificates()
{
   Budget work;
   std::vector<std::vector<Rational>> costs{{Rational(-3)/2,4},{2,-1}};
   assert(assignment(costs,work)==Rational(-5)/2);
   std::vector<std::pair<int,int>> edges{{0,1},{0,1},{0,2},{1,2},{1,4},{2,4},{3,4}};
   std::mt19937 rng(19);
   for(int trial=0;trial<100;++trial)
   {
      Model m; m.linear.resize(edges.size()); m.pair.assign(edges.size(),std::vector<Cost>(edges.size()));
      m.rows.resize(5);
      for(int a=0;a<5;++a) m.rows[a].lower=m.rows[a].upper=(a==0)-(a==4);
      for(int h=0;h<int(edges.size());++h)
      {
         m.rows[edges[h].first].entries[h]=1; m.rows[edges[h].second].entries[h]=-1;
         m.linear[h]=int(rng()%11)-5;
         for(int j=0;j<h;++j) m.pair[h][j]=m.pair[j][h]=int(rng()%11)-5;
      }
      auto d=dag(m,work); assert(d);
      std::optional<Cost> optimum; std::vector<int> prefix;
      std::function<void(int)> enumerate=[&](int a)
      {
         if(a==d->sink) { auto value=pathValue(m,prefix,*d); if(!optimum || value<*optimum) optimum=value; }
         for(int h:d->outgoing[a]) { prefix.push_back(h); enumerate(d->head[h]); prefix.pop_back(); }
      };
      enumerate(d->source);
      auto answer=search(m,*d,work);
      assert(answer.completed && answer.optimum==optimum && answer.lower==*optimum);
      assert(pathValue(m,answer.winner,*d)==*optimum);
      m.linear[0]=int64_t(1)<<62;
      bool refused=false;
      try { (void)search(m,*d,work); } catch(const Refusal&) { refused=true; }
      assert(refused);
   }
   Model m; m.linear.assign(4,0); m.pair.assign(4,std::vector<Cost>(4));
   Row a,b,c,d;
   a.entries={{0,1},{1,1}};a.lower=a.upper=1;
   b.entries={{2,1},{3,1}};b.lower=b.upper=1;
   c.entries={{0,2},{2,1}};c.upper=1;
   d.entries={{1,2},{3,1}};d.upper=3;
   m.rows={a,b,c,d};m.pair[0][1]=m.pair[1][0]=1000000;
   auto g=grid(m,work);assert(g);
   auto answer=gridFloor(m,*g,work);assert(answer.omitted==1 && answer.lower==0);
   m.rows[3].entries.clear();assert(!grid(m,work));
   assert(ceil(Rational(-3)/2)==-1 && ceil(Rational(3)/2)==2);
   Rational x=Rational(Integer(1)<<100)/3;
   assert(x*3==Rational(Integer(1)<<100));
}
#ifdef CONDITIONED_STANDALONE
int main() { certificates(); }
#else
#include "include/scip_test.h"
Test(onehotfloor, conditioned_certificates) { certificates(); }
#endif
