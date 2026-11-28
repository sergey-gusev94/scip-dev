/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
/** @file frustratedcycles_graph.hpp
 *  @brief Private budgeted search and outward certificate arithmetic.
 */
#ifndef SCIP_FRUSTRATEDCYCLES_GRAPH_HPP
#define SCIP_FRUSTRATEDCYCLES_GRAPH_HPP

#include "scip/intervalarith.h"
#include <algorithm>
#include <cfloat>
#include <functional>
#include <cmath>
#include <cstdint>
#include <map>
#include <queue>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

namespace frustratedcycles
{
struct Refusal : std::runtime_error { explicit Refusal(std::string why) : std::runtime_error(std::move(why)) {} };

struct Interval
{
   SCIP_INTERVAL value;
   explicit Interval(double point = 0.0) { SCIPintervalSet(&value, point); }
   Interval(double lo, double hi) { SCIPintervalSetBounds(&value, lo, hi); }
   double lo() const { return SCIPintervalGetInf(value); }
   double hi() const { return SCIPintervalGetSup(value); }
   bool point() const { return lo() == hi(); }
   bool zero() const { return lo() == 0.0 && hi() == 0.0; }
   double magnitude() const { return std::max(std::abs(lo()), std::abs(hi())); }
   Interval checked() const
   {
      if( !std::isfinite(lo()) || !std::isfinite(hi()) || lo() <= -DBL_MAX || hi() >= DBL_MAX || lo() > hi() )
         throw Refusal("nonfinite arithmetic enclosure");
      return *this;
   }
};
inline Interval operator+(Interval a, Interval b)
{ Interval r; SCIPintervalAdd(DBL_MAX, &r.value, a.value, b.value); return r.checked(); }
inline Interval operator-(Interval a, Interval b)
{ Interval r; SCIPintervalSub(DBL_MAX, &r.value, a.value, b.value); return r.checked(); }
inline Interval operator-(Interval a) { return Interval(-a.hi(), -a.lo()); }
inline Interval operator*(Interval a, Interval b)
{ Interval r; SCIPintervalMul(DBL_MAX, &r.value, a.value, b.value); return r.checked(); }
inline Interval operator/(Interval a, Interval b)
{
   if( b.lo() <= 0.0 && b.hi() >= 0.0 ) throw Refusal("division through zero");
   Interval r; SCIPintervalDiv(DBL_MAX, &r.value, a.value, b.value); return r.checked();
}

struct Atom { int u; int v; double capacity; bool odd; };
struct Support { std::vector<int> edges; double weight; };
struct Step { int edge; bool odd; };
using Cycle = std::vector<Step>;
using Packing = std::vector<Support>;

class Graph
{
   struct Label
   {
      double length; int vertex;
      bool operator<(const Label& other) const
      { return length != other.length ? length > other.length : vertex > other.vertex; }
   };
   struct Parent { int vertex = -1; int edge = -1; bool odd = false; };
   std::vector<std::vector<std::pair<int,int>>> adjacency;
   std::vector<std::pair<int,int>> endpoints;

   static Cycle simpleOddPart(std::vector<int> vertices, Cycle edges)
   {
      for( ;; )
      {
         std::unordered_map<int,int> first;
         bool split = false;
         for( int j = 0; j < static_cast<int>(vertices.size()); ++j )
         {
            auto found = first.find(vertices[j] / 2);
            if( found == first.end() ) { first.emplace(vertices[j] / 2, j); continue; }
            int i = found->second;
            if( i == 0 && j + 1 == static_cast<int>(vertices.size()) ) continue;
            if( (vertices[i] ^ vertices[j]) & 1 )
            {
               vertices = std::vector<int>(vertices.begin()+i, vertices.begin()+j+1);
               edges = Cycle(edges.begin()+i, edges.begin()+j);
            }
            else
            {
               vertices.erase(vertices.begin()+i, vertices.begin()+j);
               edges.erase(edges.begin()+i, edges.begin()+j);
            }
            split = true; break;
         }
         if( !split )
         {
            bool odd = false;
            for( const auto& edge : edges ) odd ^= edge.odd;
            return odd && edges.size() >= 3 ? edges : Cycle();
         }
      }
   }

public:
   const std::vector<Atom>& atoms;
   explicit Graph(const std::vector<Atom>& input) : atoms(input)
   {
      if( input.size() > 200000 ) throw Refusal("atom graph budget");
      std::map<int,int> vertices;
      for( const auto& edge : input )
      {
         if( edge.u < 0 || edge.v < 0 || edge.u == edge.v || !std::isfinite(edge.capacity) || edge.capacity <= 0.0 )
            throw Refusal("invalid atom graph");
         vertices.emplace(edge.u, 0); vertices.emplace(edge.v, 0);
      }
      int next = 0;
      for( auto& vertex : vertices ) vertex.second = next++;
      adjacency.resize(vertices.size());
      std::map<std::pair<int,int>,int> unique;
      for( int i = 0; i < static_cast<int>(input.size()); ++i )
      {
         int u = vertices.at(input[i].u), v = vertices.at(input[i].v);
         if( !unique.emplace(std::minmax(u,v), i).second ) throw Refusal("repeated atom edge");
         endpoints.emplace_back(u,v);
         adjacency[u].emplace_back(v,i); adjacency[v].emplace_back(u,i);
      }
      for( auto& neighbours : adjacency ) std::sort(neighbours.begin(), neighbours.end());
   }
   int nvertices() const { return static_cast<int>(adjacency.size()); }

   /** stop() is polled every 4096 arc scans; when it returns true, the search returns no cycle. */
   Cycle shortest(int root, const std::vector<double>& length, bool separation, double threshold,
      std::uint64_t& scans, std::uint64_t limit, const std::function<bool()>& stop = nullptr) const
   {
      int start = 2*root, target = start+1;
      std::vector<double> distance(2*adjacency.size(), INFINITY);
      std::vector<Parent> parent(distance.size());
      std::priority_queue<Label> heap;
      distance[start] = 0.0; heap.push({0.0,start});
      while( !heap.empty() )
      {
         Label label = heap.top(); heap.pop();
         if( label.length != distance[label.vertex] ) continue;
         if( label.length >= threshold ) break;
         if( label.vertex == target )
         {
            std::vector<int> vertices{target}; Cycle result;
            for( int cursor = target; cursor != start; )
            {
               const Parent& step = parent[cursor];
               if( step.vertex < 0 ) throw Refusal("invalid shortest-path parent");
               result.push_back({step.edge,step.odd}); vertices.push_back(step.vertex); cursor = step.vertex;
            }
            std::reverse(result.begin(), result.end()); std::reverse(vertices.begin(), vertices.end());
            return simpleOddPart(std::move(vertices), std::move(result));
         }
         for( const auto& neighbour : adjacency[label.vertex/2] )
         {
            for( int choice = 0; choice < (separation ? 2 : 1); ++choice )
            {
               if( scans >= limit ) return Cycle();
               ++scans;
               if( stop && scans%4096 == 0 && stop() ) return Cycle();
               int edge = neighbour.second;
               bool odd = separation ? choice != 0 : atoms[edge].odd;
               double cost = separation && odd ? 1.0-length[edge] : length[edge];
               double candidate = label.length+cost;
               int destination = 2*neighbour.first + ((label.vertex&1)^static_cast<int>(odd));
               if( candidate < threshold && candidate < distance[destination] )
               {
                  distance[destination] = candidate; parent[destination] = {label.vertex,edge,odd};
                  heap.push({candidate,destination});
               }
            }
         }
      }
      return Cycle();
   }

   Packing shortPacking(std::uint64_t& scans, std::uint64_t limit = 50000000) const
   {
      std::uint64_t wedges = 0;
      for( const auto& neighbours : adjacency ) wedges += neighbours.size()*neighbours.size();
      if( wedges > limit ) return Packing();
      std::map<std::pair<int,int>,int> index;
      for( int e = 0; e < static_cast<int>(atoms.size()); ++e ) index.emplace(std::minmax(endpoints[e].first,endpoints[e].second),e);
      std::vector<double> residual;
      for( const auto& edge : atoms ) residual.push_back(edge.capacity);
      Packing support; std::size_t incidence = 0;
      auto route = [&](std::vector<int> edges)
      {
         if( incidence+edges.size() > 1000000 ) return;
         double gamma = INFINITY;
         for( int e : edges ) gamma = std::min(gamma,residual[e]);
         if( !std::isfinite(gamma) || gamma <= 0.0 ) return;
         for( int e : edges ) residual[e] = std::max(0.0,residual[e]-gamma);
         incidence += edges.size(); support.push_back({std::move(edges),gamma});
      };
      for( int u = 0; u < nvertices(); ++u )
         for( const auto& a : adjacency[u] ) if( a.first > u )
            for( const auto& b : adjacency[a.first] )
            {
               if( scans >= limit ) return support;
               ++scans;
               if( b.first <= a.first ) continue;
               auto chord = index.find({u,b.first});
               if( chord != index.end() && (atoms[a.second].odd ^ atoms[b.second].odd ^ atoms[chord->second].odd) )
                  route({a.second,b.second,chord->second});
            }
      using Paths = std::pair<std::vector<std::pair<int,int>>,std::vector<std::pair<int,int>>>;
      for( int u = 0; u < nvertices(); ++u )
      {
         std::map<int,Paths> paths;
         for( const auto& a : adjacency[u] )
            for( const auto& b : adjacency[a.first] )
            {
               if( scans >= limit ) return support;
               ++scans;
               if( b.first <= u ) continue;
               auto& pair = paths[b.first];
               auto& list = atoms[a.second].odd ^ atoms[b.second].odd ? pair.second : pair.first;
               list.emplace_back(a.second,b.second);
            }
         for( const auto& entry : paths )
         {
            const auto& a = entry.second.first; const auto& b = entry.second.second;
            std::size_t i = 0, j = 0;
            while( i < a.size() && j < b.size() && incidence+4 <= 1000000 )
            {
               if( residual[a[i].first] <= 0.0 || residual[a[i].second] <= 0.0 ) { ++i; continue; }
               if( residual[b[j].first] <= 0.0 || residual[b[j].second] <= 0.0 ) { ++j; continue; }
               route({a[i].first,a[i].second,b[j].first,b[j].second});
            }
         }
      }
      return support;
   }

   std::vector<Cycle> shortSeparate(const std::vector<double>& values,std::uint64_t& scans,
      std::uint64_t limit=100000000,std::size_t rowlimit=500) const
   {
      std::vector<Cycle> result;
      if(values.size()!=atoms.size()) throw Refusal("short LP value layout");
      std::uint64_t wedges=0;
      for(const auto& list:adjacency)
      {
         std::uint64_t d=list.size();
         if(d && d>50000000/d) return result;
         wedges+=d*d; if(wedges>50000000) return result;
      }
      std::map<std::pair<int,int>,int> index;
      for(std::size_t e=0;e<endpoints.size();++e) index.emplace(std::minmax(endpoints[e].first,endpoints[e].second),static_cast<int>(e));
      auto inspect=[&](const std::vector<int>& edges)
      {
         for(unsigned mask=1;mask<(1U<<edges.size());++mask)
         {
            if(scans>=limit || result.size()>=rowlimit) return;
            ++scans; bool odd=false; double cost=0;
            for(std::size_t j=0;j<edges.size();++j)
            { bool bit=(mask&(1U<<j))!=0; odd^=bit; double t=std::max(0.0,std::min(1.0,values[edges[j]])); cost+=bit ? 1-t : t; }
            if(odd && cost<1-1e-6)
            { Cycle row; for(std::size_t j=0;j<edges.size();++j) row.push_back({edges[j],(mask&(1U<<j))!=0}); result.push_back(std::move(row)); }
         }
      };
      for(int u=0;u<nvertices();++u)
      {
         for(const auto& a:adjacency[u]) if(a.first>u)
            for(const auto& b:adjacency[a.first])
            {
               if(scans>=limit || result.size()>=rowlimit) return result;
               ++scans; if(b.first<=a.first) continue;
               auto closing=index.find({u,b.first});
               if(closing!=index.end()) inspect({a.second,b.second,closing->second});
            }
         std::map<int,std::vector<std::tuple<int,int,int>>> paths;
         for(const auto& a:adjacency[u]) if(a.first>u)
            for(const auto& b:adjacency[a.first])
            {
               if(scans>=limit || result.size()>=rowlimit) return result;
               ++scans; if(b.first<=u || index.count({u,b.first})) continue;
               auto& list=paths[b.first];
               for(const auto& path:list)
               {
                  if(scans>=limit || result.size()>=rowlimit) return result;
                  ++scans; int middle=std::get<0>(path);
                  if(middle==a.first || index.count(std::minmax(middle,a.first))) continue;
                  inspect({a.second,b.second,std::get<2>(path),std::get<1>(path)});
               }
               list.emplace_back(a.first,a.second,b.second);
            }
      }
      return result;
   }

   /** The search ends at the scan limit, or when stop() returns true; either way the cycles found so far are
    *  a valid proposal for certify(). */
   Packing longPacking(std::uint64_t& scans, std::uint64_t limit = 100000000,
      const std::function<bool()>& stop = nullptr) const
   {
      if( atoms.empty() ) return Packing();
      double maximum = 0.0;
      for( const auto& edge : atoms ) maximum = std::max(maximum,edge.capacity);
      double minimum = INFINITY; int retained = 0;
      for( const auto& edge : atoms ) if( edge.capacity >= std::ldexp(maximum,-30) )
      { minimum = std::min(minimum,edge.capacity); ++retained; }
      double delta = 1.2*std::pow(1.2*retained*maximum/minimum,-5.0);
      if( !std::isnormal(delta) ) return Packing();
      std::vector<double> length;
      for( const auto& edge : atoms )
      {
         double d = edge.capacity < std::ldexp(maximum,-30) ? INFINITY : delta*maximum/edge.capacity;
         if( std::isfinite(d) && !std::isnormal(d) ) return Packing();
         length.push_back(d);
      }
      Packing support; std::size_t incidence = 0;
      auto halted = [&]() { return scans >= limit || (stop && stop()); };
      for( double phase = delta; phase < 1.0 && !halted(); phase *= 1.2 )
         for( int root = 0; root < nvertices() && !halted(); ++root )
            for( ;; )
            {
               if( stop && stop() ) break;
               Cycle cycle = shortest(root,length,false,std::min(1.0,1.2*phase),scans,limit,stop);
               if( cycle.empty() ) break;
               if( incidence+cycle.size() > 1000000 ) return support;
               double gamma = INFINITY;
               for( const auto& step : cycle ) gamma = std::min(gamma,atoms[step.edge].capacity);
               Support item; item.weight = gamma;
               for( const auto& step : cycle )
               {
                  length[step.edge] *= 1.0+0.2*gamma/atoms[step.edge].capacity;
                  item.edges.push_back(step.edge);
               }
               incidence += cycle.size(); support.push_back(std::move(item));
               if( scans >= limit ) break;
            }
      return support;
   }

   /** Independent interval checker; searches never authorize a lower bound. */
   Interval certify(Interval constant, const Packing& proposal, std::size_t& bestprefix) const
   {
      std::vector<Interval> loads(atoms.size());
      Interval total; double congestion = 1.0; double best = constant.lo(); bestprefix = 0;
      std::size_t incidence = 0;
      for( std::size_t k = 0; k < proposal.size(); ++k )
      {
         const Support& item = proposal[k];
         if( !std::isfinite(item.weight) || item.weight < 0.0 || item.edges.empty() ) throw Refusal("invalid support weight");
         incidence += item.edges.size();
         if( incidence > 1000000 ) throw Refusal("support storage budget");
         std::map<int,int> degrees; bool odd = false;
         for( int id : item.edges )
         {
            if( id < 0 || id >= static_cast<int>(atoms.size()) ) throw Refusal("foreign support edge");
            const Atom& edge = atoms[id];
            ++degrees[edge.u]; ++degrees[edge.v]; odd ^= edge.odd;
            loads[id] = loads[id]+Interval(item.weight);
            congestion = std::max(congestion,(loads[id]/Interval(edge.capacity)).hi());
         }
         if( !odd ) throw Refusal("even support parity");
         for( const auto& vertex : degrees ) if( vertex.second%2 ) throw Refusal("odd support degree");
         total = total+Interval(item.weight);
         double bound = (constant+total/Interval(congestion)).lo();
         if( bound > best ) { best = bound; bestprefix = k+1; }
      }
      return Interval(best);
   }
};
}
#endif
