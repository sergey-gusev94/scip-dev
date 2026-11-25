/* Copyright (c) 2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */
#ifndef SCIP_CONDITIONED_ASSIGNMENT_HPP
#define SCIP_CONDITIONED_ASSIGNMENT_HPP

#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <cstdint>
#include <functional>
#include <map>
#include <numeric>
#include <optional>
#include <stdexcept>
#include <tuple>
#include <vector>

namespace conditioned_assignment
{
using Integer = boost::multiprecision::cpp_int;
using Rational = boost::multiprecision::cpp_rational;
using Cost = int64_t;
struct Refusal : std::runtime_error { using std::runtime_error::runtime_error; };
struct Budget
{
   uint64_t left = 20000000;
   uint64_t arcs = 100000000;
   std::function<bool()> stopped = [] { return false; };
   void spend(uint64_t n = 1)
   {
      if( n > left || stopped() ) throw Refusal("work or time budget");
      left -= n;
   }
   void arc()
   {
      if( arcs == 0 ) throw Refusal("path arc budget");
      --arcs;
      if( (arcs & 1023) == 0 && stopped() ) throw Refusal("path deadline");
   }
   void rational(const Rational& x)
   {
      const Integer a = numerator(x) < 0 ? -numerator(x) : numerator(x);
      if( (a != 0 && boost::multiprecision::msb(a) >= 512)
         || boost::multiprecision::msb(denominator(x)) >= 512 )
         throw Refusal("rational bit limit");
   }
};
struct Row
{
   std::map<int, Cost> entries;
   std::optional<Cost> lower, upper;
   bool equality(Cost side) const { return lower && upper && *lower == side && *upper == side; }
};
struct Model
{
   Cost constant = 0;
   std::vector<Cost> linear;
   std::vector<std::vector<Cost>> pair;
   std::vector<Row> rows;
   int size() const { return int(linear.size()); }
};
struct Certificate
{
   Rational lower = 0;
   bool applicable = false;
   bool completed = false;
   bool dag = false;
   std::vector<int> winner;
   std::optional<Cost> optimum;
   uint64_t nodes = 0;
   int omitted = 0;
};
inline Integer ceil(const Rational& x)
{
   Integer n = numerator(x), d = denominator(x);
   Integer z = n / d;
   if( n > 0 && n % d != 0 ) ++z;
   return z;
}
inline Rational assignment(const std::vector<std::vector<Rational>>& cost, Budget& work)
{
   const int n = int(cost.size());
   std::vector<Rational> u(n+1), v(n+1);
   std::vector<int> matching(n+1), previous(n+1);
   for( int i = 1; i <= n; ++i )
   {
      matching[0] = i;
      int column = 0;
      std::vector<std::optional<Rational>> distance(n+1);
      std::vector<bool> used(n+1, false);
      do
      {
         used[column] = true;
         int row = matching[column], next = -1;
         std::optional<Rational> step;
         for( int j = 1; j <= n; ++j ) if( !used[j] )
         {
            work.spend();
            Rational reduced = cost[row-1][j-1] - u[row] - v[j];
            work.rational(reduced);
            if( !distance[j] || reduced < *distance[j] )
            { distance[j] = reduced; previous[j] = column; }
            if( !step || *distance[j] < *step ) { step = distance[j]; next = j; }
         }
         if( !step ) throw Refusal("empty assignment");
         for( int j = 0; j <= n; ++j )
         {
            if( used[j] ) { u[matching[j]] += *step; v[j] -= *step; }
            else if( distance[j] ) *distance[j] -= *step;
         }
         column = next;
      } while( matching[column] != 0 );
      do
      {
         int next = previous[column];
         matching[column] = matching[next];
         column = next;
      } while( column != 0 );
   }
   Rational primal = 0, dual = 0;
   for( int i = 1; i <= n; ++i )
   {
      primal += cost[matching[i]-1][i-1]; dual += u[i] + v[i];
      for( int j = 1; j <= n; ++j )
      {
         work.spend();
         if( u[i]+v[j] > cost[i-1][j-1] ) throw Refusal("assignment dual");
      }
   }
   if( primal != dual ) throw Refusal("assignment gap");
   work.rational(dual);
   return dual;
}
struct Grid
{
   std::vector<std::vector<int>> items;
   std::vector<int> item, bin;
   std::vector<Cost> weight, capacity;
   std::vector<bool> equality;
   std::vector<std::pair<std::vector<int>, std::vector<int>>> components;
   std::vector<std::map<int,int>> cell;
};
inline std::optional<Grid> grid(const Model& m, Budget& work)
{
   Grid g; const int n = m.size();
   g.item.assign(n, -1); g.bin.assign(n, -1);
   std::vector<bool> chosen(m.rows.size(), false);
   for( size_t ri = 0; ri < m.rows.size(); ++ri )
   {
      const Row& r = m.rows[ri];
      bool good = r.equality(1) && !r.entries.empty();
      for( auto [v,a] : r.entries ) { work.spend(); good &= a == 1 && g.item[v] < 0; }
      if( !good ) continue;
      chosen[ri] = true;
      std::vector<int> item;
      for( auto [v,a] : r.entries ) { g.item[v] = int(g.items.size()); item.push_back(v); }
      g.items.push_back(item);
   }
   if( std::find(g.item.begin(),g.item.end(),-1) != g.item.end() ) return {};
   g.weight.assign(g.items.size(),0);
   for( size_t ri = 0; ri < m.rows.size(); ++ri ) if( !chosen[ri] )
   {
      const Row& r = m.rows[ri];
      bool good = r.upper && *r.upper >= 0 && (!r.lower || *r.lower == *r.upper);
      std::vector<bool> seen(g.items.size(),false);
      for( auto [v,a] : r.entries )
      {
         work.spend();
         if( a <= 0 || seen[g.item[v]] || g.bin[v] >= 0 ) good = false;
         seen[g.item[v]] = true;
      }
      if( !good || r.entries.empty() ) continue;
      int b = int(g.capacity.size());
      g.capacity.push_back(*r.upper); g.equality.push_back(bool(r.lower));
      for( auto [v,a] : r.entries )
      {
         int k = g.item[v];
         if( g.weight[k] != 0 && g.weight[k] != a ) return {};
         g.weight[k] = a; g.bin[v] = b;
      }
   }
   if( g.capacity.empty() || std::find(g.bin.begin(),g.bin.end(),-1) != g.bin.end() ) return {};
   g.cell.resize(g.items.size());
   for( int v = 0; v < n; ++v )
      if( !g.cell[g.item[v]].emplace(g.bin[v],v).second ) return {};
   std::vector<bool> done(g.items.size(),false);
   for( int first = 0; first < int(g.items.size()); ++first ) if( !done[first] )
   {
      std::vector<int> ks{first}, ls;
      std::vector<bool> ink(g.items.size(),false), inl(g.capacity.size(),false);
      ink[first] = true;
      for( size_t pos = 0; pos < ks.size(); ++pos )
         for( int v : g.items[ks[pos]] ) if( !inl[g.bin[v]] )
         {
            int b = g.bin[v]; inl[b] = true; ls.push_back(b);
            for( int w = 0; w < n; ++w )
            {
               work.spend();
               if( g.bin[w] == b && !ink[g.item[w]] )
               { ink[g.item[w]] = true; ks.push_back(g.item[w]); }
            }
         }
      std::sort(ks.begin(),ks.end()); std::sort(ls.begin(),ls.end());
      bool eq = g.equality[ls.front()];
      for( int k : ks )
      {
         if( g.items[k].size() != ls.size() ) return {};
         for( int l : ls ) if( !g.cell[k].count(l) ) return {};
         if( eq && g.weight[k] != 1 ) return {};
         done[k] = true;
      }
      for( int l : ls ) if( g.equality[l] != eq || (eq && g.capacity[l] != 1) ) return {};
      if( eq && ks.size() != ls.size() ) return {};
      g.components.emplace_back(ks,ls);
   }
   return g;
}
inline std::optional<Rational> transport(const Model& m, const Grid& g, int v,
   const std::vector<int>& allitems, const std::vector<int>& bins, Budget& work)
{
   std::vector<int> items;
   for( int k : allitems ) if( k != g.item[v] ) items.push_back(k);
   std::vector<Rational> capacities;
   Rational total = 0, supply = 0;
   for( int l : bins )
   {
      Rational b = Rational(g.capacity[l]) - (l == g.bin[v] ? g.weight[g.item[v]] : 0);
      if( b < 0 ) return {};
      capacities.push_back(b); total += b;
   }
   for( int k : items ) supply += g.weight[k];
   if( total < supply ) return {};
   if( items.empty() ) return Rational(0);
   if( g.equality[bins.front()] )
   {
      if( total != supply ) return {};
      std::vector<std::vector<Rational>> costs;
      for( int k : items )
      {
         std::vector<Rational> row;
         for( size_t j = 0; j < bins.size(); ++j ) if( capacities[j] != 0 )
            row.emplace_back(m.pair[v][g.cell[k].at(bins[j])]);
         if( row.size() != items.size() ) return {};
         costs.push_back(std::move(row));
      }
      return assignment(costs,work);
   }
   std::vector<Rational> alpha, difference(bins.size(),0), beta;
   int pivot = -1;
   for( int k : items )
   {
      alpha.emplace_back(m.pair[v][g.cell[k].at(bins.front())]);
      for( int l : bins ) if( m.pair[v][g.cell[k].at(l)] != alpha.back() ) pivot = k;
   }
   if( pivot >= 0 )
   {
      for( size_t j = 0; j < bins.size(); ++j )
         difference[j] = Rational(m.pair[v][g.cell[pivot].at(bins[j])])
            - m.pair[v][g.cell[pivot].at(bins.front())];
   }
   size_t coordinate = 0;
   while( coordinate < difference.size() && difference[coordinate] == 0 ) ++coordinate;
   for( size_t i = 0; i < items.size(); ++i )
   {
      int k = items[i]; Rational slope = 0;
      if( coordinate < difference.size() )
         slope = (Rational(m.pair[v][g.cell[k].at(bins[coordinate])])-alpha[i])/difference[coordinate];
      work.rational(slope); beta.push_back(slope);
      for( size_t j = 0; j < bins.size(); ++j )
      {
         work.spend();
         if( Rational(m.pair[v][g.cell[k].at(bins[j])]) != alpha[i]+slope*difference[j] )
            throw Refusal("conditional costs not rank one");
      }
   }
   std::vector<std::pair<Rational,Rational>> sources, sinks;
   Rational answer = 0;
   for( size_t i = 0; i < items.size(); ++i )
   {
      sources.emplace_back(beta[i]/g.weight[items[i]],g.weight[items[i]]); answer += alpha[i];
   }
   sources.emplace_back(0,total-supply);
   for( size_t j = 0; j < bins.size(); ++j ) sinks.emplace_back(difference[j],capacities[j]);
   std::stable_sort(sources.begin(),sources.end(),[](const auto& a,const auto& b){return a.first>b.first;});
   std::stable_sort(sinks.begin(),sinks.end(),[](const auto& a,const auto& b){return a.first<b.first;});
   size_t i = 0, j = 0;
   while( i < sources.size() && j < sinks.size() )
   {
      work.spend(); Rational amount = std::min(sources[i].second,sinks[j].second);
      answer += amount*sources[i].first*sinks[j].first;
      work.rational(answer);
      sources[i].second -= amount; sinks[j].second -= amount;
      if( sources[i].second == 0 ) ++i;
      if( sinks[j].second == 0 ) ++j;
   }
   return answer;
}
inline Certificate gridFloor(const Model& m, const Grid& g, Budget& work)
{
   Certificate result; result.applicable = true;
   std::vector<std::optional<Rational>> cost(m.size());
   for( int v = 0; v < m.size(); ++v )
   {
      std::optional<Rational> value = Rational(m.linear[v]);
      for( const auto& component : g.components )
      {
         auto t = transport(m,g,v,component.first,component.second,work);
         if( !t ) { value.reset(); break; }
         *value += *t/2; work.rational(*value);
      }
      cost[v] = value;
      if( !value ) ++result.omitted;
   }
   Rational master = m.constant;
   for( const auto& component : g.components )
   {
      if( g.equality[component.second.front()] )
      {
         std::vector<std::vector<Rational>> a;
         for( int k : component.first )
         {
            std::vector<Rational> row;
            for( int l : component.second )
            {
               auto val = cost[g.cell[k].at(l)];
               if( !val ) throw Refusal("empty assignment conditioning");
               row.push_back(*val);
            }
            a.push_back(std::move(row));
         }
         master += assignment(a,work);
      }
      else for( int k : component.first )
      {
         std::optional<Rational> best;
         for( int v : g.items[k] ) if( cost[v] && (!best || *cost[v] < *best) ) best = cost[v];
         if( !best ) throw Refusal("empty private master");
         master += *best;
      }
   }
   work.rational(master); result.lower = master; return result;
}
struct Dag
{
   int source = -1, sink = -1;
   std::vector<int> tail, head, order;
   std::vector<std::vector<int>> outgoing;
};
inline std::optional<Dag> dag(const Model& m, Budget& work)
{
   Dag d; int n = m.size(), nodes = int(m.rows.size());
   d.tail.assign(n,-1); d.head.assign(n,-1); d.outgoing.resize(nodes);
   for( int a = 0; a < nodes; ++a )
   {
      const Row& r = m.rows[a];
      if( !r.lower || !r.upper || *r.lower != *r.upper ) return {};
      if( *r.lower == 1 && d.source < 0 ) d.source = a;
      else if( *r.lower == -1 && d.sink < 0 ) d.sink = a;
      else if( *r.lower != 0 ) return {};
      for( auto [h,v] : r.entries )
      {
         work.spend();
         if( v == 1 && d.tail[h] < 0 ) d.tail[h] = a;
         else if( v == -1 && d.head[h] < 0 ) d.head[h] = a;
         else return {};
      }
   }
   if( d.source < 0 || d.sink < 0 ) return {};
   std::vector<int> degree(nodes,0);
   for( int h = 0; h < n; ++h )
   {
      if( d.tail[h] < 0 || d.head[h] < 0 ) return {};
      d.outgoing[d.tail[h]].push_back(h); ++degree[d.head[h]];
   }
   for( int a = 0; a < nodes; ++a ) if( degree[a] == 0 ) d.order.push_back(a);
   for( size_t pos = 0; pos < d.order.size(); ++pos )
      for( int h : d.outgoing[d.order[pos]] ) if( --degree[d.head[h]] == 0 ) d.order.push_back(d.head[h]);
   if( int(d.order.size()) != nodes ) return {};
   return d;
}
inline Cost pathValue(const Model& m, const std::vector<int>& path, const Dag& d)
{
   Integer value = m.constant; int node = d.source;
   for( size_t i = 0; i < path.size(); ++i )
   {
      int h = path[i];
      if( d.tail[h] != node ) throw Refusal("nonpath attainer");
      node = d.head[h]; value += m.linear[h];
      for( size_t j = 0; j < i; ++j ) value += m.pair[h][path[j]];
   }
   if( node != d.sink ) throw Refusal("incomplete attainer");
   return value.convert_to<Cost>();
}
inline Certificate search(const Model& m, const Dag& d, Budget& work)
{
   Certificate result; result.applicable = true; result.dag = true;
   const int n = m.size(), nodes = int(m.rows.size());
   Integer se = 0, sq = 0;
   for( int h = 0; h < n; ++h )
   {
      se += boost::multiprecision::abs(Integer(m.linear[h]));
      for( int j = h+1; j < n; ++j ) sq += boost::multiprecision::abs(Integer(m.pair[h][j]));
   }
   if( 2*boost::multiprecision::abs(Integer(m.constant))+4*se+8*sq+2 >= (Integer(1)<<62) )
      throw Refusal("path integer range");
   if( uint64_t(n)*uint64_t(nodes) > 2000000 ) throw Refusal("path storage");
   std::vector<std::vector<std::optional<Cost>>> before(n,std::vector<std::optional<Cost>>(nodes));
   std::vector<std::optional<Cost>> after(n);
   for( int h = 0; h < n; ++h )
   {
      auto& dist = before[h]; dist[d.tail[h]] = 0;
      for( auto it = d.order.rbegin(); it != d.order.rend(); ++it )
         for( int j : d.outgoing[*it] )
         {
            work.arc();
            if( dist[d.head[j]] )
            {
               Cost val = m.pair[h][j]+*dist[d.head[j]];
               if( !dist[*it] || val < *dist[*it] ) dist[*it] = val;
            }
         }
      std::vector<std::optional<Cost>> suffix(nodes); suffix[d.sink] = 0;
      for( auto it = d.order.rbegin(); it != d.order.rend(); ++it )
         for( int j : d.outgoing[*it] )
         {
            work.arc();
            if( suffix[d.head[j]] )
            {
               Cost val = m.pair[h][j]+*suffix[d.head[j]];
               if( !suffix[*it] || val < *suffix[*it] ) suffix[*it] = val;
            }
         }
      after[h] = suffix[d.head[h]];
   }
   using Bound = std::pair<std::optional<Cost>,std::vector<int>>;
   auto bound = [&](int start, Cost prefix, const std::vector<Cost>& accumulated)->Bound
   {
      std::vector<std::optional<Cost>> distance(nodes); std::vector<int> previous(nodes,-1);
      distance[start] = 0;
      for( int a : d.order ) if( distance[a] )
         for( int h : d.outgoing[a] )
         {
            work.arc();
            if( !before[h][start] || !after[h] ) continue;
            Cost val = *distance[a]+2*m.linear[h]+2*accumulated[h]+*before[h][start]+*after[h];
            int b = d.head[h];
            if( !distance[b] || val < *distance[b] ) { distance[b] = val; previous[b] = h; }
         }
      if( !distance[d.sink] ) return {{},{}};
      std::vector<int> path;
      for( int a = d.sink; a != start; a = d.tail[previous[a]] ) path.push_back(previous[a]);
      std::reverse(path.begin(),path.end()); return {*distance[d.sink]+2*prefix,path};
   };
   std::vector<Cost> accumulated(n,0); std::vector<int> prefix;
   auto root = bound(d.source,m.constant,accumulated);
   if( !root.first ) throw Refusal("unreachable sink");
   result.lower = Rational(*root.first)/2;
   result.optimum = pathValue(m,root.second,d); result.winner = root.second;
   std::function<void(int,Cost)> visit = [&](int a, Cost value)
   {
      ++result.nodes;
      auto b = bound(a,value,accumulated);
      if( !b.first || Integer(*b.first) >= 2*Integer(*result.optimum)-1 ) return;
      std::vector<int> proposal = prefix;
      proposal.insert(proposal.end(),b.second.begin(),b.second.end());
      Cost candidate = pathValue(m,proposal,d);
      if( candidate < *result.optimum ) { result.optimum = candidate; result.winner = proposal; }
      if( Integer(*b.first) >= 2*Integer(*result.optimum)-1 ) return;
      std::vector<std::pair<Cost,int>> children;
      for( int h : d.outgoing[a] )
      {
         for( int j = 0; j < n; ++j ) accumulated[j] += m.pair[h][j];
         Cost val = value+m.linear[h]+accumulated[h];
         auto child = bound(d.head[h],val,accumulated);
         for( int j = 0; j < n; ++j ) accumulated[j] -= m.pair[h][j];
         if( child.first ) children.emplace_back(*child.first,h);
      }
      std::stable_sort(children.begin(),children.end());
      for( auto [lower,h] : children )
      {
         if( Integer(lower) >= 2*Integer(*result.optimum)-1 ) continue;
         Cost val = value+m.linear[h]+accumulated[h];
         prefix.push_back(h);
         for( int j = 0; j < n; ++j ) accumulated[j] += m.pair[h][j];
         visit(d.head[h],val);
         for( int j = 0; j < n; ++j ) accumulated[j] -= m.pair[h][j];
         prefix.pop_back();
      }
   };
   try { visit(d.source,m.constant); result.completed = true; result.lower = *result.optimum; }
   catch( const Refusal& ) { /* Retain the independently computed root certificate and checked path. */ }
   return result;
}
inline Certificate certify(const Model& m, Budget& work)
{
   if( auto d = dag(m,work) ) return search(m,*d,work);
   if( auto g = grid(m,work) ) return gridFloor(m,*g,work);
   return {};
}
}
#endif
