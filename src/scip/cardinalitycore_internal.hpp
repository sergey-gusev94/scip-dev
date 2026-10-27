/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

/**@file cardinalitycore_internal.hpp
 * @brief exact bounded residual-cover optimization on a Boolean cardinality slice
 */

#ifndef SCIP_CARDINALITYCORE_INTERNAL_HPP
#define SCIP_CARDINALITYCORE_INTERNAL_HPP

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <stdexcept>
#include <utility>
#include <vector>

namespace scip_cardinalitycore
{
using Integer = int64_t;
const Integer LIMIT = Integer(1) << 58;

class Refusal : public std::runtime_error
{
public:
   explicit Refusal(const char* reason) : std::runtime_error(reason) {}
};

inline Integer add(Integer a, Integer b)
{
   if( a <= -LIMIT || a >= LIMIT || b <= -LIMIT || b >= LIMIT
      || (b > 0 && a >= LIMIT - b) || (b < 0 && a <= -LIMIT - b) )
      throw Refusal("arithmetic limit");
   return a + b;
}

inline Integer multiply(Integer a, Integer b)
{
   if( a <= -LIMIT || a >= LIMIT || b <= -LIMIT || b >= LIMIT
      || (b != 0 && std::abs(a) > (LIMIT - 1) / std::abs(b)) )
      throw Refusal("arithmetic limit");
   return a * b;
}

inline Integer absolute(Integer value)
{
   if( value <= -LIMIT || value >= LIMIT ) throw Refusal("source coefficient limit");
   return std::abs(value);
}

/** Optional caller-owned cancellation. Standalone exact-kernel users need none. */
struct Stop
{
   bool (*callback)(void*);
   void* data;
   Stop(bool (*callback_)(void*) = nullptr, void* data_ = nullptr) : callback(callback_), data(data_) {}
   void check() const
   {
      if( callback != nullptr && callback(data) ) throw Refusal("solver stopped");
   }
};

struct Work
{
   uint64_t used = 0;
   Stop stop;
   explicit Work(Stop stop_ = {}) : stop(stop_) { stop.check(); }
   void charge(uint64_t count = 1)
   {
      if( count > 20000000 - used )
         throw Refusal("total cardinality work limit");
      if( (used >> 10) != ((used + count) >> 10) ) stop.check();
      used += count;
   }
};

struct Result
{
   Integer value;
   std::vector<unsigned char> point;
   int coversize;
   uint64_t operations;
};

/** q is symmetric, with zero diagonal. All costs have one common exact scale. */
inline Integer evaluate(Integer constant, const std::vector<Integer>& linear,
   const std::vector<std::vector<Integer>>& q, const std::vector<unsigned char>& point)
{
   Integer value = constant;
   for( size_t i = 0; i < linear.size(); ++i )
      if( point[i] )
      {
         value = add(value, linear[i]);
         for( size_t j = i + 1; j < linear.size(); ++j )
            if( point[j] )
               value = add(value, q[i][j]);
      }
   return value;
}

inline bool coverSearch(const std::vector<std::pair<int, int>>& edges,
   std::vector<unsigned char>& chosen, int left, Work& work)
{
   std::pair<int, int> uncovered(-1, -1);
   std::vector<unsigned char> matched(chosen.size(), 0);
   std::vector<int> degrees(chosen.size(), 0);
   int matching = 0;
   for( const auto& edge : edges )
   {
      work.charge();
      if( chosen[edge.first] || chosen[edge.second] )
         continue;
      if( uncovered.first < 0 )
         uncovered = edge;
      ++degrees[edge.first];
      ++degrees[edge.second];
      if( !matched[edge.first] && !matched[edge.second] )
      {
         matched[edge.first] = matched[edge.second] = 1;
         if( ++matching > left )
            return false;
      }
   }
   if( uncovered.first < 0 )
      return true;
   if( left == 0 )
      return false;
   std::array<int, 2> endpoints = {{uncovered.first, uncovered.second}};
   if( degrees[endpoints[1]] > degrees[endpoints[0]] ) std::swap(endpoints[0], endpoints[1]);
   for( int endpoint : endpoints )
   {
      chosen[endpoint] = 1;
      if( coverSearch(edges, chosen, left - 1, work) )
         return true;
      chosen[endpoint] = 0;
   }
   return false;
}

inline Result minimize(Integer constant, const std::vector<Integer>& linear,
   const std::vector<std::vector<Integer>>& q, int cardinality, Stop stop = {})
{
   Work work(stop);
   const int n = int(linear.size());
   if( n < 2 || n > 120 || int(q.size()) != n || cardinality < 0 || cardinality > n )
      throw Refusal("source dimension or cardinality");
   Integer magnitude = absolute(constant);
   int paircount = 0;
   for( int i = 0; i < n; ++i )
      if( int(q[i].size()) != n || q[i][i] != 0 )
         throw Refusal("quadratic matrix shape");
   for( int i = 0; i < n; ++i )
   {
      magnitude = add(magnitude, absolute(linear[i]));
      for( int j = i + 1; j < n; ++j )
      {
         work.charge();
         if( q[i][j] != q[j][i] )
            throw Refusal("quadratic symmetry");
         magnitude = add(magnitude, absolute(q[i][j]));
         paircount += q[i][j] != 0;
      }
   }
   if( magnitude >= (Integer(1) << 40) )
      throw Refusal("scaled source magnitude");
   if( cardinality == 0 || cardinality == n )
   {
      std::vector<unsigned char> point(n, cardinality == n);
      Integer value = evaluate(constant, linear, q, point);
      stop.check();
      return {value, point, 0, work.used};
   }
   std::vector<Integer> potentials(n, 0);
   const int anchors = std::min(n, 13);
   std::vector<std::array<int, 3>> proposals;
   if( paircount <= 2 * n ) proposals.push_back({{-1, -1, -1}});
   for( int a = 0; a < anchors; ++a ) for( int b = a + 1; b < anchors; ++b )
      for( int c = b + 1; c < anchors; ++c ) proposals.push_back({{a, b, c}});
   if( paircount > 2 * n ) proposals.push_back({{-1, -1, -1}});
   /* Sparse graphs try the zero gauge first; dense weak-sum graphs try exact
    * anchors first. Failed proposals share the same work budget.
    */
   for( const auto& proposal : proposals )
   {
      if( proposal[0] >= 0 )
      {
         int a = proposal[0], b = proposal[1], c = proposal[2];
         Integer pa = add(add(q[a][b], q[a][c]), -q[b][c]);
         for( int i = 0; i < n; ++i )
            potentials[i] = i == a ? pa : add(multiply(2, q[a][i]), -pa);
      }
      else std::fill(potentials.begin(), potentials.end(), 0);
      std::vector<std::vector<Integer>> residual(n, std::vector<Integer>(n, 0));
      std::vector<std::pair<int, int>> edges;
      for( int i = 0; i < n; ++i )
         for( int j = i + 1; j < n; ++j )
         {
            work.charge();
            Integer value = add(add(multiply(2, q[i][j]), -potentials[i]), -potentials[j]);
            residual[i][j] = residual[j][i] = value;
            if( value != 0 )
               edges.emplace_back(i, j);
         }
      std::vector<unsigned char> chosen(n, 0);
      std::vector<unsigned char> matched(n, 0);
      int lowerbound = 0;
      for( const auto& edge : edges )
      {
         work.charge();
         if( !matched[edge.first] && !matched[edge.second] )
         {
            matched[edge.first] = matched[edge.second] = 1;
            if( ++lowerbound > 10 ) break;
         }
      }
      bool covered = false;
      for( int size = lowerbound; size <= 10 && !covered; ++size )
         covered = coverSearch(edges, chosen, size, work);
      if( !covered )
         continue;
      std::vector<int> core, outside;
      for( int i = 0; i < n; ++i )
         (chosen[i] ? core : outside).push_back(i);
      std::vector<Integer> adjusted(n);
      for( int i = 0; i < n; ++i )
         adjusted[i] = add(multiply(2, linear[i]), multiply(cardinality - 1, potentials[i]));
      Integer best = LIMIT;
      std::vector<unsigned char> bestpoint;
      for( unsigned int mask = 0; mask < (1u << core.size()); ++mask )
      {
         int selected = 0;
         Integer value = multiply(2, constant);
         std::vector<unsigned char> point(n, 0);
         for( size_t i = 0; i < core.size(); ++i )
         {
            work.charge();
            if( !((mask >> i) & 1u) )
               continue;
            int u = core[i];
            point[u] = 1;
            ++selected;
            value = add(value, adjusted[u]);
            for( size_t j = 0; j < i; ++j )
            {
               work.charge();
               if( (mask >> j) & 1u )
                  value = add(value, residual[u][core[j]]);
            }
         }
         int remaining = cardinality - selected;
         if( remaining < 0 || remaining > int(outside.size()) )
            continue;
         std::vector<std::pair<Integer, int>> scores;
         for( int v : outside )
         {
            Integer score = adjusted[v];
            for( int u : core )
            {
               work.charge();
               if( point[u] )
                  score = add(score, residual[u][v]);
            }
            scores.emplace_back(score, v);
         }
         std::sort(scores.begin(), scores.end(), [&work](const std::pair<Integer, int>& left,
            const std::pair<Integer, int>& right)
            { work.charge(); return left < right; });
         for( int j = 0; j < remaining; ++j )
         {
            work.charge();
            value = add(value, scores[j].first);
            point[scores[j].second] = 1;
         }
         if( value < best )
         {
            best = value;
            bestpoint.swap(point);
         }
      }
      if( best == LIMIT || best % 2 != 0 )
         throw Refusal("inconsistent cardinality optimum");
      Integer actual = evaluate(constant, linear, q, bestpoint);
      if( actual != best / 2 )
         throw Refusal("source witness replay mismatch");
      stop.check();
      return {actual, bestpoint, int(core.size()), work.used};
   }
   throw Refusal("no bounded residual cover found");
}
}
#endif
