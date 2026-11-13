/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */
#ifndef SCIP_POTTSELIMINATION_INTERNAL_HPP
#define SCIP_POTTSELIMINATION_INTERNAL_HPP

#include <algorithm>
#include <cstdint>
#include <functional>
#include <limits>
#include <iterator>
#include <map>
#include <set>
#include <stdexcept>
#include <tuple>
#include <vector>

namespace scip_potts
{
using Integer = std::int64_t;
struct Refusal : std::runtime_error { using std::runtime_error::runtime_error; };
inline Integer checked(Integer value)
{
   if( value <= -(Integer(1) << 51) || value >= (Integer(1) << 51) )
      throw Refusal("exact cost range");
   return Integer(value);
}
/** Multiplication is checked before it is evaluated; other checked expressions
 * add at most four in-range terms and therefore remain inside int64_t. */
inline Integer multiply(Integer left, Integer right)
{
   (void)checked(left);
   (void)checked(right);
   Integer a = left < 0 ? -left : left;
   Integer b = right < 0 ? -right : right;
   if( a != 0 && b > ((Integer(1) << 51)-1)/a ) throw Refusal("exact product range");
   return left*right;
}
struct Problem
{
   int labels = 0;
   std::vector<std::vector<Integer>> unary;
   std::map<std::pair<int, int>, Integer> edges;
   Integer constant = 0;
};
struct Result
{
   Integer value = 0;
   std::vector<int> labels;
   size_t transitions = 0;
};

/** Complete min-sum bucket elimination. The induced separator, rather than a
 * truncated selection of its assignments, is kept. Min-fill chooses an order;
 * it does not change the objective or assert a minimum-width ordering.
 */
inline Result eliminate(const Problem& problem, size_t maxstates = 16384, size_t maxwork = 2000000,
   const std::function<void()>& poll = {})
{
   if( poll ) poll();
   const int n = int(problem.unary.size());
   const int q = problem.labels;
   if( n < 1 || n > 128 || q < 2 || q > 16 || maxstates == 0 )
      throw Refusal("categorical scope");
   struct Factor { std::vector<int> vars; std::vector<Integer> values; };
   struct Trace { int var; std::vector<int> separator; std::vector<unsigned char> choice; };
   std::vector<Factor> factors;
   std::vector<std::set<int>> graph(n);
   std::vector<bool> alive(n, true);
   std::vector<Trace> trace;
   Result result;
   result.value = checked(problem.constant);
   size_t cells = 0;
   auto work = [&]() {
      if( ++result.transitions > maxwork ) throw Refusal("elimination work limit");
      if( poll && (result.transitions & 255) == 0 ) poll();
   };
   for( int i = 0; i < n; ++i )
   {
      if( poll ) poll();
      if( int(problem.unary[i].size()) != q ) throw Refusal("unary dimensions");
      for( Integer cost : problem.unary[i] ) (void)checked(cost);
      if( cells > 262144-size_t(q) ) throw Refusal("input storage limit");
      factors.push_back({{i}, problem.unary[i]});
      cells += q;
   }
   for( const auto& edge : problem.edges )
   {
      if( poll ) poll();
      const int a = edge.first.first;
      const int b = edge.first.second;
      if( a < 0 || a >= b || b >= n ) throw Refusal("edge dimensions");
      if( edge.second == 0 ) continue;
      (void)checked(edge.second);
      graph[a].insert(b);
      graph[b].insert(a);
      if( cells > 262144-size_t(q*q) ) throw Refusal("input storage limit");
      Factor factor{{a, b}, std::vector<Integer>(q*q, 0)};
      for( int label = 0; label < q; ++label ) factor.values[label*(q+1)] = edge.second;
      factors.push_back(std::move(factor));
      cells += q*q;
   }
   if( cells > 262144 ) throw Refusal("factor storage limit");
   std::vector<int> assignment(n, 0);
   for( int step = 0; step < n; ++step )
   {
      if( poll ) poll();
      int vertex = -1;
      std::tuple<size_t, size_t, int> best;
      for( int v = 0; v < n; ++v ) if( alive[v] )
      {
         size_t fill = 0;
         for( auto i = graph[v].begin(); i != graph[v].end(); ++i )
            for( auto j = std::next(i); j != graph[v].end(); ++j )
            {
               work();
               if( graph[*i].count(*j) == 0 ) ++fill;
            }
         auto score = std::make_tuple(fill, graph[v].size(), v);
         if( vertex < 0 || score < best ) { best = score; vertex = v; }
      }
      std::vector<int> separator(graph[vertex].begin(), graph[vertex].end());
      size_t states = 1;
      for( size_t i = 0; i < separator.size(); ++i )
      {
         if( states > maxstates / size_t(q) ) throw Refusal("separator state limit");
         states *= q;
      }
      if( states > maxstates || states > (262144-cells)/2 ) throw Refusal("separator storage limit");
      cells += 2*states; // Charge both cost entries and retained traceback choices.
      std::vector<size_t> incident;
      for( size_t i = 0; i < factors.size(); ++i )
         if( std::binary_search(factors[i].vars.begin(), factors[i].vars.end(), vertex) )
            incident.push_back(i);
      Factor message{separator, std::vector<Integer>(states)};
      Trace record{vertex, separator, std::vector<unsigned char>(states)};
      for( size_t state = 0; state < states; ++state )
      {
         size_t remaining = state;
         for( int v : separator ) { assignment[v] = int(remaining % q); remaining /= q; }
         Integer minimum = 0;
         for( int label = 0; label < q; ++label )
         {
            assignment[vertex] = label;
            Integer value = 0;
            for( size_t index : incident )
            {
               work();
               const Factor& factor = factors[index];
               size_t offset = 0;
               size_t stride = 1;
               for( int v : factor.vars ) { offset += stride*assignment[v]; stride *= q; }
               value = checked(Integer(value) + factor.values[offset]);
            }
            if( label == 0 || value < minimum ) { minimum = value; record.choice[state] = label; }
         }
         message.values[state] = minimum;
      }
      for( auto i = incident.rbegin(); i != incident.rend(); ++i ) factors.erase(factors.begin()+*i);
      if( separator.empty() ) result.value = checked(Integer(result.value) + message.values[0]);
      else factors.push_back(std::move(message));
      trace.push_back(std::move(record));
      for( int a : separator )
      {
         graph[a].erase(vertex);
         for( int b : separator ) if( a != b ) graph[a].insert(b);
      }
      graph[vertex].clear();
      alive[vertex] = false;
   }
   result.labels.assign(n, 0);
   for( auto i = trace.rbegin(); i != trace.rend(); ++i )
   {
      if( poll ) poll();
      size_t state = 0;
      size_t stride = 1;
      for( int v : i->separator ) { state += stride*result.labels[v]; stride *= q; }
      result.labels[i->var] = i->choice[state];
   }
   Integer actual = checked(problem.constant);
   for( int v = 0; v < n; ++v ) actual = checked(Integer(actual) + problem.unary[v][result.labels[v]]);
   for( const auto& edge : problem.edges )
      if( result.labels[edge.first.first] == result.labels[edge.first.second] )
         actual = checked(Integer(actual) + edge.second);
   if( actual != result.value ) throw Refusal("traceback objective mismatch");
   if( poll ) poll();
   return result;
}
}
#endif
