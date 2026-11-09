/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */
#ifndef SCIP_POTTSCANONICAL_INTERNAL_HPP
#define SCIP_POTTSCANONICAL_INTERNAL_HPP

#include "pottselimination_internal.hpp"

#include <array>
#include <functional>
#include <memory>
#include <unordered_map>

namespace scip_potts
{
/** Complete bucket elimination modulo a simultaneous permutation of labels.
 * Every unary must be constant across labels. A table contains every partition
 * of its separator into at most q classes, encoded in first-occurrence order.
 * A new vertex can join any existing class or one fresh class. These choices
 * cover all extensions; a label used only by eliminated vertices is fresh at
 * the separator because no remaining factor can distinguish its name.
 */
inline Result eliminateCanonical(const Problem& problem, size_t maxstates = 16384, size_t maxwork = 2000000,
   const std::function<void()>& poll = {})
{
   if( poll ) poll();
   const int n = int(problem.unary.size());
   const int q = problem.labels;
   if( n < 1 || n > 128 || q < 2 || q > 16 || maxstates == 0 )
      throw Refusal("canonical categorical scope");

   struct Patterns
   {
      std::vector<uint64_t> codes;
      std::unordered_map<uint64_t, size_t> index;
   };
   struct Factor
   {
      std::vector<int> vars;
      const Patterns* patterns;
      std::vector<Integer> values;
   };
   struct Trace
   {
      int var;
      std::vector<int> separator;
      const Patterns* patterns;
      std::vector<unsigned char> choice;
   };

   Result result;
   result.value = checked(problem.constant);
   size_t cells = 0;
   auto work = [&]() {
      if( ++result.transitions > maxwork ) throw Refusal("canonical work limit");
      if( poll && (result.transitions & 255) == 0 ) poll();
   };
   auto reserveCells = [&](size_t count) {
      if( count > 262144 || cells > 262144 - count ) throw Refusal("canonical storage limit");
      cells += count;
   };

   /* The admissible patterns depend only on q and scope size. They are shared
    * across this query's tables; factors retain their own cost arrays.
    */
   std::array<std::unique_ptr<Patterns>, 17> patterns;
   auto getPatterns = [&](size_t width) -> const Patterns* {
      if( width > 16 ) throw Refusal("canonical separator width");
      if( patterns[width] ) return patterns[width].get();
      std::unique_ptr<Patterns> created(new Patterns);
      std::function<void(size_t, int, uint64_t)> append = [&](size_t position, int used, uint64_t code) {
         work();
         if( position == width )
         {
            if( created->codes.size() >= maxstates ) throw Refusal("canonical state limit");
            if( created->codes.size() >= 262144 - cells ) throw Refusal("canonical storage limit");
            created->codes.push_back(code);
            return;
         }
         for( int label = 0; label < std::min(q, used + 1); ++label )
            append(position + 1, std::max(used, label + 1), code | (uint64_t(label) << (4*position)));
      };
      append(0, 0, 0);
      reserveCells(created->codes.size());
      created->index.reserve(created->codes.size());
      for( size_t i = 0; i < created->codes.size(); ++i ) created->index.emplace(created->codes[i], i);
      patterns[width] = std::move(created);
      return patterns[width].get();
   };

   for( const auto& unary : problem.unary )
   {
      if( poll ) poll();
      if( int(unary.size()) != q ) throw Refusal("canonical unary dimensions");
      for( Integer value : unary )
         if( value != unary[0] ) throw Refusal("label-dependent unary cost");
      result.value = checked(Integer(result.value) + checked(unary[0]));
   }

   std::vector<Factor> factors;
   std::vector<std::set<int>> graph(n);
   std::vector<bool> alive(n, true);
   std::vector<Trace> trace;
   for( const auto& edge : problem.edges )
   {
      if( poll ) poll();
      const int first = edge.first.first;
      const int second = edge.first.second;
      if( first < 0 || first >= second || second >= n ) throw Refusal("canonical edge dimensions");
      if( edge.second == 0 ) continue;
      (void)checked(edge.second);
      const Patterns* states = getPatterns(2);
      reserveCells(states->codes.size());
      Factor factor{{first, second}, states, std::vector<Integer>(states->codes.size(), 0)};
      factor.values[states->index.at(0)] = edge.second;
      factors.push_back(std::move(factor));
      graph[first].insert(second);
      graph[second].insert(first);
   }

   std::vector<int> assignment(n, 0);
   for( int step = 0; step < n; ++step )
   {
      if( poll ) poll();
      int vertex = -1;
      std::tuple<size_t, size_t, int> best;
      for( int candidate = 0; candidate < n; ++candidate ) if( alive[candidate] )
      {
         size_t fill = 0;
         for( auto first = graph[candidate].begin(); first != graph[candidate].end(); ++first )
            for( auto second = std::next(first); second != graph[candidate].end(); ++second )
            {
               work();
               if( graph[*first].count(*second) == 0 ) ++fill;
            }
         auto score = std::make_tuple(fill, graph[candidate].size(), candidate);
         if( vertex < 0 || score < best ) { best = score; vertex = candidate; }
      }
      std::vector<int> separator(graph[vertex].begin(), graph[vertex].end());
      const Patterns* states = getPatterns(separator.size());
      reserveCells(2*states->codes.size()); // Cost table and retained argmin classes.
      std::vector<size_t> incident;
      for( size_t i = 0; i < factors.size(); ++i )
         if( std::binary_search(factors[i].vars.begin(), factors[i].vars.end(), vertex) ) incident.push_back(i);
      Factor message{separator, states, std::vector<Integer>(states->codes.size(), 0)};
      Trace record{vertex, separator, states, std::vector<unsigned char>(states->codes.size(), 0)};
      for( size_t state = 0; state < states->codes.size(); ++state )
      {
         uint64_t code = states->codes[state];
         int used = 0;
         for( size_t i = 0; i < separator.size(); ++i )
         {
            assignment[separator[i]] = int((code >> (4*i)) & 15);
            used = std::max(used, assignment[separator[i]] + 1);
         }
         Integer minimum = 0;
         for( int label = 0; label < std::min(q, used + 1); ++label )
         {
            assignment[vertex] = label;
            Integer value = 0;
            for( size_t index : incident )
            {
               work();
               const Factor& factor = factors[index];
               std::array<int, 16> rename;
               rename.fill(-1);
               int next = 0;
               uint64_t projected = 0;
               for( size_t i = 0; i < factor.vars.size(); ++i )
               {
                  int actual = assignment[factor.vars[i]];
                  if( rename[actual] < 0 ) rename[actual] = next++;
                  projected |= uint64_t(rename[actual]) << (4*i);
               }
               auto found = factor.patterns->index.find(projected);
               if( found == factor.patterns->index.end() ) throw Refusal("incomplete canonical projection");
               value = checked(Integer(value) + factor.values[found->second]);
            }
            if( label == 0 || value < minimum ) { minimum = value; record.choice[state] = label; }
         }
         message.values[state] = minimum;
      }
      for( auto i = incident.rbegin(); i != incident.rend(); ++i ) factors.erase(factors.begin() + *i);
      if( separator.empty() ) result.value = checked(Integer(result.value) + message.values[0]);
      else factors.push_back(std::move(message));
      trace.push_back(std::move(record));
      for( int first : separator )
      {
         graph[first].erase(vertex);
         for( int second : separator ) if( first != second ) graph[first].insert(second);
      }
      graph[vertex].clear();
      alive[vertex] = false;
   }

   result.labels.assign(n, 0);
   for( auto record = trace.rbegin(); record != trace.rend(); ++record )
   {
      if( poll ) poll();
      std::array<int, 16> toClass;
      std::array<int, 16> fromClass;
      toClass.fill(-1);
      fromClass.fill(-1);
      int used = 0;
      uint64_t code = 0;
      for( size_t i = 0; i < record->separator.size(); ++i )
      {
         int actual = result.labels[record->separator[i]];
         if( toClass[actual] < 0 ) { toClass[actual] = used; fromClass[used++] = actual; }
         code |= uint64_t(toClass[actual]) << (4*i);
      }
      auto found = record->patterns->index.find(code);
      if( found == record->patterns->index.end() ) throw Refusal("incomplete canonical traceback");
      int selected = record->choice[found->second];
      if( selected < used ) result.labels[record->var] = fromClass[selected];
      else
      {
         int fresh = 0;
         while( fresh < q && toClass[fresh] >= 0 ) ++fresh;
         if( selected != used || fresh == q ) throw Refusal("invalid canonical traceback class");
         result.labels[record->var] = fresh;
      }
   }
   Integer actual = checked(problem.constant);
   for( int vertex = 0; vertex < n; ++vertex ) actual = checked(Integer(actual) + problem.unary[vertex][result.labels[vertex]]);
   for( const auto& edge : problem.edges )
      if( result.labels[edge.first.first] == result.labels[edge.first.second] ) actual = checked(Integer(actual) + edge.second);
   if( actual != result.value ) throw Refusal("canonical traceback objective mismatch");
   if( poll ) poll();
   return result;
}
}
#endif
