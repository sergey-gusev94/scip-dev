/* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * */
/*                                                                           */
/*                  This file is part of the program and library             */
/*         SCIP --- Solving Constraint Integer Programs                      */
/*                                                                           */
/*  Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)                      */
/*                                                                           */
/*  Licensed under the Apache License, Version 2.0 (the "License");          */
/*  you may not use this file except in compliance with the License.         */
/*  You may obtain a copy of the License at                                  */
/*                                                                           */
/*      http://www.apache.org/licenses/LICENSE-2.0                           */
/*                                                                           */
/*  Unless required by applicable law or agreed to in writing, software      */
/*  distributed under the License is distributed on an "AS IS" BASIS,        */
/*  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. */
/*  See the License for the specific language governing permissions and      */
/*  limitations under the License.                                           */
/*                                                                           */
/*  You should have received a copy of the Apache-2.0 license                */
/*  along with SCIP; see the file LICENSE. If not visit scipopt.org.         */
/*                                                                           */
/* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * */

/**@file countfrontier_internal.hpp
 * @brief bounded exact Boolean polynomial minimization with one signed resource interval
 * @author SCIP Optimization Suite
 *
 * Each elimination message conditions on its separator and counts only the variables forgotten in its subtree.
 * A virtual root combines disconnected components. Signed totals are filtered only at the root.
 */

#ifndef SCIP_COUNTFRONTIER_INTERNAL_HPP
#define SCIP_COUNTFRONTIER_INTERNAL_HPP

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace scip_countfrontier
{

struct Term
{
   uint64_t mask;
   int64_t coefficient;
   Term(uint64_t mask_, int64_t coefficient_) : mask(mask_), coefficient(coefficient_) {}
};

struct Stats
{
   uint64_t operations = 0;
   uint64_t candidates = 0;
   uint64_t outputcells = 0;
   uint64_t predecessors = 0;
   uint64_t arraybytes = 0;
   int maxseparator = 0;
};

struct Result
{
   bool success = false;
   bool empty = false;
   int64_t value = 0;
   int64_t total = 0;
   uint64_t assignment = 0;
   Stats stats;
   std::string reason;
};

namespace detail
{

static const int64_t infinity = std::numeric_limits<int64_t>::max();
static const int16_t nochoice = std::numeric_limits<int16_t>::min();

struct Refusal : std::runtime_error
{
   explicit Refusal(const char* reason) : std::runtime_error(reason) {}
};

/** Addition is checked before it is performed; no sentinel is an ordinary cost. */
inline int64_t add(int64_t a, int64_t b)
{
   if( (b > 0 && a > std::numeric_limits<int64_t>::max() - b)
      || (b < 0 && a < std::numeric_limits<int64_t>::min() - b) )
      throw Refusal("integer overflow");
   return a + b;
}

inline int count(uint64_t x)
{
   int result = 0;
   while( x != 0 )
   {
      x &= x - 1;
      ++result;
   }
   return result;
}

struct Meter
{
   Stats stats;
   uint64_t livebytes = 0;
   const std::function<bool()>& stop;

   explicit Meter(const std::function<bool()>& stop_) : stop(stop_) {}

   void tick(uint64_t amount = 1)
   {
      if( amount > UINT64_C(4000000) - stats.operations )
         throw Refusal("operation limit");
      const uint64_t old = stats.operations;
      stats.operations += amount;
      if( (old >> 10) != (stats.operations >> 10) && stop && stop() )
         throw Refusal("stopped");
   }

   void reserve(uint64_t bytes)
   {
      if( bytes > UINT64_C(32) * 1024 * 1024 - livebytes )
         throw Refusal("array storage limit");
      livebytes += bytes;
      stats.arraybytes = std::max(stats.arraybytes, livebytes);
   }

   void release(uint64_t bytes)
   {
      livebytes -= bytes;
   }

   void candidate()
   {
      if( stats.candidates == UINT64_C(1000000) )
         throw Refusal("candidate limit");
      tick();
      ++stats.candidates;
   }
};

struct LocalTerm
{
   unsigned int mask;
   int64_t coefficient;
};

struct Layer
{
   int lo = 0;
   std::vector<int16_t> childtotal;
};

struct Node
{
   int variable = -1;
   int lo = 0;
   int hi = 0;
   std::vector<int> separator;
   std::vector<int> children;
   std::vector<LocalTerm> terms;
   std::vector<int64_t> values;
   std::vector<unsigned char> bits;
   /* For a fixed bag assignment, keep one predecessor array per child convolution. */
   std::vector<std::vector<Layer> > traces;
};

inline unsigned int project(unsigned int assignment, const std::vector<unsigned int>& positions)
{
   unsigned int result = 0;
   for( size_t j = 0; j < positions.size(); ++j )
      result |= ((assignment >> positions[j]) & 1U) << j;
   return result;
}

inline std::vector<unsigned int> projection(const Node& parent, const Node& child, Meter& meter)
{
   std::vector<unsigned int> result;
   result.reserve(child.separator.size());
   for( size_t j = 0; j < child.separator.size(); ++j )
   {
      meter.tick();
      const int variable = child.separator[j];
      if( parent.variable == variable )
         result.push_back(0);
      else
      {
         const std::vector<int>::const_iterator it = std::find(parent.separator.begin(), parent.separator.end(), variable);
         if( it == parent.separator.end() )
            throw Refusal("invalid separator tree");
         result.push_back(static_cast<unsigned int>(1 + (it - parent.separator.begin())));
      }
   }
   return result;
}

inline Result run(int n, const std::vector<Term>& terms, const std::vector<int64_t>& weights,
   int64_t lower, int64_t upper, Meter& meter)
{
   if( n < 2 || n > 64 || weights.size() != static_cast<size_t>(n) || lower > upper )
      throw Refusal("invalid dimensions or interval");
   if( meter.stop && meter.stop() )
      throw Refusal("stopped");
   int absoluteweight = 0;
   for( int i = 0; i < n; ++i )
   {
      meter.tick();
      if( weights[i] < -256 || weights[i] > 256 )
         throw Refusal("weight magnitude limit");
      absoluteweight += static_cast<int>(weights[i] < 0 ? -weights[i] : weights[i]);
      if( absoluteweight > 256 )
         throw Refusal("resource span limit");
   }

   std::vector<uint64_t> adjacency(static_cast<size_t>(n), 0);
   meter.reserve(static_cast<uint64_t>(n) * (sizeof(uint64_t) + 2 * sizeof(int)));
   int64_t magnitude = 0;
   for( size_t j = 0; j < terms.size(); ++j )
   {
      meter.tick();
      const Term& term = terms[j];
      if( (n < 64 && (term.mask >> n) != 0) || count(term.mask) > 4 )
         throw Refusal("polynomial support limit");
      const int64_t limit = INT64_C(1) << 46;
      if( term.coefficient <= -limit || term.coefficient >= limit )
         throw Refusal("coefficient magnitude limit");
      magnitude += term.coefficient < 0 ? -term.coefficient : term.coefficient;
      if( magnitude >= limit )
         throw Refusal("polynomial magnitude limit");
      if( term.coefficient == 0 )
         continue;
      for( int i = 0; i < n; ++i )
      {
         meter.tick();
         if( (term.mask & (UINT64_C(1) << i)) != 0 )
            adjacency[i] |= term.mask & ~(UINT64_C(1) << i);
      }
   }

   std::vector<Node> nodes(static_cast<size_t>(n + 1));
   /* Reserve conservative room for vector metadata, geometric term growth, separator and child arrays,
    * projections, and the traceback stack. Scratch cost arrays are accounted separately below. */
   meter.reserve(static_cast<uint64_t>(n + 1) * (2 * sizeof(Node) + 64)
      + 2 * static_cast<uint64_t>(terms.size()) * sizeof(LocalTerm)
      + 4 * static_cast<uint64_t>(n) * n * sizeof(int));
   std::vector<int> rank(static_cast<size_t>(n), -1);
   uint64_t active = n == 64 ? ~UINT64_C(0) : ((UINT64_C(1) << n) - 1);

   /* Min-fill, then degree, then original index: graph choices never depend on measured outcomes. */
   for( int step = 0; step < n; ++step )
   {
      int best = -1;
      int bestfill = std::numeric_limits<int>::max();
      int bestdegree = std::numeric_limits<int>::max();
      for( int v = 0; v < n; ++v )
      {
         meter.tick();
         if( (active & (UINT64_C(1) << v)) == 0 )
            continue;
         const uint64_t neighbors = adjacency[v] & active;
         const int degree = count(neighbors);
         int missing = 0;
         for( int a = 0; a < n; ++a )
         {
            meter.tick();
            if( (neighbors & (UINT64_C(1) << a)) != 0 )
               missing += count(neighbors & ~adjacency[a] & ~(UINT64_C(1) << a));
         }
         missing /= 2;
         if( missing < bestfill || (missing == bestfill && degree < bestdegree) )
         {
            best = v;
            bestfill = missing;
            bestdegree = degree;
         }
      }
      if( bestdegree > 11 )
         throw Refusal("separator limit");
      Node& node = nodes[step];
      node.variable = best;
      rank[best] = step;
      meter.stats.maxseparator = std::max(meter.stats.maxseparator, bestdegree);
      const uint64_t neighbors = adjacency[best] & active;
      for( int v = 0; v < n; ++v )
      {
         meter.tick();
         if( (neighbors & (UINT64_C(1) << v)) != 0 )
         {
            node.separator.push_back(v);
            adjacency[v] |= neighbors & ~(UINT64_C(1) << v);
         }
      }
      active &= ~(UINT64_C(1) << best);
   }

   for( int i = 0; i < n; ++i )
   {
      meter.tick();
      int parent = n;
      for( size_t j = 0; j < nodes[i].separator.size(); ++j )
         parent = std::min(parent, rank[nodes[i].separator[j]]);
      if( parent <= i )
         throw Refusal("invalid elimination order");
      nodes[parent].children.push_back(i);
   }

   for( size_t j = 0; j < terms.size(); ++j )
   {
      meter.tick();
      const Term& term = terms[j];
      if( term.coefficient == 0 )
         continue;
      int owner = n;
      for( int v = 0; v < n; ++v )
      {
         meter.tick();
         if( (term.mask & (UINT64_C(1) << v)) != 0 )
            owner = std::min(owner, rank[v]);
      }
      unsigned int localmask = 0;
      Node& node = nodes[owner];
      if( owner != n )
      {
         localmask = 1U;
         for( size_t k = 0; k < node.separator.size(); ++k )
            if( (term.mask & (UINT64_C(1) << node.separator[k])) != 0 )
               localmask |= 1U << (k + 1);
         if( count(localmask) != count(term.mask) )
            throw Refusal("invalid term ownership");
      }
      node.terms.push_back(LocalTerm{localmask, term.coefficient});
   }

   for( int i = 0; i <= n; ++i )
   {
      Node& node = nodes[i];
      const bool root = i == n;
      const int ownweight = root ? 0 : static_cast<int>(weights[node.variable]);
      node.lo = std::min(0, ownweight);
      node.hi = std::max(0, ownweight);
      for( size_t j = 0; j < node.children.size(); ++j )
      {
         meter.tick();
         node.lo += nodes[node.children[j]].lo;
         node.hi += nodes[node.children[j]].hi;
      }
      const int span = node.hi - node.lo + 1;
      if( span > 257 )
         throw Refusal("message span limit");
      const unsigned int sepcount = 1U << node.separator.size();
      const uint64_t cells = static_cast<uint64_t>(sepcount) * span;
      if( cells > UINT64_C(100000) - meter.stats.outputcells )
         throw Refusal("output cell limit");
      meter.stats.outputcells += cells;
      meter.reserve(cells * (sizeof(int64_t) + sizeof(unsigned char)));
      meter.tick(2 * cells);
      node.values.assign(static_cast<size_t>(cells), infinity);
      node.bits.assign(static_cast<size_t>(cells), 0);
      const unsigned int heads = root ? 1U : 2U * sepcount;
      meter.reserve(static_cast<uint64_t>(heads) * sizeof(std::vector<Layer>)
         + static_cast<uint64_t>(heads) * node.children.size() * sizeof(Layer));
      meter.tick(heads);
      node.traces.resize(heads);
      std::vector<std::vector<unsigned int> > projections;
      projections.reserve(node.children.size());
      for( size_t j = 0; j < node.children.size(); ++j )
         projections.push_back(projection(node, nodes[node.children[j]], meter));

      for( unsigned int sep = 0; sep < sepcount; ++sep )
      {
         for( unsigned int bit = 0; bit < (root ? 1U : 2U); ++bit )
         {
            meter.tick();
            const unsigned int bag = root ? 0U : ((sep << 1) | bit);
            int64_t local = 0;
            for( size_t j = 0; j < node.terms.size(); ++j )
            {
               meter.tick();
               if( (bag & node.terms[j].mask) == node.terms[j].mask )
                  local = add(local, node.terms[j].coefficient);
            }
            int lo = ownweight * static_cast<int>(bit);
            meter.reserve(sizeof(int64_t));
            std::vector<int64_t> previous(1, local);
            node.traces[bag].reserve(node.children.size());
            for( size_t j = 0; j < node.children.size(); ++j )
            {
               const Node& child = nodes[node.children[j]];
               const int childspan = child.hi - child.lo + 1;
               const size_t nextsize = previous.size() + static_cast<size_t>(childspan) - 1;
               const unsigned int childsep = project(bag, projections[j]);
               meter.tick(projections[j].size() + 1);
               if( nextsize > UINT64_C(200000) - meter.stats.predecessors )
                  throw Refusal("predecessor limit");
               meter.stats.predecessors += nextsize;
               meter.reserve(nextsize * (sizeof(int64_t) + sizeof(int16_t)));
               meter.tick(2 * nextsize);
               std::vector<int64_t> following(nextsize, infinity);
               Layer layer;
               layer.lo = lo + child.lo;
               layer.childtotal.assign(nextsize, nochoice);
               for( size_t pi = 0; pi < previous.size(); ++pi )
               {
                  for( int ci = 0; ci < childspan; ++ci )
                  {
                     meter.candidate();
                     const int64_t childvalue = child.values[static_cast<size_t>(childsep) * childspan + ci];
                     if( previous[pi] == infinity || childvalue == infinity )
                        continue;
                     const int64_t value = add(previous[pi], childvalue);
                     const size_t index = pi + static_cast<size_t>(ci);
                     if( value < following[index] )
                     {
                        following[index] = value;
                        layer.childtotal[index] = static_cast<int16_t>(child.lo + ci);
                     }
                  }
               }
               meter.release(previous.size() * sizeof(int64_t));
               previous.swap(following);
               lo = layer.lo;
               node.traces[bag].push_back(std::move(layer));
            }
            for( size_t j = 0; j < previous.size(); ++j )
            {
               meter.tick();
               const size_t index = static_cast<size_t>(sep) * span + static_cast<size_t>(lo + static_cast<int>(j) - node.lo);
               if( previous[j] < node.values[index] )
               {
                  node.values[index] = previous[j];
                  node.bits[index] = static_cast<unsigned char>(bit);
               }
            }
            meter.release(previous.size() * sizeof(int64_t));
         }
      }
   }

   const Node& root = nodes[n];
   Result result;
   int besttotal = 0;
   int64_t best = infinity;
   for( int total = root.lo; total <= root.hi; ++total )
   {
      meter.tick();
      if( total >= lower && total <= upper && root.values[total - root.lo] < best )
      {
         best = root.values[total - root.lo];
         besttotal = total;
      }
   }
   if( best == infinity )
   {
      result.empty = true;
      result.reason = "no selected resource total";
      result.stats = meter.stats;
      return result;
   }

   struct Trace { int node; unsigned int sep; int total; };
   std::vector<Trace> stack;
   stack.reserve(static_cast<size_t>(n + 1));
   stack.push_back(Trace{n, 0, besttotal});
   uint64_t assignment = 0;
   uint64_t seen = 0;
   while( !stack.empty() )
   {
      meter.tick();
      const Trace trace = stack.back();
      stack.pop_back();
      const Node& node = nodes[trace.node];
      const bool isroot = trace.node == n;
      const int span = node.hi - node.lo + 1;
      if( trace.total < node.lo || trace.total > node.hi )
         throw Refusal("invalid traceback total");
      const size_t index = static_cast<size_t>(trace.sep) * span + static_cast<size_t>(trace.total - node.lo);
      if( node.values[index] == infinity )
         throw Refusal("nonfinite traceback cell");
      const unsigned int bit = node.bits[index];
      const unsigned int bag = isroot ? 0U : ((trace.sep << 1) | bit);
      if( !isroot )
      {
         const uint64_t mask = UINT64_C(1) << node.variable;
         if( (seen & mask) != 0 )
            throw Refusal("duplicate traceback variable");
         seen |= mask;
         if( bit != 0 )
            assignment |= mask;
      }
      int total = trace.total;
      for( size_t j = node.children.size(); j > 0; --j )
      {
         meter.tick();
         const Layer& layer = node.traces[bag][j - 1];
         const int offset = total - layer.lo;
         if( offset < 0 || static_cast<size_t>(offset) >= layer.childtotal.size()
            || layer.childtotal[offset] == nochoice )
            throw Refusal("missing traceback predecessor");
         const int childtotal = layer.childtotal[offset];
         const int childindex = node.children[j - 1];
         const std::vector<unsigned int> positions = projection(node, nodes[childindex], meter);
         stack.push_back(Trace{childindex, project(bag, positions), childtotal});
         total -= childtotal;
      }
      const int own = isroot ? 0 : static_cast<int>(weights[node.variable]) * static_cast<int>(bit);
      if( total != own )
         throw Refusal("traceback resource ownership");
   }
   const uint64_t full = n == 64 ? ~UINT64_C(0) : ((UINT64_C(1) << n) - 1);
   if( seen != full )
      throw Refusal("incomplete traceback");
   int64_t replay = 0;
   for( size_t j = 0; j < terms.size(); ++j )
   {
      meter.tick();
      if( (assignment & terms[j].mask) == terms[j].mask )
         replay = add(replay, terms[j].coefficient);
   }
   int64_t resource = 0;
   for( int i = 0; i < n; ++i )
   {
      meter.tick();
      if( (assignment & (UINT64_C(1) << i)) != 0 )
         resource = add(resource, weights[i]);
   }
   if( replay != best || resource != besttotal || resource < lower || resource > upper )
      throw Refusal("independent witness replay mismatch");
   if( meter.stop && meter.stop() )
      throw Refusal("stopped");
   result.success = true;
   result.value = best;
   result.total = resource;
   result.assignment = assignment;
   result.stats = meter.stats;
   return result;
}

} /* namespace detail */

/** Complete the bounded computation or return a refusal with no mathematical authority. */
inline Result solve(int n, const std::vector<Term>& terms, const std::vector<int64_t>& weights,
   int64_t lower, int64_t upper, const std::function<bool()>& stop = std::function<bool()>())
{
   detail::Meter meter(stop);
   try
   {
      return detail::run(n, terms, weights, lower, upper, meter);
   }
   catch( const detail::Refusal& refusal )
   {
      Result result;
      result.reason = refusal.what();
      result.stats = meter.stats;
      return result;
   }
}

} /* namespace scip_countfrontier */

#endif
