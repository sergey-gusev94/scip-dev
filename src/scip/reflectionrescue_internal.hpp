/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

/**@file reflectionrescue_internal.hpp
 * @brief exact small-reflection section and bounded window minimization
 */

#ifndef SCIP_REFLECTIONRESCUE_INTERNAL_HPP
#define SCIP_REFLECTIONRESCUE_INTERNAL_HPP

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <limits>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>

namespace scip_reflectionrescue
{
using Mask = uint64_t;
using Integer = int64_t;
using Polynomial = std::map<Mask, Integer>;

struct Refusal : public std::runtime_error
{
   explicit Refusal(const char* message) : std::runtime_error(message) {}
};

inline unsigned countbits(Mask mask)
{
   unsigned count = 0;
   while( mask ) { mask &= mask - 1; ++count; }
   return count;
}

inline int firstbit(Mask mask)
{
   int position = 0;
   while( (mask & 1) == 0 ) { mask >>= 1; ++position; }
   return position;
}

inline int lastbit(Mask mask)
{
   int position = -1;
   while( mask ) { mask >>= 1; ++position; }
   return position;
}

struct Limits
{
   uint64_t proposalwork = 150000000;
   uint64_t dpwork = 2000000000;
   uint64_t bytes = 160ULL * 1024 * 1024;
   unsigned reach = 24;
};

class Work
{
   uint64_t used_ = 0;
   uint64_t limit_;
   const std::function<bool()>& stopped_;
public:
   Work(uint64_t limit, const std::function<bool()>& stopped) : limit_(limit), stopped_(stopped) { check(); }
   void check() const { if( stopped_ && stopped_() ) throw Refusal("interrupted reflection proof"); }
   void charge(uint64_t amount = 1)
   {
      if( amount > limit_ - used_ ) throw Refusal("reflection work allowance");
      uint64_t previous = used_;
      used_ += amount;
      if( (previous >> 16) != (used_ >> 16) ) check();
   }
   uint64_t used() const { return used_; }
};

struct Result
{
   Integer value;
   std::vector<unsigned char> point;
   std::vector<int> pivots;
   unsigned reach;
   uint64_t memory;
   uint64_t operations;
};

/** A coordinate section of the complete reflection group of dimension 1..3. */
inline std::vector<int> section(const Polynomial& original, int n, Work& work, unsigned reachlimit)
{
   Polynomial walsh;
   for( const auto& term : original )
   {
      Mask subset = term.first;
      Integer scaled = term.second * (Integer(16) >> countbits(term.first));
      while( true )
      {
         work.charge();
         walsh[subset] += countbits(subset) % 2 ? -scaled : scaled;
         if( subset == 0 ) break;
         subset = (subset - 1) & term.first;
      }
   }
   std::vector<Mask> rows(n, 0);
   for( const auto& term : walsh )
   {
      if( term.second == 0 || term.first == 0 ) continue;
      Mask row = term.first;
      while( row )
      {
         work.charge();
         int pivot = firstbit(row);
         if( rows[pivot] ) row ^= rows[pivot];
         else { rows[pivot] = row; break; }
      }
   }
   std::vector<Mask> basis;
   for( int free = 0; free < n; ++free )
   {
      if( rows[free] ) continue;
      Mask vector = Mask(1) << free;
      for( int pivot = n - 1; pivot >= 0; --pivot )
         if( rows[pivot] && countbits(rows[pivot] & vector) % 2 ) vector ^= Mask(1) << pivot;
      basis.push_back(vector);
   }
   if( basis.empty() || basis.size() > 3 ) throw Refusal("reflection dimension outside 1..3");
   for( const auto& term : walsh )
      if( term.second != 0 )
         for( Mask vector : basis )
         {
            work.charge();
            if( countbits(term.first & vector) % 2 ) throw Refusal("reflection verification failed");
         }
   const int dimension = int(basis.size());
   std::vector<int> candidate(dimension), best;
   unsigned bestreach = reachlimit + 1;
   size_t bestterms = original.size() + 1;
   uint64_t proposals = 0;
   std::function<void(int, int)> propose = [&](int depth, int start)
   {
      if( depth != dimension )
      {
         for( int i = start; i <= n - (dimension - depth); ++i )
         { candidate[depth] = i; propose(depth + 1, i + 1); }
         return;
      }
      work.charge();
      if( ++proposals > 8192 ) throw Refusal("reflection proposal allowance");
      unsigned columns[3] = {0, 0, 0};
      unsigned rank = 0;
      Mask pivots = 0;
      for( int column : candidate )
      {
         pivots |= Mask(1) << column;
         unsigned value = 0;
         for( int j = 0; j < dimension; ++j ) value |= unsigned((basis[j] >> column) & 1) << j;
         for( int j = 0; j < dimension; ++j )
         {
            if( !(value & (1u << j)) ) continue;
            if( columns[j] ) value ^= columns[j];
            else { columns[j] = value; ++rank; break; }
         }
      }
      if( rank != unsigned(dimension) ) return;
      unsigned reach = 1;
      size_t terms = 0;
      for( const auto& term : original )
      {
         work.charge();
         if( term.first & pivots ) continue;
         ++terms;
         if( term.first == 0 ) continue;
         int left = firstbit(term.first), right = lastbit(term.first);
         unsigned span = unsigned(right - left + 1);
         for( int pivot : candidate ) if( left < pivot && pivot < right ) --span;
         reach = std::max(reach, span);
      }
      if( reach < bestreach || (reach == bestreach && (terms < bestterms
         || (terms == bestterms && (best.empty() || candidate < best)))) )
      { best = candidate; bestreach = reach; bestterms = terms; }
   };
   propose(0, 0);
   if( best.empty() || bestreach > reachlimit ) throw Refusal("no affordable reflection section");
   return best;
}

inline void zeta(std::vector<int32_t>& values, Work& work)
{
   for( size_t half = 1; half < values.size(); half *= 2 )
      for( size_t start = 0; start < values.size(); start += 2 * half )
      {
         work.charge(half);
         for( size_t j = 0; j < half; ++j ) values[start + half + j] += values[start + j];
      }
}

inline Result minimize(const Polynomial& original, int n, const std::function<bool()>& stopped = {},
   const Limits& limits = Limits())
{
   if( n < 2 || n > 36 || original.size() > 20000 || limits.reach > 24 )
      throw Refusal("reflection source dimensions");
   Integer mass = 0;
   for( const auto& term : original )
   {
      if( term.first >> n || countbits(term.first) > 4 || term.second <= -(Integer(1) << 30)
         || term.second >= (Integer(1) << 30) ) throw Refusal("reflection source arithmetic");
      mass += std::abs(term.second);
      if( mass >= (Integer(1) << 30) ) throw Refusal("reflection source mass");
   }
   Work proposals(limits.proposalwork, stopped);
   std::vector<int> pivots = section(original, n, proposals, limits.reach);
   Mask pivotmask = 0;
   for( int pivot : pivots ) pivotmask |= Mask(1) << pivot;
   std::vector<int> columns;
   for( int i = 0; i < n; ++i ) if( !(pivotmask & (Mask(1) << i)) ) columns.push_back(i);
   Polynomial reduced;
   unsigned width = 1;
   for( const auto& term : original )
   {
      proposals.charge();
      if( term.first & pivotmask ) continue;
      Mask mask = 0;
      for( size_t j = 0; j < columns.size(); ++j )
         if( term.first & (Mask(1) << columns[j]) ) mask |= Mask(1) << j;
      reduced[mask] += term.second;
      if( mask ) width = std::max(width, unsigned(lastbit(mask) - firstbit(mask) + 1));
   }
   if( width > limits.reach ) throw Refusal("reflection section reach");
   const int nr = int(columns.size());
   const int retained = std::min(nr, int(std::max(2u, width)) - 1);
   const size_t states = size_t(1) << retained;
   const size_t stages = size_t(nr - retained);
   const size_t tracebytes = (states + 7) / 8;
   /* Conservative shared forecast includes a byte-choice scratch used by the
    * other adapter. Vectors below have no larger payload than this forecast. */
   const uint64_t memory = uint64_t(states) * 13 + uint64_t(stages) * tracebytes;
   if( memory > limits.bytes ) throw Refusal("reflection storage allowance");
   uint64_t initwork = retained ? uint64_t(retained) * (states / 2) : 0;
   uint64_t stagework = initwork + states;
   if( initwork + states > limits.dpwork
      || (stages && stagework > (limits.dpwork - initwork - states) / stages) )
      throw Refusal("reflection DP work forecast");
   Work work(limits.dpwork, stopped);
   std::vector<int32_t> current(states, 0), next(states, 0), values(states, 0);
   std::vector<std::vector<unsigned char>> choices;
   choices.reserve(stages);
   std::vector<std::vector<std::pair<size_t, int32_t>>> factors(nr);
   Integer constant = 0;
   for( const auto& term : reduced )
   {
      if( term.first == 0 ) { constant += term.second; continue; }
      int last = lastbit(term.first);
      if( last < retained ) current[size_t(term.first)] += int32_t(term.second);
      else
      {
         int shift = last - retained;
         Mask local = (term.first ^ (Mask(1) << last)) >> shift;
         factors[last].push_back({size_t(local), int32_t(term.second)});
      }
   }
   current[0] += int32_t(constant);
   zeta(current, work);
   for( int variable = retained; variable < nr; ++variable )
   {
      work.check();
      std::fill(values.begin(), values.end(), 0);
      for( const auto& term : factors[variable] ) values[term.first] += term.second;
      zeta(values, work);
      std::vector<unsigned char> trace(tracebytes, 0);
      const size_t half = states / 2;
      for( size_t q = 0; q < half; ++q )
      {
         if( (q & 65535) == 0 ) work.charge(std::min<size_t>(half - q, 65536) * 2);
         const size_t a = 2 * q, b = a + 1;
         bool choose = current[b] < current[a];
         next[q] = choose ? current[b] : current[a];
         if( choose ) trace[q / 8] |= static_cast<unsigned char>(1u << (q % 8));
         int32_t left = current[a] + values[a], right = current[b] + values[b];
         choose = right < left;
         size_t t = q + half;
         next[t] = choose ? right : left;
         if( choose ) trace[t / 8] |= static_cast<unsigned char>(1u << (t % 8));
      }
      current.swap(next);
      choices.push_back(std::move(trace));
   }
   size_t winner = 0;
   for( size_t i = 0; i < states; ++i )
   {
      if( (i & 65535) == 0 ) work.charge(std::min<size_t>(states - i, 65536));
      if( current[i] < current[winner] ) winner = i;
   }
   Integer optimum = current[winner];
   std::vector<unsigned char> point(n, 0);
   for( int j = 0; j < retained; ++j ) point[columns[nr - retained + j]] = (winner >> j) & 1;
   for( int stage = int(stages) - 1; stage >= 0; --stage )
   {
      unsigned oldbit = (choices[size_t(stage)][winner / 8] >> (winner % 8)) & 1;
      point[columns[stage]] = static_cast<unsigned char>(oldbit);
      winner = ((winner & (states / 2 - 1)) << 1) | oldbit;
   }
   Integer replay = 0;
   for( const auto& term : original )
   {
      proposals.charge();
      bool active = true;
      for( int i = 0; i < n; ++i ) if( (term.first & (Mask(1) << i)) && !point[i] ) active = false;
      if( active ) replay += term.second;
   }
   work.check();
   if( replay != optimum ) throw Refusal("reflection attainer mismatch");
   return {optimum, std::move(point), std::move(pivots), width, memory, proposals.used() + work.used()};
}
}
#endif
