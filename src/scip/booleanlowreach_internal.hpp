/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

/**@file booleanlowreach_internal.hpp
 * @brief bounded exact Boolean polynomial optimization, internal to the presolver
 *
 * Integer polynomial -> Walsh coefficients -> complement quotient -> path DP.
 * All refusals occur before the owning presolver changes SCIP's model.
 */

#ifndef SCIP_BOOLEANLOWREACH_INTERNAL_HPP
#define SCIP_BOOLEANLOWREACH_INTERNAL_HPP

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <map>
#include <stdexcept>
#include <vector>
#include <utility>

namespace scip_booleanlowreach
{
using Integer = int64_t;
using Mask = std::array<uint64_t, 2>;
using Polynomial = std::map<Mask, Integer>;

class Refusal : public std::runtime_error
{
public:
   explicit Refusal(const char* reason) : std::runtime_error(reason) {}
};

static const Integer ARITHMETIC_LIMIT = Integer(1) << 52;
static const Mask EMPTY = {{0, 0}};

inline Integer add(Integer a, Integer b)
{
   if( b >= ARITHMETIC_LIMIT || b <= -ARITHMETIC_LIMIT
      || a >= ARITHMETIC_LIMIT || a <= -ARITHMETIC_LIMIT
      || (b > 0 && a >= ARITHMETIC_LIMIT - b)
      || (b < 0 && a <= -ARITHMETIC_LIMIT - b) )
      throw Refusal("integer arithmetic limit");
   return a + b;
}

inline Integer multiply(Integer a, Integer b)
{
   if( a >= ARITHMETIC_LIMIT || a <= -ARITHMETIC_LIMIT
      || b >= ARITHMETIC_LIMIT || b <= -ARITHMETIC_LIMIT )
      throw Refusal("integer arithmetic limit");
   Integer aa = std::abs(a);
   Integer bb = std::abs(b);
   if( bb != 0 && aa > (ARITHMETIC_LIMIT - 1) / bb )
      throw Refusal("integer multiplication limit");
   return a * b;
}

inline Integer integer(double x)
{
   if( !std::isfinite(x) || x != std::trunc(x) || std::abs(x) >= double(Integer(1) << 46) )
      throw Refusal("noninteger or large source coefficient");
   return Integer(x);
}

inline Mask bit(int i)
{
   Mask mask = EMPTY;
   mask[i / 64] = uint64_t(1) << (i % 64);
   return mask;
}

inline bool contains(const Mask& mask, int i)
{
   return (mask[i / 64] & (uint64_t(1) << (i % 64))) != 0;
}

inline int bitcount(uint64_t bits)
{
   int count = 0;
   while( bits != 0 )
   {
      bits &= bits - 1;
      ++count;
   }
   return count;
}

inline int degree(const Mask& mask)
{
   return bitcount(mask[0]) + bitcount(mask[1]);
}

inline Mask unite(const Mask& a, const Mask& b)
{
   return {{a[0] | b[0], a[1] | b[1]}};
}

inline void accumulate(Polynomial& polynomial, const Mask& mask, Integer coefficient)
{
   auto position = polynomial.find(mask);
   Integer value = add(position == polynomial.end() ? 0 : position->second, coefficient);
   if( value != 0 )
      polynomial[mask] = value;
   else if( position != polynomial.end() )
      polynomial.erase(position);
   if( polynomial.size() > 8192 )
      throw Refusal("polynomial term limit");
}

struct ExactResult
{
   Integer value;
   std::vector<unsigned char> assignment;
   int gauges;
   int width;
   uint64_t operations;
};

/** Returns a minimum and a checked attainer of an integer polynomial on {0,1}^n.
 * The source is limited to degree four, natural reach sixteen, and complement symmetry.
 */
inline ExactResult minimize(const Polynomial& polynomial, int n,
   const std::function<bool()>& stopped = {})
{
   auto checkpoint = [&stopped]()
   {
      if( stopped && stopped() )
         throw Refusal("solve stopped");
   };
   unsigned int visited = 0;
   auto termcheckpoint = [&]()
   {
      if( (++visited & 63u) == 0 )
         checkpoint();
   };
   checkpoint();
   if( n < 2 || n > 120 )
      throw Refusal("binary dimension limit");
   int maxdegree = 0;
   Integer magnitude = 0;
   for( const auto& term : polynomial )
   {
      termcheckpoint();
      if( term.second >= ARITHMETIC_LIMIT || term.second <= -ARITHMETIC_LIMIT )
         throw Refusal("source coefficient limit");
      int first = n;
      int last = -1;
      for( int i = 0; i < 128; ++i )
      {
         if( !contains(term.first, i) )
            continue;
         if( i >= n )
            throw Refusal("unknown polynomial variable");
         first = std::min(first, i);
         last = i;
      }
      if( last - first + 1 > 16 || degree(term.first) > 4 )
         throw Refusal("polynomial degree or reach limit");
      maxdegree = std::max(maxdegree, degree(term.first));
      magnitude = add(magnitude, std::abs(term.second));
   }
   if( magnitude >= (Integer(1) << 46) )
      throw Refusal("source magnitude limit");

   /* x_i=(1-(-1)^x_i)/2. Expand each degree-at-most-four monomial exactly. */
   const Integer scale = Integer(1) << maxdegree;
   Polynomial walsh;
   for( const auto& term : polynomial )
   {
      termcheckpoint();
      std::vector<int> support;
      for( int i = 0; i < n; ++i )
         if( contains(term.first, i) )
            support.push_back(i);
      Integer coefficient = multiply(term.second, scale >> support.size());
      for( unsigned int subset = 0; subset < (1u << support.size()); ++subset )
      {
         Mask mask = EMPTY;
         for( unsigned int j = 0; j < support.size(); ++j )
            if( subset & (1u << j) )
               mask = unite(mask, bit(support[j]));
         accumulate(walsh, mask, bitcount(subset) % 2 ? -coefficient : coefficient);
      }
   }

   int gauges = 2;
   for( const auto& term : walsh )
   {
      termcheckpoint();
      if( degree(term.first) % 2 )
         throw Refusal("objective is not complement invariant");
      int even = 0;
      for( int i = 0; i < n; i += 2 )
         even += contains(term.first, i);
      if( even % 2 )
         gauges = 1;
   }

   /* For each residue class modulo g, pair the support indices. The parity of
    * each pair (i,j) is y_i xor y_(i+g) xor ... xor y_(j-g), y_i=x_i xor x_(i+g).
    * Fixing the last g x bits to zero chooses one representative of every orbit.
    */
   Polynomial parity;
   Integer constant = 0;
   for( const auto& term : walsh )
   {
      termcheckpoint();
      constant = add(constant, term.second);
      if( term.first == EMPTY )
         continue;
      Mask mask = EMPTY;
      for( int residue = 0; residue < gauges; ++residue )
      {
         int start = -1;
         for( int i = residue; i < n; i += gauges )
         {
            if( !contains(term.first, i) )
               continue;
            if( start < 0 )
               start = i;
            else
            {
               for( int j = start; j < i; j += gauges )
                  mask = unite(mask, bit(j));
               start = -1;
            }
         }
         if( start >= 0 )
            throw Refusal("inconsistent complement quotient");
      }
      accumulate(parity, mask, multiply(-2, term.second));
   }

   const int ny = n - gauges;
   int width = 2; /* Padding width one makes the same trace recurrence apply. */
   Integer totalmagnitude = std::abs(constant);
   for( const auto& term : parity )
   {
      termcheckpoint();
      int first = ny;
      int last = -1;
      for( int i = 0; i < ny; ++i )
         if( contains(term.first, i) )
         {
            first = std::min(first, i);
            last = i;
         }
      if( last < 0 )
         throw Refusal("empty parity support");
      width = std::max(width, last - first + 1);
      totalmagnitude = add(totalmagnitude, std::abs(term.second));
   }
   if( width > 15 || totalmagnitude >= ARITHMETIC_LIMIT / 2 )
      throw Refusal("quotient arithmetic or width limit");
   const unsigned int tablesize = 1u << width;
   const unsigned int states = tablesize / 2;
   const uint64_t operations = uint64_t(ny) * tablesize * (width + 3);
   const uint64_t bytes = uint64_t(ny) * states + uint64_t(tablesize + 2 * states) * sizeof(Integer);
   if( operations > 30000000 || bytes > 8 * 1024 * 1024 )
      throw Refusal("dynamic program resource limit");

   struct LocalTerm { unsigned int mask; Integer coefficient; };
   std::vector<std::vector<LocalTerm>> stages(ny);
   for( const auto& term : parity )
   {
      termcheckpoint();
      int last = ny - 1;
      while( !contains(term.first, last) )
         --last;
      unsigned int mask = 0;
      for( int i = std::max(0, last - width + 1); i <= last; ++i )
         if( contains(term.first, i) )
            mask |= 1u << (i - last + width - 1);
      stages[last].push_back({mask, term.second});
   }

   const Integer infinity = ARITHMETIC_LIMIT;
   checkpoint();
   std::vector<Integer> previous(states, infinity), next(states), costs(tablesize);
   std::vector<unsigned char> trace(uint64_t(ny) * states);
   previous[0] = 0;
   for( int stage = 0; stage < ny; ++stage )
   {
      checkpoint();
      std::fill(costs.begin(), costs.end(), 0);
      Integer total = 0;
      for( const auto& term : stages[stage] )
      {
         costs[term.mask] = add(costs[term.mask], term.coefficient);
         total = add(total, term.coefficient);
      }
      /* Walsh-Hadamard transform: H[z]=sum a_S (-1)^parity(S & z).
       * Hence the local parity cost is (sum a_S-H[z])/2, exactly.
       */
      for( unsigned int stride = 1; stride < tablesize; stride *= 2 )
      {
         checkpoint();
         for( unsigned int block = 0; block < tablesize; block += 2 * stride )
            for( unsigned int j = 0; j < stride; ++j )
            {
               Integer left = costs[block + j];
               Integer right = costs[block + stride + j];
               costs[block + j] = add(left, right);
               costs[block + stride + j] = add(left, -right);
            }
      }
      for( auto& cost : costs )
      {
         Integer numerator = add(total, -cost);
         if( numerator % 2 != 0 )
            throw Refusal("noninteger parity cost");
         cost = numerator / 2;
      }
      for( unsigned int state = 0; state < states; ++state )
      {
         unsigned int window = 2 * state;
         unsigned int old = window & (states - 1);
         Integer a = previous[old] == infinity ? infinity : add(previous[old], costs[window]);
         Integer b = previous[old + 1] == infinity ? infinity : add(previous[old + 1], costs[window + 1]);
         trace[uint64_t(stage) * states + state] = b < a;
         next[state] = std::min(a, b);
      }
      previous.swap(next);
   }

   unsigned int state = unsigned(std::min_element(previous.begin(), previous.end()) - previous.begin());
   Integer numerator = add(constant, previous[state]);
   if( numerator % scale != 0 )
      throw Refusal("noninteger source optimum");
   std::vector<unsigned char> y(ny, 0), x(n, 0);
   for( int j = 0; j < width - 1; ++j )
      if( ny - width + 1 + j >= 0 )
         y[ny - width + 1 + j] = (state >> j) & 1;
   for( int stage = ny - 1; stage >= 0; --stage )
   {
      unsigned int discarded = trace[uint64_t(stage) * states + state];
      if( stage - width + 1 >= 0 )
         y[stage - width + 1] = discarded;
      state = (2 * state & (states - 1)) | discarded;
   }
   for( int i = ny - 1; i >= 0; --i )
      x[i] = y[i] ^ x[i + gauges];

   Integer actual = 0;
   for( const auto& term : polynomial )
   {
      termcheckpoint();
      bool active = true;
      for( int i = 0; i < n; ++i )
         if( contains(term.first, i) && !x[i] )
            active = false;
      if( active )
         actual = add(actual, term.second);
   }
   if( actual != numerator / scale )
      throw Refusal("original polynomial attainer mismatch");
   checkpoint();
   return {actual, std::move(x), gauges, width, operations};
}
}
#endif
