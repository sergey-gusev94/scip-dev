#include "scip/reflectionrescue_internal.hpp"
#include <criterion/criterion.h>
#include <cstdlib>

using namespace scip_reflectionrescue;

static uint64_t seed = 934875;
static uint64_t draw()
{
   seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
   return seed;
}

static Integer evaluate(const Polynomial& polynomial, Mask bits)
{
   Integer value = 0;
   for( const auto& term : polynomial ) if( (bits & term.first) == term.first ) value += term.second;
   return value;
}

static void character(Polynomial& polynomial, Mask support, Integer coefficient)
{
   Mask subset = support;
   while( true )
   {
      Integer factor = Integer(1) << countbits(subset);
      polynomial[subset] += coefficient * (countbits(subset) % 2 ? -factor : factor);
      if( subset == 0 ) break;
      subset = (subset - 1) & support;
   }
}

Test(reflectionrescue_core, independently_enumerated_signed_objectives)
{
   unsigned comparisons = 0;
   for( int n = 3; n <= 11; ++n ) for( int repeat = 0; repeat < 16; ++repeat )
   {
      Polynomial polynomial;
      for( int i = 0; i < n; ++i ) for( int j = 0; j < i; ++j )
         character(polynomial, (Mask(1) << i) | (Mask(1) << j), Integer(draw() % 7) - 3);
      if( n >= 4 ) for( int j = 0; j < 3; ++j )
      {
         Mask support = 0;
         while( countbits(support) < 4 ) support |= Mask(1) << (draw() % n);
         character(polynomial, support, Integer(draw() % 5) - 2);
      }
      for( auto it = polynomial.begin(); it != polynomial.end(); )
         if( it->second == 0 ) it = polynomial.erase(it); else ++it;
      if( polynomial.empty() ) continue;
      Integer reference = std::numeric_limits<Integer>::max();
      for( Mask bits = 0; bits < (Mask(1) << n); ++bits ) reference = std::min(reference, evaluate(polynomial, bits));
      Result answer = minimize(polynomial, n);
      cr_assert_eq(answer.value, reference, "n=%d repeat=%d", n, repeat);
      Mask winner = 0;
      for( int i = 0; i < n; ++i ) winner |= Mask(answer.point[i]) << i;
      cr_assert_eq(evaluate(polynomial, winner), reference);
      for( int pivot : answer.pivots ) cr_assert_eq(answer.point[pivot], 0);
      ++comparisons;
   }
   cr_assert_geq(comparisons, 140);
}

Test(reflectionrescue_core, three_reflections_and_safe_refusals)
{
   Polynomial polynomial;
   character(polynomial, 3, 2);
   character(polynomial, 12, -3);
   character(polynomial, 48, 1);
   Result answer = minimize(polynomial, 6);
   cr_assert_eq(answer.pivots.size(), 3);
   cr_assert_eq(answer.value, -6);
   Polynomial four = polynomial;
   character(four, 192, 2);
   cr_assert_throw(minimize(four, 8), Refusal);
   Polynomial field = {{1, 1}, {2, 1}, {3, 1}};
   cr_assert_throw(minimize(field, 2), Refusal);
   Polynomial large = {{0, Integer(1) << 30}};
   cr_assert_throw(minimize(large, 3), Refusal);
   Polynomial degree = {{31, 1}};
   cr_assert_throw(minimize(degree, 5), Refusal);
   Limits limits;
   limits.bytes = 0;
   cr_assert_throw(minimize(polynomial, 6, {}, limits), Refusal);
   limits = Limits(); limits.proposalwork = 1;
   cr_assert_throw(minimize(polynomial, 6, {}, limits), Refusal);
   limits = Limits(); limits.dpwork = 1;
   cr_assert_throw(minimize(polynomial, 6, {}, limits), Refusal);
   unsigned calls = 0;
   cr_assert_throw(minimize(polynomial, 6, [&calls]() { return ++calls >= 2; }), Refusal);
}

Test(reflectionrescue_core, wide_original_interval_and_complete_traceback)
{
   Polynomial polynomial;
   for( int i = 0; i < 24; ++i ) character(polynomial, (Mask(1) << i) | (Mask(1) << (i + 1)), 1);
   character(polynomial, (Mask(1) << 24) | 1, -1);
   Result answer = minimize(polynomial, 25);
   cr_assert_eq(answer.value, -25);
   cr_assert_eq(answer.reach, 2);
   cr_assert_eq(answer.pivots.size(), 1);
   cr_assert_eq(answer.pivots[0], 0);
   for( int i = 0; i < 25; ++i ) cr_assert_eq(answer.point[i], i % 2);
}
