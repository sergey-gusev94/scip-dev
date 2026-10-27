/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

#include "scip/cardinalitycore_internal.hpp"
#include <criterion/criterion.h>
#include <limits>

using namespace scip_cardinalitycore;

static Integer brute(Integer c, const std::vector<Integer>& l,
   const std::vector<std::vector<Integer>>& q, int k)
{
   Integer best = LIMIT;
   for( unsigned mask = 0; mask < (1u << l.size()); ++mask )
   {
      int count = 0;
      Integer value = c;
      for( size_t i = 0; i < l.size(); ++i ) if( (mask >> i) & 1u )
      {
         ++count;
         value += l[i];
         for( size_t j = 0; j < i; ++j ) if( (mask >> j) & 1u ) value += q[i][j];
      }
      if( count == k ) best = std::min(best, value);
   }
   return best;
}

Test(cardinalitycore_core, all_small_cardinality_slices_match_original_oracle)
{
   uint32_t rng = 71231;
   int comparisons = 0;
   for( int n = 2; n <= 10; ++n ) for( int repetition = 0; repetition < 20; ++repetition )
   {
      std::vector<Integer> l(n);
      std::vector<std::vector<Integer>> q(n, std::vector<Integer>(n));
      for( int i = 0; i < n; ++i )
      {
         rng = rng * 1664525u + 1013904223u;
         l[i] = Integer(rng % 31) - 15;
         for( int j = 0; j < i; ++j )
         {
            rng = rng * 1664525u + 1013904223u;
            q[i][j] = q[j][i] = Integer(rng % 21) - 10;
         }
      }
      for( int k = 0; k <= n; ++k )
      {
         Result result = minimize(repetition - 10, l, q, k);
         cr_assert_eq(result.value, brute(repetition - 10, l, q, k));
         cr_assert_eq(evaluate(repetition - 10, l, q, result.point), result.value);
         cr_assert_eq(std::count(result.point.begin(), result.point.end(), 1), k);
         ++comparisons;
      }
   }
   cr_assert_eq(comparisons, 1260);
}

Test(cardinalitycore_core, weak_sum_and_nonprefix_residual_core)
{
   const int n = 16;
   std::vector<Integer> l(n), p(n);
   std::vector<std::vector<Integer>> q(n, std::vector<Integer>(n));
   for( int i = 0; i < n; ++i ) { l[i] = i % 5 - 2; p[i] = i % 7 - 3; }
   for( int i = 0; i < n; ++i ) for( int j = 0; j < i; ++j )
      q[i][j] = q[j][i] = p[i] + p[j] + ((i == 13 || j == 4) ? i - j : 0);
   for( int k : {0, 1, 5, 9, 15, 16} )
   {
      Result result = minimize(7, l, q, k);
      cr_expect_eq(result.value, brute(7, l, q, k));
      cr_expect_eq(evaluate(7, l, q, result.point), result.value);
   }
}

Test(cardinalitycore_core, signed_ties_and_safe_refusals)
{
   std::vector<Integer> l(120, 0);
   std::vector<std::vector<Integer>> q(120, std::vector<Integer>(120));
   Result result = minimize(-8, l, q, 60);
   cr_expect_eq(result.value, -8);
   cr_expect_eq(std::count(result.point.begin(), result.point.end(), 1), 60);
   cr_expect_throw(minimize(0, l, q, -1), Refusal);
   cr_expect_throw(minimize(0, l, q, 121), Refusal);
   l[0] = std::numeric_limits<Integer>::min();
   cr_expect_throw(minimize(0, l, q, 1), Refusal);
   cr_expect_throw(add(LIMIT - 1, 1), Refusal);
   cr_expect_throw(multiply(LIMIT / 2, 2), Refusal);
   l[0] = 0;
   q[119].clear();
   cr_expect_throw(minimize(0, l, q, 60), Refusal);
}

Test(cardinalitycore_core, high_index_star_uses_one_core_vertex)
{
   std::vector<Integer> l(120, 0);
   std::vector<std::vector<Integer>> q(120, std::vector<Integer>(120));
   for( int i = 0; i < 119; ++i ) q[i][119] = q[119][i] = 1;
   Result result = minimize(0, l, q, 60);
   cr_expect_eq(result.value, 0);
   cr_expect_eq(result.coversize, 1);
   cr_expect_eq(result.point[119], 0);
   cr_expect_eq(std::count(result.point.begin(), result.point.end(), 1), 60);
}

static bool cancelAfterPolls(void* data)
{
   auto* remaining = static_cast<int*>(data);
   return --*remaining == 0;
}

Test(cardinalitycore_core, cancellation_discards_incomplete_computation)
{
   std::vector<Integer> l(120, 0);
   std::vector<std::vector<Integer>> q(120, std::vector<Integer>(120));
   int polls = 1;
   cr_expect_throw(minimize(0, l, q, 60, {cancelAfterPolls, &polls}), Refusal);
   cr_expect_eq(polls, 0);
   /* Seven validation polls precede residual construction. Cancellation at the
    * twelfth poll therefore exercises periodic checks inside the actual solve.
    */
   polls = 12;
   cr_expect_throw(minimize(0, l, q, 60, {cancelAfterPolls, &polls}), Refusal);
   cr_expect_eq(polls, 0);
   cr_expect_eq(minimize(0, l, q, 60).value, 0);
}
