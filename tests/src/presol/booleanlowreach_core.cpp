/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0; see LICENSE. */

#include "scip/booleanlowreach_internal.hpp"
#include <criterion/criterion.h>
#include <limits>

using namespace scip_booleanlowreach;

static void addParity(Polynomial& polynomial, const std::vector<int>& support, Integer coefficient)
{
   for( unsigned int subset = 1; subset < (1u << support.size()); ++subset )
   {
      Mask mask = EMPTY;
      for( unsigned int j = 0; j < support.size(); ++j )
         if( subset & (1u << j) )
            mask = unite(mask, bit(support[j]));
      int size = bitcount(subset);
      accumulate(polynomial, mask, coefficient * (Integer(1) << (size - 1)) * (size % 2 ? 1 : -1));
   }
}

static Integer enumerate(const Polynomial& polynomial, int n)
{
   Integer best = std::numeric_limits<Integer>::max();
   for( unsigned int assignment = 0; assignment < (1u << n); ++assignment )
   {
      Integer value = 0;
      for( const auto& term : polynomial )
         if( (assignment & term.first[0]) == term.first[0] )
            value += term.second;
      best = std::min(best, value);
   }
   return best;
}

Test(booleanlowreach_core, quotient_and_trace_match_enumeration)
{
   uint32_t random = 20261027;
   for( int n = 2; n <= 10; ++n )
      for( int repetition = 0; repetition < 80; ++repetition )
      {
         Polynomial polynomial;
         accumulate(polynomial, EMPTY, repetition - 40);
         for( int term = 0; term < 12; ++term )
         {
            random = 1664525u * random + 1013904223u;
            std::vector<int> support;
            for( int i = 0; i < n; ++i )
               if( (random >> i) & 1u )
                  support.push_back(i);
            if( support.size() > 4 )
               support.resize(4);
            if( support.size() % 2 )
               support.pop_back();
            if( !support.empty() )
               addParity(polynomial, support, Integer((random >> 16) % 15) - 7);
         }
         ExactResult result = minimize(polynomial, n);
         cr_assert_eq(result.value, enumerate(polynomial, n), "n=%d repetition=%d", n, repetition);
      }
}

Test(booleanlowreach_core, one_and_two_gauges_and_constant)
{
   Polynomial one;
   addParity(one, {0, 1}, -3);
   ExactResult a = minimize(one, 2);
   cr_expect_eq(a.gauges, 1);
   cr_expect_eq(a.value, -3);
   Polynomial two;
   addParity(two, {0, 2}, 3);
   addParity(two, {1, 3}, -5);
   addParity(two, {0, 1, 2, 3}, 7);
   ExactResult b = minimize(two, 4);
   cr_expect_eq(b.gauges, 2);
   cr_expect_eq(b.value, -2);
   Polynomial constant;
   accumulate(constant, EMPTY, 7);
   cr_expect_eq(minimize(constant, 2).value, 7);
}

Test(booleanlowreach_core, safe_refusals)
{
   Polynomial asymmetric;
   accumulate(asymmetric, bit(0), 1);
   cr_expect_throw(minimize(asymmetric, 2), Refusal);
   Polynomial wide;
   addParity(wide, {0, 16}, 1);
   cr_expect_throw(minimize(wide, 20), Refusal);
   Polynomial costly;
   addParity(costly, {0, 15}, 1);
   cr_expect_throw(minimize(costly, 120), Refusal);
   Polynomial unknown;
   accumulate(unknown, bit(127), 1);
   cr_expect_throw(minimize(unknown, 4), Refusal);
   cr_expect_throw(add(ARITHMETIC_LIMIT - 1, 1), Refusal);
   cr_expect_throw(multiply(ARITHMETIC_LIMIT / 2, 2), Refusal);
}

Test(booleanlowreach_core, cancellation_before_and_during_dynamic_program)
{
   Polynomial polynomial;
   addParity(polynomial, {0, 15}, 1);
   cr_expect_throw(minimize(polynomial, 32, []() { return true; }), Refusal);
   int polls = 0;
   cr_expect_throw(minimize(polynomial, 32, [&polls]() { return ++polls >= 20; }), Refusal);
   cr_expect_eq(polls, 20);
}
