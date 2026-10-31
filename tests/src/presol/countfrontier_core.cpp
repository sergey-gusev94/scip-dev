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

/**@file countfrontier_core.cpp
 * @brief exact count frontier comparisons against independent enumeration and boundary regressions
 */

#include "scip/countfrontier_internal.hpp"
#include <criterion/criterion.h>
#include <random>

namespace
{

using scip_countfrontier::Term;
using scip_countfrontier::Result;

int64_t evaluate(const std::vector<Term>& terms, uint64_t assignment)
{
   int64_t value = 0;
   for( size_t j = 0; j < terms.size(); ++j )
      if( (assignment & terms[j].mask) == terms[j].mask )
         value += terms[j].coefficient;
   return value;
}

int64_t resource(const std::vector<int64_t>& weights, uint64_t assignment)
{
   int64_t value = 0;
   for( size_t i = 0; i < weights.size(); ++i )
      if( (assignment & (UINT64_C(1) << i)) != 0 )
         value += weights[i];
   return value;
}

void compareEnumeration(int n, const std::vector<Term>& terms, const std::vector<int64_t>& weights,
   int64_t lower, int64_t upper)
{
   int64_t best = std::numeric_limits<int64_t>::max();
   for( uint64_t assignment = 0; assignment < (UINT64_C(1) << n); ++assignment )
   {
      const int64_t total = resource(weights, assignment);
      if( total >= lower && total <= upper )
         best = std::min(best, evaluate(terms, assignment));
   }
   const Result result = scip_countfrontier::solve(n, terms, weights, lower, upper);
   if( best == std::numeric_limits<int64_t>::max() )
   {
      cr_assert(result.empty, "empty resource set incorrectly received a witness: %s", result.reason.c_str());
      cr_assert_not(result.success);
   }
   else
   {
      cr_assert(result.success, "small complete problem was refused: %s", result.reason.c_str());
      cr_assert_eq(result.value, best);
      cr_assert_eq(evaluate(terms, result.assignment), best);
      cr_assert_eq(resource(weights, result.assignment), result.total);
      cr_assert(result.total >= lower && result.total <= upper);
   }
}

} /* namespace */

Test(countfrontier_core, signed_random_against_enumeration)
{
   std::mt19937 random(617243U);
   for( int n = 2; n <= 10; ++n )
   {
      for( int repeat = 0; repeat < 40; ++repeat )
      {
         std::vector<Term> terms;
         terms.push_back(Term(0, static_cast<int>(random() % 15) - 7));
         for( int j = 0; j < 24; ++j )
         {
            uint64_t mask = 0;
            const int degree = 1 + static_cast<int>(random() % 4);
            for( int k = 0; k < degree; ++k )
               mask |= UINT64_C(1) << (random() % n);
            terms.push_back(Term(mask, static_cast<int>(random() % 21) - 10));
         }
         std::vector<int64_t> weights(static_cast<size_t>(n));
         for( int j = 0; j < n; ++j )
            weights[j] = static_cast<int>(random() % 7) - 3;
         const int64_t lower = static_cast<int>(random() % 15) - 7;
         const int64_t upper = lower + static_cast<int>(random() % 5);
         compareEnumeration(n, terms, weights, lower, upper);
      }
   }
}

Test(countfrontier_core, signed_prefixes_are_not_filtered)
{
   /* The first independent component must reach -2 so the second can bring the root back to zero. */
   const std::vector<Term> terms{Term(1, -11), Term(2, -7), Term(4, 5), Term(8, 2)};
   const std::vector<int64_t> weights{-2, 2, 3, -3};
   compareEnumeration(4, terms, weights, 0, 0);
   const Result result = scip_countfrontier::solve(4, terms, weights, 0, 0);
   cr_assert(result.success);
   cr_assert_eq(result.value, -18);
   cr_assert_eq(result.assignment, UINT64_C(3));
}

Test(countfrontier_core, disconnected_components_and_zero_weights)
{
   const std::vector<Term> terms{Term(0, 13), Term(3, -9), Term(12, -8), Term(48, 6),
      Term(64, -4), Term(128, 3)};
   const std::vector<int64_t> weights{1, -1, 2, 0, -2, 3, 0, -3};
   compareEnumeration(8, terms, weights, -1, 1);
   compareEnumeration(8, terms, weights, 17, 20);
}

Test(countfrontier_core, sixty_four_variable_path_with_count)
{
   std::vector<Term> terms;
   for( int i = 0; i < 63; ++i )
   {
      terms.push_back(Term(UINT64_C(1) << i, 128));
      terms.push_back(Term(UINT64_C(1) << (i + 1), 128));
      terms.push_back(Term((UINT64_C(1) << i) | (UINT64_C(1) << (i + 1)), -256));
   }
   for( int i = 0; i < 64; ++i )
      terms.push_back(Term(UINT64_C(1) << i, -1));
   const std::vector<int64_t> weights(64, 1);
   const Result unconstrained = scip_countfrontier::solve(64, terms, weights, 0, 64);
   cr_assert(unconstrained.success, "%s", unconstrained.reason.c_str());
   cr_assert_eq(unconstrained.value, -64);
   cr_assert_eq(unconstrained.assignment, ~UINT64_C(0));
   const Result constrained = scip_countfrontier::solve(64, terms, weights, 32, 32);
   cr_assert(constrained.success, "%s", constrained.reason.c_str());
   /* Any nonconstant binary path has at least one transition; a 32-bit prefix attains it. */
   cr_assert_eq(constrained.value, 96);
   cr_assert_eq(constrained.total, 32);
   cr_assert_eq(evaluate(terms, constrained.assignment), 96);
   cr_assert(constrained.stats.maxseparator <= 1);
   cr_assert(constrained.stats.outputcells <= UINT64_C(100000));
   cr_assert(constrained.stats.predecessors <= UINT64_C(200000));
   cr_assert(constrained.stats.candidates <= UINT64_C(1000000));
   cr_assert(constrained.stats.operations <= UINT64_C(4000000));
   cr_assert(constrained.stats.arraybytes <= UINT64_C(32) * 1024 * 1024);
}

Test(countfrontier_core, sixty_four_weighted_field_path)
{
   std::vector<Term> terms;
   for( int i = 0; i < 63; ++i )
   {
      terms.push_back(Term(UINT64_C(1) << i, 128));
      terms.push_back(Term(UINT64_C(1) << (i + 1), 128));
      terms.push_back(Term((UINT64_C(1) << i) | (UINT64_C(1) << (i + 1)), -256));
   }
   for( int i = 0; i < 64; ++i )
      terms.push_back(Term(UINT64_C(1) << i, -(1 + i % 3)));
   const Result result = scip_countfrontier::solve(64, terms, std::vector<int64_t>(64, 1), 32, 32);
   cr_assert(result.success, "%s", result.reason.c_str());
   /* Two or more transitions cost at least 256-96; a 32-bit suffix costs 128-64=64. */
   cr_assert_eq(result.value, 64);
   cr_assert_eq(result.total, 32);
   cr_assert_eq(evaluate(terms, result.assignment), 64);
}

Test(countfrontier_core, input_boundaries_and_stop)
{
   const std::vector<Term> terms{Term(1, -1)};
   cr_assert_not(scip_countfrontier::solve(1, terms, std::vector<int64_t>(1, 1), 0, 1).success);
   cr_assert_not(scip_countfrontier::solve(2, terms, std::vector<int64_t>{257, 0}, 0, 1).success);
   cr_assert_not(scip_countfrontier::solve(2, terms, std::vector<int64_t>{128, -129}, 0, 1).success);
   cr_assert_not(scip_countfrontier::solve(2, std::vector<Term>{Term(4, 1)},
      std::vector<int64_t>(2, 1), 0, 1).success);
   cr_assert_not(scip_countfrontier::solve(5, std::vector<Term>{Term(31, 1)},
      std::vector<int64_t>(5, 1), 0, 1).success);
   cr_assert_not(scip_countfrontier::solve(2, std::vector<Term>{Term(1, INT64_C(1) << 46)},
      std::vector<int64_t>(2, 1), 0, 1).success);
   cr_assert_not(scip_countfrontier::solve(2, terms, std::vector<int64_t>(2, 1), 2, 1).success);
   cr_assert_not(scip_countfrontier::solve(2, std::vector<Term>{Term(1, std::numeric_limits<int64_t>::min())},
      std::vector<int64_t>(2, 1), 0, 1).success);
   const Result stopped = scip_countfrontier::solve(2, terms, std::vector<int64_t>(2, 1), 0, 1,
      []() { return true; });
   cr_assert_not(stopped.success);
   cr_assert_eq(stopped.reason, "stopped");
   int calls = 0;
   const Result later = scip_countfrontier::solve(64, terms, std::vector<int64_t>(64, 1), 0, 64,
      [&calls]() { return ++calls >= 2; });
   cr_assert_not(later.success);
   cr_assert_eq(later.reason, "stopped");
   cr_assert(calls >= 2);
}

Test(countfrontier_core, graph_width_refuses_without_witness)
{
   std::vector<Term> terms;
   for( int i = 0; i < 13; ++i )
      for( int j = i + 1; j < 13; ++j )
         terms.push_back(Term((UINT64_C(1) << i) | (UINT64_C(1) << j), -1));
   const Result result = scip_countfrontier::solve(13, terms, std::vector<int64_t>(13, 1), 4, 4);
   cr_assert_not(result.success);
   cr_assert_not(result.empty);
   cr_assert_eq(result.reason, "separator limit");
}


Test(countfrontier_core, work_and_storage_caps_refuse)
{
   /* A shared clique gives a predictable separator without depending on coefficient values. */
   std::vector<Term> outputterms;
   for( int i = 53; i < 64; ++i )
      for( int j = i + 1; j < 64; ++j )
         outputterms.push_back(Term((UINT64_C(1) << i) | (UINT64_C(1) << j), 1));
   for( int i = 0; i < 53; ++i )
      for( int j = 53; j < 64; ++j )
         outputterms.push_back(Term((UINT64_C(1) << i) | (UINT64_C(1) << j), 1));
   const Result output = scip_countfrontier::solve(64, outputterms, std::vector<int64_t>(64, 0), 0, 0);
   cr_assert_not(output.success);
   cr_assert_eq(output.reason, "output cell limit");

   std::vector<Term> candidateterms;
   for( int i = 2; i < 12; ++i )
      for( int j = i + 1; j < 12; ++j )
         candidateterms.push_back(Term((UINT64_C(1) << i) | (UINT64_C(1) << j), 1));
   for( int i = 0; i < 2; ++i )
      for( int j = 2; j < 12; ++j )
         candidateterms.push_back(Term((UINT64_C(1) << i) | (UINT64_C(1) << j), 1));
   std::vector<int64_t> candidateweights(12, 0);
   candidateweights[0] = candidateweights[1] = 31;
   const Result candidate = scip_countfrontier::solve(12, candidateterms, candidateweights, 0, 62);
   cr_assert_not(candidate.success);
   cr_assert_eq(candidate.reason, "candidate limit");

   std::vector<Term> predterms;
   for( int i = 56; i < 64; ++i )
      for( int j = i + 1; j < 64; ++j )
         predterms.push_back(Term((UINT64_C(1) << i) | (UINT64_C(1) << j), 1));
   for( int i = 0; i < 56; ++i )
      for( int j = 56; j < 64; ++j )
         predterms.push_back(Term((UINT64_C(1) << i) | (UINT64_C(1) << j), 1));
   std::vector<int64_t> predweights(64, 0);
   predweights[0] = 39;
   const Result pred = scip_countfrontier::solve(64, predterms, predweights, 0, 39);
   cr_assert_not(pred.success);
   cr_assert_eq(pred.reason, "predecessor limit");

   const Result operations = scip_countfrontier::solve(64, std::vector<Term>(32000, Term(1, 1)),
      std::vector<int64_t>(64, 0), 0, 0);
   cr_assert_not(operations.success);
   cr_assert_eq(operations.reason, "operation limit");
}
