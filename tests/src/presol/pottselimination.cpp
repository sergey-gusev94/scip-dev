/* Independent exhaustive checks for the bounded categorical optimizer.
 * Compile with: c++ -std=c++17 -O2 -Isrc tests/src/presol/pottselimination.cpp -o /tmp/test-pottselimination
 */
#include "scip/pottselimination_internal.hpp"
#include "scip/pottscanonical_internal.hpp"

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

namespace
{
using scip_potts::Integer;
using scip_potts::Problem;
using scip_potts::Result;
using Wide = std::int64_t;

void require(bool condition, const std::string& message)
{
   if( !condition )
      throw std::runtime_error(message);
}

/* This oracle evaluates original factors directly and visits every label
 * tuple. It uses neither elimination order nor intermediate tables.
 */
Wide evaluate(const Problem& problem, const std::vector<int>& labels)
{
   Wide value = problem.constant;
   for( std::size_t vertex = 0; vertex < labels.size(); ++vertex )
      value += problem.unary[vertex][labels[vertex]];
   for( const auto& edge : problem.edges )
      if( labels[edge.first.first] == labels[edge.first.second] )
         value += edge.second;
   return value;
}

Wide enumerate(const Problem& problem)
{
   std::vector<int> labels(problem.unary.size(), 0);
   Wide best = evaluate(problem, labels);
   if( labels.empty() )
      return best;
   for( ;; )
   {
      std::size_t position = 0;
      while( position < labels.size() && ++labels[position] == problem.labels )
         labels[position++] = 0;
      if( position == labels.size() )
         return best;
      best = std::min(best, evaluate(problem, labels));
   }
}

void check(const Problem& problem, const std::string& name)
{
   Result result = scip_potts::eliminate(problem);
   require(result.labels.size() == problem.unary.size(), name + ": incomplete point");
   for( int label : result.labels )
      require(0 <= label && label < problem.labels, name + ": invalid label");
   require(evaluate(problem, result.labels) == result.value, name + ": point/value mismatch");
   require(Wide(result.value) == enumerate(problem), name + ": exhaustive optimum mismatch");

   Result repeated = scip_potts::eliminate(problem);
   require(result.value == repeated.value && result.labels == repeated.labels,
      name + ": repeated solve is not deterministic");
}

void checkCanonical(const Problem& problem, const std::string& name)
{
   Result result = scip_potts::eliminateCanonical(problem);
   require(result.labels.size() == problem.unary.size(), name + ": incomplete canonical point");
   for( int label : result.labels )
      require(0 <= label && label < problem.labels, name + ": invalid canonical label");
   require(evaluate(problem, result.labels) == result.value, name + ": canonical point/value mismatch");
   require(Wide(result.value) == enumerate(problem), name + ": canonical optimum mismatch");
   Result repeated = scip_potts::eliminateCanonical(problem);
   require(result.value == repeated.value && result.labels == repeated.labels,
      name + ": canonical traceback is not deterministic");
}

template<class Operation>
void expectRefusal(Operation operation, const std::string& name)
{
   bool refused = false;
   try
   {
      operation();
   }
   catch( const scip_potts::Refusal& )
   {
      refused = true;
   }
   require(refused, name + ": expected a bounded refusal");
}


void cooperativeStop()
{
   Problem problem;
   problem.labels = 3;
   problem.unary.assign(7, std::vector<Integer>(3, 0));
   for( int a = 0; a < 7; ++a ) for( int b = a+1; b < 7; ++b ) problem.edges[{a,b}] = a-b;
   for( bool canonical : { false, true } )
   {
      Result expected = canonical ? scip_potts::eliminateCanonical(problem) : scip_potts::eliminate(problem);
      size_t polls = 0;
      auto interrupt = [&]() { if( ++polls == 40 ) throw scip_potts::Refusal("test stop"); };
      expectRefusal([&]() {
         if( canonical ) (void)scip_potts::eliminateCanonical(problem, 16384, 2000000, interrupt);
         else (void)scip_potts::eliminate(problem, 16384, 2000000, interrupt);
      }, "cooperative interruption");
      require(polls == 40, "stop callback must be reached during work");
      auto proceed = [&]() { ++polls; };
      Result actual = canonical ? scip_potts::eliminateCanonical(problem, 16384, 2000000, proceed)
         : scip_potts::eliminate(problem, 16384, 2000000, proceed);
      require(actual.value == expected.value && actual.labels == expected.labels
         && actual.transitions == expected.transitions, "non-stopping callback must preserve complete result");
      require(actual.value == enumerate(problem), "resumed complete result must match exhaustive oracle");
      expectRefusal([&]() {
         auto stopped = []() { throw scip_potts::Refusal("already stopped"); };
         if( canonical ) (void)scip_potts::eliminateCanonical(problem, 16384, 2000000, stopped);
         else (void)scip_potts::eliminate(problem, 16384, 2000000, stopped);
      }, "entry stop");
   }
}

void fixtures()
{
   Problem dense;
   dense.labels = 16;
   dense.unary.assign(64, std::vector<Integer>(16, 0));
   for( int a = 0; a < 64; ++a ) for( int b = a+1; b < 64; ++b ) dense.edges[{a,b}] = 1;
   expectRefusal([&] { (void)scip_potts::eliminate(dense); }, "input storage refusal");
   require(scip_potts::multiply(-7,9) == -63, "portable checked multiplication");
   expectRefusal([] { (void)scip_potts::multiply(Integer(1)<<50, 3); }, "product range refusal");

   Problem constant;
   constant.labels = 3;
   constant.constant = -17;
   constant.unary = {{0, 0, 0}};
   check(constant, "constant");

   Problem singleton;
   singleton.labels = 4;
   singleton.constant = 11;
   singleton.unary = {{4, -7, 0, 9}};
   check(singleton, "heterogeneous isolated vertex");

   Problem disconnected;
   disconnected.labels = 3;
   disconnected.constant = -13;
   disconnected.unary = {{0, 2, -1}, {-2, 1, 3}, {1, 1, 1}, {7, -5, 3}, {0, 6, -3}, {2, 2, 2}};
   disconnected.edges = {{{0, 1}, -7}, {{0, 2}, 4}, {{1, 2}, 2}, {{3, 4}, -6}};
   check(disconnected, "two components and an isolated vertex");

   Problem ties;
   ties.labels = 4;
   ties.constant = 8;
   ties.unary.assign(7, std::vector<Integer>(4, 0));
   check(ties, "all assignments tied");

   /* A triangle's three positive equality penalties cannot all be avoided
    * with two labels. This catches independent-edge minima used as an optimum.
    */
   Problem frustrated;
   frustrated.labels = 2;
   frustrated.constant = 0;
   frustrated.unary.assign(3, std::vector<Integer>(2, 0));
   frustrated.edges = {{{0, 1}, 7}, {{1, 2}, 4}, {{0, 2}, 6}};
   check(frustrated, "frustrated triangle");

   Problem nonuniform;
   nonuniform.labels = 4;
   nonuniform.constant = -21;
   nonuniform.unary = {{0, -3, 4, 8}, {2, 1, -8, 6}, {7, -5, 0, -1}, {-4, 3, 2, 9}};
   nonuniform.edges = {{{0, 1}, -9}, {{1, 2}, 5}, {{2, 3}, -6}, {{0, 3}, 2}, {{0, 2}, 0}};
   check(nonuniform, "label-dependent unary costs");

}

void exhaustiveRandom()
{
   std::mt19937 generator(781269);
   for( int labels = 2; labels <= 4; ++labels )
      for( int trial = 0; trial < 120; ++trial )
      {
         int vertices = 1 + int(generator() % 7);
         Problem problem;
         problem.labels = labels;
         problem.constant = Integer(generator() % 41) - 20;
         problem.unary.assign(vertices, std::vector<Integer>(labels));
         for( auto& unary : problem.unary )
            for( Integer& cost : unary )
               cost = Integer(generator() % 25) - 12;
         for( int first = 0; first < vertices; ++first )
            for( int second = first + 1; second < vertices; ++second )
               if( generator() % 3 != 0 )
                  problem.edges[{first, second}] = Integer(generator() % 31) - 15;
         check(problem, "random " + std::to_string(labels) + "/" + std::to_string(trial));
      }
}

void refusals()
{
   Problem clique;
   clique.labels = 4;
   clique.constant = 0;
   clique.unary.assign(7, std::vector<Integer>(4, 0));
   for( int first = 0; first < 7; ++first )
      for( int second = first + 1; second < 7; ++second )
         clique.edges[{first, second}] = first + second + 1;
   expectRefusal([&] { scip_potts::eliminate(clique, 8); }, "separator state cap");
   expectRefusal([&] { scip_potts::eliminate(clique, 16384, 1); }, "transition work cap");
   check(clique, "state remains usable after refusal");

   Problem overflow;
   overflow.labels = 2;
   overflow.constant = std::numeric_limits<Integer>::max();
   overflow.unary = {{1, 1}};
   expectRefusal([&] { scip_potts::eliminate(overflow); }, "positive overflow");
   overflow.constant = std::numeric_limits<Integer>::min();
   overflow.unary = {{-1, -1}};
   expectRefusal([&] { scip_potts::eliminate(overflow); }, "negative overflow");

   /* Every input fits the declared exact range; only their sum exceeds it. */
   const Integer large = (Integer(1) << 50) + 1;
   overflow.constant = large;
   overflow.unary = {{large, large}};
   expectRefusal([&] { scip_potts::eliminate(overflow); }, "positive accumulation range");
   overflow.constant = -large;
   overflow.unary = {{-large, -large}};
   expectRefusal([&] { scip_potts::eliminate(overflow); }, "negative accumulation range");

   Problem badShape;
   badShape.labels = 3;
   badShape.constant = 0;
   badShape.unary = {{0, 1}};
   expectRefusal([&] { scip_potts::eliminate(badShape); }, "unary dimension");

   Problem outsideScope;
   outsideScope.labels = 2;
   outsideScope.constant = 0;
   expectRefusal([&] { scip_potts::eliminate(outsideScope); }, "empty categorical scope");
   outsideScope.labels = 1;
   outsideScope.unary = {{0}};
   expectRefusal([&] { scip_potts::eliminate(outsideScope); }, "single-label scope");
}

void canonicalCases()
{
   std::mt19937 generator(219578);
   for( int labels = 2; labels <= 4; ++labels )
      for( int trial = 0; trial < 120; ++trial )
      {
         int vertices = 1 + int(generator() % 8);
         Problem problem;
         problem.labels = labels;
         problem.constant = Integer(generator() % 41) - 20;
         for( int vertex = 0; vertex < vertices; ++vertex )
            problem.unary.emplace_back(labels, Integer(generator() % 19) - 9);
         for( int first = 0; first < vertices; ++first )
            for( int second = first + 1; second < vertices; ++second )
               if( generator() % 3 != 0 )
                  problem.edges[{first, second}] = Integer(generator() % 31) - 15;
         checkCanonical(problem, "canonical random " + std::to_string(labels) + "/" + std::to_string(trial));
      }

   Problem clique;
   clique.labels = 3;
   clique.constant = -9;
   clique.unary.assign(4, std::vector<Integer>(3, 2));
   for( int first = 0; first < 4; ++first )
      for( int second = first + 1; second < 4; ++second )
         clique.edges[{first, second}] = 1;
   checkCanonical(clique, "three-label clique");
   require(scip_potts::eliminateCanonical(clique, 5).value == enumerate(clique),
      "all five separator partitions must fit exactly");
   expectRefusal([&] { scip_potts::eliminateCanonical(clique, 4); }, "canonical partition cap");
   expectRefusal([&] { scip_potts::eliminateCanonical(clique, 16384, 1); }, "canonical work cap");
   checkCanonical(clique, "canonical state remains usable after refusal");

   Problem components;
   components.labels = 4;
   components.constant = 7;
   components.unary.assign(8, std::vector<Integer>(4, -2));
   components.edges = {{{0, 1}, -7}, {{0, 2}, 4}, {{1, 2}, 3}, {{3, 4}, 6}, {{4, 5}, -5}};
   checkCanonical(components, "canonical disconnected components and isolated vertices");
   components.edges.clear();
   checkCanonical(components, "canonical all assignments tied");

   Problem asymmetric;
   asymmetric.labels = 2;
   asymmetric.constant = 0;
   asymmetric.unary = {{0, 1}};
   expectRefusal([&] { scip_potts::eliminateCanonical(asymmetric); }, "asymmetric unary premise");

   Problem overflow;
   overflow.labels = 2;
   overflow.constant = (Integer(1) << 50) + 1;
   overflow.unary = {{(Integer(1) << 50) + 1, (Integer(1) << 50) + 1}};
   expectRefusal([&] { scip_potts::eliminateCanonical(overflow); }, "canonical accumulation range");

   Problem largeSeparator;
   largeSeparator.labels = 16;
   largeSeparator.constant = 0;
   largeSeparator.unary.assign(17, std::vector<Integer>(16, 0));
   for( int first = 0; first < 17; ++first )
      for( int second = first + 1; second < 17; ++second )
         largeSeparator.edges[{first, second}] = 1;
   expectRefusal([&] { scip_potts::eliminateCanonical(largeSeparator,
      std::numeric_limits<size_t>::max(), 100000000); }, "canonical total storage during pattern generation");
}

/* An independent row-transfer oracle for a 5-by-5 signed grid. It keeps every
 * labelled row, uses no graph elimination or label quotient, and checks a
 * useful size that exhaustive whole-point enumeration cannot cover.
 */
void canonicalGrid()
{
   constexpr int width = 5;
   constexpr int rows = 5;
   constexpr int labels = 3;
   constexpr int states = 243;
   std::mt19937 generator(73914);
   Problem problem;
   problem.labels = labels;
   problem.constant = -17;
   problem.unary.assign(width*rows, std::vector<Integer>(labels, 0));
   for( int row = 0; row < rows; ++row )
      for( int column = 0; column < width; ++column )
      {
         int vertex = row*width + column;
         if( column + 1 < width ) problem.edges[{vertex, vertex + 1}] = Integer(generator() % 15) - 7;
         if( row + 1 < rows ) problem.edges[{vertex, vertex + width}] = Integer(generator() % 15) - 7;
      }
   std::vector<std::vector<int>> decoded(states, std::vector<int>(width));
   for( int state = 0; state < states; ++state )
   {
      int remainder = state;
      for( int column = 0; column < width; ++column ) { decoded[state][column] = remainder % labels; remainder /= labels; }
   }
   std::vector<Integer> previous(states, 0);
   for( int row = 0; row < rows; ++row )
   {
      std::vector<Integer> next(states);
      for( int state = 0; state < states; ++state )
      {
         Integer horizontal = 0;
         for( int column = 0; column + 1 < width; ++column )
            if( decoded[state][column] == decoded[state][column + 1] )
               horizontal += problem.edges.at({row*width + column, row*width + column + 1});
         Integer best = 0;
         if( row > 0 )
         {
            for( int old = 0; old < states; ++old )
            {
               Integer candidate = previous[old];
               for( int column = 0; column < width; ++column )
                  if( decoded[state][column] == decoded[old][column] )
                     candidate += problem.edges.at({(row - 1)*width + column, row*width + column});
               if( old == 0 || candidate < best ) best = candidate;
            }
         }
         next[state] = horizontal + best;
      }
      previous.swap(next);
   }
   Integer exact = problem.constant + *std::min_element(previous.begin(), previous.end());
   Result result = scip_potts::eliminateCanonical(problem);
   require(result.value == exact && evaluate(problem, result.labels) == exact, "canonical 5-by-5 row oracle");
}
}

int main()
{
   try
   {
      cooperativeStop();
      fixtures();
      exhaustiveRandom();
      refusals();
      canonicalCases();
      canonicalGrid();
   }
   catch( const std::exception& error )
   {
      std::cerr << "Potts elimination check failed: " << error.what() << '\n';
      return EXIT_FAILURE;
   }
   std::cout << "Potts elimination: fixtures, 720 exhaustive random problems, signed 5-by-5 grid, and refusal checks passed\n";
   return EXIT_SUCCESS;
}
