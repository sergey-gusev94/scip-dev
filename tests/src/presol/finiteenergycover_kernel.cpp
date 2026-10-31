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

/**@file finiteenergycover_kernel.cpp
 * @brief complete-cover and exact-arithmetic boundary tests
 */
#include "scip/presol_finiteenergycover.cpp"
#include "scip/scipdefplugins.h"
#include "scip/expr_pow.h"
#include "scip/expr_sum.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "blockmemshell/memory.h"
#include <memory>

#ifdef __GNUC__
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wshadow"
#pragma GCC diagnostic ignored "-Wredundant-decls"
#endif
#include <criterion/criterion.h>
#ifdef __GNUC__
#pragma GCC diagnostic pop
#endif

namespace
{
void okay(SCIP_RETCODE code) { cr_assert_eq(code, SCIP_OKAY); }

struct Fixture
{
   SCIP* scip = NULL;
   std::vector<SCIP_VAR*> variables;
   std::unique_ptr<Model> model;
   Fixture(int size, bool binary = false)
   {
      okay(SCIPcreate(&scip));
      okay(SCIPincludeDefaultPlugins(scip));
      okay(SCIPcreateProbBasic(scip, "finite-cover-kernel"));
      model.reset(new Model(scip));
      /* These tests check mathematics rather than machine throughput. The
       * production callback retains its own 50 ms admission deadline. */
      model->budget.deadline = std::chrono::steady_clock::now() + std::chrono::seconds(20);
      for( int i = 0; i < size; ++i )
      {
         SCIP_VAR* var = NULL;
         std::string name = "x" + std::to_string(i);
         okay(SCIPcreateVarBasic(scip, &var, name.c_str(), binary ? 0.0 : -2.0, binary ? 1.0 : 2.0,
            0.0, binary ? SCIP_VARTYPE_BINARY : SCIP_VARTYPE_INTEGER));
         okay(SCIPaddVar(scip, var));
         variables.push_back(var);
         model->active.push_back(i);
      }
      model->original = variables;
      model->current = variables;
      model->fixed.assign(size, false);
      model->point.resize(size);
   }
   ~Fixture()
   {
      model.reset();
      for( SCIP_VAR*& var : variables ) okay(SCIPreleaseVar(scip, &var));
      okay(SCIPfree(&scip));
      cr_assert_eq(BMSgetMemoryUsed(), 0);
   }
   void row(Polynomial polynomial, Fraction side, bool equality)
   {
      Row row;
      row.polynomial = std::move(polynomial);
      row.haslower = equality;
      row.hasupper = true;
      row.lower = side;
      row.upper = side;
      model->rows.push_back(std::move(row));
   }
};

void grid(Fixture& fixture, int width, int energy)
{
   Model& model = *fixture.model;
   for( int r = 0; r < width; ++r )
   {
      Polynomial row;
      Polynomial column;
      for( int c = 0; c < width; ++c )
      {
         insert(row, Term(-1, r * width + c), Fraction(1));
         insert(column, Term(-1, c * width + r), Fraction(1));
      }
      fixture.row(row, Fraction(), true);
      fixture.row(column, Fraction(), true);
   }
   Polynomial resource;
   for( int r = 0; r < width; ++r )
      for( int c = 0; c < width; ++c )
      {
         int i = r * width + c;
         insert(resource, Term(i, i), Fraction(1));
         insert(model.objective, Term(i, i), Fraction(-(r + 1) * (c + 1)));
      }
   fixture.row(resource, Fraction(energy), false);
}

Answer rectangle(Fixture& fixture)
{
   Graph graph;
   cr_assert(network(*fixture.model, graph));
   return integerRectangles(*fixture.model, graph, resources(*fixture.model));
}

template<class Action> bool declined(Action action)
{
   try { action(); }
   catch( const Decline& ) { return true; }
   return false;
}
}

Test(finiteenergycover_kernel, bounded_fraction_arithmetic)
{
   cr_assert(Fraction(1, 3) == Fraction(2, 6));
   cr_assert_eq(Fraction(-1, 3).floor(), -1);
   cr_assert_eq(Fraction(-1, 3).ceil(), 0);
   cr_assert(Fraction(CAP - 1, CAP) > Fraction(CAP - 2, CAP - 1));
   cr_assert(declined([] { (void)(Fraction(CAP) + Fraction(1)); }));
   cr_assert(declined([] { (void)(Fraction(CAP) * Fraction(2)); }));
   cr_assert(declined([] { (void)Fraction::real(1e-300); }));
   cr_assert(declined([] { (void)Fraction(1, 3).exactDouble(); }));
   Fraction value(2);
   cr_assert(declined([&] { for( int i = 0; i < 40; ++i ) value = value * value; }));
}

Test(finiteenergycover_kernel, solver_stop_and_time_budget)
{
   {
      Fixture fixture(1);
      fixture.model->budget.use(0);
      okay(SCIPinterruptSolve(fixture.scip));
      cr_assert(declined([&]() { fixture.model->budget.use(0); }));
   }
   {
      Fixture fixture(1);
      okay(SCIPsetRealParam(fixture.scip, "limits/time", 0.0));
      Budget budget(fixture.scip);
      cr_assert(declined([&]() { budget.use(0); }));
   }
}

Test(finiteenergycover_kernel, midpoint_orientation_and_strict_slack)
{
   for( Fraction allowance : {Fraction(3, 4), Fraction(1)} )
   {
      Fixture fixture(2);
      Polynomial upper;
      Polynomial lower;
      for( int i = 0; i < 2; ++i )
      {
         /* Unequal weights and gradients cancel exactly, including the
          * lower row's orientation and the two finite sides. */
         insert(upper, Term(i, i), Fraction(i + 1));
         insert(upper, Term(-1, i), Fraction(2 * (i + 1)));
         insert(lower, Term(i, i), Fraction(-(i + 1)));
         insert(lower, Term(-1, i), Fraction(2 * (i + 1)));
         insert(fixture.model->objective, Term(-1, i), Fraction(-1));
      }
      fixture.row(upper, allowance, false);
      Row row;
      row.polynomial = lower;
      row.haslower = true;
      row.hasupper = false;
      row.lower = -allowance;
      fixture.model->rows.push_back(row);
      auto candidates = resources(*fixture.model);
      cr_assert_not(singleton(*fixture.model, candidates).complete);
      Answer answer = midpointCover(*fixture.model, candidates, NULL);
      if( allowance == Fraction(3, 4) )
      {
         cr_assert(answer.complete && answer.haspoint && answer.value.zero());
         cr_assert_str_eq(answer.route, "midpoint-singleton");
      }
      else cr_assert_not(answer.complete);
   }
}

Test(finiteenergycover_kernel, midpoint_pair_cap_and_full_source)
{
   Fixture fixture(1);
   Polynomial plusrow;
   Polynomial minusrow;
   insert(plusrow, Term(0, 0), Fraction(1));
   insert(plusrow, Term(-1, 0), Fraction(2));
   insert(minusrow, Term(0, 0), Fraction(1));
   insert(minusrow, Term(-1, 0), Fraction(-2));
   fixture.row(plusrow, Fraction(), false);
   fixture.row(minusrow, Fraction(), false);
   std::vector<Polynomial> candidates(33, plusrow);
   candidates.push_back(minusrow);
   cr_assert_not(midpointCover(*fixture.model, candidates, NULL).complete);
   candidates.erase(candidates.begin());
   Answer answer = midpointCover(*fixture.model, candidates, NULL);
   cr_assert(answer.complete && answer.haspoint && answer.point[0].zero());
   /* A derived necessary row never replaces an original side condition. */
   Polynomial exclude;
   insert(exclude, Term(-1, 0), Fraction(-1));
   fixture.row(exclude, Fraction(-1), false);
   cr_assert_not(midpointCover(*fixture.model, {plusrow, minusrow}, NULL).complete);
}

Test(finiteenergycover_kernel, midpoint_exact_coefficients_and_eligibility)
{
   {
      Fixture fixture(1, true);
      const Int large = Int(1) << 54;
      Polynomial first;
      Polynomial second;
      insert(first, Term(0, 0), Fraction(large + 4));
      insert(first, Term(-1, 0), Fraction(-large));
      insert(first, Term(-1, -1), Fraction(-4));
      insert(second, Term(0, 0), Fraction(2));
      insert(second, Term(-1, 0), Fraction(-2));
      fixture.row(first, Fraction(), false);
      fixture.row(second, Fraction(), false);
      insert(fixture.model->objective, Term(-1, 0), Fraction(-1));
      /* A rounded double midpoint would wrongly exclude x=1. The exact
       * midpoint retains its zero activity, so no singleton is certified. */
      cr_assert_not(midpointCover(*fixture.model, {first, second}, NULL).complete);
      std::vector<Fraction> one(1, Fraction(1));
      cr_assert(fixture.model->feasible(one));
   }
   {
      Fixture fixture(2);
      Polynomial first;
      Polynomial second;
      insert(first, Term(0, 0), Fraction(3));
      insert(first, Term(1, 1), Fraction(-1));
      insert(second, Term(0, 0), Fraction(-1));
      insert(second, Term(1, 1), Fraction(3));
      fixture.row(first, Fraction(), false);
      fixture.row(second, Fraction(), false);
      /* Their midpoint is positive, but neither original resource is in
       * the admitted positive-diagonal pair scope. */
      cr_assert_not(midpointCover(*fixture.model, {first, second}, NULL).complete);
   }
}

Test(finiteenergycover_kernel, midpoint_rectangle_and_resource_refusal)
{
   {
      Fixture fixture(4);
      grid(fixture, 2, 5);
      Polynomial first = fixture.model->rows.back().polynomial;
      Polynomial second = first;
      fixture.model->rows.pop_back();
      fixture.model->objective.clear();
      insert(fixture.model->objective, Term(-1, 0), Fraction(-1));
      insert(first, Term(-1, 0), Fraction(2));
      insert(second, Term(-1, 0), Fraction(-2));
      fixture.row(first, Fraction(5), false);
      fixture.row(second, Fraction(5), false);
      Graph graph;
      cr_assert(network(*fixture.model, graph));
      auto candidates = resources(*fixture.model);
      cr_assert_not(singleton(*fixture.model, candidates).complete);
      cr_assert_not(integerRectangles(*fixture.model, graph, candidates).complete);
      Answer answer = midpointCover(*fixture.model, candidates, &graph);
      cr_assert(answer.complete && answer.haspoint && answer.value.zero());
      /* The relaxed implicit minimum violates an original resource, so the
       * ordinary explicit quadratic scan must complete before publication. */
      cr_assert_str_eq(answer.route, "midpoint-quadratic-rectangles");
   }
   for( bool expired : {false, true} )
   {
      Fixture fixture(1);
      Polynomial first;
      Polynomial second;
      insert(first, Term(0, 0), Fraction(1));
      insert(first, Term(-1, 0), Fraction(2));
      insert(second, Term(0, 0), Fraction(1));
      insert(second, Term(-1, 0), Fraction(-2));
      if( expired ) fixture.model->budget.deadline = std::chrono::steady_clock::now() - std::chrono::seconds(1);
      else fixture.model->budget.remaining = 1;
      cr_assert(declined([&]() { (void)midpointCover(*fixture.model, {first, second}, NULL); }));
   }
}

Test(finiteenergycover_kernel, shared_source_and_budget_refusal)
{
   {
      Fixture fixture(1);
      SCIP_EXPR* variable = NULL;
      SCIP_EXPR* expression = NULL;
      okay(SCIPcreateExprVar(fixture.scip, &variable, fixture.variables[0], NULL, NULL));
      okay(SCIPcreateExprSum(fixture.scip, &expression, 1, &variable, NULL, 1.0, NULL, NULL));
      for( int i = 0; i < 20; ++i )
      {
         SCIP_EXPR* children[2] = {expression, expression};
         SCIP_EXPR* next = NULL;
         okay(SCIPcreateExprSum(fixture.scip, &next, 2, children, NULL, 0.0, NULL, NULL));
         okay(SCIPreleaseExpr(fixture.scip, &expression));
         expression = next;
      }
      std::map<SCIP_VAR*, int> indices = {{fixture.variables[0], 0}};
      Reader reader(fixture.scip, indices, fixture.model->budget);
      Polynomial result = reader.read(expression);
      cr_assert(coefficient(result, Term(-1, -1)) == Fraction(Int(1) << 20));
      cr_assert(coefficient(result, Term(-1, 0)) == Fraction(Int(1) << 20));
      okay(SCIPreleaseExpr(fixture.scip, &expression));
      okay(SCIPreleaseExpr(fixture.scip, &variable));
   }
   {
      Fixture fixture(1);
      SCIP_EXPR* number = NULL;
      SCIP_EXPR* expression = NULL;
      okay(SCIPcreateExprValue(fixture.scip, &number, 1.0, NULL, NULL));
      std::vector<SCIP_EXPR*> children(60000, number);
      okay(SCIPcreateExprSum(fixture.scip, &expression, int(children.size()), children.data(), NULL, 0.0, NULL, NULL));
      std::map<SCIP_VAR*, int> indices = {{fixture.variables[0], 0}};
      Reader reader(fixture.scip, indices, fixture.model->budget);
      cr_assert(declined([&] { (void)reader.read(expression); }));
      cr_assert_geq(fixture.model->budget.remaining, 0);
      okay(SCIPreleaseExpr(fixture.scip, &expression));
      okay(SCIPreleaseExpr(fixture.scip, &number));
   }
   {
      Fixture fixture(1);
      SCIP_EXPR* expression = NULL;
      okay(SCIPcreateExprValue(fixture.scip, &expression, 2.0, NULL, NULL));
      for( int i = 0; i < 40; ++i )
      {
         SCIP_EXPR* next = NULL;
         okay(SCIPcreateExprPow(fixture.scip, &next, expression, 2.0, NULL, NULL));
         okay(SCIPreleaseExpr(fixture.scip, &expression));
         expression = next;
      }
      std::map<SCIP_VAR*, int> indices = {{fixture.variables[0], 0}};
      Reader reader(fixture.scip, indices, fixture.model->budget);
      cr_assert(declined([&] { (void)reader.read(expression); }));
      okay(SCIPreleaseExpr(fixture.scip, &expression));
   }
}

Test(finiteenergycover_kernel, singleton_and_nonunique_fibers)
{
   Fixture fixture(10);
   Model& model = *fixture.model;
   Polynomial resource;
   for( int i = 0; i < 10; ++i )
   {
      insert(resource, Term(i, i), Fraction(1));
      insert(resource, Term(-1, i), -Fraction::real(0.987420882906575));
      insert(model.objective, Term(-1, i), Fraction(-1));
   }
   fixture.row(resource, Fraction(), false);
   Answer answer = singleton(model, resources(model));
   cr_assert(answer.complete && answer.haspoint);
   cr_assert(answer.value.zero());
   for( Fraction x : answer.point ) cr_assert(x.zero());

   model.rows[0].upper = Fraction(1, 256);
   answer = singleton(model, resources(model));
   cr_assert(answer.complete && answer.haspoint && answer.value.zero());
   model.rows[0].upper = Fraction();

   model.rows[0].polynomial[Term(-1, 0)] = Fraction(-1);
   answer = singleton(model, resources(model));
   cr_assert_not(answer.complete);
}

Test(finiteenergycover_kernel, source_depth_limit)
{
   Fixture fixture(1);
   SCIP_EXPR* expression = NULL;
   okay(SCIPcreateExprVar(fixture.scip, &expression, fixture.variables[0], NULL, NULL));
   for( int i = 0; i < 65; ++i )
   {
      SCIP_EXPR* next = NULL;
      okay(SCIPcreateExprSum(fixture.scip, &next, 1, &expression, NULL, 0.0, NULL, NULL));
      okay(SCIPreleaseExpr(fixture.scip, &expression));
      expression = next;
   }
   std::map<SCIP_VAR*, int> indices = {{fixture.variables[0], 0}};
   Reader reader(fixture.scip, indices, fixture.model->budget);
   cr_assert(declined([&] { (void)reader.read(expression); }));
   okay(SCIPreleaseExpr(fixture.scip, &expression));
}

Test(finiteenergycover_kernel, singleton_checks_side_rows)
{
   Fixture fixture(2);
   Polynomial resource;
   for( int i = 0; i < 2; ++i )
   {
      insert(resource, Term(i, i), Fraction(1));
      insert(resource, Term(-1, i), Fraction(-1, 2));
   }
   fixture.row(resource, Fraction(), false);
   Polynomial side;
   insert(side, Term(-1, 0), Fraction(-1));
   fixture.row(side, Fraction(-1), false);
   Answer answer = singleton(*fixture.model, resources(*fixture.model));
   cr_assert(answer.complete && !answer.haspoint);
}

Test(finiteenergycover_kernel, implicit_grid_twelve)
{
   Fixture fixture(144);
   grid(fixture, 12, 5);
   Answer answer = rectangle(fixture);
   cr_assert(answer.complete && answer.haspoint);
   cr_assert_str_eq(answer.route, "implicit-rectangles");
   cr_assert(answer.value == Fraction(-529));
   cr_assert(fixture.model->feasible(answer.point));
}

Test(finiteenergycover_kernel, strict_energy_boundaries)
{
   {
      Fixture fixture(4);
      grid(fixture, 2, 15);
      Answer answer = rectangle(fixture);
      cr_assert(answer.complete && answer.haspoint && answer.value == Fraction(-9));
   }
   {
      Fixture fixture(4);
      grid(fixture, 2, 16);
      cr_assert_not(rectangle(fixture).complete);
   }
   {
      Fixture fixture(9);
      grid(fixture, 3, 6);
      cr_assert_not(rectangle(fixture).complete);
   }
}

Test(finiteenergycover_kernel, quadratic_objective_sparse_delta)
{
   Fixture fixture(36);
   grid(fixture, 6, 5);
   Model& model = *fixture.model;
   insert(model.objective, Term(0, 35), Fraction(-1000));
   Fraction best;
   for( int a = 0; a < 6; ++a )
      for( int b = a + 1; b < 6; ++b )
         for( int c = 0; c < 6; ++c )
            for( int d = c + 1; d < 6; ++d )
               for( int sign : {-1, 1} )
               {
                  std::vector<Fraction> point(36);
                  point[a * 6 + c] = Fraction(sign);
                  point[b * 6 + c] = Fraction(-sign);
                  point[a * 6 + d] = Fraction(-sign);
                  point[b * 6 + d] = Fraction(sign);
                  Fraction value = evaluate(model.objective, point, model.budget);
                  if( value < best ) best = value;
               }
   /* Brute-force oracle work is separate from the producer's allowance. */
   model.budget.remaining = 200000;
   Answer answer = rectangle(fixture);
   cr_assert(answer.complete && answer.haspoint && answer.value == best);
   cr_assert_str_eq(answer.route, "quadratic-rectangles");
}

Test(finiteenergycover_kernel, invalid_implicit_minimum_requires_complete_scan)
{
   {
      Fixture fixture(9);
      grid(fixture, 3, 5);
      okay(SCIPchgVarLb(fixture.scip, fixture.variables[8], 0.0));
      okay(SCIPchgVarUb(fixture.scip, fixture.variables[8], 0.0));
      Answer answer = rectangle(fixture);
      cr_assert(answer.complete && answer.haspoint && answer.value == Fraction(-15));
   }
   {
      Fixture fixture(144);
      grid(fixture, 12, 5);
      okay(SCIPchgVarLb(fixture.scip, fixture.variables[143], 0.0));
      okay(SCIPchgVarUb(fixture.scip, fixture.variables[143], 0.0));
      cr_assert(declined([&] { (void)rectangle(fixture); }));
   }
}

Test(finiteenergycover_kernel, signed_triangle_and_weighted_parallel_edges)
{
   {
      Fixture fixture(3, true);
      for( int i = 0; i < 3; ++i )
      {
         Polynomial row;
         insert(row, Term(-1, i), Fraction(1));
         insert(row, Term(-1, (i + 1) % 3), Fraction(-1));
         fixture.row(row, Fraction(), true);
         insert(fixture.model->objective, Term(-1, i), Fraction(-1));
      }
      Graph graph;
      cr_assert(network(*fixture.model, graph));
      Answer answer = binaryChords(*fixture.model, graph);
      cr_assert(answer.complete && answer.haspoint && answer.value == Fraction(-3));
   }
   {
      Fixture fixture(2, true);
      Polynomial row;
      insert(row, Term(-1, 0), Fraction(1));
      insert(row, Term(-1, 1), Fraction(2));
      fixture.row(row, Fraction(2), true);
      fixture.row(scaled(row, Fraction(-3), fixture.model->budget), Fraction(-6), true);
      insert(fixture.model->objective, Term(-1, 0), Fraction(-1));
      insert(fixture.model->objective, Term(-1, 1), Fraction(-4));
      Graph graph;
      cr_assert(network(*fixture.model, graph));
      Answer answer = binaryChords(*fixture.model, graph);
      cr_assert(answer.complete && answer.haspoint && answer.value == Fraction(-4));
      cr_assert(answer.point[0].zero() && answer.point[1] == Fraction(1));
   }
}

Test(finiteenergycover_kernel, disconnected_chords_keep_cross_objective)
{
   Fixture fixture(4, true);
   for( int i : {0, 2} )
   {
      Polynomial row;
      insert(row, Term(-1, i), Fraction(1));
      insert(row, Term(-1, i + 1), Fraction(-1));
      fixture.row(row, Fraction(), true);
      fixture.row(scaled(row, Fraction(-1), fixture.model->budget), Fraction(), true);
      insert(fixture.model->objective, Term(-1, i), Fraction(1));
   }
   insert(fixture.model->objective, Term(0, 2), Fraction(-3));
   Graph graph;
   cr_assert(network(*fixture.model, graph));
   Answer answer = binaryChords(*fixture.model, graph);
   cr_assert(answer.complete && answer.haspoint && answer.value == Fraction(-1));
}

Test(finiteenergycover_kernel, inconsistent_row_scaling_and_high_rank_refuse)
{
   {
      Fixture fixture(3, true);
      for( int i = 0; i < 3; ++i )
      {
         Polynomial row;
         insert(row, Term(-1, i), Fraction(1));
         insert(row, Term(-1, (i + 1) % 3), Fraction(1));
         fixture.row(row, Fraction(), true);
      }
      Graph graph;
      cr_assert(network(*fixture.model, graph));
      cr_assert_not(binaryChords(*fixture.model, graph).complete);
   }
   {
      Fixture fixture(10, true);
      Polynomial row;
      for( int i = 0; i < 10; ++i ) insert(row, Term(-1, i), Fraction(1));
      fixture.row(row, Fraction(5), true);
      fixture.row(scaled(row, Fraction(-1), fixture.model->budget), Fraction(-5), true);
      Graph graph;
      cr_assert(network(*fixture.model, graph));
      cr_assert_not(binaryChords(*fixture.model, graph).complete);
   }
}
