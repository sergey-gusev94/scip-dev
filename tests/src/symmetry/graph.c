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

/**@file   graph.c
 * @brief  numeric labels of symmetry detection graphs preserve exact model data
 */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/symmetry_graph.h"
#include "include/scip_test.h"

static SCIP* scip;

static void setup(void)
{
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "numeric_symgraph") );
}

static void teardown(void)
{
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

TestSuite(symgraph, .init = setup, .fini = teardown);

static void addVar(SCIP_VAR** var, int idx, SCIP_Real lb, SCIP_Real ub, SCIP_Real obj)
{
   char name[32];

   (void) SCIPsnprintf(name, sizeof(name), "x%d", idx);
   SCIP_CALL( SCIPcreateVarBasic(scip, var, name, lb, ub, obj, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, *var) );
}

static void releaseVars(SCIP_VAR** vars, int nvars)
{
   int i;

   for( i = nvars - 1; i >= 0; --i )
   {
      SCIP_CALL( SCIPreleaseVar(scip, &vars[i]) );
   }
}

Test(symgraph, value_labels)
{
   SCIP_VAR* var;
   SYM_GRAPH* graph;
   SCIP_Real values[] = {1e-13, 2e-13, 1e-13, 0.0, -0.0};
   int nodes[5];
   int i;

   addVar(&var, 0, 0.0, 1.0, 0.0);
   SCIP_CALL( SCIPcreateSymgraph(scip, SYM_SYMTYPE_PERM, &graph, &var, 1, 0, 5, 0, 0) );
   for( i = 0; i < 5; ++i )
   {
      SCIP_CALL( SCIPaddSymgraphValnode(scip, graph, values[i], &nodes[i]) );
   }
   SCIP_CALL( SCIPcomputeSymgraphColors(scip, graph, 0) );
   cr_expect_neq(SCIPgetSymgraphNodeColor(graph, nodes[0]), SCIPgetSymgraphNodeColor(graph, nodes[1]));
   cr_expect_neq(SCIPgetSymgraphNodeColor(graph, nodes[0]), SCIPgetSymgraphNodeColor(graph, nodes[3]));
   cr_expect_eq(SCIPgetSymgraphNodeColor(graph, nodes[0]), SCIPgetSymgraphNodeColor(graph, nodes[2]));
   cr_expect_eq(SCIPgetSymgraphNodeColor(graph, nodes[3]), SCIPgetSymgraphNodeColor(graph, nodes[4]));
   SCIP_CALL( SCIPfreeSymgraph(scip, &graph) );
   SCIP_CALL( SCIPreleaseVar(scip, &var) );
}

Test(symgraph, edge_labels)
{
   SCIP_VAR* vars[4];
   SCIP_Real values[] = {1e-13, 2e-13, 1e-13, 1.0};
   int n;
   int i;

   for( i = 0; i < 4; ++i )
      addVar(&vars[i], i, 0.0, 1.0, 0.0);
   /* Three tiny weights exercise the uniform-edge shortcut; adding a large one exercises grouping. */
   for( n = 3; n <= 4; ++n )
   {
      SYM_GRAPH* graph;
      int root;

      SCIP_CALL( SCIPcreateSymgraph(scip, SYM_SYMTYPE_PERM, &graph, vars, 4, 1, 0, 0, n) );
      SCIP_CALL( SCIPaddSymgraphOpnode(scip, graph, SYM_CONSOPTYPE_SUM, &root) );
      for( i = 0; i < n; ++i )
      {
         SCIP_CALL( SCIPaddSymgraphEdge(scip, graph, root, SCIPgetSymgraphVarnodeidx(scip, graph, vars[i]), TRUE, values[i]) );
      }
      SCIP_CALL( SCIPcomputeSymgraphColors(scip, graph, 0) );
      cr_expect_not(SCIPhasGraphUniqueEdgetype(graph));
      for( i = 0; i < n; ++i )
         cr_expect(SCIPisSymgraphEdgeColored(graph, i));
      if( SCIPisSymgraphEdgeColored(graph, 0) && SCIPisSymgraphEdgeColored(graph, 1)
         && SCIPisSymgraphEdgeColored(graph, 2) )
      {
         cr_expect_neq(SCIPgetSymgraphEdgeColor(graph, 0), SCIPgetSymgraphEdgeColor(graph, 1));
         cr_expect_eq(SCIPgetSymgraphEdgeColor(graph, 0), SCIPgetSymgraphEdgeColor(graph, 2));
      }
      SCIP_CALL( SCIPfreeSymgraph(scip, &graph) );
   }
   releaseVars(vars, 4);
}

Test(symgraph, variable_labels)
{
   SCIP_VAR* vars[9];
   SYM_GRAPH* graph;
   int i;

   for( i = 0; i < 9; ++i )
      addVar(&vars[i], i, i == 4 ? 1.0 + 5e-10 : 1.0, i == 7 ? 2.0 + 5e-10 : 2.0,
         i < 3 ? (i == 1 ? 2e-13 : 1e-13) : 0.0);
   /* Variable creation canonicalizes bounds close to zero, so use distinct nonzero bounds. */
   cr_expect_neq(SCIPvarGetLbGlobal(vars[3]), SCIPvarGetLbGlobal(vars[4]));
   cr_expect_neq(SCIPvarGetUbGlobal(vars[6]), SCIPvarGetUbGlobal(vars[7]));
   SCIP_CALL( SCIPcreateSymgraph(scip, SYM_SYMTYPE_PERM, &graph, vars, 9, 0, 0, 0, 0) );
   SCIP_CALL( SCIPcomputeSymgraphColors(scip, graph, 0) );
   for( i = 0; i < 9; i += 3 )
   {
      cr_expect_neq(SCIPgetSymgraphVarnodeColor(graph, i), SCIPgetSymgraphVarnodeColor(graph, i + 1));
      cr_expect_eq(SCIPgetSymgraphVarnodeColor(graph, i), SCIPgetSymgraphVarnodeColor(graph, i + 2));
   }
   SCIP_CALL( SCIPfreeSymgraph(scip, &graph) );
   releaseVars(vars, 9);
}

Test(symgraph, signed_variable_labels)
{
   SCIP_VAR* vars[6];
   SYM_GRAPH* graph;
   int i;

   for( i = 0; i < 6; ++i )
      addVar(&vars[i], i, i == 4 ? -1.0 - 5e-10 : -1.0, i == 4 ? 1.0 + 5e-10 : 1.0,
         i < 3 ? (i == 1 ? 2e-13 : 1e-13) : 0.0);
   SCIP_CALL( SCIPcreateSymgraph(scip, SYM_SYMTYPE_SIGNPERM, &graph, vars, 6, 0, 0, 0, 0) );
   SCIP_CALL( SCIPcomputeSymgraphColors(scip, graph, 0) );
   cr_expect_neq(SCIPgetSymgraphVarnodeColor(graph, 0), SCIPgetSymgraphVarnodeColor(graph, 1));
   cr_expect_neq(SCIPgetSymgraphVarnodeColor(graph, 0), SCIPgetSymgraphVarnodeColor(graph, 6));
   cr_expect_eq(SCIPgetSymgraphVarnodeColor(graph, 0), SCIPgetSymgraphVarnodeColor(graph, 2));
   cr_expect_neq(SCIPgetSymgraphVarnodeColor(graph, 3), SCIPgetSymgraphVarnodeColor(graph, 4));
   cr_expect_eq(SCIPgetSymgraphVarnodeColor(graph, 3), SCIPgetSymgraphVarnodeColor(graph, 5));
   cr_expect_eq(SCIPgetSymgraphVarnodeColor(graph, 3), SCIPgetSymgraphVarnodeColor(graph, 9));
   SCIP_CALL( SCIPfreeSymgraph(scip, &graph) );
   releaseVars(vars, 6);
}

Test(symgraph, constraint_sides)
{
   SCIP_VAR* var;
   SCIP_CONS* conss[6];
   SYM_GRAPH* graph;
   int nodes[6];
   int i;

   addVar(&var, 0, 0.0, 1.0, 0.0);
   SCIP_CALL( SCIPcreateSymgraph(scip, SYM_SYMTYPE_PERM, &graph, &var, 1, 0, 0, 6, 0) );
   for( i = 0; i < 6; ++i )
   {
      SCIP_Real lhs = i == 1 ? 5e-10 : 0.0;
      SCIP_Real rhs = i == 4 ? 1.0 + 5e-10 : 1.0;
      char name[32];

      (void) SCIPsnprintf(name, sizeof(name), "c%d", i);
      SCIP_CALL( SCIPcreateConsBasicLinear(scip, &conss[i], name, 0, NULL, NULL, lhs, rhs) );
      SCIP_CALL( SCIPaddSymgraphConsnode(scip, graph, conss[i], lhs, rhs, &nodes[i]) );
   }
   SCIP_CALL( SCIPcomputeSymgraphColors(scip, graph, 0) );
   for( i = 0; i < 6; i += 3 )
   {
      cr_expect_neq(SCIPgetSymgraphNodeColor(graph, nodes[i]), SCIPgetSymgraphNodeColor(graph, nodes[i + 1]));
      cr_expect_eq(SCIPgetSymgraphNodeColor(graph, nodes[i]), SCIPgetSymgraphNodeColor(graph, nodes[i + 2]));
   }
   SCIP_CALL( SCIPfreeSymgraph(scip, &graph) );
   for( i = 5; i >= 0; --i )
   {
      SCIP_CALL( SCIPreleaseCons(scip, &conss[i]) );
   }
   SCIP_CALL( SCIPreleaseVar(scip, &var) );
}

Test(symgraph, aggregation_constants)
{
   SCIP_VAR* var;
   SCIP_Real coef = 1.0;
   SYM_GRAPH* graph;
   int roots[2];

   addVar(&var, 0, 0.0, 1.0, 0.0);
   SCIP_CALL( SCIPcreateSymgraph(scip, SYM_SYMTYPE_PERM, &graph, &var, 1, 2, 1, 0, 3) );
   SCIP_CALL( SCIPaddSymgraphOpnode(scip, graph, SYM_CONSOPTYPE_SUM, &roots[0]) );
   SCIP_CALL( SCIPaddSymgraphOpnode(scip, graph, SYM_CONSOPTYPE_SUM, &roots[1]) );
   SCIP_CALL( SCIPaddSymgraphVarAggregation(scip, graph, roots[0], &var, &coef, 1, 0.0) );
   SCIP_CALL( SCIPaddSymgraphVarAggregation(scip, graph, roots[1], &var, &coef, 1, 1e-13) );
   cr_expect_eq(SCIPgetSymgraphNNodes(graph), 3);
   cr_expect_eq(SCIPgetSymgraphNEdges(graph), 3);
   if( SCIPgetSymgraphNNodes(graph) == 3 )
      cr_expect_eq(SCIPgetSymgraphNodeType(graph, 2), SYM_NODETYPE_VAL);
   SCIP_CALL( SCIPcomputeSymgraphColors(scip, graph, 0) );
   SCIP_CALL( SCIPfreeSymgraph(scip, &graph) );
   SCIP_CALL( SCIPreleaseVar(scip, &var) );
}
