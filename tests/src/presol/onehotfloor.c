/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */

/**@file   onehotfloor.c
 * @brief  floor value, validity and refusals of the one-hot transport floor presolver
 *
 * Each model has groups of r binaries with sum 1, objective min z subject to F(x) - z <= 0,
 * F(x) = sum over edges gh of (m + w |l_g - l_h|) in label terms, and optional capacity rows
 * per label. A permutation maps each group's row positions to labels, so recognition has to
 * find the label orders itself. Brute force over all labelings gives the true optimum.
 */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"

#include "include/scip_test.h"

#define MAXG 6
#define MAXR 4
#define MAXE 15

typedef struct
{
   int ngroups;
   int nlabels;
   int nedges;
   int eg[MAXE];
   int eh[MAXE];
   SCIP_Real em[MAXE];
   SCIP_Real ew[MAXE];
   int perm[MAXG][MAXR];        /* label of row position k of group g */
   SCIP_Bool capacity;          /* one capacity family over all groups */
   SCIP_Real weight[MAXG];
   SCIP_Real cap;
   SCIP_Bool edgerev[MAXE];     /* the edge's block pairs label l of the first group with r - 1 - l of the second */
   int perturbg;                /* add 1 to one objective coefficient of this edge, or -1 */
   SCIP_Bool integerdomain;     /* make one variable integer in [0, 2] */
} MODEL;

static SCIP* scip;
static SCIP_VAR* objvar;  /* owned by the problem */

static
void setup(void)
{
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/onehotfloor/enabled", TRUE) );
}

static
void teardown(void)
{
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0, "memory leak");
}

TestSuite(onehotfloor, .init = setup, .fini = teardown);

/** a path 0-1-...-(n-1) plus chords, labels permuted per group, capacity 2 groups per label */
static
MODEL baseModel(int ngroups, int nlabels)
{
   MODEL model;
   int g;
   int k;

   BMSclearMemory(&model);
   model.ngroups = ngroups;
   model.nlabels = nlabels;
   for( g = 0; g + 1 < ngroups; ++g )
   {
      model.eg[model.nedges] = g;
      model.eh[model.nedges] = g + 1;
      model.em[model.nedges] = g % 3;     /* includes m = 0, whose diagonal entries are absent */
      model.ew[model.nedges] = 2 + g;
      ++model.nedges;
   }
   for( g = 0; g < ngroups; ++g )
      for( k = 0; k < nlabels; ++k )
         model.perm[g][k] = (g % 2 == 0) ? (k + g) % nlabels : nlabels - 1 - (k + g) % nlabels;
   model.capacity = TRUE;
   for( g = 0; g < ngroups; ++g )
      model.weight[g] = 1.0;
   model.cap = 2.0;
   model.perturbg = -1;
   return model;
}

static
void build(
   const MODEL*          model
   )
{
   SCIP_VAR* x[MAXG][MAXR];
   SCIP_VAR* q1[MAXE * MAXR * MAXR];
   SCIP_VAR* q2[MAXE * MAXR * MAXR];
   SCIP_Real qc[MAXE * MAXR * MAXR];
   SCIP_Real minusone = -1.0;
   SCIP_CONS* cons;
   char name[SCIP_MAXSTRLEN];
   int nq = 0;
   int g;
   int k;
   int l;
   int e;

   SCIP_CALL( SCIPcreateProbBasic(scip, "onehot") );
   for( g = 0; g < model->ngroups; ++g )
      for( k = 0; k < model->nlabels; ++k )
      {
         SCIP_Bool integer = model->integerdomain && g == 0 && k == 0;

         (void)SCIPsnprintf(name, SCIP_MAXSTRLEN, "x_%d_%d", g, k);
         SCIP_CALL( SCIPcreateVarBasic(scip, &x[g][k], name, 0.0, integer ? 2.0 : 1.0, 0.0,
               integer ? SCIP_VARTYPE_INTEGER : SCIP_VARTYPE_BINARY) );
         SCIP_CALL( SCIPaddVar(scip, x[g][k]) );
      }
   SCIP_CALL( SCIPcreateVarBasic(scip, &objvar, "z", -SCIPinfinity(scip), SCIPinfinity(scip), 1.0,
         SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, objvar) );

   for( g = 0; g < model->ngroups; ++g )
   {
      SCIP_Real ones[MAXR] = { 1.0, 1.0, 1.0, 1.0 };

      (void)SCIPsnprintf(name, SCIP_MAXSTRLEN, "group_%d", g);
      SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, name, model->nlabels, x[g], ones, 1.0, 1.0) );
      SCIP_CALL( SCIPaddCons(scip, cons) );
      SCIP_CALL( SCIPreleaseCons(scip, &cons) );
   }

   if( model->capacity )
   {
      for( l = 0; l < model->nlabels; ++l )
      {
         SCIP_VAR* vars[MAXG];
         SCIP_Real vals[MAXG];

         for( g = 0; g < model->ngroups; ++g )
            for( k = 0; k < model->nlabels; ++k )
               if( model->perm[g][k] == l )
               {
                  vars[g] = x[g][k];
                  vals[g] = model->weight[g];
               }
         (void)SCIPsnprintf(name, SCIP_MAXSTRLEN, "capacity_%d", l);
         SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, name, model->ngroups, vars, vals,
               -SCIPinfinity(scip), model->cap) );
         SCIP_CALL( SCIPaddCons(scip, cons) );
         SCIP_CALL( SCIPreleaseCons(scip, &cons) );
      }
   }

   for( e = 0; e < model->nedges; ++e )
   {
      int g1 = model->eg[e];
      int h1 = model->eh[e];

      for( k = 0; k < model->nlabels; ++k )
         for( l = 0; l < model->nlabels; ++l )
         {
            int lh = model->edgerev[e] ? model->nlabels - 1 - model->perm[h1][l] : model->perm[h1][l];
            int d = abs(model->perm[g1][k] - lh);

            q1[nq] = x[g1][k];
            q2[nq] = x[h1][l];
            qc[nq] = model->em[e] + model->ew[e] * d + ((e == model->perturbg && k == 0 && l == 0) ? 1.0 : 0.0);
            ++nq;
         }
   }
   SCIP_CALL( SCIPcreateConsBasicQuadraticNonlinear(scip, &cons, "objcons", 1, &objvar, &minusone, nq, q1, q2,
         qc, -SCIPinfinity(scip), 0.0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );

   for( g = 0; g < model->ngroups; ++g )
      for( k = 0; k < model->nlabels; ++k )
         SCIP_CALL( SCIPreleaseVar(scip, &x[g][k]) );
   {
      SCIP_VAR* var = objvar;

      SCIP_CALL( SCIPreleaseVar(scip, &var) );
   }
}

/** the true optimum by enumeration of all labelings, or SCIPinfinity if none is feasible */
static
SCIP_Real bruteForce(
   const MODEL*          model
   )
{
   SCIP_Real best = SCIPinfinity(scip);
   int labels[MAXG];
   int total = 1;
   int code;
   int g;

   for( g = 0; g < model->ngroups; ++g )
      total *= model->nlabels;
   for( code = 0; code < total; ++code )
   {
      SCIP_Real load[MAXR] = { 0.0, 0.0, 0.0, 0.0 };
      SCIP_Real value = 0.0;
      SCIP_Bool feasible = TRUE;
      int rest = code;
      int e;

      for( g = 0; g < model->ngroups; ++g )
      {
         labels[g] = rest % model->nlabels;
         rest /= model->nlabels;
         load[labels[g]] += model->weight[g];
      }
      for( g = 0; g < model->nlabels && model->capacity; ++g )
         feasible = feasible && load[g] <= model->cap;
      if( !feasible )
         continue;
      for( e = 0; e < model->nedges; ++e )
         value += model->em[e] + model->ew[e] * abs(labels[model->eg[e]] - labels[model->eh[e]]);
      best = MIN(best, value);
   }
   return best;
}

static
int changedBounds(void)
{
   return SCIPpresolGetNChgBds(SCIPfindPresol(scip, "onehotfloor"));
}

/** the objective variable's global lower bound after presolving */
static
SCIP_Real presolvedBound(void)
{
   SCIP_VAR* var;

   SCIP_CALL( SCIPpresolve(scip) );
   SCIP_CALL( SCIPgetTransformedVar(scip, objvar, &var) );
   cr_assert(var != NULL && SCIPvarIsActive(var));
   return SCIPvarGetLbGlobal(var);
}

static
void assertRefused(
   const MODEL*          model
   )
{
   build(model);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNCalls(SCIPfindPresol(scip, "onehotfloor")), 1);
   cr_assert_eq(changedBounds(), 0);
}

Test(onehotfloor, exact_floor_and_optimum)
{
   /* path 0-1-2-3 with m = 0, 1, 2 and w = 2, 3, 4: L = 3; two per label forces two labels,
    * so the floor is L + lambda * 1 with lambda = 2 */
   MODEL model = baseModel(4, 3);
   SCIP_Real bound;

   build(&model);
   bound = presolvedBound();
   cr_assert_eq(changedBounds(), 1);
   cr_assert_eq(bound, 5.0, "bound %g", bound);
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert(SCIPisFeasEQ(scip, SCIPgetPrimalbound(scip), bruteForce(&model)));
   cr_assert(bound <= bruteForce(&model));
}

Test(onehotfloor, valid_on_varied_models)
{
   /* chords, other weights and capacities; the floor never exceeds the true optimum */
   int variant;

   for( variant = 0; variant < 6; ++variant )
   {
      MODEL model = baseModel(4 + variant % 3, 3 + variant % 2);
      SCIP_Real bound;
      SCIP_Real optimum;
      int g;

      model.eg[model.nedges] = 0;
      model.eh[model.nedges] = model.ngroups - 1;
      model.em[model.nedges] = 1 + variant;
      model.ew[model.nedges] = 1 + variant;
      ++model.nedges;
      for( g = 0; g < model.ngroups; ++g )
         model.weight[g] = 1 + (g + variant) % 3;
      model.cap = 2 + variant % 3 + model.ngroups / 2;
      optimum = bruteForce(&model);

      SCIP_CALL( SCIPfreeProb(scip) );
      build(&model);
      bound = presolvedBound();
      cr_assert(changedBounds() == 1 || optimum == SCIPinfinity(scip), "variant %d", variant);
      cr_assert(bound <= optimum, "variant %d: bound %g above optimum %g", variant, bound, optimum);
      SCIP_CALL( SCIPsolve(scip) );
      if( optimum < SCIPinfinity(scip) )
         cr_assert(SCIPisFeasEQ(scip, SCIPgetPrimalbound(scip), optimum), "variant %d", variant);
      else
         cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_INFEASIBLE);
   }
}

Test(onehotfloor, disabled_does_not_run)
{
   MODEL model = baseModel(4, 3);

   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/onehotfloor/enabled", FALSE) );
   build(&model);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNCalls(SCIPfindPresol(scip, "onehotfloor")), 0);
   cr_assert_eq(changedBounds(), 0);
}

Test(onehotfloor, refuses_block_that_is_not_a_line_metric)
{
   MODEL model = baseModel(4, 3);

   model.perturbg = 1;
   assertRefused(&model);
}

Test(onehotfloor, refuses_inconsistent_orders)
{
   /* a triangle: each block is a line metric, but the chord's orientation contradicts the path's */
   MODEL model = baseModel(3, 3);

   model.eg[model.nedges] = 0;
   model.eh[model.nedges] = 2;
   model.em[model.nedges] = 1;
   model.ew[model.nedges] = 1;
   model.edgerev[model.nedges] = TRUE;
   ++model.nedges;
   assertRefused(&model);
}

Test(onehotfloor, refuses_disconnected_groups)
{
   MODEL model = baseModel(4, 3);

   /* drop the middle edge 1-2 */
   model.eg[1] = model.eg[2];
   model.eh[1] = model.eh[2];
   model.nedges = 2;
   assertRefused(&model);
}

Test(onehotfloor, refuses_capacity_without_enough_labels)
{
   MODEL model = baseModel(4, 3);

   model.cap = 1.0; /* four unit groups need four of three labels */
   assertRefused(&model);
}

Test(onehotfloor, refuses_span_within_tolerance)
{
   /* W = 2 C + 1 with C = 10^9: three labels exactly, but two within SCIP's tolerance */
   MODEL model = baseModel(4, 3);

   model.cap = 1e9;
   model.weight[0] = 1e9;
   model.weight[1] = 5e8;
   model.weight[2] = 5e8;
   model.weight[3] = 1.0;
   assertRefused(&model);
}

Test(onehotfloor, refuses_nonbinary_variable)
{
   MODEL model = baseModel(4, 3);

   model.integerdomain = TRUE;
   assertRefused(&model);
}
