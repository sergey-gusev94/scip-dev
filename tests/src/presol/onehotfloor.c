/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */

/**@file   onehotfloor.c
 * @brief  floor value, validity and refusals of the one-hot transport floor presolver
 *
 * Each model has groups of r binaries with sum 1, objective min z subject to F(x) - z <= 0,
 * F(x) = sum over edges gh of (m + w |l_g - l_h|) in label terms, and optional capacity rows
 * per label. A permutation maps each group's row positions to labels, so recognition has to
 * find the label orders itself. Brute force over all labelings gives the true optimum. The
 * presolver's message lines are captured to check the floor and each refusal's reason.
 */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"

#include <stdlib.h>
#include <string.h>

#include "include/scip_test.h"

#define MAXG 6
#define MAXR 4
#define MAXE 15
#define MAXCHILDREN (MAXE * (MAXR * MAXR + 4) + 1)

typedef struct
{
   int ngroups;
   int nlabels;
   int nedges;
   int eg[MAXE];
   int eh[MAXE];
   SCIP_Real em[MAXE];
   SCIP_Real ew[MAXE];
   SCIP_Bool edgerev[MAXE];     /* the edge's block pairs label l of the first group with r - 1 - l of the second */
   int perm[MAXG][MAXR];        /* label of row position k of group g */
   SCIP_Bool capacity;          /* one capacity family over all groups */
   SCIP_Bool geqrows;           /* write the capacity rows as -sum p x >= -C */
   SCIP_Bool looserows;         /* add a second, looser capacity row per label */
   SCIP_Real weight[MAXG];
   SCIP_Real cap;
   SCIP_Bool nested;            /* build the objective as a nested expression tree instead of a flat quadratic */
   int perturbg;                /* add 1 to one objective coefficient of this edge, or -1 */
   SCIP_Bool integerdomain;     /* make one variable integer in [0, 2] */
} MODEL;

static SCIP* scip;
static SCIP_VAR* objvar;  /* owned by the problem */
static SCIP_VAR* x[MAXG][MAXR];
static char messages[1 << 14];

static
SCIP_DECL_MESSAGEINFO(captureMessage)
{
   if( strstr(msg, "onehotfloor") != NULL && strlen(messages) + strlen(msg) < sizeof(messages) )
      strcat(messages, msg);
}

static
void setup(void)
{
   SCIP_MESSAGEHDLR* hdlr;

   messages[0] = '\0';
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPmessagehdlrCreate(&hdlr, FALSE, NULL, FALSE, NULL, NULL, captureMessage, NULL, NULL) );
   SCIP_CALL( SCIPsetMessagehdlr(scip, hdlr) );
   SCIP_CALL( SCIPmessagehdlrRelease(&hdlr) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 5) );
   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/onehotfloor/enabled", TRUE) );
}

static
void teardown(void)
{
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0, "memory leak");
}

TestSuite(onehotfloor, .init = setup, .fini = teardown);

/** a path 0-1-...-(n-1), labels permuted per group, capacity 2 unit groups per label */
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

/** the label-term coefficient of position k of the first group and l of the second on edge e */
static
SCIP_Real pairCoef(
   const MODEL*          model,
   int                   e,
   int                   k,
   int                   l
   )
{
   int h = model->eh[e];
   int lh = model->edgerev[e] ? model->nlabels - 1 - model->perm[h][l] : model->perm[h][l];

   return model->em[e] + model->ew[e] * abs(model->perm[model->eg[e]][k] - lh)
      + ((e == model->perturbg && k == 0 && l == 0) ? 1.0 : 0.0);
}

static
void addLinear(
   const char*           name,
   int                   nvars,
   SCIP_VAR**            vars,
   SCIP_Real*            vals,
   SCIP_Real             lhs,
   SCIP_Real             rhs
   )
{
   SCIP_CONS* cons;

   SCIP_CALL( SCIPcreateConsBasicLinear(scip, &cons, name, nvars, vars, vals, lhs, rhs) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
}

static
SCIP_EXPR* varExpr(
   SCIP_VAR*             var
   )
{
   SCIP_EXPR* expr;

   SCIP_CALL( SCIPcreateExprVar(scip, &expr, var, NULL, NULL) );
   return expr;
}

/** a product of the given children with a coefficient; releases the children */
static
SCIP_EXPR* productExpr(
   SCIP_Real             coef,
   int                   nchildren,
   SCIP_EXPR**           children
   )
{
   SCIP_EXPR* expr;
   int i;

   SCIP_CALL( SCIPcreateExprProduct(scip, &expr, nchildren, children, coef, NULL, NULL) );
   for( i = 0; i < nchildren; ++i )
      SCIP_CALL( SCIPreleaseExpr(scip, &children[i]) );
   return expr;
}

/** the objective as SCIP's .nl reader and other writers build it: m (sum_k x_gk)(sum_l x_hl) per edge,
 *  distance terms (c x) y with explicit coefficients, and terms that cancel, one with a value node */
static
void addNestedObjective(
   const MODEL*          model
   )
{
   SCIP_EXPR* children[MAXCHILDREN];
   SCIP_Real coefs[MAXCHILDREN];
   SCIP_EXPR* root;
   SCIP_CONS* cons;
   int n = 0;
   int e;
   int k;
   int l;

   for( e = 0; e < model->nedges; ++e )
   {
      SCIP_VAR** xg = x[model->eg[e]];
      SCIP_VAR** xh = x[model->eh[e]];
      SCIP_EXPR* factors[3];
      SCIP_EXPR* sums[2];
      SCIP_EXPR* terms[MAXR];
      SCIP_Real ones[MAXR] = { 1.0, 1.0, 1.0, 1.0 };
      int side;

      for( side = 0; side < 2; ++side )
      {
         for( k = 0; k < model->nlabels; ++k )
            terms[k] = varExpr(side == 0 ? xg[k] : xh[k]);
         SCIP_CALL( SCIPcreateExprSum(scip, &sums[side], model->nlabels, terms, ones, 0.0, NULL, NULL) );
         for( k = 0; k < model->nlabels; ++k )
            SCIP_CALL( SCIPreleaseExpr(scip, &terms[k]) );
      }
      if( model->em[e] != 0.0 )
      {
         coefs[n] = 1.0;
         children[n++] = productExpr(model->em[e], 2, sums);
      }
      else
      {
         SCIP_CALL( SCIPreleaseExpr(scip, &sums[0]) );
         SCIP_CALL( SCIPreleaseExpr(scip, &sums[1]) );
      }

      for( k = 0; k < model->nlabels; ++k )
         for( l = 0; l < model->nlabels; ++l )
         {
            SCIP_Real c = pairCoef(model, e, k, l) - model->em[e];
            SCIP_EXPR* scaled;
            SCIP_EXPR* var = varExpr(xg[k]);

            if( c == 0.0 )
            {
               SCIP_CALL( SCIPreleaseExpr(scip, &var) );
               continue;
            }
            SCIP_CALL( SCIPcreateExprSum(scip, &scaled, 1, &var, &c, 0.0, NULL, NULL) );
            SCIP_CALL( SCIPreleaseExpr(scip, &var) );
            factors[0] = scaled;
            factors[1] = varExpr(xh[l]);
            coefs[n] = 1.0;
            children[n++] = productExpr(1.0, 2, factors);
         }

      /* 3 x_g0 x_h1 through a value node, cancelled by -3 x_h1 x_g0 in the other order */
      SCIP_CALL( SCIPcreateExprValue(scip, &factors[0], 3.0, NULL, NULL) );
      factors[1] = varExpr(xg[0]);
      factors[2] = varExpr(xh[1]);
      coefs[n] = 1.0;
      children[n++] = productExpr(1.0, 3, factors);
      factors[0] = varExpr(xh[1]);
      factors[1] = varExpr(xg[0]);
      coefs[n] = -1.0;
      children[n++] = productExpr(3.0, 2, factors);
   }
   coefs[n] = -1.0;
   children[n++] = varExpr(objvar);

   SCIP_CALL( SCIPcreateExprSum(scip, &root, n, children, coefs, 0.0, NULL, NULL) );
   for( k = 0; k < n; ++k )
      SCIP_CALL( SCIPreleaseExpr(scip, &children[k]) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &cons, "objcons", root, -SCIPinfinity(scip), 0.0) );
   SCIP_CALL( SCIPreleaseExpr(scip, &root) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
}

static
void addFlatObjective(
   const MODEL*          model
   )
{
   SCIP_VAR* q1[MAXE * MAXR * MAXR];
   SCIP_VAR* q2[MAXE * MAXR * MAXR];
   SCIP_Real qc[MAXE * MAXR * MAXR];
   SCIP_Real minusone = -1.0;
   SCIP_CONS* cons;
   int nq = 0;
   int e;
   int k;
   int l;

   for( e = 0; e < model->nedges; ++e )
      for( k = 0; k < model->nlabels; ++k )
         for( l = 0; l < model->nlabels; ++l )
         {
            q1[nq] = x[model->eg[e]][k];
            q2[nq] = x[model->eh[e]][l];
            qc[nq] = pairCoef(model, e, k, l);
            ++nq;
         }
   SCIP_CALL( SCIPcreateConsBasicQuadraticNonlinear(scip, &cons, "objcons", 1, &objvar, &minusone, nq, q1, q2,
         qc, -SCIPinfinity(scip), 0.0) );
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
}

static
void build(
   const MODEL*          model
   )
{
   char name[SCIP_MAXSTRLEN];
   int g;
   int k;
   int l;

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
      addLinear(name, model->nlabels, x[g], ones, 1.0, 1.0);
   }

   for( l = 0; l < model->nlabels && model->capacity; ++l )
   {
      SCIP_VAR* vars[MAXG];
      SCIP_Real vals[MAXG];
      SCIP_Real sign = model->geqrows ? -1.0 : 1.0;

      for( g = 0; g < model->ngroups; ++g )
         for( k = 0; k < model->nlabels; ++k )
            if( model->perm[g][k] == l )
            {
               vars[g] = x[g][k];
               vals[g] = sign * model->weight[g];
            }
      (void)SCIPsnprintf(name, SCIP_MAXSTRLEN, "capacity_%d", l);
      if( model->geqrows )
         addLinear(name, model->ngroups, vars, vals, -model->cap, SCIPinfinity(scip));
      else
         addLinear(name, model->ngroups, vars, vals, -SCIPinfinity(scip), model->cap);
      if( model->looserows )
      {
         for( g = 0; g < model->ngroups; ++g )
            vals[g] = model->weight[g];
         (void)SCIPsnprintf(name, SCIP_MAXSTRLEN, "loose_%d", l);
         addLinear(name, model->ngroups, vars, vals, -SCIPinfinity(scip), model->cap + 5.0);
      }
   }

   if( model->nested )
      addNestedObjective(model);
   else
      addFlatObjective(model);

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
      {
         int lh = model->edgerev[e] ? model->nlabels - 1 - labels[model->eh[e]] : labels[model->eh[e]];

         value += model->em[e] + model->ew[e] * abs(labels[model->eg[e]] - lh);
      }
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

/** asserts the exact floor in the message and a bound at most a small margin below it */
static
void assertFloor(
   const char*           floor,
   SCIP_Real             value,
   SCIP_Real             bound
   )
{
   char expected[SCIP_MAXSTRLEN];

   (void)SCIPsnprintf(expected, SCIP_MAXSTRLEN, "objective floor %s ", floor);
   cr_assert(strstr(messages, expected) != NULL, "messages: %s", messages);
   cr_assert(changedBounds() == 1);
   cr_assert(bound <= value && bound >= value - 1e-3 * MAX(1.0, value), "bound %.17g", bound);
}

static
void assertRefused(
   const MODEL*          model,
   const char*           reason
   )
{
   char expected[SCIP_MAXSTRLEN];

   build(model);
   SCIP_CALL( SCIPpresolve(scip) );
   (void)SCIPsnprintf(expected, SCIP_MAXSTRLEN, "refused (%s)", reason);
   cr_assert(strstr(messages, expected) != NULL, "expected %s, messages: %s", expected, messages);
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
   assertFloor("5 = 3 + 2 * 1", 5.0, bound);
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_assert(SCIPisFeasEQ(scip, SCIPgetPrimalbound(scip), bruteForce(&model)));
   cr_assert(bound <= bruteForce(&model));
}

Test(onehotfloor, no_capacity_gives_base)
{
   MODEL model = baseModel(4, 3);

   model.capacity = FALSE;
   build(&model);
   assertFloor("3 = 3 + 2 * 0", 3.0, presolvedBound());
}

Test(onehotfloor, geq_rows_and_smallest_side)
{
   /* the same family as >= rows, with a looser second row per label that must not be used */
   MODEL model = baseModel(4, 3);

   model.geqrows = TRUE;
   model.looserows = TRUE;
   build(&model);
   assertFloor("5 = 3 + 2 * 1", 5.0, presolvedBound());
}

Test(onehotfloor, nested_expression_matches_flat)
{
   /* products of sums, scaled factors, a value node, swapped and cancelling monomials */
   MODEL model = baseModel(4, 3);

   model.nested = TRUE;
   build(&model);
   assertFloor("5 = 3 + 2 * 1", 5.0, presolvedBound());
   SCIP_CALL( SCIPsolve(scip) );
   cr_assert(SCIPisFeasEQ(scip, SCIPgetPrimalbound(scip), bruteForce(&model)));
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
      model.nested = (variant % 2 == 1);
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

Test(onehotfloor, keeps_points_within_tolerance)
{
   /* two groups of two labels, unit capacity, F = 1e9 |l_0 - l_1|: the exact floor is 1e9, but SCIP
    * accepts x = (1 - d, d), y = (d, 1 - d) with d below its tolerance, where F is smaller */
   MODEL model = baseModel(2, 2);
   SCIP_Real d = 0.75 * SCIPfeastol(scip);
   SCIP_Real value = 1e9 * ((1.0 - d) * (1.0 - d) + d * d);
   SCIP_Real bound;

   model.em[0] = 0.0;
   model.ew[0] = 1e9;
   model.cap = 1.0;
   build(&model);
   SCIP_CALL( SCIPpresolve(scip) ); /* the rest of presolving then fixes z, so read the bound from the message */
   cr_assert(strstr(messages, "objective floor 1000000000 = 0 + 1000000000 * 1 ") != NULL, "%s", messages);
   cr_assert(changedBounds() == 1);
   bound = strtod(strstr(messages, ", bound ") + strlen(", bound "), NULL);
   cr_assert(bound < value - SCIPfeastol(scip) * value, "bound %.17g, value %.17g", bound, value);
}

Test(onehotfloor, disabled_does_not_run)
{
   MODEL model = baseModel(4, 3);

   SCIP_CALL( SCIPsetBoolParam(scip, "presolving/onehotfloor/enabled", FALSE) );
   build(&model);
   SCIP_CALL( SCIPpresolve(scip) );
   cr_assert_eq(SCIPpresolGetNCalls(SCIPfindPresol(scip, "onehotfloor")), 0);
   cr_assert_eq(changedBounds(), 0);
   cr_assert_eq(messages[0], '\0');
}

Test(onehotfloor, refuses_block_that_is_not_a_line_metric)
{
   MODEL model = baseModel(4, 3);

   model.perturbg = 1;
   assertRefused(&model, "block that is not a line metric");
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
   assertRefused(&model, "inconsistent label orders");
}

Test(onehotfloor, refuses_disconnected_groups)
{
   MODEL model = baseModel(4, 3);

   /* drop the middle edge 1-2 */
   model.eg[1] = model.eg[2];
   model.eh[1] = model.eh[2];
   model.em[1] = model.em[2];
   model.ew[1] = model.ew[2];
   model.nedges = 2;
   assertRefused(&model, "disconnected group graph");
}

Test(onehotfloor, refuses_capacity_without_enough_labels)
{
   MODEL model = baseModel(4, 3);

   model.cap = 1.0; /* four unit groups need four of three labels */
   assertRefused(&model, "capacity family without enough labels");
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
   assertRefused(&model, "span within the feasibility tolerance");
}

Test(onehotfloor, refuses_nonbinary_variable)
{
   MODEL model = baseModel(4, 3);

   model.integerdomain = TRUE;
   assertRefused(&model, "variable that is not binary");
}

Test(onehotfloor, refuses_coefficient_out_of_range)
{
   MODEL model = baseModel(4, 3);

   model.ew[0] = 1e16; /* beyond 2^53 */
   assertRefused(&model, "coefficient that is not an integer within 2^53");
}
