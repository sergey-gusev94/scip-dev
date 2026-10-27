/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */

/**@file presol_assignmentflow.c
 * @brief exact convex-cost assignment flow for uniform quadratic cliques
 *
 * Disjoint one-hot rows assign items to allowed groups. Within each group
 * every available pair has the same positive coefficient b, so the quadratic
 * cost is b*k*(k-1)/2. Arbitrary unary costs and missing choices are allowed.
 * A bounded integral min-cost flow constructs an assignment; an independent
 * exact group-price certificate proves its optimality before any fixing.
 */

#include "scip/presol_assignmentflow.h"
#include "scip/scip.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define NAME "assignmentflow"
#define MAXVARS 256
#define MAXITEMS 64
#define MAXGROUPS 128
#define MAXNODES (MAXITEMS + MAXGROUPS + 2)
#define MAXEDGES (2 * (MAXITEMS + 2 * MAXVARS))
#define MAXWORK 5000000
#define MAXEXPRVISITS 100000
#define EXACTLIMIT INT64_C(35184372088832) /* 2^45, exactly representable as a double */

struct SCIP_PresolData
{
   SCIP_Bool enabled;
};

typedef struct
{
   SCIP* scip;
   SCIP_VAR** vars;
   int nvars;
   int epigraph;
   int nitems;
   int ngroups;
   int visits;
   int row[MAXVARS];
   int group[MAXVARS];
   int selected[MAXITEMS];
   int count[MAXGROUPS];
   int point[MAXVARS];
   int64_t nativecost[MAXVARS];
   int64_t linear[MAXVARS];
   int64_t curvature[MAXGROUPS];
   int64_t constant;
   int64_t* pair;
} ASSIGNMENT;

typedef struct
{
   int from;
   int to;
   int capacity;
   int64_t cost;
} EDGE;

typedef struct
{
   SCIP* scip;
   EDGE edge[MAXEDGES];
   int nedge;
   int nnode;
   int work;
} NETWORK;

static SCIP_Bool addExact(int64_t a, int64_t b, int64_t* value)
{
   if( b > 0 ? a > EXACTLIMIT - b : a < -EXACTLIMIT - b )
      return FALSE;
   *value = a + b;
   return TRUE;
}

static SCIP_Bool multiplyExact(int64_t a, int64_t b, int64_t* value)
{
   if( a && b && llabs(a) > EXACTLIMIT / llabs(b) )
      return FALSE;
   *value = a * b;
   return TRUE;
}

static SCIP_Bool sourceInteger(SCIP_Real value, int64_t* integer)
{
   if( !isfinite(value) || fabs(value) > (SCIP_Real)EXACTLIMIT || value != trunc(value) )
      return FALSE;
   *integer = (int64_t)value;
   return TRUE;
}

static int column(const ASSIGNMENT* problem, SCIP_VAR* var)
{
   int i;
   for( i = 0; i < problem->nvars; ++i )
      if( problem->vars[i] == var )
         return i;
   return -1;
}

static int64_t pairCost(const ASSIGNMENT* problem, int i, int j)
{
   int a = i < j ? i : j;
   int b = i < j ? j : i;
   return problem->pair[a * problem->nvars + b];
}

/* This recognizer deliberately admits sums of monomials, not arbitrary
 * polynomial expansion. Every source operand is visited, including those
 * multiplied by zero, to retain original domain restrictions. */
static SCIP_Bool captureMonomial(ASSIGNMENT* problem, SCIP_EXPR* expr, int depth,
   int64_t* coefficient, int* degree, int variable[2])
{
   const char* kind = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
   SCIP_EXPR** children = SCIPexprGetChildren(expr);
   int nchildren = SCIPexprGetNChildren(expr);
   int i;

   if( depth > 64 || ++problem->visits > MAXEXPRVISITS
      || (problem->scip != NULL && problem->visits % 1024 == 0 && SCIPisStopped(problem->scip)) )
      return FALSE;
   *degree = 0;
   if( strcmp(kind, "val") == 0 )
      return sourceInteger(SCIPgetValueExprValue(expr), coefficient);
   if( strcmp(kind, "var") == 0 )
   {
      variable[0] = column(problem, SCIPgetVarExprVar(expr));
      *degree = 1;
      *coefficient = 1;
      return variable[0] >= 0;
   }
   if( strcmp(kind, "sum") == 0 )
   {
      int64_t scalar;
      if( nchildren != 1 || SCIPgetConstantExprSum(expr) != 0.0
         || !sourceInteger(SCIPgetCoefsExprSum(expr)[0], &scalar)
         || !captureMonomial(problem, children[0], depth + 1, coefficient, degree, variable) )
         return FALSE;
      return multiplyExact(*coefficient, scalar, coefficient);
   }
   if( strcmp(kind, "pow") == 0 )
   {
      SCIP_Real exponent = SCIPgetExponentExprPow(expr);
      if( nchildren != 1 || (exponent != 0.0 && exponent != 1.0 && exponent != 2.0)
         || !captureMonomial(problem, children[0], depth + 1, coefficient, degree, variable) )
         return FALSE;
      if( exponent == 0.0 )
      {
         *coefficient = 1;
         *degree = 0;
      }
      else if( exponent == 2.0 )
      {
         if( *degree > 1 || !multiplyExact(*coefficient, *coefficient, coefficient) )
            return FALSE;
         if( *degree == 1 )
            variable[1] = variable[0];
         *degree *= 2;
      }
      return TRUE;
   }
   if( strcmp(kind, "prod") != 0 || !sourceInteger(SCIPgetCoefExprProduct(expr), coefficient) )
      return FALSE;
   for( i = 0; i < nchildren; ++i )
   {
      int64_t factor;
      int indices[2];
      int ndegrees;
      int j;
      if( !captureMonomial(problem, children[i], depth + 1, &factor, &ndegrees, indices)
         || *degree + ndegrees > 2 || !multiplyExact(*coefficient, factor, coefficient) )
         return FALSE;
      for( j = 0; j < ndegrees; ++j )
         variable[(*degree)++] = indices[j];
   }
   return TRUE;
}

static SCIP_Bool capturePolynomial(ASSIGNMENT* problem, SCIP_EXPR* expr, int depth, int64_t scale)
{
   int64_t coefficient;
   int variable[2];
   int degree;
   if( depth > 64 || ++problem->visits > MAXEXPRVISITS
      || (problem->scip != NULL && problem->visits % 1024 == 0 && SCIPisStopped(problem->scip)) )
      return FALSE;
   if( strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(expr)), "sum") == 0 )
   {
      int i;
      if( !sourceInteger(SCIPgetConstantExprSum(expr), &coefficient)
         || !multiplyExact(coefficient, scale, &coefficient)
         || !addExact(problem->constant, coefficient, &problem->constant) )
         return FALSE;
      for( i = 0; i < SCIPexprGetNChildren(expr); ++i )
      {
         if( !sourceInteger(SCIPgetCoefsExprSum(expr)[i], &coefficient)
            || !multiplyExact(coefficient, scale, &coefficient)
            || !capturePolynomial(problem, SCIPexprGetChildren(expr)[i], depth + 1, coefficient) )
            return FALSE;
      }
      return TRUE;
   }
   if( !captureMonomial(problem, expr, depth + 1, &coefficient, &degree, variable)
      || !multiplyExact(coefficient, scale, &coefficient) )
      return FALSE;
   if( degree == 0 )
      return addExact(problem->constant, coefficient, &problem->constant);
   if( degree == 1 || variable[0] == variable[1] )
   {
      if( degree == 2 && variable[0] == problem->epigraph )
         return FALSE;
      return addExact(problem->linear[variable[0]], coefficient, &problem->linear[variable[0]]);
   }
   if( variable[0] == problem->epigraph || variable[1] == problem->epigraph )
      return FALSE;
   if( variable[0] > variable[1] )
   {
      int tmp = variable[0];
      variable[0] = variable[1];
      variable[1] = tmp;
   }
   return addExact(problem->pair[variable[0] * problem->nvars + variable[1]], coefficient,
      &problem->pair[variable[0] * problem->nvars + variable[1]]);
}

static SCIP_Bool recognizeAssignment(SCIP* scip, ASSIGNMENT* problem)
{
   SCIP_CONS* epigraphcons = NULL;
   int npairs = 0;
   int i;
   int j;
   problem->epigraph = -1;
   for( i = 0; i < problem->nvars; ++i )
   {
      SCIP_VAR* var = problem->vars[i];
      problem->row[i] = -1;
      problem->group[i] = -1;
      if( SCIPvarGetType(var) == SCIP_VARTYPE_CONTINUOUS )
      {
         if( problem->epigraph >= 0 || SCIPvarGetObj(var) != 1.0
            || !SCIPisInfinity(scip, -SCIPvarGetLbOriginal(var))
            || !SCIPisInfinity(scip, SCIPvarGetUbOriginal(var)) )
            return FALSE;
         problem->epigraph = i;
      }
      else if( SCIPvarGetType(var) > SCIP_VARTYPE_INTEGER || SCIPvarGetLbOriginal(var) != 0.0
         || SCIPvarGetUbOriginal(var) != 1.0 || !sourceInteger(SCIPvarGetObj(var), &problem->nativecost[i]) )
         return FALSE;
   }
   if( problem->epigraph < 0 )
      return FALSE;
   for( i = 0; i < SCIPgetNOrigConss(scip); ++i )
   {
      SCIP_CONS* cons = SCIPgetOrigConss(scip)[i];
      const char* kind = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      if( SCIPconsIsLocal(cons) || SCIPconsIsModifiable(cons)
         || !SCIPconsIsChecked(cons) || !SCIPconsIsEnforced(cons) )
         return FALSE;
      if( strcmp(kind, "nonlinear") == 0 )
      {
         if( epigraphcons != NULL || !SCIPisInfinity(scip, -SCIPgetLhsNonlinear(cons))
            || SCIPgetRhsNonlinear(cons) != 0.0 )
            return FALSE;
         epigraphcons = cons;
      }
      else if( strcmp(kind, "linear") == 0 )
      {
         SCIP_VAR** vars = SCIPgetVarsLinear(scip, cons);
         SCIP_Real* coefficients = SCIPgetValsLinear(scip, cons);
         int size = SCIPgetNVarsLinear(scip, cons);
         if( problem->nitems >= MAXITEMS || size < 1
            || SCIPgetLhsLinear(scip, cons) != 1.0 || SCIPgetRhsLinear(scip, cons) != 1.0 )
            return FALSE;
         for( j = 0; j < size; ++j )
         {
            int v = column(problem, vars[j]);
            if( v < 0 || v == problem->epigraph || problem->row[v] >= 0 || coefficients[j] != 1.0 )
               return FALSE;
            problem->row[v] = problem->nitems;
         }
         ++problem->nitems;
      }
      else
         return FALSE;
   }
   if( epigraphcons == NULL || problem->nitems < 2 )
      return FALSE;
   for( i = 0; i < problem->nvars; ++i )
      if( i != problem->epigraph && problem->row[i] < 0 )
         return FALSE;
   if( !capturePolynomial(problem, SCIPgetExprNonlinear(epigraphcons), 0, 1)
      || problem->linear[problem->epigraph] != -1 )
      return FALSE;
   for( i = 0; i < problem->nvars; ++i )
      for( j = i + 1; j < problem->nvars; ++j )
      {
         int64_t cost = pairCost(problem, i, j);
         if( cost < 0 )
            return FALSE;
         if( cost > 0 )
            ++npairs;
      }
   if( npairs == 0 )
      return FALSE;
   /* Positive pair components must be uniform complete cliques. Isolated
    * variables are harmless one-choice groups with zero pair curvature. */
   for( i = 0; i < problem->nvars; ++i )
   {
      int group;
      int size = 0;
      if( i == problem->epigraph || problem->group[i] >= 0 )
         continue;
      group = problem->ngroups;
      if( group >= MAXGROUPS )
         return FALSE;
      for( j = 0; j < problem->nvars; ++j )
         if( j != problem->epigraph && (i == j || pairCost(problem, i, j) > 0) )
         {
            int k;
            if( problem->group[j] >= 0 )
               return FALSE;
            for( k = 0; k < j; ++k )
               if( problem->group[k] == group && problem->row[k] == problem->row[j] )
                  return FALSE;
            problem->group[j] = group;
            if( i != j )
            {
               int64_t weight = pairCost(problem, i, j);
               if( size > 1 && weight != problem->curvature[group] )
                  return FALSE;
               problem->curvature[group] = weight;
            }
            ++size;
         }
      ++problem->ngroups;
   }
   for( i = 0; i < problem->nvars; ++i )
      for( j = i + 1; j < problem->nvars; ++j )
         if( i != problem->epigraph && j != problem->epigraph
            && pairCost(problem, i, j) != (problem->group[i] == problem->group[j]
               ? problem->curvature[problem->group[i]] : 0) )
            return FALSE;
   return TRUE;
}

static SCIP_Bool appendArc(NETWORK* network, int from, int to, int64_t cost)
{
   EDGE* forward;
   EDGE* reverse;
   if( network->nedge + 2 > MAXEDGES )
      return FALSE;
   forward = &network->edge[network->nedge++];
   reverse = &network->edge[network->nedge++];
   forward->from = reverse->to = from;
   forward->to = reverse->from = to;
   forward->cost = cost;
   reverse->cost = -cost;
   forward->capacity = 1;
   reverse->capacity = 0;
   return TRUE;
}

/* Exact Bellman-Ford. source<0 means a zero-cost super-source to every vertex.
 * The shared work budget bounds all augmentations and the final price pass. */
static SCIP_Bool shortestPaths(NETWORK* network, int source, int64_t* distance, int* predecessor)
{
   SCIP_Bool reached[MAXNODES];
   int pass;
   int i;
   for( i = 0; i < network->nnode; ++i )
   {
      distance[i] = 0;
      predecessor[i] = -1;
      reached[i] = source < 0 || source == i;
   }
   for( pass = 0; pass < network->nnode; ++pass )
   {
      SCIP_Bool changed = FALSE;
      for( i = 0; i < network->nedge; ++i )
      {
         EDGE* arc = &network->edge[i];
         int64_t candidate;
         if( ++network->work > MAXWORK
            || (network->scip != NULL && network->work % 1024 == 0 && SCIPisStopped(network->scip)) )
            return FALSE;
         if( !arc->capacity || !reached[arc->from] )
            continue;
         if( !addExact(distance[arc->from], arc->cost, &candidate) )
            return FALSE;
         if( !reached[arc->to] || candidate < distance[arc->to] )
         {
            distance[arc->to] = candidate;
            predecessor[arc->to] = i;
            reached[arc->to] = TRUE;
            changed = TRUE;
         }
      }
      if( !changed )
         return TRUE;
   }
   return FALSE; /* negative cycle, resource or arithmetic refusal never grants authority */
}

static SCIP_Bool unaryCost(const ASSIGNMENT* problem, int v, int64_t* cost)
{
   return addExact(problem->nativecost[v], problem->linear[v], cost);
}

/* The checker uses only assignment/group prices and captured source costs.
 * It does not trust the residual network or augmenting-path history. */
static SCIP_Bool verifyPrices(ASSIGNMENT* problem, const int64_t* price, int64_t* value)
{
   int r;
   int g;
   *value = problem->constant;
   memset(problem->count, 0, sizeof(problem->count));
   memset(problem->point, 0, sizeof(problem->point));
   for( r = 0; r < problem->nitems; ++r )
   {
      int v = problem->selected[r];
      int i;
      int64_t selectedcost;
      int64_t selectedprice;
      if( v < 0 || v >= problem->nvars || problem->row[v] != r
         || !unaryCost(problem, v, &selectedcost)
         || !addExact(selectedcost, price[problem->group[v]], &selectedprice)
         || !addExact(*value, selectedcost, value) )
         return FALSE;
      for( i = 0; i < problem->nvars; ++i )
         if( problem->row[i] == r )
         {
            int64_t other;
            if( !unaryCost(problem, i, &other) || !addExact(other, price[problem->group[i]], &other)
               || other < selectedprice )
               return FALSE;
         }
      ++problem->count[problem->group[v]];
      problem->point[v] = 1;
   }
   for( g = 0; g < problem->ngroups; ++g )
   {
      int k = problem->count[g];
      int capacity = 0;
      int i;
      int64_t marginal;
      int64_t groupcost;
      for( i = 0; i < problem->nvars; ++i )
         if( problem->group[i] == g )
            ++capacity;
      if( k > capacity )
         return FALSE;
      if( k > 0 && (!multiplyExact(problem->curvature[g], k - 1, &marginal) || marginal > price[g]) )
         return FALSE;
      if( k < capacity && (!multiplyExact(problem->curvature[g], k, &marginal) || marginal < price[g]) )
         return FALSE;
      if( !multiplyExact(problem->curvature[g], (int64_t)k * (k - 1) / 2, &groupcost)
         || !addExact(*value, groupcost, value) )
         return FALSE;
   }
   return TRUE;
}

static SCIP_Bool solveAssignment(ASSIGNMENT* problem, int64_t* value)
{
   NETWORK network;
   int choicearc[MAXVARS];
   int predecessor[MAXNODES];
   int64_t distance[MAXNODES];
   int64_t price[MAXGROUPS];
   int source = problem->nitems + problem->ngroups;
   int sink = source + 1;
   int i;
   int r;
   int g;
   memset(&network, 0, sizeof(network));
   network.scip = problem->scip;
   network.nnode = sink + 1;
   for( r = 0; r < problem->nitems; ++r )
      if( !appendArc(&network, source, r, 0) )
         return FALSE;
   for( i = 0; i < problem->nvars; ++i )
   {
      int64_t cost;
      choicearc[i] = -1;
      if( i == problem->epigraph )
         continue;
      choicearc[i] = network.nedge;
      if( !unaryCost(problem, i, &cost)
         || !appendArc(&network, problem->row[i], problem->nitems + problem->group[i], cost) )
         return FALSE;
   }
   for( g = 0; g < problem->ngroups; ++g )
   {
      int capacity = 0;
      for( i = 0; i < problem->nvars; ++i )
         if( problem->group[i] == g )
         {
            int64_t cost;
            if( !multiplyExact(problem->curvature[g], capacity++, &cost)
               || !appendArc(&network, problem->nitems + g, sink, cost) )
               return FALSE;
         }
   }
   for( r = 0; r < problem->nitems; ++r )
   {
      int node = sink;
      int length = 0;
      if( !shortestPaths(&network, source, distance, predecessor) )
         return FALSE;
      while( node != source )
      {
         int edge = predecessor[node];
         if( edge < 0 || ++length >= network.nnode || !network.edge[edge].capacity )
            return FALSE;
         network.edge[edge].capacity = 0;
         network.edge[edge ^ 1].capacity = 1;
         node = network.edge[edge].from;
      }
   }
   for( r = 0; r < problem->nitems; ++r )
   {
      problem->selected[r] = -1;
      for( i = 0; i < problem->nvars; ++i )
         if( problem->row[i] == r && !network.edge[choicearc[i]].capacity )
         {
            if( problem->selected[r] >= 0 )
               return FALSE;
            problem->selected[r] = i;
         }
   }
   if( !shortestPaths(&network, -1, distance, predecessor) )
      return FALSE;
   for( g = 0; g < problem->ngroups; ++g )
      if( !addExact(distance[sink], -distance[problem->nitems + g], &price[g]) )
         return FALSE;
   return verifyPrices(problem, price, value);
}

static SCIP_Bool verifyOriginalValue(const ASSIGNMENT* problem, int64_t value, int64_t* epigraph)
{
   int64_t actual = problem->constant;
   int64_t native = 0;
   int i;
   int j;
   for( i = 0; i < problem->nvars; ++i )
      if( problem->point[i] )
      {
         if( !addExact(native, problem->nativecost[i], &native)
            || !addExact(actual, problem->linear[i], &actual) )
            return FALSE;
         for( j = i + 1; j < problem->nvars; ++j )
            if( problem->point[j] && !addExact(actual, pairCost(problem, i, j), &actual) )
               return FALSE;
      }
   *epigraph = actual;
   return addExact(actual, native, &actual) && actual == value;
}

static SCIP_RETCODE currentModelMatches(SCIP* scip, const ASSIGNMENT* original,
   SCIP_VAR** vars, SCIP_Bool* matches)
{
   ASSIGNMENT current;
   int i;
   *matches = FALSE;
   if( SCIPgetNOrigVars(scip) != original->nvars || SCIPgetNVars(scip) != original->nvars
      || SCIPgetNOrigConss(scip) != original->nitems + 1 || SCIPgetNConss(scip) != original->nitems + 1
      || SCIPgetNActivePricers(scip) || SCIPgetNActiveBenders(scip) || SCIPgetNCliques(scip)
      || SCIPgetNFixedVars(scip) || SCIPgetObjsense(scip) != SCIP_OBJSENSE_MINIMIZE
      || !SCIPallowStrongDualReds(scip) )
      return SCIP_OKAY;
   memset(&current, 0, sizeof(current));
   current.scip = scip;
   current.vars = vars;
   current.nvars = original->nvars;
   current.epigraph = original->epigraph;
   SCIP_CALL( SCIPallocClearBufferArray(scip, &current.pair, current.nvars * current.nvars) );
   for( i = 0; i < original->nvars; ++i )
   {
      SCIP_VAR* var = vars[i];
      if( SCIPvarGetStatus(var) != SCIP_VARSTATUS_LOOSE
         || (i == original->epigraph ? !SCIPisInfinity(scip, -SCIPvarGetLbGlobal(var))
               || !SCIPisInfinity(scip, SCIPvarGetUbGlobal(var))
            : SCIPvarGetLbGlobal(var) != 0.0 || SCIPvarGetUbGlobal(var) != 1.0)
         || SCIPvarGetLbLocal(var) != SCIPvarGetLbGlobal(var) || SCIPvarGetUbLocal(var) != SCIPvarGetUbGlobal(var)
         || SCIPvarGetObj(var) != (i == original->epigraph ? 1.0 : (SCIP_Real)original->nativecost[i])
         || (i == original->epigraph ? SCIPvarGetType(var) != SCIP_VARTYPE_CONTINUOUS
            : SCIPvarGetType(var) > SCIP_VARTYPE_INTEGER)
         || SCIPvarGetNVlbs(var) || SCIPvarGetNVubs(var)
         || SCIPvarGetNImpls(var, FALSE) || SCIPvarGetNImpls(var, TRUE)
         || SCIPvarGetHolelistOriginal(original->vars[i]) != NULL
         || SCIPvarGetHolelistGlobal(var) != NULL || SCIPvarGetHolelistLocal(var) != NULL )
         goto CLEANUP;
   }
   for( i = 0; i < SCIPgetNOrigConss(scip); ++i )
   {
      SCIP_CONS* sourcecons = SCIPgetOrigConss(scip)[i];
      SCIP_CONS* cons;
      const char* kind = SCIPconshdlrGetName(SCIPconsGetHdlr(sourcecons));
      SCIP_CALL( SCIPgetTransformedCons(scip, sourcecons, &cons) );
      if( cons == NULL || !SCIPconsIsActive(cons) || !SCIPconsIsEnabled(cons) || SCIPconsIsDeleted(cons)
         || SCIPconsIsLocal(cons) || SCIPconsIsModifiable(cons) || !SCIPconsIsChecked(cons)
         || !SCIPconsIsEnforced(cons) || strcmp(kind, SCIPconshdlrGetName(SCIPconsGetHdlr(cons))) != 0 )
         goto CLEANUP;
      if( strcmp(kind, "linear") == 0 )
      {
         SCIP_VAR** sourcevars = SCIPgetVarsLinear(scip, sourcecons);
         SCIP_VAR** rowvars = SCIPgetVarsLinear(scip, cons);
         SCIP_Real* coefficients = SCIPgetValsLinear(scip, cons);
         int size = SCIPgetNVarsLinear(scip, sourcecons);
         int j;
         if( SCIPgetLhsLinear(scip, cons) != 1.0 || SCIPgetRhsLinear(scip, cons) != 1.0
            || SCIPgetNVarsLinear(scip, cons) != size )
            goto CLEANUP;
         for( j = 0; j < size; ++j )
         {
            int index = column(original, sourcevars[j]);
            int found = 0;
            int k;
            for( k = 0; k < size; ++k )
            {
               if( coefficients[k] != 1.0 )
                  goto CLEANUP;
               if( rowvars[k] == vars[index] )
                  ++found;
            }
            if( found != 1 )
               goto CLEANUP;
         }
      }
      else if( !SCIPisInfinity(scip, -SCIPgetLhsNonlinear(cons)) || SCIPgetRhsNonlinear(cons) != 0.0
         || !capturePolynomial(&current, SCIPgetExprNonlinear(cons), 0, 1) )
         goto CLEANUP;
   }
   *matches = current.constant == original->constant
      && memcmp(current.linear, original->linear, (size_t)current.nvars * sizeof(*current.linear)) == 0
      && memcmp(current.pair, original->pair, (size_t)current.nvars * current.nvars * sizeof(*current.pair)) == 0;
CLEANUP:
   SCIPfreeBufferArray(scip, &current.pair);
   return SCIP_OKAY;
}

/* A solution checker is an external callback. Rebind the original source as
 * well as the live source after it returns, before granting fixing authority. */
static SCIP_RETCODE originalModelMatches(SCIP* scip, const ASSIGNMENT* original, SCIP_Bool* matches)
{
   ASSIGNMENT current;
   int i;
   *matches = FALSE;
   if( SCIPgetNOrigVars(scip) != original->nvars || SCIPgetNOrigConss(scip) != original->nitems + 1 )
      return SCIP_OKAY;
   for( i = 0; i < original->nvars; ++i )
      if( SCIPgetOrigVars(scip)[i] != original->vars[i] )
         return SCIP_OKAY;
   memset(&current, 0, sizeof(current));
   current.scip = scip;
   current.vars = original->vars;
   current.nvars = original->nvars;
   SCIP_CALL( SCIPallocClearBufferArray(scip, &current.pair, current.nvars * current.nvars) );
   *matches = recognizeAssignment(scip, &current) && current.epigraph == original->epigraph
      && current.nitems == original->nitems && current.ngroups == original->ngroups
      && current.constant == original->constant
      && memcmp(current.nativecost, original->nativecost, (size_t)current.nvars * sizeof(*current.nativecost)) == 0
      && memcmp(current.linear, original->linear, (size_t)current.nvars * sizeof(*current.linear)) == 0
      && memcmp(current.row, original->row, (size_t)current.nvars * sizeof(*current.row)) == 0
      && memcmp(current.pair, original->pair, (size_t)current.nvars * current.nvars * sizeof(*current.pair)) == 0;
   SCIPfreeBufferArray(scip, &current.pair);
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLCOPY(copyAssignmentflow)
{
   SCIP_CALL( SCIPincludePresolAssignmentflow(scip) );
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLFREE(freeAssignmentflow)
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);
   SCIPfreeBlockMemory(scip, &data);
   SCIPpresolSetData(presol, NULL);
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(execAssignmentflow)
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);
   ASSIGNMENT problem;
   SCIP_VAR* originalvars[MAXVARS];
   SCIP_VAR* vars[MAXVARS];
   SCIP_SOL* sol;
   SCIP_Bool feasible;
   int64_t value;
   int64_t epigraph;
   int i;
   *result = SCIP_DIDNOTRUN;
   if( !data->enabled )
      return SCIP_OKAY;
   if( nrounds != 0 || SCIPisStopped(scip)
      || SCIPgetObjsense(scip) != SCIP_OBJSENSE_MINIMIZE || !SCIPallowStrongDualReds(scip)
      || SCIPgetNActivePricers(scip) || SCIPgetNActiveBenders(scip) || SCIPgetNCliques(scip)
      || SCIPgetNFixedVars(scip) || SCIPgetNVars(scip) != SCIPgetNOrigVars(scip)
      || SCIPgetNConss(scip) != SCIPgetNOrigConss(scip)
      || SCIPgetNOrigVars(scip) < 4 || SCIPgetNOrigVars(scip) > MAXVARS
      || SCIPgetNOrigConss(scip) < 3 || SCIPgetNOrigConss(scip) > MAXITEMS + 1 )
      return SCIP_OKAY;
   *result = SCIP_DIDNOTFIND;
   memset(&problem, 0, sizeof(problem));
   problem.scip = scip;
   problem.nvars = SCIPgetNOrigVars(scip);
   memcpy(originalvars, SCIPgetOrigVars(scip), (size_t)problem.nvars * sizeof(*originalvars));
   problem.vars = originalvars;
   SCIP_CALL( SCIPallocClearBufferArray(scip, &problem.pair, problem.nvars * problem.nvars) );
   if( !recognizeAssignment(scip, &problem) )
      goto CLEANUP;
   for( i = 0; i < problem.nvars; ++i )
      SCIP_CALL( SCIPgetTransformedVar(scip, problem.vars[i], &vars[i]) );
   SCIP_CALL( currentModelMatches(scip, &problem, vars, &feasible) );
   if( !feasible || !solveAssignment(&problem, &value) || !verifyOriginalValue(&problem, value, &epigraph) )
      goto CLEANUP;
   SCIP_CALL( SCIPcreateSol(scip, &sol, NULL) );
   for( i = 0; i < problem.nvars; ++i )
      SCIP_CALL( SCIPsetSolVal(scip, sol, vars[i], i == problem.epigraph ? (SCIP_Real)epigraph : problem.point[i]) );
   SCIP_CALL( SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE) );
   if( feasible )
      SCIP_CALL( SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible) );
   SCIP_CALL( SCIPfreeSol(scip, &sol) );
   if( !feasible )
      goto CLEANUP;
   SCIP_CALL( originalModelMatches(scip, &problem, &feasible) );
   if( !feasible )
      goto CLEANUP;
   SCIP_CALL( currentModelMatches(scip, &problem, vars, &feasible) );
   if( !feasible || SCIPisStopped(scip) )
      goto CLEANUP;
   SCIPverbMessage(scip, SCIP_VERBLEVEL_NORMAL, NULL,
      "assignmentflow: certified variable-objective optimum %.0f (%d items, %d groups)\n",
      (SCIP_Real)value, problem.nitems, problem.ngroups);
   for( i = 0; i < problem.nvars; ++i )
   {
      SCIP_Bool fixed;
      SCIP_Bool infeasible;
      SCIP_CALL( SCIPfixVar(scip, vars[i], i == problem.epigraph ? (SCIP_Real)epigraph : problem.point[i],
         &infeasible, &fixed) );
      if( infeasible )
      {
         *result = SCIP_CUTOFF;
         goto CLEANUP;
      }
      if( fixed )
         ++(*nfixedvars);
   }
   *result = SCIP_SUCCESS;
CLEANUP:
   SCIPfreeBufferArray(scip, &problem.pair);
   return SCIP_OKAY;
}

SCIP_RETCODE SCIPincludePresolAssignmentflow(SCIP* scip)
{
   SCIP_PRESOL* presol;
   SCIP_PRESOLDATA* data;
   SCIP_CALL( SCIPallocBlockMemory(scip, &data) );
   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, NAME,
      "exact convex-cost assignment flow for uniform quadratic cliques", 100000000, 1,
      SCIP_PRESOLTIMING_FAST, execAssignmentflow, data) );
   SCIP_CALL( SCIPsetPresolCopy(scip, presol, copyAssignmentflow) );
   SCIP_CALL( SCIPsetPresolFree(scip, presol, freeAssignmentflow) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/assignmentflow/enabled",
      "enable exact uniform-clique assignment flow reduction", &data->enabled, FALSE, FALSE, NULL, NULL) );
   return SCIP_OKAY;
}
