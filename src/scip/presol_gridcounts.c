/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */

/**@file presol_gridcounts.c
 * @brief exact reduction of complete ordered-grid assignment cliques
 *
 * For k selected positions r_1 < ... < r_k of a unit grid,
 * sum_{i<j}(r_j-r_i) >= (k^3-k)/6, with equality on consecutive positions.
 * Thus complete assignment cliques with weights a_g |r-s| + b_g and uniform
 * linear costs c_g reduce to separable convex integer count allocation.
 * Consecutive disjoint blocks attain every group's count bound simultaneously.
 *
 * Recognition uses the original constraints, before algebraic simplification
 * can hide domain-restricted operands. Only everywhere-defined integer
 * polynomial expressions are admitted. All proof arithmetic is exact and
 * bounded; this implementation deliberately refuses fractional coefficients.
 */

#include "scip/presol_gridcounts.h"
#include "scip/optimum_publication.h"
#include "scip/scip.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_expr.h"
#include "scip/pub_misc.h"
#include "scip/pub_presol.h"

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define PRESOL_NAME "gridcounts"
#define MAXVARS 512
#define MAXROWS 128
#define MAXGROUPS 16
#define MAXVISITS 200000
#define EXACTLIMIT INT64_C(1099511627776) /* 2^40; exactly representable in binary64 */

struct SCIP_PresolData
{
   SCIP_Bool enabled;
   SCIP_Bool copied;
};

typedef struct
{
   SCIP_VAR** vars;
   int nvars;
   int epi;
   int nrows;
   int ngroups;
   int visits;
   int row[MAXVARS];
   int group[MAXVARS];
   int choices[MAXVARS]; /* group * nrows + row -> variable */
   int order[MAXROWS];
   int counts[MAXGROUPS];
   int point[MAXVARS];
   int64_t linear[MAXVARS];
   int64_t a[MAXGROUPS];
   int64_t b[MAXGROUPS];
   int64_t c[MAXGROUPS];
   int64_t constant;
   int64_t* pairs; /* upper triangular entries in a dense nvars by nvars array */
} GRID;

static SCIP_Bool exactAdd(int64_t x, int64_t y, int64_t* z)
{
   if( y > 0 ? x > EXACTLIMIT - y : x < -EXACTLIMIT - y )
      return FALSE;
   *z = x + y;
   return TRUE;
}

static SCIP_Bool exactMul(int64_t x, int64_t y, int64_t* z)
{
   if( x != 0 && y != 0 && llabs(x) > EXACTLIMIT / llabs(y) )
      return FALSE;
   *z = x * y;
   return TRUE;
}

static SCIP_Bool integerValue(SCIP_Real x, int64_t* value)
{
   if( !isfinite(x) || fabs(x) > (SCIP_Real)EXACTLIMIT || trunc(x) != x )
      return FALSE;
   *value = (int64_t)x;
   return TRUE;
}

static int variableIndex(const GRID* grid, SCIP_VAR* var)
{
   int i;
   for( i = 0; i < grid->nvars; ++i )
      if( grid->vars[i] == var )
         return i;
   return -1;
}

static int64_t pairValue(const GRID* grid, int i, int j)
{
   if( i > j )
   {
      int t = i;
      i = j;
      j = t;
   }
   return grid->pairs[i * grid->nvars + j];
}

/* Recognize one monomial, including nested scalar products. Never skip a child
 * under a zero coefficient or exponent: its original domain still matters. */
static SCIP_Bool monomial(GRID* grid, SCIP_EXPR* expr, int depth,
   int64_t* coef, int* degree, int indices[2])
{
   const char* name;
   SCIP_EXPR** children;
   int nchildren;
   int i;

   if( depth > 64 || ++grid->visits > MAXVISITS )
      return FALSE;
   name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
   children = SCIPexprGetChildren(expr);
   nchildren = SCIPexprGetNChildren(expr);
   *degree = 0;
   if( strcmp(name, "var") == 0 )
   {
      indices[0] = variableIndex(grid, SCIPgetVarExprVar(expr));
      *degree = 1;
      *coef = 1;
      return indices[0] >= 0;
   }
   if( strcmp(name, "val") == 0 )
      return integerValue(SCIPgetValueExprValue(expr), coef);
   if( strcmp(name, "sum") == 0 )
   {
      int64_t factor;
      if( nchildren != 1 || SCIPgetConstantExprSum(expr) != 0.0
         || !integerValue(SCIPgetCoefsExprSum(expr)[0], &factor)
         || !monomial(grid, children[0], depth + 1, coef, degree, indices) )
         return FALSE;
      return exactMul(*coef, factor, coef);
   }
   if( strcmp(name, "pow") == 0 )
   {
      SCIP_Real exponent = SCIPgetExponentExprPow(expr);
      if( nchildren != 1 || (exponent != 0.0 && exponent != 1.0 && exponent != 2.0)
         || !monomial(grid, children[0], depth + 1, coef, degree, indices) )
         return FALSE;
      if( exponent == 0.0 )
      {
         *degree = 0;
         *coef = 1;
      }
      else if( exponent == 2.0 )
      {
         if( *degree > 1 || !exactMul(*coef, *coef, coef) )
            return FALSE;
         if( *degree == 1 )
            indices[1] = indices[0];
         *degree *= 2;
      }
      return TRUE;
   }
   if( strcmp(name, "prod") != 0 || !integerValue(SCIPgetCoefExprProduct(expr), coef) )
      return FALSE;
   for( i = 0; i < nchildren; ++i )
   {
      int childindices[2];
      int childdegree;
      int64_t childcoef;
      int j;
      if( !monomial(grid, children[i], depth + 1, &childcoef, &childdegree, childindices)
         || *degree + childdegree > 2 || !exactMul(*coef, childcoef, coef) )
         return FALSE;
      for( j = 0; j < childdegree; ++j )
         indices[(*degree)++] = childindices[j];
   }
   return TRUE;
}

static SCIP_Bool polynomial(GRID* grid, SCIP_EXPR* expr, int depth, int64_t scale)
{
   int64_t coef;
   int indices[2];
   int degree;
   if( depth > 64 || ++grid->visits > MAXVISITS )
      return FALSE;
   if( strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(expr)), "sum") == 0 )
   {
      int i;
      int64_t value;
      if( !integerValue(SCIPgetConstantExprSum(expr), &value)
         || !exactMul(value, scale, &value) || !exactAdd(grid->constant, value, &grid->constant) )
         return FALSE;
      for( i = 0; i < SCIPexprGetNChildren(expr); ++i )
      {
         if( !integerValue(SCIPgetCoefsExprSum(expr)[i], &value)
            || !exactMul(value, scale, &value)
            || !polynomial(grid, SCIPexprGetChildren(expr)[i], depth + 1, value) )
            return FALSE;
      }
      return TRUE;
   }
   if( !monomial(grid, expr, depth + 1, &coef, &degree, indices) || !exactMul(coef, scale, &coef) )
      return FALSE;
   if( degree == 0 )
      return exactAdd(grid->constant, coef, &grid->constant);
   if( degree == 1 || indices[0] == indices[1] )
   {
      /* x^2=x only for Boolean variables, never for the continuous epigraph. */
      if( degree == 2 && indices[0] == grid->epi )
         return FALSE;
      return exactAdd(grid->linear[indices[0]], coef, &grid->linear[indices[0]]);
   }
   if( indices[0] == grid->epi || indices[1] == grid->epi )
      return FALSE;
   if( indices[0] > indices[1] )
   {
      int t = indices[0];
      indices[0] = indices[1];
      indices[1] = t;
   }
   return exactAdd(grid->pairs[indices[0] * grid->nvars + indices[1]], coef,
      &grid->pairs[indices[0] * grid->nvars + indices[1]]);
}

static SCIP_Bool recognize(SCIP* scip, GRID* grid)
{
   SCIP_CONS** conss = SCIPgetOrigConss(scip);
   SCIP_CONS* objcons = NULL;
   int nconss = SCIPgetNOrigConss(scip);
   int nchoices = 0;
   int i;
   int j;
   int g;
   int anchor = -1;

   grid->epi = -1;
   for( i = 0; i < grid->nvars; ++i )
   {
      SCIP_VAR* var = grid->vars[i];
      grid->row[i] = -1;
      grid->group[i] = -1;
      if( SCIPvarGetType(var) == SCIP_VARTYPE_CONTINUOUS )
      {
         if( grid->epi >= 0 || SCIPvarGetObj(var) != 1.0
            || !SCIPisInfinity(scip, -SCIPvarGetLbOriginal(var))
            || !SCIPisInfinity(scip, SCIPvarGetUbOriginal(var)) )
            return FALSE;
         grid->epi = i;
      }
      else if( SCIPvarGetType(var) > SCIP_VARTYPE_INTEGER || SCIPvarGetObj(var) != 0.0
         || SCIPvarGetLbOriginal(var) != 0.0 || SCIPvarGetUbOriginal(var) != 1.0 )
         return FALSE;
   }
   if( grid->epi < 0 )
      return FALSE;

   for( i = 0; i < nconss; ++i )
   {
      SCIP_CONS* cons = conss[i];
      const char* name = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      if( SCIPconsIsModifiable(cons) || SCIPconsIsLocal(cons)
         || !SCIPconsIsChecked(cons) || !SCIPconsIsEnforced(cons) )
         return FALSE;
      if( strcmp(name, "nonlinear") == 0 )
      {
         if( objcons != NULL || !SCIPisInfinity(scip, -SCIPgetLhsNonlinear(cons))
            || SCIPgetRhsNonlinear(cons) != 0.0 )
            return FALSE;
         objcons = cons;
      }
      else if( strcmp(name, "linear") == 0 )
      {
         SCIP_VAR** rowvars = SCIPgetVarsLinear(scip, cons);
         SCIP_Real* coefs = SCIPgetValsLinear(scip, cons);
         int size = SCIPgetNVarsLinear(scip, cons);
         if( grid->nrows >= MAXROWS || size < 2 || size > MAXGROUPS
            || (grid->nrows > 0 && size != nchoices)
            || SCIPgetLhsLinear(scip, cons) != 1.0 || SCIPgetRhsLinear(scip, cons) != 1.0 )
            return FALSE;
         nchoices = size;
         for( j = 0; j < size; ++j )
         {
            int idx = variableIndex(grid, rowvars[j]);
            if( idx < 0 || idx == grid->epi || grid->row[idx] >= 0 || coefs[j] != 1.0 )
               return FALSE;
            grid->row[idx] = grid->nrows;
         }
         ++grid->nrows;
      }
      else
         return FALSE;
   }
   if( objcons == NULL || grid->nrows < 2 || grid->nvars - 1 != grid->nrows * nchoices )
      return FALSE;
   for( i = 0; i < grid->nvars; ++i )
      if( i != grid->epi && grid->row[i] < 0 )
         return FALSE;
   if( !polynomial(grid, SCIPgetExprNonlinear(objcons), 0, 1) || grid->linear[grid->epi] != -1 )
      return FALSE;

   /* A positive pair identifies one group. Every group must be a complete
    * clique containing exactly one variable from every assignment row. */
   for( i = 0; i < grid->nvars; ++i )
   {
      int count;
      if( i == grid->epi || grid->group[i] >= 0 )
         continue;
      g = grid->ngroups;
      if( g >= nchoices )
         return FALSE;
      for( j = 0; j < grid->nrows; ++j )
         grid->choices[g * grid->nrows + j] = -1;
      count = 0;
      for( j = 0; j < grid->nvars; ++j )
      {
         int row;
         if( j == grid->epi || (j != i && pairValue(grid, i, j) <= 0) )
            continue;
         row = grid->row[j];
         if( grid->group[j] >= 0 || grid->choices[g * grid->nrows + row] >= 0 )
            return FALSE;
         grid->group[j] = g;
         grid->choices[g * grid->nrows + row] = j;
         ++count;
      }
      if( count != grid->nrows )
         return FALSE;
      ++grid->ngroups;
   }
   if( grid->ngroups != nchoices )
      return FALSE;
   for( i = 0; i < grid->nvars; ++i )
      for( j = i + 1; j < grid->nvars; ++j )
         if( i != grid->epi && j != grid->epi
            && ((grid->group[i] == grid->group[j]) ? pairValue(grid, i, j) <= 0 : pairValue(grid, i, j) != 0) )
            return FALSE;

   for( g = 0; g < grid->ngroups; ++g )
   {
      int* choices = &grid->choices[g * grid->nrows];
      int64_t low = EXACTLIMIT;
      int64_t high = 0;
      int endpoint = 0;
      grid->c[g] = grid->linear[choices[0]];
      for( i = 0; i < grid->nrows; ++i )
      {
         if( grid->linear[choices[i]] != grid->c[g] )
            return FALSE;
         for( j = i + 1; j < grid->nrows; ++j )
         {
            int64_t weight = pairValue(grid, choices[i], choices[j]);
            if( weight < low )
               low = weight;
            if( weight > high )
            {
               high = weight;
               endpoint = i;
            }
         }
      }
      if( grid->nrows == 2 )
      {
         grid->a[g] = 0;
         grid->b[g] = low;
      }
      else
      {
         if( (high - low) % (grid->nrows - 2) != 0 )
            return FALSE;
         grid->a[g] = (high - low) / (grid->nrows - 2);
         grid->b[g] = low - grid->a[g];
         if( grid->b[g] < 0 )
            return FALSE;
      }
      if( anchor < 0 && grid->a[g] > 0 )
      {
         int k;
         anchor = g;
         grid->order[0] = endpoint;
         for( i = 0, k = 1; i < grid->nrows; ++i )
            if( i != endpoint )
               grid->order[k++] = i;
         /* At an endpoint, pair weights strictly increase with grid position. */
         for( i = 2; i < grid->nrows; ++i )
         {
            int row = grid->order[i];
            j = i;
            while( j > 1 && pairValue(grid, choices[endpoint], choices[grid->order[j-1]])
               > pairValue(grid, choices[endpoint], choices[row]) )
            {
               grid->order[j] = grid->order[j-1];
               --j;
            }
            grid->order[j] = row;
         }
      }
   }
   if( anchor < 0 )
      for( i = 0; i < grid->nrows; ++i )
         grid->order[i] = i;
   for( g = 0; g < grid->ngroups; ++g )
      for( i = 0; i < grid->nrows; ++i )
         for( j = i + 1; j < grid->nrows; ++j )
         {
            int u = grid->choices[g * grid->nrows + grid->order[i]];
            int v = grid->choices[g * grid->nrows + grid->order[j]];
            int64_t weight;
            if( !exactMul(grid->a[g], j - i, &weight) || !exactAdd(weight, grid->b[g], &weight)
               || pairValue(grid, u, v) != weight )
               return FALSE;
         }
   return TRUE;
}

static SCIP_Bool marginal(const GRID* grid, int g, int k, int64_t* value)
{
   int64_t distance;
   int64_t constant;
   return exactMul(grid->a[g], (int64_t)k * (k + 1) / 2, &distance)
      && exactMul(grid->b[g], k, &constant) && exactAdd(distance, constant, value)
      && exactAdd(*value, grid->c[g], value);
}

static SCIP_Bool construct(GRID* grid, int64_t* objective)
{
   int64_t actual;
   int cursor;
   int i;
   int j;
   int g;
   *objective = grid->constant;
   for( i = 0; i < grid->nrows; ++i )
   {
      int best = -1;
      int64_t bestvalue = EXACTLIMIT;
      for( g = 0; g < grid->ngroups; ++g )
      {
         int64_t value;
         if( !marginal(grid, g, grid->counts[g], &value) )
            return FALSE;
         if( best < 0 || value < bestvalue )
         {
            best = g;
            bestvalue = value;
         }
      }
      ++grid->counts[best];
      if( !exactAdd(*objective, bestvalue, objective) )
         return FALSE;
   }
   cursor = 0;
   for( g = 0; g < grid->ngroups; ++g )
      for( i = 0; i < grid->counts[g]; ++i )
         grid->point[grid->choices[g * grid->nrows + grid->order[cursor++]]] = 1;

   /* Re-evaluate the recognized original polynomial independently of the count
    * calculation, and check the complete original assignment partition. */
   actual = grid->constant;
   for( i = 0; i < grid->nrows; ++i )
   {
      int count = 0;
      for( j = 0; j < grid->nvars; ++j )
         if( grid->row[j] == i )
            count += grid->point[j];
      if( count != 1 )
         return FALSE;
   }
   for( i = 0; i < grid->nvars; ++i )
   {
      if( grid->point[i] == 0 )
         continue;
      if( !exactAdd(actual, grid->linear[i], &actual) )
         return FALSE;
      for( j = i + 1; j < grid->nvars; ++j )
         if( grid->point[j] != 0 && !exactAdd(actual, pairValue(grid, i, j), &actual) )
            return FALSE;
   }
   return actual == *objective;
}

/* Original constraints retain domain information, but legal changes to the
 * transformed model can weaken their assumptions. Verify the actual live
 * assignment rows and epigraph before publishing the original-source proof. */
static SCIP_RETCODE liveModelMatches(SCIP* scip, const GRID* source, SCIP_VAR** transformed,
   SCIP_Bool* matches)
{
   GRID live;
   SCIP_RETCODE retcode = SCIP_OKAY;
   int i;
   *matches = FALSE;
   memset(&live, 0, sizeof(live));
   live.vars = transformed;
   live.nvars = source->nvars;
   live.epi = source->epi;
   SCIP_CALL( SCIPallocClearBufferArray(scip, &live.pairs, live.nvars * live.nvars) );
   for( i = 0; i < SCIPgetNOrigConss(scip); ++i )
   {
      SCIP_CONS* originalcons = SCIPgetOrigConss(scip)[i];
      SCIP_CONS* livecons;
      const char* name = SCIPconshdlrGetName(SCIPconsGetHdlr(originalcons));
      SCIP_CALL_TERMINATE( retcode, SCIPgetTransformedCons(scip, originalcons, &livecons), CLEANUP );
      if( livecons == NULL || SCIPconsIsDeleted(livecons) || !SCIPconsIsActive(livecons)
         || !SCIPconsIsEnabled(livecons) || !SCIPconsIsChecked(livecons) || !SCIPconsIsEnforced(livecons)
         || SCIPconsIsLocal(livecons) || SCIPconsIsModifiable(livecons)
         || strcmp(name, SCIPconshdlrGetName(SCIPconsGetHdlr(livecons))) != 0 )
         goto CLEANUP;
      if( strcmp(name, "linear") == 0 )
      {
         SCIP_VAR** originalvars = SCIPgetVarsLinear(scip, originalcons);
         SCIP_VAR** livevars = SCIPgetVarsLinear(scip, livecons);
         SCIP_Real* livecoefs = SCIPgetValsLinear(scip, livecons);
         int size = SCIPgetNVarsLinear(scip, originalcons);
         int j;
         if( SCIPgetNVarsLinear(scip, livecons) != size
            || SCIPgetLhsLinear(scip, livecons) != 1.0 || SCIPgetRhsLinear(scip, livecons) != 1.0 )
            goto CLEANUP;
         for( j = 0; j < size; ++j )
         {
            int index = variableIndex(source, originalvars[j]);
            int occurrences = 0;
            int k;
            for( k = 0; k < size; ++k )
            {
               if( livecoefs[k] != 1.0 )
                  goto CLEANUP;
               if( livevars[k] == transformed[index] )
                  ++occurrences;
            }
            if( occurrences != 1 )
               goto CLEANUP;
         }
      }
      else
      {
         if( !SCIPisInfinity(scip, -SCIPgetLhsNonlinear(livecons))
            || SCIPgetRhsNonlinear(livecons) != 0.0
            || !polynomial(&live, SCIPgetExprNonlinear(livecons), 0, 1) )
            goto CLEANUP;
      }
   }
   *matches = live.constant == source->constant
      && memcmp(live.linear, source->linear, (size_t)live.nvars * sizeof(*live.linear)) == 0
      && memcmp(live.pairs, source->pairs, (size_t)live.nvars * live.nvars * sizeof(*live.pairs)) == 0;

CLEANUP:
   SCIPfreeBufferArray(scip, &live.pairs);
   return retcode;
}

static SCIP_DECL_PRESOLCOPY(presolCopyGridcounts)
{
   SCIP_PRESOLDATA* data;
   SCIP_CALL( SCIPincludePresolGridcounts(scip) );
   data = SCIPpresolGetData(SCIPfindPresol(scip, PRESOL_NAME));
   data->copied = TRUE;
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLFREE(presolFreeGridcounts)
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);
   SCIPfreeBlockMemory(scip, &data);
   SCIPpresolSetData(presol, NULL);
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(presolExecGridcounts)
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);
   GRID grid;
   SCIP_VAR* transformed[MAXVARS];
   SCIP_SOL* sol = NULL;
   SCIP_SOL* witness;
   SCIP_RETCODE retcode = SCIP_OKAY;
   SCIP_Bool feasible;
   SCIP_Bool stored = FALSE;
   SCIP_Real minimum;
   int64_t objective;
   int i;

   *result = SCIP_DIDNOTRUN;
   if( !data->enabled )
      return SCIP_OKAY;
   if( data->copied || SCIPgetSubscipDepth(scip) > 0 || SCIPisStopped(scip) )
      return SCIP_OKAY;
   if( nrounds != 0 || SCIPgetObjsense(scip) != SCIP_OBJSENSE_MINIMIZE || !SCIPallowStrongDualReds(scip)
      || SCIPgetNActivePricers(scip) > 0 || SCIPgetNActiveBenders(scip) > 0
      || SCIPgetNCliques(scip) > 0 || SCIPgetNFixedVars(scip) > 0
      || SCIPgetNOrigVars(scip) < 5 || SCIPgetNOrigVars(scip) > MAXVARS
      || SCIPgetNOrigConss(scip) < 3 || SCIPgetNOrigConss(scip) > MAXROWS + 1
      || SCIPgetNVars(scip) != SCIPgetNOrigVars(scip)
      || SCIPgetNConss(scip) != SCIPgetNOrigConss(scip) )
      return SCIP_OKAY;
   *result = SCIP_DIDNOTFIND;
   memset(&grid, 0, sizeof(grid));
   grid.vars = SCIPgetOrigVars(scip);
   grid.nvars = SCIPgetNOrigVars(scip);
   SCIP_CALL( SCIPallocClearBufferArray(scip, &grid.pairs, grid.nvars * grid.nvars) );
   if( !recognize(scip, &grid) || !construct(&grid, &objective) )
      goto CLEANUP;
   for( i = 0; i < grid.nvars; ++i )
   {
      SCIP_CALL_TERMINATE( retcode, SCIPgetTransformedVar(scip, grid.vars[i], &transformed[i]), CLEANUP );
      if( SCIPvarGetStatus(transformed[i]) != SCIP_VARSTATUS_LOOSE
         || SCIPvarGetLbGlobal(transformed[i]) != SCIPvarGetLbOriginal(grid.vars[i])
         || SCIPvarGetUbGlobal(transformed[i]) != SCIPvarGetUbOriginal(grid.vars[i])
         /* These native restriction stores are not checked by SCIPcheckSol().
          * This bounded presolver supports only the explicit source model. */
         || SCIPvarGetNVlbs(transformed[i]) > 0 || SCIPvarGetNVubs(transformed[i]) > 0
         || SCIPvarGetNImpls(transformed[i], FALSE) > 0 || SCIPvarGetNImpls(transformed[i], TRUE) > 0
         || SCIPvarGetHolelistOriginal(grid.vars[i]) != NULL
         || SCIPvarGetHolelistGlobal(transformed[i]) != NULL || SCIPvarGetHolelistLocal(transformed[i]) != NULL
         || (i == grid.epi ? SCIPvarGetType(transformed[i]) != SCIP_VARTYPE_CONTINUOUS
               || !isfinite(SCIPvarGetObj(transformed[i])) || SCIPvarGetObj(transformed[i]) <= 0.0
            : SCIPvarGetType(transformed[i]) > SCIP_VARTYPE_INTEGER || SCIPvarGetObj(transformed[i]) != 0.0) )
         goto CLEANUP;
   }
   SCIP_CALL_TERMINATE( retcode, liveModelMatches(scip, &grid, transformed, &feasible), CLEANUP );
   if( !feasible )
      goto CLEANUP;

   {
      SCIP_SOL* candidate = NULL;
      /* A failed constructor may leave partial output that is not safe to free.
       * Take ownership only after successful construction. */
      SCIP_CALL_TERMINATE( retcode, SCIPcreateSol(scip, &candidate, NULL), CLEANUP );
      sol = candidate;
   }
   for( i = 0; i < grid.nvars; ++i )
      SCIP_CALL_TERMINATE( retcode, SCIPsetSolVal(scip, sol, transformed[i], i == grid.epi ? (SCIP_Real)objective : grid.point[i]), CLEANUP );
   SCIP_CALL_TERMINATE( retcode, SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE), CLEANUP );
   if( feasible && !SCIPisStopped(scip) )
      SCIP_CALL_TERMINATE( retcode, SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible), CLEANUP );
   /* Fixing every variable publishes the exact optimum without a tolerance allowance. The exact-optimum
    * exception needs the optimum in transformed units exactly, no stored solution below it minus the
    * objective epsilon, and the checked witness stored as the best solution. */
   minimum = SCIPvarGetObj(transformed[grid.epi]) * (SCIP_Real)objective;
   if( !feasible || SCIPisStopped(scip)
      || fma(SCIPvarGetObj(transformed[grid.epi]), (SCIP_Real)objective, -minimum) != 0.0
      || !SCIPoptimumIncumbentsCompatible(scip, minimum) )
      goto CLEANUP;
   SCIP_CALL_TERMINATE( retcode, SCIPtrySol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored), CLEANUP );
   witness = SCIPoptimumBestWithValues(scip, sol);
   if( SCIPisStopped(scip) || !SCIPoptimumPublicationAllowed(scip, minimum, witness, witness != NULL) )
      goto CLEANUP;
   SCIPverbMessage(scip, SCIP_VERBLEVEL_NORMAL, NULL,
      "gridcounts: certified epigraph optimum %.0f (%d grid positions, %d groups)\n",
      (SCIP_Real)objective, grid.nrows, grid.ngroups);
   for( i = 0; i < grid.nvars; ++i )
   {
      SCIP_Bool fixed;
      SCIP_Bool infeasible;
      SCIP_CALL_TERMINATE( retcode, SCIPfixVar(scip, transformed[i], i == grid.epi ? (SCIP_Real)objective : grid.point[i],
         &infeasible, &fixed), CLEANUP );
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
   if( sol != NULL )
   {
      SCIP_RETCODE freecode = SCIPfreeSol(scip, &sol);
      if( retcode == SCIP_OKAY )
         retcode = freecode;
   }
   SCIPfreeBufferArray(scip, &grid.pairs);
   return retcode;
}

SCIP_RETCODE SCIPincludePresolGridcounts(SCIP* scip)
{
   SCIP_PRESOLDATA* data;
   SCIP_PRESOL* presol;
   SCIP_CALL( SCIPallocBlockMemory(scip, &data) );
   data->copied = FALSE;
   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, PRESOL_NAME,
      "exact ordered-grid assignment clique count allocation", 100000000, 1,
      SCIP_PRESOLTIMING_FAST, presolExecGridcounts, data) );
   SCIP_CALL( SCIPsetPresolCopy(scip, presol, presolCopyGridcounts) );
   SCIP_CALL( SCIPsetPresolFree(scip, presol, presolFreeGridcounts) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/gridcounts/enabled",
      "enable exact ordered-grid assignment clique reduction", &data->enabled, FALSE, TRUE, NULL, NULL) );
   return SCIP_OKAY;
}
