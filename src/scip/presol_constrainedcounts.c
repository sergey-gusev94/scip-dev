/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */

/**@file presol_constrainedcounts.c
 * @brief exact bounded count optimization for complete ordered assignment cliques
 *
 * With k selected integer positions r_1 < ... < r_k, r_j-r_i >= j-i.
 * A nondecreasing distance profile therefore gives the lower bound
 * B_g(k) = sum_{d=1}^{k-1} (k-d) p_g(d), including signed profiles.
 * A Monge linear cost matrix is minimized, at fixed group counts, by assigning
 * sorted items to consecutive groups. Those same blocks attain all B_g(k).
 * Count-only affine rows are invariant under this replacement. Hence a complete
 * count search proves an original optimum. No convexity of B_g is assumed.
 *
 * This bounded source recognizer admits integer coefficients, complete nonzero
 * pair cliques and one objective epigraph. Unsupported models remain untouched.
 * It deliberately requires a quota or a genuinely nonuniform Monge unary cost.
 */

#include "scip/presol_constrainedcounts.h"
#include "scip/scip.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"

#include <stdint.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>

#define CC_NAME "constrainedcounts"
#define CC_COLS 513
#define CC_ITEMS 64
#define CC_GROUPS 8
#define CC_ROWS 96
#define CC_QUOTAS 32
#define CC_LIMIT INT64_C(1099511627776)
#define CC_WORK 500000
#define CC_VECTORS 20000
#define CC_INTERVAL_STATES 100000
#define CC_INTERVAL_WORK 5000000
#define CC_INTERVAL_HASH 262144
#define CC_OPEN_STARTS 2

struct SCIP_PresolData
{
   SCIP_Bool enabled;
};

typedef struct
{
   int64_t a[CC_GROUPS];
   int64_t lhs;
   int64_t rhs;
   SCIP_Bool haslhs;
   SCIP_Bool hasrhs;
} COUNTROW;

typedef struct
{
   SCIP* scip;
   SCIP_VAR** vars;
   int ncols;
   int epi;
   int nitems;
   int ngroups;
   int nquotas;
   int work;
   int vectors;
   int intervalwork;
   int intervalstates;
   int group[CC_COLS];
   int item[CC_COLS];
   int choice[CC_GROUPS][CC_ITEMS];
   int order[CC_ITEMS];
   int grouporder[CC_GROUPS];
   int lower[CC_GROUPS];
   int upper[CC_GROUPS];
   int count[CC_GROUPS];
   int winner[CC_GROUPS];
   int point[CC_COLS];
   int64_t linear[CC_COLS];
   int64_t objective[CC_COLS]; /* linear objective outside the epigraph row */
   int64_t constant;
   int64_t best;
   int64_t epivalue;
   int64_t pair[CC_COLS][CC_COLS];
   int64_t profile[CC_GROUPS][CC_ITEMS];
   int64_t block[CC_GROUPS][CC_ITEMS+1];
   int64_t prefix[CC_GROUPS][CC_ITEMS+1];
   COUNTROW quota[CC_QUOTAS];
   SCIP_Bool found;
   SCIP_Bool coupled;
   SCIP_Bool intervaldp;
} COUNTMODEL;

/* The absolute bound includes intermediate operations, not just stored output. */
static SCIP_Bool addExact(int64_t a, int64_t b, int64_t* out)
{
   if( (b >= 0 && a > CC_LIMIT-b) || (b < 0 && a < -CC_LIMIT-b) )
      return FALSE;
   *out = a+b;
   return TRUE;
}

static SCIP_Bool multiplyExact(int64_t a, int64_t b, int64_t* out)
{
   if( a != 0 && b != 0 && llabs(a) > CC_LIMIT/llabs(b) )
      return FALSE;
   *out = a*b;
   return TRUE;
}

static SCIP_Bool toInteger(SCIP_Real value, int64_t* out)
{
   if( !isfinite(value) || fabs(value) > (SCIP_Real)CC_LIMIT || value != trunc(value) )
      return FALSE;
   *out = (int64_t)value;
   return TRUE;
}

static SCIP_Bool charge(COUNTMODEL* model)
{
   ++model->work;
   return model->work <= CC_WORK && ((model->work & 255) != 0 || !SCIPisStopped(model->scip));
}

static int column(const COUNTMODEL* model, SCIP_VAR* var)
{
   int j;
   for( j = 0; j < model->ncols; ++j )
      if( model->vars[j] == var )
         return j;
   return -1;
}

/* Read one everywhere-defined monomial without allowing an unsupported child
 * to disappear under a zero multiplier. Products of sums decline. */
static SCIP_Bool readMonomial(COUNTMODEL* model, SCIP_EXPR* expr, int depth,
   int64_t* coefficient, int indices[2], int* degree)
{
   const char* name;
   int n;
   int j;
   if( depth > 64 || !charge(model) )
      return FALSE;
   name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
   n = SCIPexprGetNChildren(expr);
   *coefficient = 1;
   *degree = 0;
   if( strcmp(name, "var") == 0 )
   {
      indices[0] = column(model, SCIPgetVarExprVar(expr));
      *degree = 1;
      return indices[0] >= 0;
   }
   if( strcmp(name, "val") == 0 )
      return toInteger(SCIPgetValueExprValue(expr), coefficient);
   if( strcmp(name, "pow") == 0 )
   {
      SCIP_Real exponent = SCIPgetExponentExprPow(expr);
      if( n != 1 || (exponent != 1.0 && exponent != 2.0)
         || !readMonomial(model, SCIPexprGetChildren(expr)[0], depth+1, coefficient, indices, degree) )
         return FALSE;
      if( exponent == 2.0 )
      {
         if( *degree > 1 || !multiplyExact(*coefficient, *coefficient, coefficient) )
            return FALSE;
         if( *degree == 1 ) indices[1] = indices[0];
         *degree *= 2;
      }
      return TRUE;
   }
   if( strcmp(name, "sum") == 0 && n == 1 && SCIPgetConstantExprSum(expr) == 0.0 )
   {
      int64_t scale;
      return toInteger(SCIPgetCoefsExprSum(expr)[0], &scale)
         && readMonomial(model, SCIPexprGetChildren(expr)[0], depth+1, coefficient, indices, degree)
         && multiplyExact(scale, *coefficient, coefficient);
   }
   if( strcmp(name, "prod") != 0 || !toInteger(SCIPgetCoefExprProduct(expr), coefficient) )
      return FALSE;
   for( j = 0; j < n; ++j )
   {
      int childindices[2];
      int childdegree;
      int64_t childcoefficient;
      int k;
      if( !readMonomial(model, SCIPexprGetChildren(expr)[j], depth+1,
            &childcoefficient, childindices, &childdegree)
         || *degree+childdegree > 2 || !multiplyExact(*coefficient, childcoefficient, coefficient) )
         return FALSE;
      for( k = 0; k < childdegree; ++k )
         indices[(*degree)++] = childindices[k];
   }
   return TRUE;
}

static SCIP_Bool readPolynomial(COUNTMODEL* model, SCIP_EXPR* expr, int depth, int64_t scale)
{
   int indices[2];
   int degree;
   int64_t coefficient;
   if( depth > 64 || !charge(model) )
      return FALSE;
   if( strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(expr)), "sum") == 0 )
   {
      int j;
      if( !toInteger(SCIPgetConstantExprSum(expr), &coefficient)
         || !multiplyExact(coefficient, scale, &coefficient)
         || !addExact(model->constant, coefficient, &model->constant) )
         return FALSE;
      for( j = 0; j < SCIPexprGetNChildren(expr); ++j )
         if( !toInteger(SCIPgetCoefsExprSum(expr)[j], &coefficient)
            || !multiplyExact(coefficient, scale, &coefficient)
            || !readPolynomial(model, SCIPexprGetChildren(expr)[j], depth+1, coefficient) )
            return FALSE;
      return TRUE;
   }
   if( !readMonomial(model, expr, depth+1, &coefficient, indices, &degree)
      || !multiplyExact(coefficient, scale, &coefficient) )
      return FALSE;
   if( degree == 0 )
      return addExact(model->constant, coefficient, &model->constant);
   if( degree == 1 || indices[0] == indices[1] )
   {
      if( degree == 2 && indices[0] == model->epi )
         return FALSE;
      return addExact(model->linear[indices[0]], coefficient, &model->linear[indices[0]]);
   }
   if( indices[0] == model->epi || indices[1] == model->epi )
      return FALSE;
   if( !addExact(model->pair[indices[0]][indices[1]], coefficient, &coefficient) )
      return FALSE;
   model->pair[indices[0]][indices[1]] = coefficient;
   model->pair[indices[1]][indices[0]] = coefficient;
   return TRUE;
}

static SCIP_Bool linearRow(COUNTMODEL* model, SCIP_CONS* cons, int64_t values[CC_COLS])
{
   SCIP_VAR** vars = SCIPgetVarsLinear(model->scip, cons);
   SCIP_Real* coefs = SCIPgetValsLinear(model->scip, cons);
   int n = SCIPgetNVarsLinear(model->scip, cons);
   int j;
   memset(values, 0, sizeof(int64_t)*CC_COLS);
   for( j = 0; j < n; ++j )
   {
      int c = column(model, vars[j]);
      int64_t a;
      if( c < 0 || c == model->epi || !toInteger(coefs[j], &a) || !addExact(values[c], a, &values[c]) )
         return FALSE;
   }
   return TRUE;
}

static SCIP_Bool identifyGroups(COUNTMODEL* model)
{
   int i;
   int j;
   int sizes[CC_GROUPS] = {0};
   for( i = 0; i < model->ncols; ++i )
      model->group[i] = model->item[i] = -1;
   for( i = 0; i < model->ncols; ++i )
   {
      int queue[CC_COLS];
      int head = 0;
      int tail = 1;
      int g;
      if( i == model->epi || model->group[i] >= 0 )
         continue;
      if( model->ngroups == CC_GROUPS )
         return FALSE;
      g = model->ngroups++;
      queue[0] = i;
      model->group[i] = g;
      while( head < tail )
      {
         int u = queue[head++];
         ++sizes[g];
         for( j = 0; j < model->ncols; ++j )
            if( j != model->epi && model->pair[u][j] != 0 && model->group[j] < 0 )
            {
               model->group[j] = g;
               queue[tail++] = j;
            }
      }
   }
   if( model->ngroups < 2 )
      return FALSE;
   model->nitems = sizes[0];
   if( model->nitems < 3 || model->nitems > CC_ITEMS )
      return FALSE;
   for( i = 0; i < model->ngroups; ++i )
      if( sizes[i] != model->nitems )
         return FALSE;
   for( i = 0; i < model->ncols; ++i )
      for( j = i+1; j < model->ncols; ++j )
         if( i != model->epi && j != model->epi
            && ((model->group[i] == model->group[j]) != (model->pair[i][j] != 0)) )
            return FALSE;
   return TRUE;
}

/* Increasing profiles identify their endpoint from the unique largest edge.
 * All reconstructed pair coefficients are checked afterwards. */
static SCIP_Bool identifyOrder(COUNTMODEL* model)
{
   int g;
   for( g = 0; g < model->ngroups; ++g )
   {
      int endpoint = 0;
      int i;
      int j;
      int64_t largest = -CC_LIMIT;
      SCIP_Bool valid = TRUE;
      for( i = 0; i < model->nitems; ++i )
         for( j = i+1; j < model->nitems; ++j )
            if( model->pair[model->choice[g][i]][model->choice[g][j]] > largest )
            {
               largest = model->pair[model->choice[g][i]][model->choice[g][j]];
               endpoint = i;
            }
      model->order[0] = endpoint;
      for( i = 0, j = 1; i < model->nitems; ++i )
         if( i != endpoint )
            model->order[j++] = i;
      for( i = 2; i < model->nitems; ++i )
      {
         int pos = model->order[i];
         j = i;
         while( j > 1 && model->pair[model->choice[g][endpoint]][model->choice[g][model->order[j-1]]]
            > model->pair[model->choice[g][endpoint]][model->choice[g][pos]] )
         {
            model->order[j] = model->order[j-1];
            --j;
         }
         model->order[j] = pos;
      }
      for( i = 2; i < model->nitems; ++i )
         if( model->pair[model->choice[g][endpoint]][model->choice[g][model->order[i-1]]]
            >= model->pair[model->choice[g][endpoint]][model->choice[g][model->order[i]]] )
            valid = FALSE;
      if( valid )
      {
         int h;
         for( h = 0; h < model->ngroups && valid; ++h )
         {
            for( i = 1; i < model->nitems; ++i )
            {
               model->profile[h][i] = model->pair[model->choice[h][model->order[0]]]
                  [model->choice[h][model->order[i]]];
               if( i > 1 && model->profile[h][i] < model->profile[h][i-1] )
                  valid = FALSE;
            }
            for( i = 0; i < model->nitems && valid; ++i )
               for( j = i+1; j < model->nitems; ++j )
                  if( model->pair[model->choice[h][model->order[i]]][model->choice[h][model->order[j]]]
                     != model->profile[h][j-i] )
                     valid = FALSE;
         }
         if( valid )
            return TRUE;
      }
   }
   return FALSE;
}

static SCIP_Bool unaryCosts(COUNTMODEL* model, SCIP_Bool* nonuniform)
{
   int64_t slopes[CC_GROUPS];
   int i;
   int g;
   *nonuniform = FALSE;
   for( g = 0; g < model->ngroups; ++g )
   {
      int first = model->choice[g][model->order[0]];
      int last = model->choice[g][model->order[model->nitems-1]];
      if( !addExact(model->linear[last], -model->linear[first], &slopes[g]) )
         return FALSE;
      model->grouporder[g] = g;
      model->prefix[g][0] = 0;
      for( i = 0; i < model->nitems; ++i )
      {
         int64_t difference;
         int64_t initial;
         int v = model->choice[g][model->order[i]];
         int base = model->choice[0][model->order[i]];
         if( !addExact(model->prefix[g][i], model->linear[v], &model->prefix[g][i+1])
            || !addExact(model->linear[v], -model->linear[base], &difference)
            || !addExact(model->linear[first], -model->linear[model->choice[0][model->order[0]]], &initial) )
            return FALSE;
         if( difference != initial )
            *nonuniform = TRUE;
      }
      for( i = 0; i <= model->nitems; ++i )
      {
         int d;
         model->block[g][i] = 0;
         for( d = 1; d < i; ++d )
         {
            int64_t term;
            if( !multiplyExact(i-d, model->profile[g][d], &term)
               || !addExact(model->block[g][i], term, &model->block[g][i]) )
               return FALSE;
         }
      }
   }
   for( g = 1; g < model->ngroups; ++g )
   {
      int group = model->grouporder[g];
      int j = g;
      while( j > 0 && slopes[model->grouporder[j-1]] < slopes[group] )
      {
         model->grouporder[j] = model->grouporder[j-1];
         --j;
      }
      model->grouporder[j] = group;
   }
   for( i = 0; i+1 < model->nitems; ++i )
      for( g = 0; g+1 < model->ngroups; ++g )
      {
         int left = model->grouporder[g];
         int right = model->grouporder[g+1];
         int64_t aligned;
         int64_t crossed;
         if( !addExact(model->linear[model->choice[left][model->order[i]]],
               model->linear[model->choice[right][model->order[i+1]]], &aligned)
            || !addExact(model->linear[model->choice[right][model->order[i]]],
               model->linear[model->choice[left][model->order[i+1]]], &crossed) || aligned > crossed )
            return FALSE;
      }
   return TRUE;
}

static int64_t floorQuotient(int64_t numerator, int64_t denominator)
{
   int64_t result = numerator/denominator;
   return result - (numerator%denominator < 0);
}

static int64_t ceilQuotient(int64_t numerator, int64_t denominator)
{
   return -floorQuotient(-numerator, denominator);
}

static SCIP_Bool addQuota(COUNTMODEL* model, SCIP_CONS* cons, const int64_t values[CC_COLS])
{
   COUNTROW row;
   int64_t potential = 0;
   int64_t common;
   int64_t change;
   int i;
   int g;
   int modes = 0;
   int nonzero = 0;
   int target = -1;
   memset(&row, 0, sizeof(row));
   for( g = 0; g < model->ngroups; ++g )
      row.a[g] = values[model->choice[g][0]];
   for( i = 0; i < model->nitems; ++i )
   {
      int64_t p;
      if( !addExact(values[model->choice[0][i]], -row.a[0], &p)
         || !addExact(potential, p, &potential) )
         return FALSE;
      for( g = 0; g < model->ngroups; ++g )
      {
         int64_t expected;
         if( !addExact(p, row.a[g], &expected) || values[model->choice[g][i]] != expected )
            return FALSE;
      }
   }
   row.haslhs = !SCIPisInfinity(model->scip, -SCIPgetLhsLinear(model->scip, cons));
   row.hasrhs = !SCIPisInfinity(model->scip, SCIPgetRhsLinear(model->scip, cons));
   if( (row.haslhs && (!toInteger(SCIPgetLhsLinear(model->scip, cons), &row.lhs)
         || !addExact(row.lhs, -potential, &row.lhs)))
      || (row.hasrhs && (!toInteger(SCIPgetRhsLinear(model->scip, cons), &row.rhs)
         || !addExact(row.rhs, -potential, &row.rhs))) )
      return FALSE;
   /* Remove the most common group coefficient using sum_g k_g=N. */
   common = row.a[0];
   for( g = 0; g < model->ngroups; ++g )
   {
      int count = 0;
      for( i = 0; i < model->ngroups; ++i )
         count += row.a[i] == row.a[g];
      if( count > modes )
      {
         modes = count;
         common = row.a[g];
      }
   }
   if( !multiplyExact(common, model->nitems, &change)
      || (row.haslhs && !addExact(row.lhs, -change, &row.lhs))
      || (row.hasrhs && !addExact(row.rhs, -change, &row.rhs)) )
      return FALSE;
   for( g = 0; g < model->ngroups; ++g )
   {
      if( !addExact(row.a[g], -common, &row.a[g]) )
         return FALSE;
      if( row.a[g] != 0 )
      {
         ++nonzero;
         target = g;
      }
   }
   if( nonzero == 0 )
      return (!row.haslhs || row.lhs <= 0) && (!row.hasrhs || row.rhs >= 0);
   {
      int64_t smallest = row.a[0];
      int64_t largest = row.a[0];
      for( g = 1; g < model->ngroups; ++g )
      {
         if( row.a[g] < smallest ) smallest = row.a[g];
         if( row.a[g] > largest ) largest = row.a[g];
      }
      if( !multiplyExact(smallest, model->nitems, &smallest)
         || !multiplyExact(largest, model->nitems, &largest) )
         return FALSE;
      /* A row valid on the whole count simplex is not a new count constraint. */
      if( (!row.haslhs || row.lhs <= smallest) && (!row.hasrhs || row.rhs >= largest) )
         return TRUE;
   }
   if( model->nquotas == CC_QUOTAS )
      return FALSE;
   model->quota[model->nquotas++] = row;
   if( nonzero == 1 )
   {
      int64_t lo = 0;
      int64_t hi = model->nitems;
      int64_t a = row.a[target];
      if( a > 0 )
      {
         if( row.haslhs ) lo = ceilQuotient(row.lhs, a);
         if( row.hasrhs ) hi = floorQuotient(row.rhs, a);
      }
      else
      {
         if( row.hasrhs ) lo = ceilQuotient(-row.rhs, -a);
         if( row.haslhs ) hi = floorQuotient(-row.lhs, -a);
      }
      if( lo > model->upper[target] || hi < model->lower[target] )
         return FALSE;
      if( lo > model->lower[target] ) model->lower[target] = (int)lo;
      if( hi < model->upper[target] ) model->upper[target] = (int)hi;
   }
   else
      model->coupled = TRUE;
   return TRUE;
}

static SCIP_Bool recognize(COUNTMODEL* model)
{
   SCIP_CONS** conss = SCIPgetOrigConss(model->scip);
   SCIP_CONS* objective = NULL;
   SCIP_Bool assignment[CC_ROWS] = {FALSE};
   SCIP_Bool nonuniform;
   int ncons = SCIPgetNOrigConss(model->scip);
   int i;
   int j;
   int assigned = 0;
   model->epi = -1;
   for( i = 0; i < model->ncols; ++i )
   {
      SCIP_VAR* var = model->vars[i];
      if( SCIPvarGetType(var) == SCIP_VARTYPE_CONTINUOUS )
      {
         if( model->epi >= 0 || SCIPvarGetObj(var) != 1.0
            || !SCIPisInfinity(model->scip, -SCIPvarGetLbOriginal(var))
            || !SCIPisInfinity(model->scip, SCIPvarGetUbOriginal(var)) )
            return FALSE;
         model->epi = i;
      }
      else if( !SCIPvarIsIntegral(var) || !toInteger(SCIPvarGetObj(var), &model->objective[i])
         || SCIPvarGetLbOriginal(var) != 0.0 || SCIPvarGetUbOriginal(var) != 1.0 )
         return FALSE;
   }
   if( model->epi < 0 )
      return FALSE;
   for( i = 0; i < ncons; ++i )
   {
      SCIP_CONS* cons = conss[i];
      const char* name = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      if( SCIPconsIsLocal(cons) || SCIPconsIsModifiable(cons)
         || !SCIPconsIsChecked(cons) || !SCIPconsIsEnforced(cons) )
         return FALSE;
      if( strcmp(name, "nonlinear") == 0 )
      {
         if( objective != NULL || !SCIPisInfinity(model->scip, -SCIPgetLhsNonlinear(cons))
            || SCIPgetRhsNonlinear(cons) != 0.0 )
            return FALSE;
         objective = cons;
      }
      else if( strcmp(name, "linear") != 0 )
         return FALSE;
   }
   if( objective == NULL || !readPolynomial(model, SCIPgetExprNonlinear(objective), 0, 1)
      || model->linear[model->epi] != -1 )
      return FALSE;
   for( i = 0; i < model->ncols; ++i )
      if( i != model->epi && !addExact(model->linear[i], model->objective[i], &model->linear[i]) )
         return FALSE;
   if( !identifyGroups(model) ) return FALSE;
   for( i = 0; i < model->ngroups; ++i )
   {
      model->lower[i] = 0;
      model->upper[i] = model->nitems;
      for( j = 0; j < model->nitems; ++j )
         model->choice[i][j] = -1;
   }
   for( i = 0; i < ncons; ++i )
   {
      int64_t values[CC_COLS];
      int candidate[CC_GROUPS];
      int size = 0;
      SCIP_Bool isassignment = TRUE;
      int g;
      if( conss[i] == objective ) continue;
      if( !linearRow(model, conss[i], values) ) return FALSE;
      if( SCIPgetLhsLinear(model->scip, conss[i]) != 1.0 || SCIPgetRhsLinear(model->scip, conss[i]) != 1.0 )
         continue;
      for( g = 0; g < model->ngroups; ++g ) candidate[g] = -1;
      for( j = 0; j < model->ncols; ++j )
         if( values[j] != 0 )
         {
            ++size;
            g = model->group[j];
            if( g < 0 || values[j] != 1 || candidate[g] >= 0 || model->item[j] >= 0 )
               isassignment = FALSE;
            else candidate[g] = j;
         }
      if( !isassignment || size != model->ngroups ) continue;
      if( assigned == model->nitems ) return FALSE;
      for( g = 0; g < model->ngroups; ++g )
      {
         if( candidate[g] < 0 ) return FALSE;
         model->item[candidate[g]] = assigned;
         model->choice[g][assigned] = candidate[g];
      }
      assignment[i] = TRUE;
      ++assigned;
   }
   if( assigned != model->nitems || !identifyOrder(model) || !unaryCosts(model, &nonuniform) )
      return FALSE;
   for( i = 0; i < ncons; ++i )
      if( conss[i] != objective && !assignment[i] )
      {
         int64_t values[CC_COLS];
         if( !linearRow(model, conss[i], values) || !addQuota(model, conss[i], values) )
            return FALSE;
      }
   return nonuniform || model->nquotas > 0;
}

static SCIP_Bool blockCost(COUNTMODEL* model, int group, int start, int count, int64_t* value)
{
   return addExact(model->prefix[group][start+count], -model->prefix[group][start], value)
      && addExact(*value, model->block[group][count], value);
}

static SCIP_Bool quotasSatisfied(COUNTMODEL* model, SCIP_Bool* satisfied)
{
   int r;
   *satisfied = TRUE;
   for( r = 0; r < model->nquotas; ++r )
   {
      int64_t value = 0;
      int g;
      for( g = 0; g < model->ngroups; ++g )
      {
         int64_t term;
         if( !multiplyExact(model->quota[r].a[g], model->count[g], &term) || !addExact(value, term, &value) )
            return FALSE;
      }
      if( (model->quota[r].haslhs && value < model->quota[r].lhs)
         || (model->quota[r].hasrhs && value > model->quota[r].rhs) )
         *satisfied = FALSE;
   }
   return TRUE;
}

static SCIP_Bool enumerateCounts(COUNTMODEL* model, int level, int assigned, int64_t value)
{
   int g;
   int k;
   if( !charge(model) ) return FALSE;
   if( level == model->ngroups )
   {
      SCIP_Bool satisfied;
      if( assigned != model->nitems ) return TRUE;
      if( ++model->vectors > CC_VECTORS || !quotasSatisfied(model, &satisfied) ) return FALSE;
      if( satisfied && (!model->found || value < model->best) )
      {
         model->found = TRUE;
         model->best = value;
         memcpy(model->winner, model->count, sizeof(model->winner));
      }
      return TRUE;
   }
   g = model->grouporder[level];
   for( k = model->lower[g]; k <= model->upper[g] && assigned+k <= model->nitems; ++k )
   {
      int64_t cost;
      int64_t next;
      if( !blockCost(model, g, assigned, k, &cost) || !addExact(value, cost, &next) ) return FALSE;
      model->count[g] = k;
      if( !enumerateCounts(model, level+1, assigned+k, next) ) return FALSE;
   }
   return TRUE;
}

static SCIP_Bool dynamicCounts(COUNTMODEL* model)
{
   int64_t values[CC_GROUPS+1][CC_ITEMS+1];
   SCIP_Bool reached[CC_GROUPS+1][CC_ITEMS+1] = {{FALSE}};
   int last[CC_GROUPS+1][CC_ITEMS+1];
   int level;
   int t;
   reached[0][0] = TRUE;
   values[0][0] = model->constant;
   for( level = 0; level < model->ngroups; ++level )
   {
      int g = model->grouporder[level];
      for( t = 0; t <= model->nitems; ++t )
         if( reached[level][t] )
         {
            int k;
            for( k = model->lower[g]; k <= model->upper[g] && t+k <= model->nitems; ++k )
            {
               int64_t cost;
               int64_t next;
               if( !charge(model) || !blockCost(model, g, t, k, &cost) || !addExact(values[level][t], cost, &next) )
                  return FALSE;
               if( !reached[level+1][t+k] || next < values[level+1][t+k] )
               {
                  reached[level+1][t+k] = TRUE;
                  values[level+1][t+k] = next;
                  last[level+1][t+k] = k;
               }
            }
         }
   }
   if( !reached[model->ngroups][model->nitems] ) return FALSE;
   model->best = values[model->ngroups][model->nitems];
   t = model->nitems;
   for( level = model->ngroups; level > 0; --level )
   {
      int k = last[level][t];
      model->winner[model->grouporder[level-1]] = k;
      model->count[model->grouporder[level-1]] = k;
      t -= k;
   }
   model->found = TRUE;
   return TRUE;
}

/* A two-level coefficient row is an interval quota after removing base*N.
 * Trying both levels also recognizes a contiguous complement. */
typedef struct
{
   int start;
   int end;
   int lower;
   int upper;
} COUNTINTERVAL;

typedef struct
{
   uint32_t key;
   uint64_t history;
   int64_t value;
   unsigned char used;
   unsigned char prefix[CC_OPEN_STARTS];
} INTERVALSTATE;

static SCIP_Bool classifyInterval(COUNTMODEL* model, const COUNTROW* row, COUNTINTERVAL* interval)
{
   int64_t levels[2];
   int nlevels = 0;
   int g;
   int trial;
   for( g = 0; g < model->ngroups; ++g )
   {
      int64_t a = row->a[model->grouporder[g]];
      if( nlevels == 0 || a != levels[0] )
      {
         if( nlevels == 2 && a != levels[1] ) return FALSE;
         if( nlevels < 2 ) levels[nlevels++] = a;
      }
   }
   if( nlevels != 2 ) return FALSE;
   /* Prefer a prefix interval when both a set and its complement are
    * intervals: S_0 is known and consumes no saved-start coordinate. */
   for( trial = 1; trial >= 0; --trial )
   {
      int64_t base = levels[trial];
      int64_t delta;
      int64_t offset;
      int64_t lhs = 0;
      int64_t rhs = 0;
      int64_t lo = 0;
      int64_t hi = model->nitems;
      int first = -1;
      int last = -1;
      SCIP_Bool gap = FALSE;
      SCIP_Bool contiguous = TRUE;
      for( g = 0; g < model->ngroups; ++g )
      {
         if( row->a[model->grouporder[g]] == base )
         {
            if( first >= 0 ) gap = TRUE;
         }
         else
         {
            if( gap ) contiguous = FALSE;
            if( first < 0 ) first = g;
            last = g;
         }
      }
      if( !contiguous || first < 0 ) continue;
      if( !addExact(levels[1-trial], -base, &delta) || !multiplyExact(base, model->nitems, &offset)
         || (row->haslhs && !addExact(row->lhs, -offset, &lhs))
         || (row->hasrhs && !addExact(row->rhs, -offset, &rhs)) ) return FALSE;
      if( delta > 0 )
      {
         if( row->haslhs ) lo = ceilQuotient(lhs, delta);
         if( row->hasrhs ) hi = floorQuotient(rhs, delta);
      }
      else
      {
         if( row->hasrhs ) lo = ceilQuotient(-rhs, -delta);
         if( row->haslhs ) hi = floorQuotient(-lhs, -delta);
      }
      interval->start = first;
      interval->end = last;
      interval->lower = lo < 0 ? 0 : (lo > model->nitems ? model->nitems+1 : (int)lo);
      interval->upper = hi > model->nitems ? model->nitems : (hi < 0 ? -1 : (int)hi);
      return TRUE;
   }
   return FALSE;
}

static SCIP_Bool intervalCharge(COUNTMODEL* model)
{
   ++model->intervalwork;
   return model->intervalwork <= CC_INTERVAL_WORK
      && ((model->intervalwork & 255) != 0 || !SCIPisStopped(model->scip));
}

/* Frontier equality means equal future feasible continuations and costs.
 * Keep only used total and S_start for each still-open nonzero start. The
 * chosen count history needs 7 bits/group and avoids retaining all layers. */
static SCIP_Bool intervalCounts(COUNTMODEL* model, SCIP_Bool* applicable)
{
   COUNTINTERVAL interval[CC_QUOTAS];
   int starts[CC_GROUPS+1][CC_OPEN_STARTS];
   int nstarts[CC_GROUPS+1] = {0};
   INTERVALSTATE* frontier = NULL;
   INTERVALSTATE* next = NULL;
   int* table = NULL;
   int nfrontier = 1;
   int level;
   int r;
   SCIP_Bool complete = FALSE;
   *applicable = FALSE;
   for( r = 0; r < model->nquotas; ++r )
      if( !classifyInterval(model, &model->quota[r], &interval[r]) ) return FALSE;
   for( level = 0; level <= model->ngroups; ++level )
   {
      int start;
      for( start = 1; start < level; ++start )
      {
         SCIP_Bool needed = FALSE;
         for( r = 0; r < model->nquotas; ++r )
            if( interval[r].start == start && interval[r].end >= level ) needed = TRUE;
         if( needed )
         {
            if( nstarts[level] == CC_OPEN_STARTS ) return FALSE;
            starts[level][nstarts[level]++] = start;
         }
      }
   }
   *applicable = TRUE;
   frontier = (INTERVALSTATE*)calloc(CC_INTERVAL_STATES, sizeof(*frontier));
   next = (INTERVALSTATE*)malloc(CC_INTERVAL_STATES*sizeof(*next));
   table = (int*)malloc(CC_INTERVAL_HASH*sizeof(*table));
   if( frontier == NULL || next == NULL || table == NULL ) goto FINISH;
   frontier[0].value = model->constant;
   for( level = 0; level < model->ngroups; ++level )
   {
      int nnext = 0;
      int index;
      int group = model->grouporder[level];
      memset(table, 0, CC_INTERVAL_HASH*sizeof(*table));
      for( index = 0; index < nfrontier; ++index )
      {
         INTERVALSTATE* state = &frontier[index];
         int k;
         for( k = model->lower[group]; k <= model->upper[group] && state->used+k <= model->nitems; ++k )
         {
            INTERVALSTATE candidate;
            int64_t cost;
            uint32_t hash;
            int pos;
            SCIP_Bool feasible = TRUE;
            if( !intervalCharge(model) ) goto FINISH;
            memset(&candidate, 0, sizeof(candidate));
            candidate.used = (unsigned char)(state->used+k);
            for( r = 0; r < model->nquotas; ++r )
               if( interval[r].end == level )
               {
                  int saved = 0;
                  int start = interval[r].start;
                  if( start == level ) saved = state->used;
                  else if( start > 0 )
                  {
                     for( pos = 0; pos < nstarts[level] && starts[level][pos] != start; ++pos ) {}
                     if( pos == nstarts[level] ) goto FINISH;
                     saved = state->prefix[pos];
                  }
                  if( candidate.used-saved < interval[r].lower || candidate.used-saved > interval[r].upper )
                     feasible = FALSE;
               }
            if( !feasible ) continue;
            candidate.key = candidate.used;
            for( pos = 0; pos < nstarts[level+1]; ++pos )
            {
               int start = starts[level+1][pos];
               int saved = state->used;
               if( start != level )
               {
                  int old;
                  for( old = 0; old < nstarts[level] && starts[level][old] != start; ++old ) {}
                  if( old == nstarts[level] ) goto FINISH;
                  saved = state->prefix[old];
               }
               candidate.prefix[pos] = (unsigned char)saved;
               candidate.key = candidate.key*(uint32_t)(model->nitems+1)+(uint32_t)saved;
            }
            if( !blockCost(model, group, state->used, k, &cost) || !addExact(state->value, cost, &candidate.value) ) goto FINISH;
            candidate.history = state->history | ((uint64_t)k << (7*level));
            /* An injective tuple key is mixed only for bounded open addressing. */
            hash = candidate.key;
            hash ^= hash >> 16;
            hash *= UINT32_C(0x7feb352d);
            hash ^= hash >> 15;
            hash *= UINT32_C(0x846ca68b);
            hash ^= hash >> 16;
            hash &= CC_INTERVAL_HASH-1;
            while( table[hash] != 0 && next[table[hash]-1].key != candidate.key )
            {
               if( !intervalCharge(model) ) goto FINISH;
               hash = (hash+1)&(CC_INTERVAL_HASH-1);
            }
            if( table[hash] == 0 )
            {
               if( nnext == CC_INTERVAL_STATES ) goto FINISH;
               next[nnext] = candidate;
               table[hash] = ++nnext;
               if( nnext > model->intervalstates ) model->intervalstates = nnext;
            }
            else if( candidate.value < next[table[hash]-1].value ) next[table[hash]-1] = candidate;
         }
      }
      if( nnext == 0 ) goto FINISH;
      {
         INTERVALSTATE* swap = frontier;
         frontier = next;
         next = swap;
      }
      nfrontier = nnext;
   }
   for( r = 0; r < nfrontier; ++r )
      if( frontier[r].used == model->nitems )
      {
         model->best = frontier[r].value;
         for( level = 0; level < model->ngroups; ++level )
            model->winner[model->grouporder[level]] = (int)((frontier[r].history >> (7*level))&UINT64_C(127));
         model->found = TRUE;
         model->intervaldp = TRUE;
         complete = TRUE;
         break;
      }
FINISH:
   free(table);
   free(next);
   free(frontier);
   return complete;
}

static SCIP_Bool solveCounts(COUNTMODEL* model)
{
   int64_t actual = model->constant;
   int64_t nativeobjective = 0;
   SCIP_Bool satisfied;
   int cursor = 0;
   int g;
   int i;
   int j;
   if( model->coupled )
   {
      SCIP_Bool applicable;
      SCIP_Bool solved = intervalCounts(model, &applicable);
      if( applicable ? !solved : !enumerateCounts(model, 0, 0, model->constant) ) return FALSE;
   }
   else if( !dynamicCounts(model) ) return FALSE;
   if( !model->found ) return FALSE;
   memcpy(model->count, model->winner, sizeof(model->count));
   if( !quotasSatisfied(model, &satisfied) || !satisfied ) return FALSE;
   for( g = 0; g < model->ngroups; ++g )
   {
      int group = model->grouporder[g];
      for( i = 0; i < model->winner[group]; ++i )
         model->point[model->choice[group][model->order[cursor++]]] = 1;
   }
   if( cursor != model->nitems ) return FALSE;
   for( i = 0; i < model->ncols; ++i )
      if( model->point[i] )
      {
         if( !addExact(actual, model->linear[i], &actual)
            || !addExact(nativeobjective, model->objective[i], &nativeobjective) ) return FALSE;
         for( j = i+1; j < model->ncols; ++j )
            if( model->point[j] && !addExact(actual, model->pair[i][j], &actual) ) return FALSE;
      }
   return actual == model->best && addExact(model->best, -nativeobjective, &model->epivalue);
}

/* Verify the raw AST at the exact point, independently of polynomial
 * collection. In particular, a zero scale must not hide overflowing child
 * arithmetic that would make native evaluation invalid. No handler callbacks
 * are used; all accepted operators have their exact integer semantics here. */
static SCIP_Bool evaluateWitness(COUNTMODEL* model, SCIP_VAR** variables,
   SCIP_EXPR* expr, int depth, int64_t* value)
{
   const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
   int n = SCIPexprGetNChildren(expr);
   int j;
   if( depth > 64 || !charge(model) || n > CC_WORK-model->work ) return FALSE;
   if( strcmp(name, "var") == 0 )
   {
      for( j = 0; j < model->ncols && variables[j] != SCIPgetVarExprVar(expr); ++j ) {}
      if( j == model->ncols ) return FALSE;
      *value = j == model->epi ? model->epivalue : model->point[j];
      return TRUE;
   }
   if( strcmp(name, "val") == 0 ) return toInteger(SCIPgetValueExprValue(expr), value);
   if( strcmp(name, "sum") == 0 )
   {
      if( !toInteger(SCIPgetConstantExprSum(expr), value) ) return FALSE;
      for( j = 0; j < n; ++j )
      {
         int64_t child;
         int64_t coefficient;
         if( !evaluateWitness(model, variables, SCIPexprGetChildren(expr)[j], depth+1, &child)
            || !toInteger(SCIPgetCoefsExprSum(expr)[j], &coefficient)
            || !multiplyExact(child, coefficient, &child) || !addExact(*value, child, value) ) return FALSE;
      }
      return TRUE;
   }
   if( strcmp(name, "prod") == 0 )
   {
      if( !toInteger(SCIPgetCoefExprProduct(expr), value) ) return FALSE;
      for( j = 0; j < n; ++j )
      {
         int64_t child;
         if( !evaluateWitness(model, variables, SCIPexprGetChildren(expr)[j], depth+1, &child)
            || !multiplyExact(*value, child, value) ) return FALSE;
      }
      return TRUE;
   }
   if( strcmp(name, "pow") == 0 && n == 1 )
   {
      SCIP_Real exponent = SCIPgetExponentExprPow(expr);
      if( (exponent != 1 && exponent != 2)
         || !evaluateWitness(model, variables, SCIPexprGetChildren(expr)[0], depth+1, value) ) return FALSE;
      return exponent == 1 || multiplyExact(*value, *value, value);
   }
   return FALSE;
}

/* A feasible original optimum need not optimize a weakened transformed model.
 * Check the complete live proof source as well as the eventual point. */
static SCIP_RETCODE sourceUnchanged(COUNTMODEL* model, SCIP_VAR** transformed, SCIP_Bool* unchanged)
{
   COUNTMODEL* live;
   SCIP_CONS** originals = SCIPgetOrigConss(model->scip);
   SCIP_CONS** currents = SCIPgetConss(model->scip);
   SCIP_Bool seen[CC_ROWS] = {FALSE};
   int ncons = SCIPgetNOrigConss(model->scip);
   int i;
   *unchanged = FALSE;
   SCIP_CALL( SCIPallocClearBufferArray(model->scip, &live, 1) );
   live->scip = model->scip;
   live->vars = transformed;
   live->ncols = model->ncols;
   live->epi = model->epi;
   live->work = model->work;
   for( i = 0; i < ncons; ++i )
   {
      SCIP_CONS* current = NULL;
      const char* name = SCIPconshdlrGetName(SCIPconsGetHdlr(originals[i]));
      int position;
      SCIP_CALL( SCIPgetTransformedCons(model->scip, originals[i], &current) );
      if( current == NULL || SCIPconsIsDeleted(current) || !SCIPconsIsActive(current)
         || !SCIPconsIsEnabled(current) || SCIPconsIsLocal(current)
         || SCIPconsIsModifiable(current) || !SCIPconsIsChecked(current) || !SCIPconsIsEnforced(current)
         || strcmp(name, SCIPconshdlrGetName(SCIPconsGetHdlr(current))) != 0 )
         goto FINISH;
      for( position = 0; position < ncons && currents[position] != current; ++position ) {}
      if( position == ncons || seen[position] ) goto FINISH;
      seen[position] = TRUE;
      if( strcmp(name, "linear") == 0 )
      {
         int64_t originalvalues[CC_COLS];
         int64_t livevalues[CC_COLS];
         if( SCIPgetLhsLinear(model->scip, originals[i]) != SCIPgetLhsLinear(model->scip, current)
            || SCIPgetRhsLinear(model->scip, originals[i]) != SCIPgetRhsLinear(model->scip, current)
            || !linearRow(model, originals[i], originalvalues) || !linearRow(live, current, livevalues)
            || memcmp(originalvalues, livevalues, sizeof(originalvalues)) != 0 )
            goto FINISH;
      }
      else if( SCIPgetLhsNonlinear(originals[i]) != SCIPgetLhsNonlinear(current)
         || SCIPgetRhsNonlinear(originals[i]) != SCIPgetRhsNonlinear(current)
         || !readPolynomial(live, SCIPgetExprNonlinear(current), 0, 1) )
         goto FINISH;
   }
   for( i = 0; i < model->ncols; ++i )
      if( i != model->epi && !addExact(live->linear[i], model->objective[i], &live->linear[i]) )
         goto FINISH;
   if( live->constant != model->constant || memcmp(live->linear, model->linear, sizeof(model->linear)) != 0
      || memcmp(live->pair, model->pair, sizeof(model->pair)) != 0 )
      goto FINISH;
   *unchanged = TRUE;
FINISH:
   model->work = live->work;
   SCIPfreeBufferArray(model->scip, &live);
   return SCIP_OKAY;
}

/* Native domain stores can restrict a model without adding explicit rows.
 * SCIPcheckSol() does not certify these stores, so the bounded source proof
 * deliberately supports only their absence, including on the epigraph. */
static SCIP_Bool nativeRestrictionsAbsent(const COUNTMODEL* model, SCIP_VAR** transformed)
{
   int i;
   if( SCIPgetNCliques(model->scip) > 0 || SCIPgetNFixedVars(model->scip) > 0 )
      return FALSE;
   for( i = 0; i < model->ncols; ++i )
      if( SCIPvarGetLbLocal(transformed[i]) != SCIPvarGetLbGlobal(transformed[i])
         || SCIPvarGetUbLocal(transformed[i]) != SCIPvarGetUbGlobal(transformed[i])
         || SCIPvarGetNVlbs(transformed[i]) > 0 || SCIPvarGetNVubs(transformed[i]) > 0
         || SCIPvarGetNImpls(transformed[i], FALSE) > 0 || SCIPvarGetNImpls(transformed[i], TRUE) > 0
         || SCIPvarGetHolelistOriginal(model->vars[i]) != NULL
         || SCIPvarGetHolelistGlobal(transformed[i]) != NULL
         || SCIPvarGetHolelistLocal(transformed[i]) != NULL )
         return FALSE;
   return TRUE;
}

/* Closed static ownership is needed in addition to explicit source equality.
 * An unknown row-free checker may own feasibility without constraint objects.
 * Checked rows outside SCIP's active inventory are likewise not in our proof. */
static SCIP_Bool proofOwnersComplete(COUNTMODEL* model)
{
   SCIP_CONSHDLR** handlers = SCIPgetConshdlrs(model->scip);
   SCIP_CONS** active = SCIPgetConss(model->scip);
   int nactive = SCIPgetNConss(model->scip);
   int h;
   if( SCIPgetNConshdlrs(model->scip) > 256 ) return FALSE;
   for( h = 0; h < SCIPgetNConshdlrs(model->scip); ++h )
   {
      SCIP_CONSHDLR* handler = handlers[h];
      SCIP_CONS** checked = SCIPconshdlrGetCheckConss(handler);
      int nchecked = SCIPconshdlrGetNCheckConss(handler);
      int c;
      if( !charge(model) || nchecked > CC_WORK-model->work ) return FALSE;
      if( !SCIPconshdlrNeedsCons(handler) )
      {
         const char* name = SCIPconshdlrGetName(handler);
         if( strcmp(name, "integral") != 0 && strcmp(name, "fixedvar") != 0
            && strcmp(name, "components") != 0 && strcmp(name, "countsols") != 0
            && strcmp(name, "benders") != 0 && strcmp(name, "benderslp") != 0
            && strcmp(name, "exactsol") != 0 ) return FALSE;
         if( strcmp(name, "countsols") == 0 )
         {
            SCIP_Bool enabled;
            if( SCIPgetBoolParam(model->scip, "constraints/countsols/active", &enabled) != SCIP_OKAY || enabled ) return FALSE;
         }
      }
      for( c = 0; c < nchecked; ++c )
      {
         int r;
         if( !charge(model) ) return FALSE;
         for( r = 0; r < nactive && active[r] != checked[c]; ++r ) {}
         if( r == nactive ) return FALSE;
      }
   }
   return TRUE;
}

static SCIP_DECL_PRESOLCOPY(presolCopyConstrainedcounts)
{
   SCIP_CALL( SCIPincludePresolConstrainedcounts(scip) );
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLFREE(presolFreeConstrainedcounts)
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);
   SCIPfreeBlockMemory(scip, &data);
   SCIPpresolSetData(presol, NULL);
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(presolExecConstrainedcounts)
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);
   COUNTMODEL* model;
   SCIP_VAR* transformed[CC_COLS];
   SCIP_Bool unchanged;
   int i;
   *result = SCIP_DIDNOTRUN;
   if( !data->enabled ) return SCIP_OKAY;
   if( nrounds != 0 || SCIPgetObjsense(scip) != SCIP_OBJSENSE_MINIMIZE || !SCIPallowStrongDualReds(scip)
      || SCIPgetNActivePricers(scip) > 0 || SCIPgetNActiveBenders(scip) > 0
      || SCIPgetNOrigVars(scip) < 7 || SCIPgetNOrigVars(scip) > CC_COLS
      || SCIPgetNOrigConss(scip) < 4 || SCIPgetNOrigConss(scip) > CC_ROWS
      || SCIPgetNVars(scip) != SCIPgetNOrigVars(scip) || SCIPgetNConss(scip) != SCIPgetNOrigConss(scip) )
      return SCIP_OKAY;
   *result = SCIP_DIDNOTFIND;
   SCIP_CALL( SCIPallocClearBufferArray(scip, &model, 1) );
   model->scip = scip;
   model->vars = SCIPgetOrigVars(scip);
   model->ncols = SCIPgetNOrigVars(scip);
   if( !proofOwnersComplete(model) || !recognize(model) || !solveCounts(model) ) goto TERMINATE;
   for( i = 0; i < model->ncols; ++i )
   {
      SCIP_CALL( SCIPgetTransformedVar(scip, model->vars[i], &transformed[i]) );
      if( SCIPvarGetStatus(transformed[i]) != SCIP_VARSTATUS_LOOSE
         || (i != model->epi && SCIPvarGetType(transformed[i]) != SCIP_VARTYPE_BINARY
            && SCIPvarGetType(transformed[i]) != SCIP_VARTYPE_INTEGER)
         || (i == model->epi && SCIPvarGetType(transformed[i]) != SCIP_VARTYPE_CONTINUOUS)
         || SCIPvarGetLbGlobal(transformed[i]) != SCIPvarGetLbOriginal(model->vars[i])
         || SCIPvarGetUbGlobal(transformed[i]) != SCIPvarGetUbOriginal(model->vars[i])
         || SCIPvarGetObj(transformed[i]) != SCIPvarGetObj(model->vars[i]) )
         goto TERMINATE;
   }
   if( !nativeRestrictionsAbsent(model, transformed) ) goto TERMINATE;
   SCIP_CALL( sourceUnchanged(model, transformed, &unchanged) );
   if( !unchanged ) goto TERMINATE;
   for( i = 0; i < SCIPgetNOrigConss(scip); ++i )
      if( strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(SCIPgetOrigConss(scip)[i])), "nonlinear") == 0 )
      {
         SCIP_CONS* current = NULL;
         int64_t value;
         SCIP_CALL( SCIPgetTransformedCons(scip, SCIPgetOrigConss(scip)[i], &current) );
         if( !evaluateWitness(model, model->vars, SCIPgetExprNonlinear(SCIPgetOrigConss(scip)[i]), 0, &value)
            || value != 0 || !evaluateWitness(model, transformed, SCIPgetExprNonlinear(current), 0, &value)
            || value != 0 ) goto TERMINATE;
      }
   /* The exact point already satisfies every captured assignment/quota and
    * the epigraph polynomial. Do not invoke uninspected solution callbacks
    * between source validation and fixing. */
   if( !proofOwnersComplete(model) || !nativeRestrictionsAbsent(model, transformed) || SCIPisStopped(scip) )
      goto TERMINATE;
   SCIPverbMessage(scip, SCIP_VERBLEVEL_NORMAL, NULL,
      "constrainedcounts: certified assignment cost %.0f (%d items, %d groups, %d quotas, %s)\n",
      (SCIP_Real)model->best, model->nitems, model->ngroups, model->nquotas,
      model->intervaldp ? "interval quota dynamic program"
         : (model->coupled ? "complete count enumeration" : "count dynamic program"));
   for( i = 0; i < model->ncols; ++i )
   {
      SCIP_Bool infeasible;
      SCIP_Bool fixed;
      SCIP_CALL( SCIPfixVar(scip, transformed[i], i == model->epi ? (SCIP_Real)model->epivalue : model->point[i],
         &infeasible, &fixed) );
      if( infeasible )
      {
         *result = SCIP_CUTOFF;
         goto TERMINATE;
      }
      if( fixed ) ++(*nfixedvars);
   }
   *result = SCIP_SUCCESS;
TERMINATE:
   SCIPfreeBufferArray(scip, &model);
   return SCIP_OKAY;
}

SCIP_RETCODE SCIPincludePresolConstrainedcounts(SCIP* scip)
{
   SCIP_PRESOLDATA* data;
   SCIP_PRESOL* presol;
   SCIP_CALL( SCIPallocBlockMemory(scip, &data) );
   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, CC_NAME,
      "exact complete ordered assignment with count quotas and Monge unary costs",
      100000001, 1, SCIP_PRESOLTIMING_FAST, presolExecConstrainedcounts, data) );
   SCIP_CALL( SCIPsetPresolCopy(scip, presol, presolCopyConstrainedcounts) );
   SCIP_CALL( SCIPsetPresolFree(scip, presol, presolFreeConstrainedcounts) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/constrainedcounts/enabled",
      "enable exact ordered assignment count optimization", &data->enabled, FALSE, FALSE, NULL, NULL) );
   return SCIP_OKAY;
}
