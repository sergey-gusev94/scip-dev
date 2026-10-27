/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */

/**@file presol_resourceband.c
 * @brief exact dense binary resource optimization through a bounded carry-fee band
 *
 * Equal-weight groups have sorted fee prefixes. If v[k]=v[0]+sum_{j<k}m[j]v[j],
 * their counts form mixed-radix digits for consecutive resources v[0]*q.
 * An edge q->q+1 carries in one group and resets all lower groups. Bounding its
 * fee difference bounds the sign of the complete quadratic objective difference.
 * Strict signs outside an inclusive window preserve every minimizing resource.
 * One local carry-residue pass can shrink the window. At most three remaining
 * resources are evaluated; wider windows and unsupported sources decline.
 * The exact relaxed optimizer must satisfy every original row before any fixing.
 */
#include "scip/presol_resourceband.h"
#include "scip/scip.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define RB_NAME "resourceband"
#define RB_COLS 33
#define RB_ROWS 64
#define RB_WORK 200000
#define RB_LIMIT INT64_C(1099511627776)

struct SCIP_PresolData { SCIP_Bool enabled; };

typedef struct
{
   int64_t coefficient[RB_COLS];
   int64_t lhs;
   int64_t rhs;
   SCIP_Bool left;
   SCIP_Bool right;
} RB_ROW;

typedef struct
{
   int64_t constant;
   int64_t linear[RB_COLS];
   int64_t pair[RB_COLS][RB_COLS];
   int64_t objective[RB_COLS];
   RB_ROW row[RB_ROWS];
   int epi;
   int nrows;
   int objectiveRow;
} RB_SOURCE;

typedef struct
{
   SCIP* scip;
   SCIP_VAR** vars;
   int ncols;
   int work;
   int64_t weight[RB_COLS];
   int64_t fee[RB_COLS];
   int order[RB_COLS];
   int begin[RB_COLS];
   int size[RB_COLS];
   int64_t value[RB_COLS];
   int64_t totalfee[RB_COLS];
   int ngroups;
   int64_t curvature;
   int64_t capacity;
   int64_t firstlo;
   int64_t firsthi;
   int64_t lo;
   int64_t hi;
   int64_t best;
   int64_t epivalue;
   uint64_t winner;
   SCIP_Bool localused;
} RB_MODEL;

static SCIP_Bool rbAdd(int64_t a, int64_t b, int64_t* result)
{
   if( (b > 0 && a > RB_LIMIT-b) || (b < 0 && a < -RB_LIMIT-b) ) return FALSE;
   *result = a+b;
   return TRUE;
}

static SCIP_Bool rbMul(int64_t a, int64_t b, int64_t* result)
{
   if( a != 0 && b != 0 && llabs(a) > RB_LIMIT/llabs(b) ) return FALSE;
   *result = a*b;
   return TRUE;
}

static SCIP_Bool rbInteger(SCIP_Real value, int64_t* result)
{
   if( !isfinite(value) || fabs(value) > (SCIP_Real)RB_LIMIT || value != trunc(value) ) return FALSE;
   *result = (int64_t)value;
   return TRUE;
}

static SCIP_Bool rbSpend(RB_MODEL* model)
{
   return ++model->work <= RB_WORK && ((model->work & 127) != 0 || !SCIPisStopped(model->scip));
}

static int rbColumn(RB_MODEL* model, SCIP_VAR* var)
{
   int j;
   for( j = 0; j < model->ncols; ++j ) if( model->vars[j] == var ) return j;
   return -1;
}

/* A monomial walker never drops an uninspected operand, even at scale zero. */
static SCIP_Bool rbMonomial(RB_MODEL* model, SCIP_EXPR* expr, int depth,
   int64_t* factor, int indices[2], int* degree)
{
   const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
   int n = SCIPexprGetNChildren(expr);
   int j;
   if( depth > 64 || !rbSpend(model) ) return FALSE;
   *factor = 1;
   *degree = 0;
   if( strcmp(name, "var") == 0 )
   {
      indices[0] = rbColumn(model, SCIPgetVarExprVar(expr));
      *degree = 1;
      return indices[0] >= 0;
   }
   if( strcmp(name, "val") == 0 ) return rbInteger(SCIPgetValueExprValue(expr), factor);
   if( strcmp(name, "pow") == 0 )
   {
      SCIP_Real exponent = SCIPgetExponentExprPow(expr);
      if( n != 1 || (exponent != 1 && exponent != 2)
         || !rbMonomial(model, SCIPexprGetChildren(expr)[0], depth+1, factor, indices, degree) ) return FALSE;
      if( exponent == 2 )
      {
         if( *degree > 1 || !rbMul(*factor, *factor, factor) ) return FALSE;
         if( *degree == 1 ) indices[1] = indices[0];
         *degree *= 2;
      }
      return TRUE;
   }
   if( strcmp(name, "sum") == 0 && n == 1 && SCIPgetConstantExprSum(expr) == 0 )
   {
      int64_t coefficient;
      return rbInteger(SCIPgetCoefsExprSum(expr)[0], &coefficient)
         && rbMonomial(model, SCIPexprGetChildren(expr)[0], depth+1, factor, indices, degree)
         && rbMul(*factor, coefficient, factor);
   }
   if( strcmp(name, "prod") != 0 || !rbInteger(SCIPgetCoefExprProduct(expr), factor) ) return FALSE;
   if( n > RB_WORK-model->work ) return FALSE;
   for( j = 0; j < n; ++j )
   {
      int childindices[2];
      int childdegree;
      int64_t childfactor;
      int k;
      if( !rbMonomial(model, SCIPexprGetChildren(expr)[j], depth+1, &childfactor, childindices, &childdegree)
         || *degree+childdegree > 2 || !rbMul(*factor, childfactor, factor) ) return FALSE;
      for( k = 0; k < childdegree; ++k ) indices[(*degree)++] = childindices[k];
   }
   return TRUE;
}

static SCIP_Bool rbPolynomial(RB_MODEL* model, RB_SOURCE* source, SCIP_EXPR* expr, int depth, int64_t scale)
{
   int64_t coefficient;
   int indices[2];
   int degree;
   int j;
   if( depth > 64 || !rbSpend(model) ) return FALSE;
   if( strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(expr)), "sum") == 0 )
   {
      int n = SCIPexprGetNChildren(expr);
      if( n > RB_WORK-model->work || !rbInteger(SCIPgetConstantExprSum(expr), &coefficient)
         || !rbMul(coefficient, scale, &coefficient) || !rbAdd(source->constant, coefficient, &source->constant) ) return FALSE;
      for( j = 0; j < n; ++j )
         if( !rbInteger(SCIPgetCoefsExprSum(expr)[j], &coefficient) || !rbMul(coefficient, scale, &coefficient)
            || !rbPolynomial(model, source, SCIPexprGetChildren(expr)[j], depth+1, coefficient) ) return FALSE;
      return TRUE;
   }
   if( !rbMonomial(model, expr, depth+1, &coefficient, indices, &degree)
      || !rbMul(coefficient, scale, &coefficient) ) return FALSE;
   if( degree == 0 ) return rbAdd(source->constant, coefficient, &source->constant);
   if( degree == 1 || indices[0] == indices[1] )
   {
      if( degree == 2 && indices[0] == source->epi ) return FALSE;
      return rbAdd(source->linear[indices[0]], coefficient, &source->linear[indices[0]]);
   }
   if( indices[0] == source->epi || indices[1] == source->epi ) return FALSE;
   if( !rbAdd(source->pair[indices[0]][indices[1]], coefficient, &coefficient) ) return FALSE;
   source->pair[indices[0]][indices[1]] = coefficient;
   source->pair[indices[1]][indices[0]] = coefficient;
   return TRUE;
}

/* Polynomial collection is not a bound on raw child evaluation: a zero
 * coefficient can hide overflowing nested arithmetic. Check the original
 * and live expression at the exact witness without invoking callbacks. */
static SCIP_Bool rbEvaluateWitness(RB_MODEL* model, SCIP_VAR** variables, int epi,
   SCIP_EXPR* expr, int depth, int64_t* value)
{
   const char* operation = SCIPexprhdlrGetName(SCIPexprGetHdlr(expr));
   int count = SCIPexprGetNChildren(expr);
   int i;
   if( depth > 64 || !rbSpend(model) || count > RB_WORK-model->work ) return FALSE;
   if( strcmp(operation, "var") == 0 )
   {
      for( i = 0; i < model->ncols && variables[i] != SCIPgetVarExprVar(expr); ++i ) {}
      if( i == model->ncols ) return FALSE;
      *value = i == epi ? model->epivalue : (int64_t)((model->winner >> i)&UINT64_C(1));
      return TRUE;
   }
   if( strcmp(operation, "val") == 0 ) return rbInteger(SCIPgetValueExprValue(expr), value);
   if( strcmp(operation, "sum") == 0 )
   {
      if( !rbInteger(SCIPgetConstantExprSum(expr), value) ) return FALSE;
      for( i = 0; i < count; ++i )
      {
         int64_t operand;
         int64_t coefficient;
         if( !rbEvaluateWitness(model, variables, epi, SCIPexprGetChildren(expr)[i], depth+1, &operand)
            || !rbInteger(SCIPgetCoefsExprSum(expr)[i], &coefficient)
            || !rbMul(coefficient, operand, &operand) || !rbAdd(*value, operand, value) ) return FALSE;
      }
      return TRUE;
   }
   if( strcmp(operation, "prod") == 0 )
   {
      if( !rbInteger(SCIPgetCoefExprProduct(expr), value) ) return FALSE;
      for( i = 0; i < count; ++i )
      {
         int64_t operand;
         if( !rbEvaluateWitness(model, variables, epi, SCIPexprGetChildren(expr)[i], depth+1, &operand)
            || !rbMul(*value, operand, value) ) return FALSE;
      }
      return TRUE;
   }
   if( strcmp(operation, "pow") == 0 && count == 1 )
   {
      SCIP_Real exponent = SCIPgetExponentExprPow(expr);
      if( (exponent != 1 && exponent != 2)
         || !rbEvaluateWitness(model, variables, epi, SCIPexprGetChildren(expr)[0], depth+1, value) ) return FALSE;
      return exponent == 1 || rbMul(*value, *value, value);
   }
   return FALSE;
}

static SCIP_Bool rbOwner(SCIP_CONS* cons, SCIP_Bool live)
{
   return !SCIPconsIsDeleted(cons) && !SCIPconsIsLocal(cons) && !SCIPconsIsModifiable(cons)
      && SCIPconsIsChecked(cons) && SCIPconsIsEnforced(cons)
      && (!live || (SCIPconsIsActive(cons) && SCIPconsIsEnabled(cons)));
}

/* Capture the entire supported source, not merely the capacity and objective. */
static SCIP_Bool rbCapture(RB_MODEL* model, RB_SOURCE* source, SCIP_CONS** conss, int nconss, SCIP_Bool live)
{
   int j;
   int r;
   memset(source, 0, sizeof(*source));
   source->epi = -1;
   source->objectiveRow = -1;
   source->nrows = nconss;
   for( j = 0; j < model->ncols; ++j )
   {
      SCIP_VAR* var = model->vars[j];
      if( !rbSpend(model) ) return FALSE;
      if( SCIPvarGetType(var) == SCIP_VARTYPE_CONTINUOUS )
      {
         if( source->epi != -1 || SCIPvarGetObj(var) != 1
            || !SCIPisInfinity(model->scip, -(live ? SCIPvarGetLbGlobal(var) : SCIPvarGetLbOriginal(var)))
            || !SCIPisInfinity(model->scip, live ? SCIPvarGetUbGlobal(var) : SCIPvarGetUbOriginal(var)) ) return FALSE;
         source->epi = j;
      }
      else if( (SCIPvarGetType(var) != SCIP_VARTYPE_BINARY && SCIPvarGetType(var) != SCIP_VARTYPE_INTEGER)
         || (live ? SCIPvarGetLbGlobal(var) : SCIPvarGetLbOriginal(var)) != 0
         || (live ? SCIPvarGetUbGlobal(var) : SCIPvarGetUbOriginal(var)) != 1
         || !rbInteger(SCIPvarGetObj(var), &source->objective[j]) ) return FALSE;
   }
   if( source->epi == -1 ) return FALSE;
   for( r = 0; r < nconss; ++r )
   {
      SCIP_CONS* cons = conss[r];
      const char* name = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      RB_ROW* row = &source->row[r];
      if( !rbSpend(model) || !rbOwner(cons, live) ) return FALSE;
      if( strcmp(name, "nonlinear") == 0 )
      {
         if( source->objectiveRow >= 0 || !SCIPisInfinity(model->scip, -SCIPgetLhsNonlinear(cons))
            || SCIPgetRhsNonlinear(cons) != 0 || !rbPolynomial(model, source, SCIPgetExprNonlinear(cons), 0, 1) ) return FALSE;
         source->objectiveRow = r;
      }
      else if( strcmp(name, "linear") == 0 )
      {
         int n = SCIPgetNVarsLinear(model->scip, cons);
         SCIP_VAR** variables = SCIPgetVarsLinear(model->scip, cons);
         SCIP_Real* values = SCIPgetValsLinear(model->scip, cons);
         if( n > RB_WORK-model->work ) return FALSE;
         for( j = 0; j < n; ++j )
         {
            int index;
            int64_t coefficient;
            if( !rbSpend(model) ) return FALSE;
            index = rbColumn(model, variables[j]);
            if( index < 0 || index == source->epi || !rbInteger(values[j], &coefficient)
               || !rbAdd(row->coefficient[index], coefficient, &row->coefficient[index]) ) return FALSE;
         }
         row->left = !SCIPisInfinity(model->scip, -SCIPgetLhsLinear(model->scip, cons));
         row->right = !SCIPisInfinity(model->scip, SCIPgetRhsLinear(model->scip, cons));
         if( (row->left && !rbInteger(SCIPgetLhsLinear(model->scip, cons), &row->lhs))
            || (row->right && !rbInteger(SCIPgetRhsLinear(model->scip, cons), &row->rhs)) ) return FALSE;
      }
      else return FALSE;
   }
   if( source->objectiveRow < 0 || source->linear[source->epi] != -1 ) return FALSE;
   for( j = 0; j < model->ncols; ++j )
      if( j != source->epi && !rbAdd(source->linear[j], source->objective[j], &source->linear[j]) ) return FALSE;
   return TRUE;
}

static int64_t rbFloor(int64_t a, int64_t b)
{
   return a/b - (a%b < 0);
}

static int64_t rbCeil(int64_t a, int64_t b)
{
   return a/b + (a%b > 0);
}

static int64_t rbGcd(int64_t a, int64_t b)
{
   while( b != 0 ) { int64_t c = a%b; a = b; b = c; }
   return a;
}

/* Sorted equal-weight fees make every fixed-count prefix cheapest. */
static SCIP_Bool rbGroups(RB_MODEL* model, const RB_SOURCE* source)
{
   int n = 0;
   int j;
   int k;
   int64_t lower = 0;
   model->ngroups = 0;
   for( j = 0; j < model->ncols; ++j ) if( j != source->epi && model->weight[j] > 0 ) model->order[n++] = j;
   if( n < 2 ) return FALSE;
   for( j = 1; j < n; ++j )
   {
      int index = model->order[j];
      k = j;
      while( k > 0 )
      {
         int old = model->order[k-1];
         if( model->weight[old] < model->weight[index]
            || (model->weight[old] == model->weight[index] && (model->fee[old] < model->fee[index]
               || (model->fee[old] == model->fee[index] && old < index))) ) break;
         model->order[k] = old;
         --k;
      }
      model->order[k] = index;
   }
   for( j = 0; j < n; )
   {
      int g = model->ngroups++;
      int64_t expected;
      model->begin[g] = j;
      model->value[g] = model->weight[model->order[j]];
      model->totalfee[g] = 0;
      while( j < n && model->weight[model->order[j]] == model->value[g] )
      {
         if( !rbSpend(model) || !rbAdd(model->totalfee[g], model->fee[model->order[j]], &model->totalfee[g]) ) return FALSE;
         ++j;
      }
      model->size[g] = j-model->begin[g];
      if( !rbAdd(model->value[0], lower, &expected) || model->value[g] != expected
         || !rbMul(model->value[g], model->size[g], &expected) || !rbAdd(lower, expected, &lower) ) return FALSE;
   }
   return TRUE;
}

/* Exact carry-fee extrema. The local pass visits at most n digit residues,
 * never all resources in the interval. */
static SCIP_Bool rbExtrema(RB_MODEL* model, SCIP_Bool local, int64_t* minimum, int64_t* maximum)
{
   int64_t reset = 0;
   SCIP_Bool any = FALSE;
   int g;
   for( g = 0; g < model->ngroups; ++g )
   {
      int c;
      int64_t p = model->value[g]/model->value[0];
      int64_t tlo = rbCeil(model->lo+1, p);
      int64_t thi = model->hi/p;
      for( c = 1; c <= model->size[g]; ++c )
      {
         int64_t difference;
         SCIP_Bool occurs;
         if( !rbSpend(model) ) return FALSE;
         if( local ) occurs = tlo <= thi && rbCeil(tlo-c, model->size[g]+1) <= rbFloor(thi-c, model->size[g]+1);
         else occurs = c <= model->capacity/model->value[g];
         if( !occurs ) continue;
         if( !rbAdd(model->fee[model->order[model->begin[g]+c-1]], -reset, &difference) ) return FALSE;
         if( !any || difference < *minimum ) *minimum = difference;
         if( !any || difference > *maximum ) *maximum = difference;
         any = TRUE;
      }
      if( !rbAdd(reset, model->totalfee[g], &reset) ) return FALSE;
   }
   return any;
}

static SCIP_Bool rbContract(RB_MODEL* model, int64_t minimum, int64_t maximum)
{
   int64_t offset;
   int64_t slope;
   int64_t a;
   int64_t lo;
   int64_t hi;
   int64_t oldlo = model->lo;
   int64_t oldhi = model->hi;
   if( !rbMul(model->value[0], model->value[0], &offset)
      || !rbMul(offset, model->curvature, &offset) || !rbMul(offset, 2, &slope)
      || !rbAdd(offset, maximum, &a) ) return FALSE;
   lo = -rbFloor(a, slope);
   if( !rbAdd(-offset, -minimum, &a) || !rbAdd(rbFloor(a, slope), 1, &hi) ) return FALSE;
   /* Each endpoint is clipped independently: the optimum can be a boundary
    * even when the unbounded quadratic prefers a resource outside the domain. */
   model->lo = lo < oldlo ? oldlo : (lo > oldhi ? oldhi : lo);
   model->hi = hi < oldlo ? oldlo : (hi > oldhi ? oldhi : hi);
   return model->lo <= model->hi;
}

static SCIP_Bool rbPoint(RB_MODEL* model, const RB_SOURCE* source, int64_t ordinal,
   uint64_t* mask, int64_t* cost, int64_t* epivalue)
{
   int g;
   int j;
   int64_t remainder = ordinal*model->value[0];
   int64_t native = 0;
   *mask = 0;
   *cost = source->constant;
   for( j = 0; j < model->ncols; ++j )
      if( j != source->epi && model->weight[j] == 0 && model->fee[j] < 0 ) *mask |= UINT64_C(1)<<j;
   for( g = model->ngroups-1; g >= 0; --g )
   {
      int count = (int)(remainder/model->value[g]);
      if( count > model->size[g] ) return FALSE;
      remainder %= model->value[g];
      for( j = 0; j < count; ++j ) *mask |= UINT64_C(1)<<model->order[model->begin[g]+j];
   }
   if( remainder != 0 ) return FALSE;
   for( j = 0; j < model->ncols; ++j )
      if( (*mask >> j)&1 )
      {
         int k;
         if( !rbSpend(model) || !rbAdd(*cost, source->linear[j], cost) || !rbAdd(native, source->objective[j], &native) ) return FALSE;
         for( k = j+1; k < model->ncols; ++k ) if( (*mask >> k)&1 )
            if( !rbSpend(model) || !rbAdd(*cost, source->pair[j][k], cost) ) return FALSE;
      }
   return rbAdd(*cost, -native, epivalue);
}

/* A complete solve of the containing resource relaxation; no partial authority. */
static SCIP_Bool rbCapacity(RB_MODEL* model, const RB_SOURCE* source, int rowindex)
{
   const RB_ROW* row = &source->row[rowindex];
   int64_t gcd = 0;
   int64_t rhs;
   int64_t total = 0;
   int64_t denominator;
   int64_t minimum = 0;
   int64_t maximum = 0;
   int sign = 0;
   int first = -1;
   int second = -1;
   int j;
   int k;
   SCIP_Bool found = FALSE;
   memset(model->weight, 0, sizeof(model->weight));
   for( j = 0; j < model->ncols; ++j )
   {
      if( row->coefficient[j] == 0 ) continue;
      if( sign == 0 ) sign = row->coefficient[j] > 0 ? 1 : -1;
      if( (row->coefficient[j] > 0 ? 1 : -1) != sign ) return FALSE;
      gcd = rbGcd(gcd, llabs(row->coefficient[j]));
   }
   if( gcd == 0 || (sign > 0 ? !row->right : !row->left) ) return FALSE;
   rhs = sign > 0 ? row->rhs : -row->lhs;
   model->capacity = rbFloor(rhs, gcd);
   if( model->capacity < 257 || model->capacity > 8190 ) return FALSE;
   for( j = 0; j < model->ncols; ++j )
   {
      model->weight[j] = sign*row->coefficient[j]/gcd;
      if( model->weight[j] > model->capacity || !rbAdd(total, model->weight[j], &total) ) return FALSE;
      if( model->weight[j] > 0 ) { if( first < 0 ) first = j; else if( second < 0 ) second = j; }
   }
   if( second < 0 || !rbMul(model->weight[first], model->weight[second], &denominator)
      || !rbMul(2, denominator, &denominator) || source->pair[first][second] <= 0
      || source->pair[first][second]%denominator != 0 ) return FALSE;
   model->curvature = source->pair[first][second]/denominator;
   for( j = 0; j < model->ncols; ++j )
   {
      int64_t square;
      if( j == source->epi ) continue;
      if( !rbMul(model->weight[j], model->weight[j], &square) || !rbMul(square, model->curvature, &square)
         || !rbAdd(source->linear[j], -square, &model->fee[j]) ) return FALSE;
      for( k = j+1; k < model->ncols; ++k )
      {
         int64_t expected;
         if( !rbSpend(model) || !rbMul(model->weight[j], model->weight[k], &expected)
            || !rbMul(expected, model->curvature, &expected) || !rbMul(expected, 2, &expected)
            || expected != source->pair[j][k] ) return FALSE;
      }
   }
   if( !rbGroups(model, source) ) return FALSE;
   model->lo = 0;
   model->hi = (total < model->capacity ? total : model->capacity)/model->value[0];
   if( model->hi > 0 )
   {
      if( !rbExtrema(model, FALSE, &minimum, &maximum) || !rbContract(model, minimum, maximum) ) return FALSE;
   }
   model->firstlo = model->lo;
   model->firsthi = model->hi;
   model->localused = model->hi-model->lo > 2;
   if( model->localused && (!rbExtrema(model, TRUE, &minimum, &maximum) || !rbContract(model, minimum, maximum)) ) return FALSE;
   if( model->hi-model->lo > 2 ) return FALSE;
   for( total = model->lo; total <= model->hi; ++total )
   {
      uint64_t mask;
      int64_t cost;
      int64_t epivalue;
      if( !rbPoint(model, source, total, &mask, &cost, &epivalue) ) return FALSE;
      if( !found || cost < model->best || (cost == model->best && mask < model->winner) )
      {
         found = TRUE;
         model->best = cost;
         model->epivalue = epivalue;
         model->winner = mask;
      }
   }
   return found;
}

static SCIP_Bool rbAttains(RB_MODEL* model, const RB_SOURCE* source)
{
   int r;
   for( r = 0; r < source->nrows; ++r )
   {
      int j;
      int64_t value = 0;
      if( r == source->objectiveRow ) continue;
      for( j = 0; j < model->ncols; ++j ) if( (model->winner >> j)&1 )
         if( !rbSpend(model) || !rbAdd(value, source->row[r].coefficient[j], &value) ) return FALSE;
      if( (source->row[r].left && value < source->row[r].lhs)
         || (source->row[r].right && value > source->row[r].rhs) ) return FALSE;
   }
   return TRUE;
}

/* No hidden finite-domain store may restrict the captured binary cube. */
static SCIP_Bool rbNative(RB_MODEL* model, SCIP_VAR** live)
{
   int j;
   if( SCIPgetNCliques(model->scip) != 0 || SCIPgetNFixedVars(model->scip) != 0 ) return FALSE;
   for( j = 0; j < model->ncols; ++j )
      if( !rbSpend(model) || SCIPvarGetStatus(live[j]) != SCIP_VARSTATUS_LOOSE
         || SCIPvarGetNVlbs(live[j]) != 0 || SCIPvarGetNVubs(live[j]) != 0
         || SCIPvarGetNImpls(live[j], FALSE) != 0 || SCIPvarGetNImpls(live[j], TRUE) != 0
         || SCIPvarGetHolelistOriginal(model->vars[j]) != NULL
         || SCIPvarGetHolelistGlobal(live[j]) != NULL || SCIPvarGetHolelistLocal(live[j]) != NULL
         || SCIPvarGetLbLocal(live[j]) != SCIPvarGetLbGlobal(live[j])
         || SCIPvarGetUbLocal(live[j]) != SCIPvarGetUbGlobal(live[j]) ) return FALSE;
   return TRUE;
}

/* Unknown row-free handlers can impose feasibility without source objects.
 * These names denote pinned stock semantics, not an extension mechanism. */
static SCIP_Bool rbPlugins(SCIP* scip)
{
   SCIP_CONSHDLR** handlers = SCIPgetConshdlrs(scip);
   int j;
   if( SCIPgetNConshdlrs(scip) > 256 ) return FALSE;
   for( j = 0; j < SCIPgetNConshdlrs(scip); ++j )
   {
      const char* name;
      if( SCIPconshdlrNeedsCons(handlers[j]) ) continue;
      name = SCIPconshdlrGetName(handlers[j]);
      if( strcmp(name, "integral") && strcmp(name, "fixedvar") && strcmp(name, "components")
         && strcmp(name, "countsols") && strcmp(name, "benders") && strcmp(name, "benderslp") && strcmp(name, "exactsol") ) return FALSE;
      if( strcmp(name, "countsols") == 0 )
      {
         SCIP_Bool active;
         if( SCIPgetBoolParam(scip, "constraints/countsols/active", &active) != SCIP_OKAY || active ) return FALSE;
      }
   }
   return TRUE;
}

/* SCIP can retain checked constraints outside its ordinary active array. */
static SCIP_Bool rbCheckOwners(RB_MODEL* model, SCIP_CONS** rows, int nrows)
{
   SCIP_CONSHDLR** handlers = SCIPgetConshdlrs(model->scip);
   int h;
   for( h = 0; h < SCIPgetNConshdlrs(model->scip); ++h )
   {
      SCIP_CONS** checked = SCIPconshdlrGetCheckConss(handlers[h]);
      int nchecked = SCIPconshdlrGetNCheckConss(handlers[h]);
      int r;
      if( nchecked > RB_WORK-model->work ) return FALSE;
      for( r = 0; r < nchecked; ++r )
      {
         int j;
         if( !rbSpend(model) ) return FALSE;
         for( j = 0; j < nrows && rows[j] != checked[r]; ++j ) {}
         if( j == nrows || !rbOwner(checked[r], TRUE) ) return FALSE;
      }
   }
   return TRUE;
}

static SCIP_DECL_PRESOLCOPY(rbCopy)
{
   SCIP_CALL( SCIPincludePresolResourceband(scip) );
   return SCIP_OKAY;
}
static SCIP_DECL_PRESOLFREE(rbFree)
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);
   SCIPfreeBlockMemory(scip, &data);
   SCIPpresolSetData(presol, NULL);
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(rbExec)
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);
   RB_MODEL model;
   RB_SOURCE* original;
   RB_SOURCE* current;
   SCIP_VAR* live[RB_COLS];
   SCIP_CONS* conss[RB_ROWS];
   SCIP_VAR** originals;
   SCIP_Bool accepted = FALSE;
   int nvars;
   int nconss;
   int r;
   int j;
   int attempts = 0;
   *result = SCIP_DIDNOTRUN;
   if( !data->enabled ) return SCIP_OKAY;
   nvars = SCIPgetNOrigVars(scip);
   nconss = SCIPgetNOrigConss(scip);
   if( nrounds != 0 || nvars < 3 || nvars > RB_COLS || nconss < 2 || nconss > RB_ROWS
      || SCIPgetNVars(scip) != nvars || SCIPgetNConss(scip) != nconss
      || SCIPgetObjsense(scip) != SCIP_OBJSENSE_MINIMIZE || !SCIPallowStrongDualReds(scip)
      || SCIPgetNActivePricers(scip) != 0 || SCIPgetNActiveBenders(scip) != 0 || !rbPlugins(scip) ) return SCIP_OKAY;
   memset(&model, 0, sizeof(model));
   model.scip = scip;
   model.ncols = nvars;
   originals = SCIPgetOrigVars(scip);
   model.vars = originals;
   *result = SCIP_DIDNOTFIND;
   SCIP_CALL( SCIPallocClearBufferArray(scip, &original, 2) );
   current = original+1;
   if( !rbCapture(&model, original, SCIPgetOrigConss(scip), nconss, FALSE) ) goto FINISH;
   for( r = 0; r < nconss; ++r )
   {
      if( r == original->objectiveRow ) continue;
      if( ++attempts > 4 ) break;
      if( rbCapacity(&model, original, r) && rbAttains(&model, original) ) { accepted = TRUE; break; }
   }
   if( !accepted || !rbSpend(&model) ) goto FINISH;
   for( j = 0; j < nvars; ++j )
   {
      SCIP_CALL( SCIPgetTransformedVar(scip, originals[j], &live[j]) );
      if( live[j] == NULL || SCIPvarGetObj(live[j]) != SCIPvarGetObj(originals[j])
         || (j == original->epi ? SCIPvarGetType(live[j]) != SCIP_VARTYPE_CONTINUOUS
            : (SCIPvarGetType(live[j]) != SCIP_VARTYPE_BINARY && SCIPvarGetType(live[j]) != SCIP_VARTYPE_INTEGER))
         || SCIPvarGetLbGlobal(live[j]) != SCIPvarGetLbOriginal(originals[j])
         || SCIPvarGetUbGlobal(live[j]) != SCIPvarGetUbOriginal(originals[j]) ) goto FINISH;
   }
   if( !rbNative(&model, live) ) goto FINISH;
   for( r = 0; r < nconss; ++r )
   {
      int k;
      SCIP_CALL( SCIPgetTransformedCons(scip, SCIPgetOrigConss(scip)[r], &conss[r]) );
      if( conss[r] == NULL || !rbOwner(conss[r], TRUE) ) goto FINISH;
      for( k = 0; k < nconss && SCIPgetConss(scip)[k] != conss[r]; ++k ) {}
      if( k == nconss ) goto FINISH;
      for( k = 0; k < r; ++k ) if( conss[k] == conss[r] ) goto FINISH;
   }
   model.vars = live;
   if( !rbCapture(&model, current, conss, nconss, TRUE)
      || memcmp(original, current, sizeof(*original)) != 0 || !rbAttains(&model, current)
      || !rbPlugins(scip) || !rbCheckOwners(&model, conss, nconss) ) goto FINISH;
   model.vars = originals;
   {
      int64_t value;
      if( !rbEvaluateWitness(&model, originals, original->epi,
            SCIPgetExprNonlinear(SCIPgetOrigConss(scip)[original->objectiveRow]), 0, &value)
         || value != 0 || !rbEvaluateWitness(&model, live, original->epi,
            SCIPgetExprNonlinear(conss[original->objectiveRow]), 0, &value)
         || value != 0 ) goto FINISH;
   }
   if( !rbNative(&model, live) || SCIPisStopped(scip) ) goto FINISH;
   SCIPverbMessage(scip, SCIP_VERBLEVEL_NORMAL, NULL,
      "resourceband: exact assignment cost %.0f, initial [%lld,%lld], final [%lld,%lld], %s\n",
      (SCIP_Real)model.best, (long long)model.firstlo, (long long)model.firsthi,
      (long long)model.lo, (long long)model.hi, model.localused ? "one local pass" : "global band");
   for( j = 0; j < nvars; ++j )
   {
      SCIP_Bool infeasible;
      SCIP_Bool fixed;
      SCIP_CALL( SCIPfixVar(scip, live[j], j == original->epi ? (SCIP_Real)model.epivalue : (SCIP_Real)((model.winner >> j)&1),
         &infeasible, &fixed) );
      if( infeasible ) { *result = SCIP_CUTOFF; goto FINISH; }
      if( fixed ) ++(*nfixedvars);
   }
   *result = SCIP_SUCCESS;
FINISH:
   SCIPfreeBufferArray(scip, &original);
   return SCIP_OKAY;
}

SCIP_RETCODE SCIPincludePresolResourceband(SCIP* scip)
{
   SCIP_PRESOL* presol;
   SCIP_PRESOLDATA* data;
   SCIP_CALL( SCIPallocBlockMemory(scip, &data) );
   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, RB_NAME,
      "exact dense binary resource optimization with one local carry band",
      100000001, 1, SCIP_PRESOLTIMING_FAST, rbExec, data) );
   SCIP_CALL( SCIPsetPresolCopy(scip, presol, rbCopy) );
   SCIP_CALL( SCIPsetPresolFree(scip, presol, rbFree) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/resourceband/enabled", "enable exact dense binary resource optimization",
      &data->enabled, FALSE, FALSE, NULL, NULL) );
   return SCIP_OKAY;
}
