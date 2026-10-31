/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0.
 */

/**@file presol_diagonal.c
 * @brief finite integer diagonal attainment for exchangeable objectives
 *
 * For independent identical domains and F(x)=sum_i f(x_i)+sum_j H_j(sum_i log(x_i)),
 * concavity gives F(x) >= sum_i F(x_i,...,x_i)/n. Thus a strictly best diagonal value
 * proves the unique optimizing integer vector. We admit H_j(s)=c_j exp(p_j s) with
 * c_j<0, represented by powers of a complete product with negative coefficients. No assumption on f
 * other than its identical, defined univariate expression is needed.
 *
 * Only free objective epigraphs without other constraints are admitted. The source
 * complete current problem is inspected in the first presolving round; the reduction
 * fixes only its integer coordinates. The ordinary nonlinear handler retains objective
 * evaluation and publication. Inconclusive intervals never justify a fixing.
 */

#include "scip/presol_diagonal.h"
#include "scip/scipdefplugins.h"
#include "scip/intervalarith.h"

#include <math.h>
#include <stdint.h>
#include <string.h>

#define PRESOL_NAME "diagonal"
#define MAXVARS 64
#define MAXTERMS 256
#define MAXWORK 200000
#define INTERVAL_INFINITY 1e100

struct SCIP_PresolData
{
   SCIP_Bool enabled;
};

typedef struct
{
   SCIP* scip;
   SCIP_VAR* vars[MAXVARS];
   SCIP_VAR* carrier;
   SCIP_EXPR* expression;
   SCIP_EXPR* terms[MAXTERMS];
   SCIP_Real coefficients[MAXTERMS];
   int owners[MAXTERMS];
   int nvars;
   int nterms;
   int lower;
   int upper;
   int work;
   int ncarriers;
   int naggregates;
} DIAGONAL_PLAN;

typedef struct
{
   DIAGONAL_PLAN* plan;
   SCIP_INTERVAL logtwo;
   SCIP_Real value;
   int work;
} DIAGONAL_EVAL;

/** bounded work with periodic solver-stop checks inside source and evaluation walks */
static SCIP_Bool spend(SCIP* scip, int* work)
{
   ++(*work);
   return *work <= MAXWORK && ((*work % 64) != 0 || !SCIPisStopped(scip));
}

/** expression handler name */
static const char* kind(SCIP_EXPR* expression)
{
   return SCIPexprhdlrGetName(SCIPexprGetHdlr(expression));
}

/** refuses nonfinite or saturated arithmetic */
static SCIP_Bool finiteInterval(SCIP_INTERVAL value)
{
   return isfinite(value.inf) && isfinite(value.sup) && value.inf <= value.sup
      && value.inf > -INTERVAL_INFINITY && value.sup < INTERVAL_INFINITY;
}

/** combines source coefficients only when the product is exactly representable */
static SCIP_Bool exactMultiply(SCIP_Real left, SCIP_Real right, SCIP_Real* result)
{
   SCIP_INTERVAL value;
   if( !isfinite(left) || !isfinite(right) || fabs(left) >= INTERVAL_INFINITY
      || fabs(right) >= INTERVAL_INFINITY )
      return FALSE;
   SCIPintervalSet(&value, left);
   SCIPintervalMulScalar(INTERVAL_INFINITY, &value, value, right);
   if( !finiteInterval(value) || value.inf != value.sup )
      return FALSE;
   *result = value.inf;
   return TRUE;
}

/** sum of the first 64 odd powers, including an explicit geometric tail enclosure;
 *  q is in [0,1/3], and 2*atanh(q) is the logarithm of the reduced argument.
 */
static SCIP_Bool logSeries(SCIP_INTERVAL q, SCIP_INTERVAL* result)
{
   SCIP_INTERVAL square;
   SCIP_INTERVAL term = q;
   SCIP_INTERVAL sum = q;
   SCIP_INTERVAL contribution;
   SCIP_INTERVAL denominator;
   int j;

   if( !finiteInterval(q) || q.inf < 0.0 || q.sup > 0.334 )
      return FALSE;
   SCIPintervalMul(INTERVAL_INFINITY, &square, q, q);
   for( j = 1; j < 64; ++j )
   {
      SCIPintervalMul(INTERVAL_INFINITY, &term, term, square);
      SCIPintervalDivScalar(INTERVAL_INFINITY, &contribution, term, (SCIP_Real)(2*j+1));
      SCIPintervalAdd(INTERVAL_INFINITY, &sum, sum, contribution);
   }
   /* The omitted tail is <= 2*q^129/(129*(1-q^2)). */
   SCIPintervalMul(INTERVAL_INFINITY, &term, term, square);
   SCIPintervalSet(&denominator, 1.0);
   SCIPintervalSub(INTERVAL_INFINITY, &denominator, denominator, square);
   SCIPintervalMulScalar(INTERVAL_INFINITY, &denominator, denominator, 129.0);
   SCIPintervalDiv(INTERVAL_INFINITY, &contribution, term, denominator);
   SCIPintervalSetBounds(&contribution, 0.0, contribution.sup);
   SCIPintervalAdd(INTERVAL_INFINITY, &sum, sum, contribution);
   SCIPintervalMulScalar(INTERVAL_INFINITY, result, sum, 2.0);
   return finiteInterval(*result);
}

/** rigorous logarithm of one positive finite binary64 number; no libm log is used */
static SCIP_Bool logPoint(SCIP_Real point, SCIP_INTERVAL logtwo, SCIP_INTERVAL* result)
{
   SCIP_INTERVAL numerator;
   SCIP_INTERVAL denominator;
   SCIP_INTERVAL q;
   SCIP_INTERVAL multiple;
   SCIP_Real mantissa;
   int exponent;

   if( !isfinite(point) || point <= 0.0 )
      return FALSE;
   mantissa = 2.0 * frexp(point, &exponent);
   --exponent;
   SCIPintervalSet(&numerator, mantissa);
   SCIPintervalSubScalar(INTERVAL_INFINITY, &numerator, numerator, 1.0);
   SCIPintervalSet(&denominator, mantissa);
   SCIPintervalAddScalar(INTERVAL_INFINITY, &denominator, denominator, 1.0);
   SCIPintervalDiv(INTERVAL_INFINITY, &q, numerator, denominator);
   if( !logSeries(q, result) )
      return FALSE;
   SCIPintervalMulScalar(INTERVAL_INFINITY, &multiple, logtwo, (SCIP_Real)exponent);
   SCIPintervalAdd(INTERVAL_INFINITY, result, *result, multiple);
   return finiteInterval(*result);
}

/** encloses the positive exponential using a Taylor series and repeated squaring */
static SCIP_Bool expPoint(SCIP_Real point, SCIP_INTERVAL* result)
{
   SCIP_INTERVAL x;
   SCIP_INTERVAL sum;
   SCIP_INTERVAL term;
   SCIP_INTERVAL tail;
   SCIP_INTERVAL denominator;
   SCIP_Real reduced = fabs(point);
   int squarings = 0;
   int j;

   if( !isfinite(point) || reduced > 200.0 )
      return FALSE;
   while( reduced > 0.5 )
   {
      reduced *= 0.5; /* exact binary scaling */
      ++squarings;
   }
   SCIPintervalSet(&x, reduced);
   SCIPintervalSet(&sum, 1.0);
   SCIPintervalSet(&term, 1.0);
   for( j = 1; j <= 32; ++j )
   {
      SCIPintervalMul(INTERVAL_INFINITY, &term, term, x);
      SCIPintervalDivScalar(INTERVAL_INFINITY, &term, term, (SCIP_Real)j);
      SCIPintervalAdd(INTERVAL_INFINITY, &sum, sum, term);
   }
   /* The omitted tail is <= (x^33/33!)/(1-x/34). */
   SCIPintervalMul(INTERVAL_INFINITY, &tail, term, x);
   SCIPintervalDivScalar(INTERVAL_INFINITY, &tail, tail, 33.0);
   SCIPintervalDivScalar(INTERVAL_INFINITY, &denominator, x, 34.0);
   SCIPintervalMulScalar(INTERVAL_INFINITY, &denominator, denominator, -1.0);
   SCIPintervalAddScalar(INTERVAL_INFINITY, &denominator, denominator, 1.0);
   SCIPintervalDiv(INTERVAL_INFINITY, &tail, tail, denominator);
   SCIPintervalSetBounds(&tail, 0.0, tail.sup);
   SCIPintervalAdd(INTERVAL_INFINITY, &sum, sum, tail);
   for( j = 0; j < squarings; ++j )
      SCIPintervalMul(INTERVAL_INFINITY, &sum, sum, sum);
   if( point < 0.0 )
      SCIPintervalReciprocal(INTERVAL_INFINITY, &sum, sum);
   *result = sum;
   return finiteInterval(*result);
}

/** interval power with a binary64 exponent retained exactly */
static SCIP_Bool powerInterval(DIAGONAL_EVAL* evaluator, SCIP_INTERVAL base, SCIP_Real exponent,
   SCIP_INTERVAL* result)
{
   SCIP_INTERVAL left;
   SCIP_INTERVAL right;

   if( !isfinite(exponent) || fabs(exponent) > 32.0 )
      return FALSE;
   if( exponent >= 0.0 && exponent == floor(exponent) )
   {
      int count = (int)exponent;
      SCIPintervalSet(result, 1.0);
      while( count > 0 )
      {
         if( count & 1 )
            SCIPintervalMul(INTERVAL_INFINITY, result, *result, base);
         count /= 2;
         if( count > 0 )
            SCIPintervalMul(INTERVAL_INFINITY, &base, base, base);
      }
      return finiteInterval(*result);
   }
   if( base.inf <= 0.0 || !logPoint(base.inf, evaluator->logtwo, &left)
      || !logPoint(base.sup, evaluator->logtwo, &right) )
      return FALSE;
   SCIPintervalSetBounds(&left, left.inf, right.sup);
   SCIPintervalMulScalar(INTERVAL_INFINITY, &left, left, exponent);
   if( !expPoint(left.inf, &right) || !expPoint(left.sup, &left) )
      return FALSE;
   SCIPintervalSetBounds(result, right.inf, left.sup);
   return finiteInterval(*result);
}

/** evaluates every source child, including zero-weight children, before applying its parent */
static SCIP_Bool evaluate(DIAGONAL_EVAL* evaluator, SCIP_EXPR* expression, int depth, SCIP_INTERVAL* result)
{
   SCIP_EXPR** children = SCIPexprGetChildren(expression);
   int nchildren = SCIPexprGetNChildren(expression);
   const char* name = kind(expression);
   SCIP_INTERVAL child;
   int j;

   if( depth > 128 || !spend(evaluator->plan->scip, &evaluator->work) )
      return FALSE;
   if( strcmp(name, "var") == 0 )
   {
      SCIP_VAR* variable = SCIPgetVarExprVar(expression);
      if( variable == evaluator->plan->carrier )
         SCIPintervalSet(result, 0.0);
      else
      {
         for( j = 0; j < evaluator->plan->nvars; ++j )
            if( variable == evaluator->plan->vars[j] )
               break;
         if( j == evaluator->plan->nvars )
            return FALSE;
         SCIPintervalSet(result, evaluator->value);
      }
   }
   else if( strcmp(name, "val") == 0 )
      SCIPintervalSet(result, SCIPgetValueExprValue(expression));
   else if( strcmp(name, "sum") == 0 )
   {
      SCIP_Real* coefficients = SCIPgetCoefsExprSum(expression);
      SCIPintervalSet(result, SCIPgetConstantExprSum(expression));
      if( !finiteInterval(*result) )
         return FALSE;
      for( j = 0; j < nchildren; ++j )
      {
         if( !isfinite(coefficients[j]) || fabs(coefficients[j]) >= INTERVAL_INFINITY
            || !evaluate(evaluator, children[j], depth+1, &child) )
            return FALSE;
         SCIPintervalMulScalar(INTERVAL_INFINITY, &child, child, coefficients[j]);
         SCIPintervalAdd(INTERVAL_INFINITY, result, *result, child);
      }
   }
   else if( strcmp(name, "prod") == 0 )
   {
      SCIPintervalSet(result, SCIPgetCoefExprProduct(expression));
      if( !finiteInterval(*result) )
         return FALSE;
      for( j = 0; j < nchildren; ++j )
      {
         if( !evaluate(evaluator, children[j], depth+1, &child) )
            return FALSE;
         SCIPintervalMul(INTERVAL_INFINITY, result, *result, child);
      }
   }
   else if( strcmp(name, "log") == 0 && nchildren == 1 )
   {
      SCIP_INTERVAL upper;
      if( !evaluate(evaluator, children[0], depth+1, &child)
         || !logPoint(child.inf, evaluator->logtwo, result)
         || !logPoint(child.sup, evaluator->logtwo, &upper) )
         return FALSE;
      result->sup = upper.sup;
   }
   else if( strcmp(name, "pow") == 0 && nchildren == 1 )
   {
      if( !evaluate(evaluator, children[0], depth+1, &child)
         || !powerInterval(evaluator, child, SCIPgetExponentExprPow(expression), result) )
         return FALSE;
   }
   else
      return FALSE;
   return finiteInterval(*result);
}

/** identifies the exact current-variable support; opaque operations are refused */
static SCIP_Bool support(DIAGONAL_PLAN* plan, SCIP_EXPR* expression, int depth, uint64_t* mask)
{
   const char* name = kind(expression);
   int nchildren = SCIPexprGetNChildren(expression);
   SCIP_EXPR** children = SCIPexprGetChildren(expression);
   int j;

   if( depth > 128 || !spend(plan->scip, &plan->work) )
      return FALSE;
   if( strcmp(name, "var") == 0 )
   {
      for( j = 0; j < plan->nvars; ++j )
         if( SCIPgetVarExprVar(expression) == plan->vars[j] )
         {
            *mask |= UINT64_C(1) << j;
            return TRUE;
         }
      return FALSE;
   }
   if( strcmp(name, "val") == 0 )
      return nchildren == 0;
   if( strcmp(name, "sum") != 0 && strcmp(name, "prod") != 0
      && strcmp(name, "log") != 0 && strcmp(name, "pow") != 0 )
      return FALSE;
   for( j = 0; j < nchildren; ++j )
      if( !support(plan, children[j], depth+1, mask) )
         return FALSE;
   return TRUE;
}

/** checks a complete positive product with each current integer variable appearing once */
static SCIP_Bool product(DIAGONAL_PLAN* plan, SCIP_EXPR* expression, int depth, uint64_t* mask)
{
   const char* name = kind(expression);
   int j;

   if( depth > 128 || !spend(plan->scip, &plan->work) )
      return FALSE;
   if( strcmp(name, "var") == 0 )
   {
      for( j = 0; j < plan->nvars; ++j )
         if( SCIPgetVarExprVar(expression) == plan->vars[j] )
         {
            uint64_t bit = UINT64_C(1) << j;
            if( *mask & bit )
               return FALSE;
            *mask |= bit;
            return TRUE;
         }
      return FALSE;
   }
   if( strcmp(name, "val") == 0 )
      return isfinite(SCIPgetValueExprValue(expression)) && SCIPgetValueExprValue(expression) > 0.0;
   if( strcmp(name, "prod") != 0 || !isfinite(SCIPgetCoefExprProduct(expression))
      || SCIPgetCoefExprProduct(expression) <= 0.0 )
      return FALSE;
   for( j = 0; j < SCIPexprGetNChildren(expression); ++j )
      if( !product(plan, SCIPexprGetChildren(expression)[j], depth+1, mask) )
         return FALSE;
   return TRUE;
}

/** exact syntactic equality under renaming the one supported variable */
static SCIP_Bool sameTemplate(DIAGONAL_PLAN* plan, SCIP_EXPR* left, SCIP_EXPR* right, int depth)
{
   const char* name = kind(left);
   int nchildren = SCIPexprGetNChildren(left);
   int j;

   if( depth > 128 || !spend(plan->scip, &plan->work) || strcmp(name, kind(right)) != 0
      || nchildren != SCIPexprGetNChildren(right) )
      return FALSE;
   if( strcmp(name, "var") == 0 )
      return TRUE;
   if( strcmp(name, "val") == 0 )
      return SCIPgetValueExprValue(left) == SCIPgetValueExprValue(right);
   if( strcmp(name, "pow") == 0 && SCIPgetExponentExprPow(left) != SCIPgetExponentExprPow(right) )
      return FALSE;
   if( strcmp(name, "prod") == 0 && SCIPgetCoefExprProduct(left) != SCIPgetCoefExprProduct(right) )
      return FALSE;
   if( strcmp(name, "sum") == 0 )
   {
      if( SCIPgetConstantExprSum(left) != SCIPgetConstantExprSum(right) )
         return FALSE;
      for( j = 0; j < nchildren; ++j )
         if( SCIPgetCoefsExprSum(left)[j] != SCIPgetCoefsExprSum(right)[j] )
            return FALSE;
   }
   for( j = 0; j < nchildren; ++j )
      if( !sameTemplate(plan, SCIPexprGetChildren(left)[j], SCIPexprGetChildren(right)[j], depth+1) )
         return FALSE;
   return TRUE;
}

/** separates additive univariate terms, complete negative product powers, and the carrier */
static SCIP_Bool collect(DIAGONAL_PLAN* plan, SCIP_EXPR* expression, SCIP_Real coefficient, int depth)
{
   const char* name = kind(expression);
   uint64_t mask = 0;
   uint64_t all = plan->nvars == 64 ? UINT64_MAX : (UINT64_C(1) << plan->nvars)-1;
   int j;

   if( depth > 128 || !spend(plan->scip, &plan->work) )
      return FALSE;
   if( strcmp(name, "sum") == 0 )
   {
      for( j = 0; j < SCIPexprGetNChildren(expression); ++j )
      {
         SCIP_Real childcoefficient;
         if( !exactMultiply(coefficient, SCIPgetCoefsExprSum(expression)[j], &childcoefficient)
            || !collect(plan, SCIPexprGetChildren(expression)[j], childcoefficient, depth+1) )
            return FALSE;
      }
      return isfinite(SCIPgetConstantExprSum(expression));
   }
   if( strcmp(name, "var") == 0 && SCIPgetVarExprVar(expression) == plan->carrier )
   {
      ++plan->ncarriers;
      return coefficient == -1.0;
   }
   if( !support(plan, expression, depth, &mask) )
      return FALSE;
   if( mask == 0 )
      return TRUE;
   if( (mask & (mask-1)) == 0 )
   {
      if( plan->nterms == MAXTERMS )
         return FALSE;
      for( j = 0; j < plan->nvars; ++j )
         if( mask == (UINT64_C(1) << j) )
            break;
      plan->terms[plan->nterms] = expression;
      plan->coefficients[plan->nterms] = coefficient;
      plan->owners[plan->nterms++] = j;
      return TRUE;
   }
   if( mask == all && coefficient < 0.0 && strcmp(name, "pow") == 0
      && SCIPexprGetNChildren(expression) == 1 && isfinite(SCIPgetExponentExprPow(expression)) )
   {
      mask = 0;
      if( !product(plan, SCIPexprGetChildren(expression)[0], depth+1, &mask) || mask != all )
         return FALSE;
      ++plan->naggregates;
      return plan->naggregates <= 16;
   }
   return FALSE;
}

/** checks that an inactive variable is a genuine independent finite constant */
static SCIP_Bool constantExtra(SCIP* scip, SCIP_VAR* variable)
{
   SCIP_Real value;
   if( SCIPvarGetStatus(variable) != SCIP_VARSTATUS_FIXED )
      return FALSE;
   value = SCIPvarGetLbGlobal(variable);
   return isfinite(value) && !SCIPisInfinity(scip, fabs(value))
      && value == SCIPvarGetUbGlobal(variable)
      && value >= SCIPvarGetLbLocal(variable) && value <= SCIPvarGetUbLocal(variable)
      && SCIPvarGetNVlbs(variable) == 0 && SCIPvarGetNVubs(variable) == 0
      && SCIPvarGetHolelistGlobal(variable) == NULL && SCIPvarGetHolelistLocal(variable) == NULL;
}

/** rules out unmodeled feasibility owners and solution-enumeration semantics */
static SCIP_Bool completeOwnership(SCIP* scip, int* work)
{
   SCIP_CONSHDLR** handlers = SCIPgetConshdlrs(scip);
   SCIP_VAR** inactive = SCIPgetFixedVars(scip);
   int j;

   /* Removed aggregate variables can retain bounds or integrality conditions
    * on active columns even when no constraint row remains. Genuine constant
    * fixed extras do not couple the active box and can be retained.
    */
   for( j = 0; j < SCIPgetNFixedVars(scip); ++j )
   {
      if( !spend(scip, work) || !constantExtra(scip, inactive[j]) )
         return FALSE;
   }
   if( SCIPgetStage(scip) >= SCIP_STAGE_TRANSFORMED )
   {
      SCIP_VAR** originals = SCIPgetOrigVars(scip);
      for( j = 0; j < SCIPgetNOrigVars(scip); ++j )
      {
         SCIP_VAR* transformed;
         SCIP_VARSTATUS status;
         if( !spend(scip, work) || SCIPvarGetHolelistOriginal(originals[j]) != NULL
            || SCIPgetTransformedVar(scip, originals[j], &transformed) != SCIP_OKAY || transformed == NULL )
            return FALSE;
         status = SCIPvarGetStatus(transformed);
         if( status == SCIP_VARSTATUS_FIXED )
         {
            SCIP_Real value = SCIPvarGetLbGlobal(transformed);
            if( !constantExtra(scip, transformed) || value < SCIPvarGetLbOriginal(originals[j])
               || value > SCIPvarGetUbOriginal(originals[j])
               || (SCIPvarGetType(originals[j]) != SCIP_VARTYPE_CONTINUOUS && value != floor(value)) )
               return FALSE;
         }
         else if( status != SCIP_VARSTATUS_LOOSE && status != SCIP_VARSTATUS_COLUMN )
            return FALSE;
      }
   }
   /* A handler without constraint objects can still impose global feasibility.
    * Only understood default handlers in their ordinary modes are admitted.
    */
   for( j = 0; j < SCIPgetNConshdlrs(scip); ++j )
   {
      const char* name;
      if( !spend(scip, work) )
         return FALSE;
      if( SCIPconshdlrNeedsCons(handlers[j]) )
         continue;
      name = SCIPconshdlrGetName(handlers[j]);
      if( strcmp(name, "integral") != 0 && strcmp(name, "fixedvar") != 0
         && strcmp(name, "components") != 0 && strcmp(name, "countsols") != 0
         && strcmp(name, "benders") != 0 && strcmp(name, "benderslp") != 0
         && strcmp(name, "exactsol") != 0 )
         return FALSE;
      if( strcmp(name, "countsols") == 0 )
      {
         SCIP_Bool active;
         if( SCIPgetBoolParam(scip, "constraints/countsols/active", &active) != SCIP_OKAY || active )
            return FALSE;
      }
   }
   return TRUE;
}

/** recognizes the complete current unconstrained epigraph and identical integer domains/templates */
static SCIP_Bool recognize(SCIP* scip, DIAGONAL_PLAN* plan)
{
   SCIP_CONS* constraint;
   SCIP_VAR** variables = SCIPgetVars(scip);
   SCIP_Bool matched[MAXTERMS];
   int nvariables = SCIPgetNVars(scip);
   int v;
   int j;
   int k;

   memset(plan, 0, sizeof(*plan));
   plan->scip = scip;
   if( SCIPgetObjsense(scip) != SCIP_OBJSENSE_MINIMIZE || SCIPgetNConss(scip) != 1
      || SCIPgetNActivePricers(scip) != 0 || SCIPgetNActiveBenders(scip) != 0
      || !SCIPallowStrongDualReds(scip) || nvariables < 3 || nvariables > MAXVARS+1 )
      return FALSE;
   if( !completeOwnership(scip, &plan->work) )
      return FALSE;
   if( SCIPgetStage(scip) >= SCIP_STAGE_TRANSFORMED && SCIPgetNCliques(scip) != 0 )
      return FALSE;
   constraint = SCIPgetConss(scip)[0];
   if( strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(constraint)), "nonlinear") != 0
      || SCIPconsIsModifiable(constraint) || SCIPconsIsLocal(constraint)
      || (SCIPgetStage(scip) >= SCIP_STAGE_TRANSFORMED
         && (!SCIPconsIsEnabled(constraint) || !SCIPconsIsActive(constraint)))
      || !SCIPconsIsEnforced(constraint) || !SCIPconsIsChecked(constraint)
      || !SCIPisInfinity(scip, -SCIPgetLhsNonlinear(constraint))
      || SCIPgetRhsNonlinear(constraint) != 0.0 )
      return FALSE;
   for( v = 0; v < nvariables; ++v )
   {
      SCIP_VAR* variable = variables[v];
      SCIP_Real lower = SCIPvarGetLbGlobal(variable);
      SCIP_Real upper = SCIPvarGetUbGlobal(variable);
      if( SCIPvarGetNVlbs(variable) != 0 || SCIPvarGetNVubs(variable) != 0 )
         return FALSE;
      if( (SCIPgetStage(scip) >= SCIP_STAGE_TRANSFORMED
            && (SCIPvarGetHolelistGlobal(variable) != NULL || SCIPvarGetHolelistLocal(variable) != NULL))
         || (SCIPgetStage(scip) == SCIP_STAGE_PROBLEM && SCIPvarGetHolelistOriginal(variable) != NULL) )
         return FALSE;
      if( SCIPgetStage(scip) >= SCIP_STAGE_TRANSFORMED
         && (SCIPvarGetNImpls(variable, FALSE) != 0 || SCIPvarGetNImpls(variable, TRUE) != 0) )
         return FALSE;
      if( SCIPvarGetType(variable) == SCIP_VARTYPE_CONTINUOUS )
      {
         if( plan->carrier != NULL || SCIPvarGetObj(variable) != 1.0
            || SCIPvarGetImplType(variable) != SCIP_IMPLINTTYPE_NONE
            || !SCIPisInfinity(scip, -lower) || !SCIPisInfinity(scip, upper) )
            return FALSE;
         plan->carrier = variable;
      }
      else
      {
         int lo;
         int hi;
         if( SCIPvarGetType(variable) != SCIP_VARTYPE_BINARY && SCIPvarGetType(variable) != SCIP_VARTYPE_INTEGER )
            return FALSE;
         if( !isfinite(lower) || !isfinite(upper) || lower < 1.0 || upper > 1e9 || lower > upper
            || SCIPvarGetObj(variable) != 0.0 || plan->nvars == MAXVARS )
            return FALSE;
         lo = (int)ceil(lower);
         hi = (int)floor(upper);
         if( lo > hi || hi-lo >= 64 || (plan->nvars > 0 && (lo != plan->lower || hi != plan->upper)) )
            return FALSE;
         plan->lower = lo;
         plan->upper = hi;
         plan->vars[plan->nvars++] = variable;
      }
   }
   if( plan->carrier == NULL || plan->nvars < 2 )
      return FALSE;
   plan->expression = SCIPgetExprNonlinear(constraint);
   if( !collect(plan, plan->expression, 1.0, 0) || plan->ncarriers != 1 || plan->naggregates == 0 )
      return FALSE;
   for( v = 1; v < plan->nvars; ++v )
   {
      memset(matched, 0, sizeof(matched));
      for( j = 0; j < plan->nterms; ++j )
      {
         if( plan->owners[j] != v )
            continue;
         for( k = 0; k < plan->nterms; ++k )
            if( plan->owners[k] == 0 && !matched[k] && plan->coefficients[k] == plan->coefficients[j]
               && sameTemplate(plan, plan->terms[k], plan->terms[j], 0) )
               break;
         if( k == plan->nterms )
            return FALSE;
         matched[k] = TRUE;
      }
      for( k = 0; k < plan->nterms; ++k )
         if( plan->owners[k] == 0 && !matched[k] )
            return FALSE;
   }
   return TRUE;
}

/** rigorously separates a unique best diagonal; all domain values are evaluated */
static SCIP_Bool uniqueWinner(SCIP* scip, DIAGONAL_PLAN* plan, SCIP_Real* winner)
{
   SCIP_INTERVAL values[64];
   SCIP_INTERVAL third;
   DIAGONAL_EVAL evaluator;
   int best = 0;
   int j;

   memset(&evaluator, 0, sizeof(evaluator));
   evaluator.plan = plan;
   SCIPintervalSet(&third, 1.0);
   SCIPintervalDivScalar(INTERVAL_INFINITY, &third, third, 3.0);
   if( !logSeries(third, &evaluator.logtwo) )
      return FALSE;
   for( j = plan->lower; j <= plan->upper; ++j )
   {
      int position = j-plan->lower;
      if( SCIPisStopped(scip) )
         return FALSE;
      evaluator.value = (SCIP_Real)j;
      if( !evaluate(&evaluator, plan->expression, 0, &values[position]) )
         return FALSE;
      if( values[position].sup < values[best].sup )
         best = position;
   }
   for( j = 0; j <= plan->upper-plan->lower; ++j )
      if( j != best && !(values[best].sup < values[j].inf) )
         return FALSE;
   *winner = (SCIP_Real)(plan->lower+best);
   return TRUE;
}

static SCIP_DECL_PRESOLCOPY(presolCopyDiagonal)
{
   SCIP_CALL( SCIPincludePresolDiagonal(scip) );
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLFREE(presolFreeDiagonal)
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);
   SCIPfreeBlockMemory(scip, &data);
   SCIPpresolSetData(presol, NULL);
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(presolExecDiagonal)
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);
   DIAGONAL_PLAN plan;
   SCIP_Real winner;
   int j;

   *result = SCIP_DIDNOTRUN;
   if( !data->enabled )
      return SCIP_OKAY;
   if( nrounds != 0 || !SCIPintervalHasRoundingControl() || !recognize(scip, &plan)
      || !uniqueWinner(scip, &plan, &winner) )
      return SCIP_OKAY;
   /* Check every current variable before making any change. */
   for( j = 0; j < plan.nvars; ++j )
   {
      if( (SCIPvarGetStatus(plan.vars[j]) != SCIP_VARSTATUS_LOOSE
         && SCIPvarGetStatus(plan.vars[j]) != SCIP_VARSTATUS_COLUMN)
         || winner < SCIPvarGetLbGlobal(plan.vars[j]) || winner > SCIPvarGetUbGlobal(plan.vars[j])
         || winner < SCIPvarGetLbLocal(plan.vars[j]) || winner > SCIPvarGetUbLocal(plan.vars[j]) )
         return SCIP_OKAY;
   }
   *result = SCIP_DIDNOTFIND;
   for( j = 0; j < plan.nvars; ++j )
   {
      SCIP_Bool infeasible;
      SCIP_Bool fixed;
      SCIP_CALL( SCIPfixVar(scip, plan.vars[j], winner, &infeasible, &fixed) );
      assert(!infeasible);
      if( infeasible )
         return SCIP_ERROR;
      if( fixed )
         ++(*nfixedvars);
   }
   SCIPverbMessage(scip, SCIP_VERBLEVEL_NORMAL, NULL,
      "diagonal: certified unique integer optimum; fixing %d coordinates to %.17g\n", plan.nvars, winner);
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

SCIP_RETCODE SCIPincludePresolDiagonal(SCIP* scip)
{
   SCIP_PRESOL* presol;
   SCIP_PRESOLDATA* data;
   SCIP_RETCODE retcode;

   SCIP_CALL( SCIPallocBlockMemory(scip, &data) );
   data->enabled = FALSE;
   retcode = SCIPincludePresolBasic(scip, &presol, PRESOL_NAME,
      "unique diagonal attainment for exchangeable finite integer objectives", 10000000, 1,
      SCIP_PRESOLTIMING_FAST, presolExecDiagonal, data);
   if( retcode != SCIP_OKAY )
   {
      /* The presolver does not own its data until inclusion succeeds. */
      SCIPfreeBlockMemory(scip, &data);
      return retcode;
   }
   SCIP_CALL( SCIPsetPresolCopy(scip, presol, presolCopyDiagonal) );
   SCIP_CALL( SCIPsetPresolFree(scip, presol, presolFreeDiagonal) );
   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/diagonal/enabled",
      "enable certified diagonal attainment for exchangeable finite integer objectives",
      &data->enabled, FALSE, FALSE, NULL, NULL) );
   return SCIP_OKAY;
}
