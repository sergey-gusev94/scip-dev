/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */

/**@file presol_concavecardinality.c
 * @brief exact kinetic minimization of concave rank-one binary cardinality models
 *
 * For F(x)=c+a'x-(u'x)^2/D, D>0, min F equals
 * min_lambda [D lambda^2/4 + min_x (a-lambda u)'x+c].
 * At a fixed lambda, every allowed cardinality uses a prefix of the affine-cost
 * order. All orders are covered by the exact pair-crossing sweep below. Ties do
 * not require enumerating subsets: any minimizing tie choice at a jointly
 * minimizing lambda also minimizes F. We fix one optimum, with strong-dual
 * permission, and leave objective evaluation to the ordinary nonlinear handler.
 */

#include "scip/presol_concavecardinality.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define PRESOL_NAME "concavecardinality"
#define CC_MAXN 70
#define CC_MAXROWS 32
#define CC_MAXTERMS 8192
#define CC_MAXWORK 200000
#define CC_LIMIT INT64_C(1099511627776)

struct SCIP_PresolData
{
   SCIP_Bool enabled;
};

/* The exact bounded kernel requires a compiler with a signed 128-bit integer.
 * Other platforms still register the off-by-default parameter and decline. */
#if defined(__SIZEOF_INT128__)
__extension__ typedef __int128 CC_WIDE;

typedef struct
{
   int first;
   int second;                         /* -1: linear, both -1: constant */
   int64_t value;
} CC_TERM;

typedef struct
{
   CC_TERM* terms;
   int size;
   int capacity;
} CC_TERMS;

typedef struct
{
   int64_t constant;
   int64_t linear[CC_MAXN + 1];
   int64_t quadratic[CC_MAXN][CC_MAXN]; /* diagonal squares are retained */
} CC_POLY;

typedef struct
{
   SCIP* scip;
   SCIP_VAR* vars[CC_MAXN + 1];         /* Boolean coordinates, then carrier */
   SCIP_EXPR* liveexpr;
   CC_POLY polynomial;
   CC_POLY rowpolynomial;              /* carrier row alone, before objective costs */
   int n;
   int lower;
   int upper;
   int sign;
   int work;
   SCIP_Real started;
   int64_t u[CC_MAXN];
   int64_t denominator;
   int point[CC_MAXN];
   CC_WIDE optimum;
   SCIP_Bool usedchord;
} CC_PLAN;

typedef struct
{
   int64_t numerator;
   int64_t denominator;
   int left;
   int right;
} CC_EVENT;

typedef struct
{
   int index;
   int64_t a;
   int64_t u;
} CC_LINE;

static SCIP_Bool spend(CC_PLAN* plan)
{
   ++plan->work;
   return plan->work <= CC_MAXWORK && (plan->work % 64 != 0
      || (!SCIPisStopped(plan->scip) && SCIPgetSolvingTime(plan->scip) - plan->started <= 0.1));
}

static SCIP_Bool integerValue(SCIP_Real value, int64_t* result)
{
   if( !isfinite(value) || fabs(value) > (SCIP_Real)CC_LIMIT || trunc(value) != value )
      return FALSE;
   *result = (int64_t)value;
   return TRUE;
}

static SCIP_Bool bounded(CC_WIDE value, int64_t* result)
{
   if( value < -CC_LIMIT || value > CC_LIMIT )
      return FALSE;
   *result = (int64_t)value;
   return TRUE;
}

static int variableIndex(const CC_PLAN* plan, SCIP_VAR* variable)
{
   int i;
   for( i = 0; i <= plan->n; ++i )
      if( plan->vars[i] == variable )
         return i;
   return -1;
}

/* Term vectors keep parsing sparse. Every produced/copy term is charged, and
 * full child traversal precedes multiplication even under zero coefficients. */
static SCIP_RETCODE appendTerm(CC_PLAN* plan, CC_TERMS* output, CC_TERM term, SCIP_Bool* valid)
{
   if( !spend(plan) || output->size == CC_MAXTERMS )
   {
      *valid = FALSE;
      return SCIP_OKAY;
   }
   if( output->size == output->capacity )
   {
      int capacity = output->capacity == 0 ? 4 : 2 * output->capacity;
      CC_TERM* memory = (CC_TERM*)realloc(output->terms, (size_t)capacity * sizeof(*memory));
      if( memory == NULL )
         return SCIP_NOMEMORY;
      output->terms = memory;
      output->capacity = capacity;
   }
   output->terms[output->size++] = term;
   return SCIP_OKAY;
}

static SCIP_RETCODE multiplyTerms(CC_PLAN* plan, const CC_TERMS* left, const CC_TERMS* right,
   CC_TERMS* output, SCIP_Bool* valid)
{
   int i;
   int j;
   for( i = 0; i < left->size && *valid; ++i )
      for( j = 0; j < right->size && *valid; ++j )
      {
         int indices[4];
         int size = 0;
         CC_TERM term;
         if( left->terms[i].first >= 0 ) indices[size++] = left->terms[i].first;
         if( left->terms[i].second >= 0 ) indices[size++] = left->terms[i].second;
         if( right->terms[j].first >= 0 ) indices[size++] = right->terms[j].first;
         if( right->terms[j].second >= 0 ) indices[size++] = right->terms[j].second;
         if( size > 2 || !bounded((CC_WIDE)left->terms[i].value * right->terms[j].value, &term.value) )
         {
            *valid = FALSE;
            break;
         }
         term.first = size == 0 ? -1 : indices[0];
         term.second = size < 2 ? -1 : indices[1];
         if( term.second >= 0 && term.first > term.second )
         {
            int temporary = term.first;
            term.first = term.second;
            term.second = temporary;
         }
         SCIP_CALL( appendTerm(plan, output, term, valid) );
      }
   return SCIP_OKAY;
}

static SCIP_RETCODE parseTerms(CC_PLAN* plan, SCIP_EXPR* expression, int depth,
   CC_TERMS* output, SCIP_Bool* valid)
{
   const char* name = SCIPexprhdlrGetName(SCIPexprGetHdlr(expression));
   SCIP_EXPR** children = SCIPexprGetChildren(expression);
   int nchildren = SCIPexprGetNChildren(expression);
   CC_TERMS child = {NULL, 0, 0};
   CC_TERMS next = {NULL, 0, 0};
   CC_TERM term = {-1, -1, 0};
   SCIP_RETCODE code = SCIP_OKAY;
   int i;

   if( depth > 64 || !spend(plan) || nchildren > CC_MAXWORK - plan->work )
      goto REFUSE;
   if( strcmp(name, "var") == 0 )
   {
      term.first = variableIndex(plan, SCIPgetVarExprVar(expression));
      term.value = 1;
      if( term.first < 0 ) goto REFUSE;
      return appendTerm(plan, output, term, valid);
   }
   if( strcmp(name, "val") == 0 )
   {
      if( !integerValue(SCIPgetValueExprValue(expression), &term.value) ) goto REFUSE;
      return appendTerm(plan, output, term, valid);
   }
   if( strcmp(name, "sum") == 0 )
   {
      if( !integerValue(SCIPgetConstantExprSum(expression), &term.value) ) goto REFUSE;
      code = appendTerm(plan, output, term, valid);
      for( i = 0; i < nchildren && *valid && code == SCIP_OKAY; ++i )
      {
         int64_t scale;
         int j;
         if( !integerValue(SCIPgetCoefsExprSum(expression)[i], &scale) ) goto REFUSE;
         code = parseTerms(plan, children[i], depth + 1, &child, valid);
         for( j = 0; j < child.size && *valid && code == SCIP_OKAY; ++j )
         {
            term = child.terms[j];
            if( !bounded((CC_WIDE)term.value * scale, &term.value) ) goto REFUSE;
            code = appendTerm(plan, output, term, valid);
         }
         free(child.terms);
         memset(&child, 0, sizeof(child));
      }
   }
   else if( strcmp(name, "prod") == 0 )
   {
      if( !integerValue(SCIPgetCoefExprProduct(expression), &term.value) ) goto REFUSE;
      code = appendTerm(plan, output, term, valid);
      for( i = 0; i < nchildren && *valid && code == SCIP_OKAY; ++i )
      {
         code = parseTerms(plan, children[i], depth + 1, &child, valid);
         if( *valid && code == SCIP_OKAY ) code = multiplyTerms(plan, output, &child, &next, valid);
         free(child.terms);
         memset(&child, 0, sizeof(child));
         free(output->terms);
         *output = next;
         memset(&next, 0, sizeof(next));
      }
   }
   else if( strcmp(name, "pow") == 0 )
   {
      SCIP_Real exponent = SCIPgetExponentExprPow(expression);
      if( nchildren != 1 || (exponent != 0.0 && exponent != 1.0 && exponent != 2.0) ) goto REFUSE;
      code = parseTerms(plan, children[0], depth + 1, &child, valid);
      if( *valid && code == SCIP_OKAY )
      {
         if( exponent == 0.0 )
         {
            term.value = 1;
            code = appendTerm(plan, output, term, valid);
         }
         else if( exponent == 1.0 )
         {
            *output = child;
            memset(&child, 0, sizeof(child));
         }
         else code = multiplyTerms(plan, &child, &child, output, valid);
      }
   }
   else goto REFUSE;
   goto CLEANUP;

REFUSE:
   *valid = FALSE;
CLEANUP:
   free(next.terms);
   free(child.terms);
   return code;
}

static SCIP_RETCODE polynomial(CC_PLAN* plan, SCIP_EXPR* expression, CC_POLY* result,
   SCIP_Bool* valid)
{
   CC_TERMS terms = {NULL, 0, 0};
   SCIP_RETCODE code;
   int i;
   memset(result, 0, sizeof(*result));
   code = parseTerms(plan, expression, 0, &terms, valid);
   for( i = 0; i < terms.size && *valid && code == SCIP_OKAY; ++i )
   {
      CC_TERM term = terms.terms[i];
      int64_t* target;
      if( !spend(plan) ) { *valid = FALSE; break; }
      if( term.first < 0 ) target = &result->constant;
      else if( term.second < 0 ) target = &result->linear[term.first];
      else
      {
         if( term.second == plan->n ) { *valid = FALSE; break; }
         target = &result->quadratic[term.first][term.second];
      }
      if( !bounded((CC_WIDE)*target + (CC_WIDE)plan->sign * term.value, target) ) *valid = FALSE;
   }
   free(terms.terms);
   return code;
}

static SCIP_Bool cardinalityRow(CC_PLAN* plan, SCIP_CONS* constraint, SCIP_Bool intersect)
{
   SCIP_VAR** variables = SCIPgetVarsLinear(plan->scip, constraint);
   SCIP_Real* values = SCIPgetValsLinear(plan->scip, constraint);
   SCIP_Real lhs = SCIPgetLhsLinear(plan->scip, constraint);
   SCIP_Real rhs = SCIPgetRhsLinear(plan->scip, constraint);
   SCIP_Real orientation;
   SCIP_Bool seen[CC_MAXN] = {FALSE};
   int i;
   if( SCIPgetNVarsLinear(plan->scip, constraint) != plan->n || isnan(lhs) || isnan(rhs) ) return FALSE;
   orientation = values[0];
   if( orientation != 1.0 && orientation != -1.0 ) return FALSE;
   if( orientation == -1.0 )
   {
      SCIP_Real temporary = lhs;
      lhs = -rhs;
      rhs = -temporary;
   }
   for( i = 0; i < plan->n; ++i )
   {
      int index = variableIndex(plan, variables[i]);
      if( !spend(plan) || index < 0 || index >= plan->n || seen[index] || values[i] != orientation ) return FALSE;
      seen[index] = TRUE;
   }
   if( intersect )
   {
      /* Cast only endpoints already known to lie within the bounded count range. */
      if( lhs > plan->n || rhs < 0.0 ) return FALSE;
      if( lhs > 0.0 ) plan->lower = MAX(plan->lower, (int)ceil(lhs));
      if( rhs < plan->n ) plan->upper = MIN(plan->upper, (int)floor(rhs));
   }
   return plan->lower <= plan->upper;
}

static SCIP_RETCODE recognize(CC_PLAN* plan, SCIP_Bool* valid)
{
   SCIP* scip = plan->scip;
   SCIP_VAR** variables = SCIPgetOrigVars(scip);
   SCIP_CONS* epigraph = NULL;
   int nvariables = SCIPgetNOrigVars(scip);
   int nrows = 0;
   int pivot = -1;
   int i;
   int j;
   if( nvariables < 2 || nvariables > CC_MAXN + 1 ) goto REFUSE;
   plan->n = nvariables - 1;
   plan->lower = 0;
   plan->upper = plan->n;
   plan->sign = SCIPgetObjsense(scip) == SCIP_OBJSENSE_MINIMIZE ? 1 : -1;
   for( i = 0, j = 0; i < nvariables; ++i )
   {
      SCIP_VAR* variable = variables[i];
      if( SCIPvarGetType(variable) == SCIP_VARTYPE_CONTINUOUS )
      {
         if( plan->vars[plan->n] != NULL || SCIPvarGetObj(variable) != 1.0
            || SCIPvarGetImplType(variable) != SCIP_IMPLINTTYPE_NONE
            || !SCIPisInfinity(scip, -SCIPvarGetLbOriginal(variable))
            || !SCIPisInfinity(scip, SCIPvarGetUbOriginal(variable)) ) goto REFUSE;
         plan->vars[plan->n] = variable;
      }
      else
      {
         if( j == plan->n || (SCIPvarGetType(variable) != SCIP_VARTYPE_BINARY
               && SCIPvarGetType(variable) != SCIP_VARTYPE_INTEGER)
            || !isfinite(SCIPvarGetObj(variable)) || SCIPvarGetLbOriginal(variable) != 0.0
            || SCIPvarGetUbOriginal(variable) != 1.0 ) goto REFUSE;
         plan->vars[j++] = variable;
      }
   }
   if( plan->vars[plan->n] == NULL ) goto REFUSE;
   for( i = 0; i < SCIPgetNOrigConss(scip); ++i )
   {
      SCIP_CONS* cons = SCIPgetOrigConss(scip)[i];
      const char* name = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      if( !spend(plan) || SCIPconsIsLocal(cons) || SCIPconsIsModifiable(cons)
         || !SCIPconsIsChecked(cons) || !SCIPconsIsEnforced(cons) ) goto REFUSE;
      if( strcmp(name, "linear") == 0 )
      {
         if( ++nrows > CC_MAXROWS || !cardinalityRow(plan, cons, TRUE) ) goto REFUSE;
      }
      else if( strcmp(name, "nonlinear") == 0 )
      {
         if( epigraph != NULL || (plan->sign == 1
               ? !SCIPisInfinity(scip, -SCIPgetLhsNonlinear(cons)) || SCIPgetRhsNonlinear(cons) != 0.0
               : SCIPgetLhsNonlinear(cons) != 0.0 || !SCIPisInfinity(scip, SCIPgetRhsNonlinear(cons))) ) goto REFUSE;
         epigraph = cons;
      }
      else goto REFUSE;
   }
   if( epigraph == NULL || nrows == 0 ) goto REFUSE;
   SCIP_CALL( polynomial(plan, SCIPgetExprNonlinear(epigraph), &plan->polynomial, valid) );
   if( !*valid || plan->polynomial.linear[plan->n] != -plan->sign ) goto REFUSE;
   plan->rowpolynomial = plan->polynomial;
   for( i = 0; i < plan->n; ++i )
   {
      int64_t cost;
      if( !integerValue(SCIPvarGetObj(plan->vars[i]),&cost)
         || !bounded((CC_WIDE)plan->polynomial.linear[i] + (CC_WIDE)plan->sign * cost,
            &plan->polynomial.linear[i]) ) goto REFUSE;
   }
   for( i = 0; i < plan->n; ++i )
      if( plan->polynomial.quadratic[i][i] < 0 && pivot < 0 ) pivot = i;
   if( pivot < 0 ) goto REFUSE;
   plan->denominator = -4 * plan->polynomial.quadratic[pivot][pivot];
   for( i = 0; i < plan->n; ++i )
      plan->u[i] = i == pivot ? 2 * plan->polynomial.quadratic[i][i]
         : plan->polynomial.quadratic[MIN(i,pivot)][MAX(i,pivot)];
   for( i = 0; i < plan->n; ++i )
      for( j = i; j < plan->n; ++j )
      {
         int64_t hij = (i == j ? 2 : 1) * plan->polynomial.quadratic[i][j];
         int64_t hpp = 2 * plan->polynomial.quadratic[pivot][pivot];
         if( !spend(plan) || (CC_WIDE)hij * hpp != (CC_WIDE)plan->u[i] * plan->u[j] ) goto REFUSE;
      }
   return SCIP_OKAY;
REFUSE:
   *valid = FALSE;
   return SCIP_OKAY;
}

static int compareEvents(const void* left, const void* right)
{
   const CC_EVENT* a = (const CC_EVENT*)left;
   const CC_EVENT* b = (const CC_EVENT*)right;
   CC_WIDE difference = (CC_WIDE)a->numerator * b->denominator - (CC_WIDE)b->numerator * a->denominator;
   return difference < 0 ? -1 : difference > 0;
}

static int compareInitial(const void* left, const void* right)
{
   const CC_LINE* a = (const CC_LINE*)left;
   const CC_LINE* b = (const CC_LINE*)right;
   if( a->u != b->u ) return a->u < b->u ? -1 : 1;
   if( a->a != b->a ) return a->a < b->a ? -1 : 1;
   return a->index - b->index;
}

static int compareAfter(const void* left, const void* right)
{
   const CC_LINE* a = (const CC_LINE*)left;
   const CC_LINE* b = (const CC_LINE*)right;
   if( a->u != b->u ) return a->u > b->u ? -1 : 1;
   return a->index - b->index;
}

static int root(int* parent, int index)
{
   while( parent[index] != index )
   {
      parent[index] = parent[parent[index]];
      index = parent[index];
   }
   return index;
}

static SCIP_Bool verifyPoint(const CC_PLAN* plan)
{
   CC_WIDE value = plan->polynomial.constant;
   int count = 0;
   int i;
   int j;
   for( i = 0; i < plan->n; ++i )
      if( plan->point[i] )
      {
         ++count;
         value += plan->polynomial.linear[i] + plan->polynomial.quadratic[i][i];
         for( j = i + 1; j < plan->n; ++j )
            if( plan->point[j] ) value += plan->polynomial.quadratic[i][j];
      }
   return count >= plan->lower && count <= plan->upper
      && value * plan->denominator == plan->optimum;
}

typedef struct
{
   int index;
   int64_t u;
   CC_WIDE score;
} CC_CHORD_LINE;

static int compareChordLow(const void* left, const void* right)
{
   const CC_CHORD_LINE* a = (const CC_CHORD_LINE*)left;
   const CC_CHORD_LINE* b = (const CC_CHORD_LINE*)right;
   if( a->score != b->score ) return a->score < b->score ? -1 : 1;
   if( a->u != b->u ) return a->u < b->u ? -1 : 1;
   return a->index - b->index;
}

static int compareChordHigh(const void* left, const void* right)
{
   const CC_CHORD_LINE* a = (const CC_CHORD_LINE*)left;
   const CC_CHORD_LINE* b = (const CC_CHORD_LINE*)right;
   if( a->score != b->score ) return a->score < b->score ? -1 : 1;
   if( a->u != b->u ) return a->u > b->u ? -1 : 1;
   return a->index - b->index;
}

/* Cheap chord certificate: -r^2 >= -(l+h)r+l*h on the complete attainable
 * range [l,h]. A minimizing affine witness at either endpoint attains the bound.
 * Opposite u tie orders find an endpoint witness whenever one exists. */
static SCIP_Bool chord(CC_PLAN* plan, SCIP_Bool* certified)
{
   CC_LINE weights[CC_MAXN];
   CC_CHORD_LINE order[CC_MAXN];
   int64_t prefix[CC_MAXN + 1];
   int64_t low = 0;
   int64_t high = 0;
   CC_WIDE lowerbound = 0;
   SCIP_Bool haverange = FALSE;
   SCIP_Bool havebound = FALSE;
   int bestcount = -1;
   int bestmode = -1;
   int mode;
   int i;
   *certified = FALSE;
   for( i = 0; i < plan->n; ++i )
   {
      weights[i].index = i;
      weights[i].u = plan->u[i];
      weights[i].a = 0;
   }
   qsort(weights,(size_t)plan->n,sizeof(*weights),compareInitial);
   prefix[0] = 0;
   for( i = 0; i < plan->n; ++i ) prefix[i+1] = prefix[i] + weights[i].u;
   for( i = plan->lower; i <= plan->upper; ++i )
   {
      int64_t minimum = prefix[i];
      int64_t maximum = prefix[plan->n] - prefix[plan->n-i];
      if( !spend(plan) ) return FALSE;
      if( !haverange || minimum < low ) low = minimum;
      if( !haverange || maximum > high ) high = maximum;
      haverange = TRUE;
   }
   for( i = 0; i < plan->n; ++i )
   {
      order[i].index = i;
      order[i].u = plan->u[i];
      order[i].score = (CC_WIDE)plan->polynomial.linear[i] * plan->denominator
         - ((CC_WIDE)low + high) * plan->u[i];
   }
   for( mode = 0; mode < 2; ++mode )
   {
      CC_WIDE sum = 0;
      int64_t sumu = 0;
      qsort(order,(size_t)plan->n,sizeof(*order),mode == 0 ? compareChordLow : compareChordHigh);
      for( i = 0; i <= plan->n; ++i )
      {
         if( !spend(plan) ) return FALSE;
         if( i >= plan->lower && i <= plan->upper )
         {
            CC_WIDE value = (CC_WIDE)plan->polynomial.constant * plan->denominator + (CC_WIDE)low * high + sum;
            if( !havebound || value < lowerbound )
            {
               lowerbound = value;
               havebound = TRUE;
               bestcount = -1;
            }
            if( value == lowerbound && (sumu == low || sumu == high) )
            {
               bestcount = i;
               bestmode = mode;
            }
         }
         if( i < plan->n )
         {
            sum += order[i].score;
            sumu += order[i].u;
         }
      }
   }
   if( bestcount < 0 ) return TRUE;
   qsort(order,(size_t)plan->n,sizeof(*order),bestmode == 0 ? compareChordLow : compareChordHigh);
   memset(plan->point,0,sizeof(plan->point));
   for( i = 0; i < bestcount; ++i ) plan->point[order[i].index] = 1;
   plan->optimum = lowerbound;
   *certified = verifyPoint(plan);
   plan->usedchord = *certified;
   return *certified;
}

/* One sweep records the best event/count. A second stops at that event and
 * constructs the single witness, rather than copying O(n) points per candidate. */
static SCIP_Bool sweep(CC_PLAN* plan)
{
   CC_EVENT events[CC_MAXN * (CC_MAXN - 1) / 2];
   CC_LINE order[CC_MAXN];
   int positions[CC_MAXN];
   int64_t prefixa[CC_MAXN + 1];
   int64_t prefixu[CC_MAXN + 1];
   int nevents = 0;
   int bestevent = -1;
   int bestcount = -1;
   int iteration;
   int i;
   int j;
   for( i = 0; i < plan->n; ++i )
      for( j = i + 1; j < plan->n; ++j )
      {
         if( !spend(plan) ) return FALSE;
         if( plan->u[i] != plan->u[j] )
         {
            CC_EVENT* event = &events[nevents++];
            event->left = i;
            event->right = j;
            event->numerator = plan->polynomial.linear[i] - plan->polynomial.linear[j];
            event->denominator = plan->u[i] - plan->u[j];
            if( event->denominator < 0 )
            {
               event->numerator = -event->numerator;
               event->denominator = -event->denominator;
            }
         }
      }
   qsort(events, (size_t)nevents, sizeof(*events), compareEvents);
   for( iteration = 0; iteration < 2; ++iteration )
   {
      int cursor = 0;
      int parent[CC_MAXN];
      for( i = 0; i < plan->n; ++i ) parent[i] = -1;
      for( i = 0; i < plan->n; ++i )
      {
         order[i].index = i;
         order[i].a = plan->polynomial.linear[i];
         order[i].u = plan->u[i];
      }
      qsort(order, (size_t)plan->n, sizeof(*order), compareInitial);
      prefixa[0] = prefixu[0] = 0;
      for( i = 0; i < plan->n; ++i )
      {
         if( !spend(plan) ) return FALSE;
         positions[order[i].index] = i;
         prefixa[i+1] = prefixa[i] + order[i].a;
         prefixu[i+1] = prefixu[i] + order[i].u;
      }
      if( iteration == 0 )
         for( i = plan->lower; i <= plan->upper; ++i )
         {
            if( !spend(plan) ) return FALSE;
            CC_WIDE value = ((CC_WIDE)plan->polynomial.constant + prefixa[i]) * plan->denominator
               - (CC_WIDE)prefixu[i] * prefixu[i];
            if( bestcount < 0 || value < plan->optimum )
            {
               plan->optimum = value;
               bestcount = i;
            }
         }
      while( cursor < nevents && !(iteration == 1 && cursor > bestevent) )
      {
         int touched[CC_MAXN];
         int low[CC_MAXN];
         int high[CC_MAXN];
         int sizes[CC_MAXN];
         CC_WIDE heights[CC_MAXN];
         int changed[CC_MAXN];
         int ntouched = 0;
         int nchanged = 0;
         int end = cursor + 1;
         if( !spend(plan) ) return FALSE;
         while( end < nevents && compareEvents(&events[cursor], &events[end]) == 0 ) ++end;
         for( i = cursor; i < end; ++i )
         {
            int endpoints[2];
            endpoints[0] = events[i].left;
            endpoints[1] = events[i].right;
            for( j = 0; j < 2; ++j )
               if( parent[endpoints[j]] < 0 )
               {
                  int index = endpoints[j];
                  parent[index] = index;
                  touched[ntouched++] = index;
                  low[index] = plan->n;
                  high[index] = -1;
                  sizes[index] = 0;
               }
            parent[root(parent, events[i].left)] = root(parent, events[i].right);
         }
         for( i = 0; i < ntouched; ++i )
         {
            int index = touched[i];
            int component = root(parent,index);
            CC_WIDE height = (CC_WIDE)plan->polynomial.linear[index] * events[cursor].denominator
               - (CC_WIDE)events[cursor].numerator * plan->u[index];
            if( !spend(plan) || (sizes[component] > 0 && heights[component] != height) ) return FALSE;
            heights[component] = height;
            ++sizes[component];
            low[component] = MIN(low[component],positions[index]);
            high[component] = MAX(high[component],positions[index]);
         }
         for( i = 0; i < ntouched; ++i )
         {
            int component = touched[i];
            if( parent[component] == component )
            {
               if( high[component] - low[component] + 1 != sizes[component] ) return FALSE;
               qsort(order + low[component], (size_t)sizes[component], sizeof(*order), compareAfter);
               for( j = low[component]; j <= high[component]; ++j )
               {
                  if( !spend(plan) ) return FALSE;
                  positions[order[j].index] = j;
                  prefixa[j+1] = prefixa[j] + order[j].a;
                  prefixu[j+1] = prefixu[j] + order[j].u;
                  if( j < high[component] ) changed[nchanged++] = j+1;
               }
            }
         }
         if( iteration == 0 )
            for( i = 0; i < nchanged; ++i )
               if( changed[i] >= plan->lower && changed[i] <= plan->upper )
               {
                  int count = changed[i];
                  CC_WIDE value = ((CC_WIDE)plan->polynomial.constant + prefixa[count]) * plan->denominator
                     - (CC_WIDE)prefixu[count] * prefixu[count];
                  if( value < plan->optimum )
                  {
                     plan->optimum = value;
                     bestevent = cursor;
                     bestcount = count;
                  }
               }
         for( i = 0; i < ntouched; ++i ) parent[touched[i]] = -1;
         cursor = end;
      }
      if( iteration == 1 )
         for( i = 0; i < bestcount; ++i ) plan->point[order[i].index] = 1;
   }
   return verifyPoint(plan);
}

static SCIP_Bool optimize(CC_PLAN* plan)
{
   SCIP_Bool certified;
   memset(plan->point,0,sizeof(plan->point));
   plan->usedchord = FALSE;
   if( !chord(plan,&certified) ) return FALSE;
   return certified || sweep(plan);
}

static SCIP_Bool knownOwners(SCIP* scip)
{
   SCIP_CONSHDLR** handlers = SCIPgetConshdlrs(scip);
   int i;
   for( i = 0; i < SCIPgetNConshdlrs(scip); ++i )
      if( !SCIPconshdlrNeedsCons(handlers[i]) )
      {
         const char* name = SCIPconshdlrGetName(handlers[i]);
         if( strcmp(name,"integral") != 0 && strcmp(name,"fixedvar") != 0
            && strcmp(name,"components") != 0 && strcmp(name,"countsols") != 0
            && strcmp(name,"benders") != 0 && strcmp(name,"benderslp") != 0
            && strcmp(name,"exactsol") != 0 ) return FALSE;
         if( strcmp(name,"countsols") == 0 )
         {
            SCIP_Bool active;
            if( SCIPgetBoolParam(scip,"constraints/countsols/active",&active) != SCIP_OKAY || active ) return FALSE;
         }
      }
   return TRUE;
}

static SCIP_RETCODE liveMatches(CC_PLAN* plan, SCIP_VAR** mapped, SCIP_Bool* valid)
{
   SCIP* scip = plan->scip;
   CC_PLAN* live;
   SCIP_RETCODE retcode = SCIP_OKAY;
   int i;
   SCIP_CALL( SCIPallocClearBufferArray(scip, &live, 1) );
   live->scip = scip;
   live->n = plan->n;
   live->lower = plan->lower;
   live->upper = plan->upper;
   live->sign = plan->sign;
   live->started = plan->started;
   live->work = plan->work;
   for( i = 0; i <= plan->n; ++i )
   {
      SCIP_VAR* var;
      SCIP_CALL_TERMINATE( retcode, SCIPgetTransformedVar(scip, plan->vars[i], &var), CLEANUP );
      mapped[i] = live->vars[i] = var;
      if( SCIPvarGetStatus(var) != SCIP_VARSTATUS_LOOSE
         || SCIPvarGetLbGlobal(var) != SCIPvarGetLbOriginal(plan->vars[i])
         || SCIPvarGetUbGlobal(var) != SCIPvarGetUbOriginal(plan->vars[i])
         || SCIPvarGetLbLocal(var) != SCIPvarGetLbGlobal(var) || SCIPvarGetUbLocal(var) != SCIPvarGetUbGlobal(var)
         || (i == plan->n ? SCIPvarGetType(var) != SCIP_VARTYPE_CONTINUOUS
            : SCIPvarGetType(var) != SCIP_VARTYPE_BINARY && SCIPvarGetType(var) != SCIP_VARTYPE_INTEGER)
         || SCIPvarGetNVlbs(var) != 0 || SCIPvarGetNVubs(var) != 0
         || SCIPvarGetNImpls(var,FALSE) != 0 || SCIPvarGetNImpls(var,TRUE) != 0
         || SCIPvarGetHolelistOriginal(plan->vars[i]) != NULL
         || SCIPvarGetHolelistGlobal(var) != NULL || SCIPvarGetHolelistLocal(var) != NULL
         || SCIPvarGetObj(var) != plan->sign * SCIPvarGetObj(plan->vars[i])
         || (i == plan->n && SCIPvarGetImplType(var) != SCIP_IMPLINTTYPE_NONE) ) goto REFUSE;
   }
   for( i = 0; i < SCIPgetNOrigConss(scip); ++i )
   {
      SCIP_CONS* source = SCIPgetOrigConss(scip)[i];
      SCIP_CONS* current;
      const char* name = SCIPconshdlrGetName(SCIPconsGetHdlr(source));
      SCIP_CALL_TERMINATE( retcode, SCIPgetTransformedCons(scip, source, &current), CLEANUP );
      if( current == NULL || SCIPconsIsDeleted(current) || !SCIPconsIsActive(current)
         || !SCIPconsIsEnabled(current) || !SCIPconsIsChecked(current) || !SCIPconsIsEnforced(current)
         || SCIPconsIsLocal(current) || SCIPconsIsModifiable(current)
         || strcmp(name, SCIPconshdlrGetName(SCIPconsGetHdlr(current))) != 0 ) goto REFUSE;
      if( strcmp(name,"linear") == 0 )
      {
         if( SCIPgetLhsLinear(scip,current) != SCIPgetLhsLinear(scip,source)
            || SCIPgetRhsLinear(scip,current) != SCIPgetRhsLinear(scip,source)
            || SCIPgetNVarsLinear(scip,current) != plan->n
            || SCIPgetValsLinear(scip,current)[0] != SCIPgetValsLinear(scip,source)[0]
            || !cardinalityRow(live,current,FALSE) ) goto REFUSE;
      }
      else
      {
         if( SCIPgetLhsNonlinear(current) != SCIPgetLhsNonlinear(source)
            || SCIPgetRhsNonlinear(current) != SCIPgetRhsNonlinear(source) ) goto REFUSE;
         SCIP_CALL_TERMINATE( retcode, polynomial(live,SCIPgetExprNonlinear(current),&live->polynomial,valid), CLEANUP );
         if( !*valid || memcmp(&live->polynomial,&plan->rowpolynomial,sizeof(CC_POLY)) != 0 ) goto REFUSE;
         plan->liveexpr = SCIPgetExprNonlinear(current);
      }
   }
   plan->work = live->work;
   goto CLEANUP;
REFUSE:
   *valid = FALSE;
CLEANUP:
   SCIPfreeBufferArray(scip, &live);
   return retcode;
}
#endif

static SCIP_DECL_PRESOLCOPY(presolCopyConcavecardinality)
{
   SCIP_CALL( SCIPincludePresolConcavecardinality(scip) );
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLFREE(presolFreeConcavecardinality)
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);
   SCIPfreeBlockMemory(scip,&data);
   SCIPpresolSetData(presol,NULL);
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(presolExecConcavecardinality)
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);
   *result = SCIP_DIDNOTRUN;
   if( !data->enabled ) return SCIP_OKAY;
#if defined(__SIZEOF_INT128__)
   {
      CC_PLAN* plan;
      SCIP_VAR* mapped[CC_MAXN + 1];
      SCIP_SOL* solution = NULL;
      SCIP_Bool valid = TRUE;
      SCIP_Bool reopt;
      SCIP_Real value;
      SCIP_RETCODE retcode = SCIP_OKAY;
      int i;
      SCIP_CALL( SCIPgetBoolParam(scip,"reoptimization/enable",&reopt) );
      if( nrounds != 0 || reopt || !SCIPallowStrongDualReds(scip) || !knownOwners(scip)
         || SCIPgetNActivePricers(scip) != 0 || SCIPgetNActiveBenders(scip) != 0
         || SCIPgetNCliques(scip) != 0 || SCIPgetNFixedVars(scip) != 0
         || SCIPgetNOrigVars(scip) < 2 || SCIPgetNOrigVars(scip) > CC_MAXN + 1
         || SCIPgetNVars(scip) != SCIPgetNOrigVars(scip)
         || SCIPgetNOrigConss(scip) < 2 || SCIPgetNOrigConss(scip) > CC_MAXROWS + 1
         || SCIPgetNConss(scip) != SCIPgetNOrigConss(scip) ) return SCIP_OKAY;
      *result = SCIP_DIDNOTFIND;
      SCIP_CALL( SCIPallocClearBufferArray(scip,&plan,1) );
      plan->scip = scip;
      plan->started = SCIPgetSolvingTime(scip);
      SCIP_CALL_TERMINATE( retcode, recognize(plan,&valid), CLEANUP );
      if( !valid ) goto CLEANUP;
      SCIP_CALL_TERMINATE( retcode, liveMatches(plan,mapped,&valid), CLEANUP );
      if( !valid || !optimize(plan) || SCIPisStopped(scip) ) goto CLEANUP;
      {
         SCIP_SOL* created = NULL;
         /* A failed constructor may leave incomplete output unsafe to free. */
         SCIP_CALL_TERMINATE( retcode, SCIPcreateSol(scip,&created,NULL), CLEANUP );
         solution = created;
      }
      for( i = 0; i < plan->n; ++i ) SCIP_CALL_TERMINATE( retcode, SCIPsetSolVal(scip,solution,mapped[i],plan->point[i]), CLEANUP );
      SCIP_CALL_TERMINATE( retcode, SCIPsetSolVal(scip,solution,mapped[plan->n],0.0), CLEANUP );
      SCIP_CALL_TERMINATE( retcode, SCIPevalExpr(scip,plan->liveexpr,solution,0), CLEANUP );
      value = SCIPexprGetEvalValue(plan->liveexpr);
      if( !isfinite(value) || SCIPisInfinity(scip,fabs(value)) ) goto CLEANUP;
      SCIP_CALL_TERMINATE( retcode, SCIPsetSolVal(scip,solution,mapped[plan->n],value), CLEANUP );
      SCIP_CALL_TERMINATE( retcode, SCIPcheckSolOrig(scip,solution,&valid,FALSE,TRUE), CLEANUP );
      if( valid ) SCIP_CALL_TERMINATE( retcode, SCIPcheckSol(scip,solution,FALSE,TRUE,TRUE,TRUE,TRUE,&valid), CLEANUP );
      if( !valid || SCIPisStopped(scip) ) goto CLEANUP;
      SCIPverbMessage(scip,SCIP_VERBLEVEL_NORMAL,NULL,
         "concavecardinality: certified an optimizing binary point (%d coordinates, counts %d..%d, %s)\n",
         plan->n,plan->lower,plan->upper,plan->usedchord ? "chord" : "kinetic sweep");
      for( i = 0; i < plan->n; ++i )
      {
         SCIP_Bool infeasible;
         SCIP_Bool fixed;
         SCIP_CALL_TERMINATE( retcode, SCIPfixVar(scip,mapped[i],plan->point[i],&infeasible,&fixed), CLEANUP );
         if( infeasible ) { *result = SCIP_CUTOFF; goto CLEANUP; }
         if( fixed ) ++(*nfixedvars);
      }
      *result = SCIP_SUCCESS;
CLEANUP:
      if( solution != NULL )
      {
         SCIP_RETCODE freecode = SCIPfreeSol(scip,&solution);
         if( retcode == SCIP_OKAY ) retcode = freecode;
      }
      SCIPfreeBufferArray(scip,&plan);
      return retcode;
   }
#endif
   return SCIP_OKAY;
}

SCIP_RETCODE SCIPincludePresolConcavecardinality(SCIP* scip)
{
   SCIP_PRESOLDATA* data;
   SCIP_PRESOL* presol;
   /* Reject duplicate registration before allocating data without an owner. */
   if( SCIPfindPresol(scip,PRESOL_NAME) != NULL )
      return SCIP_INVALIDDATA;
   SCIP_CALL( SCIPallocBlockMemory(scip,&data) );
   SCIP_CALL_FINALLY( SCIPincludePresolBasic(scip,&presol,PRESOL_NAME,
      "exact concave rank-one binary cardinality sweep",100000000,1,SCIP_PRESOLTIMING_FAST,
      presolExecConcavecardinality,data), SCIPfreeBlockMemory(scip,&data) );
   SCIP_CALL( SCIPsetPresolFree(scip,presol,presolFreeConcavecardinality) );
   SCIP_CALL( SCIPsetPresolCopy(scip,presol,presolCopyConcavecardinality) );
   SCIP_CALL( SCIPaddBoolParam(scip,"presolving/concavecardinality/enabled",
      "enable exact concave rank-one binary cardinality minimization",&data->enabled,FALSE,FALSE,NULL,NULL) );
   return SCIP_OKAY;
}
