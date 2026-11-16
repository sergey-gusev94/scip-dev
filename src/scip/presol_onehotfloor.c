/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)
 * Licensed under the Apache License, Version 2.0. */

/**@file   presol_onehotfloor.c
 * @ingroup DEFPLUGINS_PRESOL
 * @brief  exact integer floor on one-hot line-metric pair objectives
 *
 * The presolver recognizes, in the original problem, a minimization of z subject to
 * F(x) - z <= 0, where every other variable is binary and lies in exactly one one-of
 * group sum_a x_ga = 1, all groups have r labels, all other constraints are linear, and
 *
 *    F(x) = sum_{gh in E} sum_{a,b} (m_gh + w_gh |a - b|) x_ga x_hb,   w_gh > 0,
 *
 * for one global order of each group's labels, over a connected group graph (G, E).
 * At integer points F(x) = L + sum_{gh} w_gh |l_g - l_h| with L = sum m_gh. A capacity
 * family, rows sum_{g in S} p_g x_ga <= C_a for all r labels with the same positive
 * weights, forces at least q = ceil(W / max_a C_a) occupied labels, W = sum p_g. Every
 * threshold between the smallest and the largest label then cuts a spanning tree, so
 *
 *    F(x) >= L + lambda (q - 1),
 *
 * where lambda is the bottleneck of a maximum-bottleneck spanning tree. See the topic
 * onehot-transport-floor in minlp-bench for the proof.
 *
 * Label orders are guessed from row profiles of one incident block and then verified
 * exactly on every block, so a wrong guess only refuses. All coefficients must be
 * integers of magnitude at most 2^53. All arithmetic is exact in 64-bit integers; inputs,
 * sums and the floor stay within 2^53 in magnitude, and the block check's intermediate
 * values within 2^61, so the floor is an exact binary64 value.
 *
 * SCIP accepts points within its feasibility tolerance eps, and the bound must keep every
 * such point. The span q is used only when it also holds at those points; otherwise the
 * attempt refuses. Near-integer binaries move F by at most 3 eps S, S = sum of |c| over
 * the pair terms, and the objective row allows z below F by eps max(1, |F|, |z|). The
 * presolver therefore raises the global lower bound of z to the floor less the margin
 * 5 eps (S + |floor| + 1), rounded down. Recognition runs once per solve, stops at the
 * first failing condition and is capped by a deterministic work budget.
 */

#include "scip/presol_onehotfloor.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_cons.h"
#include "scip/pub_expr.h"
#include "scip/pub_message.h"
#include "scip/pub_misc_sort.h"
#include "scip/pub_presol.h"
#include "scip/pub_var.h"
#include "scip/scip.h"

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define PRESOL_NAME            "onehotfloor"
#define PRESOL_DESC            "exact integer floor on one-hot line-metric pair objectives"
#define PRESOL_PRIORITY        11000000  /**< before all default presolvers, while the problem is untouched */
#define PRESOL_MAXROUNDS       -1
#define PRESOL_TIMING          SCIP_PRESOLTIMING_FAST

#define DEFAULT_ENABLED        FALSE

#define MAXVARS                512       /**< binary variables, without the objective variable */
#define MAXCONSS               257       /**< original constraints, with the objective constraint */
#define MAXLABELS              64        /**< labels per group */
#define MAXDEPTH               16        /**< expression depth */
#ifndef ONEHOTFLOOR_WORKLIMIT
#define ONEHOTFLOOR_WORKLIMIT  2000000   /**< deterministic work units per attempt */
#endif
#define EXACTLIMIT             (INT64_C(1) << 53)

/** presolver data */
struct SCIP_PresolData
{
   SCIP_Bool             enabled;            /**< whether the presolver is switched on */
   SCIP_Bool             done;               /**< whether this solve already made its attempt */
};

/** a monomial of degree at most two: i = j = -1 is the constant, j = -1 a linear term, else i <= j */
typedef struct
{
   int                   i;
   int                   j;
   int64_t               c;
} TERM;

/** recognition state; all arrays are indexed by original variable, group or block */
typedef struct
{
   SCIP*                 scip;
   const char*           reason;             /**< first refusal, NULL while recognition goes on */
   int64_t               work;               /**< spent work units */
   SCIP_VAR**            vars;               /**< original variables */
   int                   nvars;
   int                   zidx;               /**< the objective variable */
   SCIP_CONS*            objcons;            /**< the constraint F(x) - z <= 0 */
   TERM*                 terms;              /**< expanded objective constraint */
   int                   nterms;
   int                   termssize;
   int*                  group;              /**< group of a variable, -1 for z */
   int*                  local;              /**< position of a variable in its group row */
   int*                  members;            /**< variable of group g at position k, at g * nlabels + k */
   int*                  label;              /**< global label of a variable */
   int                   ngroups;
   int                   nlabels;
   int*                  blockof;            /**< block of groups g < h at g * ngroups + h, or -1 */
   int*                  blockrow;           /**< group of the block's rows */
   int*                  blockcol;           /**< group of the block's columns */
   int64_t*              blockval;           /**< r x r coefficients of block b at b * r * r, by group positions */
   int64_t*              blockmin;           /**< m of each block */
   int64_t*              blockweight;        /**< w of each block */
   SCIP_Bool*            blockrev;           /**< whether the column order is reversed against the row order */
   int                   nblocks;
   int*                  order;              /**< positions of group g in label order, at g * nlabels + a */
   SCIP_Bool*            flip;               /**< whether group g's order is reversed in the global labeling */
} FLOOR;

/*
 * exact arithmetic on integers of magnitude at most 2^53
 */

static
SCIP_Bool exactInteger(
   SCIP_Real             x,
   int64_t*              value
   )
{
   if( !(fabs(x) <= (SCIP_Real)EXACTLIMIT) || x != floor(x) )
      return FALSE;
   *value = (int64_t)x;
   return TRUE;
}

static
SCIP_Bool exactAdd(
   int64_t               x,
   int64_t               y,
   int64_t*              z
   )
{
   int64_t s = x + y; /* no overflow: both operands are at most 2^53 in magnitude */

   if( s > EXACTLIMIT || s < -EXACTLIMIT )
      return FALSE;
   *z = s;
   return TRUE;
}

static
SCIP_Bool exactMul(
   int64_t               x,
   int64_t               y,
   int64_t*              z
   )
{
   if( x != 0 && y != 0 && llabs(x) > EXACTLIMIT / llabs(y) )
      return FALSE;
   *z = x * y;
   return TRUE;
}

/*
 * refusal and work budget
 */

static
void refuse(
   FLOOR*                f,
   const char*           reason
   )
{
   if( f->reason == NULL )
      f->reason = reason;
}

#define REFUSED(f) ((f)->reason != NULL)

/** spends work units; refuses when the budget is exhausted */
static
SCIP_Bool spend(
   FLOOR*                f,
   int64_t               units
   )
{
   if( REFUSED(f) )
      return FALSE;
   f->work += units;
   if( f->work > ONEHOTFLOOR_WORKLIMIT )
   {
      refuse(f, "work budget");
      return FALSE;
   }
   return TRUE;
}

/** index of an original variable, or -1 */
static
int varIndex(
   FLOOR*                f,
   SCIP_VAR*             var
   )
{
   int i = SCIPvarGetProbindex(var);

   return (i >= 0 && i < f->nvars && f->vars[i] == var) ? i : -1;
}

/*
 * variables and constraints
 */

/** requires a minimization of one variable z, with all other variables binary */
static
void readVariables(
   FLOOR*                f
   )
{
   SCIP* scip = f->scip;
   int i;

   f->vars = SCIPgetOrigVars(scip);
   f->nvars = SCIPgetNOrigVars(scip);
   f->zidx = -1;

   if( f->nvars < 3 || f->nvars > MAXVARS + 1 )
   {
      refuse(f, "problem size");
      return;
   }
   if( SCIPgetObjsense(scip) != SCIP_OBJSENSE_MINIMIZE || SCIPgetOrigObjoffset(scip) != 0.0
      || SCIPgetOrigObjscale(scip) != 1.0 || SCIPgetNActivePricers(scip) > 0 )
   {
      refuse(f, "objective sense, offset, scale or pricers");
      return;
   }

   for( i = 0; i < f->nvars; ++i )
   {
      SCIP_VAR* var = f->vars[i];

      if( SCIPvarGetObj(var) != 0.0 )
      {
         if( SCIPvarGetObj(var) != 1.0 || f->zidx >= 0 )
         {
            refuse(f, "objective is not one variable");
            return;
         }
         f->zidx = i;
      }
      else if( (SCIPvarGetType(var) != SCIP_VARTYPE_BINARY && SCIPvarGetType(var) != SCIP_VARTYPE_INTEGER)
         || SCIPvarGetLbOriginal(var) != 0.0 || SCIPvarGetUbOriginal(var) != 1.0 )
      {
         refuse(f, "variable that is not binary");
         return;
      }
   }
   if( f->zidx < 0 )
      refuse(f, "no objective variable");
}

/** requires linear constraints and one nonlinear constraint, and finds the one-of groups */
static
SCIP_RETCODE readConstraints(
   FLOOR*                f
   )
{
   SCIP* scip = f->scip;
   SCIP_CONS** conss = SCIPgetOrigConss(scip);
   int nconss = SCIPgetNOrigConss(scip);
   int c;
   int i;

   if( nconss > MAXCONSS )
   {
      refuse(f, "too many constraints");
      return SCIP_OKAY;
   }

   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &f->group, f->nvars) );
   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &f->local, f->nvars) );
   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &f->members, f->nvars) );
   for( i = 0; i < f->nvars; ++i )
      f->group[i] = -1;
   f->nlabels = 0;
   f->ngroups = 0;

   for( c = 0; c < nconss && !REFUSED(f); ++c )
   {
      SCIP_CONS* cons = conss[c];
      const char* hdlr = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      SCIP_VAR** consvars;
      SCIP_Real* vals;
      int nconsvars;
      int k;

      /* only checked global rows restrict the points that SCIP accepts */
      if( !SCIPconsIsChecked(cons) || SCIPconsIsLocal(cons) || SCIPconsIsModifiable(cons) )
      {
         refuse(f, "constraint that is not checked, global and fixed");
         break;
      }
      if( strcmp(hdlr, "nonlinear") == 0 )
      {
         if( f->objcons != NULL )
            refuse(f, "more than one nonlinear constraint");
         f->objcons = cons;
         continue;
      }
      if( strcmp(hdlr, "linear") != 0 )
      {
         refuse(f, "constraint that is neither linear nor nonlinear");
         break;
      }

      nconsvars = SCIPgetNVarsLinear(scip, cons);
      if( !spend(f, nconsvars + 1) )
         break;
      if( SCIPgetLhsLinear(scip, cons) != 1.0 || SCIPgetRhsLinear(scip, cons) != 1.0 || nconsvars < 2 )
         continue;
      consvars = SCIPgetVarsLinear(scip, cons);
      vals = SCIPgetValsLinear(scip, cons);
      for( k = 0; k < nconsvars; ++k )
         if( vals[k] != 1.0 || varIndex(f, consvars[k]) < 0 || varIndex(f, consvars[k]) == f->zidx )
            break;
      if( k < nconsvars )
         continue;

      /* a one-of group */
      if( f->ngroups == 0 )
         f->nlabels = nconsvars;
      if( nconsvars != f->nlabels || nconsvars > MAXLABELS )
      {
         refuse(f, "groups of different or too many labels");
         break;
      }
      for( k = 0; k < nconsvars; ++k )
      {
         i = varIndex(f, consvars[k]);
         if( f->group[i] >= 0 )
         {
            refuse(f, "overlapping groups");
            break;
         }
         f->group[i] = f->ngroups;
         f->local[i] = k;
         f->members[f->ngroups * f->nlabels + k] = i;
      }
      ++f->ngroups;
   }
   if( REFUSED(f) )
      return SCIP_OKAY;

   if( f->objcons == NULL || f->ngroups < 2 )
   {
      refuse(f, "no objective constraint or fewer than two groups");
      return SCIP_OKAY;
   }
   for( i = 0; i < f->nvars; ++i )
      if( i != f->zidx && f->group[i] < 0 )
      {
         refuse(f, "variable outside the groups");
         break;
      }

   return SCIP_OKAY;
}

/*
 * objective polynomial
 */

static
SCIP_RETCODE appendTerm(
   FLOOR*                f,
   int                   i,
   int                   j,
   int64_t               c
   )
{
   if( c == 0 || !spend(f, 1) )
      return SCIP_OKAY;
   SCIP_CALL( SCIPensureBlockMemoryArray(f->scip, &f->terms, &f->termssize, f->nterms + 1) );
   f->terms[f->nterms].i = i;
   f->terms[f->nterms].j = j;
   f->terms[f->nterms].c = c;
   ++f->nterms;
   return SCIP_OKAY;
}

/** appends the product of two terms */
static
SCIP_RETCODE appendProduct(
   FLOOR*                f,
   TERM                  a,
   TERM                  b
   )
{
   int v[4];
   int n = 0;
   int64_t c;

   if( a.c == 0 || b.c == 0 )
      return SCIP_OKAY;
   if( a.i >= 0 )
      v[n++] = a.i;
   if( a.j >= 0 )
      v[n++] = a.j;
   if( b.i >= 0 )
      v[n++] = b.i;
   if( b.j >= 0 )
      v[n++] = b.j;
   if( n > 2 )
   {
      refuse(f, "degree above two");
      return SCIP_OKAY;
   }
   if( !exactMul(a.c, b.c, &c) )
   {
      refuse(f, "coefficient range");
      return SCIP_OKAY;
   }
   if( n == 2 && v[0] > v[1] )
   {
      int t = v[0];
      v[0] = v[1];
      v[1] = t;
   }
   return appendTerm(f, n > 0 ? v[0] : -1, n > 1 ? v[1] : -1, c);
}

/** appends the terms of scale * expr, unmerged; supports values, variables, sums and products */
static
SCIP_RETCODE expand(
   FLOOR*                f,
   SCIP_EXPR*            expr,
   int64_t               scale,
   int                   depth
   )
{
   SCIP* scip = f->scip;
   SCIP_EXPR** children = SCIPexprGetChildren(expr);
   int nchildren = SCIPexprGetNChildren(expr);
   int64_t c;
   int k;

   if( !spend(f, 1) )
      return SCIP_OKAY;
   if( depth > MAXDEPTH )
   {
      refuse(f, "expression depth");
      return SCIP_OKAY;
   }

   if( SCIPisExprVar(scip, expr) )
   {
      int i = varIndex(f, SCIPgetVarExprVar(expr));

      if( i < 0 )
         refuse(f, "foreign variable");
      else
         SCIP_CALL( appendTerm(f, i, -1, scale) );
   }
   else if( SCIPisExprValue(scip, expr) )
   {
      if( !exactInteger(SCIPgetValueExprValue(expr), &c) || !exactMul(scale, c, &c) )
         refuse(f, "coefficient that is not an integer within 2^53");
      else
         SCIP_CALL( appendTerm(f, -1, -1, c) );
   }
   else if( SCIPisExprSum(scip, expr) )
   {
      SCIP_Real* coefs = SCIPgetCoefsExprSum(expr);

      if( !exactInteger(SCIPgetConstantExprSum(expr), &c) || !exactMul(scale, c, &c) )
      {
         refuse(f, "coefficient that is not an integer within 2^53");
         return SCIP_OKAY;
      }
      SCIP_CALL( appendTerm(f, -1, -1, c) );
      for( k = 0; k < nchildren && !REFUSED(f); ++k )
      {
         if( !exactInteger(coefs[k], &c) || !exactMul(scale, c, &c) )
            refuse(f, "coefficient that is not an integer within 2^53");
         else
            SCIP_CALL( expand(f, children[k], c, depth + 1) );
      }
   }
   else if( SCIPisExprProduct(scip, expr) )
   {
      /* the running product occupies terms [base, end); each child is expanded after it,
       * multiplied into new terms after the child, and the result moved back to base */
      int base = f->nterms;
      int end;

      if( !exactInteger(SCIPgetCoefExprProduct(expr), &c) || !exactMul(scale, c, &c) )
      {
         refuse(f, "coefficient that is not an integer within 2^53");
         return SCIP_OKAY;
      }
      SCIP_CALL( appendTerm(f, -1, -1, c) );
      end = f->nterms;
      for( k = 0; k < nchildren && !REFUSED(f); ++k )
      {
         int childstart = f->nterms;
         int childend;
         int a;
         int b;

         SCIP_CALL( expand(f, children[k], 1, depth + 1) );
         childend = f->nterms;
         for( a = base; a < end && !REFUSED(f); ++a )
            for( b = childstart; b < childend && !REFUSED(f); ++b )
               SCIP_CALL( appendProduct(f, f->terms[a], f->terms[b]) );
         if( REFUSED(f) )
            break;
         memmove(&f->terms[base], &f->terms[childend], (size_t)(f->nterms - childend) * sizeof(TERM));
         f->nterms = base + (f->nterms - childend);
         end = f->nterms;
      }
   }
   else
      refuse(f, "unsupported operator");

   return SCIP_OKAY;
}

static
int compareTerms(
   const void*           x,
   const void*           y
   )
{
   const TERM* a = (const TERM*)x;
   const TERM* b = (const TERM*)y;

   if( a->i != b->i )
      return a->i < b->i ? -1 : 1;
   if( a->j != b->j )
      return a->j < b->j ? -1 : 1;
   return 0;
}

/** expands z >= F(x) and collects the pair terms of F into blocks between groups */
static
SCIP_RETCODE readObjective(
   FLOOR*                f
   )
{
   SCIP* scip = f->scip;
   int r = f->nlabels;
   int ng = f->ngroups;
   int nmerged = 0;
   SCIP_Bool seenz = FALSE;
   int t;

   if( !SCIPisInfinity(scip, -SCIPgetLhsNonlinear(f->objcons)) || SCIPgetRhsNonlinear(f->objcons) != 0.0 )
   {
      refuse(f, "objective constraint sides");
      return SCIP_OKAY;
   }
   SCIP_CALL( expand(f, SCIPgetExprNonlinear(f->objcons), 1, 0) );
   if( REFUSED(f) || !spend(f, f->nterms) )
      return SCIP_OKAY;

   /* merge equal monomials and drop zeros */
   qsort(f->terms, (size_t)f->nterms, sizeof(TERM), compareTerms);
   for( t = 0; t < f->nterms; ++t )
   {
      if( nmerged > 0 && compareTerms(&f->terms[nmerged - 1], &f->terms[t]) == 0 )
      {
         if( !exactAdd(f->terms[nmerged - 1].c, f->terms[t].c, &f->terms[nmerged - 1].c) )
         {
            refuse(f, "coefficient range");
            return SCIP_OKAY;
         }
      }
      else
         f->terms[nmerged++] = f->terms[t];
      if( f->terms[nmerged - 1].c == 0 )
         --nmerged;
   }
   f->nterms = nmerged;

   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &f->blockof, ng * ng) );
   for( t = 0; t < ng * ng; ++t )
      f->blockof[t] = -1;

   /* the only linear term is -z; everything else is a product of binaries of two groups */
   for( t = 0; t < f->nterms; ++t )
   {
      const TERM* term = &f->terms[t];
      int g;
      int h;

      if( term->i < 0 )
      {
         refuse(f, "constant term");
         return SCIP_OKAY;
      }
      if( term->j < 0 )
      {
         if( term->i != f->zidx || term->c != -1 )
         {
            refuse(f, "linear term other than -z");
            return SCIP_OKAY;
         }
         seenz = TRUE;
         continue;
      }
      if( term->i == f->zidx || term->j == f->zidx || term->i == term->j )
      {
         refuse(f, "product with z or square");
         return SCIP_OKAY;
      }
      g = MIN(f->group[term->i], f->group[term->j]);
      h = MAX(f->group[term->i], f->group[term->j]);
      if( g == h )
      {
         refuse(f, "product within a group");
         return SCIP_OKAY;
      }
      if( f->blockof[g * ng + h] < 0 )
         f->blockof[g * ng + h] = f->nblocks++;
   }
   if( !seenz || f->nblocks == 0 )
   {
      refuse(f, "objective constraint without -z or without products");
      return SCIP_OKAY;
   }

   /* nblocks * r * r <= (ngroups * r)^2 / 2 <= MAXVARS^2 / 2 */
   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &f->blockrow, f->nblocks) );
   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &f->blockcol, f->nblocks) );
   SCIP_CALL( SCIPallocClearBlockMemoryArray(scip, &f->blockval, f->nblocks * r * r) );
   for( t = 0; t < ng * ng; ++t )
   {
      if( f->blockof[t] >= 0 )
      {
         f->blockrow[f->blockof[t]] = t / ng;
         f->blockcol[f->blockof[t]] = t % ng;
      }
   }
   /* absent products have coefficient zero, which is part of a block */
   for( t = 0; t < f->nterms; ++t )
   {
      const TERM* term = &f->terms[t];
      int row = term->i;
      int col = term->j;
      int b;

      if( term->j < 0 )
         continue;
      if( f->group[row] > f->group[col] )
      {
         row = term->j;
         col = term->i;
      }
      b = f->blockof[f->group[row] * ng + f->group[col]];
      f->blockval[(b * r + f->local[row]) * r + f->local[col]] = term->c;
   }

   return SCIP_OKAY;
}

/*
 * label orders
 */

/** coefficient of block b at row position k and column position l, seen from the row or the column group */
static
int64_t entry(
   const FLOOR*          f,
   int                   b,
   SCIP_Bool             fromrow,
   int                   k,
   int                   l
   )
{
   int r = f->nlabels;

   return fromrow ? f->blockval[(b * r + k) * r + l] : f->blockval[(b * r + l) * r + k];
}

/** proposes an order of a group's positions from the profiles of one incident block: the two most
 *  distant profiles are the ends, and positions are sorted by distance from one end */
static
void proposeOrder(
   FLOOR*                f,
   int                   b,
   SCIP_Bool             fromrow,
   int*                  order
   )
{
   int r = f->nlabels;
   int64_t dist[MAXLABELS];
   int64_t best = -1;
   int end = 0;
   int k;
   int l;
   int t;

   if( !spend(f, (int64_t)r * r * r) )
      return;
   for( k = 0; k < r; ++k )
      for( l = k + 1; l < r; ++l )
      {
         int64_t d = 0;

         for( t = 0; t < r; ++t )
            d = MAX(d, llabs(entry(f, b, fromrow, k, t) - entry(f, b, fromrow, l, t)));
         if( d > best )
         {
            best = d;
            end = k;
         }
      }
   for( k = 0; k < r; ++k )
   {
      dist[k] = 0;
      for( t = 0; t < r; ++t )
         dist[k] = MAX(dist[k], llabs(entry(f, b, fromrow, end, t) - entry(f, b, fromrow, k, t)));
   }
   /* stable insertion sort by distance */
   for( k = 0; k < r; ++k )
   {
      int pos = k;

      for( l = k; l > 0 && dist[order[l - 1]] > dist[k]; --l )
         pos = l - 1;
      memmove(&order[pos + 1], &order[pos], (size_t)(k - pos) * sizeof(int));
      order[pos] = k;
   }
}

/** whether block b equals m + w |a - c| under the row and column orders, with the column order
 *  reversed if requested; on success stores m and w > 0 */
static
SCIP_Bool isLineMetric(
   FLOOR*                f,
   int                   b,
   SCIP_Bool             reverse
   )
{
   int r = f->nlabels;
   const int* rows = &f->order[f->blockrow[b] * r];
   const int* cols = &f->order[f->blockcol[b] * r];
   int64_t m = f->blockval[b * r * r];
   int64_t w;
   int a;
   int c;

   if( !spend(f, 2 * (int64_t)r * r) )
      return FALSE;
   for( a = 0; a < r * r; ++a )
      m = MIN(m, f->blockval[b * r * r + a]);
   w = f->blockval[(b * r + rows[0]) * r + cols[reverse ? r - 2 : 1]] - m;
   if( w <= 0 )
      return FALSE;
   /* |m|, |entries| <= 2^53 and w <= 2^54, so m + w |a - c| <= 2^61 cannot overflow */
   for( a = 0; a < r; ++a )
      for( c = 0; c < r; ++c )
         if( f->blockval[(b * r + rows[a]) * r + cols[reverse ? r - 1 - c : c]] != m + w * (int64_t)abs(a - c) )
            return FALSE;
   f->blockmin[b] = m;
   f->blockweight[b] = w;
   return TRUE;
}

/** orders every group, verifies every block and makes the orders consistent along the group graph */
static
SCIP_RETCODE orderLabels(
   FLOOR*                f
   )
{
   SCIP* scip = f->scip;
   int r = f->nlabels;
   int ng = f->ngroups;
   SCIP_Bool* ordered;
   int* start;
   int* adj;
   int* queue;
   int nqueue;
   int g;
   int b;
   int k;

   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &f->order, ng * r) );
   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &f->blockmin, f->nblocks) );
   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &f->blockweight, f->nblocks) );
   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &f->blockrev, f->nblocks) );
   SCIP_CALL( SCIPallocClearBlockMemoryArray(scip, &ordered, ng) );

   /* propose each group's order from its first incident block */
   for( b = 0; b < f->nblocks && !REFUSED(f); ++b )
   {
      if( !ordered[f->blockrow[b]] )
      {
         proposeOrder(f, b, TRUE, &f->order[f->blockrow[b] * r]);
         ordered[f->blockrow[b]] = TRUE;
      }
      if( !ordered[f->blockcol[b]] )
      {
         proposeOrder(f, b, FALSE, &f->order[f->blockcol[b] * r]);
         ordered[f->blockcol[b]] = TRUE;
      }
   }
   for( g = 0; g < ng && !REFUSED(f); ++g )
      if( !ordered[g] )
         refuse(f, "group without objective terms");
   SCIPfreeBlockMemoryArray(scip, &ordered, ng);

   /* accept each block under the proposed orders, possibly with the column order reversed */
   for( b = 0; b < f->nblocks && !REFUSED(f); ++b )
   {
      if( isLineMetric(f, b, FALSE) )
         f->blockrev[b] = FALSE;
      else if( isLineMetric(f, b, TRUE) )
         f->blockrev[b] = TRUE;
      else
         refuse(f, "block that is not a line metric");
   }
   if( REFUSED(f) )
      return SCIP_OKAY;

   /* propagate reversals along the group graph */
   SCIP_CALL( SCIPallocClearBlockMemoryArray(scip, &start, ng + 1) );
   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &adj, 2 * f->nblocks) );
   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &queue, ng) );
   SCIP_CALL( SCIPallocClearBlockMemoryArray(scip, &f->flip, ng) );
   SCIP_CALL( SCIPallocClearBlockMemoryArray(scip, &ordered, ng) );
   for( b = 0; b < f->nblocks; ++b )
   {
      ++start[f->blockrow[b] + 1];
      ++start[f->blockcol[b] + 1];
   }
   for( g = 0; g < ng; ++g )
      start[g + 1] += start[g];
   for( b = 0; b < f->nblocks; ++b )
   {
      adj[start[f->blockrow[b]]++] = b;
      adj[start[f->blockcol[b]]++] = b;
   }
   for( g = ng; g > 0; --g )
      start[g] = start[g - 1];
   start[0] = 0;

   queue[0] = 0;
   nqueue = 1;
   ordered[0] = TRUE;
   for( k = 0; k < nqueue && spend(f, start[queue[k] + 1] - start[queue[k]] + 1); ++k )
   {
      int e;

      g = queue[k];
      for( e = start[g]; e < start[g + 1]; ++e )
      {
         int h;
         SCIP_Bool flip;

         b = adj[e];
         h = f->blockrow[b] == g ? f->blockcol[b] : f->blockrow[b];
         flip = (f->flip[g] != f->blockrev[b]);
         if( !ordered[h] )
         {
            ordered[h] = TRUE;
            f->flip[h] = flip;
            queue[nqueue++] = h;
         }
         else if( f->flip[h] != flip )
         {
            refuse(f, "inconsistent label orders");
            break;
         }
      }
      if( REFUSED(f) )
         break;
   }
   if( !REFUSED(f) && nqueue < ng )
      refuse(f, "disconnected group graph");

   SCIPfreeBlockMemoryArray(scip, &ordered, ng);
   SCIPfreeBlockMemoryArray(scip, &queue, ng);
   SCIPfreeBlockMemoryArray(scip, &adj, 2 * f->nblocks);
   SCIPfreeBlockMemoryArray(scip, &start, ng + 1);
   if( REFUSED(f) )
      return SCIP_OKAY;

   /* global labels */
   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &f->label, f->nvars) );
   for( g = 0; g < ng; ++g )
      for( k = 0; k < r; ++k )
         f->label[f->members[g * r + f->order[g * r + k]]] = f->flip[g] ? r - 1 - k : k;

   return SCIP_OKAY;
}

/*
 * capacity families and the floor
 */

/** whether q occupied labels are also forced at every point that SCIP accepts: at most q - 1 occupied
 *  labels would carry at least W (1 - q eps) and at most (q - 1)(C + 2 eps max(1, C)) */
static
SCIP_Bool spanIsRobust(
   SCIP*                 scip,
   int64_t               W,
   int64_t               C,
   int64_t               q
   )
{
   long double eps = (long double)SCIPfeastol(scip);

   return q <= 1 || (long double)W * (1.0L - q * eps)
      > (long double)(q - 1) * ((long double)C + 2.0L * eps * (long double)MAX(C, 1));
}

/** the largest span q - 1 forced by a capacity family, or -1 on refusal */
static
SCIP_RETCODE findSpan(
   FLOOR*                f,
   int64_t*              span
   )
{
   SCIP* scip = f->scip;
   SCIP_CONS** conss = SCIPgetOrigConss(scip);
   int nconss = SCIPgetNOrigConss(scip);
   int r = f->nlabels;
   int ng = f->ngroups;
   int64_t* weight;  /* group weights of candidate rows, at candidate * ngroups + group */
   int64_t* cap;
   int* candlabel;
   SCIP_Bool* used;
   int64_t labelcap[MAXLABELS];
   int ncands = 0;
   int c;
   int i;
   int j;

   *span = 0;
   SCIP_CALL( SCIPallocClearBlockMemoryArray(scip, &weight, 2 * nconss * ng) );
   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &cap, 2 * nconss) );
   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &candlabel, 2 * nconss) );

   /* candidate rows: sum_g p_g x_ga <= C, one variable per group, one label, p_g and C positive integers */
   for( c = 0; c < nconss && !REFUSED(f); ++c )
   {
      SCIP_VAR** consvars;
      SCIP_Real* vals;
      int nconsvars;
      int side;

      if( conss[c] == f->objcons )
         continue;
      consvars = SCIPgetVarsLinear(scip, conss[c]);
      vals = SCIPgetValsLinear(scip, conss[c]);
      nconsvars = SCIPgetNVarsLinear(scip, conss[c]);
      if( nconsvars == 0 || !spend(f, 2 * (int64_t)(nconsvars + ng)) )
         continue;
      for( side = 0; side < 2; ++side )
      {
         SCIP_Real sign = side == 0 ? 1.0 : -1.0;
         SCIP_Real rhs = side == 0 ? SCIPgetRhsLinear(scip, conss[c]) : -SCIPgetLhsLinear(scip, conss[c]);
         int64_t* w = &weight[ncands * ng];
         int k;

         if( SCIPisInfinity(scip, rhs) || !exactInteger(rhs, &cap[ncands]) || cap[ncands] <= 0 )
            continue;
         candlabel[ncands] = -1;
         for( k = 0; k < nconsvars; ++k )
         {
            int v = varIndex(f, consvars[k]);
            int64_t p;

            if( v < 0 || v == f->zidx || !exactInteger(sign * vals[k], &p) || p <= 0 || w[f->group[v]] != 0
               || (candlabel[ncands] >= 0 && candlabel[ncands] != f->label[v]) )
               break;
            w[f->group[v]] = p;
            candlabel[ncands] = f->label[v];
         }
         if( k == nconsvars )
            ++ncands;
         else
            BMSclearMemoryArray(w, ng);
      }
   }

   /* families: candidates with equal weights; C is the largest of the smallest capacities per label */
   SCIP_CALL( SCIPallocClearBlockMemoryArray(scip, &used, MAX(ncands, 1)) );
   for( i = 0; i < ncands && !REFUSED(f); ++i )
   {
      int64_t W = 0;
      int64_t C = 0;
      int64_t q;
      int a;

      if( used[i] )
         continue;
      for( a = 0; a < r; ++a )
         labelcap[a] = -1;
      for( j = i; j < ncands && spend(f, ng); ++j )
      {
         if( used[j] || memcmp(&weight[i * ng], &weight[j * ng], (size_t)ng * sizeof(int64_t)) != 0 )
            continue;
         used[j] = TRUE;
         a = candlabel[j];
         labelcap[a] = labelcap[a] < 0 ? cap[j] : MIN(labelcap[a], cap[j]);
      }
      for( a = 0; a < r && labelcap[a] >= 0; ++a )
         C = MAX(C, labelcap[a]);
      if( REFUSED(f) || a < r )
         continue;
      for( j = 0; j < ng; ++j )
         if( !exactAdd(W, weight[i * ng + j], &W) )
            refuse(f, "coefficient range");
      if( REFUSED(f) )
         break;
      q = (W + C - 1) / C;
      if( q > r )
         refuse(f, "capacity family without enough labels");
      else if( !spanIsRobust(scip, W, C, q) )
         refuse(f, "span within the feasibility tolerance");
      else
         *span = MAX(*span, q - 1);
   }

   SCIPfreeBlockMemoryArray(scip, &used, MAX(ncands, 1));
   SCIPfreeBlockMemoryArray(scip, &candlabel, 2 * nconss);
   SCIPfreeBlockMemoryArray(scip, &cap, 2 * nconss);
   SCIPfreeBlockMemoryArray(scip, &weight, 2 * nconss * ng);
   return SCIP_OKAY;
}

/** the bottleneck of a maximum-bottleneck spanning tree, by Kruskal's method */
static
SCIP_RETCODE treeBottleneck(
   FLOOR*                f,
   int64_t*              lambda
   )
{
   SCIP* scip = f->scip;
   SCIP_Real* weights; /* only order the edges; lambda is taken from the exact weights */
   int* edges;
   int* parent;
   int nmerged = 0;
   int b;

   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &weights, f->nblocks) );
   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &edges, f->nblocks) );
   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &parent, f->ngroups) );
   for( b = 0; b < f->nblocks; ++b )
   {
      weights[b] = (SCIP_Real)f->blockweight[b];
      edges[b] = b;
   }
   for( b = 0; b < f->ngroups; ++b )
      parent[b] = b;
   SCIPsortDownRealInt(weights, edges, f->nblocks);

   *lambda = 0;
   for( b = 0; b < f->nblocks && nmerged < f->ngroups - 1 && spend(f, f->ngroups); ++b )
   {
      int g = f->blockrow[edges[b]];
      int h = f->blockcol[edges[b]];

      while( parent[g] != g )
         g = parent[g];
      while( parent[h] != h )
         h = parent[h];
      if( g == h )
         continue;
      parent[g] = h;
      *lambda = nmerged == 0 ? f->blockweight[edges[b]] : MIN(*lambda, f->blockweight[edges[b]]);
      ++nmerged;
   }
   assert(REFUSED(f) || nmerged == f->ngroups - 1); /* orderLabels proved the graph connected */

   SCIPfreeBlockMemoryArray(scip, &parent, f->ngroups);
   SCIPfreeBlockMemoryArray(scip, &edges, f->nblocks);
   SCIPfreeBlockMemoryArray(scip, &weights, f->nblocks);
   return SCIP_OKAY;
}

static
void freeFloor(
   FLOOR*                f
   )
{
   SCIP* scip = f->scip;
   int ng = f->ngroups;
   int nb = f->nblocks;
   int r = f->nlabels;

   SCIPfreeBlockMemoryArrayNull(scip, &f->label, f->nvars);
   SCIPfreeBlockMemoryArrayNull(scip, &f->flip, ng);
   SCIPfreeBlockMemoryArrayNull(scip, &f->blockrev, nb);
   SCIPfreeBlockMemoryArrayNull(scip, &f->blockweight, nb);
   SCIPfreeBlockMemoryArrayNull(scip, &f->blockmin, nb);
   SCIPfreeBlockMemoryArrayNull(scip, &f->order, ng * r);
   SCIPfreeBlockMemoryArrayNull(scip, &f->blockval, nb * r * r);
   SCIPfreeBlockMemoryArrayNull(scip, &f->blockcol, nb);
   SCIPfreeBlockMemoryArrayNull(scip, &f->blockrow, nb);
   SCIPfreeBlockMemoryArrayNull(scip, &f->blockof, ng * ng);
   SCIPfreeBlockMemoryArrayNull(scip, &f->terms, f->termssize);
   SCIPfreeBlockMemoryArrayNull(scip, &f->members, f->nvars);
   SCIPfreeBlockMemoryArrayNull(scip, &f->local, f->nvars);
   SCIPfreeBlockMemoryArrayNull(scip, &f->group, f->nvars);
}

extern SCIP_Bool SCIPonehotUnitCarrier(SCIP* scip, SCIP_EXPR* expr, SCIP_VAR* carrier);

/** recognizes the structure and computes the bound for z, the exact floor less the tolerance margin
 *  rounded down; *found is FALSE on refusal */
static
SCIP_RETCODE computeFloor(
   SCIP*                 scip,
   SCIP_VAR**            objvar,
   SCIP_Real*            bound,
   SCIP_Bool*            found
   )
{
   SCIP_RETCODE retcode = SCIP_OKAY;
   FLOOR f;
   int64_t base = 0;
   int64_t lambda = 0;
   int64_t span = 0;
   int64_t value = 0;
   SCIP_Real sumabs = 0.0;
   SCIP_Real margin;
   int t;

   BMSclearMemory(&f);
   f.scip = scip;
   *found = FALSE;

#define CALL_OR_CLEAN(x) do { if( (retcode = (x)) != SCIP_OKAY ) goto CLEANUP; } while( FALSE )
   readVariables(&f);
   if( !REFUSED(&f) )
      CALL_OR_CLEAN( readConstraints(&f) );
   if( !REFUSED(&f) )
      CALL_OR_CLEAN( readObjective(&f) );
   if( !REFUSED(&f) )
      CALL_OR_CLEAN( orderLabels(&f) );
   if( !REFUSED(&f) )
      CALL_OR_CLEAN( findSpan(&f, &span) );
   if( !REFUSED(&f) )
      CALL_OR_CLEAN( treeBottleneck(&f, &lambda) );
#undef CALL_OR_CLEAN
   for( t = 0; t < f.nblocks && !REFUSED(&f); ++t )
      if( !exactAdd(base, f.blockmin[t], &base) )
         refuse(&f, "coefficient range");
   if( !REFUSED(&f) && (!exactMul(lambda, span, &value) || !exactAdd(base, value, &value)) )
      refuse(&f, "coefficient range");

   if( REFUSED(&f) )
   {
      SCIPverbMessage(scip, SCIP_VERBLEVEL_FULL, NULL, "presolver %s: refused (%s)\n", PRESOL_NAME, f.reason);
      goto CLEANUP;
   }

   if( !SCIPonehotUnitCarrier(scip, SCIPgetExprNonlinear(f.objcons), f.vars[f.zidx]) )
      goto CLEANUP;

   /* the margin over-covers 4 eps (S + |floor| + 1); one step down covers the rounding of the difference */
   for( t = 0; t < f.nterms; ++t )
      if( f.terms[t].j >= 0 )
         sumabs += fabs((SCIP_Real)f.terms[t].c);
   margin = 5.0 * SCIPfeastol(scip) * (sumabs + fabs((SCIP_Real)value) + 1.0);
   *bound = nextafter((SCIP_Real)value - margin, -SCIP_REAL_MAX);
   *found = TRUE;
   *objvar = f.vars[f.zidx];
   SCIPverbMessage(scip, SCIP_VERBLEVEL_HIGH, NULL,
      "presolver %s: objective floor %" PRId64 " = %" PRId64 " + %" PRId64 " * %" PRId64
      " (%d groups, %d labels), bound %.17g after the tolerance margin\n",
      PRESOL_NAME, value, base, lambda, span, f.ngroups, f.nlabels, *bound);

CLEANUP:
   freeFloor(&f);
   return retcode;
}

/*
 * callbacks
 */

static
SCIP_DECL_PRESOLFREE(presolFreeOnehotfloor)
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);

   SCIPfreeBlockMemory(scip, &data);
   SCIPpresolSetData(presol, NULL);
   return SCIP_OKAY;
}

static
SCIP_DECL_PRESOLINIT(presolInitOnehotfloor)
{
   SCIPpresolGetData(presol)->done = FALSE;
   return SCIP_OKAY;
}

extern SCIP_RETCODE SCIPtryConditionedOnehot(SCIP* scip, SCIP_Bool* solved, SCIP_Bool* admitted, SCIP_Bool* submitted);
extern SCIP_RETCODE SCIPincludeOnehotConditionedAudit(SCIP* scip);

static
SCIP_DECL_PRESOLEXEC(presolExecOnehotfloor)
{
   SCIP_PRESOLDATA* data = SCIPpresolGetData(presol);
   SCIP_VAR* origvar = NULL;
   SCIP_VAR* var = NULL;
   SCIP_Real bound = 0.0;
   SCIP_Bool found;
   SCIP_Bool solved;
   SCIP_Bool admitted = FALSE;
   SCIP_Bool submitted = FALSE;
   SCIP_Real started;
   SCIP_Bool infeasible;
   SCIP_Bool tightened;

   *result = SCIP_DIDNOTRUN;
   if( !data->enabled || data->done )
      return SCIP_OKAY;
   data->done = TRUE;
   *result = SCIP_DIDNOTFIND;
   started = SCIPgetSolvingTime(scip);

   SCIP_CALL( SCIPtryConditionedOnehot(scip, &solved, &admitted, &submitted) );
   if( solved )
   {
      *result = SCIP_CUTOFF; /* complete exact proof and independently checked incumbent */
      goto TERMINATE;
   }
   SCIP_CALL( computeFloor(scip, &origvar, &bound, &found) );
   if( !found )
      goto TERMINATE;
   admitted = TRUE;

   /* SCIP must store the bound unchanged; a bound above z's upper bound would claim infeasibility, which
    * the floor alone does not make, so it changes nothing */
   SCIP_CALL( SCIPgetTransformedVar(scip, origvar, &var) );
   if( var == NULL || !SCIPvarIsActive(var) || bound <= SCIPvarGetLbGlobal(var) || bound > SCIPvarGetUbGlobal(var)
      || SCIPadjustedVarLb(scip, var, bound) != bound )
      goto TERMINATE;

   SCIP_CALL( SCIPtightenVarLbGlobal(scip, var, bound, TRUE, &infeasible, &tightened) );
   if( infeasible )
      *result = SCIP_CUTOFF;
   else if( tightened )
   {
      if( SCIPvarGetLbGlobal(var) > bound )
      {
         SCIPerrorMessage("presolver %s: stored bound %.17g exceeds the floor %.17g\n", PRESOL_NAME,
            SCIPvarGetLbGlobal(var), bound);
         return SCIP_ERROR;
      }
      submitted = TRUE;
      ++(*nchgbds);
      *result = SCIP_SUCCESS;
   }

TERMINATE:
   SCIPinfoMessage(scip, NULL, "[feature] name=onehotfloor applicable=%d acted=%d seconds=%.9f\n",
      (int)admitted, (int)submitted, MAX(0.0, SCIPgetSolvingTime(scip) - started));
   return SCIP_OKAY;
}

/*
 * presolver specific interface methods
 */

SCIP_RETCODE SCIPincludePresolOnehotfloor(
   SCIP*                 scip
   )
{
   SCIP_PRESOLDATA* data;
   SCIP_PRESOL* presol;

   SCIP_CALL( SCIPallocBlockMemory(scip, &data) );
   SCIP_CALL( SCIPincludeOnehotConditionedAudit(scip) );
   data->enabled = DEFAULT_ENABLED;
   data->done = FALSE;

   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, PRESOL_NAME, PRESOL_DESC, PRESOL_PRIORITY, PRESOL_MAXROUNDS,
         PRESOL_TIMING, presolExecOnehotfloor, data) );
   SCIP_CALL( SCIPsetPresolFree(scip, presol, presolFreeOnehotfloor) );
   SCIP_CALL( SCIPsetPresolInit(scip, presol, presolInitOnehotfloor) );

   SCIP_CALL( SCIPaddBoolParam(scip, "presolving/" PRESOL_NAME "/enabled",
         "raise the objective variable's lower bound to the one-hot transport floor",
         &data->enabled, FALSE, DEFAULT_ENABLED, NULL, NULL) );

   return SCIP_OKAY;
}
