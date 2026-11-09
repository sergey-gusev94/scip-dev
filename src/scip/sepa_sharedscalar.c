/* Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB).
 * Licensed under the Apache License, Version 2.0. */

/** @file sepa_sharedscalar.c
 * Cubic interval moment supports on internal expression coordinates.
 *
 * Original checked expressions are never replaced. Every feasible source point
 * has the canonical extension (x,x^2,x^3), regardless of expression locks.
 * Coordinate requests are made inside nonlinear-handler detection, where SCIP
 * owns their lifecycle. No source reductions or sub-SCIP copies use auxiliaries.
 */
#include "scip/sepa_sharedscalar.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr.h"
#include "scip/expr_pow.h"
#include "scip/expr_var.h"
#include "scip/intervalarith.h"
#include "scip/scip_exact.h"
#include "scip/pub_nlhdlr.h"
#include <math.h>
#include <string.h>

#define SS_BLOCKS 1024
#define SS_VISITS 100000
#define SS_WORK 2000000
#define SS_BATCH 32
#define SS_ROUNDS 32
#define SS_ROWS 128
#define SS_TOTAL 1024

typedef struct
{
   SCIP_VAR* base;
   SCIP_EXPR* power[2];
} SS_BLOCK;

struct SCIP_SepaData
{
   SCIP_Bool enabled;
   SCIP_CLOCK* detectionclock;
   SCIP_Bool submit;
   SCIP_Bool discovered;
   SCIP_Bool requested;
   SCIP_Bool stopped;
   SS_BLOCK* blocks;
   int nblocks;
   SCIP_ROW* rows[SS_ROWS];
   int nrows;
   int batches;
   int submitted;
   int stagnant;
   int checkedbatches;
   int work;
   SCIP_Longint firstiters;
   SCIP_Longint allowance;
   SCIP_Longint chargedlp;
   SCIP_Real lastbound;
   SCIP_Real reportedsepatime;
   const char* reason;
};

static SCIP_INTERVAL ssPoint(SCIP_Real x)
{
   SCIP_INTERVAL r;
   SCIPintervalSet(&r, x);
   return r;
}
static SCIP_INTERVAL ssAdd(SCIP_INTERVAL a, SCIP_INTERVAL b)
{
   SCIP_INTERVAL r;
   SCIPintervalAdd(SCIP_INTERVAL_INFINITY, &r, a, b);
   return r;
}
static SCIP_INTERVAL ssMul(SCIP_INTERVAL a, SCIP_INTERVAL b)
{
   SCIP_INTERVAL r;
   SCIPintervalMul(SCIP_INTERVAL_INFINITY, &r, a, b);
   return r;
}
static SCIP_INTERVAL ssScale(SCIP_INTERVAL a, SCIP_Real b)
{
   SCIP_INTERVAL r;
   SCIPintervalMulScalar(SCIP_INTERVAL_INFINITY, &r, a, b);
   return r;
}
static SCIP_INTERVAL ssSub(SCIP_INTERVAL a, SCIP_INTERVAL b)
{
   SCIP_INTERVAL r;
   SCIPintervalSub(SCIP_INTERVAL_INFINITY, &r, a, b);
   return r;
}

/** Outward coefficient enclosures for (s-e)(a+bs)^2, or its negative.
 * The finite stored endpoint is used directly, never a rounded normalized width.
 */
static SCIP_Bool ssPolynomial(SCIP_Real e, SCIP_Real a, SCIP_Real b,
   SCIP_Bool upper, SCIP_INTERVAL c[4])
{
   SCIP_INTERVAL aa = ssMul(ssPoint(a), ssPoint(a));
   SCIP_INTERVAL ab = ssMul(ssPoint(a), ssPoint(b));
   SCIP_INTERVAL bb = ssMul(ssPoint(b), ssPoint(b));
   SCIP_Real largest = 0.0;
   SCIP_Real scale;
   int j;
   c[0] = ssScale(aa, -e);
   c[1] = ssSub(aa, ssScale(ab, 2.0 * e));
   c[2] = ssSub(ssScale(ab, 2.0), ssScale(bb, e));
   c[3] = bb;
   for( j = 0; j < 4; ++j )
   {
      if( upper )
         c[j] = ssScale(c[j], -1.0);
      if( !isfinite(c[j].inf) || !isfinite(c[j].sup)
         || MAX(REALABS(c[j].inf), REALABS(c[j].sup)) >= SCIP_INTERVAL_INFINITY )
         return FALSE;
      if( j > 0 )
         largest = MAX(largest, MAX(REALABS(c[j].inf), REALABS(c[j].sup)));
   }
   if( largest == 0.0 )
      return FALSE;
   scale = ldexp(1.0, -ilogb(largest));
   if( !isfinite(scale) || scale == 0.0 )
      return FALSE;
   for( j = 0; j < 4; ++j )
      c[j] = ssScale(c[j], scale);
   return TRUE;
}

/** Bounds on canonical graph images, including half-lines. */
static void ssGraphBounds(SCIP_Real l, SCIP_Real u, SCIP_INTERVAL box[3])
{
   SCIP_INTERVAL ll = ssMul(ssPoint(l), ssPoint(l));
   SCIP_INTERVAL uu = ssMul(ssPoint(u), ssPoint(u));
   SCIP_Bool lf = l > -SCIP_INTERVAL_INFINITY;
   SCIP_Bool uf = u < SCIP_INTERVAL_INFINITY;
   SCIPintervalSetBounds(&box[0], l, u);
   SCIPintervalSetBounds(&box[1],
      l >= 0.0 ? ll.inf : (u <= 0.0 ? uu.inf : 0.0),
      lf && uf ? MAX(ll.sup, uu.sup) : SCIP_INTERVAL_INFINITY);
   SCIPintervalSetBounds(&box[2],
      lf ? ssMul(ll, ssPoint(l)).inf : -SCIP_INTERVAL_INFINITY,
      uf ? ssMul(uu, ssPoint(u)).sup : SCIP_INTERVAL_INFINITY);
}

/** Correct actual stored coefficients. A zero error needs no finite bound. */
static SCIP_Bool ssSide(SCIP_INTERVAL c[4], SCIP_INTERVAL box[3],
   SCIP_Real actual[3], SCIP_Real* lhs)
{
   SCIP_INTERVAL side = ssScale(c[0], -1.0);
   int j;
   for( j = 0; j < 3; ++j )
   {
      SCIP_INTERVAL delta = ssSub(ssPoint(actual[j]), c[j+1]);
      SCIP_INTERVAL error;
      SCIP_INTERVAL term;
      if( delta.inf == 0.0 && delta.sup == 0.0 )
         continue;
      if( box[j].inf <= -SCIP_INTERVAL_INFINITY && delta.sup > 0.0 )
         return FALSE;
      if( box[j].sup >= SCIP_INTERVAL_INFINITY && delta.inf < 0.0 )
         return FALSE;
      if( delta.inf >= 0.0 )
      {
         if( box[j].inf <= -SCIP_INTERVAL_INFINITY )
            return FALSE;
         error = ssMul(delta, ssPoint(box[j].inf));
      }
      else if( delta.sup <= 0.0 )
      {
         if( box[j].sup >= SCIP_INTERVAL_INFINITY )
            return FALSE;
         error = ssMul(delta, ssPoint(box[j].sup));
      }
      else
      {
         if( box[j].inf <= -SCIP_INTERVAL_INFINITY || box[j].sup >= SCIP_INTERVAL_INFINITY )
            return FALSE;
         error = ssMul(delta, ssPoint(box[j].inf));
         term = ssMul(delta, ssPoint(box[j].sup));
         error.inf = MIN(error.inf, term.inf);
      }
      side = ssAdd(side, ssPoint(error.inf));
   }
   *lhs = side.inf;
   return isfinite(*lhs) && REALABS(*lhs) < SCIP_INTERVAL_INFINITY;
}

/** Pick the smallest-eigenvalue direction of a symmetric two-by-two matrix.
 * This is only a proposal: ssPolynomial and ssSide establish validity.
 */
static SCIP_Bool ssDirection(SCIP_Real x, SCIP_Real y, SCIP_Real z,
   SCIP_Real* a, SCIP_Real* b)
{
   SCIP_Real scale = MAX(MAX(REALABS(x), REALABS(y)), REALABS(z));
   SCIP_Real eig;
   SCIP_Real norm;
   if( !isfinite(scale) || scale == 0.0 )
      return FALSE;
   x /= scale; y /= scale; z /= scale;
   eig = 0.5 * (x + z - hypot(x-z, 2.0*y));
   if( eig >= 0.0 )
      return FALSE;
   if( y == 0.0 )
   {
      *a = x < z ? 1.0 : 0.0;
      *b = x < z ? 0.0 : 1.0;
   }
   else
   {
      *a = y; *b = eig-x;
      if( REALABS(*a) + REALABS(*b) == 0.0 )
      {
         *a = eig-z; *b = y;
      }
   }
   norm = MAX(REALABS(*a), REALABS(*b));
   *a /= norm; *b /= norm;
   return isfinite(*a) && isfinite(*b);
}

/** Discover on SCIP's simplified DAG, including its aliases and square expansions.
 * Hold expressions, not auxiliary variable pointers. No source row is changed.
 */
static SCIP_RETCODE ssDiscover(SCIP* scip, SCIP_SEPADATA* d)
{
   SCIP_CONSHDLR* ch = SCIPfindConshdlr(scip, "nonlinear");
   SCIP_EXPRITER* it;
   SCIP_HASHMAP* map;
   int visits = 0;
   int i;
   if( d->discovered )
      return SCIP_OKAY;
   d->discovered = TRUE;
   if( ch == NULL )
      return SCIP_OKAY;
   SCIP_CALL( SCIPallocClearBlockMemoryArray(scip, &d->blocks, SS_BLOCKS) );
   SCIP_CALL( SCIPhashmapCreate(&map, SCIPblkmem(scip), SS_BLOCKS) );
   SCIP_CALL( SCIPcreateExpriter(scip, &it) );
   SCIP_CALL( SCIPexpriterInit(it, NULL, SCIP_EXPRITER_DFS, FALSE) );
   for( i = 0; i < SCIPconshdlrGetNConss(ch) && visits < SS_VISITS && d->work < SS_WORK; ++i )
   {
      SCIP_CONS* cons = SCIPconshdlrGetConss(ch)[i];
      SCIP_EXPR* expr;
      if( SCIPconsIsLocal(cons) || SCIPconsIsModifiable(cons) )
         continue;
      for( expr = SCIPexpriterRestartDFS(it, SCIPgetExprNonlinear(cons));
           !SCIPexpriterIsEnd(it) && visits < SS_VISITS && d->work < SS_WORK;
           expr = SCIPexpriterGetNext(it) )
      {
         SCIP_VAR* base;
         SCIP_Real p;
         int k;
         ++visits; ++d->work;
         if( !SCIPisExprPower(scip, expr) || !SCIPisExprVar(scip, SCIPexprGetChildren(expr)[0]) )
            continue;
         p = SCIPgetExponentExprPow(expr);
         if( p != 2.0 && p != 3.0 )
            continue;
         base = SCIPgetVarExprVar(SCIPexprGetChildren(expr)[0]);
         if( SCIPvarIsBinary(base) || SCIPvarGetLbGlobal(base) == SCIPvarGetUbGlobal(base)
            || (SCIPisInfinity(scip, -SCIPvarGetLbGlobal(base)) && SCIPisInfinity(scip, SCIPvarGetUbGlobal(base))) )
            continue;
         if( !SCIPhashmapExists(map, base) )
         {
            if( d->nblocks >= SS_BLOCKS )
               continue;
            SCIP_CALL( SCIPhashmapInsertInt(map, base, d->nblocks) );
            d->blocks[d->nblocks++].base = base;
         }
         k = SCIPhashmapGetImageInt(map, base);
         if( d->blocks[k].power[(int)p-2] == NULL )
         {
            d->blocks[k].power[(int)p-2] = expr;
            SCIPcaptureExpr(expr);
         }
      }
   }
   SCIPfreeExpriter(&it);
   SCIPhashmapFree(&map);
   /* Incomplete groups never request coordinates or enter later passes. */
   {
      int complete = 0;
      for( i = 0; i < d->nblocks; ++i )
      {
         if( d->blocks[i].power[0] != NULL && d->blocks[i].power[1] != NULL )
            d->blocks[complete++] = d->blocks[i];
         else
         {
            int k;
            for( k = 0; k < 2; ++k )
               if( d->blocks[i].power[k] != NULL )
                  SCIP_CALL( SCIPreleaseExpr(scip, &d->blocks[i].power[k]) );
         }
      }
      d->nblocks = complete;
   }
   return SCIP_OKAY;
}

/** Coordinate provider only; never replaces ordinary enforcement methods. */
static SCIP_DECL_NLHDLRDETECT(ssDetect)
{  /*lint --e{715}*/
   SCIP_SEPA* sepa = SCIPfindSepa(scip, "sharedscalar");
   SCIP_SEPADATA* d = SCIPsepaGetData(sepa);
   int i;
   if( !d->enabled || SCIPisExact(scip) || SCIPgetSubscipDepth(scip) != 0
      || SCIPgetStage(scip) < SCIP_STAGE_INITSOLVE || cons == NULL )
      return SCIP_OKAY;
   SCIP_CALL( SCIPstartClock(scip, d->detectionclock) );
   SCIP_CALL( ssDiscover(scip, d) );
   if( !d->requested )
   {
      d->requested = TRUE;
      for( i = 0; i < d->nblocks; ++i )
      {
         int k;
         if( d->blocks[i].power[0] == NULL || d->blocks[i].power[1] == NULL )
            continue;
         for( k = 0; k < 2; ++k )
            SCIP_CALL( SCIPregisterExprUsageNonlinear(scip, d->blocks[i].power[k], TRUE, FALSE, FALSE, FALSE) );
      }
   }
   SCIP_CALL( SCIPstopClock(scip, d->detectionclock) );
   if( d->nblocks == 0 )
      return SCIP_OKAY;
   /* Usage counters belong to the requested power expressions, not this root's
    * enforcement data. Do not alter enforcement or perspective detection. */
   *participating = SCIP_NLHDLR_METHOD_NONE;
   return SCIP_OKAY;
}
static SCIP_DECL_NLHDLREVALAUX(ssEvalaux)
{  /*lint --e{715}*/
   *auxvalue = SCIPexprGetEvalValue(expr);
   return SCIP_OKAY;
}
/** Construct, inspect and certify the row SCIP actually stores. */
static SCIP_RETCODE ssRow(SCIP* scip, SCIP_SEPA* sepa, SCIP_VAR* vars[3],
   SCIP_INTERVAL box[3], SCIP_Real e, SCIP_Real a, SCIP_Real b, SCIP_Bool upper,
   SCIP_ROW** output)
{
   SCIP_INTERVAL c[4];
   SCIP_INTERVAL slack;
   SCIP_ROW* row;
   SCIP_Real actual[3] = {0.0, 0.0, 0.0};
   SCIP_Real lhs;
   SCIP_Real mincoef = SCIP_REAL_MAX;
   SCIP_Real maxcoef = 0.0;
   int j;
   *output = NULL;
   /* Exact solving performs an additional, unsupported row conversion later. */
   if( SCIPisExact(scip) || !ssPolynomial(e, a, b, upper, c) )
      return SCIP_OKAY;
   SCIP_CALL( SCIPcreateEmptyRowSepa(scip, &row, sepa, "sharedscalar", 0.0, SCIPinfinity(scip), FALSE, FALSE, TRUE) );
   SCIP_CALL( SCIPcacheRowExtensions(scip, row) );
   for( j = 0; j < 3; ++j )
   {
      SCIP_Real value;
      if( box[j].sup >= SCIP_INTERVAL_INFINITY )
         value = c[j+1].sup; /* upward: only the finite lower graph bound is needed */
      else if( box[j].inf <= -SCIP_INTERVAL_INFINITY )
         value = c[j+1].inf;
      else
         value = 0.5*c[j+1].inf + 0.5*c[j+1].sup;
      SCIP_CALL( SCIPaddVarToRow(scip, row, vars[j], value) );
   }
   /* Finish conversion, merging, integer snapping and linking BEFORE reading
    * the coefficients. Later addRow only captures this already-linked row;
    * LP insertion locks it rather than reconstructing it.
    */
   SCIP_CALL( SCIPflushRowExtensions(scip, row) );
   if( SCIProwGetNNonz(row) < 2 )
      goto REFUSE; /* avoid a later row-to-bound conversion */
   if( SCIProwGetConstant(row) != 0.0 )
      goto REFUSE;
   for( j = 0; j < SCIProwGetNNonz(row); ++j )
   {
      SCIP_VAR* v = SCIPcolGetVar(SCIProwGetCols(row)[j]);
      int k;
      for( k = 0; k < 3 && vars[k] != v; ++k ) {}
      if( k == 3 )
         goto REFUSE;
      actual[k] = SCIProwGetVals(row)[j];
      mincoef = MIN(mincoef, REALABS(actual[k]));
      maxcoef = MAX(maxcoef, REALABS(actual[k]));
   }
   if( maxcoef == 0.0 || mincoef < maxcoef * 1e-8
      || !ssSide(c, box, actual, &lhs) || SCIPisInfinity(scip, REALABS(lhs)) )
      goto REFUSE;
   SCIP_CALL( SCIPchgRowLhs(scip, row, lhs) );
   if( SCIProwGetLhs(row) != lhs || !SCIPisCutApplicable(scip, row) )
      goto REFUSE;
   slack = ssPoint(-lhs);
   for( j = 0; j < 3; ++j )
      slack = ssAdd(slack, ssMul(ssPoint(actual[j]), ssPoint(SCIPgetSolVal(scip, NULL, vars[j]))));
   if( slack.inf >= 0.0 || !SCIPisFeasNegative(scip, slack.sup) || !SCIPisCutEfficacious(scip, NULL, row) )
      goto REFUSE;
   *output = row;
   return SCIP_OKAY;
 REFUSE:
   SCIP_CALL( SCIPreleaseRow(scip, &row) );
   return SCIP_OKAY;
}

typedef struct
{
   SCIP_COL* cols[3];
   SCIP_Real vals[3];
   SCIP_Real lhs;
   SCIP_Real rhs;
   SCIP_Real constant;
   int n;
} SS_STORED;

static SS_STORED ssStored(SCIP_ROW* row)
{
   SS_STORED f;
   int j;
   f.n = SCIProwGetNNonz(row);
   f.lhs = SCIProwGetLhs(row);
   f.rhs = SCIProwGetRhs(row);
   f.constant = SCIProwGetConstant(row);
   assert(f.n <= 3);
   for( j = 0; j < f.n; ++j )
   {
      f.cols[j] = SCIProwGetCols(row)[j];
      f.vals[j] = SCIProwGetVals(row)[j];
   }
   return f;
}

static SCIP_Bool ssSameStored(SCIP_ROW* row, SS_STORED* f)
{
   int j;
   if( SCIProwGetNNonz(row) != f->n || SCIProwGetLhs(row) != f->lhs
      || SCIProwGetRhs(row) != f->rhs || SCIProwGetConstant(row) != f->constant
      || SCIProwIsModifiable(row) || SCIProwIsLocal(row) )
      return FALSE;
   for( j = 0; j < f->n; ++j )
   {
      int k;
      for( k = 0; k < f->n && f->cols[k] != SCIProwGetCols(row)[j]; ++k ) {}
      if( k == f->n || f->vals[k] != SCIProwGetVals(row)[j] )
         return FALSE;
   }
   return TRUE;
}

/** Observed-work and stagnation stop at batch boundaries. */
static SCIP_Bool ssProgress(SCIP_SEPADATA* d, SCIP_Real bound, SCIP_Longint iterations, SCIP_Real tol)
{
   if( d->batches == 0 )
      return TRUE;
   d->chargedlp = iterations-d->firstiters;
   if( d->chargedlp >= d->allowance )
   {
      d->stopped = TRUE;
      d->reason = "lpwork";
      return FALSE;
   }
   if( d->checkedbatches == d->batches )
      return TRUE;
   d->checkedbatches = d->batches;
   if( bound-d->lastbound <= tol*MAX(1.0, REALABS(d->lastbound)) )
      ++d->stagnant;
   else
      d->stagnant = 0;
   d->lastbound = bound;
   if( d->stagnant >= 3 )
   {
      d->stopped = TRUE;
      d->reason = "stagnation";
      return FALSE;
   }
   return TRUE;
}

static SCIP_RETCODE ssPruneRows(SCIP* scip, SCIP_SEPADATA* d)
{
   int i;
   for( i = d->nrows-1; i >= 0; --i )
      if( !SCIProwIsInLP(d->rows[i]) )
      {
         SCIP_CALL( SCIPreleaseRow(scip, &d->rows[i]) );
         d->rows[i] = d->rows[--d->nrows];
      }
   return SCIP_OKAY;
}

static SCIP_DECL_SEPAEXECLP(sepaExeclpSharedscalar)
{  /*lint --e{715}*/
   SCIP_SEPADATA* d = SCIPsepaGetData(sepa);
   SCIP_ROW* candidates[SS_BATCH];
   SCIP_Real scores[SS_BATCH];
   SCIP_Real bound;
   int ncandidates = 0;
   int i;
   *result = SCIP_DIDNOTRUN;
   SCIP_CALL( ssPruneRows(scip, d) );
   if( !d->enabled || SCIPisExact(scip) || !d->submit || d->stopped || d->nblocks == 0 || SCIPgetDepth(scip) != 0
      || SCIPgetSubscipDepth(scip) != 0 || SCIPgetLPSolstat(scip) != SCIP_LPSOLSTAT_OPTIMAL
      || SCIPisStopped(scip) )
      return SCIP_OKAY;
   bound = SCIPgetLPObjval(scip);
   if( !isfinite(bound) || SCIPisInfinity(scip, REALABS(bound)) )
      return SCIP_OKAY;
   if( !ssProgress(d, bound, SCIPgetNLPIterations(scip), SCIPfeastol(scip)) )
      return SCIP_OKAY;
   if( d->batches >= SS_ROUNDS || d->submitted >= SS_TOTAL || d->work >= SS_WORK )
   {
      d->stopped = TRUE;
      d->reason = "budget";
      return SCIP_OKAY;
   }
   *result = SCIP_DIDNOTFIND;
   for( i = 0; i < d->nblocks && d->work < SS_WORK && !SCIPisStopped(scip); ++i )
   {
      SS_BLOCK* g = &d->blocks[i];
      SCIP_VAR* vars[3];
      SCIP_INTERVAL box[3];
      SCIP_Real l, u, x, v, t, scale;
      int side;
      if( g->power[0] == NULL || g->power[1] == NULL )
         continue;
      vars[0] = g->base;
      vars[1] = SCIPgetExprAuxVarNonlinear(g->power[0]);
      vars[2] = SCIPgetExprAuxVarNonlinear(g->power[1]);
      if( vars[1] == NULL || vars[2] == NULL || vars[0] == vars[1] || vars[0] == vars[2] || vars[1] == vars[2] )
         continue;
      for( side = 0; side < 3; ++side )
         if( SCIPvarGetStatus(vars[side]) != SCIP_VARSTATUS_COLUMN
            || SCIPcolGetLPPos(SCIPvarGetCol(vars[side])) < 0 )
            break;
      if( side < 3 )
         continue;
      l = SCIPvarGetLbGlobal(vars[0]); u = SCIPvarGetUbGlobal(vars[0]);
      if( l == u )
         continue;
      ssGraphBounds(SCIPisInfinity(scip, -l) ? -SCIP_INTERVAL_INFINITY : l,
         SCIPisInfinity(scip, u) ? SCIP_INTERVAL_INFINITY : u, box);
      x = SCIPgetSolVal(scip, NULL, vars[0]);
      v = SCIPgetSolVal(scip, NULL, vars[1]);
      t = SCIPgetSolVal(scip, NULL, vars[2]);
      /* A power-of-two change of basis stabilizes direction proposals.
       * The final certificate still uses the original stored endpoint.
       */
      scale = MAX(1.0, REALABS(x));
      if( !SCIPisInfinity(scip, -l) ) scale = MAX(scale, REALABS(l));
      if( !SCIPisInfinity(scip, u) ) scale = MAX(scale, REALABS(u));
      scale = ldexp(1.0, ilogb(scale));
      for( side = 0; side < 2; ++side )
      {
         SCIP_Real e = side == 0 ? l : u;
         SCIP_Real sign = side == 0 ? 1.0 : -1.0;
         SCIP_Real a, b, score;
         SCIP_ROW* row;
         int pos;
         SCIP_Bool duplicate = FALSE;
         {
            int charge = 512 + 16*d->nrows + 4*ncandidates;
            if( charge > SS_WORK-d->work )
            {
               d->work = SS_WORK;
               break;
            }
            d->work += charge;
         }
         if( SCIPisInfinity(scip, REALABS(e)) || !isfinite(scale) )
            continue;
         if( !ssDirection(sign*(x-e), sign*(v-e*x)/scale, sign*(t-e*v)/scale/scale, &a, &b) )
            continue;
         b /= scale;
         SCIP_CALL( ssRow(scip, sepa, vars, box, e, a, b, side == 1, &row) );
         if( row == NULL )
            continue;
         score = SCIPgetCutEfficacy(scip, NULL, row);
         for( pos = 0; pos < d->nrows; ++pos )
            if( SCIProwGetNNonz(row) == SCIProwGetNNonz(d->rows[pos])
               && SCIProwGetLhs(row) == SCIProwGetLhs(d->rows[pos])
               && memcmp(SCIProwGetCols(row), SCIProwGetCols(d->rows[pos]), sizeof(SCIP_COL*)*SCIProwGetNNonz(row)) == 0
               && memcmp(SCIProwGetVals(row), SCIProwGetVals(d->rows[pos]), sizeof(SCIP_Real)*SCIProwGetNNonz(row)) == 0 )
               duplicate = TRUE;
         if( duplicate || (ncandidates == SS_BATCH && score <= scores[ncandidates-1]) )
         {
            SCIP_CALL( SCIPreleaseRow(scip, &row) );
            continue;
         }
         if( ncandidates == SS_BATCH )
         {
            SCIP_CALL( SCIPreleaseRow(scip, &candidates[--ncandidates]) );
         }
         for( pos = ncandidates; pos > 0 && scores[pos-1] < score; --pos )
         {
            scores[pos] = scores[pos-1]; candidates[pos] = candidates[pos-1];
         }
         scores[pos] = score; candidates[pos] = row; ++ncandidates;
      }
   }
   for( i = 0; i < ncandidates; ++i )
   {
      SCIP_Bool infeasible;
      if( d->nrows < SS_ROWS && d->submitted < SS_TOTAL )
      {
         SS_STORED fingerprint = ssStored(candidates[i]);
         SCIP_CALL( SCIPaddRow(scip, candidates[i], FALSE, &infeasible) );
         /* A changed insertion contract is unsupported: never return an answer
          * using a row whose validity certificate no longer describes storage.
          * On this interface addRow captures the linked row without conversion.
          */
         if( !ssSameStored(candidates[i], &fingerprint) )
         {
            SCIPerrorMessage("sharedscalar row changed after certified insertion\n");
            return SCIP_INVALIDDATA;
         }
         d->rows[d->nrows++] = candidates[i]; /* keep its existing capture */
         ++d->submitted;
         if( infeasible || *result == SCIP_CUTOFF )
            *result = SCIP_CUTOFF;
         else
            *result = SCIP_SEPARATED;
      }
      else
         SCIP_CALL( SCIPreleaseRow(scip, &candidates[i]) );
   }
   if( *result == SCIP_SEPARATED || *result == SCIP_CUTOFF )
   {
      if( d->batches == 0 )
      {
         d->firstiters = SCIPgetNLPIterations(scip);
         d->allowance = MAX((SCIP_Longint)1000, d->firstiters);
      }
      ++d->batches;
      d->lastbound = bound;
   }
   return SCIP_OKAY;
}

static SCIP_RETCODE ssClear(SCIP* scip, SCIP_SEPADATA* d)
{
   int i;
   for( i = 0; i < d->nrows; ++i )
      SCIP_CALL( SCIPreleaseRow(scip, &d->rows[i]) );
   d->nrows = 0;
   if( d->blocks != NULL )
   {
      for( i = 0; i < d->nblocks; ++i )
      {
         int k;
         for( k = 0; k < 2; ++k )
            if( d->blocks[i].power[k] != NULL )
               SCIP_CALL( SCIPreleaseExpr(scip, &d->blocks[i].power[k]) );
      }
      SCIPfreeBlockMemoryArray(scip, &d->blocks, SS_BLOCKS);
   }
   d->nblocks = 0;
   d->discovered = FALSE; d->requested = FALSE; d->stopped = FALSE;
   d->batches = 0; d->submitted = 0; d->stagnant = 0; d->checkedbatches = 0; d->work = 0; d->chargedlp = 0;
   d->reason = "complete";
   SCIP_CALL( SCIPresetClock(scip, d->detectionclock) );
   return SCIP_OKAY;
}
static SCIP_DECL_SEPAEXITSOL(sepaExitsolSharedscalar)
{  /*lint --e{715}*/
   SCIP_SEPADATA* d = SCIPsepaGetData(sepa);
   SCIP_Real sepatime = SCIPsepaGetTime(sepa) + SCIPsepaGetSetupTime(sepa);
   SCIP_Real seconds = SCIPgetClockTime(scip, d->detectionclock)
      + (sepatime >= d->reportedsepatime ? sepatime-d->reportedsepatime : sepatime);
   d->reportedsepatime = sepatime;
   SCIP_CALL( ssPruneRows(scip, d) );
   if( d->enabled )
      SCIPinfoMessage(scip, NULL, "[feature] name=sharedscalar applicable=%d acted=%d seconds=%.9f\n",
         d->nblocks > 0, d->submitted > 0,
         seconds);
   if( d->enabled )
      SCIPinfoMessage(scip, NULL, "[sharedscalar] blocks=%d batches=%d rows=%d retained=%d lpwork=%" SCIP_LONGINT_FORMAT " stop=%s\n",
         d->nblocks, d->batches, d->submitted, d->nrows,
         d->chargedlp, d->reason ? d->reason : "complete");
   SCIP_CALL( ssClear(scip, d) );
   return SCIP_OKAY;
}
static SCIP_DECL_SEPAFREE(sepaFreeSharedscalar)
{  /*lint --e{715}*/
   SCIP_SEPADATA* d = SCIPsepaGetData(sepa);
   SCIP_CALL( ssClear(scip, d) );
   SCIP_CALL( SCIPfreeClock(scip, &d->detectionclock) );
   SCIPfreeBlockMemory(scip, &d);
   SCIPsepaSetData(sepa, NULL);
   return SCIP_OKAY;
}

/** No copy callbacks: auxiliaries and state are not exported to sub-SCIPs. */
SCIP_RETCODE SCIPincludeSepaSharedscalar(SCIP* scip)
{
   SCIP_SEPADATA* d;
   SCIP_SEPA* sepa;
   SCIP_NLHDLR* h;
   SCIP_CALL( SCIPallocClearBlockMemory(scip, &d) );
   d->reason = "complete";
   SCIP_CALL( SCIPcreateClock(scip, &d->detectionclock) );
   SCIP_CALL( SCIPincludeSepaBasic(scip, &sepa, "sharedscalar", "shared-scalar cubic moment supports",
      -100000, 0, 1.0, FALSE, FALSE, sepaExeclpSharedscalar, NULL, d) );
   SCIP_CALL( SCIPsetSepaFree(scip, sepa, sepaFreeSharedscalar) );
   SCIP_CALL( SCIPsetSepaExitsol(scip, sepa, sepaExitsolSharedscalar) );
   SCIP_CALL( SCIPaddBoolParam(scip, "separating/sharedscalar/enabled",
      "request shared square/cube coordinates and separate root moment supports",
      &d->enabled, FALSE, FALSE, NULL, NULL) );
   SCIP_CALL( SCIPaddBoolParam(scip, "separating/sharedscalar/submit",
      "submit cuts (FALSE measures coordinate requests without rewriting source expressions)",
      &d->submit, TRUE, TRUE, NULL, NULL) );
   SCIP_CALL( SCIPincludeNlhdlrNonlinear(scip, &h, "sharedscalar", "shared square/cube coordinate provider",
      100000, -100000, ssDetect, ssEvalaux, NULL) );
   return SCIP_OKAY;
}
