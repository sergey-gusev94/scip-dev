/* Licensed under the Apache License, Version 2.0. */
/** Fixed cubic graph rows on original equality carriers. No expression auxiliaries.
 * From v=x^2, t=x^3 and original global a<=x<=b:
 * t-a*v=(x-a)*x^2>=0 and b*v-t=(b-x)*x^2>=0.
 * All coefficients are copied or negated binary64 endpoints; no conversion,
 * arithmetic normalization, scaling or cleanup is allowed before publication.
 */
#include "scip/sepa_sharedscalar.h"
#include "scip/cons_nonlinear.h"
#include "scip/cons_linear.h"
#include "scip/expr_sum.h"
#include "scip/expr_pow.h"
#include "scip/expr_var.h"
#include <math.h>
#include <float.h>
#include <fenv.h>
#if defined(__x86_64__) && defined(__SSE2__)
#include <xmmintrin.h>
#endif
#include <string.h>

#define MAXCONSS 20000
#define MAXVARS 20000
#define MAXEDGES 1024
#define MAXTRIPLES 256
#define MAXPOINTS 64
#define MAXALIASES 32
#define MAXUNITROWS 1024
#define MAXOPPORTUNITIES 64
#define SCREENWORK 16
#define MAXWORK 1000000

typedef struct
{
   SCIP_CONS* cons;
   SCIP_VAR* x;
   SCIP_VAR* y;
   int power;
} GRAPHEDGE;

typedef struct
{
   SCIP_CONS* cons;
   SCIP_VAR* first;
   SCIP_VAR* second;
} UNITROW;

typedef struct
{
   GRAPHEDGE square;
   GRAPHEDGE cube;
   SCIP_Real lb;
   SCIP_Real ub;
} GRAPH;

struct SCIP_SepaData
{
   SCIP_Bool enabled;
   GRAPH* graphs;
   int ngraphs;
   UNITROW* units;
   int nunits;
   int points;
   int opportunities;
   int work;
   SCIP_Bool added;
   SCIP_Real deadline;                     /* inherited solve limit; never renewed */
};

/** Match only the literal original equality +/- (x^p-y) = 0, p=2 or 3. */
static SCIP_Bool graphEdge(SCIP* scip, SCIP_CONS* cons, GRAPHEDGE* edge)
{
   SCIP_EXPR* sum;
   SCIP_EXPR* power;
   SCIP_EXPR* carrier;
   SCIP_Real* coefs;
   int i;
   if( !SCIPconsIsOriginal(cons) || SCIPconsIsDeleted(cons) || SCIPconsIsLocal(cons)
      || SCIPconsIsModifiable(cons) || !SCIPconsIsEnforced(cons) || !SCIPconsIsChecked(cons) || SCIPconsGetHdlr(cons) != SCIPfindConshdlr(scip, "nonlinear") )
      return FALSE;
   if( SCIPgetLhsNonlinear(cons) != 0.0 || SCIPgetRhsNonlinear(cons) != 0.0 )
      return FALSE;
   sum = SCIPgetExprNonlinear(cons);
   if( !SCIPisExprSum(scip, sum) || SCIPexprGetNChildren(sum) != 2 || SCIPgetConstantExprSum(sum) != 0.0 )
      return FALSE;
   coefs = SCIPgetCoefsExprSum(sum);
   for( i = 0; i < 2; ++i )
   {
      power = SCIPexprGetChildren(sum)[i];
      carrier = SCIPexprGetChildren(sum)[1-i];
      if( (coefs[i] != 1.0 && coefs[i] != -1.0) || coefs[1-i] != -coefs[i]
         || !SCIPisExprPower(scip, power) || SCIPexprGetNChildren(power) != 1
         || !SCIPisExprVar(scip, SCIPexprGetChildren(power)[0]) || !SCIPisExprVar(scip, carrier) )
         continue;
      if( SCIPgetExponentExprPow(power) != 2.0 && SCIPgetExponentExprPow(power) != 3.0 )
         continue;
      edge->cons = cons;
      edge->x = SCIPgetVarExprVar(SCIPexprGetChildren(power)[0]);
      edge->y = SCIPgetVarExprVar(carrier);
      edge->power = (int)SCIPgetExponentExprPow(power);
      return SCIPvarGetStatus(edge->x) == SCIP_VARSTATUS_ORIGINAL
         && SCIPvarGetStatus(edge->y) == SCIP_VARSTATUS_ORIGINAL && edge->x != edge->y;
   }
   return FALSE;
}

/** Bounds are declared physical bounds, never learned/local bounds or epigraph ranges. */
static SCIP_Bool finiteEndpoint(SCIP* scip, SCIP_Real x)
{
   return isfinite(x) && !SCIPisInfinity(scip, REALABS(x)) && REALABS(x) <= 1e6
      && (x == 0.0 || REALABS(x) >= 1e-6);
}

/** Native aggregation history can round a nonunit product to 1. Never use it as proof. */
static SCIP_VAR* unitColumn(SCIP_VAR* original)
{
   SCIP_VAR* var;
   if( SCIPvarGetStatus(original) != SCIP_VARSTATUS_ORIGINAL || SCIPvarIsDeleted(original) )
      return NULL;
   var = SCIPvarGetTransVar(original);
   return var != NULL && !SCIPvarIsDeleted(var) && SCIPvarGetStatus(var) == SCIP_VARSTATUS_COLUMN
      && SCIPvarIsInLP(var) ? var : NULL;
}

/** Literal original u-v=0 is an exact source proof, independent of presolve arithmetic. */
static SCIP_Bool unitRow(SCIP* scip, SCIP_CONS* cons, UNITROW* unit)
{
   SCIP_VAR** vars;
   SCIP_Real* vals;
   if( !SCIPconsIsOriginal(cons) || SCIPconsIsDeleted(cons) || SCIPconsIsLocal(cons)
      || SCIPconsIsModifiable(cons) || !SCIPconsIsEnforced(cons) || !SCIPconsIsChecked(cons)
      || SCIPconsGetHdlr(cons) != SCIPfindConshdlr(scip, "linear") )
      return FALSE;
   if( SCIPgetNVarsLinear(scip, cons) != 2 || SCIPgetLhsLinear(scip, cons) != 0.0
      || SCIPgetRhsLinear(scip, cons) != 0.0 )
      return FALSE;
   vars = SCIPgetVarsLinear(scip, cons);
   vals = SCIPgetValsLinear(scip, cons);
   if( (vals[0] != 1.0 && vals[0] != -1.0) || vals[1] != -vals[0] || vars[0] == vars[1]
      || SCIPvarGetStatus(vars[0]) != SCIP_VARSTATUS_ORIGINAL
      || SCIPvarGetStatus(vars[1]) != SCIP_VARSTATUS_ORIGINAL
      || SCIPvarIsDeleted(vars[0]) || SCIPvarIsDeleted(vars[1]) )
      return FALSE;
   unit->cons = cons;
   unit->first = vars[0];
   unit->second = vars[1];
   return TRUE;
}

/** Bounded original equality proof walk; every used source row is reauthenticated. */
static SCIP_VAR* graphColumn(SCIP* scip, SCIP_SEPADATA* data, SCIP_VAR* original)
{
   SCIP_VAR* queue[MAXALIASES];
   int nqueue = 1;
   int pos;
   queue[0] = original;
   for( pos = 0; pos < nqueue; ++pos )
   {
      SCIP_VAR* column = unitColumn(queue[pos]);
      int i;
      if( column != NULL )
         return column;
      for( i = 0; i < data->nunits; ++i )
      {
         UNITROW unit;
         SCIP_VAR* next;
         int j;
         data->work -= 8;
         if( data->work <= 0 || SCIPgetSolvingTime(scip) >= data->deadline || SCIPisStopped(scip) )
            return NULL;
         if( !unitRow(scip, data->units[i].cons, &unit)
            || unit.first != data->units[i].first || unit.second != data->units[i].second )
            continue;
         next = unit.first == queue[pos] ? unit.second : (unit.second == queue[pos] ? unit.first : NULL);
         if( next == NULL )
            continue;
         for( j = 0; j < nqueue && queue[j] != next; ++j )
            ;
         if( j == nqueue )
         {
            if( nqueue == MAXALIASES )
               return NULL;
            queue[nqueue++] = next;
         }
      }
   }
   return NULL;
}

static SCIP_RETCODE clearGraphs(SCIP* scip, SCIP_SEPADATA* data)
{
   int i;
   for( i = 0; i < data->ngraphs; ++i )
   {
      GRAPH* g = &data->graphs[i];
      SCIP_CALL( SCIPreleaseCons(scip, &g->square.cons) );
      SCIP_CALL( SCIPreleaseCons(scip, &g->cube.cons) );
      SCIP_CALL( SCIPreleaseVar(scip, &g->square.x) );
      SCIP_CALL( SCIPreleaseVar(scip, &g->square.y) );
      SCIP_CALL( SCIPreleaseVar(scip, &g->cube.y) );
   }
   SCIPfreeBlockMemoryArrayNull(scip, &data->graphs, MAXTRIPLES);
   for( i = 0; i < data->nunits; ++i )
   {
      SCIP_CALL( SCIPreleaseCons(scip, &data->units[i].cons) );
      SCIP_CALL( SCIPreleaseVar(scip, &data->units[i].first) );
      SCIP_CALL( SCIPreleaseVar(scip, &data->units[i].second) );
   }
   SCIPfreeBlockMemoryArrayNull(scip, &data->units, MAXUNITROWS);
   data->nunits = 0;
   data->ngraphs = 0;
   data->points = 0;
   data->opportunities = 0;
   data->work = 0;
   data->added = FALSE;
   return SCIP_OKAY;
}

/** Once per transformed problem; bound even the initial scan, before traversing source. */
static SCIP_RETCODE collectGraphs(SCIP* scip, SCIP_SEPADATA* data, GRAPHEDGE* edges)
{
   int nedges = 0;
   int i;
   int j;
   data->work = MAXWORK;
   SCIP_CALL( SCIPgetRealParam(scip, "limits/time", &data->deadline) );
   if( SCIPgetNOrigConss(scip) > MAXCONSS || SCIPgetNOrigVars(scip) > MAXVARS )
      return SCIP_OKAY;
   for( i = 0; i < SCIPgetNOrigConss(scip); ++i )
   {
      GRAPHEDGE edge;
      UNITROW unit;
      data->work -= 16; /* fixed shallow grammar inspection */
      if( SCIPgetSolvingTime(scip) >= data->deadline || SCIPisStopped(scip) )
         return clearGraphs(scip, data);
      if( graphEdge(scip, SCIPgetOrigConss(scip)[i], &edge) )
      {
         if( nedges == MAXEDGES )
            return clearGraphs(scip, data);
         edges[nedges++] = edge;
      }
      if( unitRow(scip, SCIPgetOrigConss(scip)[i], &unit) )
      {
         if( data->nunits == MAXUNITROWS )
            return clearGraphs(scip, data);
         if( data->units == NULL )
         {
            SCIP_CALL( SCIPallocBlockMemoryArray(scip, &data->units, MAXUNITROWS) );
         }
         SCIP_CALL( SCIPcaptureCons(scip, unit.cons) );
         SCIP_CALL( SCIPcaptureVar(scip, unit.first) );
         SCIP_CALL( SCIPcaptureVar(scip, unit.second) );
         data->units[data->nunits++] = unit;
      }
   }
   if( nedges == 0 )
      return clearGraphs(scip, data);
   SCIP_CALL( SCIPallocBlockMemoryArray(scip, &data->graphs, MAXTRIPLES) );
   for( i = 0; i < nedges; ++i )
   {
      if( edges[i].power != 2 )
         continue;
      for( j = 0; j < nedges; ++j )
      {
         GRAPH* g;
         SCIP_Real lb;
         SCIP_Real ub;
         if( --data->work <= 0 || SCIPgetSolvingTime(scip) >= data->deadline || SCIPisStopped(scip) )
            return clearGraphs(scip, data);
         if( edges[j].power != 3 || edges[j].x != edges[i].x || edges[j].y == edges[i].y )
            continue;
         lb = SCIPvarGetLbOriginal(edges[i].x);
         ub = SCIPvarGetUbOriginal(edges[i].x);
         if( !finiteEndpoint(scip, lb) || !finiteEndpoint(scip, ub) || lb >= ub )
            continue;
         if( data->ngraphs == MAXTRIPLES )
            return clearGraphs(scip, data);
         g = &data->graphs[data->ngraphs];
         g->square = edges[i];
         g->cube = edges[j];
         g->lb = lb;
         g->ub = ub;
         SCIP_CALL( SCIPcaptureCons(scip, g->square.cons) );
         SCIP_CALL( SCIPcaptureCons(scip, g->cube.cons) );
         SCIP_CALL( SCIPcaptureVar(scip, g->square.x) );
         SCIP_CALL( SCIPcaptureVar(scip, g->square.y) );
         SCIP_CALL( SCIPcaptureVar(scip, g->cube.y) );
         ++data->ngraphs;
      }
   }
   return SCIP_OKAY;
}

/** The bounded temporary source buffer exists only after the enabled check. */
static SCIP_DECL_SEPAINIT(sepaInitSharedscalar)
{
   SCIP_SEPADATA* data = SCIPsepaGetData(sepa);
   GRAPHEDGE* edges;
   SCIP_RETCODE retcode;
   if( !data->enabled )
      return SCIP_OKAY;
   SCIP_CALL( SCIPallocBufferArray(scip, &edges, MAXEDGES) );
   retcode = collectGraphs(scip, data, edges);
   SCIPfreeBufferArray(scip, &edges);
   return retcode;
}

/** Recheck original source and ownership immediately before physical row creation. */
static SCIP_Bool currentGraph(SCIP* scip, SCIP_SEPADATA* data, GRAPH* g, SCIP_VAR** v, SCIP_VAR** t)
{
   GRAPHEDGE square;
   GRAPHEDGE cube;
   SCIP_VAR* x;
   if( !graphEdge(scip, g->square.cons, &square) || !graphEdge(scip, g->cube.cons, &cube)
      || square.x != g->square.x || square.y != g->square.y || square.power != 2
      || cube.x != square.x || cube.y != g->cube.y || cube.power != 3
      || SCIPvarGetLbOriginal(square.x) != g->lb || SCIPvarGetUbOriginal(square.x) != g->ub )
      return FALSE;
   x = graphColumn(scip, data, square.x);
   *v = graphColumn(scip, data, square.y);
   *t = graphColumn(scip, data, cube.y);
   return x != NULL && *v != NULL && *t != NULL && x != *v && x != *t && *v != *t;
}

/** Exact identity check after native construction. A changed/dropped coefficient refuses. */
static SCIP_Bool physicalRow(SCIP_ROW* row, SCIP_VAR* v, SCIP_VAR* t, SCIP_Real cv, SCIP_Real ct)
{
   SCIP_COL** cols;
   SCIP_Real* vals;
   int i;
   if( SCIProwGetNNonz(row) != 2 || SCIProwGetConstant(row) != 0.0 || SCIProwGetRhs(row) != 0.0
      || SCIProwIsLocal(row) || SCIProwIsModifiable(row) )
      return FALSE;
   cols = SCIProwGetCols(row);
   vals = SCIProwGetVals(row);
   for( i = 0; i < 2; ++i )
      if( !((SCIPcolGetVar(cols[i]) == v && vals[i] == cv) || (SCIPcolGetVar(cols[i]) == t && vals[i] == ct)) )
         return FALSE;
   return SCIPcolGetVar(cols[0]) != SCIPcolGetVar(cols[1]);
}

/** Pool duplicates are checked natively; also refuse identical rows already in the LP. */
static SCIP_Bool inLP(SCIP* scip, SCIP_SEPADATA* data, SCIP_VAR* v, SCIP_VAR* t, SCIP_Real cv, SCIP_Real ct)
{
   int i;
   if( SCIPgetNLPRows(scip) > MAXCONSS )
      return TRUE;
   for( i = 0; i < SCIPgetNLPRows(scip); ++i )
   {
      if( --data->work <= 0 )
         return TRUE;
      if( physicalRow(SCIPgetLPRows(scip)[i], v, t, cv, ct) )
         return TRUE;
   }
   return FALSE;
}

/** Common hard-abort guards, deliberately excluding entry-only opportunity/point caps.
 * Before addRow all operations only inspect source/LP or own unpublished rows;
 * none solve/change the LP or dispatch user events. Pin the LP solve counter too.
 */
static SCIP_Bool selectionCurrent(SCIP* scip, SCIP_SEPADATA* data, SCIP_Longint nlps)
{
   return data->enabled && !data->added && data->work > 0 && SCIPgetDepth(scip) == 0
      && SCIPgetLPSolstat(scip) == SCIP_LPSOLSTAT_OPTIMAL && SCIPgetNCuts(scip) == 0
      && SCIPgetNLPs(scip) == nlps && SCIPgetNLPRows(scip) <= MAXCONSS
      && SCIPgetSolvingTime(scip) < data->deadline && !SCIPisStopped(scip);
}

/** Explicit build attestation covers BOTH this unit and native LP activity/norm:
 * binary64, no unsafe reassociation/finite-only math, no excess precision.
 * Unknown builds use native construction. Never alter the floating environment.
 * On the qualified x86 SSE build, inspect rounding plus DAZ/FTZ on every screen.
 */
static SCIP_Bool screenEnvironment(void)
{
#if defined(SCIP_SHAREDSCALAR_IEEE) && SCIP_SHAREDSCALAR_IEEE == 1 \
   && defined(__x86_64__) && defined(__SSE2__) && !defined(__FAST_MATH__) \
   && (!defined(__FINITE_MATH_ONLY__) || __FINITE_MATH_ONLY__ == 0) \
   && FLT_RADIX == 2 && DBL_MANT_DIG == 53 && DBL_MAX_EXP == 1024 && FLT_EVAL_METHOD == 0
   return fegetround() == FE_TONEAREST && (_mm_getcsr() & 0xffc0u) == 0x1f80u;
#else
   return FALSE;
#endif
}

/** Outward bound for an intact cv*v + ct*t <= 0 row, ct = +/-1.
 * Unit norm contribution ensures the native Euclidean denominator >= 1.
 * Refusal is only a proof of inability to pass the strict root threshold or
 * improve a fully native-qualified best. All unsupported cases fall through.
 */
static SCIP_Bool screenCandidate(SCIP* scip, SCIP_VAR* v, SCIP_VAR* t,
   SCIP_Real cv, SCIP_Real ct, SCIP_Bool hasbest, SCIP_Real bestscore)
{
   SCIP_Real product;
   SCIP_Real outward;
   SCIP_Real activity;
   SCIP_Real upper;
   SCIP_Real threshold;
   SCIP_Real vp;
   SCIP_Real tp;
   char norm;
   if( !screenEnvironment() )
      return FALSE;
   SCIP_CALL_ABORT( SCIPgetCharParam(scip, "separating/efficacynorm", &norm) );
   if( norm != 'e' )
      return FALSE;
   SCIP_CALL_ABORT( SCIPgetRealParam(scip, "separating/minefficacyroot", &threshold) );
   if( !isfinite(threshold) || threshold < 0.0 )
      return FALSE;
   vp = SCIPvarGetLPSol(v);
   tp = SCIPvarGetLPSol(t);
   if( !isfinite(vp) || !isfinite(tp) )
      return FALSE;
   product = cv * vp;
   outward = nextafter(product, INFINITY);
   activity = outward + ct * tp;
   upper = nextafter(activity, INFINITY);
   if( !isfinite(product) || !isfinite(outward) || !isfinite(activity) || !isfinite(upper) )
      return FALSE;
   upper = MAX(0.0, upper);
   return upper <= threshold || (hasbest && upper <= bestscore);
}

static SCIP_DECL_SEPAEXECLP(sepaExeclpSharedscalar)
{
   SCIP_SEPADATA* data = SCIPsepaGetData(sepa);
   SCIP_ROW* trial = NULL;
   SCIP_ROW* best = NULL;
   SCIP_Real bestscore = 0.0;
   int bestgraph = -1;
   int bestside = -1;
   SCIP_Longint nlps;
   SCIP_RETCODE retcode = SCIP_OKAY;
   SCIP_RETCODE releasecode;
   int i;
   *result = SCIP_DIDNOTRUN;
   if( !data->enabled )
      return SCIP_OKAY;
   nlps = SCIPgetNLPs(scip);
   if( data->ngraphs == 0 || data->points >= MAXPOINTS || data->opportunities >= MAXOPPORTUNITIES
      || !selectionCurrent(scip, data, nlps) )
      return SCIP_OKAY;
   ++data->points;
   *result = SCIP_DIDNOTFIND;
   /* Source order, lower then upper; strict improvement preserves stable ties.
    * 32 credits per trial prepay comparison, owner moves and its eventual release.
    * Native internals are bounded separately by dimensions, not instruction counts.
    */
   for( i = 0; i < data->ngraphs && data->opportunities < MAXOPPORTUNITIES; ++i )
   {
      SCIP_VAR* v;
      SCIP_VAR* t;
      int side;
      SCIP_Bool valid;
      GRAPH* g = &data->graphs[i];
      data->work -= 128;
      if( !selectionCurrent(scip, data, nlps) )
         goto CLEANUP;
      valid = currentGraph(scip, data, g, &v, &t);
      if( !selectionCurrent(scip, data, nlps) )
         goto CLEANUP;
      if( !valid )
         continue;
      for( side = 0; side < 2 && data->opportunities < MAXOPPORTUNITIES; ++side )
      {
         SCIP_Real cv = side == 0 ? g->lb : -g->ub;
         SCIP_Real ct = side == 0 ? -1.0 : 1.0;
         SCIP_Real score = 0.0;
         if( !selectionCurrent(scip, data, nlps) )
            goto CLEANUP;
         if( cv == 0.0 )
            continue;
         ++data->opportunities; /* persistent authenticated nonzero opportunities; no refunds */
         data->work -= SCREENWORK; /* actual screen, including fallback, additional to native work */
         if( !selectionCurrent(scip, data, nlps) )
            goto CLEANUP;
         valid = screenCandidate(scip, v, t, cv, ct, best != NULL, bestscore);
         if( !selectionCurrent(scip, data, nlps) )
            goto CLEANUP;
         if( valid )
            continue;
         data->work -= 32;
         if( !selectionCurrent(scip, data, nlps) )
            goto CLEANUP;
         retcode = SCIPcreateEmptyRowSepa(scip, &trial, sepa, "sharedscalar", -SCIPinfinity(scip), 0.0,
               FALSE, FALSE, TRUE);
         if( retcode != SCIP_OKAY )
            goto CLEANUP;
         /* Reserve both authenticated COLUMN entries in the native initial
          * allocation, even with small native array-growth settings. There is
          * no nonempty growth or variable conversion on this two-entry path.
          */
         retcode = SCIPaddVarsToRow(scip, trial, 2, (SCIP_VAR*[]){v, t}, (SCIP_Real[]){cv, ct});
         if( retcode != SCIP_OKAY )
            goto CLEANUP;
         valid = physicalRow(trial, v, t, cv, ct) && SCIProwGetLhs(trial) == -SCIPinfinity(scip)
            && SCIPisCutApplicable(scip, trial);
         if( valid )
         {
            score = SCIPgetCutEfficacy(scip, NULL, trial);
            valid = isfinite(score) && SCIPisCutEfficacious(scip, NULL, trial)
               && SCIPisCutNew(scip, trial) && !inLP(scip, data, v, t, cv, ct);
         }
         /* FALSE from a proof/duplicate helper can also signal exhaustion. */
         if( !selectionCurrent(scip, data, nlps) )
            goto CLEANUP;
         if( valid && (best == NULL || score > bestscore) )
         {
            if( best != NULL )
            {
               retcode = SCIPreleaseRow(scip, &best);
               if( retcode != SCIP_OKAY )
                  goto CLEANUP;
            }
            best = trial;
            trial = NULL;
            bestgraph = i;
            bestside = side;
            bestscore = score;
         }
         if( trial != NULL )
         {
            retcode = SCIPreleaseRow(scip, &trial);
            if( retcode != SCIP_OKAY )
               goto CLEANUP;
         }
      }
   }
   if( best != NULL )
   {
      SCIP_VAR* v;
      SCIP_VAR* t;
      GRAPH* g = &data->graphs[bestgraph];
      SCIP_Real cv = bestside == 0 ? g->lb : -g->ub;
      SCIP_Real ct = bestside == 0 ? -1.0 : 1.0;
      SCIP_Real score;
      SCIP_Bool infeasible = FALSE;
      /* 32 final constant credits, plus the actual shallow/proof/LP rescans.
       * No new opportunity, creation, point, budget or release debit at normal cap completion.
       */
      data->work -= 32 + 128;
      if( !selectionCurrent(scip, data, nlps) || !currentGraph(scip, data, g, &v, &t)
         || !selectionCurrent(scip, data, nlps)
         || !physicalRow(best, v, t, cv, ct) || SCIProwGetLhs(best) != -SCIPinfinity(scip)
         || !SCIPisCutApplicable(scip, best) )
         goto CLEANUP;
      score = SCIPgetCutEfficacy(scip, NULL, best);
      if( !isfinite(score) || !SCIPisCutEfficacious(scip, NULL, best) || !SCIPisCutNew(scip, best)
         || inLP(scip, data, v, t, cv, ct) || !selectionCurrent(scip, data, nlps) )
         goto CLEANUP;
      retcode = SCIPaddRow(scip, best, FALSE, &infeasible);
      if( retcode != SCIP_OKAY )
         goto CLEANUP;
      data->added = TRUE;
      *result = infeasible ? SCIP_CUTOFF : SCIP_SEPARATED;
   }
CLEANUP:
   /* Cleanup is prepaid and mandatory even on exhausted work/time. Attempt both
    * releases and preserve the first API error, including successful-add cleanup.
    */
   if( trial != NULL )
   {
      releasecode = SCIPreleaseRow(scip, &trial);
      if( retcode == SCIP_OKAY )
         retcode = releasecode;
   }
   if( best != NULL )
   {
      releasecode = SCIPreleaseRow(scip, &best);
      if( retcode == SCIP_OKAY )
         retcode = releasecode;
   }
   return retcode;
}

static SCIP_DECL_SEPAEXIT(sepaExitSharedscalar)
{
   return clearGraphs(scip, SCIPsepaGetData(sepa));
}

static SCIP_DECL_SEPAFREE(sepaFreeSharedscalar)
{
   SCIP_SEPADATA* data = SCIPsepaGetData(sepa);
   SCIP_CALL( clearGraphs(scip, data) );
   SCIPfreeBlockMemory(scip, &data);
   SCIPsepaSetData(sepa, NULL);
   return SCIP_OKAY;
}

/* Deliberately no copy callback: sub-SCIPs do not inherit cached original authority. */
SCIP_RETCODE SCIPincludeSepaSharedscalar(SCIP* scip)
{
   SCIP_SEPA* sepa = NULL;
   SCIP_SEPADATA* data;
   SCIP_CALL( SCIPallocClearBlockMemory(scip, &data) );
   SCIP_CALL( SCIPincludeSepaBasic(scip, &sepa, "sharedscalar", "bounded original cubic graph rows",
         -1000000, 0, 1.0, FALSE, TRUE, sepaExeclpSharedscalar, NULL, data) );
   SCIP_CALL( SCIPsetSepaInit(scip, sepa, sepaInitSharedscalar) );
   SCIP_CALL( SCIPsetSepaExit(scip, sepa, sepaExitSharedscalar) );
   SCIP_CALL( SCIPsetSepaFree(scip, sepa, sepaFreeSharedscalar) );
   SCIP_CALL( SCIPaddBoolParam(scip, "separating/sharedscalar/enabled", "enable bounded fixed cubic graph rows",
         &data->enabled, FALSE, FALSE, NULL, NULL) );
   return SCIP_OKAY;
}
