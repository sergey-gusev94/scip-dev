/* Apache-2.0. Whole scalar expression ranges, preserving native handlers. */
#include "scip/nlhdlr_composite.h"
#include "scip/composite_interval.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr.h"
#include "scip/expr_pow.h"
#include "scip/expr_product.h"
#include "scip/expr_sum.h"
#include "scip/expr_value.h"
#include "scip/expr_var.h"
#include "scip/intervalarith.h"
#include "scip/nlhdlr.h"
#include "scip/paramset.h"
#include "scip/pub_misc.h"
#include "scip/pub_nlhdlr.h"
#include "scip/scip_copy.h"
#include "scip/scip_expr.h"
#include "scip/scip_numerics.h"
#include <stdint.h>
#include <string.h>
#include <time.h>

#define NAME "composite"
#define MAXN 512
#define MAXV 8
#define MAXCELLS 512
#define VISITS 200000
#define WORK 2500000
#define PUBLISHWORK 50000
#define INITIALWORK 250000

typedef struct
{
   SCIP_EXPR* expr;
   int n;
   SCIP_VAR* vars[MAXV];
   SCIP_Real a[MAXV];
   SCIP_Real b;
} AFF;
typedef struct
{
   int op, n, edge;
   SCIP_Real p;
   CI a, b;
} OP;
typedef struct
{
   OP* ops;
   int* edges;
   SCIP_Real* weights;
   int n, ne, nl;
} TAPE;
typedef struct
{
   AFF carrier;
   TAPE* tape;
   SCIP_Real lo, hi;
   CI range;
   CI current;
   CI baseline;
   int first, last, nextgroup;
   SCIP_Bool cached;
   SCIP_Bool activecache;
} GROUP;
struct SCIP_NlhdlrExprData
{
   GROUP* groups;
   int ng;
   int nchildren;
   int* membership;
   SCIP_Bool sum;
   int misses;
};

struct SCIP_NlhdlrData
{
   long visits, work;
   SCIP_Bool applicable, acted;
   SCIP_Real seconds, entered;
};
static long
workLimit (const SCIP_NLHDLRDATA* data)
{
   return data->acted ? WORK : INITIALWORK;
}
static SCIP_Real
ticks (void)
{
   return (SCIP_Real)clock () / CLOCKS_PER_SEC;
}
static int
usable (SCIP_Real x)
{
   return isfinite (x) && fabs (x) < 1e19;
}
static CI
intersect (CI a, CI b)
{
   return ci (fmax (a.lo, b.lo), fmin (a.hi, b.hi));
}

/* Direct stored affine leaves only: no rounded re-expansion or normalization. */
static int
affine (SCIP_EXPR* e, AFF* a)
{
   int i, j, n;
   const char* s = SCIPexprhdlrGetName (SCIPexprGetHdlr (e));
   memset (a, 0, sizeof (*a));
   a->expr = e;
   if (!strcmp (s, "var"))
   {
      a->n = 1;
      a->vars[0] = SCIPgetVarExprVar (e);
      a->a[0] = 1;
      return 1;
   }
   if (!strcmp (s, "sum"))
   {
      n = SCIPexprGetNChildren (e);
      if (n > MAXV)
         return 0;
      a->b = SCIPgetConstantExprSum (e);
      if (!isfinite (a->b))
         return 0;
      for (i = 0; i < n; i++)
      {
         SCIP_EXPR* c = SCIPexprGetChildren (e)[i];
         SCIP_Real v = SCIPgetCoefsExprSum (e)[i];
         if (strcmp (SCIPexprhdlrGetName (SCIPexprGetHdlr (c)), "var"))
            return 0;
         if (!isfinite (v))
            return 0;
         if (v == 0)
            continue;
         a->vars[a->n] = SCIPgetVarExprVar (c);
         a->a[a->n++] = v;
      }
      for (i = 0; i < a->n; i++)
         for (j = i + 1; j < a->n; j++)
            if (SCIPvarGetIndex (a->vars[j]) < SCIPvarGetIndex (a->vars[i]))
            {
               SCIP_VAR* v = a->vars[i];
               SCIP_Real c = a->a[i];
               a->vars[i] = a->vars[j];
               a->a[i] = a->a[j];
               a->vars[j] = v;
               a->a[j] = c;
            }
      return a->n > 0;
   }
   return 0;
}
/* Equality of products of binary64 numbers is tested with exact 106-bit mantissas. */
static int
sameproduct (SCIP_Real a, SCIP_Real b, SCIP_Real c, SCIP_Real d)
{
#if defined(__SIZEOF_INT128__)
   int ea, eb, ec, ed;
   uint64_t ma, mb, mc, md;
   __uint128_t p, q;
   if ((a == 0 || b == 0) || (c == 0 || d == 0))
      return (a == 0 || b == 0) && (c == 0 || d == 0);
   if ((signbit (a) != signbit (b)) != (signbit (c) != signbit (d)))
      return 0;
   ma = (uint64_t)ldexp (frexp (fabs (a), &ea), 53);
   mb = (uint64_t)ldexp (frexp (fabs (b), &eb), 53);
   mc = (uint64_t)ldexp (frexp (fabs (c), &ec), 53);
   md = (uint64_t)ldexp (frexp (fabs (d), &ed), 53);
   p = (__uint128_t)ma * mb;
   q = (__uint128_t)mc * md;
   ea += eb;
   ec += ed;
   while ((p & 1) == 0)
   {
      p >>= 1;
      ea++;
   }
   while ((q & 1) == 0)
   {
      q >>= 1;
      ec++;
   }
   return p == q && ea == ec;
#else
   /* A portable exact sufficient test; undecided proportionalities refuse. */
   return (a == c && b == d) || (a == d && b == c) || ((a == 0 || b == 0) && (c == 0 || d == 0));
#endif
}
static int
proportional (const AFF* a, const AFF* b)
{
   int i;
   if (a->n != b->n || !a->n)
      return 0;
   for (i = 0; i < a->n; i++)
      if (a->vars[i] != b->vars[i] || !sameproduct (a->a[i], b->a[0], b->a[i], a->a[0]))
         return 0;
   return 1;
}
static int
carrier (SCIP_EXPR* e, AFF* a, int* left)
{
   int i;
   if (--*left < 0)
      return 0;
   if (affine (e, a))
      return 1;
   for (i = 0; i < SCIPexprGetNChildren (e); i++)
      if (carrier (SCIPexprGetChildren (e)[i], a, left))
         return 1;
   return 0;
}
static int
compile (SCIP_EXPR* e, const AFF* base, TAPE* t, int* left)
{
   OP o;
   AFF a;
   int i, idx, n = SCIPexprGetNChildren (e), kids[MAXN];
   const char* s;
   if (--*left < 0 || t->n >= MAXN - 1 || n >= MAXN)
      return -1;
   memset (&o, 0, sizeof (o));
   if (affine (e, &a))
   {
      if (!proportional (&a, base))
         return -1;
      o.op = 1;
      if (a.expr == base->expr)
      {
         o.a = cp (1);
         o.b = cp (0);
      }
      else
      {
         o.a = cd (cp (a.a[0]), cp (base->a[0]));
         o.b = cs (cp (a.b), cm (o.a, cp (base->b)));
      }
   }
   else
   {
      s = SCIPexprhdlrGetName (SCIPexprGetHdlr (e));
      if (!strcmp (s, "val"))
      {
         o.op = 0;
         o.a = cp (SCIPgetValueExprValue (e));
      }
      else
      {
         if (!strcmp (s, "sum"))
         {
            o.op = 2;
            o.a = cp (SCIPgetConstantExprSum (e));
         }
         else if (!strcmp (s, "prod"))
         {
            o.op = 3;
            o.a = cp (SCIPgetCoefExprProduct (e));
         }
         else if (!strcmp (s, "pow"))
         {
            o.op = 4;
            o.p = SCIPgetExponentExprPow (e);
            if (!isfinite (o.p) || (o.p == floor (o.p) && fabs (o.p) > 64))
               return -1;
            t->nl++;
         }
         else if (!strcmp (s, "exp"))
         {
            o.op = 5;
            t->nl++;
         }
         else if (!strcmp (s, "log"))
         {
            o.op = 6;
            t->nl++;
         }
         else
            return -1;
         if (o.op == 3 && n >= 2)
            t->nl++;
         for (i = 0; i < n; i++)
         {
            kids[i] = compile (SCIPexprGetChildren (e)[i], base, t, left);
            if (kids[i] < 0)
               return -1;
         }
         if (t->ne + n > MAXN * 2)
            return -1;
         o.edge = t->ne;
         o.n = n;
         for (i = 0; i < n; i++)
         {
            SCIP_Real w = o.op == 2 ? SCIPgetCoefsExprSum (e)[i] : 1;
            if (!isfinite (w))
               return -1;
            t->edges[t->ne] = kids[i];
            t->weights[t->ne++] = w;
         }
      }
   }
   if (!isfinite (o.a.lo) || !isfinite (o.a.hi) || !isfinite (o.b.lo) || !isfinite (o.b.hi) || !isfinite (o.p))
      return -1;
   idx = t->n;
   t->ops[t->n++] = o;
   return idx;
}
static CI
eval (const TAPE* t, CI x, SCIP_NLHDLRDATA* d, long* local)
{
   CI values[MAXN];
   int i, j;
   if (d->work + t->n > workLimit (d) - PUBLISHWORK || *local < t->n)
      return whole ();
   d->work += t->n;
   *local -= t->n;
   for (i = 0; i < t->n; i++)
   {
      const OP* o = &t->ops[i];
      CI v = o->a;
      if (o->op == 1)
         v = ca (cm (o->a, x), o->b);
      else if (o->op == 2 || o->op == 3)
         for (j = 0; j < o->n; j++)
         {
            CI c = values[t->edges[o->edge + j]];
            v = o->op == 2 ? ca (v, cm (cp (t->weights[o->edge + j]), c)) : cm (v, c);
         }
      else if (o->op == 4)
         v = cw (values[t->edges[o->edge]], o->p);
      else if (o->op == 5)
         v = ce (values[t->edges[o->edge]]);
      else if (o->op == 6)
         v = cl (values[t->edges[o->edge]]);
      values[i] = v;
   }
   return values[t->n - 1];
}
/* A complete cover is retained at every iteration. Point values only steer refinement. */
static CI
range (SCIP* scip, GROUP* g, SCIP_NLHDLRDATA* d, SCIP_INTERVAL box, SCIP_Bool refine, CI baseline)
{
   SCIP_Real ls[MAXCELLS], us[MAXCELLS], mn = INFINITY, mx = -INFINITY;
   CI vs[MAXCELLS], v, inherited = whole ();
   long left = 4096;
   int n = 1, i, k;
   SCIP_Real low, high, gap, best, a, b, m, tol;
   if (!usable (box.inf) || !usable (box.sup) || box.inf > box.sup)
      return whole ();

   if (g->cached && g->lo <= box.inf && box.sup <= g->hi)
      inherited = intersect (inherited, g->range);
   if (g->cached)
   {
      if (!finiteci (inherited) || g->activecache || !d->acted)
         return inherited;
      /* Upgrade a bootstrap proof once, on its original box. Never replace it
       * by a sibling-local certificate with a different scope. */
      box.inf = g->lo;
      box.sup = g->hi;
   }
   if (!refine || d->work >= workLimit (d) - PUBLISHWORK)
      return inherited;
   ls[0] = box.inf;
   us[0] = box.sup;
   vs[0] = intersect (eval (g->tape, ci (ls[0], us[0]), d, &left), inherited);
   v = eval (g->tape, cp (ls[0]), d, &left);
   if (finiteci (v))
   {
      mn = fmin (mn, v.hi);
      mx = fmax (mx, v.lo);
   }
   v = eval (g->tape, cp (us[0]), d, &left);
   if (finiteci (v))
   {
      mn = fmin (mn, v.hi);
      mx = fmax (mx, v.lo);
   }
   while (n < MAXCELLS && left >= 3 * g->tape->n && d->work + 3 * g->tape->n <= workLimit (d) - PUBLISHWORK
          && !SCIPisStopped (scip))
   {
      best = -1;
      k = 0;
      low = INFINITY;
      high = -INFINITY;
      for (i = 0; i < n; i++)
      {
         low = fmin (low, vs[i].lo);
         high = fmax (high, vs[i].hi);
         gap = fmax (mn - vs[i].lo, vs[i].hi - mx);
         if (gap > best)
         {
            best = gap;
            k = i;
         }
      }
      /* Spend the larger allowance only after a cheap cover already beats
       * a maintained finite native enclosure. A native-covered group stops. */
      if (4096 - left >= 512 && (!finiteci (baseline)
          || (!SCIPisGT (scip, low, baseline.lo) && !SCIPisLT (scip, high, baseline.hi))))
         break;
      tol = 1e-3 * fmax (1e-3, fmax (fabs (mn), fabs (mx)));
      if (isfinite (best) && best <= tol)
         break;
      a = ls[k];
      b = us[k];
      m = a + (b - a) * .5;
      if (!(a < m && m < b))
         break;
      v = eval (g->tape, cp (m), d, &left);
      if (finiteci (v))
      {
         mn = fmin (mn, v.hi);
         mx = fmax (mx, v.lo);
      }
      vs[n] = intersect (eval (g->tape, ci (m, b), d, &left), inherited);
      ls[n] = m;
      us[n] = b;
      vs[k] = intersect (eval (g->tape, ci (a, m), d, &left), inherited);
      us[k] = m;
      n++;
   }
   low = INFINITY;
   high = -INFINITY;
   for (i = 0; i < n; i++)
   {
      low = fmin (low, vs[i].lo);
      high = fmax (high, vs[i].hi);
   }
   v = ci (low, high);
   if (g->cached && box.inf >= g->lo && box.sup <= g->hi)
   {
      v.lo = fmax (v.lo, g->range.lo);
      v.hi = fmin (v.hi, g->range.hi);
   }
   {
      g->cached = finiteci (v);
      g->activecache = d->acted;
      g->lo = box.inf;
      g->hi = box.sup;
      g->range = v;
   }
   return v;
}
static CI
native (SCIP_INTERVAL v)
{
   return ci (v.inf <= -SCIP_INTERVAL_INFINITY ? -INFINITY : v.inf,
              v.sup >= SCIP_INTERVAL_INFINITY ? INFINITY : v.sup);
}

/* Cover both absolute and relative native bound feasibility allowances. If
 * |x-b| <= f max(1,|x|,|b|), then |x-b| <= f/(1-f) max(1,|b|). */
static CI
variablebox (SCIP* scip, SCIP_VAR* v, SCIP_DECL_EXPR_INTEVALVAR ((*callback)), void* callbackdata)
{
   SCIP_INTERVAL supplied;
   SCIP_Real l, u, f = SCIPfeastol (scip);
   CI ratio;
   if (callback != NULL)
      supplied = callback (scip, v, callbackdata);
   else
   {
      supplied.inf = SCIPvarGetLbLocal (v);
      supplied.sup = SCIPvarGetUbLocal (v);
   }
   l = supplied.inf;
   u = supplied.sup;
   if (SCIPisInfinity (scip, fabs (l)) || SCIPisInfinity (scip, fabs (u)) || !usable (l) || !usable (u)
       || !(f >= 0 && f < 1))
      return whole ();
   ratio = cd (cp (f), cs (cp (1), cp (f)));
   return ci (cs (cp (l), cm (ratio, cp (fmax (1, fabs (l))))).lo,
              ca (cp (u), cm (ratio, cp (fmax (1, fabs (u))))).hi);
}
static SCIP_INTERVAL
carrierbox (SCIP* scip, const AFF* a, SCIP_DECL_EXPR_INTEVALVAR ((*callback)), void* callbackdata)
{
   CI r = cp (a->b);
   int i;
   for (i = 0; i < a->n; i++)
      r = ca (r, cm (cp (a->a[i]), variablebox (scip, a->vars[i], callback, callbackdata)));
   return convert (r);
}

static SCIP_DECL_NLHDLRDETECT (detectComposite)
{
   SCIP_NLHDLRDATA* d = SCIPnlhdlrGetData (nlhdlr);
   SCIP_NLHDLREXPRDATA* data;
   int i, j, n, left, used, idx, nn;
   int* buckets;
   int* nextchild;
   SCIP_EXPR** children;
   SCIP_Bool sum;
   SCIP_Real started;
   if (FLT_RADIX != 2 || DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024 || DBL_MIN_EXP != -1021
       || SCIPgetSubscipDepth (scip) > 0 || d->visits >= VISITS)
      return SCIP_OKAY;
   /* Only exclusive constraint roots have a certified absolute row allowance.
    * A shared subexpression may be scaled by an unrelated user row: refuse it. */
   if (cons == NULL || !SCIPisExprSum (scip, expr) || SCIPexprGetNUses (expr) > 1)
      return SCIP_OKAY;
   if (SCIPgetStage (scip) == SCIP_STAGE_SOLVING && SCIPgetDepth (scip) > 0)
      return SCIP_OKAY;
   if (!d->applicable && SCIPgetNRuns (scip) > 1)
      return SCIP_OKAY;
#if defined(__FAST_MATH__)
   return SCIP_OKAY;
#endif
   started = ticks ();
   d->entered = started;
   sum = SCIPisExprSum (scip, expr);
   n = sum ? SCIPexprGetNChildren (expr) : 1;
   if (n > VISITS - d->visits)
   {
      d->visits = VISITS;
      d->seconds += ticks () - started;
      return SCIP_OKAY;
   }
   SCIP_CALL (SCIPallocBlockMemory (scip, &data));
   memset (data, 0, sizeof (*data));
   data->sum = sum;
   data->nchildren = n;
   SCIP_CALL (SCIPallocBlockMemoryArray (scip, &data->groups, n));
   SCIP_CALL (SCIPallocBlockMemoryArray (scip, &data->membership, n));
   for (i = 0; i < n; i++)
      data->membership[i] = -1;
   SCIP_CALL (SCIPallocBufferArray (scip, &buckets, n));
   SCIP_CALL (SCIPallocBufferArray (scip, &nextchild, n));
   for (i = 0; i < n; ++i)
      buckets[i] = nextchild[i] = -1;
   children = sum ? SCIPexprGetChildren (expr) : &expr;
   for (i = 0; i < n && d->visits < VISITS; i++)
   {
      AFF a;
      unsigned int bucket;
      OP ops[MAXN];
      int edges[MAXN * 2];
      SCIP_Real weights[MAXN * 2];
      TAPE probe;
      left = (int)fmin (256, VISITS - d->visits);
      used = left;
      if (!carrier (children[i], &a, &left))
      {
         d->visits += used - left;
         continue;
      }
      d->visits += used - left;
      memset (&probe, 0, sizeof (probe));
      probe.ops = ops;
      probe.edges = edges;
      probe.weights = weights;
      left = (int)fmin (256, fmax (0, VISITS - d->visits));
      used = left;
      idx = compile (children[i], &a, &probe, &left);
      d->visits += used - left;
      if (idx < 0 || probe.nl == 0)
         continue;
      /* Proportional carriers have the same first variable. Hash that exact
       * index, then retain the exact proportionality test within the bucket. */
      bucket = ((unsigned int)SCIPvarGetIndex (a.vars[0]) * 2654435761u) % (unsigned int)n;
      for (j = buckets[bucket]; j >= 0; j = data->groups[j].nextgroup)
      {
         if (++d->visits >= VISITS)
            break;
         if (proportional (&a, &data->groups[j].carrier))
            break;
      }
      if (d->visits >= VISITS)
         break;
      if (j < 0)
      {
         j = data->ng++;
         memset (&data->groups[j], 0, sizeof (GROUP));
         data->groups[j].carrier = a;
         data->groups[j].first = data->groups[j].last = -1;
         data->groups[j].nextgroup = buckets[bucket];
         buckets[bucket] = j;
      }
      data->membership[i] = j;
      if (data->groups[j].last >= 0)
         nextchild[data->groups[j].last] = i;
      else
         data->groups[j].first = i;
      data->groups[j].last = i;
   }
   /* Compile each complete same-carrier group with its actual sum coefficients. */
   for (j = 0; j < data->ng && d->visits < VISITS; j++)
   {
      GROUP* g = &data->groups[j];
      SCIP_INTERVAL domain = carrierbox (scip, &g->carrier, NULL, NULL);
      TAPE temporary;
      TAPE* t = &temporary;
      OP ops[MAXN], root;
      int edges[MAXN * 2], kids[MAXN];
      SCIP_Real weights[MAXN * 2], coefs[MAXN];
      /* Decline unusable carriers at detection. Never request activity
       * registration, which can change native handler selection. */
      if (!usable (domain.inf) || !usable (domain.sup) || domain.inf > domain.sup)
         continue;
      memset (t, 0, sizeof (*t));
      t->ops = ops;
      t->edges = edges;
      t->weights = weights;
      nn = 0;
      left = (int)fmin (256, VISITS - d->visits);
      used = left;
      for (i = g->first; i >= 0; i = nextchild[i])
      {
         if (--left < 0)
            break;
         idx = compile (children[i], &g->carrier, t, &left);
         if (idx < 0 || nn >= MAXN - 1)
         {
            left = -1;
            break;
         }
         kids[nn] = idx;
         coefs[nn] = sum ? SCIPgetCoefsExprSum (expr)[i] : 1;
         nn++;
      }
      d->visits += used - left;
      if (left < 0 || t->nl < 2 || t->n >= MAXN || t->ne + nn > MAXN * 2)
      {
         continue;
      }
      memset (&root, 0, sizeof (root));
      root.op = 2;
      root.a = cp (0);
      root.n = nn;
      root.edge = t->ne;
      for (i = 0; i < nn; i++)
      {
         t->edges[t->ne] = kids[i];
         t->weights[t->ne++] = coefs[i];
      }
      t->ops[t->n++] = root;
      SCIP_CALL (SCIPallocBlockMemory (scip, &g->tape));
      *g->tape = *t;
      SCIP_CALL (SCIPduplicateBlockMemoryArray (scip, &g->tape->ops, t->ops, t->n));
      SCIP_CALL (SCIPduplicateBlockMemoryArray (scip, &g->tape->edges, t->edges, t->ne));
      SCIP_CALL (SCIPduplicateBlockMemoryArray (scip, &g->tape->weights, t->weights, t->ne));
      SCIPcaptureExpr (g->carrier.expr);
      d->applicable = TRUE;
   }
   nn = 0;
   for (j = 0; j < data->ng; j++)
      if (data->groups[j].tape)
         nn++;
   if (nn)
   {
      *nlhdlrexprdata = data;
      *participating = SCIP_NLHDLR_METHOD_ACTIVITY;
   }
   else
   {
      SCIPfreeBlockMemoryArray (scip, &data->membership, n);
      SCIPfreeBlockMemoryArray (scip, &data->groups, n);
      SCIPfreeBlockMemory (scip, &data);
   }
   SCIPfreeBufferArray (scip, &nextchild);
   SCIPfreeBufferArray (scip, &buckets);
   d->seconds += ticks () - started;
   return SCIP_OKAY;
}
static SCIP_DECL_NLHDLRFREEEXPRDATA (freeCompositeExpr)
{
   SCIP_NLHDLREXPRDATA* x = *nlhdlrexprdata;
   int j;
   for (j = 0; j < x->ng; j++)
   {
      GROUP* g = &x->groups[j];
      if (g->tape)
      {
         SCIP_CALL (SCIPreleaseExpr (scip, &g->carrier.expr));
         SCIPfreeBlockMemoryArray (scip, &g->tape->ops, g->tape->n);
         SCIPfreeBlockMemoryArray (scip, &g->tape->edges, g->tape->ne);
         SCIPfreeBlockMemoryArray (scip, &g->tape->weights, g->tape->ne);
         SCIPfreeBlockMemory (scip, &g->tape);
      }
   }
   SCIPfreeBlockMemoryArray (scip, &x->membership, x->nchildren);
   SCIPfreeBlockMemoryArray (scip, &x->groups, x->nchildren);
   SCIPfreeBlockMemory (scip, nlhdlrexprdata);
   return SCIP_OKAY;
}
/* Absolute nonlinear-row acceptance uses feastol (computeViolation in
 * cons_nonlinear.c); its display scaling does not enter feasibility checks.
 * We only handle exclusive constraint roots, so no coefficient transport from
 * another user row is assumed. The variable box separately covers bound error. */
static CI
rowAllowance (SCIP* scip, CI value)
{
   return ca (value, ci (-SCIPfeastol (scip), SCIPfeastol (scip)));
}

/* Do not request activity maintenance: registration re-runs native detection. */
static SCIP_Bool
maintained (SCIP* scip, SCIP_EXPR* expr)
{
   return SCIPisExprVar (scip, expr) || SCIPisExprValue (scip, expr)
          || SCIPgetExprNPropUsesActivityNonlinear (expr) + SCIPgetExprNSepaUsesActivityNonlinear (expr) > 0;
}

/* Native activities need not include accepted variable-bound violations. Evaluate
 * fallback terms independently over the same enlarged box as the private groups.
 * Unsupported nodes give the whole line, which can never justify a tightening. */
static CI
remainderRange (SCIP* scip, SCIP_EXPR* expr, SCIP_NLHDLRDATA* d,
           SCIP_DECL_EXPR_INTEVALVAR ((*callback)), void* callbackdata, int depth, int* left)
{
   const char* name;
   CI v;
   int i, n = SCIPexprGetNChildren (expr);
   if (depth > 64 || --*left < 0 || n > *left || d->work + n + 1 >= workLimit (d))
      return whole ();
   d->work += n + 1;
   if (SCIPisExprVar (scip, expr))
      return variablebox (scip, SCIPgetVarExprVar (expr), callback, callbackdata);
   if (SCIPisExprValue (scip, expr))
      return cp (SCIPgetValueExprValue (expr));
   name = SCIPexprhdlrGetName (SCIPexprGetHdlr (expr));
   if (SCIPisExprSum (scip, expr) || SCIPisExprProduct (scip, expr))
   {
      SCIP_Bool sum = SCIPisExprSum (scip, expr);
      v = cp (sum ? SCIPgetConstantExprSum (expr) : SCIPgetCoefExprProduct (expr));
      for (i = 0; i < n; i++)
      {
         CI child = remainderRange (scip, SCIPexprGetChildren (expr)[i], d, callback, callbackdata, depth + 1, left);
         v = sum ? ca (v, cm (cp (SCIPgetCoefsExprSum (expr)[i]), child)) : cm (v, child);
      }
      return v;
   }
   if (n != 1)
      return whole ();
   v = remainderRange (scip, SCIPexprGetChildren (expr)[0], d, callback, callbackdata, depth + 1, left);
   if (SCIPisExprPower (scip, expr))
   {
      SCIP_Real p = SCIPgetExponentExprPow (expr);
      if (!isfinite (p) || (p == floor (p) && fabs (p) > 64))
         return whole ();
      return cw (v, p);
   }
   if (strcmp (name, "exp") == 0)
      return ce (v);
   if (strcmp (name, "log") == 0)
      return cl (v);
   return whole ();
}

static SCIP_DECL_NLHDLRINTEVAL (intevalComposite)
{
   SCIP_NLHDLRDATA* d = SCIPnlhdlrGetData (nlhdlr);
   SCIP_NLHDLREXPRDATA* x = nlhdlrexprdata;
   CI r = cp (SCIPgetConstantExprSum (expr));
   SCIP_INTERVAL baseline;
   int i, j;
   SCIP_Real started;
   SCIP_Bool improved = FALSE;
   if (d->work >= workLimit (d) || SCIPexprGetNUses (expr) > 1)
      return SCIP_OKAY;
   if (d->work + 4 * x->nchildren + 8 * x->ng > workLimit (d))
   {
      d->work = workLimit (d);
      return SCIP_OKAY;
   }
   started = ticks ();
   d->work += 4 * x->nchildren + 8 * x->ng;
   SCIPintervalSetEntire (SCIP_INTERVAL_INFINITY, &baseline);
   for (i = 0; i < x->nchildren && maintained (scip, SCIPexprGetChildren (expr)[i]); i++)
      ;
   if (i == x->nchildren)
   {
      SCIP_CALL (SCIPcallExprInteval (scip, expr, &baseline, intevalvar, intevalvardata));
   }
   for (j = 0; j < x->ng; j++)
      x->groups[j].baseline = cp (0);
   for (i = 0; i < x->nchildren; i++)
      if (x->membership[i] >= 0 && x->groups[x->membership[i]].tape)
      {
         GROUP* g = &x->groups[x->membership[i]];
         g->baseline = maintained (scip, SCIPexprGetChildren (expr)[i])
             ? ca (g->baseline, cm (cp (SCIPgetCoefsExprSum (expr)[i]),
                      native (SCIPgetExprBoundsNonlinear (scip, SCIPexprGetChildren (expr)[i]))))
             : whole ();
      }
   for (j = 0; j < x->ng; j++)
      if (x->groups[j].tape)
      {
         GROUP* g = &x->groups[j];
         g->current = range (scip, g, d, carrierbox (scip, &g->carrier, intevalvar, intevalvardata), x->misses < 3, g->baseline);
         if (finiteci (g->current))
            r = ca (r, g->current);
      }
   for (i = 0; i < x->nchildren; i++)
      if (x->membership[i] < 0 || !x->groups[x->membership[i]].tape
          || !finiteci (x->groups[x->membership[i]].current))
      {
         int left = 256;
         if (!maintained (scip, SCIPexprGetChildren (expr)[i]))
            goto ACTIVITYDONE;
         r = ca (r, cm (cp (SCIPgetCoefsExprSum (expr)[i]),
                        remainderRange (scip, SCIPexprGetChildren (expr)[i], d, intevalvar, intevalvardata, 0, &left)));
      }
   r = rowAllowance (scip, r);
   if (representableci (r))
   {
      SCIP_INTERVAL v = convert (r);
      /* Do not preempt a native bound with an equally strong or weaker one. */
      if ((v.inf > -SCIP_INTERVAL_INFINITY && SCIPisGT (scip, v.inf, baseline.inf))
          || (v.sup < SCIP_INTERVAL_INFINITY && SCIPisLT (scip, v.sup, baseline.sup)))
      {
         *interval = v;
         d->acted = improved = TRUE;
      }
   }
ACTIVITYDONE:
   x->misses = improved ? 0 : x->misses + 1;
   d->seconds += ticks () - started;
   return SCIP_OKAY;
}
static SCIP_DECL_NLHDLRREVERSEPROP (reverseComposite)
{
   SCIP_NLHDLRDATA* d = SCIPnlhdlrGetData (nlhdlr);
   SCIP_NLHDLREXPRDATA* x = nlhdlrexprdata;
   CI group = cp (SCIPgetConstantExprSum (expr));
   CI natural = group;
   CI* prefix;
   CI* suffix;
   int i, j;
   SCIP_Real started;
   SCIP_Bool improved = FALSE;
   if (d->work >= workLimit (d) || SCIPexprGetNUses (expr) > 1)
      return SCIP_OKAY;
   if (d->work + 16 * x->nchildren + 8 * x->ng > workLimit (d))
   {
      d->work = workLimit (d);
      return SCIP_OKAY;
   }
   started = ticks ();
   d->work += 16 * x->nchildren + 8 * x->ng;
   for (j = 0; j < x->ng; j++)
      x->groups[j].baseline = cp (0);
   for (i = 0; i < x->nchildren; i++)
      if (x->membership[i] >= 0 && x->groups[x->membership[i]].tape)
      {
         GROUP* g = &x->groups[x->membership[i]];
         g->baseline = maintained (scip, SCIPexprGetChildren (expr)[i])
             ? ca (g->baseline, cm (cp (SCIPgetCoefsExprSum (expr)[i]),
                      native (SCIPgetExprBoundsNonlinear (scip, SCIPexprGetChildren (expr)[i]))))
             : whole ();
      }
   for (j = 0; j < x->ng; j++)
      if (x->groups[j].tape)
      {
         GROUP* g = &x->groups[j];
         g->current = range (scip, g, d, carrierbox (scip, &g->carrier, NULL, NULL), x->misses < 3, g->baseline);
         if (finiteci (g->current))
            group = ca (group, g->current);
      }
   SCIP_CALL (SCIPallocBufferArray (scip, &prefix, x->nchildren + 1));
   SCIP_CALL (SCIPallocBufferArray (scip, &suffix, x->nchildren + 1));
   prefix[0] = cp (0);
   suffix[x->nchildren] = cp (0);
   for (i = 0; i < x->nchildren; i++)
   {
      CI v = cp (0);
      if (x->membership[i] >= 0 && x->groups[x->membership[i]].tape
          && finiteci (x->groups[x->membership[i]].current))
         natural = maintained (scip, SCIPexprGetChildren (expr)[i])
                       ? ca (natural, cm (cp (SCIPgetCoefsExprSum (expr)[i]),
                                          native (SCIPgetExprBoundsNonlinear (scip, SCIPexprGetChildren (expr)[i]))))
                       : whole ();
      if (x->membership[i] < 0 || !x->groups[x->membership[i]].tape
          || !finiteci (x->groups[x->membership[i]].current))
      {
         int left = 256;
         if (!maintained (scip, SCIPexprGetChildren (expr)[i]))
            goto REVERSEDONE;
         v = cm (cp (SCIPgetCoefsExprSum (expr)[i]),
                 remainderRange (scip, SCIPexprGetChildren (expr)[i], d, NULL, NULL, 0, &left));
      }
      prefix[i + 1] = ca (prefix[i], v);
      suffix[i] = v;
   }
   for (i = x->nchildren - 1; i >= 0; i--)
      suffix[i] = ca (suffix[i], suffix[i + 1]);
   for (i = 0; i < x->nchildren && !*infeasible; i++)
      if (x->membership[i] < 0 && SCIPisExprVar (scip, SCIPexprGetChildren (expr)[i]))
      {
         SCIP_Real a = SCIPgetCoefsExprSum (expr)[i];
         CI r, nativerange;
         int before = *nreductions;
         if (a == 0)
            continue;
         r = ca (group, ca (prefix[i], suffix[i + 1]));
         nativerange = cd (cs (native (bounds), ca (natural, ca (prefix[i], suffix[i + 1]))), cp (a));
         r = cd (cs (rowAllowance (scip, native (bounds)), r), cp (a));
         if (!SCIPisGT (scip, r.lo, nativerange.lo) && !SCIPisLT (scip, r.hi, nativerange.hi))
            continue;
         if (r.lo <= r.hi && representableci (r))
         {
            SCIP_CALL (SCIPtightenExprIntervalNonlinear (scip, SCIPexprGetChildren (expr)[i], convert (r),
                                                         infeasible, nreductions));
         }
         if (*nreductions > before || *infeasible)
            d->acted = improved = TRUE;
      }
REVERSEDONE:
   x->misses = improved ? 0 : x->misses + 1;
   SCIPfreeBufferArray (scip, &suffix);
   SCIPfreeBufferArray (scip, &prefix);
   d->seconds += ticks () - started;
   return SCIP_OKAY;
}
/* Required by the plugin interface, but never scheduled: this handler declares
 * activity participation only and leaves all enforcement to native handlers. */
static SCIP_DECL_NLHDLREVALAUX (evalauxComposite)
{
   *auxvalue = SCIP_INVALID;
   return SCIP_OKAY;
}
static SCIP_DECL_NLHDLREXIT (exitComposite)
{
   SCIP_NLHDLRDATA* d = SCIPnlhdlrGetData (nlhdlr);
   SCIP_Bool enabled;
   SCIP_CALL (SCIPgetBoolParam (scip, "nlhdlr/composite/enabled", &enabled));
   if (!enabled || SCIPgetSubscipDepth (scip) > 0)
      return SCIP_OKAY;

   SCIPinfoMessage (scip, NULL, "[feature] name=composite applicable=%d acted=%d seconds=%.9f\n", d->applicable,
                    d->acted, d->seconds);
   return SCIP_OKAY;
}
static SCIP_DECL_NLHDLRINIT (initComposite)
{
   SCIP_NLHDLRDATA* d = SCIPnlhdlrGetData (nlhdlr);
   SCIP_Bool enabled;
   SCIP_CALL (SCIPgetBoolParam (scip, "nlhdlr/composite/enabled", &enabled));
   if (enabled)
      memset (d, 0, sizeof (*d));
   return SCIP_OKAY;
}
static SCIP_DECL_NLHDLRFREEHDLRDATA (freeComposite)
{

   SCIPfreeBlockMemory (scip, nlhdlrdata);
   return SCIP_OKAY;
}
static SCIP_DECL_NLHDLRCOPYHDLR (copyComposite)
{
   return SCIPincludeNlhdlrComposite (targetscip);
}
SCIP_RETCODE
SCIPincludeNlhdlrComposite (SCIP* scip)
{
   SCIP_NLHDLR* h;
   SCIP_NLHDLRDATA* d;
   SCIP_CALL (SCIPallocBlockMemory (scip, &d));
   memset (d, 0, sizeof (*d));
   SCIP_CALL (SCIPincludeNlhdlrNonlinear (scip, &h, NAME, "certified whole scalar ranges", 5, 5, detectComposite,
                                          evalauxComposite, d));
   SCIPnlhdlrSetCopyHdlr (h, copyComposite);
   SCIPnlhdlrSetFreeHdlrData (h, freeComposite);
   SCIPnlhdlrSetFreeExprData (h, freeCompositeExpr);
   SCIPnlhdlrSetInitExit (h, initComposite, exitComposite);
   SCIPnlhdlrSetProp (h, intevalComposite, reverseComposite);
   /* The framework's enabled switch skips the callbacks entirely when off. */
   SCIPparamSetDefaultBool (SCIPgetParam (scip, "nlhdlr/composite/enabled"), FALSE);
   SCIP_CALL (SCIPsetBoolParam (scip, "nlhdlr/composite/enabled", FALSE));
   return SCIP_OKAY;
}
