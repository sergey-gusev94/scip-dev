/* Internal set-row extension of sepa_rlt.  No product variables are created.
 * Source inspection is only an admission fence; cuts use current constraints.
 * SPDX-License-Identifier: Apache-2.0
 */
#ifndef SCIP_SEPA_RLT_ONEHOT_H
#define SCIP_SEPA_RLT_ONEHOT_H
#include "scip/cons_and.h"
#include "scip/cons_linear.h"
#include "scip/cons_setppc.h"
#include "scip/cons_varbound.h"
#include "scip/expr_sum.h"
#include "scip/expr_product.h"
#include "scip/expr_var.h"
#include "scip/expr_value.h"
#include "scip/pub_implics.h"
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <time.h>

#define OH_PAIRS 32768
#define OH_CANDIDATES 32768
#define OH_VISITS 1000000
#define OH_WORK 2000000
#define OH_NNZ 65536
#define OH_ROWS 2048

typedef struct { SCIP_VAR** vars; int n; SCIP_Bool eq; } OH_GROUP;
typedef struct { SCIP_VAR* a; SCIP_VAR* b; SCIP_VAR* y; } OH_PRODUCT;
typedef struct { int group; SCIP_VAR* mult; unsigned int used; } OH_CANDIDATE;
typedef struct
{
   SCIP_Bool enabled;
   SCIP_Bool admitted;
   int rounds;
   int rows;
   int nnz;
   int work;
   SCIP_Bool acted;
   double seconds;
} OH_STATE;
typedef struct { SCIP_VAR* vars[2]; SCIP_Real vals[2]; SCIP_Real constant; int n; } OH_EXPR;

static SCIP_Bool ohBinary(SCIP_VAR* var)
{
   return SCIPvarIsBinary(var) && SCIPvarGetImplType(var) != SCIP_IMPLINTTYPE_WEAK
      && SCIPvarGetLbGlobal(var) >= 0.0 && SCIPvarGetUbGlobal(var) <= 1.0;
}
static int ohVarCmp(const void* aa, const void* bb)
{
   int a = SCIPvarGetIndex(*(SCIP_VAR* const*)aa), b = SCIPvarGetIndex(*(SCIP_VAR* const*)bb);
   return (a > b) - (a < b);
}
static int ohProductCmp(const void* aa, const void* bb)
{
   const OH_PRODUCT* a = (const OH_PRODUCT*)aa;
   const OH_PRODUCT* b = (const OH_PRODUCT*)bb;
   int ai = SCIPvarGetIndex(a->a), bi = SCIPvarGetIndex(b->a);
   if( ai != bi ) return (ai > bi) - (ai < bi);
   ai = SCIPvarGetIndex(a->b); bi = SCIPvarGetIndex(b->b);
   return (ai > bi) - (ai < bi);
}
static int ohCandidateCmp(const void* aa, const void* bb)
{
   const OH_CANDIDATE* a = (const OH_CANDIDATE*)aa;
   const OH_CANDIDATE* b = (const OH_CANDIDATE*)bb;
   if( a->group != b->group ) return (a->group > b->group) - (a->group < b->group);
   return ohVarCmp(&a->mult, &b->mult);
}
static SCIP_Bool ohContains(const OH_GROUP* g, SCIP_VAR* v)
{
   return bsearch(&v, g->vars, (size_t)g->n, sizeof(v), ohVarCmp) != NULL;
}
static SCIP_Bool ohGlobal(SCIP_CONS* cons)
{
   return SCIPconsIsActive(cons) && !SCIPconsIsLocal(cons) && SCIPconsIsChecked(cons)
      && SCIPconsIsEnforced(cons);
}

/* Exact stored common coefficient and side; no near-one normalization. */
static SCIP_RETCODE ohGroups(SCIP* scip, OH_GROUP** groups, int* ngroups, int* work, SCIP_Bool live)
{
   SCIP_CONS** conss = SCIPgetConss(scip);
   int nc = SCIPgetNConss(scip);
   int c;
   *groups = NULL; *ngroups = 0;
   SCIP_CALL( SCIPallocBufferArray(scip, groups, MIN(nc, OH_CANDIDATES) + 1) );
   for( c = 0; c < nc; ++c )
   {
      SCIP_CONS* cons = conss[c];
      SCIP_VAR** vars = NULL;
      SCIP_Real* vals = NULL;
      SCIP_Real common = 1.0;
      SCIP_Bool eq = FALSE;
      const char* name;
      int n = 0;
      int i;
      if( ++*work > OH_WORK ) break;
      if( !ohGlobal(cons) ) continue;
      name = SCIPconshdlrGetName(SCIPconsGetHdlr(cons));
      if( strcmp(name, "setppc") == 0 )
      {
         if( SCIPgetTypeSetppc(scip, cons) == SCIP_SETPPCTYPE_COVERING ) continue;
         n = SCIPgetNVarsSetppc(scip, cons); vars = SCIPgetVarsSetppc(scip, cons);
         eq = SCIPgetTypeSetppc(scip, cons) == SCIP_SETPPCTYPE_PARTITIONING;
      }
      else if( strcmp(name, "linear") == 0 )
      {
         SCIP_Real lhs = SCIPgetLhsLinear(scip, cons), rhs = SCIPgetRhsLinear(scip, cons);
         n = SCIPgetNVarsLinear(scip, cons); vars = SCIPgetVarsLinear(scip, cons);
         vals = SCIPgetValsLinear(scip, cons);
         if( n < 2 || n > 512 ) continue;
         common = vals[0];
         if( common == 0.0 ) continue;
         eq = lhs == common && rhs == common;
         if( !eq && !((common > 0.0 && rhs == common && lhs <= -SCIPinfinity(scip))
            || (common < 0.0 && lhs == common && rhs >= SCIPinfinity(scip))) ) continue;
      }
      if( n < 2 || n > 512 ) continue;
      if( fabs(common) * (1.0 - n * 2.0 * SCIPfeastol(scip)) <= SCIPfeastol(scip)
         * MAX(1.0, n * fabs(common) * (1.0 + 2.0 * SCIPfeastol(scip))) ) continue;
      *work += n;
      if( *work > OH_WORK || *ngroups == OH_CANDIDATES ) break;
      for( i = 0; i < n; ++i )
         if( !ohBinary(vars[i]) || (live && !SCIPvarIsActive(vars[i])) || (vals != NULL && vals[i] != common) ) break;
      if( i != n ) continue;
      SCIP_CALL( SCIPduplicateBufferArray(scip, &(*groups)[*ngroups].vars, vars, n) );
      qsort((*groups)[*ngroups].vars, (size_t)n, sizeof(*vars), ohVarCmp);
      for( i = 1; i < n; ++i )
         if( (*groups)[*ngroups].vars[i-1] == (*groups)[*ngroups].vars[i] ) break;
      if( i != n )
      {
         SCIPfreeBufferArray(scip, &(*groups)[*ngroups].vars); continue;
      }
      (*groups)[*ngroups].n = n; (*groups)[*ngroups].eq = eq; ++*ngroups;
   }
   return SCIP_OKAY;
}
static void ohFreeGroups(SCIP* scip, OH_GROUP** groups, int n)
{
   while( n > 0 ) { --n; SCIPfreeBufferArray(scip, &(*groups)[n].vars); }
   SCIPfreeBufferArray(scip, groups);
}

/* Find literal source products, without expanding any missing pair or sum. */
static void ohSourcePairs(SCIP* scip, SCIP_EXPR* expr, OH_PRODUCT* pairs, int* np, int* work, int depth)
{
   int i;
   if( ++*work > OH_WORK || *np > OH_PAIRS || depth > 64 ) { *work = OH_WORK + 1; return; }
   if( SCIPisExprProduct(scip, expr) && SCIPexprGetNChildren(expr) == 2 )
   {
      SCIP_EXPR** children = SCIPexprGetChildren(expr);
      if( SCIPisExprVar(scip, children[0]) && SCIPisExprVar(scip, children[1]) )
      {
         SCIP_VAR* a = SCIPgetVarExprVar(children[0]); SCIP_VAR* b = SCIPgetVarExprVar(children[1]);
         if( a != b && ohBinary(a) && ohBinary(b) )
         {
            OH_PRODUCT p = { a, b, NULL };
            if( SCIPvarGetIndex(a) > SCIPvarGetIndex(b) ) { p.a = b; p.b = a; }
            pairs[(*np)++] = p;
            return;
         }
      }
   }
   for( i = 0; i < SCIPexprGetNChildren(expr); ++i )
      ohSourcePairs(scip, SCIPexprGetChildren(expr)[i], pairs, np, work, depth + 1);
}

/* A conservative pure Potts zero test: disjoint partitions, equal sizes >=2,
 * no other constraints except an objective carrier, nonnegative equal-label
 * penalties only. More general zero-transport discovery is not needed here. */
static SCIP_Bool ohPottsExpr(SCIP* scip, SCIP_EXPR* expr, SCIP_Real scale,
   OH_GROUP* groups, int ng, SCIP_VAR* carrier, SCIP_Real* carriercoef, int* work, int depth)
{
   int i;
   if( ++*work > OH_WORK || depth > 64 ) return FALSE;
   if( SCIPisExprSum(scip, expr) )
   {
      if( SCIPgetConstantExprSum(expr) != 0.0 ) return FALSE;
      for( i = 0; i < SCIPexprGetNChildren(expr); ++i )
         if( !ohPottsExpr(scip, SCIPexprGetChildren(expr)[i], scale * SCIPgetCoefsExprSum(expr)[i],
            groups, ng, carrier, carriercoef, work, depth + 1) ) return FALSE;
      return TRUE;
   }
   if( SCIPisExprValue(scip, expr) ) return SCIPgetValueExprValue(expr) == 0.0;
   if( SCIPisExprVar(scip, expr) && SCIPgetVarExprVar(expr) == carrier )
   { *carriercoef += scale; return TRUE; }
   if( SCIPisExprProduct(scip, expr) && SCIPexprGetNChildren(expr) == 2 && scale * SCIPgetCoefExprProduct(expr) >= 0.0 )
   {
      SCIP_EXPR** ch = SCIPexprGetChildren(expr);
      int ga = -1, gb = -1, la = -1, lb = -1, j;
      if( !SCIPisExprVar(scip, ch[0]) || !SCIPisExprVar(scip, ch[1]) ) return FALSE;
      for( i = 0; i < ng; ++i ) for( j = 0; j < groups[i].n; ++j )
      {
         if( ++*work > OH_WORK ) return FALSE;
         if( groups[i].vars[j] == SCIPgetVarExprVar(ch[0]) ) { ga = i; la = j; }
         if( groups[i].vars[j] == SCIPgetVarExprVar(ch[1]) ) { gb = i; lb = j; }
      }
      return ga >= 0 && gb >= 0 && (ga == gb || la == lb);
   }
   return FALSE;
}
static SCIP_Bool ohPotts(SCIP* scip, OH_GROUP* groups, int ng, int* work)
{
   SCIP_CONS** conss = SCIPgetConss(scip);
   SCIP_VAR** vars = SCIPgetVars(scip);
   SCIP_VAR* carrier = NULL;
   SCIP_CONS* objective = NULL;
   SCIP_Real cc = 0.0;
   int i, j, k, members = 0;
   if( ng == 0 || groups[0].n < 2 || SCIPgetNConss(scip) != ng + 1
      || SCIPgetObjsense(scip) != SCIP_OBJSENSE_MINIMIZE || SCIPgetTransObjoffset(scip) != 0.0 ) return FALSE;
   for( i = 0; i < ng; ++i )
   {
      if( !groups[i].eq || groups[i].n != groups[0].n ) return FALSE;
      members += groups[i].n;
      for( j = 0; j < groups[i].n; ++j ) for( k = 0; k < i; ++k )
      {
         if( ++*work > OH_WORK || ohContains(&groups[k], groups[i].vars[j]) ) return FALSE;
      }
   }
   if( SCIPgetNVars(scip) != members + 1 ) return FALSE;
   for( i = 0; i < SCIPgetNVars(scip); ++i ) if( SCIPvarGetObj(vars[i]) != 0.0 )
   {
      if( carrier != NULL || SCIPvarGetObj(vars[i]) <= 0.0 ) return FALSE;
      carrier = vars[i];
   }
   if( carrier == NULL || SCIPvarGetLbGlobal(carrier) > 0.0 || SCIPvarGetUbGlobal(carrier) < 0.0 ) return FALSE;
   for( i = 0; i < SCIPgetNConss(scip); ++i )
      if( strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(conss[i])), "nonlinear") == 0 )
      { if( objective != NULL ) return FALSE; objective = conss[i]; }
   if( objective == NULL || SCIPgetRhsNonlinear(objective) != 0.0 ) return FALSE;
   return ohPottsExpr(scip, SCIPgetExprNonlinear(objective), 1.0, groups, ng, carrier, &cc, work, 0) && cc < 0.0;
}

static SCIP_RETCODE ohInit(SCIP* scip, OH_STATE* state)
{
   OH_GROUP* groups;
   OH_PRODUCT* pairs;
   SCIP_CONS** conss;
   int ng, np = 0, work = 0, i, g, unique = 0;
   clock_t start = clock();
   if( !state->enabled || SCIPgetSubscipDepth(scip) > 0 ) return SCIP_OKAY;
   state->admitted = FALSE;
   SCIP_CALL( ohGroups(scip, &groups, &ng, &work, FALSE) );
   SCIP_CALL( SCIPallocBufferArray(scip, &pairs, OH_PAIRS + 1) );
   conss = SCIPgetConss(scip);
   for( i = 0; i < SCIPgetNConss(scip) && work <= OH_WORK && np <= OH_PAIRS; ++i )
   {
      ++work;
      if( strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(conss[i])), "nonlinear") == 0 )
         ohSourcePairs(scip, SCIPgetExprNonlinear(conss[i]), pairs, &np, &work, 0);
      else if( strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(conss[i])), "and") == 0 && SCIPgetNVarsAnd(scip, conss[i]) == 2 )
      {
         SCIP_VAR** vs = SCIPgetVarsAnd(scip, conss[i]);
         if( ohBinary(vs[0]) && ohBinary(vs[1]) && vs[0] != vs[1] )
         { pairs[np].a = vs[0]; pairs[np].b = vs[1]; pairs[np++].y = NULL; }
      }
   }
   if( work <= OH_WORK && np <= OH_PAIRS && !ohPotts(scip, groups, ng, &work) )
   {
      qsort(pairs, (size_t)np, sizeof(*pairs), ohProductCmp);
      for( i = 0; i < np; ++i )
         if( i == 0 || ohProductCmp(&pairs[i-1], &pairs[i]) != 0 ) pairs[unique++] = pairs[i];
      for( i = 0; i < unique && !state->admitted; ++i ) for( g = 0; g < ng; ++g )
      {
         if( ++work > OH_WORK ) break;
         if( ohContains(&groups[g], pairs[i].a) != ohContains(&groups[g], pairs[i].b) )
         { state->admitted = TRUE; break; }
      }
   }
   if( work > OH_WORK ) state->admitted = FALSE;
   SCIPfreeBufferArray(scip, &pairs); ohFreeGroups(scip, &groups, ng);
   state->seconds += (double)(clock() - start) / CLOCKS_PER_SEC;
   return SCIP_OKAY;
}

/* Only current, globally enforced products are indexed. A deleted AND and a
 * surviving merged resultant alone never enter this map. */
static SCIP_RETCODE ohProducts(SCIP* scip, OH_PRODUCT** products, int* np, int* work)
{
   SCIP_CONS** conss = SCIPgetConss(scip);
   int c;
   *np = 0;
   SCIP_CALL( SCIPallocBufferArray(scip, products, OH_PAIRS + 1) );
   for( c = 0; c < SCIPgetNConss(scip); ++c )
   {
      SCIP_CONS* cons = conss[c];
      SCIP_VAR** vars;
      SCIP_VAR* y;
      OH_PRODUCT p;
      if( ++*work > OH_WORK ) break;
      if( !ohGlobal(cons) || strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)), "and") != 0
         || SCIPgetNVarsAnd(scip, cons) != 2 ) continue;
      vars = SCIPgetVarsAnd(scip, cons); y = SCIPgetResultantAnd(scip, cons);
      if( !ohBinary(vars[0]) || !ohBinary(vars[1]) || !SCIPvarIsActive(vars[0]) || !SCIPvarIsActive(vars[1])
         || vars[0] == vars[1] || !SCIPvarIsActive(y) || SCIPvarGetLbGlobal(y) < 0.0
         || SCIPvarGetUbGlobal(y) > 1.0 ) continue;
      if( *np == OH_PAIRS ) { *work = OH_WORK + 1; break; }
      p.a = vars[0]; p.b = vars[1]; p.y = y;
      if( SCIPvarGetIndex(p.a) > SCIPvarGetIndex(p.b) ) { p.a = vars[1]; p.b = vars[0]; }
      (*products)[(*np)++] = p;
   }
   qsort(*products, (size_t)*np, sizeof(**products), ohProductCmp);
   return SCIP_OKAY;
}
static SCIP_Bool ohProduct(SCIP_VAR* a, SCIP_VAR* b, OH_PRODUCT* products, int np, OH_EXPR* expr)
{
   OH_PRODUCT key;
   OH_PRODUCT* hit;
   expr->n = 0; expr->constant = 0.0;
   if( a == b ) { expr->vars[0] = a; expr->vals[0] = 1.0; expr->n = 1; return TRUE; }
   if( SCIPvarsHaveCommonClique(a, TRUE, b, TRUE, FALSE) ) return TRUE;
   if( SCIPvarsHaveCommonClique(a, TRUE, b, FALSE, FALSE) )
   { expr->vars[0] = a; expr->vals[0] = 1.0; expr->n = 1; return TRUE; }
   if( SCIPvarsHaveCommonClique(a, FALSE, b, TRUE, FALSE) )
   { expr->vars[0] = b; expr->vals[0] = 1.0; expr->n = 1; return TRUE; }
   if( SCIPvarsHaveCommonClique(a, FALSE, b, FALSE, FALSE) )
   { expr->vars[0] = a; expr->vars[1] = b; expr->vals[0] = expr->vals[1] = 1.0;
     expr->constant = -1.0; expr->n = 2; return TRUE; }
   key.a = a; key.b = b; key.y = NULL;
   if( SCIPvarGetIndex(a) > SCIPvarGetIndex(b) ) { key.a = b; key.b = a; }
   hit = bsearch(&key, products, (size_t)np, sizeof(*products), ohProductCmp);
   if( hit == NULL ) return FALSE;
   expr->vars[0] = hit->y; expr->vals[0] = 1.0; expr->n = 1;
   return TRUE;
}

/* Assemble a canonical side using current global premises, with an outward
 * allowance for accepted binary coordinates and checked AND sides/bounds. */
static SCIP_RETCODE ohRow(SCIP* scip, SCIP_SEPA* sepa, const OH_GROUP* g, SCIP_VAR* j,
   OH_PRODUCT* products, int np, SCIP_Bool lower, SCIP_ROW** row)
{
   OH_EXPR expressions[512];
   SCIP_Bool known[512];
   SCIP_Bool zero[512];
   SCIP_Bool complete = TRUE;
   SCIP_Real eta = 2.0 * SCIPfeastol(scip) / (1.0 - SCIPfeastol(scip));
   SCIP_Real error = 6.0 * eta;
   SCIP_Real margin, constant = 0.0;
   int k, nknown = 0, nh = 0;
   *row = NULL;
   if( eta * (g->n + 1) >= 0.25 || ohContains(g, j) ) return SCIP_OKAY;
   for( k = 0; k < g->n; ++k )
   {
      known[k] = ohProduct(g->vars[k], j, products, np, &expressions[k]);
      zero[k] = known[k] && expressions[k].n == 0 && expressions[k].constant == 0.0;
      if( known[k] ) { ++nh; if( !zero[k] ) ++nknown; }
      else complete = FALSE;
   }
   if( nknown == 0 || nh <= 1 ) return SCIP_OKAY;
   margin = eta + nknown * error;
   if( lower && !(g->eq && complete) ) margin += nh * eta;
   SCIP_CALL( SCIPcreateEmptyRowSepa(scip, row, sepa, "onehot_rlt", -SCIPinfinity(scip),
      (lower && !(g->eq && complete) ? 1.0 : 0.0) + margin, FALSE, FALSE, TRUE) );
   SCIP_CALL( SCIPcacheRowExtensions(scip, *row) );
   SCIP_CALL( SCIPaddVarToRow(scip, *row, j, lower ? 1.0 : -1.0) );
   for( k = 0; k < g->n; ++k ) if( known[k] )
   {
      int t;
      for( t = 0; t < expressions[k].n; ++t )
      {
         SCIP_CALL( SCIPaddVarToRow(scip, *row, expressions[k].vars[t], (lower ? -1.0 : 1.0) * expressions[k].vals[t]) );
      }
      constant += (lower ? -1.0 : 1.0) * expressions[k].constant;
      if( lower && !(g->eq && complete) )
      { SCIP_CALL( SCIPaddVarToRow(scip, *row, g->vars[k], 1.0) ); }
   }
   SCIP_CALL( SCIPflushRowExtensions(scip, *row) );
   SCIP_CALL( SCIPchgRowRhs(scip, *row, nextafter(SCIProwGetRhs(*row) - constant, INFINITY)) );
   return SCIP_OKAY;
}

static SCIP_RETCODE ohSeparate(SCIP* scip, SCIP_SEPA* sepa, OH_STATE* state, SCIP_RESULT* result)
{
   OH_GROUP* groups;
   OH_PRODUCT* products;
   OH_CANDIDATE* candidates;
   SCIP_HASHMAP* memberships;
   int* head;
   int* next;
   int* groupids;
   SCIP_Real* scores;
   int* order;
   int ng, np, nc = 0, work = 0, visits = 0, incidences = 0, g, p, t, i, ncols;
   int admitted = 0;
   clock_t start = clock();
   if( !state->enabled || !state->admitted || state->rounds >= 16 || state->rows >= OH_ROWS
      || SCIPgetDepth(scip) != 0 || SCIPgetSubscipDepth(scip) != 0 || SCIPinProbing(scip)
      || SCIPgetLPSolstat(scip) != SCIP_LPSOLSTAT_OPTIMAL ) return SCIP_OKAY;
   ++state->rounds;
   SCIP_CALL( ohGroups(scip, &groups, &ng, &work, TRUE) );
   SCIP_CALL( ohProducts(scip, &products, &np, &work) );
   SCIP_CALL( SCIPallocBufferArray(scip, &candidates, OH_CANDIDATES + 1) );
   SCIP_CALL( SCIPhashmapCreate(&memberships, SCIPblkmem(scip), MAX(1, SCIPgetNVars(scip))) );
   ncols = SCIPgetNTotalVars(scip);
   SCIP_CALL( SCIPallocBufferArray(scip, &head, MAX(1, ncols)) );
   for( i = 0; i < ncols; ++i ) head[i] = -1;
   for( g = 0; g < ng; ++g ) incidences += groups[g].n;
   SCIP_CALL( SCIPallocBufferArray(scip, &next, MAX(1, incidences)) );
   SCIP_CALL( SCIPallocBufferArray(scip, &groupids, MAX(1, incidences)) );
   t = 0;
   for( g = 0; g < ng; ++g ) for( i = 0; i < groups[g].n; ++i )
   {
      int id = SCIPvarGetIndex(groups[g].vars[i]);
      next[t] = head[id]; groupids[t] = g; head[id] = t++;
   }
   for( p = 0; p < np && work <= OH_WORK; ++p ) for( i = 0; i < 2; ++i )
   {
      SCIP_VAR* a = i ? products[p].b : products[p].a;
      SCIP_VAR* b = i ? products[p].a : products[p].b;
      for( t = head[SCIPvarGetIndex(a)]; t >= 0; t = next[t] )
      {
         g = groupids[t];
         if( ++work > OH_WORK ) break;
         if( ohContains(&groups[g], b) ) continue;
         {
            uintptr_t key = ((uintptr_t)(g + 1) << 32) | (unsigned int)(SCIPvarGetIndex(b) + 1);
            if( SCIPhashmapExists(memberships, (void*)key) ) continue;
            if( nc == OH_CANDIDATES ) { work = OH_WORK + 1; break; }
            SCIP_CALL( SCIPhashmapInsertInt(memberships, (void*)key, nc) );
            candidates[nc].group = g; candidates[nc].mult = b; candidates[nc++].used = 0;
         }
      }
   }
   qsort(candidates, (size_t)nc, sizeof(*candidates), ohCandidateCmp);
   t = 0;
   for( i = 0; i < nc; ++i ) if( i == 0 || ohCandidateCmp(&candidates[i-1], &candidates[i]) != 0 ) candidates[t++] = candidates[i];
   nc = t;
   SCIP_CALL( SCIPallocBufferArray(scip, &scores, MAX(1, 2 * nc)) );
   SCIP_CALL( SCIPallocBufferArray(scip, &order, MAX(1, 2 * nc)) );
   for( i = 0; i < 2 * nc; ++i )
   {
      SCIP_ROW* row = NULL;
      scores[i] = 0.0; order[i] = i;
      visits += groups[candidates[i/2].group].n;
      work += 4 * groups[candidates[i/2].group].n;
      if( work > OH_WORK || visits > OH_VISITS ) break;
      SCIP_CALL( ohRow(scip, sepa, &groups[candidates[i/2].group], candidates[i/2].mult, products, np, i % 2, &row) );
      if( row != NULL )
      {
         if( SCIPisCutEfficacious(scip, NULL, row) ) scores[i] = SCIPgetCutEfficacy(scip, NULL, row);
         SCIP_CALL( SCIPreleaseRow(scip, &row) );
      }
   }
   if( work <= OH_WORK && visits <= OH_VISITS && state->work + work <= 16000000 )
   {
      SCIPsortDownRealInt(scores, order, 2 * nc);
      for( i = 0; i < 2 * nc && scores[i] > 0.0 && admitted < 128 && state->rows < OH_ROWS; ++i )
      {
         SCIP_ROW* row = NULL;
         SCIP_Bool cutoff = FALSE;
         int id = order[i], before;
         SCIP_CALL( ohRow(scip, sepa, &groups[candidates[id/2].group], candidates[id/2].mult, products, np, id % 2, &row) );
         if( row == NULL ) continue;
         if( state->nnz + SCIProwGetNNonz(row) <= OH_NNZ && SCIPisCutEfficacious(scip, NULL, row) )
         {
            before = SCIPgetNCuts(scip);
            SCIP_CALL( SCIPaddRow(scip, row, TRUE, &cutoff) );
            if( SCIPgetNCuts(scip) > before || cutoff )
            { ++admitted; ++state->rows; state->nnz += SCIProwGetNNonz(row); state->acted = TRUE; }
            if( cutoff ) *result = SCIP_CUTOFF;
         }
         SCIP_CALL( SCIPreleaseRow(scip, &row) );
         if( *result == SCIP_CUTOFF ) break;
      }
   }
   state->work += work;
   if( admitted > 0 && *result != SCIP_CUTOFF ) *result = SCIP_SEPARATED;
   SCIPfreeBufferArray(scip, &order); SCIPfreeBufferArray(scip, &scores);
   SCIPfreeBufferArray(scip, &groupids); SCIPfreeBufferArray(scip, &next); SCIPfreeBufferArray(scip, &head);
   SCIPhashmapFree(&memberships);
   SCIPfreeBufferArray(scip, &candidates); SCIPfreeBufferArray(scip, &products); ohFreeGroups(scip, &groups, ng);
   state->seconds += (double)(clock() - start) / CLOCKS_PER_SEC;
   return SCIP_OKAY;
}
#endif
