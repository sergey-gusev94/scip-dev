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
#include <float.h>

#define OH_PAIRS 32768
#define OH_CANDIDATES 32768
#define OH_VISITS 1000000
#define OH_WORK 2000000
#define OH_NNZ 65536
#define OH_ROWS 2048

typedef struct { SCIP_VAR** vars; int n; SCIP_Bool eq; } OH_GROUP;
typedef struct { SCIP_VAR* a; SCIP_VAR* b; SCIP_VAR* y; } OH_PRODUCT;
typedef struct
{
   OH_GROUP* groups;
   int* head;
   int* next;
   int* groupids;
   int* work;
} OH_SETS;
typedef struct { int group; SCIP_VAR* mult; } OH_CANDIDATE;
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
typedef struct { int ga; int gb; int la; int lb; SCIP_Real cost; } OH_COST;
typedef struct { SCIP_VAR* vars[2]; SCIP_Real vals[2]; SCIP_Real constant; int n; } OH_EXPR;

static SCIP_Bool ohBinary(SCIP_VAR* var)
{
   /* Explicit integrality is checked by cons_integral. Continuous strongly
    * implied resultants are allowed as products, not as choice coordinates. */
   return SCIPvarGetType(var) != SCIP_VARTYPE_CONTINUOUS && SCIPvarIsBinary(var)
      && SCIPvarGetImplType(var) != SCIP_IMPLINTTYPE_WEAK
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
      && SCIPconsIsEnforced(cons) && !SCIPconsIsModifiable(cons);
}

/* Exact stored common coefficient and side; no near-one normalization. */
static SCIP_RETCODE ohGroups(SCIP* scip, OH_GROUP** groups, int* ngroups, int* work, SCIP_Bool live)
{
   SCIP_CONS** conss = SCIPgetConss(scip);
   int nc = SCIPgetNConss(scip);
   int c;
   SCIP_Real tau=SCIPfeastol(scip), eta=2.0*tau/(1.0-tau);
   *groups = NULL; *ngroups = 0;
   SCIP_CALL( SCIPallocBufferArray(scip, groups, OH_CANDIDATES + 1) );
   for( c = 0; c < nc; ++c )
   {
      SCIP_CONS* cons = conss[c];
      SCIP_VAR** vars = NULL;
      SCIP_Real* vals = NULL;
      SCIP_Real common = 1.0;
      SCIP_Real sidescale = 1.0;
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
         if( !isfinite(common) || common == 0.0 || SCIPisInfinity(scip,fabs(common)) ) continue;
         /* Infinite equal sides are not an equality under SCIP's checks. */
         eq = !SCIPisInfinity(scip,fabs(lhs)) && !SCIPisInfinity(scip,fabs(rhs))
            && lhs == common && rhs == common;
         if( !eq && !((common > 0.0 && rhs == common)
            || (common < 0.0 && lhs == common)) ) continue;
         if( !SCIPisInfinity(scip,fabs(lhs)) ) sidescale=MAX(sidescale,fabs(lhs));
         if( !SCIPisInfinity(scip,fabs(rhs)) ) sidescale=MAX(sidescale,fabs(rhs));
      }
      if( n < 2 || n > 512 ) continue;
      /* Do not infer a finite count from infinity-scale activity or from a
       * comparison whose acceptance allowance can hide a wrong rounded count. */
      {
         SCIP_Real activity=n*fabs(common)*(1.0+eta)*(1.0+8.0*DBL_EPSILON);
         SCIP_Real allowance=(tau+16.0*DBL_EPSILON*(n+1))*MAX(sidescale,activity);
         if( !isfinite(common) || !isfinite(activity) || activity>=SCIPinfinity(scip)
            || fabs(common)*(1.0-n*eta)<=allowance ) continue;
      }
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
   if( live )
   {
      SCIP_CLIQUE** cliques = SCIPgetCliques(scip);
      int q;
      for( q = 0; q < SCIPgetNCliques(scip) && *work <= OH_WORK; ++q )
      {
         SCIP_VAR** vars = SCIPcliqueGetVars(cliques[q]);
         SCIP_Bool* values = SCIPcliqueGetValues(cliques[q]);
         int n = SCIPcliqueGetNVars(cliques[q]), i;
         ++*work;
         if( n < 2 || n > 512 ) continue;
         *work += n;
         if( *ngroups == OH_CANDIDATES || *work > OH_WORK ) { *work = OH_WORK + 1; break; }
         for( i = 0; i < n; ++i ) if( !values[i] || !ohBinary(vars[i]) || !SCIPvarIsActive(vars[i]) ) break;
         if( i != n ) continue;
         SCIP_CALL( SCIPduplicateBufferArray(scip, &(*groups)[*ngroups].vars, vars, n) );
         qsort((*groups)[*ngroups].vars, (size_t)n, sizeof(*vars), ohVarCmp);
         (*groups)[*ngroups].n = n; (*groups)[*ngroups].eq = SCIPcliqueIsEquation(cliques[q]);
         ++*ngroups;
      }
   }
   /* Deduplicate equal supports; a current partition dominates a packing. */
   {
      int i = 0;
      while( i < *ngroups && *work <= OH_WORK )
      {
         int j, k;
         for( j = 0; j < i; ++j )
         {
            ++*work;
            if( (*groups)[j].n != (*groups)[i].n ) continue;
            for( k = 0; k < (*groups)[i].n; ++k )
            {
               if( ++*work > OH_WORK || (*groups)[j].vars[k] != (*groups)[i].vars[k] ) break;
            }
            if( k == (*groups)[i].n ) break;
         }
         if( j < i )
         {
            (*groups)[j].eq = (*groups)[j].eq || (*groups)[i].eq;
            /* Buffer allocations must be released in reverse order. Keep the
             * duplicate allocation (n=0) until the normal reverse cleanup. */
            (*groups)[i].n = 0;
         }
         ++i;
      }
   }
   return SCIP_OKAY;
}
static void ohFreeGroups(SCIP* scip, OH_GROUP** groups, int n)
{
   while( n > 0 ) { --n; SCIPfreeBufferArray(scip, &(*groups)[n].vars); }
   SCIPfreeBufferArray(scip, groups);
}

/* NL readers can leave a scalar-times-variable wrapper inside a product.
 * Strip only scalar wrappers, never distribute a sum or invent a product. The
 * coefficient's sign suffices for the zero-support certificate. */
static SCIP_VAR* ohScaledVar(SCIP* scip, SCIP_EXPR* expr, SCIP_Real* sign, int* work, int depth)
{
   SCIP_Real coefficient;
   SCIP_EXPR* child = NULL;
   int i;
   if( ++*work > OH_WORK || depth > 64 ) { *work=OH_WORK+1; return NULL; }
   if( SCIPisExprVar(scip,expr) ) return SCIPgetVarExprVar(expr);
   if( SCIPisExprSum(scip,expr) && SCIPexprGetNChildren(expr) == 1 && SCIPgetConstantExprSum(expr) == 0.0 )
   {
      coefficient = SCIPgetCoefsExprSum(expr)[0]; child = SCIPexprGetChildren(expr)[0];
   }
   else if( SCIPisExprProduct(scip,expr) )
   {
      coefficient = SCIPgetCoefExprProduct(expr);
      for( i = 0; i < SCIPexprGetNChildren(expr); ++i )
      {
         SCIP_EXPR* current = SCIPexprGetChildren(expr)[i];
         if( ++*work > OH_WORK ) return NULL;
         if( SCIPisExprValue(scip,current) )
         {
            SCIP_Real value = SCIPgetValueExprValue(current);
            if( value == 0.0 || !isfinite(value) ) return NULL;
            if( value < 0.0 ) *sign = -*sign;
         }
         else if( child == NULL ) child = current;
         else return NULL;
      }
      if( child == NULL ) return NULL;
   }
   else return NULL;
   if( coefficient == 0.0 || !isfinite(coefficient) ) return NULL;
   if( coefficient < 0.0 ) *sign = -*sign;
   return ohScaledVar(scip,child,sign,work,depth+1);
}

static SCIP_Bool ohPair(SCIP* scip, SCIP_EXPR* expr, SCIP_VAR** a, SCIP_VAR** b, SCIP_Real* sign, int* work)
{
   int i;
   SCIP_Real coefficient;
   *a = NULL; *b = NULL;
   if( !SCIPisExprProduct(scip,expr) ) return FALSE;
   coefficient = SCIPgetCoefExprProduct(expr);
   if( coefficient == 0.0 || !isfinite(coefficient) ) return FALSE;
   if( coefficient < 0.0 ) *sign = -*sign;
   for( i = 0; i < SCIPexprGetNChildren(expr); ++i )
   {
      SCIP_EXPR* child = SCIPexprGetChildren(expr)[i];
      SCIP_VAR* var;
      if( ++*work > OH_WORK ) return FALSE;
      if( SCIPisExprValue(scip,child) )
      {
         coefficient = SCIPgetValueExprValue(child);
         if( coefficient == 0.0 || !isfinite(coefficient) ) return FALSE;
         if( coefficient < 0.0 ) *sign = -*sign;
         continue;
      }
      var = ohScaledVar(scip,child,sign,work,0);
      if( var == NULL ) return FALSE;
      if( *a == NULL ) *a = var;
      else if( *b == NULL ) *b = var;
      else return FALSE;
   }
   return *a != NULL && *b != NULL && *a != *b;
}

/* Find literal source products, without expanding any missing pair or sum. */
static void ohSourcePairs(SCIP* scip, SCIP_EXPR* expr, OH_PRODUCT* pairs, int* np, SCIP_HASHMAP* seen, int* work, int depth)
{
   int i;
   if( ++*work > OH_WORK || *np > OH_PAIRS || depth > 64 ) { *work = OH_WORK + 1; return; }
   {
      SCIP_Real sign = 1.0;
      SCIP_VAR* a; SCIP_VAR* b;
      if( ohPair(scip,expr,&a,&b,&sign,work) && ohBinary(a) && ohBinary(b) )
      {
         OH_PRODUCT p = { a, b, NULL };
         uintptr_t key;
         if( SCIPvarGetIndex(a) > SCIPvarGetIndex(b) ) { p.a = b; p.b = a; }
         key = ((uintptr_t)(SCIPvarGetIndex(p.a) + 1) << 32) | (unsigned int)(SCIPvarGetIndex(p.b) + 1);
         if( SCIPhashmapExists(seen,(void*)key) ) return;
         if( SCIPhashmapInsertInt(seen,(void*)key,*np) != SCIP_OKAY ) { *work=OH_WORK+1; return; }
         pairs[(*np)++] = p;
         return;
      }
   }
   for( i = 0; i < SCIPexprGetNChildren(expr); ++i )
      ohSourcePairs(scip, SCIPexprGetChildren(expr)[i], pairs, np, seen, work, depth + 1);
}

/* Whole-model zero witness: disjoint partitions of sizes >=2, no other
 * constraints except an objective carrier, and nonnegative pair costs.
 * Each interacting block must route uniform marginals through zero entries. */
static SCIP_Bool ohPottsExpr(SCIP* scip, SCIP_EXPR* expr, SCIP_Real scale,
   OH_GROUP* groups, int ng, SCIP_VAR* carrier, SCIP_Real* carriercoef, OH_COST* costs, int* ncost, int* work, int depth)
{
   int i;
   SCIP_Real variablesign = scale;
   SCIP_VAR* variable;
   if( ++*work > OH_WORK || depth > 64 ) return FALSE;
   variable = ohScaledVar(scip,expr,&variablesign,work,0);
   if( variable != NULL )
   {
      if( variable != carrier || *carriercoef != 0.0 ) return FALSE;
      *carriercoef = variablesign; return TRUE;
   }
   if( SCIPisExprSum(scip, expr) )
   {
      if( SCIPgetConstantExprSum(expr) != 0.0 ) return FALSE;
      for( i = 0; i < SCIPexprGetNChildren(expr); ++i )
      {
         SCIP_Real coefficient = SCIPgetCoefsExprSum(expr)[i];
         if( !isfinite(coefficient) ) return FALSE;
         if( coefficient == 0.0 ) continue;
         if( !ohPottsExpr(scip, SCIPexprGetChildren(expr)[i], coefficient < 0.0 ? -scale : scale,
            groups, ng, carrier, carriercoef, costs, ncost, work, depth + 1) ) return FALSE;
      }
      return TRUE;
   }
   if( SCIPisExprValue(scip, expr) ) return SCIPgetValueExprValue(expr) == 0.0;
   if( SCIPisExprVar(scip, expr) && SCIPgetVarExprVar(expr) == carrier )
   { if( *carriercoef != 0.0 ) return FALSE; *carriercoef = scale; return TRUE; }
   if( SCIPisExprProduct(scip, expr) )
   {
      int ga = -1, gb = -1, la = -1, lb = -1, j;
      SCIP_Real sign = scale;
      SCIP_VAR* a; SCIP_VAR* b;
      if( !ohPair(scip,expr,&a,&b,&sign,work) ) return FALSE;
      for( i = 0; i < ng; ++i ) for( j = 0; j < groups[i].n; ++j )
      {
         if( ++*work > OH_WORK ) return FALSE;
         if( groups[i].vars[j] == a ) { ga = i; la = j; }
         if( groups[i].vars[j] == b ) { gb = i; lb = j; }
      }
      if( ga < 0 || gb < 0 || (ga == gb && la == lb) ) return FALSE;
      if( *ncost == OH_PAIRS ) { *work = OH_WORK + 1; return FALSE; }
      if( ga > gb ) { int tmp = ga; ga = gb; gb = tmp; tmp = la; la = lb; lb = tmp; }
      costs[*ncost].ga = ga; costs[*ncost].gb = gb; costs[*ncost].la = la; costs[*ncost].lb = lb;
      costs[(*ncost)++].cost = sign;
      return TRUE;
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
   OH_COST* costs;
   int ncost = 0;
   SCIP_Bool valid;
   if( ng == 0 || groups[0].n < 2 || SCIPgetNConss(scip) != ng + 1
      || SCIPgetObjsense(scip) != SCIP_OBJSENSE_MINIMIZE || SCIPgetTransObjoffset(scip) != 0.0 ) return FALSE;
   for( i = 0; i < ng; ++i )
   {
      if( groups[i].n == 0 ) continue;
      if( !groups[i].eq || groups[i].n < 2 ) return FALSE;
      members += groups[i].n;
      for( j = 0; j < groups[i].n; ++j )
         if( SCIPvarGetLbGlobal(groups[i].vars[j]) != 0.0 || SCIPvarGetUbGlobal(groups[i].vars[j]) != 1.0 ) return FALSE;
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
   if( objective == NULL ) return FALSE;
   /* An allocation refusal exhausts this bounded admission proof. */
   if( SCIPallocBufferArray(scip, &costs, OH_PAIRS) != SCIP_OKAY ) { *work = OH_WORK + 1; return FALSE; }
   valid = ohPottsExpr(scip, SCIPgetExprNonlinear(objective), 1.0, groups, ng, carrier, &cc, costs, &ncost, work, 0);
   valid = valid && ((cc < 0.0 && SCIPgetRhsNonlinear(objective) == 0.0)
      || (cc > 0.0 && SCIPgetLhsNonlinear(objective) == 0.0));
   for( i = 0; valid && i < ncost; ++i ) if( -costs[i].cost / cc < 0.0 ) valid = FALSE;
   /* For each interacting block, route uniform marginals through zero entries.
    * Repeated blocks are skipped using their first occurrence. */
   for( i = 0; valid && i < ncost; ++i )
   {
      int nl = groups[costs[i].ga].n, nr = groups[costs[i].gb].n;
      int n = nl + nr + 2, source = n - 2, sink = n - 1;
      int* cap;
      int* parent;
      int* queue;
      int total = 0;
      if( costs[i].ga == costs[i].gb ) continue;
      for( j = 0; j < i; ++j )
      {
         if( ++*work > OH_WORK ) { valid = FALSE; break; }
         if( costs[j].ga == costs[i].ga && costs[j].gb == costs[i].gb ) break;
      }
      if( !valid || j != i ) continue;
      *work += n * n;
      if( *work > OH_WORK ) { valid = FALSE; break; }
      cap = NULL;
      parent = NULL;
      queue = NULL;
      if( SCIPallocClearBufferArray(scip, &cap, n*n) != SCIP_OKAY
         || SCIPallocBufferArray(scip, &parent, n) != SCIP_OKAY
         || SCIPallocBufferArray(scip, &queue, n) != SCIP_OKAY )
      {
         SCIPfreeBufferArrayNull(scip, &queue);
         SCIPfreeBufferArrayNull(scip, &parent);
         SCIPfreeBufferArrayNull(scip, &cap);
         *work = OH_WORK + 1;
         valid = FALSE;
         break;
      }
      for( j = 0; j < nl; ++j )
      {
         cap[source*n+j] = nr;
         for( k = 0; k < nr; ++k ) cap[j*n+nl+k] = nl*nr;
      }
      for( j = 0; j < nr; ++j ) cap[(nl+j)*n+sink] = nl;
      for( j = i; j < ncost; ++j )
      {
         if( ++*work > OH_WORK ) { valid = FALSE; break; }
         if( costs[j].ga == costs[i].ga && costs[j].gb == costs[i].gb && costs[j].cost != 0.0 )
            cap[costs[j].la*n+nl+costs[j].lb] = 0;
      }
      while( valid && total < nl*nr )
      {
         int begin = 0, end = 1, v, amount = nl*nr;
         for( j = 0; j < n; ++j ) parent[j] = -1;
         queue[0] = source; parent[source] = source;
         while( begin < end && parent[sink] == -1 && valid )
         {
            v = queue[begin++];
            for( j = 0; j < n; ++j )
            {
               if( ++*work > OH_WORK ) { valid = FALSE; break; }
               if( cap[v*n+j] > 0 && parent[j] == -1 ) { parent[j] = v; queue[end++] = j; }
            }
         }
         if( !valid || parent[sink] == -1 ) { valid = FALSE; break; }
         for( v = sink; v != source; v = parent[v] ) amount = MIN(amount, cap[parent[v]*n+v]);
         for( v = sink; v != source; v = parent[v] )
         { cap[parent[v]*n+v] -= amount; cap[v*n+parent[v]] += amount; }
         total += amount;
      }
      SCIPfreeBufferArray(scip, &queue);
      SCIPfreeBufferArray(scip, &parent);
      SCIPfreeBufferArray(scip, &cap);
   }
   SCIPfreeBufferArray(scip, &costs);
   return valid;
}

static SCIP_RETCODE ohInit(SCIP* scip, OH_STATE* state)
{
   OH_GROUP* groups;
   OH_PRODUCT* pairs;
   SCIP_CONS** conss;
   SCIP_HASHMAP* seen;
   int ng, np = 0, work = 0, i, g, unique = 0;
   SCIP_Real start = SCIPgetTimeOfDay(scip);
   if( !state->enabled || SCIPgetSubscipDepth(scip) > 0 || SCIPgetNTotalVars(scip) > OH_WORK || SCIPgetNActivePricers(scip) > 0 || SCIPisExact(scip) ) return SCIP_OKAY;
   state->admitted = FALSE;
   if( SCIPgetNBinVars(scip)+SCIPgetNIntVars(scip)+SCIPgetNBinImplVars(scip)+SCIPgetNIntImplVars(scip) == 0 )
      return SCIP_OKAY;
   SCIP_CALL( ohGroups(scip, &groups, &ng, &work, FALSE) );
   SCIP_CALL( SCIPallocBufferArray(scip, &pairs, OH_PAIRS + 1) );
   conss = SCIPgetConss(scip);
   SCIP_CALL( SCIPhashmapCreate(&seen, SCIPblkmem(scip), OH_PAIRS) );
   for( i = 0; i < SCIPgetNConss(scip) && work <= OH_WORK && np <= OH_PAIRS; ++i )
   {
      ++work;
      if( strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(conss[i])), "nonlinear") == 0 )
         ohSourcePairs(scip, SCIPgetExprNonlinear(conss[i]), pairs, &np, seen, &work, 0);
      else if( strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(conss[i])), "and") == 0 && SCIPgetNVarsAnd(scip, conss[i]) == 2 )
      {
         SCIP_VAR** vs = SCIPgetVarsAnd(scip, conss[i]);
         if( ohBinary(vs[0]) && ohBinary(vs[1]) && vs[0] != vs[1] )
         {
            SCIP_VAR* a = vs[0];
            SCIP_VAR* b = vs[1];
            if( SCIPvarGetIndex(a) > SCIPvarGetIndex(b) )
            {
               SCIP_VAR* tmp = a;
               a = b;
               b = tmp;
            }
            pairs[np].a = a;
            pairs[np].b = b;
            pairs[np++].y = NULL;
         }
      }
   }
   if( work <= OH_WORK && np <= OH_PAIRS && !ohPotts(scip, groups, ng, &work) )
   {
      qsort(pairs, (size_t)np, sizeof(*pairs), ohProductCmp);
      for( i = 0; i < np; ++i )
         if( i == 0 || ohProductCmp(&pairs[i-1], &pairs[i]) != 0 ) pairs[unique++] = pairs[i];
      /* Require a source side beyond one ordinary McCormick envelope. Source
       * shared-row zeros count here, without being reused as cut premises. */
      {
         OH_CANDIDATE* candidates;
         int* head;
         int* next;
         int* groupids;
         int nc = 0, incidences = 0, nvars = SCIPgetNTotalVars(scip), p, side, t, visits = 0;
         for( g = 0; g < ng; ++g ) incidences += groups[g].n;
         SCIP_CALL( SCIPallocBufferArray(scip, &candidates, OH_CANDIDATES + 1) );
         SCIP_CALL( SCIPallocBufferArray(scip, &head, MAX(1,nvars)) );
         SCIP_CALL( SCIPallocBufferArray(scip, &next, MAX(1,incidences)) );
         SCIP_CALL( SCIPallocBufferArray(scip, &groupids, MAX(1,incidences)) );
         for( i = 0; i < nvars; ++i ) head[i] = -1;
         t = 0;
         for( g = 0; g < ng; ++g ) for( i = 0; i < groups[g].n; ++i )
         {
            int id = SCIPvarGetIndex(groups[g].vars[i]);
            next[t] = head[id]; groupids[t] = g; head[id] = t++;
         }
         SCIPhashmapRemoveAll(seen);
         for( p = 0; p < unique && work <= OH_WORK; ++p ) for( side = 0; side < 2; ++side )
         {
            SCIP_VAR* a = side ? pairs[p].b : pairs[p].a;
            SCIP_VAR* b = side ? pairs[p].a : pairs[p].b;
            for( t = head[SCIPvarGetIndex(a)]; t >= 0; t = next[t] )
            {
               uintptr_t key;
               g = groupids[t];
               if( ++work > OH_WORK ) break;
               if( ohContains(&groups[g],b) ) continue;
               key = ((uintptr_t)(g+1) << 32) | (unsigned int)(SCIPvarGetIndex(b)+1);
               if( SCIPhashmapExists(seen,(void*)key) ) continue;
               if( nc == OH_CANDIDATES ) { work=OH_WORK+1; break; }
               SCIP_CALL( SCIPhashmapInsertInt(seen,(void*)key,nc) );
               candidates[nc].group=g; candidates[nc++].mult=b;
            }
         }
         for( p = 0; p < nc && work <= OH_WORK && visits <= OH_VISITS; ++p )
         {
            SCIP_VAR* j = candidates[p].mult;
            int known = 0, zero = 0;
            g = candidates[p].group;
            for( i = 0; i < groups[g].n; ++i )
            {
               SCIP_VAR* k = groups[g].vars[i];
               OH_PRODUCT key = {k,j,NULL};
               SCIP_Bool incompatible = FALSE;
               ++visits; ++work;
               for( t = head[SCIPvarGetIndex(k)]; t >= 0; t = next[t] )
               {
                  if( ++work > OH_WORK ) break;
                  if( ohContains(&groups[groupids[t]],j) ) { incompatible=TRUE; break; }
               }
               if( incompatible ) ++zero;
               else
               {
                  if( SCIPvarGetIndex(k) > SCIPvarGetIndex(j) ) { key.a=j; key.b=k; }
                  if( bsearch(&key,pairs,(size_t)unique,sizeof(*pairs),ohProductCmp) != NULL ) ++known;
               }
            }
            if( known > 0 && known + zero > 1 ) state->admitted=TRUE;
         }
         if( visits > OH_VISITS ) work=OH_WORK+1;
         SCIPfreeBufferArray(scip,&groupids); SCIPfreeBufferArray(scip,&next);
         SCIPfreeBufferArray(scip,&head); SCIPfreeBufferArray(scip,&candidates);
      }
   }
   if( work > OH_WORK ) state->admitted = FALSE;
   SCIPhashmapFree(&seen);
   SCIPfreeBufferArray(scip, &pairs); ohFreeGroups(scip, &groups, ng);
   state->seconds += MAX(0.0,SCIPgetTimeOfDay(scip)-start);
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
   /* Native reformbinprodsand=FALSE: register only a current full triple,
    * including y >= 0. Each upper side is operand - y >= 0. */
   {
      SCIP_HASHMAP* uppermap;
      SCIP_VAR** first;
      SCIP_VAR** second;
      int nupper = 0;
      SCIP_CALL( SCIPhashmapCreate(&uppermap, SCIPblkmem(scip), OH_PAIRS) );
      SCIP_CALL( SCIPallocBufferArray(scip, &first, OH_PAIRS) );
      SCIP_CALL( SCIPallocBufferArray(scip, &second, OH_PAIRS) );
      for( c = 0; c < SCIPgetNConss(scip) && *work <= OH_WORK; ++c )
      {
         SCIP_CONS* cons = conss[c];
         SCIP_VAR* y;
         SCIP_VAR* operand;
         int id;
         ++*work;
         if( !ohGlobal(cons) || strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)), "varbound") != 0 ) continue;
         if( SCIPgetVbdcoefVarbound(scip, cons) != -1.0 || SCIPgetLhsVarbound(scip, cons) != 0.0
            || SCIPgetRhsVarbound(scip, cons) < SCIPinfinity(scip) ) continue;
         operand = SCIPgetVarVarbound(scip, cons); y = SCIPgetVbdvarVarbound(scip, cons);
         if( !ohBinary(operand) || !SCIPvarIsActive(operand) || !SCIPvarIsActive(y)
            || SCIPvarGetLbGlobal(y) < 0.0 || SCIPvarGetUbGlobal(y) > 1.0 ) continue;
         if( !SCIPhashmapExists(uppermap, y) )
         {
            if( nupper == OH_PAIRS ) { *work = OH_WORK + 1; break; }
            id = nupper++; first[id] = operand; second[id] = NULL;
            SCIP_CALL( SCIPhashmapInsertInt(uppermap, y, id) );
         }
         else
         {
            id = SCIPhashmapGetImageInt(uppermap, y);
            if( first[id] != operand ) second[id] = operand;
         }
      }
      for( c = 0; c < SCIPgetNConss(scip) && *work <= OH_WORK; ++c )
      {
         SCIP_CONS* cons = conss[c];
         SCIP_VAR** vars;
         SCIP_Real* vals;
         SCIP_VAR* y = NULL;
         SCIP_VAR* a = NULL;
         SCIP_VAR* b = NULL;
         int i, id;
         ++*work;
         if( !ohGlobal(cons) || strcmp(SCIPconshdlrGetName(SCIPconsGetHdlr(cons)), "linear") != 0
            || SCIPgetNVarsLinear(scip, cons) != 3 || SCIPgetRhsLinear(scip, cons) != 1.0 ) continue;
         vars = SCIPgetVarsLinear(scip, cons); vals = SCIPgetValsLinear(scip, cons);
         for( i = 0; i < 3; ++i )
         {
            if( vals[i] == -1.0 && y == NULL ) y = vars[i];
            else if( vals[i] == 1.0 && a == NULL ) a = vars[i];
            else if( vals[i] == 1.0 && b == NULL ) b = vars[i];
            else break;
         }
         if( i != 3 || y == NULL || a == NULL || b == NULL || a == b
            || !ohBinary(a) || !ohBinary(b) || !SCIPvarIsActive(a) || !SCIPvarIsActive(b)
            || !SCIPhashmapExists(uppermap, y) ) continue;
         id = SCIPhashmapGetImageInt(uppermap, y);
         if( !((first[id] == a && second[id] == b) || (first[id] == b && second[id] == a)) ) continue;
         if( *np == OH_PAIRS ) { *work = OH_WORK + 1; break; }
         if( SCIPvarGetIndex(a) > SCIPvarGetIndex(b) ) { SCIP_VAR* tmp = a; a = b; b = tmp; }
         (*products)[*np].a = a; (*products)[*np].b = b; (*products)[(*np)++].y = y;
      }
      SCIPfreeBufferArray(scip, &second); SCIPfreeBufferArray(scip, &first); SCIPhashmapFree(&uppermap);
   }
   qsort(*products, (size_t)*np, sizeof(**products), ohProductCmp);
   return SCIP_OKAY;
}
/* The native common-clique query may scan arbitrarily long incidence lists.
 * Walk the same sorted global lists with an explicit work charge instead. */
static SCIP_Bool ohClique(SCIP_VAR* a, SCIP_Bool avalue, SCIP_VAR* b, SCIP_Bool bvalue, OH_SETS* sets)
{
   SCIP_CLIQUE** ac;
   SCIP_CLIQUE** bc;
   int na, nb, i=0, j=0;
   if( sets == NULL ) return SCIPvarsHaveCommonClique(a,avalue,b,bvalue,FALSE);
   if( ++*sets->work > OH_WORK ) return FALSE;
   na=SCIPvarGetNCliques(a,avalue); nb=SCIPvarGetNCliques(b,bvalue);
   if( na==0 || nb==0 ) return FALSE;
   ac=SCIPvarGetCliques(a,avalue); bc=SCIPvarGetCliques(b,bvalue);
   if( SCIPcliqueGetId(ac[na-1]) < SCIPcliqueGetId(bc[0])
      || SCIPcliqueGetId(bc[nb-1]) < SCIPcliqueGetId(ac[0]) ) return FALSE;
   while( i<na && j<nb )
   {
      unsigned int ai, bi;
      if( ++*sets->work > OH_WORK ) return FALSE;
      ai=SCIPcliqueGetId(ac[i]); bi=SCIPcliqueGetId(bc[j]);
      if( ai==bi ) return TRUE;
      if( ai<bi ) ++i; else ++j;
   }
   return FALSE;
}

/* A current checked set row remains a zero-product proof even if SCIP did
 * not put its clique into the table (for example, at the clique-table budget). */
static SCIP_Bool ohIncompatible(SCIP_VAR* a, SCIP_VAR* b, OH_SETS* sets)
{
   int t;
   if( ohClique(a,TRUE,b,TRUE,sets) ) return TRUE;
   if( sets == NULL || sets->groups == NULL ) return FALSE;
   for( t = sets->head[SCIPvarGetIndex(a)]; t >= 0; t = sets->next[t] )
   {
      if( ++*sets->work > OH_WORK ) return FALSE;
      if( ohContains(&sets->groups[sets->groupids[t]],b) ) return TRUE;
   }
   return FALSE;
}
static SCIP_Bool ohProduct(SCIP_VAR* a, SCIP_VAR* b, OH_PRODUCT* products, int np, OH_EXPR* expr, OH_SETS* sets)
{
   OH_PRODUCT key;
   OH_PRODUCT* hit;
   expr->n = 0; expr->constant = 0.0;
   if( a == b ) { expr->vars[0] = a; expr->vals[0] = 1.0; expr->n = 1; return TRUE; }
   if( ohIncompatible(a,b,sets) ) return TRUE;
   key.a = a; key.b = b; key.y = NULL;
   if( SCIPvarGetIndex(a) > SCIPvarGetIndex(b) ) { key.a = b; key.b = a; }
   hit = bsearch(&key, products, (size_t)np, sizeof(*products), ohProductCmp);
   if( hit != NULL )
   { expr->vars[0] = hit->y; expr->vals[0] = 1.0; expr->n = 1; return TRUE; }
   /* Keep existing product columns coupled by the targeted rows. Fill a
    * missing product with a current clique expression when available. */
   if( ohClique(a,TRUE,b,FALSE,sets) )
   { expr->vars[0] = a; expr->vals[0] = 1.0; expr->n = 1; return TRUE; }
   if( ohClique(a,FALSE,b,TRUE,sets) )
   { expr->vars[0] = b; expr->vals[0] = 1.0; expr->n = 1; return TRUE; }
   if( ohClique(a,FALSE,b,FALSE,sets) )
   { expr->vars[0] = a; expr->vars[1] = b; expr->vals[0] = expr->vals[1] = 1.0;
     expr->constant = -1.0; expr->n = 2; return TRUE; }
   return FALSE;
}

/* SCIP deliberately does not normalize modifiable rows. Normalize explicitly
 * by an exact power of two after duplicate coefficients have been merged.
 * Every coefficient in a canonical row is a small integer before scaling. */
static SCIP_RETCODE ohScaleRow(SCIP* scip, SCIP_SEPA* sepa, SCIP_ROW** row)
{
   SCIP_ROW* old = *row;
   SCIP_Real* vals = SCIProwGetVals(old);
   SCIP_COL** cols = SCIProwGetCols(old);
   SCIP_Real largest = 0.0;
   SCIP_Real lhs, rhs, constant;
   int i, exponent;
   for( i = 0; i < SCIProwGetNNonz(old); ++i ) largest = MAX(largest,fabs(vals[i]));
   if( largest == 0.0 || (largest >= 1.0 && largest < 2.0) ) return SCIP_OKAY;
   exponent = ilogb(largest);
   constant = SCIProwGetConstant(old);
   lhs = SCIProwGetLhs(old); rhs = SCIProwGetRhs(old);
   if( lhs > -SCIPinfinity(scip) ) lhs = nextafter(ldexp(lhs-constant,-exponent),-INFINITY);
   if( rhs < SCIPinfinity(scip) ) rhs = nextafter(ldexp(rhs-constant,-exponent),INFINITY);
   SCIP_CALL( SCIPcreateEmptyRowSepa(scip,row,sepa,SCIProwGetName(old),lhs,rhs,
      SCIProwIsLocal(old),SCIProwIsModifiable(old),SCIProwIsRemovable(old)) );
   SCIP_CALL( SCIPcacheRowExtensions(scip,*row) );
   for( i = 0; i < SCIProwGetNNonz(old); ++i )
   {
      SCIP_CALL( SCIPaddVarToRow(scip,*row,SCIPcolGetVar(cols[i]),ldexp(vals[i],-exponent)) );
   }
   SCIP_CALL( SCIPflushRowExtensions(scip,*row) );
   SCIP_CALL( SCIPreleaseRow(scip,&old) );
   return SCIP_OKAY;
}

/* Rows are marked modifiable to keep SCIP from converting a singleton into
 * an integrality-rounded bound and losing its tolerance allowance. Pricing is
 * refused, and this feature never modifies the row or adds a column.
 * Assemble a canonical side using current global premises, with an outward
 * allowance for accepted binary coordinates and checked AND sides/bounds. */
static SCIP_RETCODE ohRow(SCIP* scip, SCIP_SEPA* sepa, const OH_GROUP* g, SCIP_VAR* j,
   OH_PRODUCT* products, int np, OH_SETS* sets, SCIP_Bool lower, SCIP_ROW** row)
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
      known[k] = ohProduct(g->vars[k], j, products, np, &expressions[k], sets);
      zero[k] = known[k] && expressions[k].n == 0 && expressions[k].constant == 0.0;
      if( known[k] ) { ++nh; if( !zero[k] ) ++nknown; }
      else complete = FALSE;
   }
   if( nknown == 0 || nh <= 1 ) return SCIP_OKAY;
   margin = eta + nknown * error;
   if( lower && !(g->eq && complete) ) margin += nh * eta;
   SCIP_CALL( SCIPcreateEmptyRowSepa(scip, row, sepa, "onehot_rlt", -SCIPinfinity(scip),
      (lower && !(g->eq && complete) ? 1.0 : 0.0) + margin, FALSE, TRUE, TRUE) );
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
   {
      SCIP_Real rhs = SCIProwGetRhs(*row) - constant;
      SCIP_Real sumabs=0.0, gamma, guard;
      int n=SCIProwGetNNonz(*row), t;
      for( t=0; t<n; ++t ) sumabs+=fabs(SCIProwGetVals(*row)[t]);
      gamma=(2.0*n+8.0)*DBL_EPSILON;
      gamma/=1.0-gamma;
      /* Covers premise-side and final dot-product roundoff as well as RHS
       * assembly. Coefficient sums are exact small integers. */
      guard=2.0*gamma*(1.0+fabs(rhs)+fabs(constant)+(1.0+eta)*sumabs);
      SCIP_CALL( SCIPchgRowRhs(scip,*row,nextafter(rhs+guard,INFINITY)) );
   }
   SCIP_CALL( ohScaleRow(scip,sepa,row) );
   return SCIP_OKAY;
}

static SCIP_RETCODE ohCandidateRow(SCIP* scip, SCIP_SEPA* sepa, const OH_CANDIDATE* candidate,
   OH_GROUP* groups, OH_PRODUCT* products, int np, OH_SETS* sets, SCIP_Bool lower, SCIP_ROW** row)
{
   if( candidate->group >= 0 )
      return ohRow(scip, sepa, &groups[candidate->group], candidate->mult, products, np, sets, lower, row);
   *row = NULL;
   if( lower ) return SCIP_OKAY;
   SCIP_CALL( SCIPcreateEmptyRowSepa(scip, row, sepa, "onehot_zero", -SCIPinfinity(scip),
      nextafter(12.0 * SCIPfeastol(scip) / (1.0 - SCIPfeastol(scip)), INFINITY), FALSE, TRUE, TRUE) );
   SCIP_CALL( SCIPaddVarToRow(scip, *row, products[-candidate->group-1].y, 1.0) );
   return SCIP_OKAY;
}

static SCIP_RETCODE ohSeparate(SCIP* scip, SCIP_SEPA* sepa, OH_STATE* state, SCIP_RESULT* result)
{
   OH_GROUP* groups;
   OH_PRODUCT* products;
   OH_CANDIDATE* candidates;
   OH_SETS sets;
   SCIP_HASHMAP* memberships;
   int* head;
   int* next;
   int* groupids;
   SCIP_Real* scores;
   int* order;
   int ng, np, nc = 0, work = 0, visits = 0, incidences = 0, g, p, t, i, ncols;
   int offset;
   int admitted = 0;
   SCIP_Real start = SCIPgetTimeOfDay(scip);
   if( !state->enabled || !state->admitted || state->rounds >= 16 || state->rows >= OH_ROWS || state->work >= 16000000
      || SCIPgetDepth(scip) != 0 || SCIPgetSubscipDepth(scip) != 0 || SCIPinProbing(scip)
      || SCIPgetNActivePricers(scip) > 0 || SCIPisExact(scip) || SCIPgetNTotalVars(scip) > OH_WORK
      || SCIPgetLPSolstat(scip) != SCIP_LPSOLSTAT_OPTIMAL ) return SCIP_OKAY;
   ++state->rounds;
   offset = MAX(0,state->work-14000000);
   work = offset;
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
   sets.groups=groups; sets.head=head; sets.next=next; sets.groupids=groupids; sets.work=&work;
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
            candidates[nc].group = g; candidates[nc].mult = b; ++nc;
         }
      }
   }
   for( p = 0; p < np && nc < OH_CANDIDATES && work <= OH_WORK; ++p )
   {
      if( ++work > OH_WORK ) break;
      if( ohIncompatible(products[p].a, products[p].b, &sets) )
      { candidates[nc].group = -p-1; candidates[nc].mult = products[p].a; ++nc; }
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
      visits += candidates[i/2].group >= 0 ? groups[candidates[i/2].group].n : 1;
      work += candidates[i/2].group >= 0 ? 16 * groups[candidates[i/2].group].n + 32 : 1;
      if( work > OH_WORK || visits > OH_VISITS ) break;
      SCIP_CALL( ohCandidateRow(scip, sepa, &candidates[i/2], groups, products, np, &sets, i % 2, &row) );
      if( row != NULL )
      {
         if( SCIPisCutEfficacious(scip, NULL, row) ) scores[i] = SCIPgetCutEfficacy(scip, NULL, row);
         SCIP_CALL( SCIPreleaseRow(scip, &row) );
      }
   }
   if( work <= OH_WORK && visits <= OH_VISITS && state->work + work - offset <= 16000000 )
   {
      SCIPsortDownRealInt(scores, order, 2 * nc);
      for( i = 0; i < 2 * nc && scores[i] > 0.0 && admitted < 128 && state->rows < OH_ROWS; ++i )
      {
         SCIP_ROW* row = NULL;
         SCIP_Bool cutoff = FALSE;
         int id = order[i], before;
         SCIP_CALL( ohCandidateRow(scip, sepa, &candidates[id/2], groups, products, np, &sets, id % 2, &row) );
         if( work > OH_WORK )
         { if( row != NULL ) { SCIP_CALL( SCIPreleaseRow(scip, &row) ); } break; }
         if( row == NULL ) continue;
         if( state->nnz + SCIProwGetNNonz(row) <= OH_NNZ && SCIPisCutEfficacious(scip, NULL, row) )
         {
            before = SCIPgetNCuts(scip);
            SCIP_CALL( SCIPaddRow(scip, row, TRUE, &cutoff) );
            if( SCIPgetNCuts(scip) > before || cutoff )
            {
               ++admitted; ++state->rows; state->nnz += SCIProwGetNNonz(row);
               if( !state->acted )
                  SCIPinfoMessage(scip,NULL,"[feature] name=onehot-rlt applicable=1 acted=1 seconds=0.000000000\n");
               state->acted = TRUE;
            }
            if( cutoff ) *result = SCIP_CUTOFF;
         }
         SCIP_CALL( SCIPreleaseRow(scip, &row) );
         if( *result == SCIP_CUTOFF ) break;
      }
   }
   state->work = MIN(16000000,state->work+MAX(0,MIN(OH_WORK,work)-offset));
   if( admitted > 0 && *result != SCIP_CUTOFF ) *result = SCIP_SEPARATED;
   SCIPfreeBufferArray(scip, &order); SCIPfreeBufferArray(scip, &scores);
   SCIPfreeBufferArray(scip, &groupids); SCIPfreeBufferArray(scip, &next); SCIPfreeBufferArray(scip, &head);
   SCIPhashmapFree(&memberships);
   SCIPfreeBufferArray(scip, &candidates); SCIPfreeBufferArray(scip, &products); ohFreeGroups(scip, &groups, ng);
   {
      SCIP_Real elapsed = MAX(0.0,SCIPgetTimeOfDay(scip)-start);
      state->seconds += elapsed;
      SCIPinfoMessage(scip,NULL,"[feature] name=onehot-rlt applicable=%d acted=%d seconds=%.9f\n",
         state->admitted,state->acted,elapsed);
   }
   return SCIP_OKAY;
}
#endif
