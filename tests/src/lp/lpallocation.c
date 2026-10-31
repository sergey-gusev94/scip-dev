/* Licensed under the Apache License, Version 2.0. */
/** Native row allocation ownership regression. No production fault hooks. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/struct_scip.h"
#include "scip/struct_mem.h"
#include "scip/struct_cons.h"
#include "scip/struct_var.h"
#include "scip/event.h"
#include "blockmemshell/memory.h"
#include <stdlib.h>
#include <string.h>

static int boundary;
static int allocations;
static int failAllocation(void)
{
   return boundary > 0 && ++allocations == boundary;
}
static SCIP_RETCODE filterCreate(SCIP_EVENTFILTER** filter, BMS_BLKMEM* mem)
{
   if( failAllocation() )
   {
      *filter = NULL;
      return SCIP_NOMEMORY;
   }
   return SCIPeventfilterCreate(filter, mem);
}
/* Intercept only actual allocation boundaries in this copy of the native owner.
 * eventfilterCreate has one allocation and no later fallible operations.
 */
#undef BMSallocBlockMemory
#undef BMSallocBlockMemoryArray
#undef BMSduplicateBlockMemoryArray
#define BMSallocBlockMemory(b,p) (*(p) = failAllocation() ? NULL : BMSallocBlockMemory_call(b,sizeof(**(p)),__FILE__,__LINE__))
#define BMSallocBlockMemoryArray(b,p,n) (*(p) = failAllocation() ? NULL : BMSallocBlockMemoryArray_call(b,n,sizeof(**(p)),__FILE__,__LINE__))
#define BMSduplicateBlockMemoryArray(b,p,s,n) (*(p) = failAllocation() ? NULL : BMSduplicateBlockMemoryArray_call(b,s,n,sizeof(**(p)),__FILE__,__LINE__))
#define SCIPeventfilterCreate filterCreate
#undef BMSallocMemoryArray
#define BMSallocMemoryArray(p,n) (*(p) = failAllocation() ? NULL : BMSallocMemoryArray_call(n,sizeof(**(p)),__FILE__,__LINE__))
#include "scip/lp.c"
#undef SCIPeventfilterCreate

#define CHECK(x) do { if( !(x) ) { fprintf(stderr,"rowallocation:%d: %s\n",__LINE__,#x); abort(); } } while(0)
#define CALL(x) CHECK((x) == SCIP_OKAY)

#include "scip/struct_event.h"
#include "scip/struct_prob.h"
#include "scip/struct_lp.h"
#include "scip/struct_conflict.h"
#include "scip/conflict_graphanalysis.h"
static int reallocfail;
static int realloccalls;
extern void* __real_realloc(void*, size_t);
void* __wrap_realloc(void* ptr, size_t size)
{
   if( reallocfail > 0 && ++realloccalls == reallocfail ) return NULL;
   return __real_realloc(ptr,size);
}
static SCIP_VAR* newVar(SCIP* scip)
{
   SCIP_VAR* var;
   CALL(SCIPcreateVarBasic(scip,&var,"allocation-owner",0.0,1.0,0.0,SCIP_VARTYPE_CONTINUOUS));
   CHECK(SCIPvarGetStatus(var) == SCIP_VARSTATUS_LOOSE);
   return var;
}
static void columnContracts(SCIP* scip)
{
   BMS_BLKMEM* mem = scip->mem->probmem;
   SCIP_ROW* live = SCIPgetLPRows(scip)[0];
   SCIP_Real val = 1.25;
   SCIP_VAR* var = newVar(scip);
   SCIP_ROW before = *live;
   int n,k;
   /* This is the real ordinary conversion, including the problem/LP bookkeeping boundary. */
   CALL(SCIPaddVar(scip,var));
   {
      SCIP_VAR oldvar = *var;
      SCIP_PROB oldprob = *scip->transprob;
      SCIP_LP oldlp = *scip->lp;
      SCIP_Longint used = SCIPgetMemUsed(scip);
      boundary = 1; allocations = 0;
      CHECK(SCIPvarColumn(var,mem,scip->set,scip->stat,scip->transprob,scip->lp) == SCIP_NOMEMORY);
      boundary = 0;
      CHECK(memcmp(var,&oldvar,sizeof(oldvar)) == 0 && SCIPgetMemUsed(scip) == used);
      CHECK(memcmp(scip->transprob,&oldprob,sizeof(oldprob)) == 0 && memcmp(scip->lp,&oldlp,sizeof(oldlp)) == 0);
   }
   CALL(SCIPvarColumn(var,mem,scip->set,scip->stat,scip->transprob,scip->lp));
   /* Factory refusals include all nonempty-array boundaries; no default nonempty caller is inferred. */
   for( n = 0; n <= 1; ++n ) for( k = 1; k <= (n ? 4 : 1); ++k )
   {
      SCIP_COL* col = NULL;
      SCIP_Longint used = SCIPgetMemUsed(scip);
      boundary = k; allocations = 0;
      CHECK(SCIPcolCreate(&col,mem,scip->set,scip->stat,var,n,&live,&val,FALSE) == SCIP_NOMEMORY);
      boundary = 0;
      CHECK(col == NULL && allocations == k && SCIPgetMemUsed(scip) == used);
      CHECK(memcmp(live,&before,sizeof(before)) == 0);
   }
   /* Empty, nonempty-unlinked, and an authentic live linked column. */
   for( n = 0; n < 3; ++n )
   {
      SCIP_COL* col;
      SCIP_COL saved;
      SCIP_ROW** rows;
      SCIP_Real* vals;
      int* links;
      int i,want;
      if( n == 1 )
      {
         CALL(SCIPcolFree(&var->data.col,mem,scip->set,scip->eventqueue,scip->lp));
         CALL(SCIPcolCreate(&var->data.col,mem,scip->set,scip->stat,var,1,&live,&val,FALSE));
      }
      col = n == 2 ? SCIPgetLPCols(scip)[0] : var->data.col;
      saved = *col; want = col->size+1;
      rows = (SCIP_ROW**)malloc((size_t)col->len*sizeof(*rows));
      vals = (SCIP_Real*)malloc((size_t)col->len*sizeof(*vals));
      links = (int*)malloc((size_t)col->len*sizeof(*links));
      if( col->len > 0 )
      {
         memcpy(rows,col->rows,(size_t)col->len*sizeof(*rows));
         memcpy(vals,col->vals,(size_t)col->len*sizeof(*vals));
         memcpy(links,col->linkpos,(size_t)col->len*sizeof(*links));
      }
      for( k = 1; k <= 3; ++k )
      {
         SCIP_Longint used = SCIPgetMemUsed(scip);
         boundary = k; allocations = 0;
         CHECK(colEnsureSize(col,mem,scip->set,want) == SCIP_NOMEMORY);
         boundary = 0;
         CHECK(allocations == k && SCIPgetMemUsed(scip) == used && memcmp(col,&saved,sizeof(saved)) == 0);
         for( i = 0; i < col->len; ++i ) CHECK(col->rows[i] == rows[i] && col->vals[i] == vals[i] && col->linkpos[i] == links[i]);
      }
      CALL(colEnsureSize(col,mem,scip->set,want));
      for( i = 0; i < col->len; ++i ) CHECK(col->rows[i] == rows[i] && col->vals[i] == vals[i] && col->linkpos[i] == links[i]);
      { saved.rows = col->rows; saved.vals = col->vals; saved.linkpos = col->linkpos; saved.size = col->size;
         CHECK(memcmp(col,&saved,sizeof(saved)) == 0); }
      boundary = 1; allocations = 0;
      CALL(colEnsureSize(col,mem,scip->set,want));
      CHECK(allocations == 0); boundary = 0;
      free(rows); free(vals); free(links);
   }
   CALL(SCIPreleaseVar(scip,&var));
   puts("PASS column factory, all growth refusals, real loose-to-column conversion, retry and retained metadata");
}
static void reserveContracts(SCIP* scip)
{
   SCIP_LP* lp = scip->lp;
   SCIP_LP scratch;
   int k;
#define RESERVE(fn,field) do { SCIP_LP saved = *lp; reallocfail = 1; realloccalls = 0; \
   CHECK(fn(lp,scip->set,lp->field+1) == SCIP_NOMEMORY); reallocfail = 0; \
   CHECK(realloccalls == 1 && memcmp(lp,&saved,sizeof(saved)) == 0); } while(0)
   RESERVE(ensureChgcolsSize,chgcolssize);
   RESERVE(ensureChgrowsSize,chgrowssize);
   RESERVE(ensureLpicolsSize,lpicolssize);
   RESERVE(ensureLpirowsSize,lpirowssize);
   RESERVE(ensureColsSize,colssize);
   RESERVE(ensureLazycolsSize,lazycolssize);
   RESERVE(ensureRowsSize,rowssize);
#undef RESERVE
   for( k = 1; k <= 3; ++k )
   {
      long long used = BMSgetMemoryUsed_call();
      memset(&scratch,0,sizeof(scratch)); boundary = k; allocations = 0;
      CHECK(allocDiveChgSideArrays(&scratch,1) == SCIP_NOMEMORY);
      boundary = 0;
      CHECK(scratch.divechgsides == NULL && scratch.divechgsidetypes == NULL && scratch.divechgrows == NULL && scratch.divechgsidessize == 0);
      CHECK(BMSgetMemoryUsed_call() == used);
   }
   for( k = 1; k <= 3; ++k )
   {
      memset(&scratch,0,sizeof(scratch));
      reallocfail = 0;
      CALL(allocDiveChgSideArrays(&scratch,1));
      scratch.ndivechgsides = 1;
      scratch.divechgsides[0] = 3.25; scratch.divechgsidetypes[0] = SCIP_SIDETYPE_RIGHT;
      scratch.divechgrows[0] = SCIPgetLPRows(scip)[0];
      reallocfail = k; realloccalls = 0;
      CHECK(reallocDiveChgSideArrays(&scratch,2,1.0) == SCIP_NOMEMORY);
      reallocfail = 0;
      CHECK(realloccalls == k && scratch.divechgsidessize == 1 && scratch.ndivechgsides == 1);
      CHECK(scratch.divechgsides[0] == 3.25 && scratch.divechgsidetypes[0] == SCIP_SIDETYPE_RIGHT && scratch.divechgrows[0] == SCIPgetLPRows(scip)[0]);
      CALL(reallocDiveChgSideArrays(&scratch,2,1.0));
      scratch.ndivechgsides = 0; freeDiveChgSideArrays(&scratch);
   }
   puts("PASS seven real LP vector reserves and shared dive capacity refusal/retry");
}
static SCIP_DECL_EVENTEXEC(ignoreEvent) { return SCIP_OKAY; }
static void queueContracts(SCIP* scip)
{
   BMS_BLKMEM* mem = scip->mem->probmem;
   SCIP_EVENTHDLR* handler;
   SCIP_ROW* row;
   SCIP_VAR* var = SCIPcolGetVar(SCIPgetLPCols(scip)[0]);
   int k;
   handler = SCIPfindEventhdlr(scip,"allocation-events");
   CHECK(handler != NULL);
   CALL(SCIPcreateEmptyRowUnspec(scip,&row,"tracked",-1.0,1.0,FALSE,TRUE,TRUE));
   CALL(SCIPcatchRowEvent(scip,row,SCIP_EVENTTYPE_ROWCOEFCHANGED,handler,NULL,NULL));
   for( k = 0; k < 8; ++k )
   {
      SCIP_EVENTQUEUE* queue;
      SCIP_EVENT* event;
      SCIP_EVENT** oldevents;
      SCIP_EVENT* first;
      SCIP_Longint used;
      int size;
      CALL(SCIPeventqueueCreate(&queue)); CALL(SCIPeventqueueDelay(queue));
      do { CALL(SCIPeventCreateSync(&event,mem)); CALL(SCIPeventqueueAdd(queue,mem,scip->set,NULL,NULL,NULL,scip->eventfilter,&event)); }
      while( queue->nevents < queue->eventssize );
      size = queue->eventssize; oldevents = queue->events; first = queue->events[0];
      if( k == 7 )
      {
         CALL(SCIProwEnsureSize(row,mem,scip->set,1));
         CALL(colEnsureSize(SCIPgetLPCols(scip)[0],mem,scip->set,SCIPgetLPCols(scip)[0]->len+1));
      }
      used = SCIPgetMemUsed(scip);
      if( k == 0 ) CALL(SCIPeventCreateObjChanged(&event,mem,var,SCIPvarGetObj(var),SCIPvarGetObj(var)));
      if( k == 1 ) CALL(SCIPeventCreateLbChanged(&event,mem,var,SCIPvarGetLbLocal(var),SCIPvarGetLbLocal(var)));
      if( k == 2 ) CALL(SCIPeventCreateUbChanged(&event,mem,var,SCIPvarGetUbLocal(var),SCIPvarGetUbLocal(var)));
      if( k == 3 ) CALL(SCIPeventCreateImplAdded(&event,mem,var));
      if( k == 4 ) CALL(SCIPeventCreateRowCoefChanged(&event,mem,row,SCIPgetLPCols(scip)[0],0.0,1.0));
      if( k == 5 ) CALL(SCIPeventCreateRowConstChanged(&event,mem,row,0.0,1.0));
      if( k == 6 ) CALL(SCIPeventCreateRowSideChanged(&event,mem,row,SCIP_SIDETYPE_RIGHT,1.0,2.0));
      reallocfail = 1; realloccalls = 0;
      if( k < 7 )
      {
         CHECK(SCIPeventqueueAdd(queue,mem,scip->set,scip->primal,scip->lp,scip->branchcand,row->eventfilter,&event) == SCIP_NOMEMORY);
         CHECK(event == NULL);
      }
      else CHECK(colAddCoef(SCIPgetLPCols(scip)[0],mem,scip->set,queue,scip->lp,row,1.25,-1) == SCIP_NOMEMORY);
      reallocfail = 0;
      CHECK(realloccalls == 1 && queue->events == oldevents && queue->eventssize == size && queue->nevents == size && queue->events[0] == first);
      CHECK(var->eventqueueindexobj == -1 && var->eventqueueindexlb == -1 && var->eventqueueindexub == -1 && !var->eventqueueimpl);
      CHECK(SCIPgetMemUsed(scip) == used);
      if( k == 7 )
      {
         SCIP_COL* col = SCIPgetLPCols(scip)[0];
         CHECK(row->len == 1 && row->nunlinked == 0 && row->vals[0] == 1.25 && row->sqrnorm == 1.5625);
         CHECK(col->rows[row->linkpos[0]] == row && col->linkpos[row->linkpos[0]] == 0);
         CALL(SCIProwDelCoef(row,mem,scip->set,queue,scip->lp,col));
      }
      if( k == 0 ) CALL(SCIPeventCreateObjChanged(&event,mem,var,SCIPvarGetObj(var),SCIPvarGetObj(var)));
      else if( k == 1 ) CALL(SCIPeventCreateLbChanged(&event,mem,var,SCIPvarGetLbLocal(var),SCIPvarGetLbLocal(var)));
      else if( k == 2 ) CALL(SCIPeventCreateUbChanged(&event,mem,var,SCIPvarGetUbLocal(var),SCIPvarGetUbLocal(var)));
      else if( k == 3 ) CALL(SCIPeventCreateImplAdded(&event,mem,var));
      else CALL(SCIPeventCreateSync(&event,mem));
      CALL(SCIPeventqueueAdd(queue,mem,scip->set,scip->primal,scip->lp,scip->branchcand,scip->eventfilter,&event));
      if( k == 0 ) CHECK(var->eventqueueindexobj == size);
      if( k == 1 ) CHECK(var->eventqueueindexlb == size);
      if( k == 2 ) CHECK(var->eventqueueindexub == size);
      if( k == 3 ) CHECK(var->eventqueueimpl);
      CALL(SCIPeventqueueProcess(queue,mem,scip->set,scip->primal,scip->lp,scip->branchcand,scip->eventfilter));
      CHECK(var->eventqueueindexobj == -1 && var->eventqueueindexlb == -1 && var->eventqueueindexub == -1 && !var->eventqueueimpl);
      CALL(SCIPeventqueueFree(&queue));
   }
   CALL(SCIPdropRowEvent(scip,row,SCIP_EVENTTYPE_ROWCOEFCHANGED,handler,NULL,-1));
   CALL(SCIPreleaseRow(scip,&row));
   puts("PASS delayed queue storage, all variable markers, row events, pending-event disposal and teardown");
}
static void insertionContracts(SCIP* scip)
{
   BMS_BLKMEM* mem = scip->mem->probmem;
   SCIP_VAR* var = newVar(scip);
   SCIP_ROW* row;
   SCIP_COL* col;
   SCIP_Real val = 1.25;
   int oldrows = scip->lp->nrows;
   int k;
   CALL(SCIPvarColumn(var,mem,scip->set,scip->stat,scip->transprob,scip->lp)); col = var->data.col;
   CALL(SCIPcreateEmptyRowUnspec(scip,&row,"paired",-1.0,1.0,FALSE,TRUE,TRUE));
   CALL(SCIPlpAddRow(scip->lp,mem,scip->set,scip->eventqueue,scip->eventfilter,row,0));
   CHECK(row->lppos >= 0 && row->nlocks == 0);
   /* Four successful row preparations followed by a refused column preparation. */
   for( k = 1; k <= 3; ++k )
   {
      SCIP_ROW saved = *row;
      SCIP_COL savedcol = *col;
      SCIP_LP savedlp = *scip->lp;
      int offset = row->len == row->size ? 4 : 0;
      boundary = offset+k; allocations = 0;
      CHECK(rowAddCoef(row,mem,scip->set,scip->eventqueue,scip->lp,col,val,-1) == SCIP_NOMEMORY);
      boundary = 0;
      saved.cols = row->cols; saved.cols_index = row->cols_index; saved.vals = row->vals; saved.linkpos = row->linkpos; saved.size = row->size;
      CHECK(memcmp(row,&saved,sizeof(saved)) == 0 && memcmp(col,&savedcol,sizeof(savedcol)) == 0 && memcmp(scip->lp,&savedlp,sizeof(savedlp)) == 0);
   }
   CALL(rowAddCoef(row,mem,scip->set,scip->eventqueue,scip->lp,col,val,-1));
   CHECK(row->len == 1 && col->len == 1 && row->nunlinked == 0 && col->nunlinked == 0);
   CALL(SCIProwDelCoef(row,mem,scip->set,scip->eventqueue,scip->lp,col));
   CALL(SCIPlpShrinkRows(scip->lp,mem,scip->set,scip->eventqueue,scip->eventfilter,oldrows));
   CALL(SCIPreleaseRow(scip,&row));
   /* Reverse direction uses an authentic column in the current LP. */
   col = SCIPgetLPCols(scip)[0];
   CALL(SCIPcreateEmptyRowUnspec(scip,&row,"reverse",-1.0,1.0,FALSE,TRUE,TRUE));
   for( k = 1; k <= 4; ++k )
   {
      SCIP_COL saved = *col;
      SCIP_ROW savedrow = *row;
      SCIP_LP savedlp = *scip->lp;
      int offset = col->len == col->size ? 3 : 0;
      boundary = offset+k; allocations = 0;
      CHECK(colAddCoef(col,mem,scip->set,scip->eventqueue,scip->lp,row,val,-1) == SCIP_NOMEMORY);
      boundary = 0;
      saved.rows = col->rows; saved.vals = col->vals; saved.linkpos = col->linkpos; saved.size = col->size;
      CHECK(memcmp(col,&saved,sizeof(saved)) == 0 && memcmp(row,&savedrow,sizeof(savedrow)) == 0 && memcmp(scip->lp,&savedlp,sizeof(savedlp)) == 0);
   }
   /* Lock the real row through its native API; invalid input must precede even a reserve. */
   row->modifiable = FALSE; SCIProwLock(row);
   boundary = 1; allocations = 0;
   CHECK(colAddCoef(col,mem,scip->set,scip->eventqueue,scip->lp,row,val,-1) == SCIP_INVALIDDATA && allocations == 0);
   boundary = 0; SCIProwUnlock(row); row->modifiable = TRUE;
   CALL(colAddCoef(col,mem,scip->set,scip->eventqueue,scip->lp,row,val,-1));
   CHECK(row->len == 1 && row->nunlinked == 0);
   CALL(SCIProwDelCoef(row,mem,scip->set,scip->eventqueue,scip->lp,col));
   CALL(SCIPreleaseRow(scip,&row)); CALL(SCIPreleaseVar(scip,&var));
   puts("PASS paired row/column reserve refusal, coherent norms/links/LP state, locked-row rejection, retry and normal release");
}
static void linkContracts(SCIP* scip)
{
   BMS_BLKMEM* mem = scip->mem->probmem;
   SCIP_VAR* vars[2];
   SCIP_COL* cols[2];
   SCIP_ROW* rows[2];
   SCIP_ROW* row;
   SCIP_Real vals[2] = {1.25,2.5};
   int i;
   for( i = 0; i < 2; ++i )
   {
      vars[i] = newVar(scip);
      CALL(SCIPvarColumn(vars[i],mem,scip->set,scip->stat,scip->transprob,scip->lp));
      cols[i] = vars[i]->data.col;
   }
   CALL(SCIProwCreate(&row,mem,scip->set,scip->stat,"partial-row",2,cols,vals,-1.0,1.0,SCIP_ROWORIGINTYPE_UNSPEC,NULL,FALSE,TRUE,TRUE));
   boundary = 4; allocations = 0;
   CHECK(rowLink(row,mem,scip->set,scip->eventqueue,scip->lp) == SCIP_NOMEMORY);
   boundary = 0;
   CHECK(row->nunlinked == 1 && row->linkpos[0] >= 0 && row->linkpos[1] == -1 && cols[0]->len == 1 && cols[1]->len == 0);
   CALL(rowLink(row,mem,scip->set,scip->eventqueue,scip->lp));
   CHECK(row->nunlinked == 0 && cols[0]->len == 1 && cols[1]->len == 1);
   CALL(SCIPreleaseRow(scip,&row));
   CHECK(cols[0]->len == 0 && cols[1]->len == 0);
   for( i = 0; i < 2; ++i ) CALL(SCIPcreateEmptyRowUnspec(scip,&rows[i],"partial-col",-1.0,1.0,FALSE,TRUE,TRUE));
   CALL(SCIPcolFree(&vars[0]->data.col,mem,scip->set,scip->eventqueue,scip->lp));
   CALL(SCIPcolCreate(&vars[0]->data.col,mem,scip->set,scip->stat,vars[0],2,rows,vals,FALSE));
   cols[0] = vars[0]->data.col;
   boundary = 5; allocations = 0;
   CHECK(colLink(cols[0],mem,scip->set,scip->eventqueue,scip->lp) == SCIP_NOMEMORY);
   boundary = 0;
   CHECK(cols[0]->nunlinked == 1 && cols[0]->linkpos[0] >= 0 && cols[0]->linkpos[1] == -1 && rows[0]->len == 1 && rows[1]->len == 0);
   CALL(colLink(cols[0],mem,scip->set,scip->eventqueue,scip->lp));
   CHECK(cols[0]->nunlinked == 0 && rows[0]->len == 1 && rows[1]->len == 1);
   for( i = 0; i < 2; ++i ) CALL(SCIPreleaseVar(scip,&vars[i]));
   CHECK(rows[0]->len == 0 && rows[1]->len == 0);
   for( i = 0; i < 2; ++i ) CALL(SCIPreleaseRow(scip,&rows[i]));
   puts("PASS rowLink/colLink valid partial progress, retry without duplicates and ordinary unlink/free");
}
static void conflictContracts(SCIP* scip)
{
   SCIP_Bool oldgenres;
   SCIP_CONFLICT* conflict = scip->conflict;
   int k;
   CALL(SCIPgetBoolParam(scip,"conflict/usegenres",&oldgenres));
   CALL(SCIPsetBoolParam(scip,"conflict/usegenres",TRUE));
   for( k = 1; k <= 2; ++k )
   {
      SCIP_VAR* var;
      int oldcap;
      CALL(SCIPconflictInit(conflict,scip->set,scip->stat,scip->transprob,SCIP_CONFTYPE_PROPAGATION,FALSE));
      oldcap = conflict->conflictprobnvars;
      CHECK(oldcap > 0);
      conflict->conflictvarslbs[0] = -7.0; conflict->conflictvarsubs[0] = 9.0;
      var = newVar(scip); CALL(SCIPaddVar(scip,var)); CALL(SCIPreleaseVar(scip,&var));
      reallocfail = k; realloccalls = 0;
      CHECK(SCIPconflictInit(conflict,scip->set,scip->stat,scip->transprob,SCIP_CONFTYPE_PROPAGATION,FALSE) == SCIP_NOMEMORY);
      reallocfail = 0;
      CHECK(realloccalls == k && conflict->conflictprobnvars == oldcap && conflict->conflictvarslbs[0] == -7.0 && conflict->conflictvarsubs[0] == 9.0);
      CALL(SCIPconflictInit(conflict,scip->set,scip->stat,scip->transprob,SCIP_CONFTYPE_PROPAGATION,FALSE));
      CHECK(conflict->conflictprobnvars > oldcap);
   }
   CALL(SCIPsetBoolParam(scip,"conflict/usegenres",oldgenres));
   puts("PASS both enabled conflict capacity refusals through real SCIPconflictInit, retained values, propagated error and retry");
}
static void lateMutationContracts(SCIP* scip)
{
   BMS_BLKMEM* mem = scip->mem->probmem;
   SCIP_EVENTHDLR* handler = SCIPfindEventhdlr(scip,"allocation-events");
   int mode;
   for( mode = 0; mode < 6; ++mode )
   {
      SCIP_VAR* var = newVar(scip);
      SCIP_COL* col;
      SCIP_ROW* row;
      SCIP_EVENTQUEUE* queue;
      SCIP_EVENT* event;
      SCIP_RETCODE retcode;
      CALL(SCIPvarColumn(var,mem,scip->set,scip->stat,scip->transprob,scip->lp)); col = var->data.col;
      CALL(SCIPcreateEmptyRowUnspec(scip,&row,"late-mutation",-1.0,1.0,FALSE,TRUE,TRUE));
      CALL(colAddCoef(col,mem,scip->set,scip->eventqueue,scip->lp,row,1.25,-1));
      CALL(colLink(col,mem,scip->set,scip->eventqueue,scip->lp));
      CALL(SCIPcatchRowEvent(scip,row,SCIP_EVENTTYPE_ROWCOEFCHANGED,handler,NULL,NULL));
      CHECK(row->len == 1 && col->len == 1 && row->nunlinked == 0 && col->nunlinked == 0);
      CALL(SCIPeventqueueCreate(&queue)); CALL(SCIPeventqueueDelay(queue));
      do { CALL(SCIPeventCreateSync(&event,mem)); CALL(SCIPeventqueueAdd(queue,mem,scip->set,NULL,NULL,NULL,scip->eventfilter,&event)); }
      while( queue->nevents < queue->eventssize );
      reallocfail = 1; realloccalls = 0;
      if( mode == 0 ) retcode = colUnlink(col,mem,scip->set,queue,scip->lp);
      else if( mode == 1 ) retcode = SCIPcolFree(&var->data.col,mem,scip->set,queue,scip->lp);
      else if( mode == 2 ) retcode = SCIPcolDelCoef(col,mem,scip->set,queue,scip->lp,row);
      else if( mode == 3 ) retcode = SCIPcolChgCoef(col,mem,scip->set,queue,scip->lp,row,2.5);
      else if( mode == 4 ) retcode = SCIPcolIncCoef(col,mem,scip->set,queue,scip->lp,row,1.25);
      else retcode = SCIPcolChgCoef(col,mem,scip->set,queue,scip->lp,row,0.0);
      reallocfail = 0;
      CHECK(retcode == SCIP_NOMEMORY && realloccalls == 1 && var->data.col == col);
      if( mode <= 1 )
      {
         CHECK(row->len == 0 && col->nunlinked == col->len && col->nlprows == 0 && col->linkpos[0] == -1);
         CALL(SCIPcolFree(&var->data.col,mem,scip->set,queue,scip->lp));
         CHECK(var->data.col == NULL);
         /* Direct native column-free coverage; restore a column for normal variable release. */
         CALL(SCIPcolCreate(&var->data.col,mem,scip->set,scip->stat,var,0,NULL,NULL,FALSE));
      }
      else if( mode == 2 || mode == 5 )
         CHECK(row->len == 0 && col->len == 0 && row->nunlinked == 0 && col->nunlinked == 0 && row->sqrnorm == 0.0);
      else
      {
         CHECK(row->len == 1 && col->len == 1 && row->vals[0] == 2.5 && col->vals[0] == 2.5);
         CHECK(row->linkpos[0] == 0 && col->linkpos[0] == 0 && row->nunlinked == 0 && col->nunlinked == 0);
      }
      CALL(SCIPeventqueueProcess(queue,mem,scip->set,scip->primal,scip->lp,scip->branchcand,scip->eventfilter));
      CALL(SCIPeventqueueFree(&queue));
      CALL(SCIPdropRowEvent(scip,row,SCIP_EVENTTYPE_ROWCOEFCHANGED,handler,NULL,-1));
      CALL(SCIPreleaseVar(scip,&var)); CALL(SCIPreleaseRow(scip,&row));
   }
   /* A refused unlink of an actual LP row must also repair the surviving LP prefix. */
   {
      SCIP_VAR* var = newVar(scip);
      SCIP_COL* col;
      SCIP_ROW* rows[2];
      SCIP_EVENTQUEUE* queue;
      SCIP_EVENT* event;
      int oldnrows = scip->lp->nrows;
      int i;
      CALL(SCIPvarColumn(var,mem,scip->set,scip->stat,scip->transprob,scip->lp)); col = var->data.col;
      for( i = 0; i < 2; ++i )
      {
         CALL(SCIPcreateEmptyRowUnspec(scip,&rows[i],"unlink-prefix",-2.0,2.0,FALSE,TRUE,TRUE));
         CALL(SCIPlpAddRow(scip->lp,mem,scip->set,scip->eventqueue,scip->eventfilter,rows[i],0));
         CALL(colAddCoef(col,mem,scip->set,scip->eventqueue,scip->lp,rows[i],1.25,-1));
      }
      CALL(colLink(col,mem,scip->set,scip->eventqueue,scip->lp));
      for( i = 0; i < 2; ++i ) CALL(SCIPcatchRowEvent(scip,rows[i],SCIP_EVENTTYPE_ROWCOEFCHANGED,handler,NULL,NULL));
      CHECK(col->nlprows == 2 && col->nunlinked == 0);
      CALL(SCIPeventqueueCreate(&queue)); CALL(SCIPeventqueueDelay(queue));
      do { CALL(SCIPeventCreateSync(&event,mem)); CALL(SCIPeventqueueAdd(queue,mem,scip->set,NULL,NULL,NULL,scip->eventfilter,&event)); }
      while( queue->nevents < queue->eventssize );
      reallocfail = 1; realloccalls = 0;
      CHECK(colUnlink(col,mem,scip->set,queue,scip->lp) == SCIP_NOMEMORY); reallocfail = 0;
      CHECK(rows[0]->len == 0 && rows[1]->len == 1 && col->nlprows == 1 && col->nunlinked == 1);
      CHECK(col->rows[0] == rows[1] && col->linkpos[0] == 0 && rows[1]->linkpos[0] == 0 && col->linkpos[1] == -1);
      CALL(colUnlink(col,mem,scip->set,queue,scip->lp));
      CHECK(col->nlprows == 0 && col->nunlinked == col->len && rows[1]->len == 0);
      CALL(SCIPeventqueueProcess(queue,mem,scip->set,scip->primal,scip->lp,scip->branchcand,scip->eventfilter)); CALL(SCIPeventqueueFree(&queue));
      for( i = 0; i < 2; ++i ) CALL(SCIPdropRowEvent(scip,rows[i],SCIP_EVENTTYPE_ROWCOEFCHANGED,handler,NULL,-1));
      CALL(SCIPlpShrinkRows(scip->lp,mem,scip->set,scip->eventqueue,scip->eventfilter,oldnrows));
      CALL(SCIPreleaseVar(scip,&var));
      for( i = 0; i < 2; ++i ) CALL(SCIPreleaseRow(scip,&rows[i]));
   }
   /* All paired existing-coefficient APIs preserve both owners on locked-row refusal. */
   {
      SCIP_VAR* var = newVar(scip);
      SCIP_ROW* row;
      SCIP_COL* col;
      SCIP_ROW oldrow;
      SCIP_COL oldcol;
      CALL(SCIPvarColumn(var,mem,scip->set,scip->stat,scip->transprob,scip->lp)); col = var->data.col;
      CALL(SCIPcreateEmptyRowUnspec(scip,&row,"locked-mutation",-1.0,1.0,FALSE,TRUE,TRUE));
      CALL(colAddCoef(col,mem,scip->set,scip->eventqueue,scip->lp,row,1.25,-1)); CALL(colLink(col,mem,scip->set,scip->eventqueue,scip->lp));
      row->modifiable = FALSE; SCIProwLock(row); oldrow = *row; oldcol = *col;
      CHECK(SCIPcolDelCoef(col,mem,scip->set,scip->eventqueue,scip->lp,row) == SCIP_INVALIDDATA);
      CHECK(SCIPcolChgCoef(col,mem,scip->set,scip->eventqueue,scip->lp,row,2.5) == SCIP_INVALIDDATA);
      CHECK(SCIPcolIncCoef(col,mem,scip->set,scip->eventqueue,scip->lp,row,1.25) == SCIP_INVALIDDATA);
      CHECK(SCIProwDelCoef(row,mem,scip->set,scip->eventqueue,scip->lp,col) == SCIP_INVALIDDATA);
      CHECK(SCIProwChgCoef(row,mem,scip->set,scip->eventqueue,scip->lp,col,2.5) == SCIP_INVALIDDATA);
      CHECK(SCIProwIncCoef(row,mem,scip->set,scip->eventqueue,scip->lp,col,1.25) == SCIP_INVALIDDATA);
      CHECK(memcmp(row,&oldrow,sizeof(oldrow)) == 0 && memcmp(col,&oldcol,sizeof(oldcol)) == 0 && row->vals[0] == 1.25 && col->vals[0] == 1.25);
      SCIProwUnlock(row); row->modifiable = TRUE;
      CALL(SCIPreleaseVar(scip,&var)); CALL(SCIPreleaseRow(scip,&row));
   }
   puts("PASS delayed refusal on column unlink/free/delete/change/increment/zero, retained ownership, coherent pairs, retry and locked-row preflight");
}
static int tested;
static SCIP_DECL_EVENTEXEC(checkRows)
{
   int oldinit; SCIP_Real oldgrow;
   if( tested ) return SCIP_OKAY;
   tested = 1;
   CALL(SCIPgetIntParam(scip,"memory/arraygrowinit",&oldinit));
   CALL(SCIPgetRealParam(scip,"memory/arraygrowfac",&oldgrow));
   CALL(SCIPsetIntParam(scip,"memory/arraygrowinit",1));
   CALL(SCIPsetRealParam(scip,"memory/arraygrowfac",1.0));
   columnContracts(scip); conflictContracts(scip); reserveContracts(scip); insertionContracts(scip); linkContracts(scip); queueContracts(scip); lateMutationContracts(scip);
   CALL(SCIPsetIntParam(scip,"memory/arraygrowinit",oldinit));
   CALL(SCIPsetRealParam(scip,"memory/arraygrowfac",oldgrow));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT(initEvent)
{
   SCIP_CALL( SCIPcatchEvent(scip,SCIP_EVENTTYPE_FIRSTLPSOLVED,eventhdlr,NULL,NULL) );
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(exitEvent)
{
   SCIP_CALL( SCIPdropEvent(scip,SCIP_EVENTTYPE_FIRSTLPSOLVED,eventhdlr,NULL,-1) );
   return SCIP_OKAY;
}
static void runTest(void)
{
   SCIP* scip;
   SCIP_EVENTHDLR* handler;
   SCIP_VAR* vars[3];
   SCIP_CONS* cons;
   SCIP_Real vals[3] = {2.0,3.0,4.0};
   int i;
   CALL(SCIPcreate(&scip));
   CALL(SCIPincludeDefaultPlugins(scip));
   CALL(SCIPcreateProbBasic(scip,"rowallocation"));
   CALL(SCIPincludeEventhdlrBasic(scip,&handler,"allocation-events","queue ownership",ignoreEvent,NULL));
   CALL(SCIPincludeEventhdlrBasic(scip,&handler,"rowcheck","native ownership",checkRows,NULL));
   CALL(SCIPsetEventhdlrInit(scip,handler,initEvent));
   CALL(SCIPsetEventhdlrExit(scip,handler,exitEvent));
   CALL(SCIPsetPresolving(scip,SCIP_PARAMSETTING_OFF,TRUE));
   CALL(SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE));
   CALL(SCIPsetIntParam(scip,"lp/threads",1));
   CALL(SCIPsetIntParam(scip,"parallel/maxnthreads",1));
   for( i = 0; i < 3; ++i )
   {
      char name[16];
      (void) SCIPsnprintf(name,sizeof(name),"x%d",i);
      CALL(SCIPcreateVarBasic(scip,&vars[i],name,0.0,1.0,-1.0,SCIP_VARTYPE_CONTINUOUS));
      CALL(SCIPaddVar(scip,vars[i]));
   }
   CALL(SCIPcreateConsBasicLinear(scip,&cons,"capacity",3,vars,vals,-SCIPinfinity(scip),4.5));
   CALL(SCIPaddCons(scip,cons));
   CALL(SCIPreleaseCons(scip,&cons));
   for( i = 0; i < 3; ++i )
      CALL(SCIPreleaseVar(scip,&vars[i]));
   CALL(SCIPsolve(scip));
   CHECK(tested && SCIPgetStatus(scip) == SCIP_STATUS_OPTIMAL);
   CALL(SCIPfree(&scip));
   CHECK(BMSgetMemoryUsed_call() == 0);
   puts("PASS ordinary LP continuation and complete zero-memory teardown");
}
#ifdef LPALLOCATION_STANDALONE
int main(void) { runTest(); return 0; }
#else
#include "include/scip_test.h"
Test(lpallocation, ownership) { runTest(); }
#endif
