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
#include "scip/lp.c"
#undef SCIPeventfilterCreate

#define CHECK(x) do { if( !(x) ) { fprintf(stderr,"rowallocation:%d: %s\n",__LINE__,#x); abort(); } } while(0)
#define CALL(x) CHECK((x) == SCIP_OKAY)

static int tested;
static SCIP_DECL_EVENTEXEC(checkRows)
{
   SCIP_COL* cols[3];
   SCIP_Real vals[3] = {1.25, -2.5, 3.75};
   SCIP_CONS* cons;
   void* origins[5];
   SCIP_ROWORIGINTYPE types[5] = {SCIP_ROWORIGINTYPE_UNSPEC, SCIP_ROWORIGINTYPE_CONS,
      SCIP_ROWORIGINTYPE_CONSHDLR, SCIP_ROWORIGINTYPE_SEPA, SCIP_ROWORIGINTYPE_REOPT};
   int oldinit;
   SCIP_Real oldgrow;
   int n;
   int origin;
   int k;
   int i;
   if( tested )
      return SCIP_OKAY;
   tested = 1;
   CHECK(SCIPgetNLPCols(scip) >= 3);
   for( i = 0; i < 3; ++i )
      cols[i] = SCIPgetLPCols(scip)[i];
   cons = SCIPgetConss(scip)[0];
   origins[0] = NULL;
   origins[1] = cons;
   origins[2] = SCIPfindConshdlr(scip,"linear");
   origins[3] = SCIPfindSepa(scip,"gomory");
   origins[4] = NULL;
   CHECK(origins[2] != NULL && origins[3] != NULL);
   CALL(SCIPgetIntParam(scip,"memory/arraygrowinit",&oldinit));
   CALL(SCIPgetRealParam(scip,"memory/arraygrowfac",&oldgrow));
   CALL(SCIPsetIntParam(scip,"memory/arraygrowinit",1));
   CALL(SCIPsetRealParam(scip,"memory/arraygrowfac",1.0));
   for( origin = 0; origin < 5; ++origin )
   {
      for( n = 0; n <= 3; n += 3 )
      {
         for( k = 1; k <= (n == 0 ? 3 : 7); ++k )
         {
            SCIP_ROW* row = NULL;
            SCIP_COL beforecols[3];
            SCIP_Longint before = SCIPgetMemUsed(scip);
            int uses = cons->nuses;
            for( i = 0; i < 3; ++i )
               beforecols[i] = *cols[i];
            allocations = 0;
            boundary = k;
            CHECK(SCIProwCreate(&row,scip->mem->probmem,scip->set,scip->stat,"fault",n,
                  cols,vals,-3.0,4.0,types[origin],origins[origin],FALSE,TRUE,TRUE) == SCIP_NOMEMORY);
            boundary = 0;
            CHECK(allocations == k && row == NULL && cons->nuses == uses);
            CHECK(SCIPgetMemUsed(scip) == before);
            for( i = 0; i < 3; ++i )
               CHECK(memcmp(cols[i],&beforecols[i],sizeof(*cols[i])) == 0);
            printf("factory origin=%d len=%d boundary=%d memory_delta=0 output=NULL\n",origin,n,k);
         }
         {
            SCIP_ROW* row = NULL;
            int uses = cons->nuses;
            CALL(SCIProwCreate(&row,scip->mem->probmem,scip->set,scip->stat,"healthy",n,
                  cols,vals,-3.0,4.0,types[origin],origins[origin],FALSE,TRUE,TRUE));
            CHECK(row->len == n && row->size == n && row->nuses == 1 && row->nunlinked == n);
            CHECK(row->lhs == -3.0 && row->rhs == 4.0 && row->constant == 0.0);
            CHECK(!row->local && row->modifiable && row->removable && row->integral == (n == 0));
            CHECK(row->eventfilter != NULL && row->origintype == types[origin] && row->origin == origins[origin]);
            CHECK(cons->nuses == uses + (origin == 1));
            for( i = 0; i < n; ++i )
               CHECK(row->cols[i] == cols[i] && row->cols_index[i] == cols[i]->index
                  && row->vals[i] == vals[i] && row->linkpos[i] == -1);
            CHECK(row->sqrnorm == (n == 0 ? 0.0 : 21.875));
            CALL(SCIPreleaseRow(scip,&row));
            CHECK(row == NULL && cons->nuses == uses);
         }
      }
   }
   /* Test empty, unlinked nonempty, and an actual linked live LP row. */
   for( n = 0; n < 3; ++n )
   {
      SCIP_ROW* row = NULL;
      SCIP_ROW before;
      SCIP_COL beforecols[3];
      SCIP_COL* savedcols[3];
      SCIP_Real savedvals[3];
      int savedindex[3];
      int savedlink[3];
      int want;
      int len;
      if( n == 2 )
      {
         row = SCIPgetLPRows(scip)[0];
         CALL(SCIPcaptureRow(scip,row));
      }
      else
         CALL(SCIProwCreate(&row,scip->mem->probmem,scip->set,scip->stat,"growth",n == 0 ? 0 : 3,
               cols,vals,-3.0,4.0,SCIP_ROWORIGINTYPE_UNSPEC,NULL,FALSE,TRUE,TRUE));
      len = row->len;
      CHECK(len <= 3);
      before = *row;
      for( i = 0; i < len; ++i )
      {
         savedcols[i] = row->cols[i];
         savedvals[i] = row->vals[i];
         savedindex[i] = row->cols_index[i];
         savedlink[i] = row->linkpos[i];
         beforecols[i] = *row->cols[i];
      }
      want = row->size + 1;
      for( k = 1; k <= 4; ++k )
      {
         SCIP_Longint mem = SCIPgetMemUsed(scip);
         boundary = k;
         allocations = 0;
         CHECK(SCIProwEnsureSize(row,scip->mem->probmem,scip->set,want) == SCIP_NOMEMORY);
         boundary = 0;
         CHECK(allocations == k && SCIPgetMemUsed(scip) == mem);
         CHECK(memcmp(row,&before,sizeof(before)) == 0);
         for( i = 0; i < len; ++i )
         {
            CHECK(row->cols[i] == savedcols[i] && row->vals[i] == savedvals[i]
               && row->cols_index[i] == savedindex[i] && row->linkpos[i] == savedlink[i]);
            CHECK(memcmp(row->cols[i],&beforecols[i],sizeof(beforecols[i])) == 0);
         }
         printf("growth state=%d boundary=%d memory_delta=0 old_state_unchanged\n",n,k);
      }
      CALL(SCIProwEnsureSize(row,scip->mem->probmem,scip->set,want));
      CHECK(row->size >= want && row->len == len && row->lppos == before.lppos);
      for( i = 0; i < len; ++i )
         CHECK(row->cols[i] == savedcols[i] && row->vals[i] == savedvals[i]
            && row->cols_index[i] == savedindex[i] && row->linkpos[i] == savedlink[i]);
      {
         SCIP_ROW after = *row;
         before.cols = after.cols;
         before.cols_index = after.cols_index;
         before.vals = after.vals;
         before.linkpos = after.linkpos;
         before.size = after.size;
         CHECK(memcmp(&after,&before,sizeof(before)) == 0);
      }
      boundary = 1;
      allocations = 0;
      CALL(SCIProwEnsureSize(row,scip->mem->probmem,scip->set,want));
      CHECK(allocations == 0);
      boundary = 0;
      if( n == 0 )
      {
         CALL(SCIPaddVarToRow(scip,row,SCIPcolGetVar(cols[0]),1.25));
         CALL(SCIPaddVarToRow(scip,row,SCIPcolGetVar(cols[1]),-2.5));
         CHECK(row->len == 2);
      }
      CALL(SCIPreleaseRow(scip,&row));
   }
   CALL(SCIPsetIntParam(scip,"memory/arraygrowinit",oldinit));
   CALL(SCIPsetRealParam(scip,"memory/arraygrowfac",oldgrow));
   puts("PASS row factory and growth ownership; native defaults restored");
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
#ifdef ROWALLOCATION_STANDALONE
int main(void) { runTest(); return 0; }
#else
#include "include/scip_test.h"
Test(rowallocation, ownership) { runTest(); }
#endif
