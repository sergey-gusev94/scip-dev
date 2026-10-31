/* Licensed under the Apache License, Version 2.0. */
/** Conservative capacity publication in directly affected regular-memory callers. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/struct_scip.h"
#include "scip/struct_mem.h"
#include "scip/struct_set.h"
#include "scip/struct_paramset.h"
#include "scip/paramset.h"
#include "scip/set.h"
#include "scip/misc.c"
#include "scip/nodesel.c"
#include <stdlib.h>
#include <stdio.h>
static int boundary;
static int calls;
extern void* __real_realloc(void*, size_t);
void* __wrap_realloc(void* ptr, size_t size)
{
   if( boundary > 0 && ++calls == boundary ) return NULL;
   return __real_realloc(ptr,size);
}
#define CHECK(x) do { if( !(x) ) { fprintf(stderr,"callercapacity:%d: %s\n",__LINE__,#x); abort(); } } while(0)
#define CALL(x) CHECK((x) == SCIP_OKAY)
static SCIP_DECL_SORTPTRCOMP(compareInts) { return *(int*)elem1 - *(int*)elem2; }
static void queues(SCIP* scip)
{
   SCIP_QUEUE* q;
   SCIP_PQUEUE* pq;
   int values[2] = {1,2};
   int k;
   CALL(SCIPqueueCreate(&q,1,1.0)); CALL(SCIPqueueInsert(q,&values[0]));
   { SCIP_QUEUE saved = *q; boundary = 1; calls = 0;
      CHECK(SCIPqueueInsert(q,&values[1]) == SCIP_NOMEMORY); boundary = 0;
      CHECK(memcmp(q,&saved,sizeof(saved)) == 0 && SCIPqueueFirst(q) == &values[0]); }
   CALL(SCIPqueueInsert(q,&values[1])); CHECK(SCIPqueueRemove(q) == &values[0] && SCIPqueueRemove(q) == &values[1]); SCIPqueueFree(&q);
   CALL(SCIPpqueueCreate(&pq,1,1.0,compareInts,NULL)); CALL(SCIPpqueueInsert(pq,&values[0]));
   { SCIP_PQUEUE saved = *pq; boundary = 1; calls = 0;
      CHECK(SCIPpqueueInsert(pq,&values[1]) == SCIP_NOMEMORY); boundary = 0;
      CHECK(memcmp(pq,&saved,sizeof(saved)) == 0 && SCIPpqueueFirst(pq) == &values[0]); }
   CALL(SCIPpqueueInsert(pq,&values[1])); CHECK(SCIPpqueueRemove(pq) == &values[0]); SCIPpqueueFree(&pq);
   for( k = 1; k <= 3; ++k )
   {
      SCIP_NODEPQ* npq;
      CALL(SCIPnodepqCreate(&npq,scip->set,NULL)); CALL(nodepqResize(npq,scip->set,1));
      { int oldsize = npq->size; boundary = k; calls = 0;
         CHECK(nodepqResize(npq,scip->set,oldsize+1) == SCIP_NOMEMORY); boundary = 0;
         CHECK(calls == k && npq->size == oldsize && npq->len == 0); }
      CALL(nodepqResize(npq,scip->set,npq->size+1)); SCIPnodepqDestroy(&npq);
   }
   for( k = 1; k <= 2; ++k )
   {
      SCIP_PROFILE* profile;
      CALL(SCIPprofileCreate(&profile,10));
      { int oldsize = profile->arraysize; int oldlen = profile->ntimepoints; int first = profile->timepoints[0]; int load = profile->loads[0];
         boundary = k; calls = 0; CHECK(ensureProfileSize(profile,oldsize+1) == SCIP_NOMEMORY); boundary = 0;
         CHECK(calls == k && profile->arraysize == oldsize && profile->ntimepoints == oldlen && profile->timepoints[0] == first && profile->loads[0] == load); }
      CALL(ensureProfileSize(profile,profile->arraysize+1)); SCIPprofileFree(&profile);
   }
}
static SCIP_RETCODE addParam(SCIP_PARAMSET* ps, SCIP* scip, int type, const char* name)
{
   BMS_BLKMEM* mem = scip->mem->probmem;
   switch( type )
   {
   case 0: return SCIPparamsetAddBool(ps,scip->messagehdlr,mem,name,"test",NULL,FALSE,FALSE,NULL,NULL);
   case 1: return SCIPparamsetAddInt(ps,scip->messagehdlr,mem,name,"test",NULL,FALSE,0,0,1,NULL,NULL);
   case 2: return SCIPparamsetAddLongint(ps,scip->messagehdlr,mem,name,"test",NULL,FALSE,0,0,1,NULL,NULL);
   case 3: return SCIPparamsetAddReal(ps,scip->messagehdlr,mem,name,"test",NULL,FALSE,0.0,0.0,1.0,NULL,NULL);
   case 4: return SCIPparamsetAddChar(ps,scip->messagehdlr,mem,name,"test",NULL,FALSE,'a',"ab",NULL,NULL);
   default: return SCIPparamsetAddString(ps,scip->messagehdlr,mem,name,"test",NULL,FALSE,"a",NULL,NULL);
   }
}
static void parameters(SCIP* scip)
{
   int type;
   for( type = 0; type < 6; ++type )
   {
      SCIP_PARAMSET* ps;
      SCIP_PARAM* old;
      SCIP_Longint used;
      CALL(SCIPparamsetCreate(&ps,scip->mem->probmem)); used = SCIPgetMemUsed(scip);
      boundary = 1; calls = 0; CHECK(addParam(ps,scip,type,"fault") == SCIP_NOMEMORY); boundary = 0;
      CHECK(calls == 1 && ps->paramssize == 0 && ps->nparams == 0 && ps->params == NULL && SCIPgetMemUsed(scip) == used);
      CHECK(SCIPparamsetGetParam(ps,"fault") == NULL);
      CALL(addParam(ps,scip,type,"fault")); old = ps->params[0]; used = SCIPgetMemUsed(scip);
      boundary = 1; calls = 0; CHECK(addParam(ps,scip,type,"growth") == SCIP_NOMEMORY); boundary = 0;
      CHECK(ps->paramssize == 1 && ps->nparams == 1 && ps->params[0] == old && SCIPparamsetGetParam(ps,"growth") == NULL && SCIPgetMemUsed(scip) == used);
      CALL(addParam(ps,scip,type,"growth")); SCIPparamsetFree(&ps,scip->mem->probmem);
   }
}
static void registry(SCIP* scip)
{
   int k;
   for( k = 1; k <= 4; ++k )
   {
      /* Isolated native registry storage, borrowing one uninitialized real plugin. */
      SCIP_SET scratch = *scip->set;
      SCIP_CONSHDLR* handler = SCIPfindConshdlr(scip,"linear");
      scratch.nconshdlrs = 0; scratch.conshdlrssize = 0;
      scratch.conshdlrs = NULL; scratch.conshdlrs_sepa = NULL; scratch.conshdlrs_enfo = NULL; scratch.conshdlrs_include = NULL;
      boundary = k; calls = 0; CHECK(SCIPsetIncludeConshdlr(&scratch,handler) == SCIP_NOMEMORY); boundary = 0;
      CHECK(calls == k && scratch.nconshdlrs == 0 && scratch.conshdlrssize == 0);
      CALL(SCIPsetIncludeConshdlr(&scratch,handler)); CHECK(scratch.nconshdlrs == 1 && scratch.conshdlrs[0] == handler);
      BMSfreeMemoryArray(&scratch.conshdlrs); BMSfreeMemoryArray(&scratch.conshdlrs_sepa); BMSfreeMemoryArray(&scratch.conshdlrs_enfo); BMSfreeMemoryArray(&scratch.conshdlrs_include);
   }
}
static void runTest(void)
{
   SCIP* scip;
   CALL(SCIPcreate(&scip)); CALL(SCIPincludeDefaultPlugins(scip));
   queues(scip); parameters(scip); registry(scip);
   CALL(SCIPfree(&scip)); CHECK(BMSgetMemoryUsed_call() == 0);
   puts("PASS queue/profile/node queue, six parameter kinds and registry reserve refusal, conservative capacities, cleanup and retry");
}
#ifdef CALLERCAPACITY_STANDALONE
int main(void) { runTest(); return 0; }
#else
#include "include/scip_test.h"
Test(callercapacity, ownership) { runTest(); }
#endif
