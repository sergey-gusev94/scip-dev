/* Licensed under the Apache License, Version 2.0. */
/* Link the native set/scip_presol owners and BMS with --wrap=realloc and
 * --wrap=SCIPpresolCreate. No constructor or registry operation is mocked. */
#include "scip/scip.h"
#include "scip/struct_scip.h"
#include "scip/struct_set.h"
#include "scip/struct_presol.h"
#include "scip/presol.h"
#include "scip/set.h"
#include "scip/primal.h"
#include "scip/struct_sol.h"
#include "scip/struct_primal.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define CHECK(x) do { if(!(x)) { fprintf(stderr,"presolreservation:%d: %s\n",__LINE__,#x); abort(); } } while(0)
#define CALL(x) CHECK((x)==SCIP_OKAY)
static int armed, failed, creates, destroyed, matching, solmode;
/* Track libc allocations reached by the linked native core. This avoids the
 * Release BMSgetMemoryUsed() constant; it does not track external C++ libraries. */
static void* owned[65536];
static size_t nowned;
static void remember(void* p) { if(p) { CHECK(nowned<65536); owned[nowned++]=p; } }
static void forget(void* p) { size_t i; for(i=0;i<nowned;++i) if(owned[i]==p) { owned[i]=owned[--nowned]; break; } }
extern void* __real_malloc(size_t);
extern void* __real_calloc(size_t,size_t);
extern void __real_free(void*);
void* __wrap_malloc(size_t n) { void* p=__real_malloc(n); remember(p); return p; }
void* __wrap_calloc(size_t n,size_t z) { void* p=__real_calloc(n,z); remember(p); return p; }
void __wrap_free(void* p) { forget(p); __real_free(p); }
static SCIP_PRESOL* completed;
extern void* __real_realloc(void*,size_t);
void* __wrap_realloc(void* p,size_t n)
{
   if(armed && matching) { armed=0; ++failed; return NULL; }
   { void* q=__real_realloc(p,n); if(q) { forget(p); remember(q); } return q; }
}
extern void* __real_BMSreallocMemoryArray_call(void*,size_t,size_t,const char*,int);
void* __wrap_BMSreallocMemoryArray_call(void* p,size_t n,size_t z,const char* file,int line)
{
   void* result;
   matching=strstr(file,solmode ? "/primal.c" : "/set.c")!=NULL;
   result=__real_BMSreallocMemoryArray_call(p,n,z,file,line);
   matching=0;
   return result;
}
SCIP_RETCODE __real_SCIPpresolCreate(SCIP_PRESOL**,SCIP_SET*,SCIP_MESSAGEHDLR*,BMS_BLKMEM*,const char*,const char*,int,int,SCIP_PRESOLTIMING,
 SCIP_DECL_PRESOLCOPY((*)),SCIP_DECL_PRESOLFREE((*)),SCIP_DECL_PRESOLINIT((*)),SCIP_DECL_PRESOLEXIT((*)),SCIP_DECL_PRESOLINITPRE((*)),SCIP_DECL_PRESOLEXITPRE((*)),SCIP_DECL_PRESOLEXEC((*)),SCIP_PRESOLDATA*);
SCIP_RETCODE __wrap_SCIPpresolCreate(SCIP_PRESOL** p,SCIP_SET* s,SCIP_MESSAGEHDLR* m,BMS_BLKMEM* b,const char* n,const char* d,int pr,int r,SCIP_PRESOLTIMING t,
 SCIP_DECL_PRESOLCOPY((*cp)),SCIP_DECL_PRESOLFREE((*fr)),SCIP_DECL_PRESOLINIT((*in)),SCIP_DECL_PRESOLEXIT((*ex)),SCIP_DECL_PRESOLINITPRE((*ip)),SCIP_DECL_PRESOLEXITPRE((*ep)),SCIP_DECL_PRESOLEXEC((*run)),SCIP_PRESOLDATA* data)
{
   SCIP_RETCODE ret; ++creates;
   ret=__real_SCIPpresolCreate(p,s,m,b,n,d,pr,r,t,cp,fr,in,ex,ip,ep,run,data);
   if(ret==SCIP_OKAY) completed=*p;
   return ret;
}
static SCIP_DECL_PRESOLEXEC(execTest) { *result=SCIP_DIDNOTRUN; return SCIP_OKAY; }
static SCIP_DECL_PRESOLFREE(freeTest) { ++destroyed; return SCIP_OKAY; }
static SCIP_RETCODE include(SCIP* s,SCIP_PRESOL** p,const char* name,int full,SCIP_PRESOLDATA* data)
{
   if(full) return SCIPincludePresol(s,name,"reservation test",0,1,SCIP_PRESOLTIMING_FAST,NULL,freeTest,NULL,NULL,NULL,NULL,execTest,data);
   return SCIPincludePresolBasic(s,p,name,"reservation test",0,1,SCIP_PRESOLTIMING_FAST,execTest,data);
}
static void run(int full,int populated,int parent)
{
   SCIP* s; SCIP_SET saved; SCIP_PRESOL* output; SCIP_PRESOL* sentinel;
   SCIP_PARAM** params; SCIP_PARAM** oldparams; size_t before; int nparams,i,token=2718; char name[64];
   CALL(SCIPcreate(&s));
   if(populated) {
      CALL(include(s,NULL,"existing",1,NULL));
      for(i=1;s->set->npresols<s->set->presolssize;++i) { snprintf(name,sizeof(name),"existing%d",i); CALL(include(s,NULL,name,1,NULL)); }
   }
   saved=*s->set; nparams=SCIPgetNParams(s); params=SCIPgetParams(s);
   oldparams=malloc((size_t)nparams*sizeof(*oldparams)); memcpy(oldparams,params,(size_t)nparams*sizeof(*oldparams));
   before=nowned; sentinel=(SCIP_PRESOL*)&token; output=sentinel; creates=failed=destroyed=0; completed=NULL; armed=1;
   CHECK(include(s,&output,"fault",full,(SCIP_PRESOLDATA*)&token)==SCIP_NOMEMORY);
   armed=0;
   CHECK(failed==1 && token==2718 && output==sentinel);
   CHECK(s->set->presols==saved.presols && s->set->npresols==saved.npresols && s->set->presolssize==saved.presolssize);
   CHECK(s->set->presolssorted==saved.presolssorted && s->set->presolsnamesorted==saved.presolsnamesorted);
   for(i=0;i<saved.npresols;++i) CHECK(s->set->presols[i]!=NULL);
   if(parent) {
      CHECK(creates==1 && completed!=NULL && destroyed==0 && nowned>before);
      CHECK(SCIPgetNParams(s)==nparams+3 && SCIPfindPresol(s,"fault")==NULL);
      CHECK(SCIPgetParam(s,"presolving/fault/priority")!=NULL);
      printf("PARENT LEAK observed: full=%d populated=%d complete presolver=%p unpublished; 3 dangling-backed parameters; output unchanged\n",full,populated,(void*)completed);
      /* Test-owned recovery: register the completed object before teardown.
       * Never free it while its parameter pointers remain registered. */
      CALL(SCIPsetIncludePresol(s->set,completed));
   } else {
      CHECK(creates==0 && destroyed==0 && completed==NULL && nowned==before);
      CHECK(SCIPgetNParams(s)==nparams && SCIPgetParams(s)==params);
      CHECK(memcmp(oldparams,params,(size_t)nparams*sizeof(*params))==0);
      CHECK(SCIPgetParam(s,"presolving/fault/priority")==NULL);
      CALL(include(s,&output,"fault",full,(SCIP_PRESOLDATA*)&token));
      CHECK(SCIPfindPresol(s,"fault")!=NULL && creates==1);
      if(!full) { CHECK(output==SCIPfindPresol(s,"fault")); CALL(SCIPsetPresolFree(s,output,freeTest)); }
      CHECK(SCIPpresolGetData(SCIPfindPresol(s,"fault"))==(SCIP_PRESOLDATA*)&token);
      printf("PASS reserve before constructor: full=%d populated=%d; unchanged params/data/output; retry\n",full,populated);
   }
   free(oldparams); CALL(SCIPfree(&s));
   if(!parent || full) CHECK(destroyed>=1);
   CHECK(nowned==0);
}
static void incompleteConstructor(void)
{
   SCIP* s; SCIP_SOL* sol=NULL;
   CALL(SCIPcreate(&s)); CALL(SCIPcreateProbBasic(s,"incomplete constructor"));
   CHECK(s->origprimal->nexistingsols==0 && s->origprimal->existingsolssize==0);
   solmode=1; armed=1; failed=0;
   CHECK(SCIPcreateOrigSol(s,&sol,NULL)==SCIP_NOMEMORY);
   armed=0; solmode=0;
   CHECK(failed==1 && sol!=NULL && sol->primalindex==-1);
   CHECK(s->origprimal->nexistingsols==0);
   puts("PASS native constructor registration failure: nonnull incomplete solution, primalindex=-1; NO public free before recovery");
   /* Disclosed test-owned recovery completes the missing registration before
    * calling the public destructor. This is not native constructor rollback. */
   CALL(SCIPprimalSolCreated(s->origprimal,s->set,sol));
   CALL(SCIPfreeSol(s,&sol));
   CHECK(s->origprimal->nexistingsols==0);
   CALL(SCIPcreateOrigSol(s,&sol,NULL)); CALL(SCIPfreeSol(s,&sol));
   CALL(SCIPfree(&s)); CHECK(nowned==0);
}
int main(int argc,char** argv)
{
   int f,p; int parent=argc==2 && strcmp(argv[1],"--parent")==0;
   for(f=0;f<2;++f) for(p=0;p<2;++p) run(f,p,parent);
   incompleteConstructor();
   return 0;
}
