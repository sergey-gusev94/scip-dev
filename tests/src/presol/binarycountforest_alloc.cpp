/* Licensed under the Apache License, Version 2.0. */
/* Compile with -O0 -fno-inline -finstrument-functions. Production is included
 * unchanged; the hook observes real function boundaries and refuses operator new.
 * Rational binary 0/1 conversion has no heap allocation in this toolchain. That
 * boundary uses one explicitly test-owned allocation at convert_to entry. */
#include <new>
#include <cstdlib>
#include <cstdio>
#include <cstring>
#define NI __attribute__((no_instrument_function))
static void* targets[6];
static int phase, wanted, depth, active, hits, fixingcalls, nativefailure;
static int prior[2048];
static void* frames[2048];
static void* tracked[65536];
static size_t live;
static NI void check(bool b,const char* expression,int line)
{ if(!b) { std::fprintf(stderr,"binarycountforest_alloc:%d: %s\n",line,expression); std::abort(); } }
#define CHECK(x) check((x),#x,__LINE__)
#define CALL(x) CHECK((x)==SCIP_OKAY)
NI void* operator new(std::size_t n)
{
   if(active && phase==wanted && wanted) { ++hits; throw std::bad_alloc(); }
   void* p=std::malloc(n ? n : 1); if(!p) throw std::bad_alloc();
   if(active) { CHECK(live<65536); tracked[live++]=p; }
   return p;
}
NI void operator delete(void* p) noexcept
{
   for(size_t i=0;i<live;++i) if(tracked[i]==p) { tracked[i]=tracked[--live]; break; }
   std::free(p);
}
NI void* operator new[](std::size_t n) { return ::operator new(n); }
NI void operator delete[](void* p) noexcept { ::operator delete(p); }
NI void operator delete(void* p,std::size_t) noexcept { ::operator delete(p); }
NI void operator delete[](void* p,std::size_t) noexcept { ::operator delete(p); }
extern "C" NI void __cyg_profile_func_enter(void* f,void*)
{
   if(f==targets[0]) { active=1; phase=0; depth=0; }
   if(!active) return;
   int next=0;
   for(int i=1;i<=4;++i) if(f==targets[i]) next=i;
   if(f==targets[5] && phase==0) next=5;
   if(next) {
      CHECK(depth<2048); prior[depth]=phase; frames[depth++]=f; phase=next;
      if(next==5 && wanted==5) { void* p=::operator new(1); ::operator delete(p); }
   }
}
extern "C" NI void __cyg_profile_func_exit(void* f,void*)
{
   if(active && depth && frames[depth-1]==f) phase=prior[--depth];
   if(f==targets[0]) { active=0; phase=depth=0; }
}
#ifndef BCF_TEST_SOURCE
#define BCF_TEST_SOURCE "scip/presol_binarycountforest.cpp"
#endif
#include BCF_TEST_SOURCE
#include "scip/scipdefplugins.h"
#include "scip/struct_presol.h"
extern "C" SCIP_RETCODE __real_SCIPfixVar(SCIP*,SCIP_VAR*,SCIP_Real,SCIP_Bool*,SCIP_Bool*);
extern "C" SCIP_RETCODE __wrap_SCIPfixVar(SCIP* s,SCIP_VAR* v,SCIP_Real x,SCIP_Bool* inf,SCIP_Bool* fixed)
{
   if(active && ++fixingcalls==nativefailure) return SCIP_ERROR;
   return __real_SCIPfixVar(s,v,x,inf,fixed);
}
static void variable(SCIP* s,const char* name,double lb,double ub,double obj,SCIP_VARTYPE type)
{
   SCIP_VAR* v; CALL(SCIPcreateVarBasic(s,&v,name,lb,ub,obj,type)); CALL(SCIPaddVar(s,v)); CALL(SCIPreleaseVar(s,&v));
}
static void run(int target,bool enabled,int failnative,bool parent)
{
   SCIP* s; SCIP_CONS* c; SCIP_Bool ok,initial;
   CALL(SCIPcreate(&s)); CALL(SCIPincludeDefaultPlugins(s));
   CALL(SCIPgetBoolParam(s,"presolving/binarycountforest/enabled",&initial)); CHECK(!initial);
   CALL(SCIPsetIntParam(s,"display/verblevel",0));
   CALL(SCIPsetHeuristics(s,SCIP_PARAMSETTING_OFF,TRUE));
   CALL(SCIPsetPresolving(s,SCIP_PARAMSETTING_OFF,TRUE));
   CALL(SCIPsetIntParam(s,"presolving/maxrounds",1));
   CALL(SCIPsetIntParam(s,"presolving/binarycountforest/maxrounds",1));
   CHECK(SCIPfindPresol(s,"binarycountforest")->presolexec==presolExecBinarycountforest);
   CALL(SCIPsetBoolParam(s,"presolving/binarycountforest/enabled",enabled));
   CALL(SCIPcreateProbBasic(s,"allocation boundary"));
   variable(s,"x",0,1,0x1p-300,SCIP_VARTYPE_BINARY); variable(s,"y",0,1,0,SCIP_VARTYPE_BINARY);
   variable(s,"e",-SCIPinfinity(s),SCIPinfinity(s),1,SCIP_VARTYPE_CONTINUOUS);
   CALL(SCIPparseCons(s,&c,"[nonlinear] <objective>: -1.25*<x> - 0.75*<y> + 0.5*<x>*<y> - <e> <= 0;",TRUE,TRUE,TRUE,TRUE,TRUE,FALSE,FALSE,FALSE,FALSE,FALSE,&ok));
   CHECK(ok); CALL(SCIPaddCons(s,c)); CALL(SCIPreleaseCons(s,&c));
   wanted=target; nativefailure=failnative; fixingcalls=hits=0;
   SCIP_RETCODE ret=SCIP_OKAY; bool escaped=false;
   try { ret=SCIPpresolve(s); } catch(const std::bad_alloc&) { escaped=true; active=phase=depth=0; }
   wanted=0;
   std::fprintf(stderr,"observed phase=%d enabled=%d ret=%d escaped=%d hits=%d fixingcalls=%d live=%zu\n",target,enabled,(int)ret,escaped,hits,fixingcalls,live);
   if(enabled && target) {
      CHECK(hits==1 && fixingcalls==0 && live==0);
      CHECK(parent ? escaped : (!escaped && ret==SCIP_NOMEMORY));
      CHECK(SCIPpresolGetNFixedVars(SCIPfindPresol(s,"binarycountforest"))==0);
      SCIP_VAR* x; CALL(SCIPgetTransformedVar(s,SCIPfindVar(s,"x"),&x));
      CHECK(SCIPvarGetLbGlobal(x)==0 && SCIPvarGetUbGlobal(x)==1);
      CHECK(SCIPgetNSols(s)==0);
      if(!parent) {
         CALL(SCIPfreeTransform(s)); fixingcalls=0;
         CALL(SCIPpresolve(s)); CHECK(fixingcalls==2 && live==0);
         std::printf("PASS same-instance free-transform/retry phase=%d\n",target);
      }
   } else if(failnative) {
      CHECK(!escaped && ret==SCIP_ERROR && fixingcalls==failnative && live==0);
      SCIP_VAR* x; CALL(SCIPgetTransformedVar(s,SCIPfindVar(s,"x"),&x));
      CHECK(SCIPvarGetLbGlobal(x)==(failnative==2 ? 1 : 0));
      CHECK(SCIPgetNSols(s)==0);
   } else if(!enabled) { CHECK(!escaped && ret==SCIP_OKAY && hits==0 && fixingcalls==0); }
   else { CHECK(!escaped && ret==SCIP_OKAY && fixingcalls==2 && live==0); }
   CALL(SCIPfree(&s)); CHECK(live==0);
   std::printf("%s phase=%d enabled=%d nativefailure=%d ret=%d escaped=%d tracked_cpp_live=%zu\n",parent && target && enabled ? "PARENT ESCAPE" : "PASS",target,enabled,failnative,(int)ret,escaped,live);
}
int main(int argc,char** argv)
{
   bool parent=argc==2 && std::strcmp(argv[1],"--parent")==0;
   targets[0]=(void*)&presolExecBinarycountforest;
   targets[1]=(void*)&source; targets[2]=(void*)&exact; targets[3]=(void*)&minimize; targets[4]=(void*)&validateLive;
   auto member=&Rational::convert_to<double>; std::memcpy(&targets[5],&member,sizeof(void*));
   std::printf("active callback=%p source=%p exact=%p minimize=%p validation=%p conversion=%p\n",targets[0],targets[1],targets[2],targets[3],targets[4],targets[5]);
   for(int i=1;i<=5;++i) { run(i,true,0,parent); run(i,false,0,parent); }
   run(0,true,0,parent); run(0,true,1,parent); run(0,true,2,parent);
}
