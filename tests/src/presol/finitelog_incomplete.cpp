/* Licensed under the Apache License, Version 2.0. */
/** Exercise incomplete native outputs, without assuming native constructor rollback.
 *
 * Each fault case MUST run in a separate process. After checking feature capture
 * release, it calls _Exit: the OS reclaims the quarantined SCIP instance and all
 * incomplete constructor state. No public release or normal SCIP teardown of an
 * incomplete object is attempted. Successful controls use ordinary SCIPfree.
 * The parent negative witness stops at the intercepted release, before any read
 * through the incomplete pointer; exit 86 is a detected violation, not a crash.
 */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_sum.h"
#include "scip/expr_var.h"
#include "scip/struct_expr.h"
#include "scip/struct_scip.h"
#include "scip/struct_event.h"
// Use the public release function in the tracking wrapper.
#undef SCIPreleaseExpr
#include <dlfcn.h>
#include <set>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#define CHECK(x) do { if( !(x) ) { std::fprintf(stderr,"incomplete:%d: %s\n",__LINE__,#x); std::abort(); } } while(0)
#ifdef SCIP_WITH_FINITELOG
namespace {
enum Kind { None, VarName, VarEvent, LinearName, NonlinearName, SumChildren, AddedEvent };
Kind kind;
int target = 1;
int occurrences;
bool armed;
bool injected;
void* incomplete;
std::set<void*> captures;
const char* suffix(const char* path) { const char* p = std::strrchr(path,'/'); return p ? p+1 : path; }
bool failInside(const char* file, int line, bool duplicate)
{
   const char* owner = suffix(file);
   bool matches = duplicate ?
      ((kind == VarName && std::strcmp(owner,"var.c") == 0) ||
       ((kind == LinearName || kind == NonlinearName) && std::strcmp(owner,"cons.c") == 0) ||
       (kind == SumChildren && std::strcmp(owner,"expr.c") == 0)) :
      kind == VarEvent && std::strcmp(owner,"event.c") == 0;
   if( !armed || injected || !matches ) return false;
   injected = true;
   std::printf("native allocation refused: %s:%d, %s\n",owner,line,duplicate ? "duplicate array" : "allocate block");
   return true;
}
}
// These symbols interpose only the native block allocator entry points. The
// real constructor has already allocated its output when this refusal occurs.
extern "C" void* BMSduplicateBlockMemoryArray_call(BMS_BLKMEM* m, const void* src,
   size_t n, size_t size, const char* file, int line)
{
   if( failInside(file,line,true) ) return nullptr;
   using Fn = decltype(&BMSduplicateBlockMemoryArray_call);
   static Fn real = reinterpret_cast<Fn>(dlsym(RTLD_NEXT,"BMSduplicateBlockMemoryArray_call"));
   CHECK(real != nullptr);
   return real(m,src,n,size,file,line);
}
extern "C" void* BMSallocBlockMemory_call(BMS_BLKMEM* m, size_t size, const char* file, int line)
{
   if( failInside(file,line,false) ) return nullptr;
   using Fn = decltype(&BMSallocBlockMemory_call);
   static Fn real = reinterpret_cast<Fn>(dlsym(RTLD_NEXT,"BMSallocBlockMemory_call"));
   CHECK(real != nullptr);
   return real(m,size,file,line);
}
template<class T, class F> static SCIP_RETCODE construct(T** out, bool selected, F native)
{
   bool thiscall = selected && ++occurrences == target;
   armed = thiscall;
   SCIP_RETCODE code = native();
   armed = false;
   if( thiscall )
   {
      CHECK(injected && code == SCIP_NOMEMORY && *out != nullptr);
      incomplete = *out;
      // Name-refusal fields are uninitialized and MUST NOT be inspected.
      std::printf("native constructor returned NOMEMORY with nonnull incomplete output\n");
   }
   if( code == SCIP_OKAY ) CHECK(captures.insert(*out).second);
   return code;
}
#define CONSTRUCTOR(name, selected) \
 template<class T, class... A> static SCIP_RETCODE test##name(SCIP* s, T** out, A... a) \
 { return construct(out, selected, [&] { return name(s,out,a...); }); }
CONSTRUCTOR(SCIPcreateVarBasic, kind == VarName || kind == VarEvent)
CONSTRUCTOR(SCIPcreateConsBasicLinear, kind == LinearName)
CONSTRUCTOR(SCIPcreateConsBasicNonlinear, kind == NonlinearName)
CONSTRUCTOR(SCIPcreateExprSum, kind == SumChildren)
CONSTRUCTOR(SCIPcreateExprVar, false)
#define RELEASE(name) \
 template<class T> static SCIP_RETCODE test##name(SCIP* s, T** out) \
 { if( *out == incomplete ) { std::puts("NEGATIVE WITNESS: feature attempted public release of incomplete output; stopped before dereference"); std::fflush(nullptr); std::_Exit(86); } \
   CHECK(captures.erase(*out) == 1); return name(s,out); }
RELEASE(SCIPreleaseVar)
RELEASE(SCIPreleaseExpr)
RELEASE(SCIPreleaseCons)
#define SCIPcreateVarBasic testSCIPcreateVarBasic
#define SCIPcreateConsBasicLinear testSCIPcreateConsBasicLinear
#define SCIPcreateConsBasicNonlinear testSCIPcreateConsBasicNonlinear
#define SCIPcreateExprSum testSCIPcreateExprSum
#define SCIPcreateExprVar testSCIPcreateExprVar
#define SCIPreleaseVar testSCIPreleaseVar
#define SCIPreleaseExpr testSCIPreleaseExpr
#define SCIPreleaseCons testSCIPreleaseCons
#define SCIPincludePresolFinitelog SCIPincludePresolFinitelogIncomplete
SCIP_RETCODE SCIPincludePresolFinitelogIncomplete(SCIP*);
#ifndef FINITELOG_OWNER_SOURCE
#define FINITELOG_OWNER_SOURCE "scip/presol_finitelog.cpp"
#endif
#include FINITELOG_OWNER_SOURCE
#undef SCIPcreateVarBasic
#undef SCIPcreateConsBasicLinear
#undef SCIPcreateConsBasicNonlinear
#undef SCIPcreateExprSum
#undef SCIPcreateExprVar
#undef SCIPreleaseVar
#undef SCIPreleaseExpr
#undef SCIPreleaseCons
#undef SCIPincludePresolFinitelog
static bool observed;
static SCIP_EVENT* failedEvent;
static SCIP_VAR* storedVar;
static SCIP_DECL_EVENTEXEC(failAdded)
{
   CHECK(failedEvent == nullptr);
   failedEvent = event;
   storedVar = SCIPeventGetVar(event);
   CHECK(SCIPfindVar(scip,"finitelog_0_image_0") == storedVar);
   CHECK(SCIPvarGetNUses(storedVar) == 2); // feature capture and problem capture
   return SCIP_ERROR;
}
static void exercise(SCIP* s)
{
   observed = true;
   SCIP_EXPR* expr = SCIPgetExprNonlinear(SCIPgetConss(s)[0]);
   CHECK(std::strcmp(SCIPexprhdlrGetName(SCIPexprGetHdlr(expr)),"log") == 0);
   int work = 0;
   std::map<Q,std::pair<double,double>> cache;
   Plan p = makePlan(s,expr,work,cache);
   int beforevars = SCIPgetNVars(s);
   int beforeconss = SCIPgetNConss(s);
   std::vector<std::pair<double,double>> originalBounds;
   for( SCIP_VAR* var : p.vars ) originalBounds.emplace_back(SCIPvarGetLbGlobal(var),SCIPvarGetUbGlobal(var));
   SCIP_RETCODE code = install(s,p,0);
   for( size_t i = 0; i < p.vars.size(); ++i )
   {
      CHECK(SCIPvarGetLbGlobal(p.vars[i]) == originalBounds[i].first);
      CHECK(SCIPvarGetUbGlobal(p.vars[i]) == originalBounds[i].second);
   }
   CHECK(captures.empty());
   CHECK(code == (kind == None ? SCIP_OKAY : kind == AddedEvent ? SCIP_ERROR : SCIP_NOMEMORY));
   if( kind == AddedEvent )
   {
      CHECK(failedEvent != nullptr && storedVar != nullptr && !injected);
      CHECK(SCIPfindVar(s,"finitelog_0_image_0") == storedVar && SCIPvarGetNUses(storedVar) == 1);
      CHECK(SCIPgetNVars(s) == beforevars+1 && SCIPgetNConss(s) == beforeconss);
      CHECK(SCIPfindVar(s,"finitelog_0_image_1") == nullptr && SCIPfindVar(s,"finitelog_0_value") == nullptr);
      CHECK(SCIPvarGetLbGlobal(storedVar) == 0 && SCIPvarGetUbGlobal(storedVar) == 1);
      std::puts("PASS: actual post-insertion VARADDED callback error; native problem capture survives; first SCIP_ERROR preserved; no later feature installation");
      return;
   }
   if( kind != None )
   {
      CHECK(injected && incomplete != nullptr);
      if( kind == SumChildren )
      {
         // SCIPexprCreate clears the output before failing to allocate children.
         SCIP_EXPR* partial = static_cast<SCIP_EXPR*>(incomplete);
         CHECK(partial->nuses == 0 && partial->nchildren == 0 && partial->children == nullptr);
      }
      CHECK(SCIPgetNConss(s) == beforeconss + (kind == NonlinearName || kind == SumChildren ? 4 : 0));
      CHECK(SCIPgetNVars(s) == beforevars +
         (kind == VarName || kind == VarEvent ? target-1 : 5));
      std::puts("PASS: first error preserved; no incomplete public release; all completed feature captures released; no later installation");
      std::puts("TEARDOWN: entire failed native constructor state quarantined in this process; OS reclamation via _Exit(0); no constructor rollback qualification");
      std::fflush(nullptr);
      std::_Exit(0);
   }
   CHECK(!injected && incomplete == nullptr);
   CHECK(SCIPgetNVars(s) == beforevars+5 && SCIPgetNConss(s) == beforeconss+5);
}
static SCIP_DECL_PRESOLEXEC(probe)
{
   CHECK(SCIPgetStage(scip) == SCIP_STAGE_PRESOLVING);
   SCIP_EVENTHDLR* handler = nullptr;
   int filterpos = -1;
   if( kind == AddedEvent )
   {
      handler = SCIPfindEventhdlr(scip,"failadded");
      CHECK(handler != nullptr);
      SCIP_CALL( SCIPcatchEvent(scip,SCIP_EVENTTYPE_VARADDED,handler,nullptr,&filterpos) );
   }
   exercise(scip);
   if( kind == AddedEvent )
   {
      // Native immediate event delivery returns before freeing the failed event
      // and restoring queue/filter delivery. No work was queued by our handler.
      // This explicit pinned-state recovery is owned by the test, not the core.
      CHECK(failedEvent->eventtype == SCIP_EVENTTYPE_VARADDED);
      CHECK(scip->eventqueue->delayevents && scip->eventqueue->nevents == 0);
      CHECK(scip->eventfilter->delayupdates && scip->eventfilter->firstdeletedpos == -1);
      CHECK(scip->eventfilter->delayedeventmask == SCIP_EVENTTYPE_DISABLED);
      SCIPfreeBlockMemory(scip,&failedEvent); // VARADDED has no exact-data payload
      scip->eventqueue->delayevents = FALSE;
      scip->eventfilter->delayupdates = FALSE;
      SCIP_CALL( SCIPdropEvent(scip,SCIP_EVENTTYPE_VARADDED,handler,nullptr,filterpos) );
      std::puts("RECOVERY: test freed the failed VARADDED event and reset empty queue/filter delay flags before normal SCIPfree; general event rollback unqualified");
   }
   SCIP_CALL( SCIPinterruptSolve(scip) );
   *result = SCIP_DIDNOTFIND;
   return SCIP_OKAY;
}
int main(int argc, char** argv)
{
   CHECK(argc == 4);
   kind = static_cast<Kind>(std::atoi(argv[1])); target = std::atoi(argv[2]);
   bool transformed = std::atoi(argv[3]) != 0;
   CHECK(kind >= None && kind <= AddedEvent && (target == 1 || target == 5));
   CHECK((kind != VarEvent && kind != AddedEvent) || transformed);
   SCIP* s = nullptr;
   SCIP_VAR* x = nullptr;
   SCIP_CONS* cons = nullptr;
   SCIP_Bool success;
   CHECK(SCIPcreate(&s) == SCIP_OKAY);
   CHECK(SCIPincludeDefaultPlugins(s) == SCIP_OKAY);
   if( kind == AddedEvent )
   {
      SCIP_EVENTHDLR* handler = nullptr;
      CHECK(SCIPincludeEventhdlrBasic(s,&handler,"failadded","post-insertion failure",failAdded,nullptr) == SCIP_OKAY);
   }
   CHECK(SCIPsetIntParam(s,"display/verblevel",0) == SCIP_OKAY);
   CHECK(SCIPsetIntParam(s,"lp/threads",1) == SCIP_OKAY);
   CHECK(SCIPsetIntParam(s,"parallel/maxnthreads",1) == SCIP_OKAY);
   CHECK(SCIPcreateProbBasic(s,"incomplete") == SCIP_OKAY);
   CHECK(SCIPcreateVarBasic(s,&x,"x",0,3,1,SCIP_VARTYPE_INTEGER) == SCIP_OKAY);
   CHECK(SCIPaddVar(s,x) == SCIP_OKAY);
   CHECK(SCIPparseCons(s,&cons,"[nonlinear] <source>: log(1+<x>) <= 10;",
      TRUE,TRUE,TRUE,TRUE,TRUE,FALSE,FALSE,FALSE,FALSE,FALSE,&success) == SCIP_OKAY);
   CHECK(success && SCIPaddCons(s,cons) == SCIP_OKAY);
   CHECK(SCIPreleaseCons(s,&cons) == SCIP_OKAY);
   std::printf("case kind=%d occurrence=%d transformed=%d\n",int(kind),target,int(transformed));
   if( transformed )
   {
      SCIP_PRESOL* presol = nullptr;
      CHECK(SCIPincludePresolBasic(s,&presol,"incompleteprobe","test native presolve stage",10000000,1,
         SCIP_PRESOLTIMING_FAST,probe,nullptr) == SCIP_OKAY);
      CHECK(SCIPpresolve(s) == SCIP_OKAY);
   }
   else exercise(s);
   CHECK(observed);
   CHECK(SCIPreleaseVar(s,&x) == SCIP_OKAY);
   CHECK(SCIPfree(&s) == SCIP_OKAY);
   CHECK(BMSgetMemoryUsed() == 0);
   std::puts("PASS: completed captures released; ordinary SCIPfree teardown");
}
#else
int main() { std::puts("SKIP finite-log incomplete: optional Boost unavailable"); }
#endif
