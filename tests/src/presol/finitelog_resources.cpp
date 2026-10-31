/** Native failure unwinding for the included finite-log owner. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_sum.h"
#include "scip/expr_var.h"
#include <set>
#include <cstdio>
#include <cstdlib>
#include <new>
#include <climits>
#define CHECK(x) do { if( !(x) ) { std::fprintf(stderr, "line %d: %s\n", __LINE__, #x); std::abort(); } } while(0)
#ifdef SCIP_WITH_FINITELOG
static int failat;
static int calls;
static bool throwallocation;
static std::set<void*> captures;
static bool refuse() { if( ++calls != failat ) return false; if( throwallocation ) throw std::bad_alloc(); return true; }
#define CREATE_WRAPPER(name) \
 template<class T, class... A> static SCIP_RETCODE test##name(SCIP* s, T** p, A... a) \
 { if( refuse() ) return SCIP_NOMEMORY; SCIP_RETCODE r = name(s,p,a...); \
   if( r == SCIP_OKAY ) CHECK(captures.insert(*p).second); return r; }
CREATE_WRAPPER(SCIPcreateVarBasic)
CREATE_WRAPPER(SCIPcreateExprVar)
CREATE_WRAPPER(SCIPcreateExprSum)
CREATE_WRAPPER(SCIPcreateConsBasicLinear)
CREATE_WRAPPER(SCIPcreateConsBasicNonlinear)
#define RELEASE_WRAPPER(name) \
 template<class T> static SCIP_RETCODE test##name(SCIP* s, T** p) \
 { CHECK(captures.erase(*p) == 1); return name(s,p); }
RELEASE_WRAPPER(SCIPreleaseVar)
RELEASE_WRAPPER(SCIPreleaseExpr)
RELEASE_WRAPPER(SCIPreleaseCons)
static SCIP_RETCODE testSCIPaddVar(SCIP* s, SCIP_VAR* v)
{ return refuse() ? SCIP_NOMEMORY : SCIPaddVar(s,v); }
static SCIP_RETCODE testSCIPaddCons(SCIP* s, SCIP_CONS* c)
{ return refuse() ? SCIP_NOMEMORY : SCIPaddCons(s,c); }
static bool failinclude;
static int stopat;
static int stopcalls;
static bool stopaftergroup;
template<class... A> static SCIP_RETCODE testSCIPincludePresolBasic(A... a)
{ return failinclude ? SCIP_NOMEMORY : SCIPincludePresolBasic(a...); }
static SCIP_Bool testSCIPisStopped(SCIP* s)
{
   ++stopcalls;
   return (stopat > 0 && stopcalls >= stopat)
      || (stopaftergroup && SCIPfindVar(s,"finitelog_0_value") != nullptr) || SCIPisStopped(s);
}
#define SCIPincludePresolBasic testSCIPincludePresolBasic
#define SCIPisStopped testSCIPisStopped
// Only calls made by the included owner are intercepted. Each successful
// creation and release still runs the real native API against the real core.
#define SCIPcreateVarBasic testSCIPcreateVarBasic
#define SCIPcreateExprVar testSCIPcreateExprVar
#define SCIPcreateExprSum testSCIPcreateExprSum
#define SCIPcreateConsBasicLinear testSCIPcreateConsBasicLinear
#define SCIPcreateConsBasicNonlinear testSCIPcreateConsBasicNonlinear
#define SCIPreleaseVar testSCIPreleaseVar
#define SCIPreleaseExpr testSCIPreleaseExpr
#define SCIPreleaseCons testSCIPreleaseCons
#define SCIPaddVar testSCIPaddVar
#define SCIPaddCons testSCIPaddCons
#define SCIPincludePresolFinitelog SCIPincludePresolFinitelogResources
SCIP_RETCODE SCIPincludePresolFinitelogResources(SCIP*);
#include "scip/presol_finitelog.cpp"
#undef SCIPincludePresolBasic
#undef SCIPisStopped
#undef SCIPincludePresolFinitelog
#undef SCIPcreateVarBasic
#undef SCIPcreateExprVar
#undef SCIPcreateExprSum
#undef SCIPcreateConsBasicLinear
#undef SCIPcreateConsBasicNonlinear
#undef SCIPreleaseVar
#undef SCIPreleaseExpr
#undef SCIPreleaseCons
#undef SCIPaddVar
#undef SCIPaddCons
static int callbackmode;
static bool observedcallback;
static SCIP_DECL_PRESOLEXEC(probeCallback)
{
   SCIP* s = scip;
   observedcallback = true;
      stopcalls = 0; stopat = callbackmode == 0 ? 1 : callbackmode == 1 ? 25 : 0;
      stopaftergroup = callbackmode == 2;
      calls = 0; failat = callbackmode == 3 ? 1 : 0; throwallocation = callbackmode == 3;
      SCIP_RESULT observed;
      int changes = 0;
      int added = 0;
      SCIP_RETCODE code = execFinitelog(s,SCIPfindPresol(s,"finitelog"),0,SCIP_PRESOLTIMING_FAST,
         0,0,0,0,0,0,0,0,0,0,&changes,&changes,&changes,&changes,&changes,
         &changes,&added,&changes,&changes,&changes,&observed);
      CHECK(code == (callbackmode == 3 ? SCIP_NOMEMORY : SCIP_OKAY));
      CHECK(added == (callbackmode == 2 ? 5 : 0));
      CHECK(SCIPgetNConss(s) == (callbackmode == 2 ? 6 : 1));
      CHECK(captures.empty());
      stopat = 0; stopaftergroup = false; failat = 0; throwallocation = false;
   SCIP_CALL( SCIPinterruptSolve(s) );
   *result = SCIP_DIDNOTFIND;
   return SCIP_OKAY;
}
int main()
{
   int failures = 0;
   for( int mode = 0; mode < 2; ++mode )
   for( int at = 1; ; ++at )
   {
      SCIP* s = nullptr;
      SCIP_VAR* x = nullptr;
      SCIP_EXPR* e = nullptr;
      CHECK(SCIPcreate(&s) == SCIP_OKAY);
      CHECK(SCIPincludeDefaultPlugins(s) == SCIP_OKAY);
      CHECK(SCIPcreateProbBasic(s,"unwind") == SCIP_OKAY);
      CHECK(SCIPcreateVarBasic(s,&x,"x",0,3,1,SCIP_VARTYPE_INTEGER) == SCIP_OKAY);
      CHECK(SCIPaddVar(s,x) == SCIP_OKAY);
      CHECK(SCIPparseExpr(s,&e,"log(1+<x>)",nullptr,nullptr,nullptr) == SCIP_OKAY);
      int work = 0;
      std::map<Q,std::pair<double,double>> cache;
      Plan p = makePlan(s,e,work,cache);
      calls = 0; failat = at; throwallocation = mode != 0;
      SCIP_RETCODE result;
      try { result = install(s,p,0); }
      catch( const std::bad_alloc& ) { result = SCIP_NOMEMORY; }
      CHECK(captures.empty());
      CHECK(result == (calls >= at ? SCIP_NOMEMORY : SCIP_OKAY));
      CHECK(SCIPreleaseExpr(s,&e) == SCIP_OKAY);
      CHECK(SCIPreleaseVar(s,&x) == SCIP_OKAY);
      CHECK(SCIPfree(&s) == SCIP_OKAY);
      if( result == SCIP_OKAY ) break;
      ++failures;
   }
   for( int mode = 0; mode < 4; ++mode )
   {
      SCIP* s = nullptr;
      SCIP_VAR* x = nullptr;
      SCIP_CONS* cons = nullptr;
      SCIP_Bool success;
      CHECK(SCIPcreate(&s) == SCIP_OKAY);
      CHECK(SCIPincludeDefaultPlugins(s) == SCIP_OKAY);
      CHECK(SCIPcreateProbBasic(s,"callback") == SCIP_OKAY);
      CHECK(SCIPcreateVarBasic(s,&x,"x",0,3,1,SCIP_VARTYPE_INTEGER) == SCIP_OKAY);
      CHECK(SCIPaddVar(s,x) == SCIP_OKAY);
      CHECK(SCIPparseCons(s,&cons,"[nonlinear] <source>: log(1+<x>)+log(2+<x>) <= 10;",
         TRUE,TRUE,TRUE,TRUE,TRUE,FALSE,FALSE,FALSE,FALSE,FALSE,&success) == SCIP_OKAY);
      CHECK(success);
      CHECK(SCIPaddCons(s,cons) == SCIP_OKAY);
      CHECK(SCIPreleaseCons(s,&cons) == SCIP_OKAY);
      CHECK(SCIPsetBoolParam(s,"presolving/finitelog/enabled",TRUE) == SCIP_OKAY);
      SCIP_PRESOL* probe = nullptr;
      callbackmode = mode; observedcallback = false;
      CHECK(SCIPincludePresolBasic(s,&probe,"stopprobe","native presolve test stage",INT_MAX,1,
         SCIP_PRESOLTIMING_FAST,probeCallback,nullptr) == SCIP_OKAY);
      CHECK(SCIPpresolve(s) == SCIP_OKAY);
      CHECK(observedcallback);
      CHECK(SCIPreleaseVar(s,&x) == SCIP_OKAY);
      CHECK(SCIPfree(&s) == SCIP_OKAY);
   }
   {
      SCIP* s = nullptr;
      CHECK(SCIPcreate(&s) == SCIP_OKAY);
      SCIP_Longint used = SCIPgetMemUsed(s);
      failinclude = true;
      CHECK(SCIPincludePresolFinitelogResources(s) == SCIP_NOMEMORY);
      CHECK(SCIPgetMemUsed(s) == used);
      failinclude = false;
      CHECK(SCIPfree(&s) == SCIP_OKAY);
   }
   std::printf("PASS entry/planning/prefix stop, callback allocation translation, registration cleanup; %d native error/exception construction failure boundaries and successful installation; all owner captures released\n",failures);
}
#else
int main() { std::puts("SKIP finite-log resources: optional Boost unavailable"); }
#endif
