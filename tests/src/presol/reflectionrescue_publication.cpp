/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_nonlinear.h"
#include "scip/pub_presol.h"
#include "scip/optimum_publication.h"
#include <cstdio>
#include <cstdlib>

#define CHECK(x) do { if( !(x) ) { std::fprintf(stderr, "failed line %d: %s\n", __LINE__, #x); std::abort(); } } while(0)
#define CALL(x) CHECK((x) == SCIP_OKAY)

static SCIP_Real incumbentDelta;
static SCIP_Bool installIncumbent;
static SCIP_Bool publicationChecked;
static SCIP_Bool addWorseWitness;

static SCIP_DECL_PRESOLEXEC(seedIncumbent)
{
   *result = SCIP_DIDNOTFIND;
   if( !installIncumbent )
      return SCIP_OKAY;
   SCIP_SOL* sol = nullptr;
   SCIP_CALL( SCIPcreateSol(scip, &sol, nullptr) );
   for( int i = 0; i < 25; ++i )
   {
      char name[16]; std::snprintf(name, sizeof(name), "x%d", i);
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, name), i%2) );
   }
   SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "z"), -25-incumbentDelta) );
   SCIP_Bool stored = FALSE;
   SCIP_SOL* firstWitness = sol;
   SCIP_CALL( SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored) );
   CHECK(stored);
   CHECK(SCIPgetNSols(scip) > 0);
   if( incumbentDelta > SCIPepsilon(scip) )
   {
      CHECK(incumbentDelta < SCIPfeastol(scip));
      CHECK(!SCIPoptimumIncumbentsCompatible(scip, -25));
   }
   else
      CHECK(SCIPoptimumIncumbentsCompatible(scip, -25));
   if( addWorseWitness )
   {
      SCIP_CALL( SCIPcreateSol(scip, &sol, nullptr) );
      for( int i = 0; i < 25; ++i )
      {
         char name[16]; std::snprintf(name, sizeof(name), "x%d", i);
         SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, name), 1-i%2) );
      }
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "z"), -25) );
      SCIP_SOL* witness = sol;
      SCIP_CALL( SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored) );
      CHECK(stored);
      CHECK(SCIPgetBestSol(scip) == witness);
      CHECK(SCIPgetBestSol(scip) != firstWitness);
      CHECK(!SCIPoptimumPublicationAllowed(scip, -25, firstWitness, TRUE));
      publicationChecked = TRUE;
      SCIP_CALL( SCIPsetBoolParam(scip, "presolving/reflectionrescue/enabled", FALSE) );
   }
   return SCIP_OKAY;
}

static void run(SCIP_Real offset, SCIP_Real delta, bool incumbent, bool worse, bool publish, int sense)
{
   SCIP* scip = nullptr;
   CALL(SCIPcreate(&scip));
   CALL(SCIPincludeDefaultPlugins(scip));
   CALL(SCIPcreateProbBasic(scip, "publication"));
   CALL(SCIPsetObjsense(scip, SCIP_OBJSENSE(sense)));
   CALL(SCIPaddOrigObjoffset(scip, sense*offset));
   CALL(SCIPsetIntParam(scip, "display/verblevel", 0));
   CALL(SCIPsetIntParam(scip, "lp/threads", 1));
   CALL(SCIPsetIntParam(scip, "parallel/maxnthreads", 1));
   CALL(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
   CALL(SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE));
   CALL(SCIPsetIntParam(scip, "presolving/maxrounds", 1));
   CALL(SCIPsetIntParam(scip, "presolving/reflectionrescue/maxrounds", 1));
   CALL(SCIPsetBoolParam(scip, "presolving/reflectionrescue/enabled", TRUE));
   // Dual gap, on by default, captures this quadratic source and refuses the proof.
   CALL(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", FALSE));
   CALL(SCIPsetLongintParam(scip, "limits/nodes", 0));
   SCIP_VAR* vars[26];
   for( int i = 0; i < 26; ++i )
   {
      char name[16]; std::snprintf(name, sizeof(name), i < 25 ? "x%d" : "z", i);
      CALL(SCIPcreateVarBasic(scip, &vars[i], name,
         i < 25 ? 0 : -SCIPinfinity(scip), i < 25 ? 1 : SCIPinfinity(scip),
         i < 25 ? 0 : sense, i < 25 ? SCIP_VARTYPE_BINARY : SCIP_VARTYPE_CONTINUOUS));
      CALL(SCIPaddVar(scip, vars[i]));
   }
   char expression[4000]; int position = 0;
   for( int i = 0; i < 24; ++i )
      position += std::snprintf(expression+position, sizeof(expression)-position,
         "%s(2*<x%d>-1)*(2*<x%d>-1)", i ? "+" : "", i, i+1);
   std::snprintf(expression+position, sizeof(expression)-position, "-(2*<x24>-1)*(2*<x0>-1)-<z>");
   SCIP_EXPR* expr = nullptr;
   SCIP_CONS* row = nullptr;
   CALL(SCIPparseExpr(scip, &expr, expression, nullptr, nullptr, nullptr));
   CALL(SCIPcreateConsBasicNonlinear(scip, &row, "objective", expr, -SCIPinfinity(scip), 0));
   CALL(SCIPaddCons(scip, row));
   CALL(SCIPreleaseCons(scip, &row));
   CALL(SCIPreleaseExpr(scip, &expr));
   for( auto& var : vars )
      CALL(SCIPreleaseVar(scip, &var));
   SCIP_PRESOL* seed = nullptr;
   CALL(SCIPincludePresolBasic(scip, &seed, "seed", "native accepted incumbent", 200000000,
      1, SCIP_PRESOLTIMING_FAST, seedIncumbent, nullptr));
   incumbentDelta = delta;
   installIncumbent = incumbent;
   addWorseWitness = worse;
   publicationChecked = FALSE;
   CALL(SCIPsolve(scip));
   CHECK((SCIPpresolGetNChgBds(SCIPfindPresol(scip, "reflectionrescue")) > 0) == publish);
   if( worse )
      CHECK(publicationChecked);
   CALL(SCIPfree(&scip));
   CHECK(BMSgetMemoryUsed() == 0);
}

int main(int argc, char** argv)
{
   const int selected = argc > 1 ? std::atoi(argv[1]) : -1;
   for( int sense : {1, -1} )
   {
      if( selected < 0 || selected == 0 ) run(0, 0, false, false, true, sense);
      if( selected < 0 || selected == 1 ) run(0, 5e-7, true, false, false, sense); // between epsilon and feastol
      if( selected < 0 || selected == 2 ) run(0, 5e-10, true, true, false, sense); // compatible witness replaced by a tied best solution
      if( selected < 0 || selected == 3 ) run(1099511627776.0, 0, false, false, true, sense);
      if( selected < 0 || selected == 4 ) run(1152921504606846976.0, 0, false, false, false, sense); // loses -1 in transport
   }
   std::puts("Reflection publication regressions passed");
}
