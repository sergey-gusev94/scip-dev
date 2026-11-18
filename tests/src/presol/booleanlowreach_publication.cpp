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
static SCIP_Bool editLiveRow;

static SCIP_DECL_PRESOLEXEC(seedIncumbent)
{
   *result = SCIP_DIDNOTFIND;
   if( !installIncumbent )
      return SCIP_OKAY;
   SCIP_SOL* sol = nullptr;
   SCIP_CALL( SCIPcreateSol(scip, &sol, nullptr) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "x"), 1) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "y"), 0) );
   SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "z"), -1-incumbentDelta) );
   SCIP_Bool stored = FALSE;
   SCIP_SOL* firstWitness = sol;
   SCIP_CALL( SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored) );
   CHECK(stored);
   CHECK(SCIPgetNSols(scip) > 0);
   if( incumbentDelta > SCIPepsilon(scip) )
   {
      CHECK(incumbentDelta < SCIPfeastol(scip));
      CHECK(!SCIPoptimumIncumbentsCompatible(scip, -1));
   }
   else
      CHECK(SCIPoptimumIncumbentsCompatible(scip, -1));
   if( addWorseWitness )
   {
      SCIP_CALL( SCIPcreateSol(scip, &sol, nullptr) );
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "x"), 0) );
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "y"), 1) );
      SCIP_CALL( SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "z"), -1) );
      SCIP_SOL* witness = sol;
      SCIP_CALL( SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored) );
      CHECK(stored);
      CHECK(SCIPgetBestSol(scip) == witness);
      CHECK(SCIPgetBestSol(scip) != firstWitness);
      CHECK(!SCIPoptimumPublicationAllowed(scip, -1, firstWitness, TRUE));
      publicationChecked = TRUE;
      SCIP_CALL( SCIPsetBoolParam(scip, "presolving/booleanlowreach/enabled", FALSE) );
   }
   return SCIP_OKAY;
}

/* Replaces the live row by a copy with a tighter side, without fixing variables. The
 * inherited route must not certify this rewritten row for the original model. */
static SCIP_DECL_PRESOLEXEC(editRow)
{
   *result = SCIP_DIDNOTFIND;
   if( !editLiveRow || SCIPgetNConss(scip) != 1 )
      return SCIP_OKAY;
   SCIP_CONS* live = SCIPgetConss(scip)[0];
   SCIP_EXPR* copy = nullptr;
   SCIP_CALL( SCIPduplicateExpr(scip, SCIPgetExprNonlinear(live), &copy, nullptr, nullptr, nullptr, nullptr) );
   SCIP_CONS* edited = nullptr;
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &edited, "edited", copy, SCIPgetLhsNonlinear(live),
      SCIPgetRhsNonlinear(live) - 1) );
   SCIP_CALL( SCIPreleaseExpr(scip, &copy) );
   SCIP_CALL( SCIPdelCons(scip, live) );
   SCIP_CALL( SCIPaddCons(scip, edited) );
   SCIP_CALL( SCIPreleaseCons(scip, &edited) );
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

static void run(SCIP_Real offset, SCIP_Real delta, bool incumbent, bool worse, bool publish, int sense,
   bool edit = false)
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
   CALL(SCIPsetIntParam(scip, "presolving/booleanlowreach/maxrounds", 1));
   CALL(SCIPsetBoolParam(scip, "presolving/booleanlowreach/enabled", TRUE));
   CALL(SCIPsetLongintParam(scip, "limits/nodes", 0));
   SCIP_VAR* vars[3];
   CALL(SCIPcreateVarBasic(scip, &vars[0], "x", 0, 1, 0, SCIP_VARTYPE_BINARY));
   CALL(SCIPcreateVarBasic(scip, &vars[1], "y", 0, 1, 0, SCIP_VARTYPE_BINARY));
   CALL(SCIPcreateVarBasic(scip, &vars[2], "z", -10, 10, sense, SCIP_VARTYPE_CONTINUOUS));
   for( auto var : vars )
      CALL(SCIPaddVar(scip, var));
   SCIP_EXPR* expr = nullptr;
   SCIP_CONS* row = nullptr;
   CALL(SCIPparseExpr(scip, &expr, "-<x>-<y>+2*<x>*<y>-<z>", nullptr, nullptr, nullptr));
   CALL(SCIPcreateConsBasicNonlinear(scip, &row, "objective", expr, -SCIPinfinity(scip), 0));
   CALL(SCIPaddCons(scip, row));
   CALL(SCIPreleaseCons(scip, &row));
   CALL(SCIPreleaseExpr(scip, &expr));
   for( auto& var : vars )
      CALL(SCIPreleaseVar(scip, &var));
   SCIP_PRESOL* seed = nullptr;
   CALL(SCIPincludePresolBasic(scip, &seed, "seed", "native accepted incumbent", 200000000,
      1, SCIP_PRESOLTIMING_FAST, seedIncumbent, nullptr));
   SCIP_PRESOL* editor = nullptr;
   CALL(SCIPincludePresolBasic(scip, &editor, "edit", "rewrites the live row", 300000000,
      1, SCIP_PRESOLTIMING_FAST, editRow, nullptr));
   editLiveRow = edit;
   incumbentDelta = delta;
   installIncumbent = incumbent;
   addWorseWitness = worse;
   publicationChecked = FALSE;
   CALL(SCIPsolve(scip));
   CHECK((SCIPpresolGetNChgBds(SCIPfindPresol(scip, "booleanlowreach")) > 0) == publish);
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
      if( selected < 0 || selected == 5 ) run(0, 0, false, false, false, sense, true); // live row differs from the original row
   }
   std::puts("Boolean publication regressions passed");
}
