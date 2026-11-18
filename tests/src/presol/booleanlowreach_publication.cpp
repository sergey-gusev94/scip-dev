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
enum Edit { NONE, REPLACE, CONSTANT, OBJECTIVE, OFFSET, CALLBACK, ADDVAR };
static Edit editMode;
static SCIP_Bool editRan;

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

/* Rewrites the live model before the inherited route runs, without fixing variables:
 * REPLACE swaps the row for a copy with a tighter side (a new constraint), CONSTANT raises the
 * constant of the mapped row's sum in place, OBJECTIVE flips the carrier's transformed cost and
 * OFFSET adds a tiny transformed objective offset. The route must not certify any of them. */
static SCIP_DECL_PRESOLEXEC(editModel)
{
   *result = SCIP_DIDNOTFIND;
   if( editMode == NONE || editMode == CALLBACK || editMode == ADDVAR || SCIPgetNConss(scip) != 1 )
      return SCIP_OKAY;
   SCIP_CONS* live = SCIPgetConss(scip)[0];
   if( editMode == REPLACE )
   {
      SCIP_EXPR* copy = nullptr;
      SCIP_CALL( SCIPduplicateExpr(scip, SCIPgetExprNonlinear(live), &copy, nullptr, nullptr, nullptr, nullptr) );
      SCIP_CONS* edited = nullptr;
      SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &edited, "edited", copy, SCIPgetLhsNonlinear(live),
         SCIPgetRhsNonlinear(live) - 1) );
      SCIP_CALL( SCIPreleaseExpr(scip, &copy) );
      SCIP_CALL( SCIPdelCons(scip, live) );
      SCIP_CALL( SCIPaddCons(scip, edited) );
      SCIP_CALL( SCIPreleaseCons(scip, &edited) );
   }
   else if( editMode == CONSTANT )
   {
      SCIP_EXPR* root = SCIPgetExprNonlinear(live);
      if( !SCIPisExprSum(scip, root) )
         return SCIP_OKAY;
      SCIPsetConstantExprSum(root, SCIPgetConstantExprSum(root) + 1);
   }
   else
   {
      /* SCIPfindVar returns the original variable; edit only its transformed counterpart. */
      SCIP_VAR* z = nullptr;
      SCIP_CALL( SCIPgetTransformedVar(scip, SCIPfindVar(scip, "z"), &z) );
      if( editMode == OBJECTIVE )
         SCIP_CALL( SCIPchgVarObj(scip, z, -SCIPvarGetObj(z)) );
      else
         SCIP_CALL( SCIPaddObjoffset(scip, 5e-10) );
   }
   editRan = TRUE;
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}

/* CALLBACK: a best-solution callback flips the carrier cost while the route submits its witness,
 * in the original variable and, if that did not reach it, in the transformed one. The route must
 * recheck the objective before tightening the carrier. */
static SCIP_DECL_EVENTINIT(flipInit)
{
   SCIP_CALL( SCIPcatchEvent(scip, SCIP_EVENTTYPE_BESTSOLFOUND, eventhdlr, nullptr, nullptr) );
   return SCIP_OKAY;
}

static SCIP_DECL_EVENTEXIT(flipExit)
{
   SCIP_CALL( SCIPdropEvent(scip, SCIP_EVENTTYPE_BESTSOLFOUND, eventhdlr, nullptr, -1) );
   return SCIP_OKAY;
}

static SCIP_DECL_EVENTEXEC(flipExec)
{
   if( (editMode != CALLBACK && editMode != ADDVAR) || editRan || SCIPgetStage(scip) != SCIP_STAGE_PRESOLVING )
      return SCIP_OKAY;
   if( editMode == ADDVAR )
   {
      /* ADDVAR: the callback adds a transformed variable with a nonzero cost instead. */
      SCIP_VAR* extra = nullptr;
      SCIP_CALL( SCIPcreateVarBasic(scip, &extra, "w", 0, 1, -1, SCIP_VARTYPE_CONTINUOUS) );
      SCIP_CALL( SCIPaddVar(scip, extra) );
      SCIP_CALL( SCIPreleaseVar(scip, &extra) );
      editRan = TRUE;
      return SCIP_OKAY;
   }
   SCIP_VAR* original = SCIPfindVar(scip, "z");
   SCIP_VAR* transformed = nullptr;
   SCIP_CALL( SCIPgetTransformedVar(scip, original, &transformed) );
   const SCIP_Real before = SCIPvarGetObj(transformed);
   SCIP_CALL( SCIPchgVarObj(scip, original, -SCIPvarGetObj(original)) );
   if( SCIPvarGetObj(transformed) == before )
      SCIP_CALL( SCIPchgVarObj(scip, transformed, -before) );
   editRan = TRUE;
   return SCIP_OKAY;
}

/* Whether a stored solution has the value of the edited model's attainer for z. */
static bool storedValue(SCIP* scip, SCIP_Real zvalue)
{
   for( int i = 0; i < SCIPgetNSols(scip); ++i )
      if( SCIPgetSolVal(scip, SCIPgetSols(scip)[i], SCIPfindVar(scip, "z")) == zvalue )
         return true;
   return false;
}

static void run(SCIP_Real offset, SCIP_Real delta, bool incumbent, bool worse, bool publish, int sense,
   Edit edit = NONE, bool integerInput = false, SCIP_Real zupper = 10, const char* rowtext = "-<x>-<y>+2*<x>*<y>-<z>")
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
   if( integerInput )
   {
      /* The NL reader's path: unbounded integer columns whose bounds are set afterwards. */
      CALL(SCIPcreateVarBasic(scip, &vars[0], "x", -SCIPinfinity(scip), SCIPinfinity(scip), 0, SCIP_VARTYPE_INTEGER));
      CALL(SCIPcreateVarBasic(scip, &vars[1], "y", -SCIPinfinity(scip), SCIPinfinity(scip), 0, SCIP_VARTYPE_INTEGER));
   }
   else
   {
      CALL(SCIPcreateVarBasic(scip, &vars[0], "x", 0, 1, 0, SCIP_VARTYPE_BINARY));
      CALL(SCIPcreateVarBasic(scip, &vars[1], "y", 0, 1, 0, SCIP_VARTYPE_BINARY));
   }
   /* For OBJECTIVE the original minimizes -z, whose optimum is the carrier's upper bound; the edit
    * makes the live objective minimize z, so certifying the live minimum would be wrong. */
   CALL(SCIPcreateVarBasic(scip, &vars[2], "z", -10, zupper, edit == OBJECTIVE ? -sense : sense,
      SCIP_VARTYPE_CONTINUOUS));
   for( auto var : vars )
      CALL(SCIPaddVar(scip, var));
   if( integerInput )
      for( int i = 0; i < 2; ++i )
      {
         CALL(SCIPchgVarLb(scip, vars[i], 0));
         CALL(SCIPchgVarUb(scip, vars[i], 1));
      }
   SCIP_EXPR* expr = nullptr;
   SCIP_CONS* row = nullptr;
   CALL(SCIPparseExpr(scip, &expr, rowtext, nullptr, nullptr, nullptr));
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
   CALL(SCIPincludePresolBasic(scip, &editor, "edit", "rewrites the live model", 300000000,
      1, SCIP_PRESOLTIMING_FAST, editModel, nullptr));
   SCIP_EVENTHDLR* flipper = nullptr;
   CALL(SCIPincludeEventhdlrBasic(scip, &flipper, "flip", "flips the carrier cost on a new best solution",
      flipExec, nullptr));
   CALL(SCIPsetEventhdlrInit(scip, flipper, flipInit));
   CALL(SCIPsetEventhdlrExit(scip, flipper, flipExit));
   editMode = edit;
   editRan = FALSE;
   incumbentDelta = delta;
   installIncumbent = incumbent;
   addWorseWitness = worse;
   publicationChecked = FALSE;
   CALL(SCIPsolve(scip));
   CHECK((SCIPpresolGetNChgBds(SCIPfindPresol(scip, "booleanlowreach")) > 0) == publish);
   if( edit != NONE )
      CHECK(editRan);
   if( edit == REPLACE || edit == CONSTANT )
      CHECK(!storedValue(scip, 0)); /* the edited row's attainer z = 0 must not be stored */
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
      if( selected < 0 || selected == 5 ) run(0, 0, false, false, false, sense, REPLACE); // live row replaced by a tighter copy
      if( selected < 0 || selected == 6 ) run(0, 0, false, false, false, sense, CONSTANT); // mapped live row's constant changed
      if( selected < 0 || selected == 7 ) // transformed carrier cost flipped; minimum 0, so both objectives vanish at the witness
         run(0, 0, false, false, false, sense, OBJECTIVE, false, 10, "<x>+<y>-2*<x>*<y>-<z>");
      if( selected < 0 || selected == 8 ) run(0, 0, false, false, false, sense, OFFSET); // transformed objective offset added
      if( selected < 0 || selected == 9 ) run(0, 0, false, false, true, sense, NONE, true); // integer [0,1] input path
      if( selected < 0 || selected == 11 ) // carrier cost flipped by a callback during witness submission
         run(0, 0, false, false, false, sense, CALLBACK, false, 10, "<x>+<y>-2*<x>*<y>-<z>");
      if( selected < 0 || selected == 12 ) // a callback adds a costed variable during witness submission
         run(0, 0, false, false, false, sense, ADDVAR, false, 10, "<x>+<y>-2*<x>*<y>-<z>");
      if( selected < 0 || selected == 10 ) // original carrier bound below the attainer, rounded to zero in the live model
         run(0, 0, false, false, false, sense, NONE, false, -5e-10, "<x>+<y>-2*<x>*<y>-<z>");
   }
   std::puts("Boolean publication regressions passed");
}
