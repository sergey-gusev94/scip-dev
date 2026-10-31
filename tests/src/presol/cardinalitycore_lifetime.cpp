/* Licensed under the Apache License, Version 2.0; see LICENSE. */
/** Native witness error boundaries. Only the selected API return is injected. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/struct_presol.h"
#include "scip/expr_log.h"
#include "scip/expr_pow.h"
#include "scip/expr_var.h"
#include <criterion/criterion.h>
#include <cstdio>

SCIP_RETCODE includeLifetimeTest(SCIP* scip);

static int failure;
static int reached;
static SCIP_SOL* outstanding;

static SCIP_RETCODE createWitness(SCIP* scip, SCIP_SOL** sol, SCIP_HEUR* heur)
{
   SCIP_RETCODE ret = SCIPcreateSol(scip, sol, heur);
   outstanding = *sol;
   return ret;
}
static SCIP_RETCODE releaseWitness(SCIP* scip, SCIP_SOL** sol)
{
   cr_assert_eq(*sol, outstanding);
   SCIP_RETCODE ret = SCIPfreeSol(scip, sol);
   outstanding = nullptr;
   return ret;
}
static SCIP_RETCODE setWitness(SCIP* scip, SCIP_SOL* sol, SCIP_VAR* var, SCIP_Real value)
{
   if( failure == 1 ) { ++reached; return SCIP_ERROR; }
   return SCIPsetSolVal(scip, sol, var, value);
}
static SCIP_RETCODE checkWitness(SCIP* scip, SCIP_SOL* sol, SCIP_Bool printreason,
   SCIP_Bool completely, SCIP_Bool bounds, SCIP_Bool integral, SCIP_Bool rows, SCIP_Bool* feasible)
{
   if( failure == 2 ) { ++reached; return SCIP_ERROR; }
   return SCIPcheckSol(scip, sol, printreason, completely, bounds, integral, rows, feasible);
}
static SCIP_RETCODE checkOriginal(SCIP* scip, SCIP_SOL* sol, SCIP_Bool* feasible,
   SCIP_Bool printreason, SCIP_Bool completely)
{
   if( failure == 3 ) { ++reached; return SCIP_ERROR; }
   SCIP_RETCODE ret = SCIPcheckSolOrig(scip, sol, feasible, printreason, completely);
   if( failure == 5 ) { ++reached; SCIP_CALL( SCIPinterruptSolve(scip) ); }
   return ret;
}
static SCIP_RETCODE submitWitness(SCIP* scip, SCIP_SOL** sol, SCIP_Bool printreason,
   SCIP_Bool completely, SCIP_Bool bounds, SCIP_Bool integral, SCIP_Bool rows, SCIP_Bool* stored)
{
   if( failure == 4 ) { ++reached; return SCIP_ERROR; }
   SCIP_RETCODE ret = SCIPtrySolFree(scip, sol, printreason, completely, bounds, integral, rows, stored);
   outstanding = *sol;
   if( failure == 6 ) { ++reached; SCIP_CALL( SCIPinterruptSolve(scip) ); }
   return ret;
}

#define SCIPcreateSol createWitness
#define SCIPfreeSol releaseWitness
#define SCIPsetSolVal setWitness
#define SCIPcheckSol checkWitness
#define SCIPcheckSolOrig checkOriginal
#define SCIPtrySolFree submitWitness
#define SCIPincludePresolCardinalitycore includeLifetimeTest
#include "scip/presol_cardinalitycore.cpp"
#undef SCIPcreateSol
#undef SCIPfreeSol
#undef SCIPsetSolVal
#undef SCIPcheckSol
#undef SCIPcheckSolOrig
#undef SCIPtrySolFree
#undef SCIPincludePresolCardinalitycore

#define CHECK(call) cr_assert_eq((call), SCIP_OKAY)

Test(cardinalitycore_lifetime, native_errors_and_late_stops_release_witness_before_return)
{
   for( failure = 1; failure <= 6; ++failure )
   {
      SCIP* scip = nullptr;
      SCIP_VAR* vars[5];
      SCIP_CONS* cons = nullptr;
      SCIP_EXPR* expr = nullptr;
      SCIP_Real coefficients[4] = {1, 1, 1, 1};
      reached = 0;
      outstanding = nullptr;
      CHECK(SCIPcreate(&scip));
      CHECK(SCIPincludeDefaultPlugins(scip));
      CHECK(SCIPsetIntParam(scip, "display/verblevel", 0));
      CHECK(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
      CHECK(SCIPcreateProbBasic(scip, "witness-errors"));
      for( int i = 0; i < 5; ++i )
      {
         char name[16];
         std::snprintf(name, sizeof(name), "x%d", i);
         CHECK(SCIPcreateVarBasic(scip, &vars[i], name, i == 4 ? -100 : 0,
            i == 4 ? 100 : 1, i == 4 ? 1 : 0,
            i == 4 ? SCIP_VARTYPE_CONTINUOUS : SCIP_VARTYPE_BINARY));
         CHECK(SCIPaddVar(scip, vars[i]));
      }
      CHECK(SCIPcreateConsBasicLinear(scip, &cons, "count", 4, vars, coefficients, 2, 2));
      CHECK(SCIPaddCons(scip, cons));
      CHECK(SCIPreleaseCons(scip, &cons));
      CHECK(SCIPparseExpr(scip, &expr, "<x0>*<x1>-<x4>", nullptr, nullptr, nullptr));
      CHECK(SCIPcreateConsBasicNonlinear(scip, &cons, "carrier", expr, -SCIPinfinity(scip), 0));
      CHECK(SCIPaddCons(scip, cons));
      CHECK(SCIPreleaseCons(scip, &cons));
      CHECK(SCIPreleaseExpr(scip, &expr));
      CHECK(SCIPsetBoolParam(scip, "presolving/cardinalitycore/enabled", TRUE));
      /* Run the included producer against native data, injecting only API failures. */
      SCIPfindPresol(scip, "cardinalitycore")->presolexec = executePresol;
      cr_expect_eq(SCIPpresolve(scip), failure <= 4 ? SCIP_ERROR : SCIP_OKAY);
      cr_expect_eq(reached, 1);
      cr_expect_null(outstanding, "native error %d retained its witness", failure);
      cr_expect_eq(SCIPpresolGetNChgBds(SCIPfindPresol(scip, "cardinalitycore")), 0);
      if( failure != 6 ) cr_expect_null(SCIPgetBestSol(scip));
      else cr_expect_not_null(SCIPgetBestSol(scip));
      /* Keep a failed preimage probe runnable too: release its leaked witness. */
      if( outstanding != nullptr ) CHECK(SCIPfreeSol(scip, &outstanding));
      for( auto& var : vars ) CHECK(SCIPreleaseVar(scip, &var));
      CHECK(SCIPfree(&scip));
      cr_expect_eq(BMSgetMemoryUsed(), 0);
   }
}

Test(cardinalitycore_lifetime, duplicate_registration_owns_no_new_data)
{
   SCIP* scip = nullptr;
   CHECK(SCIPcreate(&scip));
   CHECK(SCIPincludePresolCardinalitycore(scip));
   SCIP_Longint before = BMSgetBlockMemoryUsed(SCIPblkmem(scip));
   cr_expect_eq(includeLifetimeTest(scip), SCIP_INVALIDDATA);
   cr_expect_eq(BMSgetBlockMemoryUsed(SCIPblkmem(scip)), before);
   CHECK(SCIPfree(&scip));
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}

static bool cancelExtraction(void* data)
{
   return --*static_cast<int*>(data) == 0;
}

Test(cardinalitycore_lifetime, depth_cache_copy_stop_and_retained_domain_are_refused)
{
   SCIP* scip = nullptr;
   SCIP_VAR* var = nullptr;
   SCIP_EXPR* expr = nullptr;
   CHECK(SCIPcreate(&scip));
   CHECK(SCIPincludeDefaultPlugins(scip));
   CHECK(SCIPcreateProbBasic(scip, "extractor-contracts"));
   CHECK(SCIPcreateVarBasic(scip, &var, "x", 0, 1, 0, SCIP_VARTYPE_BINARY));
   CHECK(SCIPaddVar(scip, var));
   std::unordered_map<SCIP_VAR*, int> positions = {{var, 0}};
   CHECK(SCIPcreateExprVar(scip, &expr, var, nullptr, nullptr));
   for( int depth = 0; depth < 102; ++depth )
   {
      SCIP_EXPR* parent = nullptr;
      CHECK(SCIPcreateExprSum(scip, &parent, 1, &expr, nullptr, 0, nullptr, nullptr));
      CHECK(SCIPreleaseExpr(scip, &expr));
      expr = parent;
   }
   Extractor deep(positions, 1, {});
   cr_expect_throw(deep.read(expr), Refusal);
   CHECK(SCIPreleaseExpr(scip, &expr));

   /* A repeated DAG child uses cached copies; these edges must still charge work
    * and poll for a stop. The source is shallow and has only one final term. */
   CHECK(SCIPcreateExprVar(scip, &expr, var, nullptr, nullptr));
   std::vector<SCIP_EXPR*> children(1000, expr);
   SCIP_EXPR* repeated = nullptr;
   CHECK(SCIPcreateExprSum(scip, &repeated, int(children.size()), children.data(), nullptr, 0, nullptr, nullptr));
   int polls = 2;
   Extractor canceled(positions, 1, {cancelExtraction, &polls});
   cr_expect_throw(canceled.read(repeated), Refusal);
   cr_expect_eq(polls, 0);
   Extractor complete(positions, 1, {});
   cr_expect_eq(complete.read(repeated).begin()->second.n, 125);
   cr_expect_eq(complete.read(repeated).begin()->second.e, 3);
   CHECK(SCIPreleaseExpr(scip, &repeated));
   CHECK(SCIPreleaseExpr(scip, &expr));

   /* b4 keeps domain-bearing zero branches. Cancellation and a zero power
    * must not hide log(x)'s undefined point at the admitted binary x=0. */
   for( int style = 0; style < 2; ++style )
   {
      SCIP_EXPR* varexpr = nullptr;
      SCIP_EXPR* logarithm = nullptr;
      SCIP_EXPR* original = nullptr;
      SCIP_EXPR* simplified = nullptr;
      SCIP_Bool changed = FALSE, infeasible = FALSE;
      CHECK(SCIPcreateExprVar(scip, &varexpr, var, nullptr, nullptr));
      CHECK(SCIPcreateExprLog(scip, &logarithm, varexpr, nullptr, nullptr));
      if( style == 0 )
      {
         SCIP_EXPR* terms[2] = {logarithm, logarithm};
         SCIP_Real coefficients[2] = {1, -1};
         CHECK(SCIPcreateExprSum(scip, &original, 2, terms, coefficients, 0, nullptr, nullptr));
      }
      else CHECK(SCIPcreateExprPow(scip, &original, logarithm, 0, nullptr, nullptr));
      CHECK(SCIPsimplifyExpr(scip, original, &simplified, &changed, &infeasible, nullptr, nullptr));
      cr_assert_not(infeasible);
      Extractor retained(positions, 1, {});
      cr_expect_throw(retained.read(simplified), Refusal);
      CHECK(SCIPreleaseExpr(scip, &simplified));
      CHECK(SCIPreleaseExpr(scip, &original));
      CHECK(SCIPreleaseExpr(scip, &logarithm));
      CHECK(SCIPreleaseExpr(scip, &varexpr));
   }
   CHECK(SCIPreleaseVar(scip, &var));
   CHECK(SCIPfree(&scip));
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}
