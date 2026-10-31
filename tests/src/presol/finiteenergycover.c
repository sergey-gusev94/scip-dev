/* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * */
/*                                                                           */
/*                  This file is part of the program and library             */
/*         SCIP --- Solving Constraint Integer Programs                      */
/*                                                                           */
/*  Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)                      */
/*                                                                           */
/*  Licensed under the Apache License, Version 2.0 (the "License");          */
/*  you may not use this file except in compliance with the License.         */
/*  You may obtain a copy of the License at                                  */
/*                                                                           */
/*      http://www.apache.org/licenses/LICENSE-2.0                           */
/*                                                                           */
/*  Unless required by applicable law or agreed to in writing, software      */
/*  distributed under the License is distributed on an "AS IS" BASIS,        */
/*  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. */
/*  See the License for the specific language governing permissions and      */
/*  limitations under the License.                                           */
/*                                                                           */
/*  You should have received a copy of the Apache-2.0 license                */
/*  along with SCIP; see the file LICENSE. If not visit scipopt.org.         */
/*                                                                           */
/* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * */

/**@file finiteenergycover.c
 * @brief native activation and live-model regression tests for finite covers
 */

#include <string.h>

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_sum.h"
#include "scip/expr_var.h"
#include "scip/expr_log.h"
#include "scip/expr_product.h"
#include "scip/expr_value.h"
#include "scip/pub_cons.h"
#include "scip/pub_event.h"
#include "scip/pub_expr.h"
#include "scip/pub_presol.h"
#include "scip/pub_var.h"
#include "include/scip_test.h"

#define NTESTVARS 40

struct LiveMutation
{
   int operation;
   SCIP_VAR* originalvar;
   SCIP_VAR* secondoriginalvar;
   SCIP_CONS* originalcons;
   SCIP_VAR* auxiliary;
   SCIP_IMPLINTTYPE impltype;
   int nobjectivechanges;
   int nreplacedrows;
};

struct EventMutation
{
   SCIP_EVENTTYPE eventtype;
   SCIP_VAR* originalvar;
   SCIP_CONS* originalcons;
   SCIP_VAR* currentvar;
   SCIP_CONS* currentcons;
   int filterpos;
   int ninit;
   int nexit;
   int ncalls;
};

struct Fixture
{
   SCIP* scip;
   SCIP_VAR* vars[NTESTVARS];
   int nvars;
   SCIP_CONS* energy;
   struct LiveMutation mutation;
   struct EventMutation eventmutation;
   SCIP_Bool ignoreenergy;
};

static SCIP_DECL_EVENTINIT(initMutatingEvent)
{
   struct EventMutation* mutation = (struct EventMutation*)SCIPeventhdlrGetData(eventhdlr);
   SCIP_CALL( SCIPgetTransformedVar(scip, mutation->originalvar, &mutation->currentvar) );
   SCIP_CALL( SCIPgetTransformedCons(scip, mutation->originalcons, &mutation->currentcons) );
   cr_assert_not_null(mutation->currentvar);
   cr_assert_not_null(mutation->currentcons);
   if( mutation->eventtype == SCIP_EVENTTYPE_BESTSOLFOUND )
      SCIP_CALL( SCIPcatchEvent(scip, mutation->eventtype, eventhdlr, NULL, &mutation->filterpos) );
   else
      SCIP_CALL( SCIPcatchVarEvent(scip, mutation->currentvar, mutation->eventtype,
         eventhdlr, NULL, &mutation->filterpos) );
   ++mutation->ninit;
   return SCIP_OKAY;
}

static SCIP_DECL_EVENTEXIT(exitMutatingEvent)
{
   struct EventMutation* mutation = (struct EventMutation*)SCIPeventhdlrGetData(eventhdlr);
   if( mutation->eventtype == SCIP_EVENTTYPE_BESTSOLFOUND )
      SCIP_CALL( SCIPdropEvent(scip, mutation->eventtype, eventhdlr, NULL, mutation->filterpos) );
   else
      SCIP_CALL( SCIPdropVarEvent(scip, mutation->currentvar, mutation->eventtype,
         eventhdlr, NULL, mutation->filterpos) );
   mutation->currentvar = NULL;
   mutation->currentcons = NULL;
   ++mutation->nexit;
   return SCIP_OKAY;
}

static SCIP_DECL_EVENTEXEC(executeMutatingEvent)
{
   struct EventMutation* mutation = (struct EventMutation*)SCIPeventhdlrGetData(eventhdlr);
   SCIP_EXPR* expression = SCIPgetExprNonlinear(mutation->currentcons);
   cr_assert_neq(SCIPeventGetType(event) & mutation->eventtype, 0);
   cr_assert_str_eq(SCIPexprhdlrGetName(SCIPexprGetHdlr(expression)), "sum");
   ++mutation->ncalls;
   /* This public setter can change the live model while an optimizer is
    * publishing a solution or fixing a variable from an earlier proof. */
   SCIPsetConstantExprSum(expression, -100.0);
   return SCIP_OKAY;
}

static SCIP_DECL_PRESOLEXEC(mutateLiveModel)
{
   struct LiveMutation* mutation = (struct LiveMutation*)SCIPpresolGetData(presol);
   if( mutation->operation == 1 )
   {
      SCIP_CONS* cons = NULL;
      SCIP_CALL( SCIPgetTransformedCons(scip, mutation->originalcons, &cons) );
      cr_assert_not_null(cons);
      SCIP_CALL( SCIPsetConsEnforced(scip, cons, FALSE) );
   }
   else if( mutation->operation == 2 )
   {
      SCIP_VAR* var = NULL;
      SCIP_Bool infeasible = FALSE;
      SCIP_CALL( SCIPgetTransformedVar(scip, mutation->originalvar, &var) );
      cr_assert_not_null(var);
      SCIP_CALL( SCIPchgVarType(scip, var, SCIP_VARTYPE_CONTINUOUS, &infeasible) );
      cr_assert_not(infeasible);
   }
   else if( mutation->operation == 3 )
   {
      SCIP_VAR* var = NULL;
      SCIP_Bool infeasible = FALSE;
      SCIP_Bool fixed = FALSE;
      SCIP_CALL( SCIPgetTransformedVar(scip, mutation->originalvar, &var) );
      cr_assert_not_null(var);
      SCIP_CALL( SCIPfixVar(scip, var, 2.0, &infeasible, &fixed) );
      cr_assert_not(infeasible);
      cr_assert_eq(SCIPvarGetStatus(var), SCIP_VARSTATUS_FIXED);
      *nfixedvars += fixed;
   }
   else if( mutation->operation == 4 && mutation->auxiliary == NULL )
   {
      SCIP_VAR* originals[2] = {mutation->originalvar, mutation->secondoriginalvar};
      SCIP_VAR* current[2] = {NULL, NULL};
      SCIP_VAR* linkvars[3];
      SCIP_Real linkcoefs[3] = {1.0, -1.0, -1.0};
      SCIP_Real scalars[2] = {1.0, 1.0};
      SCIP_CONS* link = NULL;
      SCIP_Bool infeasible = FALSE;
      SCIP_Bool aggregated = FALSE;
      int nactive = SCIPgetNVars(scip);
      int nconss = SCIPgetNConss(scip);
      int nfixed = SCIPgetNFixedVars(scip);
      int noriginal = SCIPgetNOrigVars(scip);
      SCIP_CALL( SCIPgetTransformedVars(scip, 2, originals, current) );
      SCIP_CALL( SCIPcreateVarBasic(scip, &mutation->auxiliary, "hidden-sum-owner",
         0.0, 2.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
      SCIP_CALL( SCIPaddVar(scip, mutation->auxiliary) );
      linkvars[0] = mutation->auxiliary;
      linkvars[1] = current[0];
      linkvars[2] = current[1];
      SCIP_CALL( SCIPcreateConsBasicLinear(scip, &link, "hidden-sum-link", 3, linkvars,
         linkcoefs, 0.0, 0.0) );
      SCIP_CALL( SCIPaddCons(scip, link) );
      SCIP_CALL( SCIPmultiaggregateVar(scip, mutation->auxiliary, 2, current, scalars,
         0.0, &infeasible, &aggregated) );
      cr_assert_not(infeasible);
      cr_assert(aggregated);
      cr_assert_eq(SCIPvarGetStatus(mutation->auxiliary), SCIP_VARSTATUS_MULTAGGR);
      cr_assert_not(SCIPvarIsOriginal(mutation->auxiliary));
      SCIP_CALL( SCIPdelCons(scip, link) );
      SCIP_CALL( SCIPreleaseCons(scip, &link) );
      cr_assert_eq(SCIPgetNVars(scip), nactive);
      cr_assert_eq(SCIPgetNConss(scip), nconss);
      cr_assert_eq(SCIPgetNFixedVars(scip), nfixed + 1);
      cr_assert_eq(SCIPgetNOrigVars(scip), noriginal);
      ++*naggrvars;
      ++*naddconss;
      ++*ndelconss;
      *result = SCIP_SUCCESS;
      return SCIP_OKAY;
   }
   else if( mutation->operation == 5 )
   {
      SCIP_VAR* var = NULL;
      SCIP_Bool infeasible = FALSE;
      SCIP_CALL( SCIPgetTransformedVar(scip, mutation->originalvar, &var) );
      cr_assert_not_null(var);
      SCIP_CALL( SCIPchgVarImplType(scip, var, mutation->impltype, &infeasible) );
      cr_assert_not(infeasible);
      cr_assert_eq(SCIPvarGetImplType(var), mutation->impltype);
   }
   else if( mutation->operation == 6 )
   {
      SCIP_CONS* cons = NULL;
      SCIP_EXPR* expression;
      int i;
      SCIP_CALL( SCIPgetTransformedCons(scip, mutation->originalcons, &cons) );
      cr_assert_not_null(cons);
      cr_assert_eq(SCIPexprGetNChildren(SCIPgetExprNonlinear(cons)), 2);
      expression = SCIPexprGetChildren(SCIPgetExprNonlinear(cons))[1];
      for( i = 0; i < 30; ++i )
      {
         cr_assert_eq(SCIPexprGetNChildren(expression), 1);
         expression = SCIPexprGetChildren(expression)[0];
      }
      cr_assert_eq(SCIPexprGetNChildren(expression), 4);
      /* Stabilize an exactly zero constant sum in the current row. Retain
       * all expression owners; the original row still needs its own check. */
      SCIPmultiplyByConstantExprSum(expression, 0.0);
   }
   else if( mutation->operation == 7 )
   {
      SCIP_VAR* var = NULL;
      SCIP_CALL( SCIPgetTransformedVar(scip, mutation->originalvar, &var) );
      SCIP_CALL( SCIPchgVarObj(scip, var, -1.0) );
      ++mutation->nobjectivechanges;
   }
   else if( mutation->operation == 8 )
   {
      SCIP_CONS* current = NULL;
      SCIP_CONS* replacement = NULL;
      SCIP_EXPR* expression;
      SCIP_CALL( SCIPgetTransformedCons(scip, mutation->originalcons, &current) );
      expression = SCIPgetExprNonlinear(current);
      /* Add the replacement in PRESOLVING, when activation initializes the
       * nonlinear variable-expression events before enabling the row. */
      SCIPcaptureExpr(expression);
      SCIP_CALL( SCIPcreateConsNonlinear(scip, &replacement, "unchecked-live-energy", expression,
         SCIPgetLhsNonlinear(current), SCIPgetRhsNonlinear(current),
         SCIPconsIsInitial(current), SCIPconsIsSeparated(current), SCIPconsIsEnforced(current), FALSE,
         SCIPconsIsPropagated(current), SCIPconsIsLocal(current), SCIPconsIsModifiable(current),
         SCIPconsIsDynamic(current), SCIPconsIsRemovable(current)) );
      SCIP_CALL( SCIPreleaseExpr(scip, &expression) );
      SCIP_CALL( SCIPdelCons(scip, current) );
      SCIP_CALL( SCIPaddCons(scip, replacement) );
      cr_assert(SCIPconsIsChecked(mutation->originalcons));
      cr_assert_not(SCIPconsIsOriginal(replacement));
      cr_assert_not(SCIPconsIsChecked(replacement));
      SCIP_CALL( SCIPreleaseCons(scip, &replacement) );
      ++mutation->nreplacedrows;
      ++*ndelconss;
      ++*naddconss;
      *result = SCIP_SUCCESS;
      return SCIP_OKAY;
   }
   *result = SCIP_DIDNOTFIND;
   return SCIP_OKAY;
}

static void setup(struct Fixture* fixture, SCIP_Bool enabled)
{
   memset(fixture, 0, sizeof(*fixture));
   SCIP_CALL( SCIPcreate(&fixture->scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(fixture->scip) );
   SCIP_CALL( SCIPcreateProbBasic(fixture->scip, "finite-cover-regression") );
   SCIP_CALL( SCIPsetIntParam(fixture->scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetIntParam(fixture->scip, "lp/threads", 1) );
   SCIP_CALL( SCIPsetIntParam(fixture->scip, "parallel/maxnthreads", 1) );
   SCIP_CALL( SCIPsetHeuristics(fixture->scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetSeparating(fixture->scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetPresolving(fixture->scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetIntParam(fixture->scip, "presolving/maxrounds", 1) );
   SCIP_CALL( SCIPsetIntParam(fixture->scip, "presolving/finiteenergycover/maxrounds", 1) );
   SCIP_CALL( SCIPsetBoolParam(fixture->scip, "presolving/finiteenergycover/enabled", enabled) );
   SCIP_CALL( SCIPsetLongintParam(fixture->scip, "limits/nodes", 0) );
   SCIP_CALL( SCIPsetRealParam(fixture->scip, "limits/time", 600.0) );
}

static void addVar(struct Fixture* fixture, const char* name, SCIP_Real lb, SCIP_Real ub,
   SCIP_Real obj, SCIP_VARTYPE type)
{
   SCIP_VAR* var = NULL;
   cr_assert_lt(fixture->nvars, NTESTVARS);
   SCIP_CALL( SCIPcreateVarBasic(fixture->scip, &var, name, lb, ub, obj, type) );
   SCIP_CALL( SCIPaddVar(fixture->scip, var) );
   fixture->vars[fixture->nvars++] = var;
}

static void addLinear(struct Fixture* fixture, const char* name, int count,
   SCIP_VAR** vars, SCIP_Real* coefs, SCIP_Real lhs, SCIP_Real rhs)
{
   SCIP_CONS* cons = NULL;
   SCIP_CALL( SCIPcreateConsBasicLinear(fixture->scip, &cons, name, count, vars, coefs, lhs, rhs) );
   SCIP_CALL( SCIPaddCons(fixture->scip, cons) );
   SCIP_CALL( SCIPreleaseCons(fixture->scip, &cons) );
}

static void addQuadratic(struct Fixture* fixture, const char* name, int nlin,
   SCIP_VAR** linvars, SCIP_Real* linear, int nquad, SCIP_VAR** first, SCIP_VAR** second,
   SCIP_Real* quadratic, SCIP_Real lhs, SCIP_Real rhs, SCIP_Bool energy)
{
   SCIP_CONS* cons = NULL;
   SCIP_CALL( SCIPcreateConsQuadraticNonlinear(fixture->scip, &cons, name,
      nlin, linvars, linear, nquad, first, second, quadratic, lhs, rhs,
      TRUE, TRUE, !(energy && fixture->ignoreenergy), !(energy && fixture->ignoreenergy), TRUE,
      FALSE, FALSE, FALSE, FALSE) );
   SCIP_CALL( SCIPaddCons(fixture->scip, cons) );
   if( energy ) fixture->energy = cons;
   else SCIP_CALL( SCIPreleaseCons(fixture->scip, &cons) );
}

static void minimumFiber(struct Fixture* fixture)
{
   SCIP_Real diagonal[3] = {1.0, 1.0, 1.0};
   SCIP_Real linear[3] = {-0.987420882906575, -0.987420882906575, -0.987420882906575};
   int i;
   for( i = 0; i < 3; ++i )
   {
      char name[16];
      (void)SCIPsnprintf(name, sizeof(name), "x%d", i);
      addVar(fixture, name, -1.0, 1.0, -1.0, SCIP_VARTYPE_INTEGER);
   }
   addQuadratic(fixture, "energy", 3, fixture->vars, linear, 3, fixture->vars,
      fixture->vars, diagonal, -SCIPinfinity(fixture->scip), 0.0, TRUE);
}

static void opposingEnergyRows(struct Fixture* fixture, SCIP_Real budget)
{
   SCIP_Real diagonal[12];
   SCIP_Real positive[12];
   SCIP_Real negative[12];
   int i;
   for( i = 0; i < 12; ++i )
   {
      char name[16];
      (void)SCIPsnprintf(name, sizeof(name), "x%d", i);
      addVar(fixture, name, -2.0, 2.0, -1.0, SCIP_VARTYPE_INTEGER);
      diagonal[i] = 1.0;
      positive[i] = 2.0;
      negative[i] = -2.0;
   }
   addQuadratic(fixture, "positive-slope-energy", 12, fixture->vars, positive, 12,
      fixture->vars, fixture->vars, diagonal, -SCIPinfinity(fixture->scip), budget, TRUE);
   addQuadratic(fixture, "negative-slope-energy", 12, fixture->vars, negative, 12,
      fixture->vars, fixture->vars, diagonal, -SCIPinfinity(fixture->scip), budget, FALSE);
}

/** A 2x2 zero-balance fiber is x=(t,-t,-t,t), with |t|<=1 under the energy row. */
static void rectangle(struct Fixture* fixture, SCIP_Bool quadraticobjective, SCIP_Bool cross)
{
   SCIP_Real ones[2] = {1.0, 1.0};
   SCIP_VAR* pair[2];
   SCIP_Real energy[4] = {1.0, 1.0, 1.0, 1.0};
   int i;
   for( i = 0; i < 4; ++i )
   {
      char name[16];
      (void)SCIPsnprintf(name, sizeof(name), "x%d", i);
      addVar(fixture, name, -2.0, 2.0, !quadraticobjective && i == 0 ? -1.0 : 0.0, SCIP_VARTYPE_INTEGER);
   }
   pair[0] = fixture->vars[0]; pair[1] = fixture->vars[1];
   addLinear(fixture, "row0", 2, pair, ones, 0.0, 0.0);
   pair[0] = fixture->vars[2]; pair[1] = fixture->vars[3];
   addLinear(fixture, "row1", 2, pair, ones, 0.0, 0.0);
   pair[0] = fixture->vars[0]; pair[1] = fixture->vars[2];
   addLinear(fixture, "col0", 2, pair, ones, 0.0, 0.0);
   pair[0] = fixture->vars[1]; pair[1] = fixture->vars[3];
   addLinear(fixture, "col1", 2, pair, ones, 0.0, 0.0);
   addQuadratic(fixture, "energy", 0, NULL, NULL, 4, fixture->vars, fixture->vars,
      energy, -SCIPinfinity(fixture->scip), 5.0, TRUE);
   if( quadraticobjective )
   {
      SCIP_VAR* carrier[1];
      SCIP_Real linear[1] = {-1.0};
      addVar(fixture, "tau", -SCIPinfinity(fixture->scip), SCIPinfinity(fixture->scip), 1.0, SCIP_VARTYPE_CONTINUOUS);
      carrier[0] = fixture->vars[4];
      if( !cross )
      {
         SCIP_Real objective[4] = {-1.0, -2.0, -2.0, -4.0};
         addQuadratic(fixture, "objective-carrier", 1, carrier, linear, 4,
            fixture->vars, fixture->vars, objective, 0.0, 0.0, FALSE);
      }
      else
      {
         SCIP_VAR* first[2] = {fixture->vars[0], fixture->vars[1]};
         SCIP_VAR* second[2] = {fixture->vars[3], fixture->vars[2]};
         SCIP_Real objective[2] = {-2.0, -1.0};
         SCIP_VAR* linearvars[2] = {fixture->vars[0], fixture->vars[4]};
         SCIP_Real affine[2] = {-1.0, -1.0};
         addQuadratic(fixture, "objective-carrier", 2, linearvars, affine, 2,
            first, second, objective, 0.0, 0.0, FALSE);
      }
   }
}

static int featureFixings(struct Fixture* fixture)
{
   SCIP_PRESOL* presol = SCIPfindPresol(fixture->scip, "finiteenergycover");
   cr_assert_not_null(presol);
   return SCIPpresolGetNFixedVars(presol);
}

static void teardown(struct Fixture* fixture)
{
   int i;
   if( fixture->mutation.auxiliary != NULL )
      SCIP_CALL( SCIPreleaseVar(fixture->scip, &fixture->mutation.auxiliary) );
   if( fixture->energy != NULL ) SCIP_CALL( SCIPreleaseCons(fixture->scip, &fixture->energy) );
   for( i = 0; i < fixture->nvars; ++i ) SCIP_CALL( SCIPreleaseVar(fixture->scip, &fixture->vars[i]) );
   SCIP_CALL( SCIPfree(&fixture->scip) );
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

static void requireOptimal(struct Fixture* fixture, SCIP_Real objective, int nfixed)
{
   /* One root node lets SCIP finish the constant residual after certified
    * fixings. A zero-node limit stops before that final native processing. */
   SCIP_CALL( SCIPsetLongintParam(fixture->scip, "limits/nodes", 1) );
   SCIP_CALL( SCIPsolve(fixture->scip) );
   cr_assert_eq(featureFixings(fixture), nfixed, "status=%d, nvars=%d",
      (int)SCIPgetStatus(fixture->scip), SCIPgetNVars(fixture->scip));
   cr_assert_eq(SCIPgetStatus(fixture->scip), SCIP_STATUS_OPTIMAL,
      "feature fixed%d variables; status=%d", featureFixings(fixture), (int)SCIPgetStatus(fixture->scip));
   cr_assert_not_null(SCIPgetBestSol(fixture->scip));
   cr_assert_float_eq(SCIPgetPrimalbound(fixture->scip), objective, 1e-9);
}

static void installMutation(struct Fixture* fixture, int operation)
{
   SCIP_PRESOL* presol = NULL;
   fixture->mutation.operation = operation;
   fixture->mutation.originalvar = fixture->vars[0];
   fixture->mutation.secondoriginalvar = fixture->nvars > 1 ? fixture->vars[1] : NULL;
   fixture->mutation.originalcons = fixture->energy;
   SCIP_CALL( SCIPincludePresolBasic(fixture->scip, &presol, "mutate-live-model",
      "test a change before finite-cover presolving", 13000000, 1, SCIP_PRESOLTIMING_FAST,
      mutateLiveModel, (SCIP_PRESOLDATA*)&fixture->mutation) );
}

static void installMutatingEvent(struct Fixture* fixture, SCIP_EVENTTYPE eventtype, const char* name)
{
   SCIP_EVENTHDLR* eventhdlr = NULL;
   fixture->eventmutation.eventtype = eventtype;
   fixture->eventmutation.originalvar = fixture->vars[0];
   fixture->eventmutation.originalcons = fixture->energy;
   SCIP_CALL( SCIPincludeEventhdlrBasic(fixture->scip, &eventhdlr, name,
      "an unknown callback that mutates the attached energy expression",
      executeMutatingEvent, (SCIP_EVENTHDLRDATA*)&fixture->eventmutation) );
   SCIP_CALL( SCIPsetEventhdlrInit(fixture->scip, eventhdlr, initMutatingEvent) );
   SCIP_CALL( SCIPsetEventhdlrExit(fixture->scip, eventhdlr, exitMutatingEvent) );
}

static void requireUnknownEventRefusal(SCIP_EVENTTYPE eventtype, const char* name)
{
   struct Fixture fixture;
   int enabled;
   for( enabled = 0; enabled < 2; ++enabled )
   {
      SCIP_EXPR* expression;
      setup(&fixture, enabled);
      minimumFiber(&fixture);
      installMutatingEvent(&fixture, eventtype, name);
      /* No search nodes or heuristics run. A source-cover publication would
       * emit BESTSOLFOUND and its fixings would emit bound-change events. */
      SCIP_CALL( SCIPpresolve(fixture.scip) );
      cr_assert_eq(fixture.eventmutation.ninit, 1);
      cr_assert_eq(featureFixings(&fixture), 0);
      cr_assert_eq(fixture.eventmutation.ncalls, 0);
      expression = SCIPgetExprNonlinear(fixture.eventmutation.currentcons);
      cr_assert_str_eq(SCIPexprhdlrGetName(SCIPexprGetHdlr(expression)), "sum");
      cr_assert_float_eq(SCIPgetConstantExprSum(expression), 0.0, 1e-12);
      teardown(&fixture);
      cr_assert_eq(fixture.eventmutation.nexit, 1);
   }
}

Test(finiteenergycover, minimum_fiber_on_and_off)
{
   struct Fixture fixture;
   setup(&fixture, TRUE);
   minimumFiber(&fixture);
   requireOptimal(&fixture, 0.0, 3);
   teardown(&fixture);

   setup(&fixture, FALSE);
   minimumFiber(&fixture);
   SCIP_CALL( SCIPpresolve(fixture.scip) );
   cr_assert_eq(featureFixings(&fixture), 0);
   teardown(&fixture);
}

static void requireOpposingEnergySingleton(SCIP_Real budget)
{
   struct Fixture fixture;
   int enabled;
   for( enabled = 0; enabled < 2; ++enabled )
   {
      int i;
      setup(&fixture, enabled);
      /* Ordinary presolvers remove the constant residual rows after the
       * certified fixings; disabling that cleanup leaves a node-limit status. */
      SCIP_CALL( SCIPsetPresolving(fixture.scip, SCIP_PARAMSETTING_DEFAULT, TRUE) );
      opposingEnergyRows(&fixture, budget);
      /* The only source rows are q+ and q-. Their exact midpoint is
       * sum(x_i^2)<=budget; for 0<=budget<1 it admits only zero. Neither
       * source row has a singleton integer minimum fiber by itself. */
      SCIP_CALL( SCIPsolve(fixture.scip) );
      cr_assert_eq(SCIPgetNNodes(fixture.scip), 0);
      if( enabled )
      {
         cr_assert_eq(featureFixings(&fixture), 12);
         cr_assert_eq(SCIPgetStatus(fixture.scip), SCIP_STATUS_OPTIMAL);
         cr_assert_not_null(SCIPgetBestSol(fixture.scip));
         cr_assert_float_eq(SCIPgetPrimalbound(fixture.scip), 0.0, 1e-9);
         for( i = 0; i < 12; ++i )
            cr_assert_float_eq(SCIPgetSolVal(fixture.scip, SCIPgetBestSol(fixture.scip), fixture.vars[i]), 0.0, 1e-9);
      }
      else
      {
         cr_assert_eq(featureFixings(&fixture), 0);
         cr_assert_eq(SCIPgetStatus(fixture.scip), SCIP_STATUS_NODELIMIT);
      }
      teardown(&fixture);
   }
}

Test(finiteenergycover, midpoint_zero_budget_singleton)
{
   requireOpposingEnergySingleton(0.0);
}

Test(finiteenergycover, midpoint_positive_budget_singleton)
{
   requireOpposingEnergySingleton(0.75);
}

Test(finiteenergycover, rectangle_objectives)
{
   struct Fixture fixture;
   setup(&fixture, TRUE);
   rectangle(&fixture, TRUE, FALSE);
   requireOptimal(&fixture, -9.0, 5);
   teardown(&fixture);

   setup(&fixture, TRUE);
   rectangle(&fixture, TRUE, TRUE);
   requireOptimal(&fixture, -4.0, 5);
   teardown(&fixture);
}

Test(finiteenergycover, carrier_epigraph_hypograph_and_mixed_objective)
{
   struct Fixture fixture;
   int mode;
   for( mode = 0; mode < 3; ++mode )
   {
      SCIP_VAR* carrier[1];
      SCIP_Real carriercoef[1] = {-1.0};
      SCIP_Real quadratic[3] = {-1.0, -1.0, -1.0};
      int i;
      setup(&fixture, TRUE);
      minimumFiber(&fixture);
      if( mode != 2 )
         for( i = 0; i < 3; ++i ) SCIP_CALL( SCIPchgVarObj(fixture.scip, fixture.vars[i], 0.0) );
      if( mode == 1 ) SCIP_CALL( SCIPsetObjsense(fixture.scip, SCIP_OBJSENSE_MAXIMIZE) );
      addVar(&fixture, "tau", -SCIPinfinity(fixture.scip), SCIPinfinity(fixture.scip), 1.0, SCIP_VARTYPE_CONTINUOUS);
      carrier[0] = fixture.vars[3];
      /* tau = 5-sum(x_i^2) at the optimizing side. Mode0 is an epigraph,
       * mode1 a maximizing hypograph, and mode2 has an equality plus the
       * original direct linear objective coefficients on integer variables. */
      addQuadratic(&fixture, "objective-carrier", 1, carrier, carriercoef, 3,
         fixture.vars, fixture.vars, quadratic,
         mode == 0 ? -SCIPinfinity(fixture.scip) : -5.0,
         mode == 1 ? SCIPinfinity(fixture.scip) : -5.0, FALSE);
      requireOptimal(&fixture, 5.0, 4);
      teardown(&fixture);
   }
}

Test(finiteenergycover, weighted_binary_parallel_edges)
{
   struct Fixture fixture;
   SCIP_Real first[2] = {1.0, 2.0};
   SCIP_Real second[2] = {-3.0, -6.0};
   setup(&fixture, TRUE);
   addVar(&fixture, "x0", 0.0, 1.0, -1.0, SCIP_VARTYPE_BINARY);
   addVar(&fixture, "x1", 0.0, 1.0, -4.0, SCIP_VARTYPE_BINARY);
   addLinear(&fixture, "balance0", 2, fixture.vars, first, 2.0, 2.0);
   addLinear(&fixture, "balance1", 2, fixture.vars, second, -6.0, -6.0);
   requireOptimal(&fixture, -4.0, 2);
   teardown(&fixture);
}

static void binaryTriangle(struct Fixture* fixture)
{
   SCIP_VAR* pair[2];
   SCIP_Real coefficients[2] = {1.0, -1.0};
   int i;
   addVar(fixture, "x0", 0.0, 1.0, -1.0, SCIP_VARTYPE_BINARY);
   addVar(fixture, "x1", 0.0, 1.0, -1.0, SCIP_VARTYPE_BINARY);
   addVar(fixture, "x2", 0.0, 1.0, -1.0, SCIP_VARTYPE_BINARY);
   for( i = 0; i < 3; ++i )
   {
      char name[16];
      pair[0] = fixture->vars[i]; pair[1] = fixture->vars[(i + 1) % 3];
      (void)SCIPsnprintf(name, sizeof(name), "balance%d", i);
      addLinear(fixture, name, 2, pair, coefficients, 0.0, 0.0);
   }
}

Test(finiteenergycover, signed_binary_triangle)
{
   struct Fixture fixture;
   setup(&fixture, TRUE);
   binaryTriangle(&fixture);
   requireOptimal(&fixture, -3.0, 3);
   teardown(&fixture);
}

Test(finiteenergycover, hidden_multiaggregation_owner)
{
   struct Fixture fixture;
   int enabled;
   for( enabled = 0; enabled < 2; ++enabled )
   {
      int i;
      setup(&fixture, enabled);
      binaryTriangle(&fixture);
      installMutation(&fixture, 4);
      /* This is an equivalent bounded auxiliary extension: x0+x1 is in
       * [0,2]. Its redundant link is eliminated while a transformed-only
       * MULTAGGR owner remains outside the complete original source. The
       * conservative admission rule must refuse that untracked owner. */
      SCIP_CALL( SCIPsetLongintParam(fixture.scip, "limits/nodes", 100) );
      SCIP_CALL( SCIPsolve(fixture.scip) );
      cr_assert_not_null(fixture.mutation.auxiliary);
      cr_assert_eq(SCIPvarGetStatus(fixture.mutation.auxiliary), SCIP_VARSTATUS_MULTAGGR);
      cr_assert_eq(featureFixings(&fixture), 0);
      cr_assert_eq(SCIPgetStatus(fixture.scip), SCIP_STATUS_OPTIMAL);
      cr_assert_float_eq(SCIPgetPrimalbound(fixture.scip), -3.0, 1e-9);
      for( i = 0; i < 3; ++i )
         cr_assert_float_eq(SCIPgetSolVal(fixture.scip, SCIPgetBestSol(fixture.scip), fixture.vars[i]), 1.0, 1e-9);
      teardown(&fixture);
   }
}

Test(finiteenergycover, implied_integral_objective_carrier)
{
   struct Fixture fixture;
   SCIP_IMPLINTTYPE types[2] = {SCIP_IMPLINTTYPE_WEAK, SCIP_IMPLINTTYPE_STRONG};
   int i;
   for( i = 0; i < 2; ++i )
   {
      setup(&fixture, TRUE);
      rectangle(&fixture, TRUE, FALSE);
      installMutation(&fixture, 5);
      fixture.mutation.originalvar = fixture.vars[4];
      fixture.mutation.impltype = types[i];
      SCIP_CALL( SCIPpresolve(fixture.scip) );
      cr_assert_eq(featureFixings(&fixture), 0);
      teardown(&fixture);
   }
}

Test(finiteenergycover, native_clique_metadata_changes_optimum)
{
   struct Fixture fixture;
   int enabled;
   for( enabled = 0; enabled < 2; ++enabled )
   {
      SCIP_VAR* current[2] = {NULL, NULL};
      SCIP_Bool infeasible = FALSE;
      int changes = 0;
      int i;
      setup(&fixture, enabled);
      binaryTriangle(&fixture);
      /* Native clique metadata is processed by ordinary presolving. The
       * controlled source-only fixtures disable that machinery; this one
       * restores it so both complete solves enforce the declared clique. */
      SCIP_CALL( SCIPsetPresolving(fixture.scip, SCIP_PARAMSETTING_DEFAULT, TRUE) );
      SCIP_CALL( SCIPsetBoolParam(fixture.scip, "presolving/finiteenergycover/enabled", enabled) );
      SCIP_CALL( SCIPtransformProb(fixture.scip) );
      SCIP_CALL( SCIPgetTransformedVars(fixture.scip, 2, fixture.vars, current) );
      /* The explicit rows permit all zeros or all ones. Native clique
       * metadata excludes all ones without adding an explicit source row. */
      SCIP_CALL( SCIPaddClique(fixture.scip, current, NULL, 2, FALSE, &infeasible, &changes) );
      cr_assert_not(infeasible);
      cr_assert_gt(SCIPvarGetNCliques(current[0], TRUE), 0);
      SCIP_CALL( SCIPsetLongintParam(fixture.scip, "limits/nodes", 100) );
      SCIP_CALL( SCIPsolve(fixture.scip) );
      cr_assert_eq(SCIPgetStatus(fixture.scip), SCIP_STATUS_OPTIMAL);
      cr_assert_float_eq(SCIPgetPrimalbound(fixture.scip), 0.0, 1e-9);
      cr_assert_eq(featureFixings(&fixture), 0);
      for( i = 0; i < 3; ++i )
         cr_assert_float_eq(SCIPgetSolVal(fixture.scip, SCIPgetBestSol(fixture.scip), fixture.vars[i]), 0.0, 1e-9);
      teardown(&fixture);
   }
}

Test(finiteenergycover, extra_transformed_constraint)
{
   struct Fixture fixture;
   SCIP_VAR* current = NULL;
   SCIP_Real coefficient = 1.0;
   setup(&fixture, TRUE);
   rectangle(&fixture, FALSE, FALSE);
   SCIP_CALL( SCIPtransformProb(fixture.scip) );
   SCIP_CALL( SCIPgetTransformedVar(fixture.scip, fixture.vars[0], &current) );
   addLinear(&fixture, "added-after-transform", 1, &current, &coefficient,
      -SCIPinfinity(fixture.scip), 0.0);
   SCIP_CALL( SCIPpresolve(fixture.scip) );
   cr_assert_eq(featureFixings(&fixture), 0);
   teardown(&fixture);
}

Test(finiteenergycover, changed_live_expression)
{
   struct Fixture fixture;
   int enabled;
   for( enabled = 0; enabled < 2; ++enabled )
   {
      SCIP_CONS* current = NULL;
      SCIP_EXPR* expression;
      int i;
      setup(&fixture, enabled);
      minimumFiber(&fixture);
      SCIP_CALL( SCIPtransformProb(fixture.scip) );
      SCIP_CALL( SCIPgetTransformedCons(fixture.scip, fixture.energy, &current) );
      expression = SCIPgetExprNonlinear(current);
      cr_assert_str_eq(SCIPexprhdlrGetName(SCIPexprGetHdlr(expression)), "sum");
      /* The original zero-energy fiber was a singleton. The relaxed live
       * row permits all ones, which attain the box objective bound -3. */
      SCIPsetConstantExprSum(expression, -100.0);
      SCIP_CALL( SCIPsetLongintParam(fixture.scip, "limits/nodes", 1) );
      SCIP_CALL( SCIPsolve(fixture.scip) );
      cr_assert_eq(SCIPgetStatus(fixture.scip), SCIP_STATUS_OPTIMAL);
      cr_assert_float_eq(SCIPgetPrimalbound(fixture.scip), -3.0, 1e-9);
      cr_assert_eq(featureFixings(&fixture), 0);
      for( i = 0; i < 3; ++i )
         cr_assert_float_eq(SCIPgetSolVal(fixture.scip, SCIPgetBestSol(fixture.scip), fixture.vars[i]), 1.0, 1e-9);
      teardown(&fixture);
   }
}

Test(finiteenergycover, changed_live_objective_orientation)
{
   struct Fixture fixture;
   int enabled;
   for( enabled = 0; enabled < 2; ++enabled )
   {
      SCIP_VAR* current = NULL;
      setup(&fixture, enabled);
      rectangle(&fixture, FALSE, FALSE);
      SCIP_CALL( SCIPchgVarObj(fixture.scip, fixture.vars[0], 1.0) );
      /* Operation 7 changes only the live objective in presolving, at
       * priority 13000000 before finiteenergycover at 12000000. */
      installMutation(&fixture, 7);
      /* The live objective chooses t=+1; the source objective chose t=-1.
       * Ordinary branching may use more than one root-processing node. */
      SCIP_CALL( SCIPsetLongintParam(fixture.scip, "limits/nodes", 100) );
      SCIP_CALL( SCIPsolve(fixture.scip) );
      cr_assert_eq(fixture.mutation.nobjectivechanges, 1);
      SCIP_CALL( SCIPgetTransformedVar(fixture.scip, fixture.vars[0], &current) );
      cr_assert_eq(SCIPgetStatus(fixture.scip), SCIP_STATUS_OPTIMAL);
      cr_assert_float_eq(SCIPgetPrimalbound(fixture.scip), -1.0, 1e-9);
      cr_assert_float_eq(SCIPgetSolVal(fixture.scip, SCIPgetBestSol(fixture.scip), current), 1.0, 1e-9);
      cr_assert_eq(featureFixings(&fixture), 0);
      teardown(&fixture);
   }
}

Test(finiteenergycover, relaxed_live_integrality)
{
   struct Fixture fixture;
   setup(&fixture, TRUE);
   minimumFiber(&fixture);
   installMutation(&fixture, 2);
   SCIP_CALL( SCIPpresolve(fixture.scip) );
   cr_assert_eq(featureFixings(&fixture), 0);
   teardown(&fixture);
}

Test(finiteenergycover, disabled_or_unchecked_live_row)
{
   struct Fixture fixture;
   int operation;
   for( operation = 0; operation < 2; ++operation )
   {
      setup(&fixture, TRUE);
      minimumFiber(&fixture);
      if( operation == 0 )
      {
         SCIP_CONS* current = NULL;
         SCIP_CALL( SCIPtransformProb(fixture.scip) );
         SCIP_CALL( SCIPgetTransformedCons(fixture.scip, fixture.energy, &current) );
         SCIP_CALL( SCIPdisableCons(fixture.scip, current) );
      }
      else
         installMutation(&fixture, 8);
      SCIP_CALL( SCIPpresolve(fixture.scip) );
      if( operation == 1 ) cr_assert_eq(fixture.mutation.nreplacedrows, 1);
      cr_assert_eq(featureFixings(&fixture), 0);
      teardown(&fixture);
   }
}

Test(finiteenergycover, ignored_original_row_does_not_constrain_optimum)
{
   struct Fixture fixture;
   int enabled;
   for( enabled = 0; enabled < 2; ++enabled )
   {
      SCIP_CONS* current = NULL;
      int i;
      setup(&fixture, enabled);
      fixture.ignoreenergy = TRUE;
      minimumFiber(&fixture);
      cr_assert_not(SCIPconsIsChecked(fixture.energy));
      cr_assert_not(SCIPconsIsEnforced(fixture.energy));
      SCIP_CALL( SCIPtransformProb(fixture.scip) );
      SCIP_CALL( SCIPgetTransformedCons(fixture.scip, fixture.energy, &current) );
      cr_assert_not_null(current);
      SCIP_CALL( SCIPcaptureCons(fixture.scip, current) );
      /* The retained original row has no checking or enforcement authority.
       * Remove its disabled counterpart too: a disabled nonlinear row can
       * otherwise still initialize its auxiliary LP relaxation. */
      SCIP_CALL( SCIPdisableCons(fixture.scip, current) );
      SCIP_CALL( SCIPdelCons(fixture.scip, current) );
      cr_assert_eq(SCIPgetNOrigConss(fixture.scip), 1);
      cr_assert_eq(SCIPgetOrigConss(fixture.scip)[0], fixture.energy);
      SCIP_CALL( SCIPsetLongintParam(fixture.scip, "limits/nodes", 1) );
      SCIP_CALL( SCIPsolve(fixture.scip) );
      cr_assert_eq(SCIPgetStatus(fixture.scip), SCIP_STATUS_OPTIMAL);
      cr_assert_float_eq(SCIPgetPrimalbound(fixture.scip), -3.0, 1e-9,
         "enabled=%d objective=%g active=%d enabledrow=%d checked=%d enforced=%d", enabled,
         SCIPgetPrimalbound(fixture.scip), SCIPconsIsActive(current), SCIPconsIsEnabled(current),
         SCIPconsIsChecked(current), SCIPconsIsEnforced(current));
      cr_assert_eq(featureFixings(&fixture), 0);
      for( i = 0; i < 3; ++i )
         cr_assert_float_eq(SCIPgetSolVal(fixture.scip, SCIPgetBestSol(fixture.scip), fixture.vars[i]), 1.0, 1e-9);
      SCIP_CALL( SCIPreleaseCons(fixture.scip, &current) );
      teardown(&fixture);
   }
}

Test(finiteenergycover, unenforced_live_row)
{
   struct Fixture fixture;
   setup(&fixture, TRUE);
   minimumFiber(&fixture);
   installMutation(&fixture, 1);
   SCIP_CALL( SCIPpresolve(fixture.scip) );
   cr_assert_eq(featureFixings(&fixture), 0);
   teardown(&fixture);
}

static SCIP_DECL_CONSENFOLP(hiddenEnfolp)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}
static SCIP_DECL_CONSENFOPS(hiddenEnfops)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}
static SCIP_DECL_CONSCHECK(hiddenCheck)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}
static SCIP_DECL_CONSLOCK(hiddenLock)
{
   return SCIP_OKAY;
}

Test(finiteenergycover, unknown_handler_without_rows)
{
   struct Fixture fixture;
   SCIP_CONSHDLR* handler = NULL;
   setup(&fixture, TRUE);
   minimumFiber(&fixture);
   SCIP_CALL( SCIPincludeConshdlrBasic(fixture.scip, &handler, "unmodeled-checker",
      "a checker whose semantics are not in source rows", 1, 1, 1, FALSE,
      hiddenEnfolp, hiddenEnfops, hiddenCheck, hiddenLock, NULL) );
   SCIP_CALL( SCIPpresolve(fixture.scip) );
   cr_assert_eq(featureFixings(&fixture), 0);
   teardown(&fixture);
}

Test(finiteenergycover, unsupported_child_under_zero_coefficient)
{
   struct Fixture fixture;
   SCIP_EXPR* variable = NULL;
   SCIP_EXPR* shifted = NULL;
   SCIP_EXPR* logarithm = NULL;
   SCIP_EXPR* energy;
   setup(&fixture, TRUE);
   rectangle(&fixture, TRUE, FALSE);
   SCIP_CALL( SCIPcreateExprVar(fixture.scip, &variable, fixture.vars[0], NULL, NULL) );
   SCIP_CALL( SCIPcreateExprSum(fixture.scip, &shifted, 1, &variable, NULL, 3.0, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprLog(fixture.scip, &logarithm, shifted, NULL, NULL) );
   energy = SCIPgetExprNonlinear(fixture.energy);
   cr_assert_str_eq(SCIPexprhdlrGetName(SCIPexprGetHdlr(energy)), "sum");
   /* x0+3 is positive throughout[-2,2]. This is a source-grammar refusal,
    * even if transformation simplifies the zero coefficient away. */
   SCIP_CALL( SCIPappendExprSumExpr(fixture.scip, energy, logarithm, 0.0) );
   SCIP_CALL( SCIPreleaseExpr(fixture.scip, &logarithm) );
   SCIP_CALL( SCIPreleaseExpr(fixture.scip, &shifted) );
   SCIP_CALL( SCIPreleaseExpr(fixture.scip, &variable) );
   SCIP_CALL( SCIPpresolve(fixture.scip) );
   cr_assert_eq(featureFixings(&fixture), 0);
   teardown(&fixture);
}

Test(finiteenergycover, original_expression_evaluation_before_fixings)
{
   int invalid;
   for( invalid = 0; invalid < 2; ++invalid )
   {
      struct Fixture fixture;
      SCIP_EXPR* constants[4];
      SCIP_EXPR* chain = NULL;
      SCIP_EXPR* wrapped = NULL;
      SCIP_EXPR* children[2];
      SCIP_Real values[4];
      SCIP_Real ones[4] = {1.0, 1.0, 1.0, 1.0};
      SCIP_Real coefficients[2] = {1.0, 0.0};
      SCIP_Real factor = 1099511627776.0;
      SCIP_Real linear = -2.0;
      SCIP_Real quadratic = 1.0;
      SCIP_SOL* solution = NULL;
      SCIP_Bool originalfeasible = FALSE;
      SCIP_Bool currentfeasible = FALSE;
      int i;
      setup(&fixture, TRUE);
      addVar(&fixture, "x", -2.0, 2.0, -1.0, SCIP_VARTYPE_INTEGER);
      addQuadratic(&fixture, "energy", 1, fixture.vars, &linear, 1,
         fixture.vars, fixture.vars, &quadratic, -SCIPinfinity(fixture.scip), -1.0, TRUE);
      /* Both sums are exactly zero. Binary64 evaluation loses the +1 next
       * to 2^59; repeated scaling then gives an invalid numerical child.
       * The 2^20 control evaluates to zero throughout and must still certify. */
      values[0] = invalid ? 576460752303423488.0 : 1048576.0;
      values[1] = 1.0;
      values[2] = -values[0];
      values[3] = -1.0;
      for( i = 0; i < 4; ++i )
         SCIP_CALL( SCIPcreateExprValue(fixture.scip, &constants[i], values[i], NULL, NULL) );
      SCIP_CALL( SCIPcreateExprSum(fixture.scip, &chain, 4, constants, ones, 0.0, NULL, NULL) );
      for( i = 0; i < 4; ++i ) SCIP_CALL( SCIPreleaseExpr(fixture.scip, &constants[i]) );
      for( i = 0; i < 30; ++i )
      {
         SCIP_EXPR* next = NULL;
         SCIP_CALL( SCIPcreateExprSum(fixture.scip, &next, 1, &chain, &factor, 0.0, NULL, NULL) );
         SCIP_CALL( SCIPreleaseExpr(fixture.scip, &chain) );
         chain = next;
      }
      children[0] = SCIPgetExprNonlinear(fixture.energy);
      children[1] = chain;
      SCIP_CALL( SCIPcreateExprSum(fixture.scip, &wrapped, 2, children, coefficients, 0.0, NULL, NULL) );
      SCIP_CALL( SCIPchgExprNonlinear(fixture.scip, fixture.energy, wrapped) );
      SCIP_CALL( SCIPreleaseExpr(fixture.scip, &wrapped) );
      SCIP_CALL( SCIPreleaseExpr(fixture.scip, &chain) );
      installMutation(&fixture, 6);
      SCIP_CALL( SCIPpresolve(fixture.scip) );
      cr_assert_eq(featureFixings(&fixture), invalid ? 0 : 1,
         "invalid=%d, feature fixed%d coordinates", invalid, featureFixings(&fixture));
      SCIP_CALL( SCIPcreateSol(fixture.scip, &solution, NULL) );
      SCIP_CALL( SCIPsetSolVal(fixture.scip, solution, fixture.vars[0], 1.0) );
      SCIP_CALL( SCIPcheckSolOrig(fixture.scip, solution, &originalfeasible, FALSE, TRUE) );
      SCIP_CALL( SCIPcheckSol(fixture.scip, solution, FALSE, TRUE, TRUE, TRUE, TRUE, &currentfeasible) );
      cr_assert_eq(originalfeasible, !invalid);
      cr_assert(currentfeasible);
      SCIP_CALL( SCIPfreeSol(fixture.scip, &solution) );
      teardown(&fixture);
   }
}

Test(finiteenergycover, active_solution_counting)
{
   struct Fixture fixture;
   setup(&fixture, TRUE);
   minimumFiber(&fixture);
   SCIP_CALL( SCIPsetBoolParam(fixture.scip, "constraints/countsols/active", TRUE) );
   SCIP_CALL( SCIPpresolve(fixture.scip) );
   cr_assert_eq(featureFixings(&fixture), 0);
   teardown(&fixture);
}

Test(finiteenergycover, unknown_best_solution_callback)
{
   requireUnknownEventRefusal(SCIP_EVENTTYPE_BESTSOLFOUND, "mutate-cover-on-best-solution");
}

Test(finiteenergycover, unknown_bound_change_callback)
{
   requireUnknownEventRefusal(SCIP_EVENTTYPE_BOUNDCHANGED, "mutate-cover-on-bound-change");
}

Test(finiteenergycover, fixed_scalar_objective_offset)
{
   struct Fixture fixture;
   setup(&fixture, TRUE);
   minimumFiber(&fixture);
   addVar(&fixture, "offset", 2.0, 2.0, 3.0, SCIP_VARTYPE_CONTINUOUS);
   installMutation(&fixture, 3);
   fixture.mutation.originalvar = fixture.vars[3];
   /* The preceding presolver deactivates the fixed variable. The finite
    * cover must substitute it exactly and preserve its objective offset. */
   requireOptimal(&fixture, 6.0, 3);
   teardown(&fixture);
}

Test(finiteenergycover, strong_dual_permission)
{
   struct Fixture fixture;
   setup(&fixture, TRUE);
   minimumFiber(&fixture);
   SCIP_CALL( SCIPsetBoolParam(fixture.scip, "misc/allowstrongdualreds", FALSE) );
   SCIP_CALL( SCIPpresolve(fixture.scip) );
   cr_assert_eq(featureFixings(&fixture), 0);
   teardown(&fixture);
}

Test(finiteenergycover, plugin_copy_preserves_explicit_option)
{
   struct Fixture fixture;
   SCIP* target = NULL;
   SCIP_Bool valid = FALSE;
   SCIP_Bool enabled = TRUE;
   setup(&fixture, TRUE);
   minimumFiber(&fixture);
   SCIP_CALL( SCIPcreate(&target) );
   SCIP_CALL( SCIPcopyOrig(fixture.scip, target, NULL, NULL, "copy", TRUE, FALSE, FALSE, &valid) );
   cr_assert(valid);
   cr_assert_not_null(SCIPfindPresol(target, "finiteenergycover"));
   SCIP_CALL( SCIPgetBoolParam(target, "presolving/finiteenergycover/enabled", &enabled) );
   cr_assert(enabled);
   SCIP_CALL( SCIPsetLongintParam(target, "limits/nodes", 1) );
   SCIP_CALL( SCIPsolve(target) );
   cr_assert_eq(SCIPpresolGetNFixedVars(SCIPfindPresol(target, "finiteenergycover")), 3);
   cr_assert_float_eq(SCIPgetPrimalbound(target), 0.0, 1e-9);
   SCIP_CALL( SCIPfree(&target) );
   teardown(&fixture);
}
