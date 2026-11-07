/* Apache-2.0. Standalone tests: no optional test framework required. */
#include "scip/composite_interval.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr.h"
#include "scip/intervalarith.h"
#include "scip/nlhdlr.h"
#include "scip/pub_nlhdlr.h"
#include "scip/pub_message.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define CHECK(x)                                                                                                  \
   do                                                                                                             \
   {                                                                                                              \
      if (!(x))                                                                                                   \
      {                                                                                                           \
         fprintf (stderr, "check failed at %s:%d: %s\n", __FILE__, __LINE__, #x);                                 \
         exit (1);                                                                                                \
      }                                                                                                           \
   } while (0)
#define CALL(x) CHECK ((x) == SCIP_OKAY)
static int markerlines, markerapplicable, markeracted;
static SCIP_DECL_MESSAGEINFO (checkmarker)
{
   const char* prefix = "[feature] name=composite ";
   int applicable, acted, end = -1;
   SCIP_Real seconds;
   if (strncmp (msg, prefix, strlen (prefix)) != 0)
      return;
   CHECK (sscanf (msg, "[feature] name=composite applicable=%d acted=%d seconds=%lf%n", &applicable,
                  &acted, &seconds, &end) == 3);
   CHECK (end >= 0 && msg[end] == '\n' && msg[end + 1] == '\0');
   CHECK ((applicable == 0 || applicable == 1) && (acted == 0 || acted == 1));
   CHECK (isfinite (seconds) && seconds >= 0);
   markerlines++;
   markerapplicable |= applicable;
   markeracted |= acted;
}
static void
arithmetic (void)
{
   int i;
   CI v;
   double x;
   for (i = -2400; i <= 2400; i++)
   {
      x = i / 8.0;
      v = cexppt (x);
      CHECK ((long double)v.lo <= expl ((long double)x));
      CHECK (expl ((long double)x) <= (long double)v.hi);
      x = ldexp (1.0 + (i + 2400) / 4801.0, i / 3);
      v = clogpt (x);
      CHECK ((long double)v.lo <= logl ((long double)x));
      CHECK (logl ((long double)x) <= (long double)v.hi);
      v = csqrtpt (x);
      CHECK ((long double)v.lo <= sqrtl ((long double)x));
      CHECK (sqrtl ((long double)x) <= (long double)v.hi);
   }
   v = cw (ci (-2, -1), 100);
   CHECK (!finiteci (v));
   v = cw (ci (-2, 3), 2);
   CHECK (v.lo <= 0 && v.hi >= 9);
   v = cl (ci (-1, 2));
   CHECK (isinf (v.lo) && v.lo < 0 && v.hi >= log (2.0));
   v = cw (ci (0, 4), .5);
   CHECK (v.lo <= 0 && v.hi >= 2);
}
static void
interval_boundary (void)
{
   SCIP_INTERVAL lower = { 1e21, SCIP_INTERVAL_INFINITY };
   SCIP_INTERVAL upper = { -SCIP_INTERVAL_INFINITY, -1e21 };
   SCIP_INTERVAL r = convert (ci (2 * SCIP_INTERVAL_INFINITY, 3 * SCIP_INTERVAL_INFINITY));
   CHECK (r.inf == -SCIP_INTERVAL_INFINITY && r.sup == SCIP_INTERVAL_INFINITY);
   CHECK (!SCIPintervalAreDisjointEps (1e-9, r, lower));
   r = convert (ci (-3 * SCIP_INTERVAL_INFINITY, -2 * SCIP_INTERVAL_INFINITY));
   CHECK (r.inf == -SCIP_INTERVAL_INFINITY && r.sup == SCIP_INTERVAL_INFINITY);
   CHECK (!SCIPintervalAreDisjointEps (1e-9, r, upper));
   r = convert (ci (1, INFINITY));
   CHECK (r.inf == 1 && r.sup == SCIP_INTERVAL_INFINITY);
   r = convert (ci (-INFINITY, -1));
   CHECK (r.inf == -SCIP_INTERVAL_INFINITY && r.sup == -1);
}
static void
propagation (void)
{
   SCIP* s = NULL;
   SCIP_MESSAGEHDLR* messages;
   SCIP_VAR *x, *z, *w, *y;
   SCIP_CONS* c = NULL;
   SCIP_Bool ok, stored;
   SCIP_VAR* ty;
   SCIP_VAR* tw;
   SCIP_SOL* initial = NULL;
   CALL (SCIPcreate (&s));
   CALL (SCIPmessagehdlrCreate (&messages, TRUE, NULL, FALSE, NULL, NULL, checkmarker, NULL, NULL));
   CALL (SCIPsetMessagehdlr (s, messages));
   CALL (SCIPmessagehdlrRelease (&messages));
   CALL (SCIPincludeDefaultPlugins (s));
   CALL (SCIPcreateProbBasic (s, "two-groups"));
   CALL (SCIPsetBoolParam (s, "nlhdlr/composite/enabled", TRUE));
   CALL (SCIPresetParam (s, "nlhdlr/composite/enabled"));
   {
      SCIP_Bool enabled;
      CALL (SCIPgetBoolParam (s, "nlhdlr/composite/enabled", &enabled));
      CHECK (!enabled);
   }
   CALL (SCIPsetBoolParam (s, "nlhdlr/composite/enabled", TRUE));
   CALL (SCIPsetIntParam (s, "display/verblevel", 0));
   CALL (SCIPsetIntParam (s, "presolving/maxrounds", 2));
   CALL (SCIPsetIntParam (s, "presolving/maxrestarts", 0));
   CALL (SCIPcreateVarBasic (s, &x, "x", 0, 12, 0, SCIP_VARTYPE_CONTINUOUS));
   CALL (SCIPaddVar (s, x));
   CALL (SCIPcreateVarBasic (s, &z, "z", 0, 12, 0, SCIP_VARTYPE_CONTINUOUS));
   CALL (SCIPaddVar (s, z));
   CALL (SCIPcreateVarBasic (s, &w, "w", -100, 100, 0, SCIP_VARTYPE_CONTINUOUS));
   CALL (SCIPaddVar (s, w));
   CALL (SCIPcreateVarBasic (s, &y, "y", -100, 100, -1, SCIP_VARTYPE_CONTINUOUS));
   CALL (SCIPaddVar (s, y));
   CALL (SCIPmarkDoNotAggrVar (s, w));
   CALL (SCIPmarkDoNotMultaggrVar (s, w));
   CALL (SCIPmarkDoNotAggrVar (s, y));
   CALL (SCIPmarkDoNotMultaggrVar (s, y));
   CALL (SCIPparseCons (s, &c, "[nonlinear] <profile>: <x>*exp(-<x>) + <z>*exp(-<z>) - <w> == 0", TRUE, TRUE, TRUE,
                        TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &ok));
   CHECK (ok);
   CALL (SCIPaddCons (s, c));
   CALL (SCIPreleaseCons (s, &c));
   CALL (SCIPparseCons (s, &c, "[linear] <link>: <w> - <y> == 0", TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE,
                        FALSE, FALSE, FALSE, &ok));
   CHECK (ok);
   CALL (SCIPaddCons (s, c));
   CALL (SCIPreleaseCons (s, &c));
   CALL (SCIPcreateSol (s, &initial, NULL));
   CALL (SCIPsetSolVal (s, initial, x, 1));
   CALL (SCIPsetSolVal (s, initial, z, 1));
   CALL (SCIPsetSolVal (s, initial, w, 2 / exp (1.0)));
   CALL (SCIPsetSolVal (s, initial, y, 2 / exp (1.0)));
   CALL (SCIPaddSolFree (s, &initial, &stored));
   CHECK (stored);
   CALL (SCIPpresolve (s));
   CALL (SCIPgetTransformedVar (s, y, &ty));
   CALL (SCIPgetTransformedVar (s, w, &tw));
   CHECK (ty != tw);
   CHECK (SCIPvarIsActive (ty) && SCIPvarIsActive (tw));
   CHECK (SCIPvarGetUbGlobal (ty) < .75);
   CHECK (SCIPvarGetUbGlobal (ty) >= 2 / exp (1.0) - 1e-6);
   CALL (SCIPsetRealParam (s, "limits/time", 5));
   CALL (SCIPsetLongintParam (s, "limits/nodes", 50));
   CALL (SCIPsolve (s));
   CHECK (SCIPgetDualbound (s) <= -2 / exp (1.0) + 1e-5);
   CHECK (SCIPgetPrimalbound (s) >= -2 / exp (1.0) - 1e-5);
   CHECK (SCIPgetPrimalbound (s) < -.73);
   CALL (SCIPreleaseVar (s, &y));
   CALL (SCIPreleaseVar (s, &w));
   CALL (SCIPreleaseVar (s, &z));
   CALL (SCIPreleaseVar (s, &x));
   CALL (SCIPfree (&s));
   CHECK (markerlines == 1);
}
static void
refusal_identity (SCIP_Bool polynomial, SCIP_Real infinity)
{
   SCIP_Longint nodes[2], iterations[2];
   double bounds[2];
   int status[2], arm;
   for (arm = 0; arm < 2; arm++)
   {
      SCIP* s = NULL;
      SCIP_VAR *x, *y, *z = NULL;
      SCIP_CONS* c = NULL;
      SCIP_Bool ok;
      CALL (SCIPcreate (&s));
      CALL (SCIPincludeDefaultPlugins (s));
      if (infinity > 0)
         CALL (SCIPsetRealParam (s, "numerics/infinity", infinity));
      CALL (SCIPcreateProbBasic (s, "unbounded-carrier"));
      CALL (SCIPsetBoolParam (s, "nlhdlr/composite/enabled", arm));
      CALL (SCIPsetIntParam (s, "display/verblevel", 0));
      CALL (SCIPsetHeuristics (s, SCIP_PARAMSETTING_OFF, TRUE));
      CALL (SCIPsetLongintParam (s, "limits/nodes", 1));
      CALL (SCIPsetRealParam (s, "limits/time", 20));
      CALL (SCIPcreateVarBasic (s, &x, "x", -SCIPinfinity (s), SCIPinfinity (s), 0, SCIP_VARTYPE_CONTINUOUS));
      CALL (SCIPaddVar (s, x));
      CALL (SCIPcreateVarBasic (s, &y, "y", polynomial ? -SCIPinfinity (s) : 0,
                                 polynomial ? SCIPinfinity (s) : 1, polynomial ? 0 : 1,
                                 SCIP_VARTYPE_CONTINUOUS));
      CALL (SCIPaddVar (s, y));
      if (polynomial)
      {
         CALL (SCIPcreateVarBasic (s, &z, "z", -SCIPinfinity (s), SCIPinfinity (s), 1,
                                    SCIP_VARTYPE_CONTINUOUS));
         CALL (SCIPaddVar (s, z));
      }
      CALL (SCIPparseCons (s, &c, polynomial
          ? "[nonlinear] <profile>: <x>^6 - 3*<x>^4 + <x>^2 + <x>*<y> + <y>^4 - <y>^2 - <z> <= 0"
          : "[nonlinear] <profile>: exp(-<x>^2)-<y> <= 0", TRUE, TRUE, TRUE, TRUE, TRUE,
                           FALSE, FALSE, FALSE, FALSE, FALSE, &ok));
      CHECK (ok);
      CALL (SCIPaddCons (s, c));
      CALL (SCIPreleaseCons (s, &c));
      CALL (SCIPsolve (s));
      nodes[arm] = SCIPgetNNodes (s);
      iterations[arm] = SCIPgetNLPIterations (s);
      bounds[arm] = SCIPgetDualbound (s);
      status[arm] = SCIPgetStatus (s);
      CALL (SCIPreleaseVar (s, &x));
      CALL (SCIPreleaseVar (s, &y));
      if (z != NULL)
         CALL (SCIPreleaseVar (s, &z));
      CALL (SCIPfree (&s));
   }
   CHECK (nodes[0] == nodes[1]);
   CHECK (iterations[0] == iterations[1]);
   CHECK (bounds[0] == bounds[1]);
   CHECK (status[0] == status[1]);
}

static void
tolerance (SCIP_Real lower, SCIP_Real upper, SCIP_Bool remainderterm)
{
   SCIP* s = NULL;
   SCIP_VAR *x, *y, *ty, *z = NULL;
   SCIP_CONS* c = NULL;
   SCIP_SOL* sol = NULL;
   SCIP_Bool ok, feasible;
   CALL (SCIPcreate (&s));
   CALL (SCIPincludeDefaultPlugins (s));
   CALL (SCIPcreateProbBasic (s, "tol"));
   CALL (SCIPsetBoolParam (s, "nlhdlr/composite/enabled", TRUE));
   CALL (SCIPsetIntParam (s, "display/verblevel", 0));
   CALL (SCIPsetIntParam (s, "presolving/maxrounds", 2));
   CALL (SCIPsetIntParam (s, "presolving/maxrestarts", 0));
   CALL (SCIPcreateVarBasic (s, &x, "x", 0, 12, 0, SCIP_VARTYPE_CONTINUOUS));
   CALL (SCIPaddVar (s, x));
   CALL (SCIPcreateVarBasic (s, &y, "y", lower, upper, -1, SCIP_VARTYPE_CONTINUOUS));
   CALL (SCIPaddVar (s, y));
   CALL (SCIPmarkDoNotAggrVar (s, y));
   CALL (SCIPmarkDoNotMultaggrVar (s, y));
   if (remainderterm)
   {
      CALL (SCIPcreateVarBasic (s, &z, "z", 0, 1, 0, SCIP_VARTYPE_CONTINUOUS));
      CALL (SCIPaddVar (s, z));
      CALL (SCIPmarkDoNotAggrVar (s, z));
      CALL (SCIPmarkDoNotMultaggrVar (s, z));
   }
   CALL (SCIPparseCons (s, &c, remainderterm
       ? "[nonlinear] <profile>: 0.001*<x>*exp(-<x>) + 1000*<z> - 1000 - 0.000001*<y> == 0"
       : "[nonlinear] <profile>: 0.001*<x>*exp(-<x>) - 0.000001*<y> == 0", TRUE, TRUE, TRUE,
                        TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &ok));
   CALL (SCIPaddCons (s, c));
   CALL (SCIPreleaseCons (s, &c));
   CALL (SCIPcreateOrigSol (s, &sol, NULL));
   CALL (SCIPsetSolVal (s, sol, x, 1));
   CALL (SCIPsetSolVal (s, sol, y, remainderterm ? 1267.8794412 : 368.878));
   if (z != NULL)
      CALL (SCIPsetSolVal (s, sol, z, 1.0000009));
   CALL (SCIPcheckSolOrig (s, sol, &feasible, TRUE, TRUE));
   CHECK (feasible);
   CALL (SCIPpresolve (s));
   CALL (SCIPgetTransformedVar (s, y, &ty));
   CHECK (SCIPgetStatus (s) != SCIP_STATUS_INFEASIBLE);
   CHECK (SCIPvarGetUbGlobal (ty) >= (remainderterm ? 1267.8794412 : 368.878) - 1e-6);
   CALL (SCIPcheckSolOrig (s, sol, &feasible, TRUE, TRUE));
   CHECK (feasible);
   CALL (SCIPfreeSol (s, &sol));
   if (z != NULL)
      CALL (SCIPreleaseVar (s, &z));
   CALL (SCIPreleaseVar (s, &x));
   CALL (SCIPreleaseVar (s, &y));
   CALL (SCIPfree (&s));
}

static int cb_calls;
static SCIP_DECL_EXPR_INTEVALVAR (widebox)
{
   SCIP_INTERVAL r;
   cb_calls++;
   r.inf = SCIPvarGetLbGlobal (var);
   r.sup = SCIPvarGetUbGlobal (var);
   return r;
}

static void
callback_scope (void)
{
   SCIP* s = NULL;
   SCIP_VAR* v[4];
   SCIP_CONS *c, *tc;
   SCIP_Bool ok;
   int i;
   const char* names[] = { "x", "z", "w", "y" };
   CALL (SCIPcreate (&s));
   CALL (SCIPincludeDefaultPlugins (s));
   CALL (SCIPcreateProbBasic (s, "activity"));
   CALL (SCIPsetBoolParam (s, "nlhdlr/composite/enabled", TRUE));
   CALL (SCIPsetIntParam (s, "display/verblevel", 0));
   CALL (SCIPsetIntParam (s, "presolving/maxrounds", 2));
   CALL (SCIPsetIntParam (s, "presolving/maxrestarts", 0));
   for (i = 0; i < 4; i++)
   {
      CALL (SCIPcreateVarBasic (s, &v[i], names[i], i == 3 ? -100 : 0, i == 3 ? 100 : (i == 0 ? 4 : 2),
                                i == 3 ? -1 : 0, SCIP_VARTYPE_CONTINUOUS));
      CALL (SCIPaddVar (s, v[i]));
      CALL (SCIPmarkDoNotAggrVar (s, v[i]));
      CALL (SCIPmarkDoNotMultaggrVar (s, v[i]));
   }
   CALL (SCIPparseCons (s, &c, "[nonlinear] <profile>: <x>*exp(-<x>) + 4*<z> - <y> == 0", TRUE, TRUE,
                        TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, &ok));
   CALL (SCIPaddCons (s, c));
   CALL (SCIPsetHeuristics (s, SCIP_PARAMSETTING_OFF, TRUE));
   CALL (SCIPsetLongintParam (s, "limits/nodes", 1));
   CALL (SCIPsetRealParam (s, "limits/time", 10));
   CALL (SCIPsolve (s));
   CALL (SCIPgetTransformedCons (s, c, &tc));
   SCIP_EXPR* e = SCIPgetExprNonlinear (tc);
   SCIP_NLHDLR* h = SCIPfindNlhdlrNonlinear (SCIPfindConshdlr (s, "nonlinear"), "composite");
   SCIP_VAR* tx;
   CALL (SCIPgetTransformedVar (s, v[0], &tx));
   CALL (SCIPstartProbing (s));
   CALL (SCIPnewProbingNode (s));
   CALL (SCIPchgVarLbProbing (s, tx, 2));
   SCIP_INTERVAL r = { -SCIP_INTERVAL_INFINITY, SCIP_INTERVAL_INFINITY };
   CALL (SCIPnlhdlrInteval (s, h, e, SCIPgetNlhdlrExprDataNonlinear (h, e), &r, widebox, NULL));
   CHECK (cb_calls > 0);
   CHECK (r.inf <= 8 + exp (-1.) && r.sup >= 8 + exp (-1.));
   CALL (SCIPendProbing (s));
   CALL (SCIPreleaseCons (s, &c));
   for (i = 0; i < 4; i++)
      CALL (SCIPreleaseVar (s, &v[i]));
   CALL (SCIPfree (&s));
}

static void
inactive_instance_identity (const char* filename)
{
   SCIP_Longint nodes[2], iterations[2];
   SCIP_Real objective[2], bound[2];
   int arm;
   for (arm = 0; arm < 2; arm++)
   {
      SCIP* scip;
      SCIP_MESSAGEHDLR* messages;
      CALL (SCIPcreate (&scip));
      CALL (SCIPincludeDefaultPlugins (scip));
      CALL (SCIPmessagehdlrCreate (&messages, FALSE, NULL, FALSE, NULL, NULL, checkmarker, NULL, NULL));
      CALL (SCIPsetMessagehdlr (scip, messages));
      CALL (SCIPmessagehdlrRelease (&messages));
      CALL (SCIPsetIntParam (scip, "display/verblevel", 0));
      CALL (SCIPsetIntParam (scip, "lp/threads", 1));
      CALL (SCIPsetIntParam (scip, "parallel/maxnthreads", 1));
      CALL (SCIPsetBoolParam (scip, "nlhdlr/composite/enabled", arm));
      CALL (SCIPsetRealParam (scip, "limits/time", 60));
      CALL (SCIPsetLongintParam (scip, "limits/nodes", 100));
      CALL (SCIPsetHeuristics (scip, SCIP_PARAMSETTING_OFF, TRUE));
      CALL (SCIPreadProb (scip, filename, NULL));
      CALL (SCIPsolve (scip));
      CHECK (SCIPgetStatus (scip) == SCIP_STATUS_NODELIMIT || SCIPgetStatus (scip) == SCIP_STATUS_OPTIMAL);
      nodes[arm] = SCIPgetNNodes (scip);
      iterations[arm] = SCIPgetNLPIterations (scip);
      objective[arm] = SCIPgetPrimalbound (scip);
      bound[arm] = SCIPgetDualbound (scip);
      markerapplicable = markeracted = 0;
      CALL (SCIPfree (&scip));
      if (arm)
         CHECK (markerapplicable && !markeracted);
   }
   CHECK (nodes[0] == nodes[1] && iterations[0] == iterations[1]);
   CHECK (objective[0] == objective[1] && bound[0] == bound[1]);
}

int
main (int argc, char** argv)
{
   tolerance (368.878, 368.879, FALSE);
   tolerance (0, 1000, FALSE);
   tolerance (0, 20000, TRUE);
   callback_scope ();
   arithmetic ();
   interval_boundary ();
   propagation ();
   refusal_identity (FALSE, 0);
   refusal_identity (TRUE, 0);
#ifndef SCIP_THREADSAFE
   /* Thread-safe SCIP builds require the default numerical infinity. */
   refusal_identity (TRUE, 1e12);
#endif
   if (argc > 1)
      inactive_instance_identity (argv[1]);
   puts ("composite interval and internal-column propagation tests passed");
   return 0;
}
