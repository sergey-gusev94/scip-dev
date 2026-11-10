#ifdef NDEBUG
#error "Polar regression checks require assertions"
#endif
/* Standalone correctness checks linked to SCIP; no Criterion dependency. */
#include "scip/cons_nonlinear.h"
#include "scip/expr_var.h"
#include "scip/scipdefplugins.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

/* Capture the separator's actual stored rows, after native insertion. */
typedef struct
{
   int n;
   SCIP_VAR **vars;
   SCIP_Real *coefs;
   SCIP_Real rhs;
} StoredRow;
static StoredRow stored[4096];
static int nstored;
static SCIP_RETCODE captureRow(SCIP *scip, SCIP_ROW *row, SCIP_Bool force, SCIP_Bool *infeasible)
{
   int i;
   SCIP_CALL(SCIPaddRow(scip, row, force, infeasible));
   if (strcmp(SCIProwGetName(row), "polarpair") == 0)
   {
      StoredRow *r = &stored[nstored++];
      assert(nstored <= 4096);
      r->n = SCIProwGetNNonz(row);
      r->vars = malloc((size_t)r->n * sizeof(*r->vars));
      r->coefs = malloc((size_t)r->n * sizeof(*r->coefs));
      r->rhs = SCIProwGetRhs(row) - SCIProwGetConstant(row);
      for (i = 0; i < r->n; ++i)
      {
         r->vars[i] = SCIPcolGetVar(SCIProwGetCols(row)[i]);
         r->coefs[i] = SCIProwGetVals(row)[i];
      }
   }
   return SCIP_OKAY;
}
#define SCIPaddRow captureRow
#include "../src/scip/sepa_polarpair.c"
#undef SCIPaddRow
static int checked = 0;
static SCIP_DECL_SEPAEXECLP(testRows)
{
   SCIP_VAR *v[3];
   double c[3];
   SCIP_RESULT r = SCIP_DIDNOTFIND;
   (void)allowlocal;
   (void)depth;
   (void)result;
   v[0] = SCIPfindVar(scip, "t_p");
   v[1] = SCIPfindVar(scip, "t_u");
   v[2] = SCIPfindVar(scip, "t_v");
   assert(v[0] && v[1] && v[2]);
   c[0] = ldexp(1., -20);
   c[1] = -ldexp(1., -40);
   c[2] = -2 + ldexp(1., -40);
   SCIP_CALL(addrow(scip, SCIPfindSepa(scip, "polarpair"), v, c, 3, 0, &r));
   assert(r == SCIP_DIDNOTFIND);
   ++checked;
   return SCIP_OKAY;
}
static SCIP_RETCODE modelRows(const char *path, int model, SCIP_Bool on)
{
   SCIP *scip = NULL;
   SCIP_CONSHDLR *handler;
   SCIP_EXPRITER *iter;
   SCIP_EXPR **definitions;
   SCIP_VAR **vars;
   SCIP_SOL *sol = NULL;
   SCIP_Real *values;
   int i, j, k, nvars, sharing = 0, cones = 0, positive = 0, negative = 0;
   nstored = 0;
   SCIP_CALL(SCIPcreate(&scip));
   SCIP_CALL(SCIPincludeDefaultPlugins(scip));
   SCIPsetMessagehdlrQuiet(scip, TRUE);
   SCIP_CALL(SCIPsetBoolParam(scip, "separating/polarpair/enabled", on));
   SCIP_CALL(SCIPsetBoolParam(scip, "separating/polarpair/sharing", on));
   SCIP_CALL(SCIPsetBoolParam(scip, "separating/polarpair/perspective", on));
   SCIP_CALL(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL(SCIPsetLongintParam(scip, "limits/nodes", 1));
   SCIP_CALL(SCIPsetRealParam(scip, "limits/time", 15));
   SCIP_CALL(SCIPreadProb(scip, path, NULL));
   SCIP_CALL(SCIPsolve(scip));
   if (!on)
   {
      assert(nstored == 0);
      ++checked;
      SCIP_CALL(SCIPfree(&scip));
      return SCIP_OKAY;
   }
   assert(nstored > 0);
   nvars = SCIPgetNVars(scip);
   vars = SCIPgetVars(scip);
   definitions = calloc((size_t)nvars, sizeof(*definitions));
   values = calloc((size_t)nvars, sizeof(*values));
   handler = SCIPfindConshdlr(scip, "nonlinear");
   SCIP_CALL(SCIPcreateExpriter(scip, &iter));
   for (i = 0; i < SCIPconshdlrGetNConss(handler); ++i)
   {
      SCIP_EXPR *e;
      SCIP_CALL(SCIPexpriterInit(iter, SCIPgetExprNonlinear(SCIPconshdlrGetConss(handler)[i]),
                                 SCIP_EXPRITER_DFS, FALSE));
      for (e = SCIPexpriterGetCurrent(iter); !SCIPexpriterIsEnd(iter); e = SCIPexpriterGetNext(iter))
      {
         SCIP_VAR *y = SCIPgetExprAuxVarNonlinear(e);
         if (y != NULL && !SCIPisExprVar(scip, e) && SCIPvarGetProbindex(y) >= 0)
            definitions[SCIPvarGetProbindex(y)] = e;
      }
   }
   SCIPfreeExpriter(&iter);
   for (j = 0; j < nstored; ++j)
   {
      StoredRow *r = &stored[j];
      sharing += r->n == 2;
      cones += r->n == (model == 2 ? 3 : 4);
      for (i = 0; i < r->n; ++i)
      {
         const char *name = SCIPvarGetName(r->vars[i]);
         if (r->n == 3 && strcmp(name, "t_r") == 0)
            positive += r->coefs[i] == -1;
         if (r->n == 3 && strcmp(name, "t_s") == 0)
            negative += r->coefs[i] == 1;
         if (model == 2)
         {
            SCIP_EXPR *e = definitions[SCIPvarGetProbindex(r->vars[i])];
            if (e != NULL)
            {
               SCIP_CALL(SCIPcreateExpriter(scip, &iter));
               SCIP_CALL(SCIPexpriterInit(iter, e, SCIP_EXPRITER_DFS, FALSE));
               for (; !SCIPexpriterIsEnd(iter); SCIPexpriterGetNext(iter))
               {
                  SCIP_EXPR *child = SCIPexpriterGetCurrent(iter);
                  if (SCIPisExprVar(scip, child))
                     assert(strcmp(SCIPvarGetName(SCIPgetVarExprVar(child)), "t_m") != 0);
               }
               SCIPfreeExpriter(&iter);
            }
         }
      }
   }
   assert(sharing > 0 && cones > 0);
   if (model == 2)
      assert(positive > 0 && negative > 0);
   SCIP_CALL(SCIPcreateSol(scip, &sol, NULL));
   for (k = 0; k < 80; ++k)
   {
      for (i = 0; i < nvars; ++i)
      {
         SCIP_Real lo, hi, value;
         if (definitions[i] != NULL)
            continue;
         lo = SCIPvarGetLbGlobal(vars[i]);
         hi = SCIPvarGetUbGlobal(vars[i]);
         if (SCIPisInfinity(scip, -lo))
            lo = -4;
         if (SCIPisInfinity(scip, hi))
            hi = 4;
         value = lo + (hi - lo) * ((k * 17 + i * 13) % 79) / 78.;
         if (k % 5 == 0 && lo <= 0 && hi >= 0)
            value = 0;
         if (k % 5 == 1)
            value = lo;
         if (k % 5 == 2)
            value = hi;
         if (SCIPvarIsBinary(vars[i]))
            value = k % 3 == 0 ? -.75 * SCIPfeastol(scip) : (k % 3 == 1 ? 0 : 1);
         values[i] = value;
         SCIP_CALL(SCIPsetSolVal(scip, sol, vars[i], value));
      }
      for (i = 0; i < nvars; ++i)
      {
         if (definitions[i] == NULL)
            continue;
         SCIP_CALL(SCIPevalExpr(scip, definitions[i], sol, k + 1000));
         values[i] = SCIPexprGetEvalValue(definitions[i]);
      }
      for (j = 0; j < nstored; ++j)
      {
         long double activity = 0, magnitude = 1;
         StoredRow *r = &stored[j];
         for (i = 0; i < r->n; ++i)
         {
            int col = SCIPvarGetProbindex(r->vars[i]);
            assert(col >= 0);
            activity += (long double)r->coefs[i] * values[col];
            magnitude += fabsl((long double)r->coefs[i] * values[col]);
         }
         assert(activity <= r->rhs + 1e-12L * magnitude);
         ++checked;
      }
   }
   printf("model=%d rows=%d sharing=%d cones=%d positive=%d negative=%d\n", model, nstored, sharing, cones,
          positive, negative);
   SCIP_CALL(SCIPfreeSol(scip, &sol));
   for (j = 0; j < nstored; ++j)
   {
      free(stored[j].vars);
      free(stored[j].coefs);
   }
   free(definitions);
   free(values);
   SCIP_CALL(SCIPfree(&scip));
   return SCIP_OKAY;
}

int main(void)
{
   SCIP *s = NULL;
   SCIP_VAR *p, *u, *v, *b, *c;
   SCIP_CONS *cons;
   SCIP_SEPA *test = NULL;
   double x[3] = {1e300, -1e300, 1e-300}, a[3];
   int64_t sum = 0;
   int i;
   direction(x, 3, a);
   for (i = 0; i < 3; ++i)
   {
      int64_t k = (int64_t)(a[i] * PP_GRID);
      sum += k * k;
   }
   assert(sum <= (int64_t)PP_GRID * PP_GRID);
   ++checked;
   {
      double proposal[3] = {2, 3, -1}, d[3];
      int ix, jx, k;
      direction(proposal, 3, d);
      for (ix = -1; ix <= 1; ++ix)
         for (jx = -1; jx <= 1; ++jx)
            for (k = -1; k <= 1; ++k)
            {
               double xi = 3.0 * ix, xj = 2.0 * jx, phi = .7 * k;
               double pp = xi * xj * cos(phi), qq = xi * xj * sin(phi), ui = xi * xi, uj = xj * xj;
               double activity = 2 * d[0] * pp + 2 * d[1] * qq + (d[2] - 1) * ui - (d[2] + 1) * uj;
               assert(activity <= 1e-10);
               ++checked;
            }
      for (ix = -1; ix <= 1; ix += 2)
         for (k = -1; k <= 1; ++k)
         {
            double xx = 2.0 * ix, phi = .8 * k, point[2] = {3, 4}, dir[2];
            direction(point, 2, dir);
            assert(dir[0] * xx * cos(phi) + dir[1] * xx * sin(phi) - ix * xx <= 1e-10);
            ++checked;
         }
   }

   SCIP_CALL(SCIPcreate(&s));
   SCIP_CALL(SCIPincludeDefaultPlugins(s));
   {
      SCIP_Bool enabled;
      SCIP_CALL(SCIPgetBoolParam(s, "separating/polarpair/enabled", &enabled));
      assert(enabled);
      SCIP_CALL(SCIPgetBoolParam(s, "separating/polarpair/sharing", &enabled));
      assert(enabled);
      SCIP_CALL(SCIPgetBoolParam(s, "separating/polarpair/perspective", &enabled));
      assert(enabled);
      checked += 3;
   }
   if (!SCIPfindSepa(s, "polarpair"))
      SCIP_CALL(SCIPincludeSepaPolarpair(s));
   SCIP_CALL(SCIPincludeSepaBasic(s, &test, "testpolar", "row regression", 100000, 1, 1, FALSE, FALSE,
                                  testRows, NULL, NULL));
   /* A bound-feasible point can violate the exact sign cone by > feastol. */
   SCIP_CALL(SCIPcreateProbBasic(s, "tolerance"));
   SCIP_CALL(SCIPcreateVarBasic(s, &p, "radius", 0, 1, 0, SCIP_VARTYPE_CONTINUOUS));
   SCIP_CALL(SCIPaddVar(s, p));
   {
      SCIP_SOL *sol = NULL;
      SCIP_Bool feasible = FALSE;
      double sign, rhs;
      double r = -.75 * SCIPfeastol(s);
      SCIP_CALL(SCIPcreateOrigSol(s, &sol, NULL));
      SCIP_CALL(SCIPsetSolVal(s, sol, p, r));
      SCIP_CALL(SCIPcheckSolOrig(s, sol, &feasible, FALSE, TRUE));
      assert(feasible);
      SCIP_CALL(radiusmargin(s, p, &sign, &rhs));
      assert(sign == 1);
      assert(-2 * r > SCIPfeastol(s));
      assert(-2 * r <= rhs);
      ++checked;
      SCIP_CALL(SCIPfreeSol(s, &sol));
   }
   {
      SCIP_VAR *z, *x, *y;
      SCIP_SOL *sol = NULL;
      SCIP_Bool feasible, certified;
      SCIP_Real rhs, u, w, r = -.75 * SCIPfeastol(s);
      SCIP_CALL(SCIPcreateVarBasic(s, &z, "switch", 0, 1, 0, SCIP_VARTYPE_BINARY));
      SCIP_CALL(SCIPcreateVarBasic(s, &x, "factor_x", -.9, 1.1, 0, SCIP_VARTYPE_CONTINUOUS));
      SCIP_CALL(SCIPcreateVarBasic(s, &y, "factor_y", -1.2, 1.2, 0, SCIP_VARTYPE_CONTINUOUS));
      SCIP_CALL(SCIPaddVar(s, z));
      SCIP_CALL(SCIPaddVar(s, x));
      SCIP_CALL(SCIPaddVar(s, y));
      SCIP_CALL(SCIPcreateOrigSol(s, &sol, NULL));
      SCIP_CALL(SCIPsetSolVal(s, sol, z, r));
      SCIP_CALL(SCIPsetSolVal(s, sol, x, 1.1));
      SCIP_CALL(SCIPsetSolVal(s, sol, y, -1.2));
      SCIP_CALL(SCIPcheckSolOrig(s, sol, &feasible, FALSE, TRUE));
      assert(feasible);
      SCIP_CALL(switchedmargin(s, z, x, y, &rhs, &certified));
      u = r * 1.1 * 1.1;
      w = r * 1.2 * 1.2;
      assert(certified && -2 * (u + w) > SCIPfeastol(s) && -2 * (u + w) <= rhs);
      SCIP_CALL(SCIPchgVarUb(s, y, SCIPinfinity(s)));
      SCIP_CALL(switchedmargin(s, z, x, y, &rhs, &certified));
      assert(!certified);
      SCIP_CALL(SCIPfreeSol(s, &sol));
      SCIP_CALL(SCIPreleaseVar(s, &z));
      SCIP_CALL(SCIPreleaseVar(s, &x));
      SCIP_CALL(SCIPreleaseVar(s, &y));
      ++checked;
   }
   SCIP_CALL(SCIPreleaseVar(s, &p));
   SCIP_CALL(SCIPfreeProb(s));
   SCIP_CALL(SCIPcreateProbBasic(s, "rowtest"));
   SCIP_CALL(SCIPcreateVarBasic(s, &p, "p", 0, 10, -1, SCIP_VARTYPE_CONTINUOUS));
   SCIP_CALL(SCIPaddVar(s, p));
   SCIP_CALL(SCIPcreateVarBasic(s, &u, "u", 0, SCIPinfinity(s), 0, SCIP_VARTYPE_CONTINUOUS));
   SCIP_CALL(SCIPaddVar(s, u));
   SCIP_CALL(SCIPcreateVarBasic(s, &v, "v", 0, SCIPinfinity(s), 0, SCIP_VARTYPE_CONTINUOUS));
   SCIP_CALL(SCIPaddVar(s, v));
   {
      SCIP_VAR *vs[3] = {p, u, v};
      double co[3] = {1, 1, 1};
      SCIP_CALL(SCIPcreateConsBasicLinear(s, &cons, "keep", 3, vs, co, 1, SCIPinfinity(s)));
      SCIP_CALL(SCIPaddCons(s, cons));
      SCIP_CALL(SCIPreleaseCons(s, &cons));
   }
   SCIP_CALL(SCIPcreateVarBasic(s, &b, "b", 0, 1, -100, SCIP_VARTYPE_BINARY));
   SCIP_CALL(SCIPaddVar(s, b));
   SCIP_CALL(SCIPcreateVarBasic(s, &c, "c", 0, 1, -100, SCIP_VARTYPE_BINARY));
   SCIP_CALL(SCIPaddVar(s, c));
   {
      SCIP_VAR *vs[2] = {b, c};
      double co[2] = {1, 1};
      SCIP_CALL(SCIPcreateConsBasicLinear(s, &cons, "fractional", 2, vs, co, -SCIPinfinity(s), 1.5));
      SCIP_CALL(SCIPaddCons(s, cons));
      SCIP_CALL(SCIPreleaseCons(s, &cons));
   }
   SCIP_CALL(SCIPreleaseVar(s, &b));
   SCIP_CALL(SCIPreleaseVar(s, &c));
   SCIP_CALL(SCIPsetIntParam(s, "presolving/maxrounds", 0));
   SCIP_CALL(SCIPsetIntParam(s, "lp/solvefreq", 1));
   SCIP_CALL(SCIPsetLongintParam(s, "limits/nodes", 1));
   SCIP_CALL(SCIPsolve(s));
   SCIP_CALL(SCIPreleaseVar(s, &p));
   SCIP_CALL(SCIPreleaseVar(s, &u));
   SCIP_CALL(SCIPreleaseVar(s, &v));
   SCIP_CALL(SCIPfree(&s));
   SCIP_CALL(modelRows("tests/polarpair/m1.cip", 1, TRUE));
   SCIP_CALL(modelRows("tests/polarpair/m2.cip", 2, TRUE));
   SCIP_CALL(modelRows("tests/polarpair/m3.cip", 3, TRUE));
   SCIP_CALL(modelRows("tests/polarpair/m1.cip", 1, FALSE));
   SCIP_CALL(modelRows("tests/polarpair/m2.cip", 2, FALSE));
   SCIP_CALL(modelRows("tests/polarpair/m3.cip", 3, FALSE));
   printf("checked=%d\n", checked);
   assert(checked >= 36);
   return 0;
}
