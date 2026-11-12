/** Certified pump rows: exactness, native acceptance, export and lifecycle. */
#include "scip/pump_floors.cpp"
#include "scip/scipdefplugins.h"
#include "include/scip_test.h"

static SCIP_VAR *variable(SCIP *scip, const std::string &name, double lb, double ub, double obj,
                          SCIP_VARTYPE type = SCIP_VARTYPE_CONTINUOUS)
{
   SCIP_VAR *var = nullptr;
   SCIP_CALL_ABORT(SCIPcreateVarBasic(scip, &var, name.c_str(), lb, ub, obj, type));
   SCIP_CALL_ABORT(SCIPaddVar(scip, var));
   SCIP_VAR *result = var;
   SCIP_CALL_ABORT(SCIPreleaseVar(scip, &var));
   return result;
}
static void constraint(SCIP *scip, const std::string &text)
{
   SCIP_CONS *cons = nullptr;
   SCIP_Bool success = FALSE;
   SCIP_CALL_ABORT(SCIPparseCons(scip, &cons, text.c_str(), TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE,
                                 FALSE, &success));
   cr_assert(success, "cannot parse %s", text.c_str());
   SCIP_CALL_ABORT(SCIPaddCons(scip, cons));
   SCIP_CALL_ABORT(SCIPreleaseCons(scip, &cons));
}
static SCIP *fixture()
{
   SCIP *scip = nullptr;
   SCIP_CALL_ABORT(SCIPcreate(&scip));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
   SCIP_CALL_ABORT(SCIPcreateProbBasic(scip, "shared-speed pumps"));
   variable(scip, "speed", 1, 1, 0);
   variable(scip, "pipe", 1, 2, 0);
   variable(scip, "loss", 0, 10, 0);
   variable(scip, "delta", 0, 12, 0);
   variable(scip, "base", 1, 1, 0);
   variable(scip, "outfall", 0, 2, 0);
   constraint(scip, "[linear] <outfall-link>: <outfall> -<base> >= 0;");
   constraint(scip, "[nonlinear] <pipe-loss>: <loss> - 0.25*<pipe>^2 == 0;");
   constraint(scip, "[linear] <station-head>: <delta> -<outfall> -<loss> == 0;");
   for (int i = 0; i < 2; ++i)
   {
      std::string n = std::to_string(i);
      variable(scip, "y" + n, 0, 1, 0, SCIP_VARTYPE_BINARY);
      variable(scip, "q" + n, 0, 1, 0);
      variable(scip, "H" + n, 0, 3, 0);
      variable(scip, "P" + n, 0, 5, 1);
      constraint(scip, "[linear] <lo" + n + ">: <q" + n + "> -0.25<y" + n + "> >= 0;");
      constraint(scip, "[linear] <hi" + n + ">: <q" + n + "> -<y" + n + "> <= 0;");
      constraint(scip, "[nonlinear] <curve" + n + ">: <H" + n + "> - <speed>^2 - <q" + n + ">^2 == 0;");
      constraint(scip, "[linear] <head" + n + ">: <H" + n + "> -<delta> -10<y" + n + "> >= -10;");
      constraint(scip, "[nonlinear] <power" + n + ">: <P" + n + "> - <y" + n + ">*<speed>^3 - <q" + n +
                           ">*<speed>^2 - <q" + n + ">^3 >= 0;");
   }
   constraint(scip, "[linear] <station-flow>: <pipe> -<q0> -<q1> == 0;");
   return scip;
}
Test(pumpfloors, exactness_and_singletons)
{
   cr_assert(rational(0.0) == 0);
   cr_assert(rational(0.1) == Q(Z("3602879701896397")) / Q(Z("36028797018963968")));
   cr_assert((Q(Z(1) << 60) + 1) - Q(Z(1) << 60) == 1);
   cr_assert(Q(0) / Q(2) == 0);
   Budget budget;
   budget.deadline = Budget::now() + 10;
   std::array<Q, 4> a{{0, 1, 0, 0}};
   std::array<Q, 3> b{{1, 0, 0}};
   cr_assert(certify(a, b, 1, 1, 1, 1, 1, 1, 1, budget));
   cr_assert_not(certify(a, b, 1, 1, 1, 1, 1, 1, 2, budget));
   a = {{Q(Z(1) << 60) + 256, -1, -Q(Z(1) << 60), 0}};
   cr_assert_not(certify(a, b, 1, 1, 1, 1, 1, 1, 256, budget));
   cr_assert(certify(a, b, 1, 1, 1, 1, 1, 1, 255, budget));
}
Test(pumpfloors, shared_speed_original_incumbent_and_lifecycle)
{
   SCIP *scip = fixture();
   int conshdlrs = SCIPgetNConshdlrs(scip), presolvers = SCIPgetNPresols(scip), separators = SCIPgetNSepas(scip);
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/nonlinear/pumpfloors", TRUE));
   SCIP_CALL_ABORT(SCIPtransformProb(scip));
   State *s = state(scip);
   cr_assert_eq(s->rows.size(), 11);
   int original = SCIPgetNOrigConss(scip);
   for (auto *row : s->rows)
   {
      cr_assert_not(SCIPconsIsChecked(row));
      cr_assert_not(SCIPconsIsEnforced(row));
      cr_assert_not(SCIPconsIsModifiable(row));
      cr_assert_not(SCIPconsIsRemovable(row));
   }
   SCIP_CALL_ABORT(SCIPfreeTransform(scip));
   SCIP_CALL_ABORT(SCIPsetRealParam(scip, "numerics/feastol", 1e-7));
   SCIP_CALL_ABORT(SCIPtransformProb(scip));
   cr_assert_eq(s->rows.size(), 11);
   cr_assert_eq(SCIPgetNOrigConss(scip), original);
   cr_assert_eq(SCIPgetNConshdlrs(scip), conshdlrs);
   cr_assert_eq(SCIPgetNPresols(scip), presolvers);
   cr_assert_eq(SCIPgetNSepas(scip), separators);
   // Also change acceptance settings with a live transform: solve must rebuild
   // its certificate rather than reuse the rows from the old tolerance.
   SCIP_CALL_ABORT(SCIPsetRealParam(scip, "numerics/feastol", 1e-6));
   SCIP_CALL_ABORT(SCIPsetRealParam(scip, "limits/time", 10));
   SCIP_CALL_ABORT(SCIPsolve(scip));
   cr_assert_float_eq(s->feastol, 1e-6, 1e-15);
   cr_assert_eq(SCIPgetNOrigConss(scip), original);
   cr_assert_not_null(SCIPgetBestSol(scip));
   SCIP_Bool feasible = FALSE;
   SCIP_CALL_ABORT(SCIPcheckSolOrig(scip, SCIPgetBestSol(scip), &feasible, TRUE, TRUE));
   cr_assert(feasible);
   cr_assert_float_eq(SCIPgetPrimalbound(scip), 3.0, 1e-5);
   SCIP_CALL_ABORT(SCIPfree(&scip));
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}
Test(pumpfloors, stored_varbound_upgrade_preserves_flags)
{
   SCIP *scip = nullptr;
   SCIP_CALL_ABORT(SCIPcreate(&scip));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
   SCIP_CALL_ABORT(SCIPcreateProbBasic(scip, "unchecked row upgrade"));
   variable(scip, "P", -100, 100, 0);
   variable(scip, "b", 0, 5, 0, SCIP_VARTYPE_INTEGER);
   constraint(scip, "[linear] <original>: <P> -2<b> >= 0;");
   SCIP_VAR *vars[] = {SCIPfindVar(scip, "P"), SCIPfindVar(scip, "b")};
   SCIP_Real values[] = {1, -2};
   SCIP_CONS *cons = nullptr, *trans = nullptr, *upgraded = nullptr;
   SCIP_CALL_ABORT(SCIPcreateConsLinear(scip, &cons, "unchecked", 2, vars, values, -0.1, SCIPinfinity(scip), TRUE, TRUE,
                                        FALSE, FALSE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE));
   SCIP_CALL_ABORT(SCIPaddCons(scip, cons));
   SCIP_CALL_ABORT(SCIPtransformProb(scip));
   SCIP_CALL_ABORT(SCIPgetTransformedCons(scip, cons, &trans));
   SCIP_CALL_ABORT(SCIPupgradeConsLinear(scip, trans, &upgraded));
   cr_assert_not_null(upgraded);
   cr_assert_str_eq(SCIPconshdlrGetName(SCIPconsGetHdlr(upgraded)), "varbound");
   cr_assert_not(SCIPconsIsChecked(upgraded));
   cr_assert_not(SCIPconsIsEnforced(upgraded));
   cr_assert_not(SCIPconsIsModifiable(upgraded));
   cr_assert_not(SCIPconsIsRemovable(upgraded));
   SCIP_CALL_ABORT(SCIPreleaseCons(scip, &upgraded));
   SCIP_CALL_ABORT(SCIPreleaseCons(scip, &cons));
   SCIP_CALL_ABORT(SCIPfree(&scip));
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

Test(pumpfloors, accepted_original_link_residual)
{
   SCIP *scip = nullptr;
   SCIP_CALL_ABORT(SCIPcreate(&scip));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
   SCIP_CALL_ABORT(SCIPcreateProbBasic(scip, "accepted head-link residual"));
   variable(scip, "w", 0.5, 1, 0);
   variable(scip, "q", 0, 1, 0);
   variable(scip, "H", 0, 3, 0);
   variable(scip, "D", 2, 2, 0);
   variable(scip, "P", 0, 5, 1);
   variable(scip, "y", 0, 1, 0, SCIP_VARTYPE_BINARY);
   constraint(scip, "[linear] <lo>: <q> -0.25<y> >= 0;");
   constraint(scip, "[linear] <hi>: <q> -<y> <= 0;");
   constraint(scip, "[nonlinear] <curve>: <H> - <w>^2 - <q>^2 == 0;");
   constraint(scip, "[nonlinear] <power>: <P> - <q>*<w>^2 - <q>^3 >= 0;");
   constraint(scip, "[linear] <link>: <H> -<D> -2000<y> >= -2000;");
   SCIP_SOL *sol = nullptr;
   SCIP_CALL_ABORT(SCIPcreateOrigSol(scip, &sol, nullptr));
   const char *names[] = {"w", "q", "H", "D", "P", "y"};
   double values[] = {std::sqrt(0.999), 1, 1.999, 2, 1.999, 1};
   for (int j = 0; j < 6; ++j)
      SCIP_CALL_ABORT(SCIPsetSolVal(scip, sol, SCIPfindVar(scip, names[j]), values[j]));
   SCIP_Bool feasible = FALSE;
   SCIP_CALL_ABORT(SCIPcheckSolOrig(scip, sol, &feasible, TRUE, TRUE));
   cr_assert(feasible);
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/nonlinear/pumpfloors", TRUE));
   SCIP_CALL_ABORT(SCIPapplyPumpFloors(scip));
   State *s = state(scip);
   cr_assert_eq(s->rows.size(), 1);
   SCIP_CONS *row = s->rows[0];
   Q activity = 0;
   for (int j = 0; j < SCIPgetNVarsLinear(scip, row); ++j)
      activity += rational(SCIPgetValsLinear(scip, row)[j]) *
                  rational(SCIPgetSolVal(scip, sol, SCIPgetVarsLinear(scip, row)[j]));
   cr_assert(activity < 0);
   cr_assert(activity >= rational(SCIPgetLhsLinear(scip, row)));
   SCIP_CALL_ABORT(SCIPfreeSol(scip, &sol));
   SCIP_CALL_ABORT(SCIPfree(&scip));
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}
