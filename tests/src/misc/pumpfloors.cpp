/** Certified pump rows: exactness, native acceptance, export and lifecycle. */
#include "include/scip_test.h"
#include "scip/pump_floors.cpp"
#include "scip/scipdefplugins.h"

static SCIP_VAR *variable(SCIP *scip, const std::string &name, double lb,
                          double ub, double obj,
                          SCIP_VARTYPE type = SCIP_VARTYPE_CONTINUOUS) {
  SCIP_VAR *var = nullptr;
  SCIP_CALL_ABORT(
      SCIPcreateVarBasic(scip, &var, name.c_str(), lb, ub, obj, type));
  SCIP_CALL_ABORT(SCIPaddVar(scip, var));
  SCIP_VAR *result = var;
  SCIP_CALL_ABORT(SCIPreleaseVar(scip, &var));
  return result;
}
static void constraint(SCIP *scip, const std::string &text) {
  SCIP_CONS *cons = nullptr;
  SCIP_Bool success = FALSE;
  SCIP_CALL_ABORT(SCIPparseCons(scip, &cons, text.c_str(), TRUE, TRUE, TRUE,
                                TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE,
                                &success));
  cr_assert(success, "cannot parse %s", text.c_str());
  SCIP_CALL_ABORT(SCIPaddCons(scip, cons));
  SCIP_CALL_ABORT(SCIPreleaseCons(scip, &cons));
}
static SCIP *fixture() {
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
  for (int i = 0; i < 2; ++i) {
    std::string n = std::to_string(i);
    variable(scip, "y" + n, 0, 1, 0, SCIP_VARTYPE_BINARY);
    variable(scip, "q" + n, 0, 1, 0);
    variable(scip, "H" + n, 0, 3, 0);
    variable(scip, "P" + n, 0, 5, 1);
    constraint(scip,
               "[linear] <lo" + n + ">: <q" + n + "> -0.25<y" + n + "> >= 0;");
    constraint(scip,
               "[linear] <hi" + n + ">: <q" + n + "> -<y" + n + "> <= 0;");
    constraint(scip, "[nonlinear] <curve" + n + ">: <H" + n +
                         "> - <speed>^2 - <q" + n + ">^2 == 0;");
    constraint(scip, "[linear] <head" + n + ">: <H" + n + "> -<delta> -10<y" +
                         n + "> >= -10;");
    constraint(scip, "[nonlinear] <power" + n + ">: <P" + n + "> - <y" + n +
                         ">*<speed>^3 - <q" + n + ">*<speed>^2 - <q" + n +
                         ">^3 >= 0;");
  }
  constraint(scip, "[linear] <station-flow>: <pipe> -<q0> -<q1> == 0;");
  return scip;
}
Test(pumpfloors, exactness_and_singletons) {
  cr_assert(rational(0.0) == 0);
  cr_assert(rational(0.1) ==
            Q(Z("3602879701896397")) / Q(Z("36028797018963968")));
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
Test(pumpfloors, shared_speed_original_incumbent_and_lifecycle) {
  SCIP *scip = fixture();
  int conshdlrs = SCIPgetNConshdlrs(scip), presolvers = SCIPgetNPresols(scip),
      separators = SCIPgetNSepas(scip);
  SCIP_CALL_ABORT(
      SCIPsetBoolParam(scip, "constraints/nonlinear/pumpfloors", TRUE));
  // Without presolve reductions the presolved model keeps the fixed speed
  // column, so the shared-speed structure reaches the recognizer.
  SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
  SCIP_CALL_ABORT(SCIPtransformProb(scip));
  State *s = state(scip);
  cr_assert(s->rows.empty()); // rows are certified only after presolve
  int original = SCIPgetNOrigConss(scip);
  SCIP_CALL_ABORT(SCIPpresolve(scip));
  cr_assert(s->rows.empty()); // certified when the search starts
  SCIP_CALL_ABORT(SCIPapplyPumpFloors(scip)); // a direct call here does nothing
  cr_assert(s->rows.empty());
  SCIP_CALL_ABORT(SCIPinstallPumpFloors(scip));
  cr_assert_eq(s->rows.size(), 11);
  for (auto *row : s->rows) {
    cr_assert(SCIPconsIsTransformed(row));
    cr_assert_not(SCIPconsIsChecked(row));
    cr_assert_not(SCIPconsIsEnforced(row));
    cr_assert_not(SCIPconsIsModifiable(row));
    cr_assert_not(SCIPconsIsRemovable(row));
  }
  SCIP_CALL_ABORT(SCIPfreeTransform(scip));
  cr_assert(s->rows.empty());
  SCIP_CALL_ABORT(SCIPsetRealParam(scip, "numerics/feastol", 1e-7));
  SCIP_CALL_ABORT(SCIPpresolve(scip));
  SCIP_CALL_ABORT(SCIPinstallPumpFloors(scip));
  cr_assert_eq(s->rows.size(), 11);
  int added = SCIPgetNConss(scip);
  SCIP_CALL_ABORT(SCIPinstallPumpFloors(scip)); // a repeated call adds nothing
  cr_assert_eq(s->rows.size(), 11);
  cr_assert_eq(SCIPgetNConss(scip), added);
  cr_assert_eq(SCIPgetNOrigConss(scip), original);
  cr_assert_eq(SCIPgetNConshdlrs(scip), conshdlrs);
  cr_assert_eq(SCIPgetNPresols(scip), presolvers);
  cr_assert_eq(SCIPgetNSepas(scip), separators);
  // Also change acceptance settings with a live transform: solve must rebuild
  // its certificate rather than reuse the rows from the old tolerance.
  SCIP_CALL_ABORT(SCIPsetRealParam(scip, "numerics/feastol", 1e-6));
  SCIP_CALL_ABORT(SCIPsetRealParam(scip, "limits/time", 10));
  SCIP_CALL_ABORT(SCIPpresolve(scip));
  cr_assert(s->rows.empty());
  SCIP_CALL_ABORT(SCIPsolve(scip));
  cr_assert_float_eq(s->feastol, 1e-6, 1e-15);
  cr_assert_eq(SCIPgetNOrigConss(scip), original);
  cr_assert_not_null(SCIPgetBestSol(scip));
  SCIP_Bool feasible = FALSE;
  SCIP_CALL_ABORT(
      SCIPcheckSolOrig(scip, SCIPgetBestSol(scip), &feasible, TRUE, TRUE));
  cr_assert(feasible);
  cr_assert_float_eq(SCIPgetPrimalbound(scip), 3.0, 1e-5);
  SCIP_CALL_ABORT(SCIPfree(&scip));
  cr_assert_eq(BMSgetMemoryUsed(), 0);
}
Test(pumpfloors, stored_varbound_upgrade_preserves_flags) {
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
  SCIP_CALL_ABORT(SCIPcreateConsLinear(
      scip, &cons, "unchecked", 2, vars, values, -0.1, SCIPinfinity(scip), TRUE,
      TRUE, FALSE, FALSE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE));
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

Test(pumpfloors, accepted_original_link_residual) {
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
    SCIP_CALL_ABORT(
        SCIPsetSolVal(scip, sol, SCIPfindVar(scip, names[j]), values[j]));
  SCIP_Bool feasible = FALSE;
  SCIP_CALL_ABORT(SCIPcheckSolOrig(scip, sol, &feasible, TRUE, TRUE));
  cr_assert(feasible);
  SCIP_CALL_ABORT(
      SCIPsetBoolParam(scip, "constraints/nonlinear/pumpfloors", TRUE));
  SCIP_CALL_ABORT(SCIPapplyPumpFloors(scip));
  State *s = state(scip);
  cr_assert_eq(s->rows.size(), 1);
  SCIP_CONS *row = s->rows[0];
  Q activity = 0;
  for (int j = 0; j < SCIPgetNVarsLinear(scip, row); ++j)
    activity +=
        rational(SCIPgetValsLinear(scip, row)[j]) *
        rational(SCIPgetSolVal(scip, sol, SCIPgetVarsLinear(scip, row)[j]));
  cr_assert(activity < 0);
  cr_assert(activity >= rational(SCIPgetLhsLinear(scip, row)));
  SCIP_CALL_ABORT(SCIPfreeSol(scip, &sol));
  SCIP_CALL_ABORT(SCIPfree(&scip));
  cr_assert_eq(BMSgetMemoryUsed(), 0);
}

static SCIP *readfixture(const char *name) {
  SCIP *s = nullptr;
  SCIP_CALL_ABORT(SCIPcreate(&s));
  SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(s));
  std::string path(__FILE__);
  path =
      path.substr(0, path.find_last_of('/')) + "/pumpfloors/" + name + ".cip";
  SCIP_CALL_ABORT(SCIPreadProb(s, path.c_str(), nullptr));
  SCIP_CALL_ABORT(
      SCIPsetBoolParam(s, "constraints/nonlinear/pumpfloors", TRUE));
  return s;
}
static void storedWitness(SCIP *s, const std::map<std::string, double> &point,
                          int expected) {
  SCIP_SOL *sol = nullptr;
  SCIP_CALL_ABORT(SCIPcreateOrigSol(s, &sol, nullptr));
  for (const auto &v : point)
    SCIP_CALL_ABORT(
        SCIPsetSolVal(s, sol, SCIPfindVar(s, v.first.c_str()), v.second));
  SCIP_Bool feasible = FALSE;
  SCIP_CALL_ABORT(SCIPcheckSolOrig(s, sol, &feasible, TRUE, TRUE));
  cr_assert(feasible);
  SCIP_CALL_ABORT(SCIPapplyPumpFloors(s));
  cr_assert_eq(state(s)->rows.size(), expected);
  for (auto *row : state(s)->rows) {
    Q a = 0;
    for (int j = 0; j < SCIPgetNVarsLinear(s, row); ++j)
      a += rational(SCIPgetValsLinear(s, row)[j]) *
           rational(SCIPgetSolVal(s, sol, SCIPgetVarsLinear(s, row)[j]));
    cr_assert(a >= rational(SCIPgetLhsLinear(s, row)),
              "row %s cuts off original witness", SCIPconsGetName(row));
  }
  SCIP_CALL_ABORT(SCIPfreeSol(s, &sol));
}
Test(pumpfloors, tight_optimum_checks_every_stored_station_row) {
  SCIP *s = readfixture("station2");
  storedWitness(s,
                {{"q1", .5},
                 {"q2", .5},
                 {"w", std::sqrt(1.25)},
                 {"H1", 1},
                 {"H2", 1},
                 {"D", 1},
                 {"L", .5},
                 {"T", .5},
                 {"X", 1},
                 {"P1", .5},
                 {"P2", .5}},
                11);
  SCIP_CALL_ABORT(SCIPfree(&s));
  cr_assert_eq(BMSgetMemoryUsed(), 0);
}
Test(pumpfloors, duplicate_flow_and_redundant_power_preserve_optimum) {
  for (int repeat = 0; repeat < 2; ++repeat) {
    SCIP *s = readfixture("dup");
    if (repeat)
      constraint(s,
                 "[nonlinear] <repeat>: 2*<P1> - 2*<q>*<w>^2 + 2*<q>^3 >= 0;");
    storedWitness(s,
                  {{"q", .5},
                   {"w", 1},
                   {"H", .75},
                   {"D", .75},
                   {"L", .25},
                   {"T", .5},
                   {"X", .5},
                   {"P1", .375},
                   {"P2", .375}},
                  repeat ? 3 : 2);
    SCIP_CALL_ABORT(SCIPresetPumpFloors(s)); // drop the problem-stage rows
    SCIP_CALL_ABORT(SCIPsetRealParam(s, "limits/time", 10));
    SCIP_CALL_ABORT(SCIPsolve(s));
    cr_assert_eq(SCIPgetStatus(s), SCIP_STATUS_OPTIMAL);
    cr_assert_float_eq(SCIPgetPrimalbound(s), .75, 1e-5);
    SCIP_CALL_ABORT(SCIPfree(&s));
  }
  cr_assert_eq(BMSgetMemoryUsed(), 0);
}
Test(pumpfloors, reversed_premises_and_nonzero_sides_refuse) {
  for (auto name : {"revhead", "revlink"}) {
    SCIP *s = readfixture(name);
    SCIP_CALL_ABORT(SCIPapplyPumpFloors(s));
    cr_assert(state(s)->rows.empty());
    SCIP_CALL_ABORT(SCIPfree(&s));
  }
  for (auto kind : {"head", "power", "foreign"}) {
    SCIP *s = fixture();
    for (int i = 0; i < 2; ++i) {
      std::string n = std::to_string(i);
      if (std::strcmp(kind, "head") == 0 || std::strcmp(kind, "power") == 0) {
        std::string old =
            (std::strcmp(kind, "head") == 0 ? "curve" : "power") + n;
        SCIP_CALL_ABORT(SCIPdelCons(s, SCIPfindCons(s, old.c_str())));
        if (std::strcmp(kind, "head") == 0)
          constraint(s, "[nonlinear] <shift" + n + ">: <H" + n +
                            "> - <speed>^2 - <q" + n + ">^2 == 1;");
        else
          constraint(s, "[nonlinear] <shift" + n + ">: <P" + n + "> - <y" + n +
                            ">*<speed>^3 - <q" + n + ">*<speed>^2 - <q" + n +
                            ">^3 >= 1;");
      } else {
        SCIP_CALL_ABORT(SCIPdelCons(s, SCIPfindCons(s, ("power" + n).c_str())));
        constraint(s, "[nonlinear] <foreign" + n + ">: <P" + n + "> - <y" +
                          std::to_string(1 - i) + ">*<speed>^3 - <q" + n +
                          ">*<speed>^2 - <q" + n + ">^3 >= 0;");
      }
    }
    SCIP_CALL_ABORT(
        SCIPsetBoolParam(s, "constraints/nonlinear/pumpfloors", TRUE));
    SCIP_CALL_ABORT(SCIPapplyPumpFloors(s));
    cr_assert(state(s)->rows.empty());
    SCIP_CALL_ABORT(SCIPfree(&s));
  }
  cr_assert_eq(BMSgetMemoryUsed(), 0);
}
Test(pumpfloors, incomplete_station_keeps_only_valid_pump_rows) {
  SCIP *s = fixture();
  SCIP_CALL_ABORT(SCIPdelCons(s, SCIPfindCons(s, "station-flow")));
  constraint(s, "[linear] <incomplete>: <pipe> -<q0> == 0;");
  SCIP_CALL_ABORT(
      SCIPsetBoolParam(s, "constraints/nonlinear/pumpfloors", TRUE));
  SCIP_CALL_ABORT(SCIPapplyPumpFloors(s));
  cr_assert_eq(state(s)->rows.size(), 2);
  SCIP_CALL_ABORT(SCIPfree(&s));
  cr_assert_eq(BMSgetMemoryUsed(), 0);
}
Test(pumpfloors, station_witness_requires_acceptance_allowance) {
  SCIP *s = nullptr;
  SCIP_CALL_ABORT(SCIPcreate(&s));
  SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(s));
  SCIP_CALL_ABORT(SCIPcreateProbBasic(s, "station allowance"));
  variable(s, "q0", .001, .005, 0);
  variable(s, "q1", .001, .005, 0);
  variable(s, "w", 30, 40, 0);
  variable(s, "X", 0, .01, 0);
  variable(s, "V", 0, .001, 0);
  variable(s, "L", 0, 1000, 0);
  variable(s, "D", 0, 2000, 0);
  variable(s, "T", 1000, 1000, 0);
  constraint(s, "[nonlinear] <square>: <V> - <X>^2 == 0;");
  constraint(s, "[linear] <loss>: <L> -1000000<V> == 0;");
  constraint(s, "[linear] <network>: <D> -<L> -<T> == 0;");
  std::map<std::string, double> point{{"w", std::sqrt(1099.1 + .005 * .005)},
                                      {"X", .01},
                                      {"V", .0000991},
                                      {"L", 99.1},
                                      {"D", 1099.1},
                                      {"T", 1000}};
  for (int i = 0; i < 2; ++i) {
    std::string n = std::to_string(i);
    variable(s, "H" + n, 0, 2000, 0);
    variable(s, "P" + n, 0, 20, 1);
    constraint(s, "[nonlinear] <head" + n + ">: <H" + n + "> - <w>^2 + <q" + n +
                      ">^2 <= 0;");
    constraint(s, "[linear] <link" + n + ">: <H" + n + "> -<D> >= 0;");
    constraint(s, "[nonlinear] <power" + n + ">: <P" + n + "> - <q" + n +
                      ">*<w>^2 + <q" + n + ">^3 >= 0;");
    point["q" + n] = .005;
    point["H" + n] = 1099.1;
    point["P" + n] = 5.4955;
  }
  constraint(s, "[linear] <total>: <X> -<q0> -<q1> == 0;");
  SCIP_CALL_ABORT(
      SCIPsetBoolParam(s, "constraints/nonlinear/pumpfloors", TRUE));
  storedWitness(s, point, 11);
  cr_assert(point["P0"] + point["P1"] < 1000 * .01 + 1000000 * .01 * .01 * .01);
  SCIP_CALL_ABORT(SCIPfree(&s));
  cr_assert_eq(BMSgetMemoryUsed(), 0);
}
Test(pumpfloors, supported_libm_and_child_arithmetic_budgets) {
  cr_assert(coveredLibm("2.34"));
  cr_assert(coveredLibm("2.39"));
  cr_assert_not(coveredLibm("2.40"));
  SCIP *s = nullptr;
  SCIP_CALL_ABORT(SCIPcreate(&s));
  SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(s));
  SCIP_CALL_ABORT(SCIPcreateProbBasic(s, "budget"));
  auto *x = variable(s, "x", 0, 1, 0);
  variable(s, "p", 0, 1, 1);
  SCIP_EXPR *v = nullptr, *sum = nullptr;
  SCIP_CALL_ABORT(SCIPcreateExprVar(s, &v, x, nullptr, nullptr));
  std::vector<SCIP_EXPR *> children(10000, v);
  std::vector<double> coefs(10000, 1.);
  SCIP_CALL_ABORT(SCIPcreateExprSum(s, &sum, children.size(), children.data(),
                                    coefs.data(), 0, nullptr, nullptr));
  SCIP_CONS *c = nullptr;
  SCIP_CALL_ABORT(
      SCIPcreateConsBasicNonlinear(s, &c, "sum", sum, -SCIPinfinity(s), 1));
  SCIP_CALL_ABORT(SCIPaddCons(s, c));
  SCIP_CALL_ABORT(SCIPreleaseCons(s, &c));
  SCIP_CALL_ABORT(SCIPreleaseExpr(s, &sum));
  SCIP_CALL_ABORT(SCIPreleaseExpr(s, &v));
  Model m(s);
  m.budget.deadline = Budget::now() + 30;
  m.capture();
  cr_assert_geq(m.budget.work, 10000);
  m.budget.deadline = Budget::now() - 1;
  bool exhausted = false;
  try {
    m.band(m.rows[0]);
  } catch (const Exhausted &) {
    exhausted = true;
  }
  cr_assert(exhausted);
  m.budget.deadline = Budget::now() + 30;
  auto before = m.budget.work;
  m.band(m.rows[0]);
  cr_assert_geq(m.budget.work - before, 10000);
  Row huge;
  Node value;
  value.kind = Node::VALUE;
  value.constant = Q(1) / Q(Z(1) << 4097);
  huge.nodes.push_back(value);
  exhausted = false;
  try {
    m.band(huge);
  } catch (const Exhausted &) {
    exhausted = true;
  }
  cr_assert(exhausted);
  exhausted = false;
  try {
    m.budget.check(Q(1) / Q(Z(1) << 4097));
  } catch (const Exhausted &) {
    exhausted = true;
  }
  cr_assert(exhausted);
  SCIP_CALL_ABORT(SCIPfree(&s));
  cr_assert_eq(BMSgetMemoryUsed(), 0);
}

Test(pumpfloors, unequal_prices_keep_tight_station_witness) {
  SCIP *s = readfixture("station2");
  SCIP_CALL_ABORT(SCIPdelCons(s, SCIPfindCons(s, "power2")));
  constraint(s, "[nonlinear] <unequal>: <P2> - 2*<q2>*<w>^2 + 2*<q2>^3 >= 0;");
  storedWitness(s,
                {{"q1", .5},
                 {"q2", .5},
                 {"w", std::sqrt(1.25)},
                 {"H1", 1},
                 {"H2", 1},
                 {"D", 1},
                 {"L", .5},
                 {"T", .5},
                 {"X", 1},
                 {"P1", .5},
                 {"P2", 1}},
                11);
  SCIP_CALL_ABORT(SCIPfree(&s));
  cr_assert_eq(BMSgetMemoryUsed(), 0);
}

Test(pumpfloors, accepted_points_require_each_pump_allowance)
{
   // A-H isolate scaled head/power checks, a derived head bound, binary
   // movement, their combination, lower/off flow bands and a square lift.
   for( char kind : std::string("ABCDEFGH") )
   {
      SCIP* s = nullptr;
      SCIP_CALL_ABORT( SCIPcreate(&s) );
      SCIP_CALL_ABORT( SCIPincludeDefaultPlugins(s) );
      SCIP_CALL_ABORT( SCIPcreateProbBasic(s, "accepted pump premise") );
      const bool gated = kind == 'D' || kind == 'E' || kind == 'F' || kind == 'G';
      const bool derived = kind == 'C' || kind == 'E' || kind == 'H';
      const bool plushead = kind == 'D' || kind == 'E' || kind == 'G';
      const double nominal = kind == 'F' ? 4 : (plushead ? 2 : 1);
      variable(s, "q", gated ? 0 : .1, 1, 0);
      variable(s, "w", kind == 'F' ? 1 : .5, plushead ? 1 : 2, 0);
      variable(s, "H", 0, 10, 0);
      variable(s, "P", 0, kind == 'F' ? 20 : 10, 1);
      variable(s, "D", derived ? 0 : nominal, derived ? 10 : nominal, 0);
      if( kind == 'C' || kind == 'E' )
      {
         variable(s, "Z", kind == 'C' ? .001 : .002, 1, 0);
         constraint(s, "[linear] <derived>: <D> -1000<Z> == 0;");
      }
      if( kind == 'H' )
      {
         variable(s, "L", -10, 10, 0);
         variable(s, "V", -1, 1, 0);
         variable(s, "X", 0, 1, 0);
         variable(s, "T", 1, 1, 0);
         constraint(s, "[nonlinear] <square>: <V> - <X>^2 == 0;");
         constraint(s, "[linear] <loss>: <L> -1000<V> == 0;");
         constraint(s, "[linear] <network>: <D> -<L> -<T> == 0;");
      }
      if( gated )
      {
         variable(s, "y", 0, 1, 0, SCIP_VARTYPE_BINARY);
         constraint(s, kind == 'F' ? "[linear] <lo>: 0.001<q> -0.0005<y> >= 0;"
            : "[linear] <lo>: <q> -0.25<y> >= 0;");
         constraint(s, kind == 'G' ? "[linear] <hi>: 0.001<q> -0.001<y> <= 0;"
            : "[linear] <hi>: <q> -<y> <= 0;");
      }
      std::string hs = kind == 'A' || kind == 'E' ? "0.001" : "1";
      std::string ps = kind == 'B' || kind == 'E' ? "0.001" : "1";
      std::string headrow = "[nonlinear] <head>: " + hs + "*<H> - " + hs + "*<w>^2";
      if( kind != 'F' )
         headrow += (plushead ? " - " : " + ") + hs + "*<q>^2";
      constraint(s, headrow + " <= 0;");
      constraint(s, "[nonlinear] <power>: " + ps + "*<P> - " + ps + "*<q>*<w>^2"
         + (plushead || kind == 'F' ? " - " : " + ") + ps + "*<q>^3 >= 0;");
      if( plushead )
         constraint(s, kind == 'G' ? "[linear] <link>: <H> -<D> -10<y> >= -10;"
            : "[linear] <link>: <H> -<D> -2000<y> >= -2000;");
      else
         constraint(s, "[linear] <link>: <H> -<D> >= 0;");

      double q = .5, d = nominal, h = nominal, actual = nominal;
      std::map<std::string, double> point;
      if( kind == 'A' )
         actual -= .0009;
      if( kind == 'C' || kind == 'H' )
         d = h = actual = .9991;
      if( kind == 'D' || kind == 'E' )
      {
         q = 1;
         d = kind == 'E' ? 1.9991 : 2;
         h = d - .0037;
         actual = h - (kind == 'E' ? .0009 : 0);
      }
      double w = std::sqrt(actual + (plushead ? -q*q : q*q));
      if( kind == 'F' )
      {
         q = .4991;
         w = 2;
      }
      if( kind == 'G' )
      {
         q = .0009;
         w = .5;
         h = w*w + q*q;
      }
      point["q"] = q;
      point["w"] = w;
      point["H"] = h;
      point["D"] = d;
      point["P"] = q*w*w + (plushead || kind == 'F' ? q*q*q : -q*q*q)
         - (kind == 'B' || kind == 'E' ? .0009 : 0);
      if( gated )
         point["y"] = kind == 'G' ? 0 : (kind == 'D' || kind == 'E' ? 1-9e-7 : 1);
      if( kind == 'C' || kind == 'E' )
         point["Z"] = (kind == 'C' ? .001 : .002) - 9e-7;
      if( kind == 'H' )
      {
         point["L"] = -.0009;
         point["V"] = -9e-7;
         point["X"] = 0;
         point["T"] = 1;
      }
      SCIP_CALL_ABORT( SCIPsetBoolParam(s, "constraints/nonlinear/pumpfloors", TRUE) );
      storedWitness(s, point, 1);
      SCIP_CALL_ABORT( SCIPfree(&s) );
      cr_assert_eq(BMSgetMemoryUsed(), 0);
   }
}

Test(pumpfloors, structural_screen_keeps_lifted_cubics_and_declines_binary_quadratics)
{
   SCIP* s = nullptr;
   SCIP_CALL_ABORT(SCIPcreate(&s));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(s));
   SCIP_CALL_ABORT(SCIPcreateProbBasic(s, "binary quadratic"));
   variable(s, "x", 0, 1, 0, SCIP_VARTYPE_BINARY);
   variable(s, "P", -100, 100, 1);
   constraint(s, "[nonlinear] <curve>: <P> -<x>^2 >= 0;");
   cr_assert_not(operatingDomains(s));
   auto* original = SCIPgetExprNonlinear(SCIPfindCons(s, "curve"));
   SCIP_CALL_ABORT(SCIPsetBoolParam(s, "constraints/nonlinear/pumpfloors", TRUE));
   SCIP_CALL_ABORT(SCIPapplyPumpFloors(s));
   cr_assert(state(s)->rows.empty());
   cr_assert_eq(SCIPgetNOrigVars(s), 2);
   cr_assert_eq(SCIPgetNOrigConss(s), 1);
   cr_assert_eq(SCIPgetExprNonlinear(SCIPfindCons(s, "curve")), original);
   SCIP_CALL_ABORT(SCIPfree(&s));
   SCIP_CALL_ABORT(SCIPcreate(&s));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(s));
   SCIP_CALL_ABORT(SCIPcreateProbBasic(s, "square lift"));
   variable(s, "q", .5, 1, 0);
   variable(s, "w", 1, 2, 0);
   variable(s, "z", 0, 4, 0);
   variable(s, "H", 0, 5, 0);
   variable(s, "D", 1, 1, 0);
   variable(s, "P", 0, 5, 1);
   constraint(s, "[nonlinear] <lift>: <z> -<w>^2 == 0;");
   constraint(s, "[nonlinear] <head>: <H> -<w>^2 + <q>^2 <= 0;");
   constraint(s, "[linear] <link>: <H> -<D> >= 0;");
   constraint(s, "[nonlinear] <power>: <P> -<q>*<z> >= 0;");
   SCIP_CALL_ABORT(SCIPsetBoolParam(s, "constraints/nonlinear/pumpfloors", TRUE));
   storedWitness(s, {{"q", .5}, {"w", std::sqrt(1.25)}, {"z", 1.25}, {"H", 1}, {"D", 1}, {"P", .625}}, 1);
   SCIP_CALL_ABORT(SCIPfree(&s));
   cr_assert_eq(BMSgetMemoryUsed(), 0);
}

/* A row in use during the search must hold at every point that SCIP accepts
 * there, which is in the presolved model. Here presolve eliminates the head D
 * through V - D = 1000 and substitutes it into the big-M link, whose side
 * becomes about 1004.75; the relative row tolerance then accepts a head about
 * 1e-3 below D, where the original link accepts only about 1e-5. The point
 * below is accepted by the checks of the presolved model, including the
 * original bounds of D, and rejected by those of the original model.
 */
Test(pumpfloors, rows_hold_at_points_accepted_by_presolved_checks) {
  SCIP *s = readfixture("offsethead");
  SCIP_CALL_ABORT(SCIPpresolve(s));
  cr_assert_eq(SCIPgetStage(s), SCIP_STAGE_PRESOLVED);
  SCIP_SOL *sol = nullptr;
  SCIP_CALL_ABORT(SCIPcreateSol(s, &sol, nullptr));
  double V = 1002, H = 2 - 9e-4, w = std::sqrt(H - 1);
  std::map<std::string, double> point{{"y", 1}, {"q", 1}, {"V", V}, {"H", H},
                                      {"w", w}, {"P", 1 + w * w}};
  for (const auto &v : point) {
    SCIP_VAR *orig = nullptr, *trans = nullptr;
    for (int j = 0; j < SCIPgetNOrigVars(s); ++j)
      if (v.first == SCIPvarGetName(SCIPgetOrigVars(s)[j]))
        orig = SCIPgetOrigVars(s)[j];
    cr_assert_not_null(orig);
    SCIP_CALL_ABORT(SCIPgetTransformedVar(s, orig, &trans));
    cr_assert(SCIPvarIsActive(trans), "%s is not active", v.first.c_str());
    SCIP_CALL_ABORT(SCIPsetSolVal(s, sol, trans, v.second));
  }
  // The rows are certified when the search starts; the test checks them there.
  SCIP_Bool feasible = FALSE;
  SCIP_CALL_ABORT(SCIPcheckSol(s, sol, TRUE, TRUE, TRUE, TRUE, TRUE, &feasible));
  cr_assert(feasible, "the presolved model must accept the point");
  SCIP_CALL_ABORT(SCIPcheckSolOrig(s, sol, &feasible, FALSE, TRUE));
  cr_assert_not(feasible, "the original model must reject the point");
  // The rows are certified when the search starts; check them after it. On
  // the presolved model the head is the offset column V - 1000, which the
  // recognizer does not accept, so no row may be published.
  SCIP_CALL_ABORT(SCIPsetLongintParam(s, "limits/nodes", 1));
  SCIP_CALL_ABORT(SCIPsolve(s));
  cr_assert(state(s)->rows.empty());
  for (auto *row : state(s)->rows) {
    Q a = 0;
    for (int j = 0; j < SCIPgetNVarsLinear(s, row); ++j)
      a += rational(SCIPgetValsLinear(s, row)[j]) *
           rational(SCIPgetSolVal(s, sol, SCIPgetVarsLinear(s, row)[j]));
    cr_assert(a >= rational(SCIPgetLhsLinear(s, row)),
              "row %s excludes a point accepted in the presolved model",
              SCIPconsGetName(row));
  }
  SCIP_CALL_ABORT(SCIPfreeSol(s, &sol));
  SCIP_CALL_ABORT(SCIPfree(&s));
  cr_assert_eq(BMSgetMemoryUsed(), 0);
}

/* The search may start from a presolved model that was changed after presolve.
 * Here the transformed link is weakened between presolve and solve, so that a
 * head 0.5 below D is accepted; rows certified before the change would exclude
 * that point, rows certified when the search starts must not.
 */
Test(pumpfloors, rows_follow_premises_changed_after_presolve) {
  SCIP *s = readfixture("offsethead");
  SCIP_CALL_ABORT(SCIPdelCons(s, SCIPfindCons(s, "alias")));
  SCIP_CALL_ABORT(SCIPpresolve(s));
  SCIP_CONS *link = nullptr;
  SCIP_CALL_ABORT(SCIPgetTransformedCons(s, SCIPfindOrigCons(s, "link"), &link));
  cr_assert_not_null(link);
  cr_assert_str_eq(SCIPconshdlrGetName(SCIPconsGetHdlr(link)), "linear");
  // In the presolved form 4.75 y - H + D <= 4.75 the head of an on pump
  // reaches D; raising the side by 0.5 lets it fall 0.5 below D.
  SCIP_CALL_ABORT(
      SCIPchgRhsLinear(s, link, SCIPgetRhsLinear(s, link) + 0.5));
  SCIP_SOL *sol = nullptr;
  SCIP_CALL_ABORT(SCIPcreateSol(s, &sol, nullptr));
  double H = 1.5, w = std::sqrt(H - 1);
  std::map<std::string, double> point{{"y", 1}, {"q", 1}, {"D", 2}, {"H", H},
                                      {"w", w}, {"P", 1 + w * w}};
  for (const auto &v : point) {
    SCIP_VAR *orig = nullptr, *trans = nullptr;
    for (int j = 0; j < SCIPgetNOrigVars(s); ++j)
      if (v.first == SCIPvarGetName(SCIPgetOrigVars(s)[j]))
        orig = SCIPgetOrigVars(s)[j];
    cr_assert_not_null(orig);
    SCIP_CALL_ABORT(SCIPgetTransformedVar(s, orig, &trans));
    cr_assert(SCIPvarIsActive(trans), "%s is not active", v.first.c_str());
    SCIP_CALL_ABORT(SCIPsetSolVal(s, sol, trans, v.second));
  }
  SCIP_Bool feasible = FALSE;
  SCIP_CALL_ABORT(SCIPcheckSol(s, sol, TRUE, TRUE, TRUE, TRUE, TRUE, &feasible));
  cr_assert(feasible, "the changed presolved model must accept the point");
  SCIP_CALL_ABORT(SCIPsetLongintParam(s, "limits/nodes", 1));
  SCIP_CALL_ABORT(SCIPsolve(s));
  // Before the change the link certifies one pump row; after it the link no
  // longer matches, so the solve installs none.
  cr_assert(state(s)->rows.empty());
  for (auto *row : state(s)->rows) {
    Q a = 0;
    for (int j = 0; j < SCIPgetNVarsLinear(s, row); ++j)
      a += rational(SCIPgetValsLinear(s, row)[j]) *
           rational(SCIPgetSolVal(s, sol, SCIPgetVarsLinear(s, row)[j]));
    cr_assert(a >= rational(SCIPgetLhsLinear(s, row)),
              "row %s excludes a point accepted after the change",
              SCIPconsGetName(row));
  }
  SCIP_CALL_ABORT(SCIPfreeSol(s, &sol));
  SCIP_CALL_ABORT(SCIPfree(&s));
  cr_assert_eq(BMSgetMemoryUsed(), 0);
}

/* In the LP SCIP checks a linear row through its LP row, which rounds a
 * coefficient within epsilon of an integer. The band of x - 1.0000000005 y
 * must charge the change, 5e-10 per unit of |y|.
 */
Test(pumpfloors, band_charges_lp_row_coefficient_rounding) {
  SCIP *s = nullptr;
  SCIP_CALL_ABORT(SCIPcreate(&s));
  SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(s));
  SCIP_CALL_ABORT(SCIPcreateProbBasic(s, "lp row rounding"));
  variable(s, "x", 0, 10000, 0);
  variable(s, "y", 0, 10000, 0);
  variable(s, "z", 0, 10000, 0);
  constraint(s, "[linear] <near>: <x> -1.0000000005<y> >= 0;");
  constraint(s, "[linear] <far>: <x> -1.5<z> >= 0;");
  Model m(s);
  m.budget.deadline = Budget::now() + 10;
  m.capture();
  int y = m.index.at(SCIPfindVar(s, "y")), z = m.index.at(SCIPfindVar(s, "z"));
  Q near = -1, far = -1;
  for (const auto &row : m.rows) {
    if (row.p.count({y}))
      near = m.band(row, y).second;
    if (row.p.count({z}))
      far = m.band(row, z).second;
  }
  cr_assert(near >= Q(1) / Q(2000000000), "rounding of the y coefficient is not charged");
  cr_assert(far >= 0 && far < Q(1) / Q(1000000000000LL));
  SCIP_CALL_ABORT(SCIPfree(&s));
  cr_assert_eq(BMSgetMemoryUsed(), 0);
}

/* A restart presolves the model again and keeps cuts and conflicts derived
 * from rows certified for the previous presolved model, so SCIP does not
 * restart while the rows are in use.
 */
Test(pumpfloors, no_restart_while_rows_are_in_use) {
  for (int on = 0; on < 2; ++on) {
    SCIP *s = fixture();
    SCIP_CALL_ABORT(SCIPsetBoolParam(s, "constraints/nonlinear/pumpfloors", on));
    SCIP_CALL_ABORT(SCIPsetIntParam(s, "presolving/maxrounds", 0));
    SCIP_CALL_ABORT(SCIPsetRealParam(s, "limits/time", 10));
    SCIP_CALL_ABORT(SCIPsolve(s));
    if (on) {
      cr_assert_eq(state(s)->rows.size(), 11);
      cr_assert_eq(SCIPgetNRuns(s), 1);
    } else
      cr_assert_geq(SCIPgetNRuns(s), 2); // the same model restarts without the rows
    SCIP_CALL_ABORT(SCIPfree(&s));
  }
  // A restart requested by the user while the search is interrupted is not
  // performed when the search resumes either.
  SCIP *s = fixture();
  SCIP_CALL_ABORT(SCIPsetBoolParam(s, "constraints/nonlinear/pumpfloors", TRUE));
  SCIP_CALL_ABORT(SCIPsetIntParam(s, "presolving/maxrounds", 0));
  SCIP_CALL_ABORT(SCIPsetIntParam(s, "presolving/maxrestarts", 0));
  SCIP_CALL_ABORT(SCIPsetLongintParam(s, "limits/nodes", 1));
  SCIP_CALL_ABORT(SCIPsolve(s));
  cr_assert_eq(SCIPgetStage(s), SCIP_STAGE_SOLVING);
  cr_assert_eq(state(s)->rows.size(), 11);
  SCIP_CALL_ABORT(SCIPrestartSolve(s));
  SCIP_CALL_ABORT(SCIPsetIntParam(s, "presolving/maxrestarts", -1));
  SCIP_CALL_ABORT(SCIPsetLongintParam(s, "limits/nodes", -1));
  SCIP_CALL_ABORT(SCIPsolve(s));
  cr_assert_eq(SCIPgetNRuns(s), 1);
  SCIP_CALL_ABORT(SCIPfree(&s));
  cr_assert_eq(BMSgetMemoryUsed(), 0);
}

/* SCIP deletes a linear row as redundant when its activity bounds reach the
 * sides within numerics/epsilon, independently of the feasibility tolerance;
 * the allowance for a deleted row charges it. A premise side within reach of
 * SCIP's infinity is not used, because checks clamp activities there.
 */
Test(pumpfloors, deleted_rows_charge_epsilon_and_near_infinite_sides_refuse) {
  SCIP *s = nullptr;
  SCIP_CALL_ABORT(SCIPcreate(&s));
  SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(s));
  SCIP_CALL_ABORT(SCIPcreateProbBasic(s, "redundancy epsilon"));
  SCIP_CALL_ABORT(SCIPsetRealParam(s, "numerics/epsilon", 1e-4));
  SCIP_CALL_ABORT(SCIPsetRealParam(s, "numerics/feastol", 1e-4));
  variable(s, "x", 0, 1, 0);
  variable(s, "y", 0, 1, 0, SCIP_VARTYPE_BINARY);
  variable(s, "z", 0, 1e21, 0);
  constraint(s, "[linear] <pair>: <x> +<y> <= 1.9995;");
  constraint(s, "[linear] <huge>: <z> <= 9.999995e19;");
  Model m(s);
  m.budget.deadline = Budget::now() + 10;
  m.capture();
  int z = m.index.at(SCIPfindVar(s, "z"));
  bool pair = false;
  for (const auto &row : m.rows) {
    cr_assert_not(row.p.count({z}), "a side near infinity was captured");
    if (row.p.size() == 2) {
      pair = true;
      cr_assert(m.deleted(row, -1) >= Q(1) / Q(10000));
    }
  }
  cr_assert(pair);
  SCIP_CALL_ABORT(SCIPfree(&s));
  cr_assert_eq(BMSgetMemoryUsed(), 0);
}

/* Positive case: on the offset fixture without its alias the presolved model
 * keeps D as a column and the solve installs a pump row. The row must hold at
 * a point that the presolved model accepts at the edge of its tolerances: D
 * below its bound, the link, the head and the power rows violated by nearly
 * their tolerances.
 */
Test(pumpfloors, presolved_rows_hold_at_tolerance_edge) {
  SCIP *s = readfixture("offsethead");
  SCIP_CALL_ABORT(SCIPdelCons(s, SCIPfindCons(s, "alias")));
  SCIP_CALL_ABORT(SCIPpresolve(s));
  SCIP_SOL *sol = nullptr;
  SCIP_CALL_ABORT(SCIPcreateSol(s, &sol, nullptr));
  double D = 2 - 1.9e-6, H = D - 4.7e-6, w = std::sqrt(H - 1 - 0.9e-6);
  std::map<std::string, double> point{{"y", 1}, {"q", 1}, {"D", D}, {"H", H},
                                      {"w", w}, {"P", w * w + 1 - 0.9e-6}};
  for (const auto &v : point) {
    SCIP_VAR *orig = nullptr, *trans = nullptr;
    for (int j = 0; j < SCIPgetNOrigVars(s); ++j)
      if (v.first == SCIPvarGetName(SCIPgetOrigVars(s)[j]))
        orig = SCIPgetOrigVars(s)[j];
    cr_assert_not_null(orig);
    SCIP_CALL_ABORT(SCIPgetTransformedVar(s, orig, &trans));
    cr_assert(SCIPvarIsActive(trans), "%s is not active", v.first.c_str());
    SCIP_CALL_ABORT(SCIPsetSolVal(s, sol, trans, v.second));
  }
  SCIP_Bool feasible = FALSE;
  SCIP_CALL_ABORT(SCIPcheckSol(s, sol, TRUE, TRUE, TRUE, TRUE, TRUE, &feasible));
  cr_assert(feasible, "the presolved model must accept the point");
  SCIP_CALL_ABORT(SCIPsetLongintParam(s, "limits/nodes", 1));
  SCIP_CALL_ABORT(SCIPsolve(s));
  cr_assert_eq(state(s)->rows.size(), 1);
  for (auto *row : state(s)->rows) {
    Q a = 0;
    for (int j = 0; j < SCIPgetNVarsLinear(s, row); ++j)
      a += rational(SCIPgetValsLinear(s, row)[j]) *
           rational(SCIPgetSolVal(s, sol, SCIPgetVarsLinear(s, row)[j]));
    cr_assert(a >= rational(SCIPgetLhsLinear(s, row)),
              "row %s excludes a point accepted in the presolved model",
              SCIPconsGetName(row));
    cr_assert(a < rational(SCIPgetLhsLinear(s, row)) + Q(1) / Q(1000),
              "the point is not near the row");
  }
  SCIP_CALL_ABORT(SCIPfreeSol(s, &sol));
  SCIP_CALL_ABORT(SCIPfree(&s));
  cr_assert_eq(BMSgetMemoryUsed(), 0);
}

/* With lp/checkprimfeas off, SCIP accepts the LP solver's own feasibility check
 * of an LP solution, which the allowances do not cover; the feature refuses,
 * and switching the check off after the rows exist rebuilds the problem.
 */
Test(pumpfloors, refuses_unchecked_lp_primal_feasibility) {
  SCIP *s = fixture();
  SCIP_CALL_ABORT(SCIPsetBoolParam(s, "constraints/nonlinear/pumpfloors", TRUE));
  SCIP_CALL_ABORT(SCIPsetIntParam(s, "presolving/maxrounds", 0));
  SCIP_CALL_ABORT(SCIPsetBoolParam(s, "lp/checkprimfeas", FALSE));
  SCIP_CALL_ABORT(SCIPsetLongintParam(s, "limits/nodes", 1));
  SCIP_CALL_ABORT(SCIPsolve(s));
  cr_assert(state(s)->rows.empty());
  SCIP_CALL_ABORT(SCIPfreeTransform(s));
  SCIP_CALL_ABORT(SCIPsetBoolParam(s, "lp/checkprimfeas", TRUE));
  SCIP_CALL_ABORT(SCIPsolve(s));
  cr_assert_eq(state(s)->rows.size(), 11);
  cr_assert_eq(SCIPgetStage(s), SCIP_STAGE_SOLVED);
  SCIP_CALL_ABORT(SCIPsetBoolParam(s, "lp/checkprimfeas", FALSE));
  SCIP_CALL_ABORT(SCIPpresolve(s)); // frees the transform: rows certified for the check
  cr_assert_eq(SCIPgetStage(s), SCIP_STAGE_PRESOLVED);
  cr_assert(state(s)->rows.empty());
  SCIP_CALL_ABORT(SCIPsetLongintParam(s, "limits/nodes", 2));
  SCIP_CALL_ABORT(SCIPsolve(s));
  cr_assert(state(s)->rows.empty());
  SCIP_CALL_ABORT(SCIPfree(&s));
  cr_assert_eq(BMSgetMemoryUsed(), 0);
}
