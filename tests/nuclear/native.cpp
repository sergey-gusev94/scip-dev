/* Standalone regression: link to the candidate libscip, see doc/nuclear-root-bounds.md. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/presol_nuclear.h"
#include "scip/solution_adoption.h"
#include "scip/nuclear_certificate.hpp"
#include "scip/cons_linear.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_var.h"
#include "scip/expr_sum.h"
#include <cfenv>
#include <cstdio>
#include <fstream>
#include <cstdlib>
#include <string>
#define CALL(x)                                                                                              \
   do                                                                                                        \
   {                                                                                                         \
      if ((x) != SCIP_OKAY)                                                                                  \
      {                                                                                                      \
         std::fprintf(stderr, "API failure line %d\n", __LINE__);                                            \
         std::exit(2);                                                                                       \
      }                                                                                                      \
   } while (0)
#define CHECK(x)                                                                                             \
   do                                                                                                        \
   {                                                                                                         \
      if (!(x))                                                                                              \
      {                                                                                                      \
         std::fprintf(stderr, "FAIL line %d: %s\n", __LINE__, #x);                                           \
         std::exit(3);                                                                                       \
      }                                                                                                      \
   } while (0)
SCIP *load(const std::string &path)
{
   SCIP *s = nullptr;
   CALL(SCIPcreate(&s));
   CALL(SCIPincludeDefaultPlugins(s));
   CALL(SCIPsetIntParam(s, "display/verblevel", 0));
   CALL(SCIPsetRealParam(s, "limits/time", 30));
   CALL(SCIPsetRealParam(s, "limits/memory", 4096));
   CALL(SCIPreadProb(s, path.c_str(), nullptr));
   return s;
}
SCIP_VAR *match(SCIP *s, bool expected)
{
   SCIP_VAR *v = nullptr;
   double cap = 0;
   CALL(SCIPnuclearRecognize(s, &v, &cap));
   CHECK(bool(v) == expected);
   if (v)
      CHECK(cap >= 1.2 && cap < 1.3);
   return v;
}
static SCIP_DECL_PRESOLEXEC(stopAfterNuclear)
{
   *result = SCIP_DIDNOTRUN;
   return SCIPinterruptSolve(scip);
}
static double offered = 0;
static bool offerOriginal = false;
static bool offerStored = false;
static SCIP_DECL_PRESOLEXEC(offerCarrierDuringPresolve)
{
   *result = SCIP_DIDNOTFIND;
   SCIP_SOL *sol = nullptr;
   SCIP_CALL(SCIPcreateSol(scip, &sol, nullptr));
   SCIP_CALL(SCIPsetSolVal(scip, sol, SCIPfindVar(scip, "lambda"), offered));
   offered = 0;
   SCIP_Bool stored = FALSE;
   SCIP_CALL(SCIPaddSolFree(scip, &sol, &stored));
   CHECK(stored);
   return SCIP_OKAY;
}
// Submit an unchecked solution with the given carrier value at the root.
static SCIP_DECL_HEUREXEC(offerCarrier)
{
   *result = SCIP_DIDNOTRUN;
   if (offered == 0 || SCIPgetDepth(scip) != 0)
      return SCIP_OKAY;
   SCIP_SOL *sol = nullptr;
   SCIP_Bool stored = FALSE;
   if (offerOriginal)
      SCIP_CALL(SCIPcreateOrigSol(scip, &sol, heur));
   else
      SCIP_CALL(SCIPcreateSol(scip, &sol, heur));
   for (int i = 0; i < SCIPgetNOrigVars(scip); ++i)
      if (std::string(SCIPvarGetName(SCIPgetOrigVars(scip)[i])) == "lambda")
         SCIP_CALL(SCIPsetSolVal(scip, sol, SCIPgetOrigVars(scip)[i], offered));
   offered = 0;
   SCIP_CALL(SCIPaddSolFree(scip, &sol, &stored));
   offerStored = stored;
   *result = stored ? SCIP_FOUNDSOL : SCIP_DIDNOTFIND;
   return SCIP_OKAY;
}
void repeatedPadding(SCIP *s, int rows)
{
   SCIP_VAR *z = nullptr;
   CALL(SCIPcreateVarBasic(s, &z, "unused-padding", 0., SCIPinfinity(s), 0., SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(s, z));
   SCIP_EXPR *leaf = nullptr;
   CALL(SCIPcreateExprVar(s, &leaf, z, nullptr, nullptr));
   std::vector<SCIP_EXPR *> children(1024, leaf);
   for (int i = 0; i < rows; ++i)
   {
      SCIP_EXPR *sum = nullptr;
      CALL(SCIPcreateExprSum(s, &sum, 1024, children.data(), nullptr, 0., nullptr, nullptr));
      SCIP_CONS *cons = nullptr;
      std::string name = "padding-" + std::to_string(i);
      CALL(SCIPcreateConsBasicNonlinear(s, &cons, name.c_str(), sum, 0., 0.));
      CALL(SCIPaddCons(s, cons));
      CALL(SCIPreleaseCons(s, &cons));
      CALL(SCIPreleaseExpr(s, &sum));
   }
   CALL(SCIPreleaseExpr(s, &leaf));
   CALL(SCIPreleaseVar(s, &z));
}
static SCIP *carrierModel(SCIP_VARTYPE type, double upper, SCIP_VAR **carrier, double lower = 0.)
{
   SCIP *s = nullptr;
   CALL(SCIPcreate(&s));
   CALL(SCIPincludeDefaultPlugins(s));
   CALL(SCIPcreateProbBasic(s, "carrier-cap"));
   CALL(SCIPsetPresolving(s, SCIP_PARAMSETTING_OFF, TRUE));
   CALL(SCIPsetIntParam(s, "presolving/maxrounds", 1));
   CALL(SCIPsetIntParam(s, "presolving/nuclear/maxrounds", -1));
   CALL(SCIPsetHeuristics(s, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_VAR *y = nullptr;
   CALL(SCIPcreateVarBasic(s, carrier, "lambda", lower, upper, -1., type));
   CALL(SCIPaddVar(s, *carrier));
   CALL(SCIPcreateVarBasic(s, &y, "y", 0., 1., 0., SCIP_VARTYPE_CONTINUOUS));
   CALL(SCIPaddVar(s, y));
   SCIP_VAR *vars[] = {*carrier, y};
   SCIP_Real coefs[] = {1., 1.};
   SCIP_CONS *cons = nullptr;
   CALL(SCIPcreateConsBasicLinear(s, &cons, "sum", 2, vars, coefs, 0.5, 1.5));
   CALL(SCIPaddCons(s, cons));
   CALL(SCIPreleaseCons(s, &cons));
   CALL(SCIPreleaseVar(s, &y));
   return s;
}

static void checkNoAdoption(SCIP *s)
{
   CHECK(SCIPgetNAdoptionChecks(s) == 0);
   CHECK(SCIPconshdlrGetNConss(SCIPfindConshdlr(s, "adoption")) == 0);
}
int main(int argc, char **argv)
{
   CHECK(argc == 2);
   {
      SCIP *s = load(std::string(argv[1]) + "/f2.cip");
      SCIP_VAR *target = nullptr;
      double before = 0, after = 0;
      CALL(SCIPnuclearRecognize(s, &target, &before));
      CHECK(target != nullptr);
      repeatedPadding(s, 100);
      CALL(SCIPnuclearRecognize(s, &target, &after));
      CHECK(target != nullptr && after == before);
      CALL(SCIPfree(&s));
      s = load(std::string(argv[1]) + "/f2.cip");
      repeatedPadding(s, 1001); // more than the full capture's one million references
      std::string log = std::string(argv[1]) + "/screen-limit.log";
      CALL(SCIPsetIntParam(s, "display/verblevel", 5));
      SCIPsetMessagehdlrLogfile(s, log.c_str());
      match(s, false);
      CALL(SCIPfree(&s));
      std::ifstream input(log);
      std::string text((std::istreambuf_iterator<char>(input)), std::istreambuf_iterator<char>());
      CHECK(text.find("bilinear screen references") != std::string::npos);
   }
   for (const char *file : {"pad-under.cip", "pad-over.cip"})
   {
      SCIP *s = load(std::string(argv[1]) + "/" + file);
      match(s, true);
      CALL(SCIPfree(&s));
   }
   {
      std::string log = std::string(argv[1]) + "/epigraph.log";
      SCIP *s = load(std::string(argv[1]) + "/epigraph.cip");
      CALL(SCIPsetIntParam(s, "display/verblevel", 5));
      SCIPsetMessagehdlrLogfile(s, log.c_str());
      match(s, false);
      CALL(SCIPfree(&s));
      std::ifstream input(log);
      std::string text((std::istreambuf_iterator<char>(input)), std::istreambuf_iterator<char>());
      CHECK(text.find("no bilinear equality") != std::string::npos);
   }
   using namespace nuclear;
   CHECK(number(0.) == 0 && number(-0.) == 0 && number(1.) == 1);
   CHECK(number(std::numeric_limits<double>::denorm_min()) == Q(1) / (Int(1) << 1074));
   CHECK(up(Q(1) / 3) >= Q(1) / 3 && down(Q(1) / 3) <= Q(1) / 3);
   CHECK(spacing(Vec{Q(3) / 5, Q(9) / 20, Q(1)}) == Q(1) / 20);
   Data d;
   d.n = 2;
   d.weights = {Vec{Q(1), Q(1)}};
   d.matrix = {{{0, Q(2)}}, {{1, Q(1)}}};
   Work work;
   {
      Work limited;
      limited.expansionused = 32000000;
      Poly p;
      bool stopped = false;
      try { add(p, linear(0), Q(1), limited); }
      catch (const Refuse &) { stopped = true; }
      CHECK(stopped && p.empty());
   }
   Certificate cert(d, work);
   cert.lo = {Q(0), Q(0)};
   cert.hi = {Q(1), Q(1)};
   cert.nlo = cert.nhi = cert.fuel = 1;
   cert.e = cert.s = Vec(2, Q(0));
   CHECK(cert.vectorBound(Vec{Q(1), Q(1)}) == 2);
   bool refused = false;
   try
   {
      cert.vectorBound(Vec(2, Q(0)));
   }
   catch (const Refuse &)
   {
      refused = true;
   }
   CHECK(refused);
   for (int kind = 1; kind <= 3; kind++)
   {
      std::string path = std::string(argv[1]) + "/f" + std::to_string(kind) + ".cip";
      SCIP *s = load(path);
      CHECK(SCIPnuclearEnabled(s));
      CALL(SCIPsetBoolParam(s, "presolving/nuclear/enabled", FALSE));
      CHECK(!SCIPnuclearEnabled(s));
      SCIP_VAR *v = match(s, true);
      CALL(SCIPcaptureVar(s, v));
      CALL(SCIPsetBoolParam(s, "presolving/nuclear/enabled", TRUE));
      for (int t = 0; t < 2; t++)
      {
         CALL(SCIPpresolve(s));
         SCIP_VAR *tr = nullptr;
         CALL(SCIPgetTransformedVar(s, v, &tr));
         CHECK(SCIPvarGetUbGlobal(tr) < 1.3);
         CHECK(SCIPgetNAdoptionChecks(s) == 1);
         CALL(SCIPfreeTransform(s));
         CHECK(SCIPgetNAdoptionChecks(s) == 0);
         CHECK(SCIPisInfinity(s, SCIPvarGetUbOriginal(v)));
      }
      CALL(SCIPchgVarObj(s, v, -.5));
      match(s, false);
      CALL(SCIPreleaseVar(s, &v));
      CALL(SCIPfree(&s));
      s = load(path);
      CALL(std::fesetround(FE_DOWNWARD) == 0 ? SCIP_OKAY : SCIP_ERROR);
      match(s, false);
      CHECK(std::fegetround() == FE_DOWNWARD);
      CHECK(std::fesetround(FE_TONEAREST) == 0);
      CALL(SCIPfree(&s));
      s = load(path);
      CALL(SCIPtransformProb(s));
      match(s, false);
      CALL(SCIPsetBoolParam(s, "presolving/nuclear/enabled", TRUE));
      CALL(SCIPpresolve(s));
      CALL(SCIPfree(&s));
   }
   for (const char *file : {"f3-duplicate", "f1-scaled", "f2-zero-loss", "f2-late"})
   {
      SCIP *s = load(std::string(argv[1]) + "/" + file + ".cip");
      match(s, std::string(file) == "f2-late");
      CALL(SCIPfree(&s));
   }
   {
      SCIP *s = load(std::string(argv[1]) + "/f3-near.cip");
      SCIP_SOL *sol = nullptr;
      CALL(SCIPcreateOrigSol(s, &sol, nullptr));
      const double rate = std::ldexp(1., -30), terminal = 1.2 + 5e-7 - rate;
      for (int i = 0; i < SCIPgetNOrigVars(s); i++)
      {
         SCIP_VAR *v = SCIPgetOrigVars(s)[i];
         const char *name = SCIPvarGetName(v);
         double value = 0;
         if (name[0] == 'k' || name[0] == 'p')
         {
            double fuel = 1.2 + 5e-7 - (name[2] - '0') * rate * .5;
            value = name[0] == 'k' ? fuel : .5 / fuel;
         }
         else if (name[0] == 'f')
            value = 1.;
         else if (std::string(name) == "lambda")
            value = terminal;
         CALL(SCIPsetSolVal(s, sol, v, value));
      }
      SCIP_Bool feasible = FALSE;
      CALL(SCIPcheckSolOrig(s, sol, &feasible, TRUE, TRUE));
      CHECK(feasible);
      SCIP_VAR *target = nullptr;
      double cap = 0;
      CALL(SCIPnuclearRecognize(s, &target, &cap));
      CHECK(target && terminal > 1.2 && cap >= terminal);
      SCIP_PRESOL *stop = nullptr;
      CALL(SCIPincludePresolBasic(s, &stop, "stop_after_nuclear", "test presolve interruption", 9000000, -1,
                                  SCIP_PRESOLTIMING_FAST, stopAfterNuclear, nullptr));
      CALL(SCIPtransformProb(s));
      CALL(SCIPnuclearArm(s, target, cap, SCIPfeastol(s)));
      SCIP_Bool stored = FALSE;
      CALL(SCIPaddSolFree(s, &sol, &stored));
      CHECK(stored && SCIPgetNSols(s) == 1);
      CALL(SCIPpresolve(s));
      SCIP_VAR *tr = nullptr;
      CALL(SCIPgetTransformedVar(s, target, &tr));
      CHECK(SCIPvarGetUbGlobal(tr) == cap);
      CHECK(SCIPgetNAdoptionChecks(s) == 1);
      CALL(SCIPfree(&s));
   }
   {
      SCIP *s = load(std::string(argv[1]) + "/f2.cip");
      CALL(SCIPsetBoolParam(s, "presolving/nuclear/enabled", TRUE));
      SCIP_PRESOL *stop = nullptr;
      CALL(SCIPincludePresolBasic(s, &stop, "stop_after_nuclear", "test presolve interruption", 9000000, -1,
                                  SCIP_PRESOLTIMING_FAST, stopAfterNuclear, nullptr));
      CALL(SCIPpresolve(s));
      SCIP_VAR *tr = SCIPfindVar(s, "lambda");
      CHECK(tr && SCIPvarGetUbGlobal(tr) < 1.3);
      CALL(SCIPfree(&s));
   }
   // A pre-existing solution can be outside the covered set even below the cap.
   for (double factor : {1 + 0x1p-40, 0.5})
   {
      SCIP *s = load(std::string(argv[1]) + "/f2.cip");
      SCIP_PRESOL *stop = nullptr;
      CALL(SCIPincludePresolBasic(s, &stop, "stop_after_nuclear", "test presolve interruption", 9000000, -1,
                                  SCIP_PRESOLTIMING_FAST, stopAfterNuclear, nullptr));
      SCIP_VAR *v = nullptr;
      double cap = 0;
      CALL(SCIPnuclearRecognize(s, &v, &cap));
      CHECK(v != nullptr);
      CALL(SCIPtransformProb(s));
      CALL(SCIPnuclearArm(s, v, cap, SCIPfeastol(s)));
      SCIP_SOL *sol = nullptr;
      SCIP_Bool stored = FALSE;
      CALL(SCIPcreateOrigSol(s, &sol, nullptr));
      CALL(SCIPsetSolVal(s, sol, v, factor * cap));
      CALL(SCIPaddSolFree(s, &sol, &stored));
      CHECK(stored && SCIPgetNSols(s) == 1);
      CALL(SCIPpresolve(s));
      SCIP_VAR *tr = nullptr;
      CALL(SCIPgetTransformedVar(s, v, &tr));
      // Other fast presolvers may tighten lambda in the same round, but not to the cap.
      CHECK(SCIPvarGetUbGlobal(tr) > 1.3);
      checkNoAdoption(s);
      CALL(SCIPfree(&s));
   }
   for (bool relative : {false, true})
   {
      SCIP *s = load(std::string(argv[1]) + "/f2.cip");
      SCIP_PRESOL *stop = nullptr;
      CALL(SCIPincludePresolBasic(s, &stop, "stop_after_nuclear", "test presolve interruption", 9000000, -1,
                                  SCIP_PRESOLTIMING_FAST, stopAfterNuclear, nullptr));
      SCIP_VAR *v = nullptr;
      double cap = 0, paid = SCIPfeastol(s);
      CALL(SCIPnuclearRecognize(s, &v, &cap));
      CHECK(v != nullptr);
      CALL(SCIPtransformProb(s));
      CALL(SCIPnuclearArm(s, v, cap, paid));
      if (relative)
         CALL(SCIPsetBoolParam(s, "constraints/linear/checkrelmaxabs", TRUE));
      else
         CALL(SCIPsetRealParam(s, "numerics/feastol", 2 * paid));
      CALL(SCIPpresolve(s));
      SCIP_VAR *tr = nullptr;
      CALL(SCIPgetTransformedVar(s, v, &tr));
      CHECK(SCIPvarGetUbGlobal(tr) > 1.3);
      checkNoAdoption(s);
      CALL(SCIPfree(&s));
   }
   for (bool integral : {false, true})
   {
      SCIP_VAR *v = nullptr, *tr = nullptr;
      double upper = integral ? 10. : 1.25;
      SCIP *s = carrierModel(integral ? SCIP_VARTYPE_INTEGER : SCIP_VARTYPE_CONTINUOUS, upper, &v);
      CALL(SCIPtransformProb(s));
      CALL(SCIPnuclearArm(s, v, integral ? 1.25 : 1.2, SCIPfeastol(s)));
      CALL(SCIPpresolve(s));
      CALL(SCIPgetTransformedVar(s, v, &tr));
      CHECK(SCIPvarGetUbGlobal(tr) == upper);
      checkNoAdoption(s);
      CALL(SCIPreleaseVar(s, &v));
      CALL(SCIPfree(&s));
   }
   {
      SCIP_VAR *v = nullptr, *tr = nullptr;
      const double lb = -1., ub = 5e-10, cap = 0.;
      SCIP *s = carrierModel(SCIP_VARTYPE_CONTINUOUS, ub, &v, lb);
      // Crossing zero counts as an improvement, but tightening also tests equality.
      CHECK(SCIPisUbBetter(s, cap, lb, ub) && SCIPisEQ(s, ub, cap));
      CALL(SCIPtransformProb(s));
      CALL(SCIPnuclearArm(s, v, cap, SCIPfeastol(s)));
      CALL(SCIPpresolve(s));
      CALL(SCIPgetTransformedVar(s, v, &tr));
      CHECK(SCIPvarGetUbGlobal(tr) == ub);
      checkNoAdoption(s);
      CALL(SCIPreleaseVar(s, &v));
      CALL(SCIPfree(&s));
   }
   {
      SCIP *s = nullptr;
      CALL(SCIPcreate(&s));
      CALL(SCIPincludeDefaultPlugins(s));
      CALL(SCIPsetBoolParam(s, "reoptimization/enable", TRUE));
      CALL(SCIPsetRealParam(s, "limits/memory", 4096));
      CALL(SCIPreadProb(s, (std::string(argv[1]) + "/f2.cip").c_str(), nullptr));
      CALL(SCIPpresolve(s));
      SCIP_VAR *tr = SCIPfindVar(s, "lambda");
      CHECK(tr && SCIPvarGetUbGlobal(tr) > 1.3);
      checkNoAdoption(s);
      CALL(SCIPfree(&s));
   }
   // Neither unchecked storage route can introduce a point outside the original rows.
   for (bool original : {false, true})
   {
      SCIP *s = load(std::string(argv[1]) + "/f2.cip");
      CALL(SCIPsetLongintParam(s, "limits/nodes", 1));
      SCIP_HEUR *heur = nullptr;
      CALL(SCIPincludeHeurBasic(s, &heur, "offer-carrier", "test solution after the cap", 'o', 1000000, 1, 0, -1,
                                SCIP_HEURTIMING_BEFORENODE, FALSE, offerCarrier, nullptr));
      offered = 1e6;
      offerOriginal = original;
      offerStored = true;
      CALL(SCIPsolve(s));
      CHECK(offered == 0 && !offerStored);
      CHECK(SCIPgetNAdoptionChecks(s) == 1);
      CALL(SCIPfree(&s));
   }
   for (bool duringPresolve : {false, true})
   {
      // Inject an understated cap. The point passes source adoption and lies
      // within the transformed bound's tolerance, but must fail the exact audit.
      SCIP_VAR *v = nullptr;
      SCIP *s = carrierModel(SCIP_VARTYPE_CONTINUOUS, 10., &v);
      if (duringPresolve)
      {
         SCIP_PRESOL *presol = nullptr;
         CALL(SCIPincludePresolBasic(s, &presol, "offer-carrier", "test solution after the cap", 9000000, -1,
                                     SCIP_PRESOLTIMING_FAST, offerCarrierDuringPresolve, nullptr));
      }
      else
      {
         SCIP_HEUR *heur = nullptr;
         CALL(SCIPincludeHeurBasic(s, &heur, "offer-carrier", "test solution after the cap", 'o', 1000000, 1, 0, -1,
                                   SCIP_HEURTIMING_BEFORENODE, FALSE, offerCarrier, nullptr));
      }
      CALL(SCIPtransformProb(s));
      CALL(SCIPnuclearArm(s, v, 1., SCIPfeastol(s)));
      offered = 1. + 0.5 * SCIPfeastol(s);
      offerOriginal = false;
      CHECK(SCIPsolve(s) == SCIP_INVALIDDATA);
      CHECK(SCIPgetStatus(s) == SCIP_STATUS_UNKNOWN);
      CHECK(offered == 0);
      CALL(SCIPreleaseVar(s, &v));
      CALL(SCIPfree(&s));
   }
   for (const char *file : {"alias-flux", "alias-fuel", "alias-shared", "alias-average", "fresh-only", "fresh-mixed", "edge-eigen", "edge-copy", "edge-copy-refuse"})
   {
      SCIP *s = load(std::string(argv[1]) + "/" + file + ".cip");
      SCIP_SOL *sol = nullptr;
      CALL(SCIPcreateOrigSol(s, &sol, nullptr));
      std::ifstream input(std::string(argv[1]) + "/" + file + ".values");
      CHECK(input.good());
      std::string name; double value;
      while (input >> name >> value)
      {
         SCIP_VAR *v = SCIPfindVar(s, name.c_str());
         CHECK(v);
         CALL(SCIPsetSolVal(s, sol, v, value));
      }
      SCIP_Bool feasible = FALSE;
      CALL(SCIPcheckSolOrig(s, sol, &feasible, TRUE, TRUE));
      CHECK(feasible);
      SCIP_VAR *target = nullptr; double cap = 0;
      std::string logfile = std::string(argv[1]) + "/copy-certificate.log";
      if (std::string(file) == "edge-copy")
      {
         CALL(SCIPsetIntParam(s, "display/verblevel", 5));
         SCIPsetMessagehdlrLogfile(s, logfile.c_str());
      }
      CALL(SCIPnuclearRecognize(s, &target, &cap));
      if (std::string(file) == "edge-copy")
      {
         SCIPsetMessagehdlrLogfile(s, nullptr);
         std::ifstream log(logfile);
         std::string line; double fuel = 0;
         while (std::getline(log, line))
         {
            size_t pos = line.find(" fuel=");
            if (pos != std::string::npos) fuel = std::stod(line.substr(pos + 6));
         }
         CHECK(fuel >= SCIPgetSolVal(s, sol, SCIPfindVar(s, "k00")));
         CHECK(fuel >= SCIPgetSolVal(s, sol, SCIPfindVar(s, "k10")));
      }
      bool expected = std::string(file) == "edge-eigen" || std::string(file) == "edge-copy";
      CHECK(bool(target) == expected);
      if (target) CHECK(cap >= SCIPgetSolVal(s, sol, target));
      CALL(SCIPfreeSol(s, &sol));
      CALL(SCIPfree(&s));
   }
   std::puts("nuclear native regressions passed");
   return 0;
}
