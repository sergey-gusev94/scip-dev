/* Link against the same SCIP objects and options as the benchmark binary. */
#include "scip/presol_pedigreedeep.cpp"
#include "scip/scipdefplugins.h"
#undef NDEBUG
#include <cassert>
#include <iostream>
using namespace pedigreedeep;
#define CALL(x) assert((x) == SCIP_OKAY)
static SCIP_DECL_PRESOLEXITPRE(unprovedCleanup) { return SCIP_OKAY; }
static SCIP_DECL_PRESOLEXEC(inertPresolver) {
  *result = SCIP_DIDNOTRUN;
  return SCIP_OKAY;
}
int main() {
  SCIP *scip = nullptr;
  CALL(SCIPcreate(&scip));
  CALL(SCIPincludeDefaultPlugins(scip));
  CALL(SCIPincludePresolPedigreelift(scip));
  CALL(SCIPincludePresolPedigreedeep(scip));
  SCIP_Bool enabled = TRUE;
  int frequency = 0;
  CALL(SCIPgetBoolParam(scip, "presolving/pedigreedeep/enabled", &enabled));
  CALL(SCIPgetIntParam(scip, "separating/pedigreedeep/freq", &frequency));
  assert(!enabled && frequency == -1);
  Budget inventory(10);
  checkLifecycle(scip, inventory);
  SCIP_PRESOL *extra = nullptr;
  CALL(SCIPincludePresolBasic(scip, &extra, "deep_test_cleanup", "test", -2,
                              0, SCIP_PRESOLTIMING_FAST, inertPresolver, nullptr));
  checkLifecycle(scip, inventory); // No later callback: admitted without a name entry.
  CALL(SCIPsetPresolExitpre(scip, extra, unprovedCleanup));
  bool lifecycleRefused = false;
  try { checkLifecycle(scip, inventory); }
  catch (const Refuse &) { lifecycleRefused = true; }
  assert(lifecycleRefused);
  CALL(SCIPcreateProbBasic(scip, "envelope"));
  std::vector<SCIP_VAR *> x(3);
  SCIP_VAR *w[2];
  for (int i = 0; i < 3; ++i) {
    CALL(SCIPcreateVarBasic(scip, &x[i], ("x" + std::to_string(i)).c_str(), 0,
                            1, 0, SCIP_VARTYPE_BINARY));
    CALL(SCIPaddVar(scip, x[i]));
  }
  for (int i = 0; i < 2; ++i) {
    CALL(SCIPcreateVarBasic(scip, &w[i], ("w" + std::to_string(i)).c_str(), 0,
                            1, 0, SCIP_VARTYPE_CONTINUOUS));
    CALL(SCIPaddVar(scip, w[i]));
    SCIP_Bool infeasible = FALSE;
    CALL(SCIPchgVarImplType(scip, w[i], SCIP_IMPLINTTYPE_WEAK, &infeasible));
    assert(!infeasible);
    SCIP_CONS *c = nullptr;
    SCIP_VAR *operands[] = {x[i], x[2]};
    CALL(SCIPcreateConsBasicAnd(scip, &c, ("and" + std::to_string(i)).c_str(),
                                w[i], 2, operands));
    CALL(SCIPaddCons(scip, c));
    CALL(SCIPreleaseCons(scip, &c));
  }
  double theta = 1 - 5e-6;
  SCIP_CONS *quota = nullptr;
  SCIP_VAR *columns[] = {x[0], x[1], x[2], w[0], w[1]};
  double coefficients[] = {.125, .125, .125, .125, .125};
  CALL(SCIPcreateConsBasicLinear(scip, &quota, "quota", 5, columns,
                                 coefficients, -SCIPinfinity(scip),
                                 theta * .125));
  CALL(SCIPaddCons(scip, quota));
  SCIP_VAR *wideInteger = nullptr;
  CALL(SCIPcreateVarBasic(scip, &wideInteger, "wide_integer", -1, 2, 0,
                          SCIP_VARTYPE_INTEGER));
  CALL(SCIPaddVar(scip, wideInteger));
  SCIP_CONS *cover = nullptr;
  CALL(SCIPcreateConsBasicSetcover(scip, &cover, "cover", 3, x.data()));
  CALL(SCIPaddCons(scip, cover));
  bool missing = false;
  try { leaf(nullptr); } catch (const Refuse &) { missing = true; }
  assert(missing);
  missing = false;
  try { leaf(x[0]); } catch (const Refuse &) { missing = true; }
  assert(missing); // Original variable has no transformed incidence yet.
  // Existing source names cannot be reused by the new continuous columns.
  int serial = 0;
  std::string name = uniqueName(scip, true, serial);
  SCIP_VAR *collision = nullptr;
  CALL(SCIPcreateVarBasic(scip, &collision, name.c_str(), 0, 1, 0,
                          SCIP_VARTYPE_CONTINUOUS));
  CALL(SCIPaddVar(scip, collision));
  serial = 0;
  assert(uniqueName(scip, true, serial) != name);
  CALL(SCIPreleaseVar(scip, &collision));
  CALL(SCIPtransformProb(scip));
  SCIP_VAR *twide = nullptr;
  CALL(SCIPgetTransformedVar(scip, wideInteger, &twide));
  bool wideRefused = false;
  try { leaf(twide); } catch (const Refuse &) { wideRefused = true; }
  assert(wideRefused);
  std::vector<SCIP_VAR *> tx(3);
  for (int i = 0; i < 3; ++i)
    CALL(SCIPgetTransformedVar(scip, x[i], &tx[i]));
  SCIP_VAR *negated = nullptr;
  CALL(SCIPgetNegatedVar(scip, tx[0], &negated));
  auto aliases = tx;
  aliases.push_back(negated);
  Axes identities(aliases);
  auto alias = identities.get(negated);
  assert(alias.index == 0 && alias.sign == -1 && alias.constant == 1);
  SCIP_SOL *sol = nullptr;
  CALL(SCIPcreateSol(scip, &sol, nullptr));
  CALL(SCIPsetSolVal(scip, sol, tx[0], 1 - .5e-6));
  SCIP_Bool feasible = FALSE;
  CALL(SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
  assert(feasible);
  Source source;
  source.n = 3;
  source.a = {1, 0, .5, 0, 1, .5, .5, .5, 1};
  source.selected = {true, true, true};
  source.side = rational(theta);
  Q e = rational(SCIPfeastol(scip)) + Q(128, Int(1) << 52);
  assert(nativeRadius(scip) == e);
  double lpFactor;
  CALL(SCIPgetRealParam(scip, "numerics/lpfeastolfactor", &lpFactor));
  CALL(SCIPsetRealParam(scip, "numerics/lpfeastolfactor", .25));
  assert(nativeRadius(scip) == e);
  CALL(SCIPsetRealParam(scip, "numerics/lpfeastolfactor", lpFactor));
  Budget budget(10);
  auto certificate = nativeCertificate(scip, source, tx, "quota", e, budget);
  auto missingSource = source;
  missingSource.selected.pop_back();
  missing = false;
  try { nativeCertificate(scip, missingSource, tx, "quota", e, budget); }
  catch (const Refuse &) { missing = true; }
  assert(missing);
  SCIP_VAR *tw = nullptr;
  CALL(SCIPgetTransformedVar(scip, w[0], &tw));
  assert(SCIPvarIsBinary(tw) && SCIPvarGetType(tw) == SCIP_VARTYPE_CONTINUOUS);
  bool weakSelector = false;
  try { leaf(tw); } catch (const Refuse &) { weakSelector = true; }
  assert(weakSelector);
  assert(certificate.ands == 2);
  assert(certificate.gamma >= rational(5e-6));
  assert(Q(1) > source.side + e);
  assert(Q(1) <= source.side + certificate.gamma);
  // All stored coefficients need no LP cleanup; zero must remain exact zero.
  SCIP_CONS *tquota = nullptr;
  CALL(SCIPgetTransformedCons(scip, quota, &tquota));
  auto row = readRow(scip, tquota);
  Q slack = nativeSlack(scip, row, false, e, budget);
  assert(slack >= e && slack < Q(2, 1000000));
  SCIP_CONS *tcover = nullptr;
  CALL(SCIPgetTransformedCons(scip, cover, &tcover));
  CALL(SCIPsetSolVal(scip, sol, tx[0], 1));
  CALL(SCIPsetSolVal(scip, sol, tx[1], -.75e-6));
  CALL(SCIPsetSolVal(scip, sol, tx[2], -.75e-6));
  CALL(SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
  assert(feasible); // Full sum is below 1-feastol; checker stops at x0.
  auto covering = readRow(scip, tcover);
  assert(nativeSlack(scip, covering, true, e, budget) >= 4 * e);
  // An exact Boolean polynomial certificate needs non-greedy mass allocation:
  // r0+r1-r0*r1-r0*r2 is paid by assigning (0,1) to 1 and (0,2) to 0.
  Difference difference(3);
  difference.term(0, -1, 1);
  difference.term(1, -1, 1);
  difference.term(0, 1, -1);
  difference.term(0, 2, -1);
  assert(difference.residual(budget) == 0);
  difference.term(-1, -1, -.25);
  assert(difference.residual(budget) == Q(1, 4));
  DeepData refused;
  refused.source = source;
  refused.variables = tx;
  refused.captured = true;
  refused.seconds = 1.25;
  for (auto v : refused.variables)
    CALL(SCIPcaptureVar(scip, v));
  int variables = SCIPgetNVars(scip), constraints = SCIPgetNConss(scip);
  CALL(clear(scip, refused));
  assert(refused.variables.empty() && refused.source.a.empty() &&
         !refused.captured);
  assert(refused.seconds == 1.25 && SCIPgetNVars(scip) == variables &&
         SCIPgetNConss(scip) == constraints);
  CALL(SCIPfreeSol(scip, &sol));
  CALL(SCIPreleaseCons(scip, &quota));
  CALL(SCIPreleaseCons(scip, &cover));
  CALL(SCIPreleaseVar(scip, &wideInteger));
  for (auto &v : x)
    CALL(SCIPreleaseVar(scip, &v));
  for (auto &v : w)
    CALL(SCIPreleaseVar(scip, &v));
  CALL(SCIPfree(&scip));
  std::cout << "PASS actual gcd-scaled native acceptance, weak ANDs, exact "
               "allocation\n";
}
