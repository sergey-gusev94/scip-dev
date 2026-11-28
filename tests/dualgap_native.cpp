#include "scip/event_dualgap.h"
#include "scip/pub_branch.h"
#include "scip/pub_event.h"
#include "scip/pub_heur.h"
#include "scip/pub_nodesel.h"
#include "scip/pub_presol.h"
#include "scip/pub_prop.h"
#include "scip/pub_sepa.h"
#include "scip/pub_var.h"
#include "scip/scip.h"
#include "scip/struct_event.h"
#include "scip/struct_stat.h"
extern "C" {
#include "scip/scipdefplugins.h"
}
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <tuple>

/* Compare registration with precisely the added handler omitted. All existing
 * plugins, their priorities and their lazy sorts run through production code. */
#define SCIPincludeDefaultPlugins baselinePlugins
#define SCIPincludeEventhdlrDualgap(scip) SCIP_OKAY
/* The benchmark has CONOPT off; its unexported include routine is a no-op. */
#ifndef SCIP_WITH_CONOPT
#define SCIPincludeNlpSolverConopt(scip) SCIP_OKAY
#endif
#include "../src/scip/scipdefplugins.c"
#undef SCIPincludeDefaultPlugins
#undef SCIPincludeEventhdlrDualgap
#ifndef SCIP_WITH_CONOPT
#undef SCIPincludeNlpSolverConopt
#endif

/* Compile the production integration helpers into this test translation unit.
 * Renaming only its exported entry points avoids a second registered plugin. */
#define SCIPincludeEventhdlrDualgap testIncludeEventhdlrDualgap
#define SCIPdualGapRoot testDualGapRoot
#define SCIPdualGapScan testDualGapScan
#define SCIPdualGapFocus testDualGapFocus
#include "../src/scip/event_dualgap.cpp"
#undef SCIPincludeEventhdlrDualgap
#undef SCIPdualGapRoot
#undef SCIPdualGapScan
#undef SCIPdualGapFocus

static void require(bool v, const char *text) {
   if (!v) {
      std::cerr << text << '\n';
      std::exit(1);
   }
}
#define ORDER(get, n, name)                                                                                \
   do {                                                                                                    \
      require(n(a) == n(b), "plugin count changed");                                                       \
      for (int i = 0; i < n(a); ++i)                                                                       \
         require(!std::strcmp(name(get(a)[i]), name(get(b)[i])), "plugin order changed");                  \
   } while (false)
static SCIP_DECL_PRICERREDCOST(noPricing) {
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}
/* Fixtures that store solutions or run the continuation are called from this heuristic, before the root
 * LP and outside any event dispatch: storing a solution inside an event dispatch nests a solution event on
 * the same global event filter, which SCIP does not allow. */
typedef SCIP_RETCODE (*Fixture)(SCIP *scip);
static Fixture rootFixture = nullptr;
static SCIP_DECL_HEUREXEC(runRootFixture) {
   *result = SCIP_DIDNOTRUN;
   return rootFixture(scip);
}
static void includeRootFixture(SCIP *scip, Fixture fixture) {
   rootFixture = fixture;
   SCIP_HEUR *heur = nullptr;
   SCIP_CALL_ABORT(SCIPincludeHeurBasic(scip, &heur, "dualgap-fixture", "test fixture outside event dispatch", 'F',
                                        10000000, 0, 0, 0, SCIP_HEURTIMING_BEFORENODE, FALSE, runRootFixture,
                                        nullptr));
}
static int testMode = 0;
static bool callbackRan = false;
/* Mode 4 runs when the first LP is solved (it reads LP duals and stores nothing); the others run before the
 * root LP. */
static SCIP_RETCODE regressionFixture(SCIP *scip, bool lpsolved) {
   if (callbackRan || (testMode == 4) != lpsolved)
      return SCIP_OKAY;
   auto &state = *data(scip);
   if (!state.engine)
      return SCIP_OKAY;
   callbackRan = true;
   state.root = true;
   state.feastol = SCIPfeastol(scip);
   if (testMode == 8) {
      state.engine->w.exactlimit = 0;
      bool refused = false;
      try {
         state.engine->setup(dyadic(state.feastol), dyadic(state.feastol));
      } catch (const Refuse &) {
         refused = true;
      }
      require(refused, "setup exhaustion fixture did not refuse");
      auto stages = state.engine->stages.size();
      SCIP_CALL(runDeferred(scip, state));
      require(!state.deferred && !state.ready && stages == state.engine->stages.size(),
              "failed setup was retried on partially initialized state");
      return SCIP_OKAY;
   }
   if (testMode == 9) {
      state.setupDeferred = true;
      SCIP_CALL(runDeferred(scip, state));
      require(state.ready && !state.setupDeferred && state.deferred &&
                  state.engine->counters.incumbents == 1,
              "deliberately deferred setup did not initialize and submit");
      return SCIP_OKAY;
   }
   state.engine->setup(dyadic(state.feastol), dyadic(state.feastol));
   state.ready = true;
   state.engine->rootbudget();
   if (testMode == 4) {
      auto cached = state.engine->certificate;
      auto exact = state.engine->w.exact;
      state.engine->w.exactlimit = exact + 100;
      tryLP(scip, state);
      require(state.engine->counters.lpattempts == 1 && state.engine->counters.lpfallback == 1,
              "native LP attempt did not count capped fallback");
      require(state.engine->w.exact <= exact + 100 && state.engine->certificate.phi == cached.phi,
              "capped LP attempt lost cached QP certificate or exceeded charged work");
      state.engine->deferredbudget();
      return SCIP_OKAY;
   }
   state.engine->w.valuelimit = 0;
   state.engine->run();
   require(!state.engine->finished, "test did not interrupt the root call");
   if (testMode == 2) {
      SCIP_CALL(SCIPsetRealParam(scip, "numerics/feastol", state.feastol * 2));
      require(!acceptanceUnchanged(scip, state), "tolerance change was not detected");
      state.engine->hasbound = true;
      state.engine->bound = 0;
      SCIP_CALL(publish(scip, state, true));
      require(state.engine->counters.published == 0 && state.engine->counters.incumbents == 0,
              "changed tolerance permitted publication");
      return SCIP_OKAY;
   }
   if (testMode == 3 || testMode == 6) {
      state.deferred = true;
      state.engine->deferredbudget();
      state.engine->run();
      if (testMode == 3)
         state.engine->hasbound = false;
      else {
         SCIP_SOL *seed = nullptr;
         SCIP_CALL(SCIPcreateSol(scip, &seed, nullptr));
         for (size_t j = 0; j < state.variables.size(); ++j)
            SCIP_CALL(SCIPsetSolVal(scip, seed, state.variables[j], double(state.engine->winner[j])));
         Arithmetic iv{state.engine->w};
         SCIP_CALL(SCIPsetSolVal(scip, seed, state.carrier, iv.enc(state.engine->winnervalue).hi));
         SCIP_Bool stored = FALSE;
         SCIP_CALL(SCIPtrySol(scip, seed, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
         SCIP_CALL(SCIPfreeSol(scip, &seed));
         require(stored, "duplicate-submission fixture did not seed incumbent");
      }
      SCIP_CALL(publish(scip, state, true));
      if (testMode == 3)
         require(state.engine->counters.published == 0, "incumbent-only fixture published a bound");
      if (testMode == 3)
         SCIPinfoMessage(scip, nullptr, "[dualgap-test] incumbent-only\n");
   } else {
      SCIP_CALL(runDeferred(scip, state));
   }
   require(state.deferred && state.engine->finished, "deferred call did not complete");
   require(state.engine->counters.incumbents == (testMode == 6 ? 0 : 1),
           "deferred call stored the wrong number of incumbents");
   if (testMode == 1 || testMode == 3 || testMode == 5 || testMode == 6 || testMode == 7) {
      require(state.engine->counters.fixings == 0 && state.fixingSkipped > 0,
              "weak dual reductions off permitted fixing");
   } else {
      require(state.engine->counters.fixings == 1, "deferred call did not apply fixing");
   }
   if (testMode == 5)
      require(state.engine->counters.ties, "tied optima did not block native fixing");
   if (testMode == 6)
      require(state.fixingRefusal == "submission not stored", "duplicate storage permitted fixing");
   if (testMode == 7)
      require(state.fixingRefusal == "incumbent above cutoff",
              "incumbent above shrunk cutoff permitted fixing");
   // A presolve/dual fixing to another tied value must refuse before setSolVal.
   auto winner = state.engine->winner;
   ++state.engine->winner[0];
   SCIP_VAR *var = nullptr;
   SCIP_CALL(SCIPgetTransformedVar(scip, state.variables[0], &var));
   if (SCIPvarGetStatus(var) == SCIP_VARSTATUS_FIXED)
      require(!mapping(scip, state), "different fixed value accepted by mapping");
   state.engine->winner = winner;
   return SCIP_OKAY;
}
static SCIP_RETCODE regressionBeforeLP(SCIP *scip) { return regressionFixture(scip, false); }
static SCIP_DECL_EVENTEXEC(regressionEvent) { return regressionFixture(scip, true); }
static SCIP_DECL_EVENTINIT(regressionInit) {
   SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_LPSOLVED, eventhdlr, nullptr, nullptr));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(regressionExit) {
   SCIP_CALL(SCIPdropEvent(scip, SCIP_EVENTTYPE_LPSOLVED, eventhdlr, nullptr, -1));
   return SCIP_OKAY;
}

struct RetainedDualgapCheck {
   bool ran = false;
   int filter = -1;
};
static SCIP_DECL_EVENTEXEC(retainedDualgapEvent) {
   auto &probe = *reinterpret_cast<RetainedDualgapCheck *>(SCIPeventhdlrGetData(eventhdlr));
   if (probe.ran || SCIPgetDepth(scip) != 0)
      return SCIP_OKAY;
   probe.ran = true;
   auto &state = *data(scip);
   require(state.caught && bool(state.engine), "dualgap subscription was not retained");
   state.feastol = SCIPfeastol(scip);
   state.engine->setup(dyadic(state.feastol), dyadic(state.feastol));
   state.root = state.ready = state.deferred = state.engine->finished = true;
   // Zero is weaker than this fixture's quadratic minimum. Seed only the
   // cached-publication path, independently of deferred search scheduling.
   state.external = 0;
   state.scale = SCIPgetTransObjscale(scip);
   state.offset = SCIPgetTransObjoffset(scip);
   require(state.external > SCIPgetLocalDualbound(scip), "cached bound is not publishable");
   auto counters = [&]() {
      const auto &c = state.engine->counters;
      return std::make_tuple(c.completed, c.published, c.incumbents, c.fixingattempts, c.fixings,
         c.ambiguous, c.lpattempts, c.lpcertified, c.lpfallback, c.lpselected, c.discoverynode,
         c.submissionnode, c.fixingnode, c.applicable, c.ties);
   };
   auto work = [&]() {
      const auto &w = state.engine->w;
      return std::make_tuple(w.exact, w.floating, w.values, w.visits, state.seconds);
   };
   auto domains = [&]() {
      std::vector<std::pair<double, double>> bounds;
      for (int j = 0; j < SCIPgetNVars(scip); ++j)
         bounds.emplace_back(SCIPvarGetLbGlobal(SCIPgetVars(scip)[j]), SCIPvarGetUbGlobal(SCIPgetVars(scip)[j]));
      return bounds;
   };
   auto solutions = [&]() {
      return std::make_tuple(SCIPgetNSols(scip), SCIPgetBestSol(scip), SCIPgetPrimalbound(scip));
   };
   const auto beforeCounters = counters();
   const auto beforeWork = work();
   const auto beforeDomains = domains();
   const auto beforeSolutions = solutions();
   const auto beforeBound = std::make_pair(SCIPgetLocalDualbound(scip), SCIPgetLocalLowerbound(scip));
   SCIP_EVENTHDLR *owner = SCIPfindEventhdlr(scip, "dualgap");
   // Dispatch through the registered owner. Linking main's event object must
   // exercise its callback, rather than the private copy included above.
   SCIP_CALL(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", FALSE));
   SCIP_CALL(owner->eventexec(scip, owner, event, nullptr));
   require(counters() == beforeCounters, "disabled retained dualgap callback changed counters");
   require(work() == beforeWork, "disabled retained dualgap callback did work");
   require(std::make_pair(SCIPgetLocalDualbound(scip), SCIPgetLocalLowerbound(scip)) == beforeBound,
           "disabled retained dualgap callback published a bound");
   require(domains() == beforeDomains && solutions() == beforeSolutions,
           "disabled retained dualgap callback changed domains or solutions");
   SCIP_CALL(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", TRUE));
   const auto publications = state.engine->counters.published;
   const auto floating = state.engine->w.floating;
   SCIP_CALL(owner->eventexec(scip, owner, event, nullptr));
   require(state.engine->counters.published == publications + 1 && SCIPgetLocalDualbound(scip) == 0,
           "enabled retained dualgap control did not publish");
   require(state.engine->w.floating > floating, "enabled retained dualgap control did no work");
   require(domains() == beforeDomains && solutions() == beforeSolutions,
           "cached-publication control changed domains or solutions");
   SCIP_CALL(SCIPinterruptSolve(scip));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT(catchRetainedDualgap) {
   auto &probe = *reinterpret_cast<RetainedDualgapCheck *>(SCIPeventhdlrGetData(eventhdlr));
   SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, &probe.filter));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(dropRetainedDualgap) {
   auto &probe = *reinterpret_cast<RetainedDualgapCheck *>(SCIPeventhdlrGetData(eventhdlr));
   SCIP_CALL(SCIPdropEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, probe.filter));
   return SCIP_OKAY;
}
static void retainedSubscriptionRegression() {
   SCIP *scip = nullptr;
   SCIP_CALL_ABORT(SCIPcreate(&scip));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/completion", FALSE)); // paid route
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
   SCIP_CALL_ABORT(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL_ABORT(SCIPsetLongintParam(scip, "limits/nodes", 1));
   SCIP_CALL_ABORT(SCIPsetRealParam(scip, "limits/time", 5));
   RetainedDualgapCheck probe;
   SCIP_EVENTHDLR *observer = nullptr;
   SCIP_CALL_ABORT(SCIPincludeEventhdlrBasic(scip, &observer, "retained-dualgap-check",
      "test retained cached publication", retainedDualgapEvent,
      reinterpret_cast<SCIP_EVENTHDLRDATA *>(&probe)));
   SCIP_CALL_ABORT(SCIPsetEventhdlrInit(scip, observer, catchRetainedDualgap));
   SCIP_CALL_ABORT(SCIPsetEventhdlrExit(scip, observer, dropRetainedDualgap));
   SCIP_CALL_ABORT(SCIPreadProb(scip, DUALGAP_DATA_DIR "/deferred.cip", nullptr));
   SCIP_CALL_ABORT(SCIPtransformProb(scip));
   require(data(scip)->caught && bool(data(scip)->engine), "dualgap source did not subscribe");
   SCIP_CALL_ABORT(SCIPsolve(scip));
   require(probe.ran, "retained dualgap regression never reached a root event");
   SCIP_CALL_ABORT(SCIPfree(&scip));
   std::cout << "retained dualgap subscription: disabled is inert; enabled control publishes\n";
}
/* A paid bound must respect every stored solution, and a later stored
 * solution below an installed bound is a contract failure. Mode 0 stores an
 * unchecked solution below the certificate before publication; mode 1 offers
 * an originally accepted point below a simulated unsupported bound. */
static int guardMode = 0;
static double guardOffset = -1; // constant of the replaced presolved epigraph
static bool guardRan = false;
static SCIP_RETCODE guardFixture(SCIP *scip) {
   if (guardRan || SCIPgetDepth(scip) != 0)
      return SCIP_OKAY;
   auto &state = *data(scip);
   if (!state.engine)
      return SCIP_OKAY;
   guardRan = true;
   state.root = true;
   state.feastol = SCIPfeastol(scip);
   state.engine->setup(dyadic(state.feastol), dyadic(state.feastol));
   state.ready = true;
   state.engine->deferredbudget();
   state.engine->run();
   require(state.engine->finished && state.engine->hasbound && (guardMode >= 3 || state.engine->bound > Q(1) / 10),
           "guard fixture did not complete above the planted solution");
   if (guardMode >= 2 && SCIPgetNSols(scip) > 0)
      require(false, "presolved fixture stored a solution before publication");
   if (guardMode == 4 || guardMode == 6) {
      state.adopting = true;
      return SCIP_OKAY;
   }
   if (guardMode == 5) {
      // With a stop requested, the carrier search reports a timeout instead of
      // a threshold, so enforcement keeps the node and ends with an error.
      state.adopting = true;
      SCIP_CALL(SCIPinterruptSolve(scip));
      SCIP_SOL *probe = nullptr;
      SCIP_CALL(SCIPcreateSol(scip, &probe, nullptr));
      SCIP_CALL(SCIPsetSolVal(scip, probe, state.variables[0], 2));
      SCIP_CALL(SCIPsetSolVal(scip, probe, state.carrier, 7.5));
      SCIP_VAR *carrier = nullptr;
      SCIP_CALL(SCIPgetTransformedVar(scip, state.carrier, &carrier));
      bool timeout = false;
      double z = smallestAcceptedCarrier(scip, state, probe, carrier, 7.5, 1000, timeout);
      require(timeout && !std::isfinite(z), "the carrier search ignored the solve deadline");
      SCIP_CALL(SCIPfreeSol(scip, &probe));
      return SCIP_OKAY;
   }
   if (guardMode == 3) {
      // Put the certificate in use without a bound or an incumbent, as when a
      // later installation is refused, then let the search continue: it must
      // still find the original optimum x = 2 with value 8.
      state.adopting = true;
      {
         // Replace the presolved epigraph by (x+1)^2 - 1 - z <= 1/2.
         SCIP_CONS *epigraph = nullptr;
         SCIP_CALL(SCIPgetTransformedCons(scip, SCIPfindOrigCons(scip, "epigraph"), &epigraph));
         require(epigraph != nullptr, "presolved epigraph missing");
         SCIP_CALL(SCIPdelCons(scip, epigraph));
         SCIP_VAR *x = nullptr, *z = nullptr;
         SCIP_CALL(SCIPgetTransformedVar(scip, SCIPfindVar(scip, "x"), &x));
         SCIP_CALL(SCIPgetTransformedVar(scip, SCIPfindVar(scip, "z"), &z));
         SCIP_EXPR *vx = nullptr, *vz = nullptr, *shift = nullptr, *square = nullptr, *row = nullptr;
         SCIP_CALL(SCIPcreateExprVar(scip, &vx, x, nullptr, nullptr));
         SCIP_CALL(SCIPcreateExprVar(scip, &vz, z, nullptr, nullptr));
         SCIP_Real one = 1;
         SCIP_CALL(SCIPcreateExprSum(scip, &shift, 1, &vx, &one, 1, nullptr, nullptr));
         SCIP_CALL(SCIPcreateExprPow(scip, &square, shift, 2, nullptr, nullptr));
         SCIP_EXPR *children[] = {square, vz};
         SCIP_Real coefficients[] = {1, -1};
         SCIP_CALL(SCIPcreateExprSum(scip, &row, 2, children, coefficients, guardOffset, nullptr, nullptr));
         SCIP_CONS *relaxed = nullptr;
         SCIP_CALL(SCIPcreateConsBasicNonlinear(scip, &relaxed, "relaxed", row, -SCIPinfinity(scip), 0.5));
         SCIP_CALL(SCIPaddCons(scip, relaxed));
         SCIP_CALL(SCIPreleaseCons(scip, &relaxed));
         for (auto e : {&row, &square, &shift, &vx, &vz})
            SCIP_CALL(SCIPreleaseExpr(scip, e));
      }
      return SCIP_OKAY;
   }
   SCIP_SOL *sol = nullptr;
   SCIP_CALL(SCIPcreateSol(scip, &sol, nullptr));
   for (size_t j = 0; j < state.variables.size(); ++j)
      SCIP_CALL(SCIPsetSolVal(scip, sol, state.variables[j], 2));
   SCIP_CALL(SCIPsetSolVal(scip, sol, state.carrier, guardMode == 2 ? 0.28125 : 0.1));
   SCIP_Bool stored = FALSE;
   if (guardMode == 2) {
      SCIP_CALL(publish(scip, state, true));
      require(state.engine->counters.published == 1 && state.adopting && state.external > 0.28125,
              "presolved fixture did not publish its original-row bound");
      // The point passes every presolved check, so only the adoption check can refuse it.
      SCIP_Bool feasible = FALSE;
      SCIP_CALL(SCIPcheckSol(scip, sol, FALSE, FALSE, TRUE, TRUE, TRUE, &feasible));
      require(feasible, "fixture point fails the presolved checks");
      auto refused = state.adoptionRefused;
      SCIP_CALL(SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
      require(state.adoptionRefused == refused + 1, "the adoption check did not refuse the fixture point");
      require(!stored, "a point accepted only by the presolved checks was stored below the bound");
   } else if (guardMode == 0) {
      SCIP_CALL(SCIPaddSolFree(scip, &sol, &stored));
      require(stored, "unchecked solution was not stored");
      SCIP_CALL(publish(scip, state, true));
      require(state.engine->counters.published == 0 && !std::isfinite(state.external) &&
                  state.publicationRefusal == "stored solution not originally accepted",
              "a bound above a stored solution was published");
      require(state.engine->counters.incumbents == 1 && state.engine->counters.fixings == 0 &&
                  state.fixingRefusal == "objective or stored-solution premise",
              "a fixing ignored a stored solution below the certificate");
   } else {
      SCIP_CALL(publish(scip, state, true));
      require(state.engine->counters.published == 1 && std::isfinite(state.external) && state.adopting,
              "audit fixture did not publish");
      SCIP_CALL(SCIPfreeSol(scip, &sol));
      // Simulate an installed bound that the allowances do not support: an
      // originally accepted point below it must be kept, reported and stop
      // the solve.
      state.installedOriginal = Q(100);
      state.installedInternal = 100;
      SCIP_CALL(SCIPcreateSol(scip, &sol, nullptr));
      for (size_t j = 0; j < state.variables.size(); ++j)
         SCIP_CALL(SCIPsetSolVal(scip, sol, state.variables[j], 3));
      // f(3,3) = 2.78125 exactly, a feasible point distinct from the winner.
      SCIP_CALL(SCIPsetSolVal(scip, sol, state.carrier, 2.78125));
      SCIP_CALL(SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
      require(stored, "an originally accepted point was not stored");
      require(state.contractFailures == 1 && scip->stat->userinterrupt,
              "an originally accepted point below the installed bound was not reported");
      return SCIP_OKAY;
   }
   SCIP_CALL(SCIPinterruptSolve(scip));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXEC(guardEvent) { return guardFixture(scip); }
static SCIP_DECL_EVENTINIT(guardInit) {
   SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, nullptr));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(guardExit) {
   SCIP_CALL(SCIPdropEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, -1));
   return SCIP_OKAY;
}
/* Modes 0 to 2 store or publish, so they run from the root heuristic. Modes 3 to 6 store nothing; they only
 * put the certificate in use or probe the carrier search, and keep their timing at the root node focus. */
static void includeGuard(SCIP *scip) {
   if (guardMode <= 2) {
      includeRootFixture(scip, guardFixture);
      return;
   }
   SCIP_EVENTHDLR *handler = nullptr;
   SCIP_CALL_ABORT(
       SCIPincludeEventhdlrBasic(scip, &handler, "dualgap-guard", "guard regression", guardEvent, nullptr));
   SCIP_CALL_ABORT(SCIPsetEventhdlrInit(scip, handler, guardInit));
   SCIP_CALL_ABORT(SCIPsetEventhdlrExit(scip, handler, guardExit));
}
/* Requests a stop inside the first original check of a fixed-node carrier
 * search (refused > branched only there) and accepts; the original demand row
 * then rejects that probe, which is the search's last. */
static SCIP_DECL_CONSCHECK(stopperCheck) {
   *result = SCIP_FEASIBLE;
   auto *state = data(scip);
   if (SCIPgetStage(scip) == SCIP_STAGE_SOLVING && state && state->enforcementRefused > state->enforcementBranched &&
       !SCIPisStopped(scip))
      SCIP_CALL(SCIPinterruptSolve(scip));
   return SCIP_OKAY;
}
static SCIP_DECL_CONSENFOLP(stopperEnfo) {
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}
static SCIP_DECL_CONSENFOPS(stopperEnfops) {
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}
static SCIP_DECL_CONSLOCK(stopperLock) { return SCIP_OKAY; }
static void publicationGuardRegressions() {
   for (guardMode = 0; guardMode < 2; ++guardMode) {
      guardRan = false;
      SCIP *scip = nullptr;
      SCIP_CALL_ABORT(SCIPcreate(&scip));
      SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", TRUE));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/completion", FALSE)); // paid route
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
      SCIP_CALL_ABORT(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetLongintParam(scip, "limits/nodes", 5));
      SCIP_CALL_ABORT(SCIPsetRealParam(scip, "limits/time", 5));
      includeGuard(scip);
      // Mode 1 offers a point away from the winner, so no fixing may exclude it.
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "misc/allowweakdualreds", guardMode != 1));
      SCIP_CALL_ABORT(SCIPreadProb(scip, DUALGAP_DATA_DIR "/deferred.cip", nullptr));
      SCIP_RETCODE solved = SCIPsolve(scip);
      require(guardRan, "guard regression event did not run");
      // A contract failure must not end in a conclusive status.
      require(guardMode == 1 ? solved == SCIP_INVALIDDATA : solved == SCIP_OKAY,
              guardMode == 1 ? "a contract failure ended in a conclusive status" : "guard regression solve failed");
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
   std::cout << "incumbent guard: refuses below a stored solution; audits later solutions\n";
   // The presolved model accepts x+y<5 after its demand row is relaxed. Once
   // a bound derived from the original row is in use, the point (2,2), which
   // passes the presolved checks and lies below the bound, must not be stored.
   guardMode = 2;
   guardRan = false;
   SCIP *scip = nullptr;
   SCIP_CALL_ABORT(SCIPcreate(&scip));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/completion", FALSE)); // paid route
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
   SCIP_CALL_ABORT(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL_ABORT(SCIPsetLongintParam(scip, "limits/nodes", 5));
   SCIP_CALL_ABORT(SCIPsetRealParam(scip, "limits/time", 5));
   includeGuard(scip);
   // Without a fixing, the point is excluded by nothing but the adoption check.
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "misc/allowweakdualreds", FALSE));
   SCIP_CALL_ABORT(SCIPreadProb(scip, DUALGAP_DATA_DIR "/presolved.cip", nullptr));
   SCIP_CALL_ABORT(SCIPpresolve(scip));
   SCIP_CONS *demand = nullptr;
   SCIP_CALL_ABORT(SCIPgetTransformedCons(scip, SCIPfindOrigCons(scip, "demand"), &demand));
   require(demand != nullptr, "presolved demand row missing");
   SCIP_CALL_ABORT(SCIPchgLhsLinear(scip, demand, 0));
   SCIP_CALL_ABORT(SCIPsolve(scip));
   require(guardRan, "presolved regression event did not run");
   SCIP_CALL_ABORT(SCIPfree(&scip));
   // Positive and negative objectives: the carrier search must handle both signs.
   for (const char *file : {DUALGAP_DATA_DIR "/closing.cip", DUALGAP_DATA_DIR "/closing-negative.cip"}) {
   const bool negative = std::strstr(file, "negative") != nullptr;
   guardOffset = negative ? -101 : -1;
   const double optimum = negative ? -92 : 8;
   // A node whose LP solution passes the presolved checks but not the original
   // ones must not be closed as solved. With the integer column fixed, SCIP's
   // own fallback cannot branch, so the node would lose its originally
   // accepted points with a larger carrier. Here the presolved epigraph accepts
   // z = f(x) - 1/2, the original only z >= f(x) within tolerance.
   guardMode = 3;
   guardRan = false;
   SCIP_CALL_ABORT(SCIPcreate(&scip));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/completion", FALSE)); // paid route
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
   SCIP_CALL_ABORT(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "misc/allowweakdualreds", FALSE));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "misc/allowstrongdualreds", FALSE));
   SCIP_CALL_ABORT(SCIPsetRealParam(scip, "limits/time", 30));
   includeGuard(scip);
   SCIP_CALL_ABORT(SCIPreadProb(scip, file, nullptr));
   SCIP_CALL_ABORT(SCIPpresolve(scip));
   SCIP_CALL_ABORT(SCIPsolve(scip));
   require(guardRan, "closing regression event did not run");
   require(SCIPgetStatus(scip) == SCIP_STATUS_OPTIMAL && SCIPgetNSols(scip) > 0 &&
               SCIPgetPrimalbound(scip) >= optimum - 2e-6 && SCIPgetPrimalbound(scip) <= optimum + 1e-9 &&
               data(scip)->enforcementStored > 0,
           "a node closed on a refused solution lost the original optimum");
   SCIP_CALL_ABORT(SCIPfree(&scip));
   }
   // A deadline during the carrier search is reported as a timeout.
   guardMode = 5;
   guardRan = false;
   guardOffset = -1;
   SCIP_CALL_ABORT(SCIPcreate(&scip));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/completion", FALSE)); // paid route
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
   SCIP_CALL_ABORT(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "misc/allowweakdualreds", FALSE));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "misc/allowstrongdualreds", FALSE));
   includeGuard(scip);
   SCIP_CALL_ABORT(SCIPreadProb(scip, DUALGAP_DATA_DIR "/closing.cip", nullptr));
   SCIP_CALL_ABORT(SCIPpresolve(scip));
   SCIP_CALL_ABORT(SCIPsolve(scip));
   require(guardRan, "deadline regression event did not run");
   SCIP_CALL_ABORT(SCIPfree(&scip));
   // The same with the presolved demand row relaxed instead: fixed tuples
   // x = 0 and x = 1 pass the presolved rows but fail the original demand row
   // for every carrier, so their nodes hold no accepted point and are cut off.
   for (int mode : {4, 6}) {
      guardMode = mode;
      guardRan = false;
      SCIP_CALL_ABORT(SCIPcreate(&scip));
      SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
      if (mode == 6) {
         // Checked first, ahead of the original rows.
         SCIP_CONSHDLR *stopper = nullptr;
         SCIP_CALL_ABORT(SCIPincludeConshdlrBasic(scip, &stopper, "deadline-stopper", "stop inside a carrier probe", 0,
                                                  9999999, -1, FALSE, stopperEnfo, stopperEnfops, stopperCheck,
                                                  stopperLock, nullptr));
      }
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", TRUE));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/completion", FALSE)); // paid route
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
      SCIP_CALL_ABORT(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "misc/allowweakdualreds", FALSE));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "misc/allowstrongdualreds", FALSE));
      SCIP_CALL_ABORT(SCIPsetRealParam(scip, "limits/time", 30));
      includeGuard(scip);
      SCIP_CALL_ABORT(SCIPreadProb(scip, DUALGAP_DATA_DIR "/closing.cip", nullptr));
      SCIP_CALL_ABORT(SCIPpresolve(scip));
      SCIP_CONS *relaxedDemand = nullptr;
      SCIP_CALL_ABORT(SCIPgetTransformedCons(scip, SCIPfindOrigCons(scip, "demand"), &relaxedDemand));
      SCIP_CALL_ABORT(SCIPchgLhsLinear(scip, relaxedDemand, 0));
      if (mode == 6) {
         // A stop requested during the last probe of the search: the node must
         // not be cut off as empty, and the solve ends with an error.
         require(SCIPsolve(scip) == SCIP_INVALIDDATA && guardRan && data(scip)->enforcementEmpty == 0 &&
                     data(scip)->enforcementRefused > data(scip)->enforcementBranched &&
                     SCIPgetStage(scip) == SCIP_STAGE_SOLVING,
                 "a deadline during the last carrier probe closed the node");
      } else {
         SCIP_CALL_ABORT(SCIPsolve(scip));
         require(guardRan && SCIPgetStatus(scip) == SCIP_STATUS_OPTIMAL &&
                     std::abs(SCIPgetPrimalbound(scip) - 8) <= 1e-6 && data(scip)->enforcementEmpty > 0,
                 "fixed tuples failing the original rows were not cut off correctly");
      }
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
   std::cout << "presolved acceptance: only originally accepted points are stored; refused nodes stay open\n";
}
static void integrationRegressions() {
   Work w;
   Side side{{Q(2), Q(-4)}, Q(6), 0, 0};
   require(matchingScale({Q(1), Q(-2)}, Q(3), side, w) == 2, "positive LP-row scale");
   require(matchingScale({Q(1), Q(-2)}, Q(4), side, w) == 0, "mismatched LP-row side");
   require(matchingScale({Q(-1), Q(2)}, Q(-3), side, w) == 0, "reversed LP-row orientation");
   require(matchingScale({Q(1), Q(-3)}, Q(3), side, w) == 0, "mismatched LP-row coefficient");
   Source source;
   source.objective = product(variable(0), variable(0), w);
   source.lower = {-3};
   source.upper = {3};
   source.haslo = {true};
   source.hashi = {true};
   Engine engine(source);
   engine.setup(dyadic(1e-6), dyadic(1e-6));
   auto cached = engine.certificate;
   engine.w.exactlimit = engine.w.exact + 100;
   bool refused = false;
   try {
      acceptLPProposal(engine, std::vector<double>(engine.sides.size(), .375));
   } catch (const Refuse &) {
      refused = true;
   }
   require(refused && engine.certificate.phi == cached.phi && engine.certificate.h[0].lo == cached.h[0].lo,
           "LP certification cap did not retain QP fallback");
   engine.deferredbudget();
   for (Q bound : {Q(1) / 3, Q(-1) / 7, Q(1 << 24) + Q(1) / 3})
      for (Q scale : {Q(1) / 8, Q(1), Q(7)}) {
         Q offset = Q(1 << 20) + Q(1) / 4, transformed = Q(1) / 8;
         engine.bound = bound;
         double value = publicationValue(engine, offset, scale, transformed);
         require(std::isfinite(value), "objective conversion refused ordinary mapping");
         double native = (value - offset.convert_to<double>()) / scale.convert_to<double>() -
                         transformed.convert_to<double>();
         require(dyadic(native) <= (bound - offset) / scale - transformed,
                 "publication conversion rounds above certificate");
      }
   // Presolve can fix a captured coordinate independently of our retained
   // tuple. Verify mapping refuses the mismatch before any native submission.
   {
      SCIP *scip = nullptr;
      SCIP_CALL_ABORT(SCIPcreate(&scip));
      SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", TRUE));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/completion", FALSE)); // paid route
      SCIP_CALL_ABORT(SCIPreadProb(scip, DUALGAP_DATA_DIR "/deferred.cip", nullptr));
      SCIP_VAR *x = SCIPfindVar(scip, "x");
      SCIP_CALL_ABORT(SCIPchgVarLb(scip, x, 2));
      SCIP_CALL_ABORT(SCIPchgVarUb(scip, x, 2));
      SCIP_CALL_ABORT(SCIPpresolve(scip));
      auto &state = *data(scip);
      require(bool(state.engine), "fixed-coordinate source not captured");
      state.engine->haswinner = true;
      state.engine->winner.assign(state.variables.size(), 1);
      SCIP_VAR *transformed = nullptr;
      SCIP_CALL_ABORT(SCIPgetTransformedVar(scip, x, &transformed));
      require(SCIPvarGetStatus(transformed) == SCIP_VARSTATUS_FIXED, "presolve did not fix fixture");
      require(!mapping(scip, state), "mapping accepted a different presolve-fixed value");
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
   // Carrier normalization is an admission premise, even when ordinary
   // solving could divide the epigraph by the carrier coefficient.
   {
      SCIP *scip = nullptr;
      SCIP_CALL_ABORT(SCIPcreate(&scip));
      SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", TRUE));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/completion", FALSE)); // paid route
      SCIP_CALL_ABORT(SCIPreadProb(scip, DUALGAP_DATA_DIR "/nonunit.cip", nullptr));
      SCIP_CALL_ABORT(SCIPtransformProb(scip));
      SCIP_Bool applicable = TRUE;
      SCIP_CALL_ABORT(SCIPdualGapScan(scip, &applicable));
      require(!applicable && !data(scip)->engine, "nonunit carrier coefficient was admitted");
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
   {
      SCIP *scip = nullptr;
      SCIP_CALL_ABORT(SCIPcreate(&scip));
      SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", TRUE));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/completion", FALSE)); // paid route
      SCIP_CALL_ABORT(SCIPreadProb(scip, DUALGAP_DATA_DIR "/ties.cip", nullptr));
      SCIP_CALL_ABORT(SCIPtransformProb(scip));
      auto &state = *data(scip);
      SCIP_VAR *carrier = nullptr;
      SCIP_CALL_ABORT(SCIPgetTransformedVar(scip, state.carrier, &carrier));
      // On binary x, (x-.5)^2=.25. Fixing the carrier to .25 is a valid
      // dual reduction but the outward candidate is strictly above .25.
      SCIP_CALL_ABORT(SCIPchgVarLbGlobal(scip, carrier, .25));
      SCIP_CALL_ABORT(SCIPchgVarUbGlobal(scip, carrier, .25));
      SCIP_CALL_ABORT(SCIPpresolve(scip));
      SCIP_VAR *core = nullptr;
      SCIP_CALL_ABORT(SCIPgetTransformedVar(scip, state.variables[0], &core));
      state.engine->haswinner = true;
      state.engine->winner = {
          SCIPvarGetStatus(core) == SCIP_VARSTATUS_FIXED ? (long long)SCIPvarGetLbGlobal(core) : 0};
      require(SCIPvarGetStatus(carrier) == SCIP_VARSTATUS_FIXED, "carrier fixture was not fixed");
      require(!mapping(scip, state), "mapping accepted a presolve-fixed carrier");
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
   for (testMode = 0; testMode < 10; ++testMode) {
      SCIP *scip = nullptr;
      callbackRan = false;
      SCIP_CALL_ABORT(SCIPcreate(&scip));
      SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", TRUE));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/completion", FALSE)); // paid route
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "misc/allowweakdualreds", testMode != 1 && testMode != 3));
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
      SCIP_CALL_ABORT(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetLongintParam(scip, "limits/nodes", 5));
      SCIP_CALL_ABORT(SCIPsetRealParam(scip, "limits/time", 5));
      SCIP_EVENTHDLR *handler = nullptr;
      SCIP_CALL_ABORT(SCIPincludeEventhdlrBasic(scip, &handler, "dualgap-regression",
                                                "native continuation regression", regressionEvent,
                                                nullptr));
      SCIP_CALL_ABORT(SCIPsetEventhdlrInit(scip, handler, regressionInit));
      SCIP_CALL_ABORT(SCIPsetEventhdlrExit(scip, handler, regressionExit));
      includeRootFixture(scip, regressionBeforeLP);
      SCIP_CALL_ABORT(SCIPreadProb(scip,
                                   testMode == 5   ? DUALGAP_DATA_DIR "/ties.cip"
                                   : testMode == 7 ? DUALGAP_DATA_DIR "/cutoff.cip"
                                                   : DUALGAP_DATA_DIR "/deferred.cip",
                                   nullptr));
      SCIP_CALL_ABORT(SCIPsolve(scip));
      require(callbackRan, "native regression event did not run");
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
}
/* The production route: the node-focus handler requests the deferred search at 4096 nodes, and the node
 * solve runs it after all node-focus handlers and before native work on that node. The fixture seeds the node
 * counter and the root state; the search then completes with a witness, which must be stored once, at the
 * requesting node. In the controls a later node-focus handler switches the feature off or changes the
 * acceptance tolerance; the request must then be consumed without any work. */
struct DeferredOrder {
   int change = 0; // 0: none, 1: switch off, 2: tolerance change
   unsigned focusCalls = 0, stores = 0;
   bool requestedAtFocus = false, storedAfterFocus = false, storedBeforeNodeWork = false;
   SCIP_Longint focusNode = -1, storeNode = -2;
};
static DeferredOrder order;
static SCIP_Longint deferredSeed = 4095; // node count before the root focus: the root is node deferredSeed + 1
static SCIP_DECL_EVENTEXEC(deferredOrderEvent) {
   if (SCIPeventGetType(event) & SCIP_EVENTTYPE_BESTSOLFOUND) {
      if (order.stores++ == 0) {
         order.storedAfterFocus = order.focusCalls == 1;
         order.storedBeforeNodeWork = SCIPgetNLPs(scip) == 0;
         order.storeNode = SCIPnodeGetNumber(SCIPgetFocusNode(scip));
      }
      return SCIP_OKAY;
   }
   if (order.focusCalls++ > 0)
      return SCIP_OKAY;
   order.requestedAtFocus = data(scip)->deferRequested && SCIPgetNSols(scip) == 0;
   order.focusNode = SCIPnodeGetNumber(SCIPeventGetNode(event));
   if (order.change == 1)
      SCIP_CALL(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", FALSE));
   if (order.change == 2)
      SCIP_CALL(SCIPsetRealParam(scip, "numerics/feastol", 2 * SCIPfeastol(scip)));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINITSOL(deferredOrderInit) {
   auto &state = *data(scip);
   require(bool(state.engine), "deferred-order source was not captured");
   scip->stat->ntotalnodes = deferredSeed;
   state.root = true;
   state.feastol = SCIPfeastol(scip);
   state.setupDeferred = true;
   // Subscribed after the production handler (which subscribes at init), so it is called after it.
   return SCIPcatchEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED | SCIP_EVENTTYPE_BESTSOLFOUND, eventhdlr, nullptr,
                         nullptr);
}
static SCIP_DECL_EVENTEXITSOL(deferredOrderExit) {
   return SCIPdropEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED | SCIP_EVENTTYPE_BESTSOLFOUND, eventhdlr, nullptr, -1);
}
static void productionDeferredRegression() {
   for (int change = 0; change < 3; ++change) {
      order = DeferredOrder{};
      order.change = change;
      SCIP *scip = nullptr;
      SCIP_CALL_ABORT(SCIPcreate(&scip));
      SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", TRUE));
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/completion", FALSE)); // paid route
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
      SCIP_CALL_ABORT(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
      SCIP_CALL_ABORT(SCIPsetLongintParam(scip, "limits/nodes", 1));
      SCIP_CALL_ABORT(SCIPsetRealParam(scip, "limits/time", 5));
      SCIP_EVENTHDLR *handler = nullptr;
      SCIP_CALL_ABORT(SCIPincludeEventhdlrBasic(scip, &handler, "dualgap-order", "deferred store order",
                                                deferredOrderEvent, nullptr));
      SCIP_CALL_ABORT(SCIPsetEventhdlrInitsol(scip, handler, deferredOrderInit));
      SCIP_CALL_ABORT(SCIPsetEventhdlrExitsol(scip, handler, deferredOrderExit));
      SCIP_CALL_ABORT(SCIPreadProb(scip, DUALGAP_DATA_DIR "/deferred.cip", nullptr));
      SCIP_CALL_ABORT(SCIPsolve(scip));
      auto &state = *data(scip);
      require(order.focusCalls >= 1 && order.requestedAtFocus,
              "the node-focus handler did not request the deferred search, or stored inside the dispatch");
      require(!state.deferRequested, "the deferred request was not consumed by the node solve");
      if (change == 0) {
         require(state.deferred && state.engine->counters.incumbents == 1 &&
                     state.engine->counters.submissionnode == 4096,
                 "the deferred search did not store its witness once");
         require(order.stores >= 1 && order.storedAfterFocus && order.storedBeforeNodeWork &&
                     order.storeNode == order.focusNode,
                 "the deferred witness was not stored after the focus dispatch, before node work, at its node");
      } else
         require(!state.deferred && state.engine->counters.incumbents == 0 &&
                     !(order.stores > 0 && order.storedBeforeNodeWork),
                 change == 1 ? "the deferred search ran after the feature was switched off"
                             : "the deferred search ran after the acceptance tolerance changed");
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
   std::cout << "deferred search: stored after the focus dispatch, before node work; controls do no work\n";
}
/* Exact completion (constraints/dualgap/completion). A finished search whose winner attains the proved bound
 * publishes the exact optimum with a stored witness through the shared guard and closes the solve; any refusal
 * leaves the solve without a paid bound, fixing or paid incumbent. */
static SCIP *completionScip(bool completion, bool weakdual) {
   SCIP *scip = nullptr;
   SCIP_CALL_ABORT(SCIPcreate(&scip));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "display/verblevel", 0));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/dualgap/completion", completion));
   SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "misc/allowweakdualreds", weakdual));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "presolving/maxrounds", 0));
   SCIP_CALL_ABORT(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL_ABORT(SCIPsetIntParam(scip, "separating/maxroundsroot", 0));
   SCIP_CALL_ABORT(SCIPsetRealParam(scip, "limits/time", 10));
   return scip;
}
/* min z s.t. sum_i (x_i - c_i)^2 + 0.3 (sum_i x_i - 20.5)^2 <= z, sum_i x_i >= n + 1, x_i in {0..3}, with
 * c_i = 1.1 + 0.05 i: n^3 > 4096 for n = 17, so the paid route defers its dense setup, and SCIP does not
 * close the root by itself. */
static void denseModel(SCIP *scip, int n) {
   SCIP_CALL_ABORT(SCIPcreateProbBasic(scip, "dense-completion"));
   std::vector<SCIP_VAR *> x(n);
   std::vector<SCIP_EXPR *> vars(n), children;
   std::vector<SCIP_Real> ones(n + 2, 1);
   for (int i = 0; i < n; ++i) {
      std::string name = "x" + std::to_string(i);
      SCIP_CALL_ABORT(SCIPcreateVarBasic(scip, &x[i], name.c_str(), 0, 3, 0, SCIP_VARTYPE_INTEGER));
      SCIP_CALL_ABORT(SCIPaddVar(scip, x[i]));
      SCIP_EXPR *shift = nullptr, *square = nullptr;
      SCIP_CALL_ABORT(SCIPcreateExprVar(scip, &vars[i], x[i], nullptr, nullptr));
      SCIP_CALL_ABORT(SCIPcreateExprSum(scip, &shift, 1, &vars[i], ones.data(), -(1.1 + 0.05 * i), nullptr, nullptr));
      SCIP_CALL_ABORT(SCIPcreateExprPow(scip, &square, shift, 2, nullptr, nullptr));
      children.push_back(square);
      SCIP_CALL_ABORT(SCIPreleaseExpr(scip, &shift));
   }
   SCIP_EXPR *total = nullptr, *coupling = nullptr;
   SCIP_CALL_ABORT(SCIPcreateExprSum(scip, &total, n, vars.data(), ones.data(), -20.5, nullptr, nullptr));
   SCIP_CALL_ABORT(SCIPcreateExprPow(scip, &coupling, total, 2, nullptr, nullptr));
   children.push_back(coupling);
   SCIP_VAR *z = nullptr;
   SCIP_CALL_ABORT(
       SCIPcreateVarBasic(scip, &z, "z", -SCIPinfinity(scip), SCIPinfinity(scip), 1, SCIP_VARTYPE_CONTINUOUS));
   SCIP_CALL_ABORT(SCIPaddVar(scip, z));
   SCIP_EXPR *vz = nullptr, *row = nullptr;
   SCIP_CALL_ABORT(SCIPcreateExprVar(scip, &vz, z, nullptr, nullptr));
   children.push_back(vz);
   std::vector<SCIP_Real> coefficients(n, 1);
   coefficients.push_back(0.3);
   coefficients.push_back(-1);
   SCIP_CALL_ABORT(SCIPcreateExprSum(scip, &row, n + 2, children.data(), coefficients.data(), 0, nullptr, nullptr));
   SCIP_CONS *cons = nullptr;
   SCIP_CALL_ABORT(SCIPcreateConsBasicNonlinear(scip, &cons, "epigraph", row, -SCIPinfinity(scip), 0));
   SCIP_CALL_ABORT(SCIPaddCons(scip, cons));
   SCIP_CALL_ABORT(SCIPreleaseCons(scip, &cons));
   SCIP_CALL_ABORT(SCIPcreateConsBasicLinear(scip, &cons, "budget", n, x.data(), ones.data(), n + 1, SCIPinfinity(scip)));
   SCIP_CALL_ABORT(SCIPaddCons(scip, cons));
   SCIP_CALL_ABORT(SCIPreleaseCons(scip, &cons));
   SCIP_CALL_ABORT(SCIPreleaseExpr(scip, &row));
   SCIP_CALL_ABORT(SCIPreleaseExpr(scip, &total));
   for (auto &e : children)
      SCIP_CALL_ABORT(SCIPreleaseExpr(scip, &e));
   for (auto &e : vars)
      SCIP_CALL_ABORT(SCIPreleaseExpr(scip, &e));
   for (auto &v : x)
      SCIP_CALL_ABORT(SCIPreleaseVar(scip, &v));
   SCIP_CALL_ABORT(SCIPreleaseVar(scip, &z));
}
/* Stores the optimal tuple of deferred.cip with its carrier shifted from the exact optimum, then completes. */
static double duplicateShift = 0;
static bool duplicateRan = false;
static SCIP_RETCODE duplicateFixture(SCIP *scip) {
   auto &state = *data(scip);
   if (duplicateRan || !state.engine)
      return SCIP_OKAY;
   duplicateRan = true;
   state.root = true;
   state.completion = TRUE; // switched on here, so that the production root call stays the paid one
   state.feastol = SCIPfeastol(scip);
   state.engine->setup(dyadic(state.feastol), dyadic(state.feastol));
   state.ready = true;
   state.engine->rootbudget();
   state.engine->run();
   require(state.engine->finished && state.engine->haswinner &&
               absq(Q(state.engine->winnervalue - Q(9, 32))) < Q(1, 1000000000),
           "duplicate fixture search");
   SCIP_SOL *seed = nullptr;
   SCIP_CALL(SCIPcreateOrigSol(scip, &seed, nullptr));
   for (size_t j = 0; j < state.variables.size(); ++j)
      SCIP_CALL(SCIPsetSolVal(scip, seed, state.variables[j], double(state.engine->winner[j])));
   SCIP_CALL(SCIPsetSolVal(scip, seed, state.carrier, state.engine->winnervalue.convert_to<double>() + duplicateShift));
   SCIP_Bool stored = FALSE;
   SCIP_CALL(SCIPtrySolFree(scip, &seed, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
   require(stored, "duplicate fixture did not seed the incumbent");
   SCIP_CALL(completeExactly(scip, state));
   return SCIP_OKAY;
}
static void exactCompletionRegressions() {
   // Exact completion is on by default: both switches default to TRUE.
   {
      SCIP *scip = nullptr;
      SCIP_CALL_ABORT(SCIPcreate(&scip));
      SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
      SCIP_Bool enabled = FALSE, completion = FALSE;
      SCIP_CALL_ABORT(SCIPgetBoolParam(scip, "constraints/dualgap/enabled", &enabled));
      SCIP_CALL_ABORT(SCIPgetBoolParam(scip, "constraints/dualgap/completion", &completion));
      require(enabled && completion, "exact completion is not on by default");
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
   // root.cip: the exact optimum 0.28125 at (1, 1) closes the root; the paid fixing is not needed.
   {
      SCIP *scip = completionScip(true, true);
      SCIP_CALL_ABORT(SCIPreadProb(scip, DUALGAP_DATA_DIR "/root.cip", nullptr));
      SCIP_CALL_ABORT(SCIPsolve(scip));
      auto &state = *data(scip);
      require(state.closed && state.closedNode == 1 && state.exactLower == 0.28125 && state.exactStored == 1 &&
                  !state.exactEqualWitness && state.exactWitnessValue == 0.28125,
              "root completion did not close");
      // The root search runs after the root LP: it reads the LP duals for its multiplier proposal.
      require(state.engine->counters.lpattempts == 1, "root completion ran before the root LP");
      require(SCIPgetStatus(scip) == SCIP_STATUS_OPTIMAL && SCIPgetNTotalNodes(scip) == 1 &&
                  SCIPgetPrimalbound(scip) == 0.28125 && SCIPgetDualbound(scip) == 0.28125,
              "root completion did not end the solve at the optimum");
      require(!state.installed && state.engine->counters.fixings == 0, "paid route acted after closure");
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
   // Without weak dual reductions the optimum is refused, and nothing else is installed.
   {
      SCIP *scip = completionScip(true, false);
      SCIP_CALL_ABORT(SCIPreadProb(scip, DUALGAP_DATA_DIR "/root.cip", nullptr));
      SCIP_CALL_ABORT(SCIPsolve(scip));
      auto &state = *data(scip);
      require(!state.closed && state.exactRefusal == "dual reductions off" && !acted(state) &&
                  refusalReason(state) == "dual reductions off",
              "completion ignored dual reductions");
      require(!state.installed && state.engine->counters.incumbents == 0, "refused completion used the paid route");
      require(SCIPgetStatus(scip) == SCIP_STATUS_OPTIMAL && std::abs(SCIPgetPrimalbound(scip) - 0.28125) < 1e-9,
              "refused completion changed the result");
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
   // The solution limit stops the solve when the witness is stored: the closure is refused after storing, and
   // the stored witness counts as action.
   {
      SCIP *scip = completionScip(true, true);
      SCIP_CALL_ABORT(SCIPsetIntParam(scip, "limits/solutions", 1));
      SCIP_CALL_ABORT(SCIPreadProb(scip, DUALGAP_DATA_DIR "/root.cip", nullptr));
      SCIP_CALL_ABORT(SCIPsolve(scip));
      auto &state = *data(scip);
      require(state.exactAttempts == 1 && state.exactStored == 1 && !state.closed && acted(state) &&
                  state.exactRefusal == "solve stopped" && refusalReason(state) == "solve stopped",
              "a witness stored without closure was not reported as action with a refusal");
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
   // A stored equal solution: SCIP keeps it instead of the witness. With a carrier just below the optimum it is
   // no exact witness and the optimum is refused; with a carrier above it, it is the witness. A stored solution
   // below the optimum by more than the publication epsilon refuses before anything is stored.
   for (double shift : {-2e-9, -2e-10, 2e-10}) {
      SCIP *scip = completionScip(false, true);
      duplicateShift = shift;
      duplicateRan = false;
      includeRootFixture(scip, duplicateFixture);
      SCIP_CALL_ABORT(SCIPreadProb(scip, DUALGAP_DATA_DIR "/deferred.cip", nullptr));
      SCIP_CALL_ABORT(SCIPsolve(scip));
      auto &state = *data(scip);
      const char *reason = shift < -1e-9 ? "stored solution below the optimum" : "witness not stored";
      require(duplicateRan && state.exactAttempts == 1 && state.closed == (shift > 0) && state.exactStored == 0 &&
                  (shift > 0 || state.exactRefusal == reason) && state.exactEqualWitness == (shift > 0),
              shift > 0 ? "an exactly feasible stored solution was not used as witness"
                        : "a stored solution below the optimum served as exact witness");
      require(SCIPgetStatus(scip) == SCIP_STATUS_OPTIMAL && (shift < 0 || SCIPgetNTotalNodes(scip) == 1),
              "stored-solution control did not finish");
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
   // Dense model: the paid route defers its setup; exact completion closes at the root, with the carrier at
   // the smallest binary64 at least the optimum.
   for (bool completion : {false, true}) {
      SCIP *scip = completionScip(completion, true);
      SCIP_CALL_ABORT(SCIPsetLongintParam(scip, "limits/nodes", 1));
      // With separation the root LP reaches the fractional continuous optimum and does not close.
      SCIP_CALL_ABORT(SCIPresetParam(scip, "separating/maxroundsroot"));
      denseModel(scip, 17);
      SCIP_CALL_ABORT(SCIPsolve(scip));
      auto &state = *data(scip);
      if (!completion)
         require(state.setupDeferred && !state.ready && !state.closed, "paid route did not defer the dense setup");
      else {
         const Q &m = state.exactMinimum;
         require(state.closed && m == state.engine->winnervalue && dyadic(state.exactLower) <= m &&
                     dyadic(std::nextafter(state.exactLower, INFINITY)) > m,
                 "dense completion did not close at the exact optimum");
         require(SCIPgetStatus(scip) == SCIP_STATUS_OPTIMAL && SCIPgetNTotalNodes(scip) == 1 &&
                     dyadic(SCIPgetPrimalbound(scip)) >= m &&
                     dyadic(SCIPgetPrimalbound(scip)) - m <= Q(1, 1000000000),
                 "dense completion witness");
      }
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
   std::cout << "exact completion: root and dense closure, refusals install nothing, stored witnesses checked\n";
}
/* After a continuation closure, while nodes remain, once and outside any event dispatch: mode 1 stores the
 * optimal tuple with its carrier 1e-7 below the exact optimum (accepted within the feasibility tolerance), mode 2
 * switches weak dual reductions off. */
static int afterClosureMode = 0;
static bool afterClosureRan = false;
static SCIP_DECL_HEUREXEC(afterClosure) {
   *result = SCIP_DIDNOTRUN;
   auto &state = *data(scip);
   if (afterClosureMode == 0 || afterClosureRan || !state.closed || SCIPgetNNodesLeft(scip) == 0)
      return SCIP_OKAY;
   afterClosureRan = true;
   if (afterClosureMode == 2)
      return SCIPsetBoolParam(scip, "misc/allowweakdualreds", FALSE);
   SCIP_SOL *sol = nullptr;
   SCIP_CALL(SCIPcreateOrigSol(scip, &sol, nullptr));
   for (size_t j = 0; j < state.variables.size(); ++j)
      SCIP_CALL(SCIPsetSolVal(scip, sol, state.variables[j], double(state.engine->winner[j])));
   SCIP_CALL(SCIPsetSolVal(scip, sol, state.carrier, state.exactMinimum.convert_to<double>() - 1e-7));
   SCIP_Bool stored = FALSE;
   SCIP_CALL(SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored));
   require(stored, "the solution below the exact optimum was not stored");
   *result = SCIP_FOUNDSOL;
   return SCIP_OKAY;
}
/* The continuation closes under exact completion at the requesting node; every node focused afterwards is cut
 * off by the reinstalled optimum while the full guard holds. In the later cases the requesting node is the
 * first child of the root, so nodes remain after the closure. */
static void deferredCompletionRegression() {
   for (int mode = 0; mode < 3; ++mode) {
      order = DeferredOrder{};
      deferredSeed = mode == 0 ? 4095 : 4094;
      afterClosureMode = mode;
      afterClosureRan = false;
      SCIP *scip = completionScip(true, true);
      SCIP_CALL_ABORT(SCIPsetLongintParam(scip, "limits/nodes", 100));
      SCIP_EVENTHDLR *handler = nullptr;
      SCIP_CALL_ABORT(SCIPincludeEventhdlrBasic(scip, &handler, "dualgap-order", "deferred store order",
                                                deferredOrderEvent, nullptr));
      SCIP_CALL_ABORT(SCIPsetEventhdlrInitsol(scip, handler, deferredOrderInit));
      SCIP_CALL_ABORT(SCIPsetEventhdlrExitsol(scip, handler, deferredOrderExit));
      SCIP_HEUR *heur = nullptr;
      SCIP_CALL_ABORT(SCIPincludeHeurBasic(scip, &heur, "dualgap-after-closure", "test fixture after a closure", 'F',
                                           10000000, 1, 0, -1, SCIP_HEURTIMING_AFTERNODE, FALSE, afterClosure,
                                           nullptr));
      SCIP_CALL_ABORT(SCIPreadProb(scip, DUALGAP_DATA_DIR "/deferred.cip", nullptr));
      SCIP_RETCODE solved = SCIPsolve(scip);
      auto &state = *data(scip);
      // The order handler records the first focused node, which requests the search only in mode 0.
      require(state.deferred && state.closed && state.closedNode == 4096 &&
                  (mode > 0 || order.storeNode == order.focusNode) && state.exactStored == 1 && !state.installed,
              "the continuation did not close at the requesting node");
      if (mode == 0)
         require(solved == SCIP_OKAY && SCIPgetStatus(scip) == SCIP_STATUS_OPTIMAL,
                 "the continuation closure did not finish");
      else
         require(afterClosureRan, "no node remained after the closure");
      if (mode == 1)
         // Nodes were pruned on the optimum: the solution below it is a contract failure, and the solve has
         // no conclusive status.
         require(solved == SCIP_INVALIDDATA && state.contractFailures == 1 &&
                     SCIPgetStatus(scip) != SCIP_STATUS_OPTIMAL,
                 "a solution below the exact optimum after pruning ended in a conclusive status");
      if (mode == 2)
         // The guard fails without a contradiction: reinstallation stops, the solve finishes normally.
         require(solved == SCIP_OKAY && state.reinstallStopped && state.contractFailures == 0 &&
                     state.exactRefusal == "guard failed after closure" &&
                     SCIPgetStatus(scip) == SCIP_STATUS_OPTIMAL &&
                     std::abs(SCIPgetPrimalbound(scip) - state.exactMinimum.convert_to<double>()) <= 1e-9,
                 "switching weak dual reductions off after the closure did not stop reinstallation");
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
   deferredSeed = 4095;
   afterClosureMode = 0;
   std::cout << "deferred completion: closed at the requesting node; later nodes pruned only under the full guard\n";
}
int main() {
   exactCompletionRegressions();
   deferredCompletionRegression();
   publicationGuardRegressions();
   retainedSubscriptionRegression();
   integrationRegressions();
   productionDeferredRegression();
   SCIP *a = nullptr, *b = nullptr;
   SCIP_CALL_ABORT(SCIPcreate(&a));
   SCIP_CALL_ABORT(SCIPcreate(&b));
   SCIP_CALL_ABORT(baselinePlugins(a));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(b));
   ORDER(SCIPgetHeurs, SCIPgetNHeurs, SCIPheurGetName);
   ORDER(SCIPgetPresols, SCIPgetNPresols, SCIPpresolGetName);
   ORDER(SCIPgetProps, SCIPgetNProps, SCIPpropGetName);
   ORDER(SCIPgetSepas, SCIPgetNSepas, SCIPsepaGetName);
   ORDER(SCIPgetBranchrules, SCIPgetNBranchrules, SCIPbranchruleGetName);
   ORDER(SCIPgetNodesels, SCIPgetNNodesels, SCIPnodeselGetName);
   // Dual gap adds exactly its own event handler; every other handler keeps its relative order, wherever
   // later features register theirs.
   require(SCIPgetNEventhdlrs(b) == SCIPgetNEventhdlrs(a) + 1, "event handler count");
   for (int i = 0, j = 0; j < SCIPgetNEventhdlrs(b); ++j) {
      const char *candidate = SCIPeventhdlrGetName(SCIPgetEventhdlrs(b)[j]);
      if (!std::strcmp(candidate, "dualgap"))
         continue;
      require(i < SCIPgetNEventhdlrs(a) && !std::strcmp(SCIPeventhdlrGetName(SCIPgetEventhdlrs(a)[i]), candidate),
              "event handler order changed");
      ++i;
   }
   require(SCIPfindEventhdlr(a, "dualgap") == nullptr && SCIPfindEventhdlr(b, "dualgap") != nullptr,
           "dual-gap event handler registration");
   std::cout << "baseline/candidate event handlers " << SCIPgetNEventhdlrs(a) << '/'
             << SCIPgetNEventhdlrs(b) << " presolvers " << SCIPgetNPresols(b) << " propagators "
             << SCIPgetNProps(b) << " heuristics " << SCIPgetNHeurs(b) << " separators " << SCIPgetNSepas(b)
             << '\n';
   SCIP_CALL_ABORT(SCIPfree(&a));
   SCIP_CALL_ABORT(SCIPsetBoolParam(b, "constraints/dualgap/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPsetBoolParam(b, "constraints/dualgap/completion", FALSE)); // paid route
   SCIP_CALL_ABORT(SCIPcreateProbBasic(b, "accepted-band"));
   SCIP_VAR *x = nullptr, *z = nullptr;
   SCIP_CALL_ABORT(SCIPcreateVarBasic(b, &x, "x", 0, 2, 0, SCIP_VARTYPE_INTEGER));
   SCIP_CALL_ABORT(SCIPaddVar(b, x));
   SCIP_CALL_ABORT(
       SCIPcreateVarBasic(b, &z, "z", -SCIPinfinity(b), SCIPinfinity(b), 1, SCIP_VARTYPE_CONTINUOUS));
   SCIP_CALL_ABORT(SCIPaddVar(b, z));
   SCIP_EXPR *vx = nullptr, *vz = nullptr, *shift = nullptr, *square = nullptr, *row = nullptr;
   SCIP_CALL_ABORT(SCIPcreateExprVar(b, &vx, x, nullptr, nullptr));
   SCIP_CALL_ABORT(SCIPcreateExprVar(b, &vz, z, nullptr, nullptr));
   SCIP_Real one = 1;
   SCIP_CALL_ABORT(SCIPcreateExprSum(b, &shift, 1, &vx, &one, -1, nullptr, nullptr));
   SCIP_CALL_ABORT(SCIPcreateExprPow(b, &square, shift, 2, nullptr, nullptr));
   SCIP_EXPR *children[] = {square, vz};
   SCIP_Real coefficients[] = {1, -1};
   SCIP_CALL_ABORT(SCIPcreateExprSum(b, &row, 2, children, coefficients, 0, nullptr, nullptr));
   SCIP_CONS *cons = nullptr;
   SCIP_CALL_ABORT(SCIPcreateConsBasicNonlinear(b, &cons, "epigraph", row, -SCIPinfinity(b), 0));
   SCIP_CALL_ABORT(SCIPaddCons(b, cons));
   SCIP_CALL_ABORT(SCIPreleaseCons(b, &cons));
   SCIP_CALL_ABORT(SCIPcreateConsBasicLinear(b, &cons, "band", 1, &x, &one, 1.0000005, SCIPinfinity(b)));
   SCIP_CALL_ABORT(SCIPaddCons(b, cons));
   SCIP_CALL_ABORT(SCIPreleaseCons(b, &cons));
   SCIP_SOL *sol = nullptr;
   SCIP_CALL_ABORT(SCIPcreateOrigSol(b, &sol, nullptr));
   SCIP_CALL_ABORT(SCIPsetSolVal(b, sol, x, 1 + 0.999e-6));
   SCIP_CALL_ABORT(SCIPsetSolVal(b, sol, z, 0.999e-6 * 0.999e-6 - 0.999e-6));
   SCIP_Bool feasible = FALSE;
   SCIP_CALL_ABORT(SCIPcheckSolOrig(b, sol, &feasible, FALSE, TRUE));
   require(feasible, "SCIP no longer accepts the near-tolerance fixture");
   SCIP_CALL_ABORT(SCIPfreeSol(b, &sol));
   SCIP_CALL_ABORT(SCIPtransformProb(b));
   SCIP_Bool applicable = FALSE;
   SCIP_CALL_ABORT(SCIPdualGapScan(b, &applicable));
   require(applicable, "production gate missed the quadratic fixture");
   SCIP_CALL_ABORT(SCIPsetRealParam(b, "limits/time", 5));
   SCIP_CALL_ABORT(SCIPsolve(b));
   require(SCIPgetDualbound(b) <= 1e-6, "band-only point was excluded by a certificate");
   SCIP_CALL_ABORT(SCIPreleaseExpr(b, &row));
   SCIP_CALL_ABORT(SCIPreleaseExpr(b, &square));
   SCIP_CALL_ABORT(SCIPreleaseExpr(b, &shift));
   SCIP_CALL_ABORT(SCIPreleaseExpr(b, &vx));
   SCIP_CALL_ABORT(SCIPreleaseExpr(b, &vz));
   SCIP_CALL_ABORT(SCIPreleaseVar(b, &x));
   SCIP_CALL_ABORT(SCIPreleaseVar(b, &z));
   SCIP_CALL_ABORT(SCIPfree(&b));
   std::cout << "[dualgap-test] root completion\n";
   SCIP_CALL_ABORT(SCIPcreate(&b));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(b));
   SCIP_CALL_ABORT(SCIPsetBoolParam(b, "constraints/dualgap/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPsetBoolParam(b, "constraints/dualgap/completion", FALSE)); // paid route
   SCIP_CALL_ABORT(SCIPsetIntParam(b, "presolving/maxrounds", 0));
   SCIP_CALL_ABORT(SCIPsetHeuristics(b, SCIP_PARAMSETTING_OFF, TRUE));
   SCIP_CALL_ABORT(SCIPsetIntParam(b, "separating/maxroundsroot", 0));
   SCIP_CALL_ABORT(SCIPsetLongintParam(b, "limits/nodes", 5));
   SCIP_CALL_ABORT(SCIPsetRealParam(b, "limits/time", 5));
   SCIP_CALL_ABORT(SCIPreadProb(b, DUALGAP_DATA_DIR "/root.cip", nullptr));
   SCIP_CALL_ABORT(SCIPsolve(b));
   SCIP_VAR *fixed = nullptr;
   SCIP_CALL_ABORT(SCIPgetTransformedVar(b, SCIPfindVar(b, "x"), &fixed));
   require(SCIPvarGetLbGlobal(fixed) == 1 && SCIPvarGetUbGlobal(fixed) == 1,
           "global single-tuple reduction missing");
   require(SCIPgetStatus(b) == SCIP_STATUS_OPTIMAL, "root repropagation did not finish");
   SCIP_CALL_ABORT(SCIPfree(&b));
   SCIP_CALL_ABORT(SCIPcreate(&b));
   SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(b));
   SCIP_CALL_ABORT(SCIPsetBoolParam(b, "constraints/dualgap/enabled", TRUE));
   SCIP_CALL_ABORT(SCIPsetBoolParam(b, "constraints/dualgap/completion", FALSE)); // paid route
   SCIP_CALL_ABORT(SCIPreadProb(b, DUALGAP_DATA_DIR "/root.cip", nullptr));
   SCIP_PRICER *pricer = nullptr;
   SCIP_CALL_ABORT(SCIPincludePricerBasic(b, &pricer, "refusal-test", "pricing refusal", 123457, FALSE,
                                          noPricing, nullptr, nullptr));
   SCIP_CALL_ABORT(SCIPactivatePricer(b, pricer));
   SCIP_CALL_ABORT(SCIPtransformProb(b));
   applicable = TRUE;
   SCIP_CALL_ABORT(SCIPdualGapScan(b, &applicable));
   require(!applicable, "active pricing must refuse source certification");
   SCIP_CALL_ABORT(SCIPfree(&b));
}
