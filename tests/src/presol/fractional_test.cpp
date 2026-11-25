/* Copyright (c) 2026 Zuse Institute Berlin. Licensed under Apache-2.0. */
/* Standalone tests also run without Criterion. Including the owner lets the
 * publication tests inject a proved bound without adding a production hook. */
#include "scip/presol_fractional.cpp"
#include <cstdio>
#include <cstdlib>

static void require(bool condition, const char *message)
{
   if (!condition)
   {
      std::fprintf(stderr, "FAIL: %s\n", message);
      std::exit(1);
   }
}
static void ok(SCIP_RETCODE code)
{
   require(code == SCIP_OKAY, "SCIP call");
}
static SCIP *fresh()
{
   SCIP *s = nullptr;
   ok(SCIPcreate(&s));
   ok(SCIPincludeDefaultPlugins(s));
   ok(SCIPsetIntParam(s, "display/verblevel", 0));
   ok(SCIPsetRealParam(s, "limits/time", 20));
   ok(SCIPsetIntParam(s, "lp/threads", 1));
   return s;
}
static void addvar(SCIP *s, const char *name, double lb, double ub, double obj, SCIP_VARTYPE type)
{
   SCIP_VAR *v;
   ok(SCIPcreateVarBasic(s, &v, name, lb, ub, obj, type));
   ok(SCIPaddVar(s, v));
   ok(SCIPreleaseVar(s, &v));
}
static void nonlinear(SCIP *s, const char *name, const char *expression, double lhs, double rhs)
{
   SCIP_EXPR *e;
   SCIP_CONS *c;
   ok(SCIPparseExpr(s, &e, expression, nullptr, nullptr, nullptr));
   ok(SCIPcreateConsBasicNonlinear(s, &c, name, e, lhs, rhs));
   ok(SCIPaddCons(s, c));
   ok(SCIPreleaseCons(s, &c));
   ok(SCIPreleaseExpr(s, &e));
}
static void residuals()
{
   SCIP *s = fresh();
   Work w{0, 0, Clock::now() + std::chrono::seconds(20)};
   LP r{s, w, {}, {}, {}, {}, {}, {}};
   r.var(-2, 3, 5);
   r.var(-1, 4, -2);
   r.row({{0, 2}, {1, -3}}, -7, 8, true, true);
   r.row({{0, -1}, {1, 4}}, 0, 10, false, true);
   for (const auto &pi : std::vector<std::vector<double>>{{1, -2}, {-3, 4}, {.125, .75}, {0, 0}})
   {
      Q p0 = q(pi[0]), p1 = q(pi[1]);
      if (p1 > 0)
         p1 = 0; // its selected lower side is absent
      Q base = p0 * (p0 >= 0 ? -7 : 8) + p1 * 10;
      Q a = 5 - 2 * p0 + p1, b = -2 + 3 * p0 - 4 * p1;
      Q exact = base + a * (a >= 0 ? -2 : 3) + b * (b >= 0 ? -1 : 4);
      require(r.certify(pi) == exact, "signed dual and complete residual box are exact");
   }
   ok(SCIPfree(&s));
}
static void carriers()
{
   for (bool maximize : {false, true})
      for (bool reverse : {false, true})
         for (double scale : {.125, 1., 16.})
         {
            SCIP *s = fresh();
            ok(SCIPcreateProbBasic(s, "carrier"));
            ok(SCIPsetObjsense(s, maximize ? SCIP_OBJSENSE_MAXIMIZE : SCIP_OBJSENSE_MINIMIZE));
            ok(SCIPaddOrigObjoffset(s, 7));
            addvar(s, "x", 1, 3, 0, SCIP_VARTYPE_CONTINUOUS);
            addvar(s, "z", -SCIPinfinity(s), SCIPinfinity(s), 3, SCIP_VARTYPE_CONTINUOUS);
            char expr[150];
            std::snprintf(expr, sizeof(expr), "%.17g * ((2*<x>+1)/(<x>+1)-<z>)", scale);
            bool lower = maximize != reverse;
            nonlinear(s, "carrier", expr, lower ? 0 : -SCIPinfinity(s), lower ? SCIPinfinity(s) : 0);
            bool refused = false;
            Work w{0, 0, Clock::now() + std::chrono::seconds(20)};
            try
            {
               Packet p(s, w);
               p.read();
               require(p.rho == q(scale), "actual stored carrier scale");
               Q b = bound(p);
               require(b <= (maximize ? Q(-49) / 4 : Q(23) / 2), "offset and sense certificate");
            }
            catch (const Refuse &)
            {
               refused = true;
            }
            require(refused == reverse, "both one-sided directions");
            ok(SCIPfree(&s));
         }
}
static void imported()
{
   for (const char *name : {"fractional_min.nl", "fractional_max.nl"})
   {
      SCIP *s = fresh();
      std::string path = std::string(FRACTIONAL_TEST_DATA) + "/" + name;
      ok(SCIPreadProb(s, path.c_str(), nullptr));
      Work w{0, 0, Clock::now() + std::chrono::seconds(20)};
      Packet p(s, w);
      p.read();
      Q b = bound(p);
      require(b <= (p.sign == 1 ? Q(23) / 2 : Q(-49) / 4), "real .nl import certificate");
      ok(SCIPfree(&s));
   }
}
static void refusesReoptimization()
{
   SCIP *s = fresh();
   std::string path = std::string(FRACTIONAL_TEST_DATA) + "/fractional_min.nl";
   ok(SCIPreadProb(s, path.c_str(), nullptr));
   ok(SCIPsetBoolParam(s, "presolving/fractional/enabled", TRUE));
   ok(SCIPenableReoptimization(s, TRUE));
   ok(SCIPsolve(s));
   auto *d = reinterpret_cast<Data *>(SCIPpresolGetData(SCIPfindPresol(s, "fractional")));
   require(!d->attempted && !d->published && SCIPgetNAdoptionChecks(s) == 0,
           "reoptimization skips ratio certification and publication");
   ok(SCIPfree(&s));
}
static void acceptedPremise(bool nonlinearrow)
{
   SCIP *s = fresh();
   ok(SCIPcreateProbBasic(s, "accepted-premise"));
   addvar(s, "x", 0, 2, 0, SCIP_VARTYPE_CONTINUOUS);
   addvar(s, "z", -SCIPinfinity(s), SCIPinfinity(s), 1, SCIP_VARTYPE_CONTINUOUS);
   nonlinear(s, "objective", "1000000000*<x>/(<x>+1)-<z>", -SCIPinfinity(s), 0);
   if (nonlinearrow)
      nonlinear(s, "premise", "1000000*<x>", 1000000, SCIPinfinity(s));
   else
   {
      SCIP_CONS *c;
      SCIP_VAR *v = SCIPfindVar(s, "x");
      double a = 1;
      ok(SCIPcreateConsBasicLinear(s, &c, "premise", 1, &v, &a, 1, SCIPinfinity(s)));
      ok(SCIPaddCons(s, c));
      ok(SCIPreleaseCons(s, &c));
   }
   // Linear rows accept relative violation; nonlinear rows use absolute units.
   double x = nonlinearrow ? 1 - 4e-13 : 1 - 5e-7;
   double z = 1e9 * x / (x + 1);
   SCIP_SOL *sol;
   ok(SCIPcreateOrigSol(s, &sol, nullptr));
   ok(SCIPsetSolVal(s, sol, SCIPfindVar(s, "x"), x));
   ok(SCIPsetSolVal(s, sol, SCIPfindVar(s, "z"), z));
   SCIP_Bool accepted = FALSE;
   ok(SCIPcheckSolOrig(s, sol, &accepted, FALSE, TRUE));
   require(accepted, "near-tolerance source point accepted");
   Work w{0, 0, Clock::now() + std::chrono::seconds(20)};
   Packet p(s, w);
   p.read();
   Q b = bound(p);
   Q exact = q(1e9) * q(x) / (q(x) + 1);
   require(b <= exact, "premise debt survives objective amplification");
   if (!nonlinearrow)
      require(exact < Q(500000000) - 100, "amplification is material");
   ok(SCIPfreeSol(s, &sol));
   ok(SCIPfree(&s));
}
static void cancellation()
{
   SCIP *s = fresh();
   ok(SCIPcreateProbBasic(s, "cancellation"));
   addvar(s, "x", 1, 3, 0, SCIP_VARTYPE_CONTINUOUS);
   addvar(s, "z", -SCIPinfinity(s), SCIPinfinity(s), 1, SCIP_VARTYPE_CONTINUOUS);
   nonlinear(s, "carrier", "((1000000000000+1/(<x>+3))-1000000000000)-<z>", -SCIPinfinity(s), 0);
   double z = (1e12 + 1. / 6) - 1e12;
   SCIP_SOL *sol;
   ok(SCIPcreateOrigSol(s, &sol, nullptr));
   ok(SCIPsetSolVal(s, sol, SCIPfindVar(s, "x"), 3));
   ok(SCIPsetSolVal(s, sol, SCIPfindVar(s, "z"), z));
   SCIP_Bool accepted = FALSE;
   ok(SCIPcheckSolOrig(s, sol, &accepted, FALSE, TRUE));
   require(accepted, "constant cancellation really occurs in the stored row");
   Work w{0, 0, Clock::now() + std::chrono::seconds(20)};
   Packet p(s, w);
   p.read();
   require(p.offsetmass >= q(2e12), "uncombined constant paths retained");
   require(bound(p) <= q(z), "carrier constant cancellation covers native accepted objective");
   ok(SCIPfreeSol(s, &sol));
   ok(SCIPfree(&s));

   s = fresh();
   ok(SCIPcreateProbBasic(s, "exponent-cancellation"));
   addvar(s, "t", 0, 3, 0, SCIP_VARTYPE_CONTINUOUS);
   addvar(s, "n", 1, 2, 0, SCIP_VARTYPE_CONTINUOUS);
   addvar(s, "z", -SCIPinfinity(s), SCIPinfinity(s), 1, SCIP_VARTYPE_CONTINUOUS);
   nonlinear(s, "carrier", "(<t>-<n>*(1-exp(((-<t>+1000000000000)-1000000000000)/<n>)))/(1+<t>)-<z>",
             -SCIPinfinity(s), 0);
   Work ew{0, 0, Clock::now() + std::chrono::seconds(20)};
   bool refused = false;
   try
   {
      Packet packet(s, ew);
      packet.read();
   }
   catch (const Refuse &)
   {
      refused = true;
   }
   require(refused, "uncertified exponent cancellation refuses");
   ok(SCIPfree(&s));
}
static int observed;
static double sent;
static bool checkscale;
static bool restartcheck = false;
static bool newtreecheck = false;
static double installedbound;
static bool weakcheck = false, crosscheck = false, pseudocheck = false;
static double crossdelta = 1;
static double nativebound;
static SCIP_DECL_EVENTEXEC(seedNativeBound)
{
   SCIP_CALL(SCIPupdateLocalDualbound(scip, nativebound));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINITSOL(seedStart)
{
   SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, SCIPfindEventhdlr(scip, "native-bound"), nullptr,
                            nullptr));
   return startEvents(scip, eventhdlr);
}
static SCIP_DECL_EVENTEXITSOL(seedStop)
{
   SCIP_CALL(
       SCIPdropEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, SCIPfindEventhdlr(scip, "native-bound"), nullptr, -1));
   return stopEvents(scip, eventhdlr);
}
static SCIP_DECL_EVENTEXEC(observe)
{
   auto *d = reinterpret_cast<Data *>(SCIPeventhdlrGetData(SCIPfindEventhdlr(scip, "fractional-root")));
   if (SCIPgetDepth(scip) != 0)
      return SCIP_OKAY;
   require(SCIPgetStage(scip) == SCIP_STAGE_SOLVING, "solving-stage root only");
   require(d->published, "real publisher ran before observer");
   if (newtreecheck)
   {
      require(!d->acted && !d->caught, "new tree does not publish a ratio bound");
      require(SCIPgetLocalLowerbound(scip) < installedbound, "new tree does not inherit the old dual bound");
      ++observed;
      return SCIP_OKAY;
   }
   if (restartcheck && observed == 0)
      ok(SCIPrestartSolve(scip));
   if (weakcheck || crosscheck || pseudocheck)
   {
      require(!d->acted, "weak or crossing certificate does not act");
      if (weakcheck)
      {
         if (observed == 0)
            require(std::abs(SCIPgetLocalDualbound(scip) - nativebound) < 1e-7, "stronger native bound retained");
         require(d->caught == (observed == 0), "publication is attempted only in the first tree");
      }
      if (pseudocheck)
      {
         require(SCIPisGT(scip, SCIPgetPseudoObjval(scip), SCIPgetLocalLowerbound(scip)),
                 "domain bound has not yet been copied into the node");
         require(SCIPisGT(scip, SCIPtransformObj(scip, sent), SCIPgetLocalLowerbound(scip)),
                 "comparing only the node bound would submit the weak certificate");
      }
      ++observed;
      return SCIP_OKAY;
   }
   std::fprintf(stderr, "publication sent=%.17g seen=%.17g cutoff=%.17g\n", sent, SCIPgetLocalDualbound(scip),
                SCIPgetCutoffbound(scip));
   if (SCIPisInfinity(scip, std::abs(SCIPgetLocalDualbound(scip))))
      require(SCIPtransformObj(scip, sent) >= SCIPgetCutoffbound(scip) - 1e-8,
              "cutoff publication closes the current root");
   else
   {
      require(std::abs(SCIPgetLocalDualbound(scip) - sent) < 1e-7, "original units after publication");
      // The installed transformed bound is the largest binary64 at most the
      // exact transport of the original-unit bound.
      int sense = int(SCIPgetObjsense(scip));
      Q exact = (sense * q(sent) - sense * q(SCIPgetOrigObjoffset(scip))) / q(SCIPgetTransObjscale(scip)) -
                q(SCIPgetTransObjoffset(scip));
      double installed = SCIPgetLocalLowerbound(scip);
      require(q(installed) <= exact && q(std::nextafter(installed, INFINITY)) > exact,
              "installed transformed bound is outward and tight");
      installedbound = installed;
   }
   if (checkscale)
   {
      require(SCIPgetTransObjoffset(scip) != 0, "presolve offset exercised");
      require(SCIPgetTransObjscale(scip) != 1, "nonunit objective scale exercised");
   }
   ++observed;
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINITSOL(observeStart)
{
   ok(SCIPcatchEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, nullptr));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXITSOL(observeStop)
{
   ok(SCIPdropEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, -1));
   return SCIP_OKAY;
}
static void publication(bool maximize, int cutoff, bool restart = false, bool weak = false, bool cross = false,
                        bool pseudo = false, bool freeBeforeResume = false)
{
   SCIP *s = fresh();
   ok(SCIPcreateProbBasic(s, "publication"));
   ok(SCIPsetObjsense(s, maximize ? SCIP_OBJSENSE_MAXIMIZE : SCIP_OBJSENSE_MINIMIZE));
   ok(SCIPaddOrigObjoffset(s, 500));
   ok(SCIPsetHeuristics(s, SCIP_PARAMSETTING_OFF, TRUE));
   ok(SCIPsetSeparating(s, SCIP_PARAMSETTING_OFF, TRUE));
   ok(SCIPsetLongintParam(s, "limits/nodes", restart ? 2 : 1));
   if (restart)
      ok(SCIPsetIntParam(s, "presolving/maxrestarts", 1));
   std::vector<SCIP_VAR *> vs;
   std::vector<double> a, b;
   bool tiny = cutoff || pseudo;
   int n = tiny ? 3 : 30;
   for (int j = 0; j < n; ++j)
   {
      std::string name = "b" + std::to_string(j);
      double aa = tiny ? 1 : 20 + (7 * j) % 31;
      double bb = tiny ? 1 : 18 + (5 * j) % 29;
      addvar(s, name.c_str(), 0, 1, tiny ? 1 : 6 * (aa + (11 * j) % 13), SCIP_VARTYPE_BINARY);
      vs.push_back(SCIPfindVar(s, name.c_str()));
      a.push_back(aa);
      b.push_back(bb);
   }
   if (!tiny)
   {
      addvar(s, "fixed", 1, 1, 84, SCIP_VARTYPE_CONTINUOUS);
      ok(SCIPsetBoolParam(s, "misc/allowstrongdualreds", FALSE));
      ok(SCIPsetBoolParam(s, "misc/allowweakdualreds", FALSE));
   }
   else
      ok(SCIPsetPresolving(s, SCIP_PARAMSETTING_OFF, TRUE));
   for (int i = 0; i < (tiny ? 1 : 2); ++i)
   {
      SCIP_CONS *c;
      double edge = tiny ? 1.5 : i == 0 ? 300.5 : 280.5;
      ok(SCIPcreateConsBasicLinear(s, &c, i ? "b" : "a", n, vs.data(), i ? b.data() : a.data(),
                                   maximize ? -SCIPinfinity(s) : edge, maximize ? edge : SCIPinfinity(s)));
      ok(SCIPaddCons(s, c));
      ok(SCIPreleaseCons(s, &c));
   }
   if (cutoff == 1)
   {
      SCIP_SOL *sol;
      SCIP_Bool stored;
      ok(SCIPcreateOrigSol(s, &sol, nullptr));
      for (int j = 0; j < n; ++j)
         ok(SCIPsetSolVal(s, sol, vs[j], j < (maximize ? 1 : 2) ? 1 : 0));
      ok(SCIPaddSolFree(s, &sol, &stored));
      require(stored, "cutoff incumbent stored");
   }
   if (cutoff == 2)
      ok(SCIPsetObjlimit(s, 501.5));
   auto *d = reinterpret_cast<Data *>(SCIPpresolGetData(SCIPfindPresol(s, "fractional")));
   d->enabled = TRUE;
   d->ready = true;
   d->feastol = SCIPfeastol(s);
   d->attempted = true;
   restartcheck = restart;
   if (pseudo)
      sent = maximize ? 510 : 490;
   else
      sent = cutoff ? (maximize ? 501 : 502) : (maximize ? 4004 : 1004);
   d->bound = sent + (cross ? (maximize ? -crossdelta : crossdelta) : 0);
   weakcheck = weak;
   crosscheck = cross;
   pseudocheck = pseudo;
   if (weak)
   {
      nativebound = sent + (maximize ? -1 : 1);
      SCIP_EVENTHDLR *seed;
      ok(SCIPincludeEventhdlrBasic(s, &seed, "native-bound", "native bound before feature", seedNativeBound,
                                   nullptr));
      auto *feature = SCIPfindEventhdlr(s, "fractional-root");
      ok(SCIPsetEventhdlrInitsol(s, feature, seedStart));
      ok(SCIPsetEventhdlrExitsol(s, feature, seedStop));
   }
   // This test owns the independently supplied bound; recognition tests above
   // exercise the certificate. Do not recompute it in presolve here.
   ok(SCIPsetPresolInit(s, SCIPfindPresol(s, "fractional"), nullptr));
   ok(SCIPsetPresolInitpre(s, SCIPfindPresol(s, "fractional"), nullptr));
   SCIP_EVENTHDLR *h;
   ok(SCIPincludeEventhdlrBasic(s, &h, "observer", "publication observer", observe, nullptr));
   ok(SCIPsetEventhdlrInitsol(s, h, observeStart));
   ok(SCIPsetEventhdlrExitsol(s, h, observeStop));
   observed = 0;
   checkscale = !tiny;
   ok(SCIPsolve(s));
   require(observed == (restart && weak ? 2 : 1) && d->published, "expected root focus events");
   if (restart && weak)
   {
      require(SCIPgetNRuns(s) == 2 && !d->acted && SCIPgetNAdoptionChecks(s) == 0,
              "a weak bound neither blocks the restart nor registers an adoption check");
   }
   else if (restart && freeBeforeResume)
   {
      require(d->acted && SCIPgetNRuns(s) == 1 && SCIPgetStatus(s) == SCIP_STATUS_NODELIMIT,
              "restart requested at the root was suppressed");
      ok(SCIPfreeSolve(s, FALSE));
      require(SCIPgetStage(s) == SCIP_STAGE_TRANSFORMED && !s->fractionalboundactive,
              "explicit teardown removed the tree and ratio bound");
      newtreecheck = true;
      ok(SCIPsolve(s));
      require(observed == 2 && !d->acted, "solve after teardown focuses a new root without publication");
      newtreecheck = false;
   }
   else if (restart)
   {
      require(d->acted && SCIPgetNRuns(s) == 1 && SCIPgetStatus(s) == SCIP_STATUS_NODELIMIT,
              "restart requested at the root was suppressed");
      double rootbound = SCIPnodeGetLowerbound(SCIPgetRootNode(s));
      ok(SCIPrestartSolve(s));
      ok(SCIPsetLongintParam(s, "limits/nodes", 3));
      ok(SCIPsolve(s));
      require(SCIPgetNRuns(s) == 1 && d->acted && SCIPgetStatus(s) == SCIP_STATUS_NODELIMIT,
              "resume keeps the original tree with the bound active");
      require(rootbound >= installedbound && SCIPnodeGetLowerbound(SCIPgetRootNode(s)) == rootbound,
              "resume keeps the root bound");
      ok(SCIPfreeSolve(s, TRUE));
      require(SCIPgetStage(s) == SCIP_STAGE_TRANSFORMED && !s->fractionalboundactive &&
                 SCIPgetNAdoptionChecks(s) == 1,
              "explicit restart frees the tree and keeps the adoption check");
      newtreecheck = true;
      ok(SCIPsolve(s));
      require(observed == 2 && !d->acted, "explicit restart focuses a new root without publication");
      newtreecheck = false;
   }
   else if (!weak && !cross && !pseudo && !cutoff)
   {
      require(d->acted && s->fractionalboundactive && SCIPgetNAdoptionChecks(s) == 1,
              "the published bound has an adoption check");
      ok(SCIPfreeSolve(s, FALSE));
      require(!s->fractionalboundactive && SCIPgetNAdoptionChecks(s) == 1,
              "the adoption check outlives the tree");
      ok(SCIPfreeTransform(s));
      require(SCIPgetNAdoptionChecks(s) == 0, "freeing the transformed problem removes the adoption check");
   }
   restartcheck = false;
   weakcheck = crosscheck = pseudocheck = false;
   if (cutoff)
      require(SCIPgetStatus(s) == SCIP_STATUS_OPTIMAL || SCIPgetStatus(s) == SCIP_STATUS_INFEASIBLE,
              "at/beyond cutoff closes through SCIP");
   ok(SCIPfree(&s));
}
static constexpr double largeOffset = 0x1p53;
// Offer the true optimum at the root, after the bound was installed.
static SCIP_DECL_HEUREXEC(offerOptimum)
{
   *result = SCIP_DIDNOTRUN;
   if (SCIPgetDepth(scip) != 0)
      return SCIP_OKAY;
   bool maximize = SCIPgetObjsense(scip) == SCIP_OBJSENSE_MAXIMIZE;
   SCIP_SOL *sol;
   SCIP_Bool stored = FALSE;
   bool rounded = SCIPgetOrigObjoffset(scip) == largeOffset;
   if (rounded)
      SCIP_CALL(SCIPcreateSol(scip, &sol, heur));
   else
      SCIP_CALL(SCIPcreateOrigSol(scip, &sol, heur));
   for (int j = 0; j < (maximize ? 1 : 2); ++j)
   {
      SCIP_VAR *var = SCIPfindVar(scip, ("b" + std::to_string(j)).c_str());
      if (rounded)
         SCIP_CALL(SCIPgetTransformedVar(scip, var, &var));
      SCIP_CALL(SCIPsetSolVal(scip, sol, var, 1));
   }
   if (rounded)
   {
      require(SCIPgetLocalLowerbound(scip) == 4 && SCIPgetSolTransObj(scip, sol) == 3,
              "later solution is below the installed transformed bound");
      require(SCIPgetSolOrigObj(scip, sol) == largeOffset + 4,
              "the original-unit objective rounds to the certified bound");
   }
   SCIP_CALL(SCIPtrySolFree(scip, &sol, FALSE, FALSE, TRUE, TRUE, TRUE, &stored));
   *result = stored ? SCIP_FOUNDSOL : SCIP_DIDNOTFIND;
   return SCIP_OKAY;
}
// A bound installed with no incumbent, later contradicted by an incumbent,
// is reported as a contract failure and stops the solve.
static void laterIncumbent(bool maximize, bool rounded = false)
{
   SCIP *s = fresh();
   ok(SCIPcreateProbBasic(s, "later incumbent"));
   ok(SCIPsetObjsense(s, maximize ? SCIP_OBJSENSE_MAXIMIZE : SCIP_OBJSENSE_MINIMIZE));
   ok(SCIPaddOrigObjoffset(s, rounded ? largeOffset : 500));
   ok(SCIPsetHeuristics(s, SCIP_PARAMSETTING_OFF, TRUE));
   ok(SCIPsetSeparating(s, SCIP_PARAMSETTING_OFF, TRUE));
   ok(SCIPsetPresolving(s, SCIP_PARAMSETTING_OFF, TRUE));
   if (rounded)
      // Let the candidate reach the audit before the injected bound propagates.
      ok(SCIPsetIntParam(s, "propagating/maxroundsroot", 0));
   ok(SCIPsetIntParam(s, "display/verblevel", 0));
   std::vector<SCIP_VAR *> vs;
   std::vector<double> a(3, 1);
   for (int j = 0; j < 3; ++j)
   {
      std::string name = "b" + std::to_string(j);
      addvar(s, name.c_str(), 0, 1, rounded && j > 0 ? 2 : 1, SCIP_VARTYPE_BINARY);
      vs.push_back(SCIPfindVar(s, name.c_str()));
   }
   SCIP_CONS *c;
   ok(SCIPcreateConsBasicLinear(s, &c, "a", 3, vs.data(), a.data(), maximize ? -SCIPinfinity(s) : 1.5,
                                maximize ? 1.5 : SCIPinfinity(s)));
   ok(SCIPaddCons(s, c));
   ok(SCIPreleaseCons(s, &c));
   auto *d = reinterpret_cast<Data *>(SCIPpresolGetData(SCIPfindPresol(s, "fractional")));
   d->enabled = TRUE;
   d->ready = true;
   d->feastol = SCIPfeastol(s);
   d->attempted = true;
   d->bound = rounded ? largeOffset + 4 : (maximize ? 500.5 : 503);
   ok(SCIPsetPresolInit(s, SCIPfindPresol(s, "fractional"), nullptr));
   ok(SCIPsetPresolInitpre(s, SCIPfindPresol(s, "fractional"), nullptr));
   SCIP_HEUR *heur;
   ok(SCIPincludeHeurBasic(s, &heur, "offer-optimum", "test incumbent after publication", 'o', 1000000, 1, 0, -1,
                           SCIP_HEURTIMING_BEFORENODE, FALSE, offerOptimum, nullptr));
   SCIPsetMessagehdlrQuiet(s, TRUE);
   require(SCIPsolve(s) == SCIP_INVALIDDATA && d->published && d->failures == 1,
           "later incumbent below bound is a contract failure");
   require(SCIPgetStatus(s) == SCIP_STATUS_UNKNOWN, "a failed audit leaves the solve inconclusive");
   require(SCIPgetBestSol(s) != nullptr && SCIPgetSolTransObj(s, SCIPgetBestSol(s)) < d->transformed,
           "the crossing incumbent remains stored");
   require(SCIPsolve(s) == SCIP_INVALIDDATA && d->failures == 1, "a failed audit prevents resuming the solve");
   ok(SCIPfree(&s));
}
// The row 2u - 2v <= 0 is presolved to u - v <= 0, whose check accepts
// u - v <= 1e-6, while the original check accepts only 5e-7. The objective
// 500 + b0 + b1 + b2 + 1000 (v - u) is at least 502 - 5e-4 on every point the
// original checks accept, so the bound 502 - 6e-4 stands for a paid bound on
// the original model. The point b0 = b1 = 1, u = 9e-7, v = 0 passes the
// presolved checks with objective 502 - 9e-4. Offered after the bound is
// installed, it must not be stored; stored, it would be a contract failure.
static bool presolvedoffered = false;
static SCIP_Bool presolvedaccepted = FALSE, originalaccepted = TRUE, presolvedstored = TRUE;
static SCIP_SOL *presolvedOnlySolution(SCIP *scip, SCIP_HEUR *heur, int nbinaries)
{
   SCIP_VAR *u, *v;
   ok(SCIPgetTransformedVar(scip, SCIPfindVar(scip, "u"), &u));
   ok(SCIPgetTransformedVar(scip, SCIPfindVar(scip, "v"), &v));
   require(SCIPvarIsActive(u) && SCIPvarIsActive(v), "row variables stay active");
   // Premise: presolve divided the stored row by 2.
   int normalized = 0;
   for (int i = 0; i < SCIPgetNConss(scip); ++i)
   {
      SCIP_CONS *c = SCIPgetConss(scip)[i];
      if (std::string(SCIPconshdlrGetName(SCIPconsGetHdlr(c))) != "linear" || SCIPgetNVarsLinear(scip, c) != 2)
         continue;
      SCIP_VAR **vars = SCIPgetVarsLinear(scip, c);
      if ((vars[0] == u && vars[1] == v) || (vars[0] == v && vars[1] == u))
      {
         require(std::fabs(SCIPgetValsLinear(scip, c)[0]) == 1 && std::fabs(SCIPgetValsLinear(scip, c)[1]) == 1 &&
                     SCIPgetRhsLinear(scip, c) == 0,
                 "row divided by 2");
         ++normalized;
      }
   }
   require(normalized == 1, "presolved row found");
   SCIP_SOL *sol;
   ok(SCIPcreateSol(scip, &sol, heur));
   for (int j = 0; j < nbinaries; ++j)
   {
      SCIP_VAR *b;
      ok(SCIPgetTransformedVar(scip, SCIPfindVar(scip, ("b" + std::to_string(j)).c_str()), &b));
      ok(SCIPsetSolVal(scip, sol, b, 1));
   }
   ok(SCIPsetSolVal(scip, sol, u, 9e-7));
   ok(SCIPcheckSol(scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &presolvedaccepted));
   ok(SCIPcheckSolOrig(scip, sol, &originalaccepted, FALSE, TRUE));
   require(presolvedaccepted && !originalaccepted, "point passes presolved checks only");
   return sol;
}
static SCIP_DECL_HEUREXEC(offerPresolvedOnly)
{
   *result = SCIP_DIDNOTRUN;
   if (SCIPgetDepth(scip) != 0 || presolvedoffered)
      return SCIP_OKAY;
   presolvedoffered = true;
   SCIP_SOL *sol = presolvedOnlySolution(scip, heur, 2);
   SCIP_CALL(SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &presolvedstored));
   *result = presolvedstored ? SCIP_FOUNDSOL : SCIP_DIDNOTFIND;
   return SCIP_OKAY;
}
static void presolvedOnlyPoint(bool storedBeforePublication)
{
   SCIP *s = fresh();
   ok(SCIPcreateProbBasic(s, "presolved only"));
   ok(SCIPaddOrigObjoffset(s, 500));
   ok(SCIPsetHeuristics(s, SCIP_PARAMSETTING_OFF, TRUE));
   ok(SCIPsetSeparating(s, SCIP_PARAMSETTING_OFF, TRUE));
   // Only the linear handler presolves, without aggregation or dual
   // reductions, so the row is normalized and its variables stay active.
   ok(SCIPsetPresolving(s, SCIP_PARAMSETTING_OFF, TRUE));
   ok(SCIPsetIntParam(s, "presolving/maxrounds", 1));
   ok(SCIPsetIntParam(s, "constraints/linear/maxprerounds", 1));
   ok(SCIPsetBoolParam(s, "constraints/linear/aggregatevariables", FALSE));
   ok(SCIPsetBoolParam(s, "constraints/linear/dualpresolving", FALSE));
   ok(SCIPsetBoolParam(s, "misc/allowstrongdualreds", FALSE));
   ok(SCIPsetBoolParam(s, "misc/allowweakdualreds", FALSE));
   ok(SCIPsetBoolParam(s, "presolving/donotaggr", TRUE));
   ok(SCIPsetBoolParam(s, "presolving/donotmultaggr", TRUE));
   std::vector<SCIP_VAR *> vs;
   std::vector<double> a(3, 1);
   for (int j = 0; j < 3; ++j)
   {
      std::string name = "b" + std::to_string(j);
      addvar(s, name.c_str(), 0, 1, 1, SCIP_VARTYPE_BINARY);
      vs.push_back(SCIPfindVar(s, name.c_str()));
   }
   addvar(s, "u", 0, 1, -1000, SCIP_VARTYPE_CONTINUOUS);
   addvar(s, "v", 0, 1, 1000, SCIP_VARTYPE_CONTINUOUS);
   SCIP_CONS *c;
   ok(SCIPcreateConsBasicLinear(s, &c, "a", 3, vs.data(), a.data(), 1.5, SCIPinfinity(s)));
   ok(SCIPaddCons(s, c));
   ok(SCIPreleaseCons(s, &c));
   SCIP_VAR *uv[2] = {SCIPfindVar(s, "u"), SCIPfindVar(s, "v")};
   double twice[2] = {2, -2};
   ok(SCIPcreateConsBasicLinear(s, &c, "scaled", 2, uv, twice, -SCIPinfinity(s), 0));
   ok(SCIPaddCons(s, c));
   ok(SCIPreleaseCons(s, &c));
   auto *d = reinterpret_cast<Data *>(SCIPpresolGetData(SCIPfindPresol(s, "fractional")));
   d->enabled = TRUE;
   d->ready = true;
   d->feastol = SCIPfeastol(s);
   d->attempted = true;
   d->bound = 502 - 6e-4;
   ok(SCIPsetPresolInit(s, SCIPfindPresol(s, "fractional"), nullptr));
   ok(SCIPsetPresolInitpre(s, SCIPfindPresol(s, "fractional"), nullptr));
   if (storedBeforePublication)
   {
      ok(SCIPpresolve(s));
      SCIP_SOL *sol = presolvedOnlySolution(s, nullptr, 3);
      double internal;
      require(SCIPpaidBoundTransport(s, q(d->bound), &internal), "test bound transports");
      SCIP_Bool stored;
      ok(SCIPaddSolFree(s, &sol, &stored));
      require(stored && SCIPpaidBoundIncumbentsCompatible(s, internal, q(d->bound)),
              "stored presolved-only point passes the objective comparisons");
   }
   else
   {
      SCIP_HEUR *heur;
      ok(SCIPincludeHeurBasic(s, &heur, "presolved-only", "presolved-only point after publication", 'p',
                              1000000, 1, 0, -1, SCIP_HEURTIMING_BEFORENODE, FALSE, offerPresolvedOnly, nullptr));
   }
   SCIPsetMessagehdlrQuiet(s, TRUE);
   ok(SCIPsolve(s));
   require(d->published && d->acted != storedBeforePublication && d->failures == 0,
           "a stored presolved-only point prevents publication");
   if (!storedBeforePublication)
      require(presolvedoffered && !presolvedstored, "presolved-only point refused after publication");
   require(SCIPgetStatus(s) == SCIP_STATUS_OPTIMAL && SCIPgetPrimalbound(s) >= d->bound, "optimal above the bound");
   ok(SCIPfree(&s));
}
static void resetBetweenProblems()
{
   SCIP *s = fresh();
   ok(SCIPsetBoolParam(s, "presolving/fractional/enabled", FALSE));
   ok(SCIPcreateProbBasic(s, "next problem"));
   ok(SCIPsetPresolving(s, SCIP_PARAMSETTING_OFF, TRUE));
   ok(SCIPsetHeuristics(s, SCIP_PARAMSETTING_OFF, TRUE));
   ok(SCIPsetSeparating(s, SCIP_PARAMSETTING_OFF, TRUE));
   ok(SCIPsetLongintParam(s, "limits/nodes", 1));
   for (int i = 0; i < 3; ++i)
      addvar(s, ("x" + std::to_string(i)).c_str(), 0, 1, 1, SCIP_VARTYPE_BINARY);
   SCIP_CONS *c;
   double coefs[] = {1, 1, 1};
   ok(SCIPcreateConsBasicLinear(s, &c, "sum", 3, SCIPgetOrigVars(s), coefs, 1.5, SCIPinfinity(s)));
   ok(SCIPaddCons(s, c));
   ok(SCIPreleaseCons(s, &c));
   auto *d = reinterpret_cast<Data *>(SCIPpresolGetData(SCIPfindPresol(s, "fractional")));
   // Simulate a previous problem that prepared but never published its bound.
   d->ready = true;
   d->feastol = SCIPfeastol(s);
   d->attempted = true;
   d->bound = 9999;
   ok(SCIPpresolve(s));
   require(!d->ready && !d->attempted, "off transform clears previous certificate");
   ok(SCIPsetBoolParam(s, "presolving/fractional/enabled", TRUE));
   ok(SCIPsolve(s));
   require(!d->published && SCIPgetStatus(s) != SCIP_STATUS_INFEASIBLE, "no stale publication");
   ok(SCIPfree(&s));
}
static void sharedProductionCoordinate()
{
   SCIP *s = fresh();
   ok(SCIPcreateProbBasic(s, "shared production coordinate"));
   addvar(s, "n", 1, 2, 0, SCIP_VARTYPE_CONTINUOUS);
   addvar(s, "z", -SCIPinfinity(s), SCIPinfinity(s), 1, SCIP_VARTYPE_CONTINUOUS);
   nonlinear(s, "objective", "(1-<n>*(1-exp(-<n>/<n>)))/(1+<n>)-<z>", -SCIPinfinity(s), 0);
   Work w{0, 0, Clock::now() + std::chrono::seconds(20)};
   Packet p(s, w);
   p.read();
   require(bound(p) <= q((1 - 2 * (1 - std::exp(-1.0))) / 3), "shared t/n tangent is valid");
   ok(SCIPfree(&s));
}
static void fixedObjectiveConstantImport()
{
   for (const char *name : {"fractional_carrier_offset_min.nl", "fractional_carrier_offset_max.nl"})
   {
      SCIP *s = fresh();
      std::string path = std::string(FRACTIONAL_TEST_DATA) + "/" + name;
      ok(SCIPreadProb(s, path.c_str(), nullptr));
      int objectives = 0;
      for (int j = 0; j < SCIPgetNOrigVars(s); ++j)
         objectives += SCIPvarGetObj(SCIPgetOrigVars(s)[j]) != 0;
      require(objectives == 2, "reader stored objective constant as a fixed variable");
      Work w{0, 0, Clock::now() + std::chrono::seconds(20)};
      bool refused = false;
      try
      {
         Packet p(s, w);
         p.read();
      }
      catch (const Refuse &)
      {
         refused = true;
      }
      require(refused, "fixed-variable objective constant import refuses");
      ok(SCIPfree(&s));
   }
}
int main()
{
   try
   {
      residuals();
      carriers();
      imported();
      refusesReoptimization();
      acceptedPremise(false);
      acceptedPremise(true);
      cancellation();
      sharedProductionCoordinate();
      fixedObjectiveConstantImport();
      publication(false, 0, false, true);
      publication(true, 0, false, true);
      publication(false, 0, false, false, false, true);
      publication(true, 0, false, false, false, true);
      publication(false, 1, false, false, true);
      publication(true, 1, false, false, true);
      // A crossing below SCIP's epsilon is still refused: exact comparison.
      crossdelta = 0x1p-32;
      publication(false, 1, false, false, true);
      publication(true, 1, false, false, true);
      crossdelta = 1;
      laterIncumbent(false);
      laterIncumbent(true);
      laterIncumbent(false, true);
      presolvedOnlyPoint(false);
      presolvedOnlyPoint(true);
      publication(false, 0, true);
      publication(true, 0, true);
      publication(false, 0, true, false, false, false, true);
      publication(false, 0, true, true);
      resetBetweenProblems();
      for (bool m : {false, true})
         for (int c = 0; c < 3; ++c)
            publication(m, c);
   }
   catch (const Refuse &e)
   {
      std::fprintf(stderr, "unexpected refusal at %d\n", e.line);
      return 1;
   }
   std::puts("PASS: carriers, .nl imports, accepted premises, original units, root cutoff publication");
   return 0;
}
