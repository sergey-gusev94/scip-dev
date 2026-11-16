/* Standalone certificate regressions; also runs without Criterion or GMP.
 * Includes the owner to exercise the envelope and a forced root restart.
 * CMake: -DSHARED=OFF; build unittest-optionzonotopes and run ctest -R optionzonotopes. */
#include "scip/sepa_optionzonotopes.cpp"
#include <iostream>

static void
require (bool value, const char *message)
{
   if (!value)
      throw std::runtime_error (message);
}

static void
row (SCIP *scip, const std::vector<SCIP_VAR *> &vars, const std::vector<double> &vals, double lhs, double rhs)
{
   SCIP_CONS *cons = nullptr;
   checked (SCIPcreateConsBasicLinear (scip, &cons, "premise", vars.size (),
                                       const_cast<SCIP_VAR **> (vars.data ()),
                                       const_cast<double *> (vals.data ()), lhs, rhs));
   checked (SCIPaddCons (scip, cons));
   checked (SCIPreleaseCons (scip, &cons));
}

struct Fixture
{
   SCIP *scip = nullptr;
   std::vector<SCIP_VAR *> vars;
   Data data;
   Fixture (bool clipping = false, bool shared = false, double scale = 1., bool search = false,
            bool cancelled = false)
   {
      checked (SCIPcreate (&scip));
      checked (SCIPincludeDefaultPlugins (scip));
      checked (SCIPsetIntParam (scip, "display/verblevel", 0));
      checked (SCIPcreateProbBasic (scip, "certificate"));
      int n = shared ? 5 : 4;
      for (int i = 0; i < n; ++i)
      {
         SCIP_VAR *v = nullptr;
         bool binary = i >= n - 2;
         checked (SCIPcreateVarBasic (scip, &v, ("v" + std::to_string (i)).c_str (), 0.,
                                      binary     ? 1.
                                      : clipping ? 1e19
                                      : shared   ? 1.
                                      : i == 0   ? 10.
                                                 : 20.,
                                      0., binary ? SCIP_VARTYPE_BINARY : SCIP_VARTYPE_CONTINUOUS));
         checked (SCIPaddVar (scip, v));
         vars.push_back (v);
      }
      double inf = SCIPinfinity (scip);
      auto x = vars[0], z = vars[1], a = vars[n - 2], b = vars[n - 1];
      row (scip, { a, b }, { scale, scale }, scale, scale);
      if (shared)
      {
         // sol1's norm-infinity counterexample: the true capacity is linear.
         auto w = x, u = z, v = vars[2];
         row (scip, { v, a }, { 1, 1 }, -inf, 1);
         row (scip, { u, b }, { 1, 1 }, -inf, 1);
         row (scip, { w, u, a }, { 1, 1, 1 }, -inf, 2);
         row (scip, { w, v, b }, { 1, 1, 1 }, -inf, 2);
      }
      else
      {
         double c = clipping ? 1e12 : 1.;
         double M = clipping ? double (1e20 * (1. - 5e-7)) : 40.;
         if (clipping)
         {
            row (scip, { x }, { c }, -inf, M);
            row (scip, { z }, { c }, -inf, M);
         }
         for (int k = 0; k < 2; ++k)
            for (int sign : { 1, -1 })
               row (scip, { x, z, k == 0 ? a : b }, { -sign * c * (k + 1), sign * c, M }, -inf, M);
      }
      if (search)
      {
         SCIP_VAR *u = nullptr;
         SCIP_VAR *v = nullptr;
         checked (SCIPcreateVarBasic (scip, &u, "u", 0, 1, 10, SCIP_VARTYPE_BINARY));
         checked (SCIPcreateVarBasic (scip, &v, "v", 0, 1, 10, SCIP_VARTYPE_BINARY));
         checked (SCIPaddVar (scip, u));
         checked (SCIPaddVar (scip, v));
         vars.push_back (u);
         vars.push_back (v);
         row (scip, { b, u }, { 1, 1 }, -inf, 1);
         row (scip, { u, v }, { 1, 1 }, -inf, 1);
         row (scip, { v, b }, { 1, 1 }, -inf, 1);
         checked (SCIPchgVarObj (scip, x, -1));
         checked (SCIPchgVarObj (scip, z, 1));
         checked (SCIPsetObjsense (scip, SCIP_OBJSENSE_MAXIMIZE));
      }
      if (cancelled)
      {
         SCIP_VAR *nuisance = nullptr;
         SCIP_VAR *complement = nullptr;
         checked (SCIPcreateVarBasic (scip, &nuisance, "nuisance", 0, 1, 0, SCIP_VARTYPE_BINARY));
         checked (SCIPaddVar (scip, nuisance));
         vars.push_back (nuisance);
         checked (SCIPgetNegatedVar (scip, nuisance, &complement));
         row (scip, { x, nuisance, complement }, { 1, 1, 1 }, -inf, 100);
      }
      if (!search)
      {
         checked (SCIPtransformProb (scip));
         capture (scip, data);
      }
   }
   ~Fixture ()
   {
      for (auto *&v : data.vars)
         SCIPreleaseVar (scip, &v);
      for (auto *&v : vars)
         SCIPreleaseVar (scip, &v);
      SCIPfree (&scip);
   }
   bool
   accepted (const std::vector<double> &point)
   {
      SCIP_SOL *sol = nullptr;
      SCIP_Bool feasible = FALSE;
      checked (SCIPcreateOrigSol (scip, &sol, nullptr));
      for (size_t i = 0; i < vars.size (); ++i)
         checked (SCIPsetSolVal (scip, sol, vars[i], point[i]));
      checked (SCIPcheckSolOrig (scip, sol, &feasible, FALSE, TRUE));
      checked (SCIPfreeSol (scip, &sol));
      return feasible;
   }
   std::vector<Cut>
   cuts ()
   {
      auto rows = nativeRows (scip, data.work);
      std::vector<Cut> all;
      for (auto &comp : data.comps)
      {
         auto cuts = certify (scip, data, comp, rows);
         all.insert (all.end (), cuts.begin (), cuts.end ());
      }
      return all;
   }
   Q
   activity (const Cut &cut, const std::vector<double> &point)
   {
      std::map<SCIP_VAR *, Q> values;
      for (size_t i = 0; i < vars.size (); ++i)
      {
         SCIP_VAR *t = nullptr;
         checked (SCIPgetTransformedVar (scip, vars[i], &t));
         values[t] = exact (point[i]);
      }
      Q v = 0;
      for (auto &kv : cut.a)
         v += exact (kv.second) * values.at (kv.first);
      return v;
   }
};

struct Lifetime
{
   int oldRun = -1;
   int oldMax = 0;
   bool requested = false, sawNext = false, sawNextRows = false;
};
SCIP_DECL_EVENTEXEC (checkLifetime)
{
   auto *d = reinterpret_cast<Lifetime *> (SCIPeventhdlrGetData (eventhdlr));
   bool own = false;
   for (int j = 0; j < SCIPgetNLPRows (scip); ++j)
   {
      auto *r = SCIPgetLPRows (scip)[j];
      if (std::strncmp (SCIProwGetName (r), "optionzonotope_", 15) != 0)
         continue;
      require (SCIProwIsLocal (r), "published row stays root-local");
      if (d->requested && SCIPgetNRuns (scip) != d->oldRun)
         require (std::stoi (std::string (SCIProwGetName (r)).substr (15)) > d->oldMax,
                  "old row survived the restart");
      own = true;
   }
   int run = SCIPgetNRuns (scip);
   if (d->requested && run != d->oldRun)
   {
      d->sawNext = true;
      d->sawNextRows |= own;
   }
   if (own && !d->requested)
   {
      d->requested = true;
      d->oldRun = run;
      d->oldMax
          = reinterpret_cast<Data *> (SCIPsepaGetData (SCIPfindSepa (scip, "optionzonotopes")))->offered;
      SCIP_CALL (SCIPrestartSolve (scip));
      SCIP_CALL (SCIPinterruptSolve (scip));
   }
   return SCIP_OKAY;
}

int
main ()
{
   try
   {
      require (exact (.1) == Q (Z ("3602879701896397")) / Q (Z ("36028797018963968")),
               "exact dyadic arithmetic");
      for (Q v : Vec{ Q (1) / 3, Q (-1) / 3, Q (1) / Q (Z (1) << 1075) })
         require (Q (up (v)) >= v, "independently checked outward conversion");
      Work work;
      Mat inv;
      require (!invert ({ { 1, 2 }, { 2, 4 } }, inv, work), "singular basis");
      bool unbounded = false;
      try
      {
         checkBounded ({ { -1, 0 }, { 0, -1 } }, { 0, 0 }, { { 0, 0 } }, 2, work);
      }
      catch (const Refusal &)
      {
         unbounded = true;
      }
      require (unbounded, "a vertex list is not a compactness certificate");
      Fixture ordinary;
      for (SCIP_Bool enabled : { FALSE, TRUE })
      {
         checked (SCIPsetBoolParam (ordinary.scip, "constraints/optionzonotopes/enabled", enabled));
         SCIP *copy = nullptr;
         SCIP_Bool valid = FALSE;
         checked (SCIPcreate (&copy));
         checked (SCIPcopyOrig (ordinary.scip, copy, nullptr, nullptr, "copy", TRUE, FALSE, FALSE, &valid));
         require (valid, "an empty capture handler must not invalidate problem copies");
         checked (SCIPfree (&copy));
      }
      checked (SCIPsetBoolParam (ordinary.scip, "constraints/optionzonotopes/enabled", FALSE));
      require (!ordinary.data.comps.empty (), "native capture");
      auto cuts = ordinary.cuts ();
      require (!cuts.empty (), "native certificate activation");
      std::vector<double> near = { 2., 2. + 5e-7, 1. - 2e-7, 2e-7 };
      require (ordinary.accepted (near), "native near-tolerance point is accepted");
      bool excludes = false;
      for (auto &c : cuts)
      {
         require (c.a.size () >= 2, "no single-column bound publication");
         require (ordinary.activity (c, near) <= exact (c.rhs), "accepted point containment");
         excludes |= ordinary.activity (c, { 0, 10, .5, .5 }) > exact (c.rhs);
      }
      require (excludes, "joint hull improves the source relaxation");
      Fixture cancellation (false, false, 1., false, true);
      auto current = nativeRows (cancellation.scip, cancellation.data.work);
      for (auto &r : current)
         for (auto &kv : r.form.mag)
            require (r.form.a.count (kv.first) > 0, "no hidden cancelled nuisance column in a premise");
      require (!cancellation.cuts ().empty (),
               "cancellation refuses its row without losing independent certificates");
      Fixture shared (false, true);
      bool normExcluded = false;
      for (auto &c : shared.cuts ())
         normExcluded |= shared.activity (c, { .5, .5, .5, .5, .5 }) > exact (c.rhs);
      require (normExcluded, "nonlinear psi counterexample");
      Fixture clipping (true);
      require (clipping.accepted ({ 1e19, 1e19, 1, 0 }),
               "native clamped-activity counterexample is accepted");
      bool refused = false;
      try
      {
         clipping.cuts ();
      }
      catch (const Refusal &e)
      {
         refused = std::string (e.what ()) == "clipped premise";
      }
      require (refused, "independent box must refuse clipped premises");
      Fixture scaled (false, false, 1e-12);
      bool ambiguous = scaled.data.comps.empty ();
      try
      {
         ambiguous |= scaled.cuts ().empty ();
      }
      catch (const Refusal &e)
      {
         ambiguous = std::string (e.what ()) == "partition acceptance envelope";
      }
      require (ambiguous, "loosely scaled partition refusal");
      Work empty;
      empty.left = 0;
      bool exhausted = false;
      try
      {
         empty.charge ();
      }
      catch (const Refusal &)
      {
         exhausted = true;
      }
      require (exhausted, "counted work refusal");
      Fixture lifetime (false, false, 1., true);
      Lifetime seen;
      checked (SCIPsetBoolParam (lifetime.scip, "constraints/optionzonotopes/enabled", TRUE));
      checked (SCIPsetPresolving (lifetime.scip, SCIP_PARAMSETTING_OFF, TRUE));
      checked (SCIPsetHeuristics (lifetime.scip, SCIP_PARAMSETTING_OFF, TRUE));
      checked (SCIPsetSeparating (lifetime.scip, SCIP_PARAMSETTING_OFF, TRUE));
      checked (SCIPsetIntParam (lifetime.scip, "separating/optionzonotopes/freq", 0));
      checked (SCIPsetLongintParam (lifetime.scip, "limits/totalnodes", 200));
      checked (SCIPsetIntParam (lifetime.scip, "branching/mostinf/priority", 100000000));
      SCIP_EVENTHDLR *event = nullptr;
      checked (SCIPincludeEventhdlrBasic (lifetime.scip, &event, "lifetime-test", "root-local cut lifetime",
                                          checkLifetime, reinterpret_cast<SCIP_EVENTHDLRDATA *> (&seen)));
      checked (SCIPtransformProb (lifetime.scip));
      checked (SCIPcatchEvent (lifetime.scip, SCIP_EVENTTYPE_LPSOLVED, event, nullptr, nullptr));
      checked (SCIPsolve (lifetime.scip));
      if (SCIPgetStatus (lifetime.scip) == SCIP_STATUS_USERINTERRUPT)
         checked (SCIPsolve (lifetime.scip));
      auto *sep = SCIPfindSepa (lifetime.scip, "optionzonotopes");
      auto *state = reinterpret_cast<Data *> (SCIPsepaGetData (sep));
      require (seen.requested && seen.sawNext && seen.sawNextRows && state->snapshots >= 2,
               "restart recertification");
      require (SCIPsepaGetNCutsAddedViaPool (sep) == 0, "no cut-pool insertion");
      std::cout << "optionzonotopes: all certificate regressions passed\n";
      return 0;
   }
   catch (const std::exception &e)
   {
      std::cerr << e.what () << '\n';
      return 1;
   }
}
