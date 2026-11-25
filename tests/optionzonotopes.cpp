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
            bool cancelled = false, bool nulloption = false, bool indicator = false)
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
      row (scip, { a, b }, { scale, scale }, nulloption ? -inf : scale, scale);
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
      if (indicator)
         row (scip, { x, a }, { 1., -4. }, -inf, 3.);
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

// Check the serialization contract at exact envelope vertices, with no
// interior margin. The lifted hull also permits independent selector errors;
// its literal evaluation interval must fit inside the stored side.
static void
checkExactEnvelopeRounding (bool nulloption, bool sharedColumn = false)
{
   Fixture f (false, false, 1., false, false, nulloption, true);
   Component comp = f.data.comps.at (0);
   if (nulloption)
   {
      // Separate the explicit and null support scales so their subtraction
      // exercises rounding even when the premise envelope gets wider.
      SCIP_VAR *x = nullptr, *a = nullptr;
      checked (SCIPgetTransformedVar (f.scip, f.vars[0], &x));
      checked (SCIPgetTransformedVar (f.scip, f.vars[2], &a));
      row (f.scip, { x, a }, { 1., -4. }, -SCIPinfinity (f.scip), .03127);
   }
   // Presolve may map a captured continuous flow to a current selector.
   // Reuse that current column to test coefficient combination independently
   // of the presolver's choice of an aggregation representative.
   if (sharedColumn)
      comp.B[0] = comp.G[0];
   comp.normals = { { Q (1) / 3, Q (1) / 7 }, { Q (-17) / 13, Q (1) / 11 },
                    { Q (5) / 19, Q (-7) / 3 }, { Q (-1) / 7, Q (-1) / 3 } };
   if (sharedColumn)
   {
      comp.normals.resize (1); // compare the same cold LP proposal in this case
      if (nulloption)
         comp.normals[0][1] = Q (1) / 1021;
   }
   // This is a serialization test, independent of the admission-depth test.
   comp.comparison = { { 1000000, 1000000 }, { -1000000, -1000000 },
                       { -1000000, 1000000 }, { 1000000, -1000000 } };
   Work oracle;
   oracle.left = 100000000;
   auto snapshot = nativeRows (f.scip, oracle);
   std::vector<Form> flow, selectors;
   for (int i : comp.B)
      flow.push_back (expand (f.scip, f.data.vars[i], oracle));
   for (int i : comp.G)
      selectors.push_back (expand (f.scip, f.data.vars[i], oracle));
   auto e = envelope (f.scip, snapshot, flow, selectors, oracle);
   const int K = selectors.size () + nulloption;
   std::vector<Mat> corners;
   // Enumerate the rational vertices independently of the proposal LP.
   for (int k = 0; k < K; ++k)
   {
      Mat A;
      Vec b = e.b;
      for (auto &r : e.A)
      {
         Vec a (e.vars.size ());
         for (auto &v : r)
            a[v.first] = v.second;
         A.push_back (a);
      }
      for (size_t j = 0; j < e.vars.size (); ++j)
      {
         Vec a (e.vars.size ());
         a[j] = 1;
         A.push_back (a); b.push_back (e.hi[j]);
         A.push_back (neg (a)); b.push_back (-e.lo[j]);
      }
      for (size_t j = 0; j < selectors.size (); ++j)
      {
         Vec a (e.vars.size ());
         for (auto &v : selectors[j].a)
            a[e.index.at (v.first)] = v.second;
         Q center = Q (int (j) == k) - selectors[j].c;
         A.push_back (a); b.push_back (center + e.eps);
         A.push_back (neg (a)); b.push_back (-center + e.eps);
      }
      corners.push_back (vertices (A, b, e.vars.size (), oracle));
      require (!corners.back ().empty (), "exact option envelope is nonempty");
   }
   auto cuts = certify (f.scip, f.data, comp, snapshot);
   require (cuts.size () == comp.normals.size (), "rounding fixture must publish every direction");
   bool supportRound = false, differenceRound = false, coefficientRound = false, sideRound = false;
   for (size_t d = 0; d < comp.normals.size (); ++d)
   {
      Vec n (e.vars.size ());
      Q size = 0;
      for (size_t j = 0; j < comp.coordinates.free.size (); ++j)
      {
         auto &form = flow[comp.coordinates.free[j]];
         require (form.c == 0 && form.a.size () == 1, "literal continuous coordinates");
         n[e.index.at (form.a.begin ()->first)] = exact (comp.normals[d][j].convert_to<double> ());
      }
      for (auto &v : n) size = maxq (size, absq (v));
      int exponent;
      std::frexp (size.convert_to<double> (), &exponent);
      for (auto &v : n) v *= exact (std::ldexp (1., -exponent));
      Vec h;
      for (int k = 0; k < K; ++k)
      {
         ProposalLP lp (f.scip, e, oracle, f.data, selectors, k);
         Q exactSupport = lp.support (n);
         double stored = exactSupport.convert_to<double> ();
         if (exact (stored) < exactSupport) stored = std::nextafter (stored, INFINITY);
         supportRound |= exact (stored) != exactSupport;
         h.push_back (exact (stored));
         for (auto &point : corners[k])
            require (dot (n, point, oracle) <= h.back (), "outward support contains exact envelope vertices");
      }
      Q base = nulloption ? h.back () : Q (0), payment = 0;
      Form literal;
      for (size_t j = 0; j < n.size (); ++j)
         if (n[j] != 0) literal.a[e.vars[j]] = n[j];
      for (size_t j = 0; j < selectors.size (); ++j)
      {
         Q coefficient = nulloption ? h[j] - h.back () : h[j];
         Q stored = exact (coefficient.convert_to<double> ());
         differenceRound |= coefficient != stored;
         payment += e.eps * absq (stored) + (1 + e.eps) * absq (stored - coefficient);
         add (literal, selectors[j], -stored, oracle);
      }
      base += payment - literal.c;
      // Pay coefficient conversion over the whole independent box.
      std::map<SCIP_VAR *, Q> a;
      for (auto &v : literal.a)
      {
         Q stored = exact (v.second.convert_to<double> ());
         coefficientRound |= stored != v.second;
         int j = e.index.at (v.first);
         base += absq (stored - v.second) * maxq (absq (e.lo[j]), absq (e.hi[j]));
         if (stored != 0) a[v.first] = stored;
      }
      // Infer only the exact power-of-two serialization scale from the row.
      auto first = a.begin ();
      Q scale = exact (cuts[d].a.at (first->first)) / first->second;
      Q magnitude = 0;
      for (auto &v : a)
      {
         require (exact (cuts[d].a.at (v.first)) == v.second * scale,
                  "stored coefficients equal outward support coefficients");
         int j = e.index.at (v.first);
         magnitude += absq (v.second * scale) * maxq (absq (e.lo[j]), absq (e.hi[j]));
      }
      base *= scale;
      int operations = 4 * a.size () + 8;
      Q u = Q (1) / Q (Z (1) << 53), gamma = operations * u / (1 - operations * u);
      Q required = base + (gamma * (magnitude + absq (base))
                            + Q (operations) / Q (Z (1) << 1074)) / (1 - gamma);
      require (exact (cuts[d].rhs) >= required, "stored side contains exact literal evaluation interval");
      sideRound |= exact (cuts[d].rhs) != required;
      // Also check every attaining option vertex with independent slab errors.
      for (int k = 0; k < K; ++k)
         for (auto point : corners[k])
         {
            for (size_t j = 0; j < selectors.size (); ++j)
            {
               auto *v = selectors[j].a.begin ()->first;
               if (sharedColumn && n[e.index.at (v)] != 0)
                  continue; // the same current column retains its vertex value
               Q coefficient = exact (cuts[d].a.count (v) ? cuts[d].a.at (v) : 0.);
               point[e.index.at (v)] = Q (int (j) == k) + (coefficient >= 0 ? e.eps : -e.eps);
            }
            Q activity = 0;
            for (auto &v : cuts[d].a) activity += exact (v.second) * point[e.index.at (v.first)];
            require (activity <= exact (cuts[d].rhs), "exact projected envelope vertex and selector extremes");
         }
   }
   require (supportRound && sideRound, "exercise inexact supports and final sides");
   // The null option tests rounding when subtracting its support from
   // each explicit option. The all-explicit case tests coefficient merging.
   if (nulloption) require (differenceRound, "exercise inexact null-option differences");
   if (sharedColumn && !nulloption) require (coefficientRound, "exercise inexact combined current coefficients");
}

static bool
acceptedCurrent (Fixture &f, const std::vector<double> &point)
{
   SCIP_SOL *sol = nullptr;
   SCIP_Bool feasible = FALSE;
   checked (SCIPcreateSol (f.scip, &sol, nullptr));
   for (size_t i = 0; i < f.vars.size (); ++i)
      {
         SCIP_VAR *v = nullptr;
         checked (SCIPgetTransformedVar (f.scip, f.vars[i], &v));
         checked (SCIPsetSolVal (f.scip, sol, v, point[i]));
      }
   checked (SCIPcheckSol (f.scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
   checked (SCIPfreeSol (f.scip, &sol));
   return feasible;
}

static void
currentRowRegressions ()
{
   // Preserve the original 2*x+4*z row, but store its gcd-divided current row.
   // This exercises the native acceptance distinction without letting other
   // presolvers eliminate this deliberately redundant test model.
   Fixture f (false, false, 1., true);
   row (f.scip, { f.vars[0], f.vars[1] }, { 2., 4. }, 0., 0.);
   SCIP_CONS *original = SCIPgetOrigConss (f.scip)[SCIPgetNOrigConss (f.scip) - 1];
   checked (SCIPtransformProb (f.scip));
   SCIP_CONS *current = nullptr;
   checked (SCIPgetTransformedCons (f.scip, original, &current));
   SCIP_VAR *x = nullptr, *z = nullptr;
   checked (SCIPgetTransformedVar (f.scip, f.vars[0], &x));
   checked (SCIPgetTransformedVar (f.scip, f.vars[1], &z));
   checked (SCIPdelCons (f.scip, current));
   row (f.scip, { x, z }, { 1., 2. }, 0., 0.);
   std::vector<double> point = { 7.5e-7, 0., 1., 0., 0., 0. };
   require (!f.accepted (point) && acceptedCurrent (f, point), "current gcd-scaled acceptance");
   Work work;
   auto rows = nativeRows (f.scip, work);
   auto e
       = envelope (f.scip, rows, { expand (f.scip, x, work), expand (f.scip, z, work) }, {}, work);
   bool found = false;
   for (size_t i = 0; i < e.A.size (); ++i)
      if (e.A[i][e.index.at (x)] == 1 && e.A[i][e.index.at (z)] == 2)
         {
            found = true;
            require (e.b[i] >= exact (7.5e-7), "current row authorizes the envelope");
         }
   require (found, "capture the current scaled coefficients");

   Fixture absolute;
   SCIP_VAR *tx = nullptr;
   checked (SCIPgetTransformedVar (absolute.scip, absolute.vars[0], &tx));
   row (absolute.scip, { tx }, { 1. }, -SCIPinfinity (absolute.scip), 0.);
   double residual = SCIPfeastol (absolute.scip) + .5 * SCIPepsilon (absolute.scip);
   std::vector<double> near = { residual, residual, 1., 0. };
   require (!SCIPisGT (absolute.scip, residual, SCIPfeastol (absolute.scip)),
            "native absolute-check predicate includes half epsilon");
   Work absoluteWork;
   auto absoluteRows = nativeRows (absolute.scip, absoluteWork);
   auto absEnvelope = envelope (absolute.scip, absoluteRows,
                                { expand (absolute.scip, tx, absoluteWork) }, {}, absoluteWork);
   bool absoluteFound = false;
   for (size_t i = 0; i < absEnvelope.A.size (); ++i)
   {
      auto &a = absEnvelope.A[i];
      if (a[absEnvelope.index.at (tx)] == 1
          && std::count_if (a.begin (), a.end (), [](const std::pair<const int, Q> &v) { return v.second != 0; }) == 1)
      {
         absoluteFound = true;
         Q ratio = absEnvelope.eps / (1 - absEnvelope.eps);
         Q mag = absEnvelope.hi[absEnvelope.index.at (tx)];
         Q nu = Q (24) / Q (Z (1) << 53);
         Q eval = nu * mag / (1 - nu) + Q (24) / Q (Z (1) << 1074);
         require (absEnvelope.b[i] == 3 * absEnvelope.epsn + 2 * ratio * mag + eval,
                  "exact allowance covers checking, deletion and loose substitution");
      }
   }
   require (absoluteFound, "absolute boundary row captured");
   SCIP_VAR *ta = nullptr, *tb = nullptr;
   checked (SCIPgetTransformedVar (absolute.scip, absolute.vars[2], &ta));
   checked (SCIPgetTransformedVar (absolute.scip, absolute.vars[3], &tb));
   row (absolute.scip, { ta, tb }, { 2.0000000005, 1. }, -SCIPinfinity (absolute.scip), 2.);
   Work skipWork;
   for (const auto &r : nativeRows (absolute.scip, skipWork))
      require (!r.form.a.count (ta) || r.form.a.at (ta) != exact (2.0000000005),
               "skip the row whose coefficient changes on LP conversion");
   auto cuts = absolute.cuts ();
   require (!cuts.empty (), "certify options after skipping the unstable row");
   for (auto &cut : cuts)
      require (absolute.activity (cut, near) <= exact (cut.rhs),
               "absolute-check accepted point containment");
}

struct LooseSubstitution
{
   SCIP_CONS *original;
   SCIP_VAR *x, *y;
   bool checked = false;
};

SCIP_DECL_HEUREXEC (checkLooseSubstitution)
{
   auto &test = *reinterpret_cast<LooseSubstitution *> (SCIPheurGetData (heur));
   *result = SCIP_DIDNOTRUN;
   SCIP_CONS *current = nullptr;
   SCIP_CALL (SCIPgetTransformedCons (scip, test.original, &current));
   require (SCIPvarGetStatus (test.x) == SCIP_VARSTATUS_LOOSE, "continuous variable is still loose");
   SCIP_CALL (SCIPcreateRowLinear (scip, current));
   auto *lp = SCIPgetRowLinear (scip, current);
   require (SCIProwGetNNonz (lp) == 1 && SCIPcolGetVar (SCIProwGetCols (lp)[0]) == test.y,
            "LP row omits the loose continuous column");
   require (SCIProwGetConstant (lp) == 0., "zero substitution constant is omitted");
   test.checked = true;
   return SCIPinterruptSolve (scip);
}

static void
looseSubstitutionRegression ()
{
   Fixture f (false, false, 1., true);
   checked (SCIPchgVarUbGlobal (f.scip, f.vars[0], 5e-10));
   row (f.scip, { f.vars[0], f.vars[2] }, { 1e6, 1. }, -SCIPinfinity (f.scip), 1.);
   LooseSubstitution test{SCIPgetOrigConss (f.scip)[SCIPgetNOrigConss (f.scip) - 1], nullptr, nullptr};
   checked (SCIPsetIntParam (f.scip, "presolving/maxrounds", 0));
   SCIP_HEUR *heur = nullptr;
   checked (SCIPincludeHeurBasic (f.scip, &heur, "checkLooseSubstitution", "inspect an LP row before solving",
                                  'T', 1000000, 1, 0, 0, SCIP_HEURTIMING_BEFORENODE, FALSE,
                                  checkLooseSubstitution, reinterpret_cast<SCIP_HEURDATA *> (&test)));
   checked (SCIPtransformProb (f.scip));
   SCIP_VAR *x = nullptr, *y = nullptr;
   checked (SCIPgetTransformedVar (f.scip, f.vars[0], &x));
   checked (SCIPgetTransformedVar (f.scip, f.vars[2], &y));
   Work work;
   auto rows = nativeRows (f.scip, work);
   auto e = envelope (f.scip, rows, { expand (f.scip, x, work), expand (f.scip, y, work) }, {}, work);
   bool found = false;
   for (size_t i = 0; i < e.A.size (); ++i)
   {
      const auto &a = e.A[i];
      if (a.size () != 2 || !a.count (e.index.at (x)) || a.at (e.index.at (x)) != 1000000
          || !a.count (e.index.at (y)) || a.at (e.index.at (y)) != 1)
         continue;
      Q ratio = e.eps / (1 - e.eps);
      Q mag = 1000000 * e.hi[e.index.at (x)] + e.hi[e.index.at (y)];
      Q nu = Q (32) / Q (Z (1) << 53);
      Q eval = nu * mag / (1 - nu) + Q (32) / Q (Z (1) << 1074);
      Q old = e.epsn + ratio * (mag + 1000000 + e.hi[e.index.at (y)]) + eval;
      require (e.b[i] - 1 == old + e.epsn * 1000001, "charge the omitted loose column");
      found = true;
   }
   require (found, "capture the stable near-fixed row");
   test.x = x;
   test.y = y;
   checked (SCIPsolve (f.scip));
   require (test.checked, "inspect the native LP row in the solving stage");
}

SCIP_DECL_PRESOLEXEC (aggregationRegression)
{
   auto *f = reinterpret_cast<Fixture *> (SCIPpresolGetData (presol));
   SCIP_VAR *x = nullptr, *z = nullptr, *v = nullptr;
   SCIP_CALL (SCIPgetTransformedVar (scip, f->vars[0], &x));
   SCIP_CALL (SCIPgetTransformedVar (scip, f->vars[1], &z));
   SCIP_CALL (SCIPgetTransformedVar (scip, f->vars.back (), &v));
   SCIP_VAR *terms[] = { z, v };
   double coefficients[] = { 1., 1. };
   SCIP_Bool infeasible = FALSE, aggregated = FALSE;
   SCIP_CALL (SCIPmultiaggregateVar (scip, x, 2, terms, coefficients, 0., &infeasible, &aggregated));
   require (aggregated && !infeasible, "native multiaggregation fixture");
   Work work;
   Form mapped;
   add (mapped, expand (scip, x, work), 1, work);
   add (mapped, expand (scip, z, work), 1, work);
   require (mapped.a.size () == 2 && mapped.a.at (z) == 2 && mapped.a.at (v) == 1 && mapped.c == 0,
            "source x+z maps to current 2*z+v");
   SCIP_SOL *sol = nullptr;
   SCIP_CALL (SCIPcreateSol (scip, &sol, nullptr));
   SCIP_CALL (SCIPsetSolVal (scip, sol, z, .25));
   SCIP_CALL (SCIPsetSolVal (scip, sol, v, .5));
   require (exact (SCIPgetSolVal (scip, sol, x) + SCIPgetSolVal (scip, sol, z)) == 1,
            "native aggregation agrees with the exact map");
   SCIP_CALL (SCIPfreeSol (scip, &sol));
   ++*naggrvars;
   *result = SCIP_SUCCESS;
   SCIP_CALL (SCIPinterruptSolve (scip));
   return SCIP_OKAY;
}

static void
checkAggregation ()
{
   Fixture f (false, false, 1., true);
   SCIP_VAR *v = nullptr;
   checked (SCIPcreateVarBasic (f.scip, &v, "aggregation-term", 0., 10., 0., SCIP_VARTYPE_CONTINUOUS));
   checked (SCIPaddVar (f.scip, v));
   f.vars.push_back (v);
   row (f.scip, { f.vars[0], f.vars[1], v }, { 1., -1., -1. }, 0., 0.);
   checked (SCIPsetPresolving (f.scip, SCIP_PARAMSETTING_OFF, TRUE));
   checked (SCIPsetIntParam (f.scip, "presolving/maxrounds", 1));
   checked (SCIPincludePresolBasic (f.scip, nullptr, "aggregation-test", "test active coefficient maps",
                                  100000000, 1, SCIP_PRESOLTIMING_FAST, aggregationRegression,
                                  reinterpret_cast<SCIP_PRESOLDATA *> (&f)));
   checked (SCIPpresolve (f.scip));
}

SCIP_DECL_PRESOLEXEC (selectorTypeRegression)
{
   auto &f = *reinterpret_cast<Fixture *> (SCIPpresolGetData (presol));
   capture (scip, f.data);
   for (int j = 2; j < 4; ++j)
   {
      SCIP_VAR *v = nullptr;
      checked (SCIPgetTransformedVar (scip, f.vars[j], &v));
      SCIP_Bool infeasible = FALSE;
      checked (SCIPchgVarType (scip, v, SCIP_VARTYPE_CONTINUOUS, &infeasible));
      checked (SCIPchgVarImplType (scip, v, SCIP_IMPLINTTYPE_STRONG, &infeasible));
      require (!infeasible && SCIPvarIsBinary (v) && SCIPvarGetType (v) == SCIP_VARTYPE_CONTINUOUS,
               "continuous implied-integer selector fixture");
   }
   require (acceptedCurrent (f, { 0., 10., .5, .5, 0., 0. }),
            "native check accepts fractional implied-integer selectors");
   bool refused = false;
   try
   {
      f.cuts ();
   }
   catch (const Refusal &e)
   {
      refused = std::string (e.what ()) == "selector mapping";
   }
   require (refused && f.data.proposals == 0 && f.data.lpstorage == 0,
            "refuse unchecked selector integrality before any option LP");
   *result = SCIP_SUCCESS;
   SCIP_CALL (SCIPinterruptSolve (scip));
   return SCIP_OKAY;
}

static void
checkSelectorTypes ()
{
   Fixture f (false, false, 1., true);
   checked (SCIPsetPresolving (f.scip, SCIP_PARAMSETTING_OFF, TRUE));
   checked (SCIPsetIntParam (f.scip, "presolving/maxrounds", 1));
   checked (SCIPincludePresolBasic (f.scip, nullptr, "selector-type-test", "test checked selector types",
                                  100000000, 1, SCIP_PRESOLTIMING_FAST, selectorTypeRegression,
                                  reinterpret_cast<SCIP_PRESOLDATA *> (&f)));
   checked (SCIPpresolve (f.scip));
}

static void
checkStopAndLPBudgets ()
{
   Fixture expired (false, false, 1., true);
   checked (SCIPtransformProb (expired.scip));
   checked (SCIPsetRealParam (expired.scip, "limits/time", 0.));
   require (SCIPisStopped (expired.scip), "expired caller deadline fixture");
   bool refused = false;
   try
   {
      capture (expired.scip, expired.data);
   }
   catch (const Refusal &e)
   {
      refused = std::string (e.what ()) == "caller stopped";
   }
   require (refused && expired.data.comps.empty () && expired.data.vars.empty (),
            "expired capture leaves no partial geometry");

   struct Deadline
   {
      Fixture *f;
      int calls = 0;
      bool betweenLPs = false;
   };
   auto stop = [] (void *p)
   {
      auto &d = *static_cast<Deadline *> (p);
      if ((!d.betweenLPs && ++d.calls == 2) || (d.betweenLPs && d.f->data.proposals >= 3))
         checked (SCIPsetRealParam (d.f->scip, "limits/time", 0.));
      return SCIPisStopped (d.f->scip) != FALSE;
   };
   Fixture enumeration;
   Deadline during = { &enumeration, 0, false };
   Work enumerationWork;
   enumerationWork.stop = stop;
   enumerationWork.stopdata = &during;
   Mat A;
   Vec b;
   for (int i = 0; i < 32; ++i)
   {
      A.push_back ({ i + 1, 1 });
      b.push_back (100);
   }
   refused = false;
   try
   {
      vertices (A, b, 2, enumerationWork);
   }
   catch (const Refusal &e)
   {
      refused = std::string (e.what ()) == "caller stopped";
   }
   require (refused && during.calls == 2, "deadline observed inside exact enumeration");

   Fixture interrupted;
   Deadline between = { &interrupted, 0, true };
   interrupted.data.work.stop = stop;
   interrupted.data.work.stopdata = &between;
   refused = false;
   try
   {
      interrupted.cuts ();
   }
   catch (const Refusal &e)
   {
      refused = std::string (e.what ()) == "caller stopped";
   }
   require (refused && interrupted.data.proposals == 3 && interrupted.data.lpstorage == 0,
            "deadline between proposals discards the unfinished certificate and frees the LP");

   Fixture f;
   Work w;
   auto rows = nativeRows (f.scip, w);
   std::vector<Form> flow, selector;
   for (int i : f.data.comps[0].B)
      flow.push_back (expand (f.scip, f.data.vars[i], w));
   for (int i : f.data.comps[0].G)
      selector.push_back (expand (f.scip, f.data.vars[i], w));
   auto e = envelope (f.scip, rows, flow, selector, w);
   w.left = 0;
   refused = false;
   try
   {
      ProposalLP lp (f.scip, e, w, f.data, selector, 0);
   }
   catch (const Refusal &ex)
   {
      refused = std::string (ex.what ()) == "work limit";
   }
   require (refused && f.data.lpstorage == 0 && f.data.lppeak == 0,
            "exhausted work refuses before LP allocation");

   // Maximum admitted dimensions. Retaining two such LPs exceeds the shared
   // storage cap; sequential LPs release storage but still share counted work.
   Envelope large;
   large.vars.resize (64);
   large.A.resize (2048);
   large.b.assign (2048, Q (1));
   large.lo.assign (64, Q (0));
   large.hi.assign (64, Q (1));
   for (int i = 0; i < 2048; ++i)
      for (int j = 0; j < 64; ++j)
         large.A[i][j] = 1;
   Work storageWork;
   Data storage;
   {
      ProposalLP first (f.scip, large, storageWork, storage, {}, -1);
      long reserved = storage.lpstorage;
      refused = false;
      try
      {
         ProposalLP second (f.scip, large, storageWork, storage, {}, -1);
      }
      catch (const Refusal &ex)
      {
         refused = std::string (ex.what ()) == "LP storage limit";
      }
      require (refused && storage.lpstorage == reserved && storage.lppeak == reserved,
               "LP storage admission is cumulative and an unsuccessful reservation is atomic");
   }
   require (storage.lpstorage == 0, "native LP destruction releases its storage reservation");
   Work cumulative;
   int completed = 0;
   try
   {
      for (; completed < 32; ++completed)
      {
         ProposalLP lp (f.scip, large, cumulative, storage, {}, -1);
      }
   }
   catch (const Refusal &ex)
   {
      require (std::string (ex.what ()) == "work limit", "sequential LP work refusal");
   }
   require (completed > 0 && completed < 32 && cumulative.left < 0 && storage.lpstorage == 0,
            "sequential option LPs share the lifetime work cap");
}

struct CoverObservation
{
   std::map<SCIP_VAR *, Q> values;
   int calls = 0, accepted = 0, rows = 0;
};
SCIP_DECL_EVENTEXEC (checkCoverPublication)
{
   auto &d = *reinterpret_cast<CoverObservation *> (SCIPeventhdlrGetData (eventhdlr));
   SCIP_SOL *sol = nullptr;
   SCIP_Bool accepted = FALSE;
   SCIP_CALL (SCIPcreateSol (scip, &sol, nullptr));
   for (auto &kv : d.values)
      SCIP_CALL (SCIPsetSolVal (scip, sol, kv.first, kv.second.convert_to<double> ()));
   SCIP_CALL (SCIPcheckSol (scip, sol, FALSE, TRUE, TRUE, TRUE, TRUE, &accepted));
   ++d.calls;
   d.accepted += accepted;
   for (int j = 0; j < SCIPgetNLPRows (scip); ++j)
   {
      auto *r = SCIPgetLPRows (scip)[j];
      if (std::strncmp (SCIProwGetName (r), "optionzonotope_", 15))
         continue;
      ++d.rows;
      Q activity = exact (SCIProwGetConstant (r));
      for (int k = 0; k < SCIProwGetNNonz (r); ++k)
         activity += exact (SCIProwGetVals (r)[k]) * d.values.at (SCIPcolGetVar (SCIProwGetCols (r)[k]));
      require (!accepted || activity <= exact (SCIProwGetRhs (r)),
               "published row must contain the native set-covering boundary point");
   }
   SCIP_CALL (SCIPfreeSol (scip, &sol));
   return SCIP_OKAY;
}

static void
checkSetcoverPublication ()
{
   SCIP *scip = nullptr;
   checked (SCIPcreate (&scip));
   checked (SCIPincludeDefaultPlugins (scip));
   checked (SCIPsetIntParam (scip, "display/verblevel", 0));
   checked (SCIPcreateProbBasic (scip, "setcover-boundary"));
   std::vector<SCIP_VAR *> vars;
   for (int i = 0; i < 10; ++i)
   {
      SCIP_VAR *v = nullptr;
      checked (SCIPcreateVarBasic (scip, &v, ("v" + std::to_string (i)).c_str (), 0., i < 2 ? 60. : 1.,
                                   0., i < 2 ? SCIP_VARTYPE_CONTINUOUS : SCIP_VARTYPE_BINARY));
      checked (SCIPaddVar (scip, v));
      vars.push_back (v);
   }
   std::vector<SCIP_VAR *> y (vars.begin () + 2, vars.end ());
   auto x = vars[0], z = vars[1];
   for (bool cover : { false, true })
   {
      SCIP_CONS *cons = nullptr;
      if (cover)
         checked (SCIPcreateConsBasicSetcover (scip, &cons, "cover", y.size (), y.data ()));
      else
         checked (SCIPcreateConsBasicSetpack (scip, &cons, "pack", y.size (), y.data ()));
      checked (SCIPaddCons (scip, cons));
      checked (SCIPreleaseCons (scip, &cons));
   }
   for (int k = 0; k < 8; ++k)
      for (int sign : { 1, -1 })
         row (scip, { x, z, y[k] }, { -sign * (k < 4 ? 1. : 2.), double (sign), 40. },
              -SCIPinfinity (scip), 40.);
   auto capacity = y;
   capacity.push_back (x);
   std::vector<double> coefficients (8, 10000.);
   coefficients.push_back (1.);
   row (scip, capacity, coefficients, -SCIPinfinity (scip), 10010.);
   checked (SCIPchgVarObj (scip, x, -1.));
   checked (SCIPchgVarObj (scip, z, 1.));
   checked (SCIPsetObjsense (scip, SCIP_OBJSENSE_MAXIMIZE));
   checked (SCIPsetBoolParam (scip, "constraints/optionzonotopes/enabled", TRUE));
   checked (SCIPsetPresolving (scip, SCIP_PARAMSETTING_OFF, TRUE));
   checked (SCIPsetHeuristics (scip, SCIP_PARAMSETTING_OFF, TRUE));
   checked (SCIPsetSeparating (scip, SCIP_PARAMSETTING_OFF, TRUE));
   checked (SCIPsetIntParam (scip, "separating/optionzonotopes/freq", 0));
   checked (SCIPsetIntParam (scip, "propagating/maxrounds", 0));
   checked (SCIPsetIntParam (scip, "propagating/maxroundsroot", 0));
   checked (SCIPsetIntParam (scip, "misc/usesymmetry", 0));
   checked (SCIPsetLongintParam (scip, "limits/nodes", 1));
   CoverObservation observed;
   SCIP_EVENTHDLR *event = nullptr;
   checked (SCIPincludeEventhdlrBasic (scip, &event, "cover-publication-test", "check native boundary point",
                                      checkCoverPublication, reinterpret_cast<SCIP_EVENTHDLRDATA *> (&observed)));
   checked (SCIPtransformProb (scip));
   for (int i = 0; i < 10; ++i)
   {
      SCIP_VAR *v = nullptr;
      checked (SCIPgetTransformedVar (scip, vars[i], &v));
      observed.values[v] = exact (i < 2 ? 10.05 : i == 2 ? 1. : -9e-7);
   }
   Work w;
   auto current = nativeRows (scip, w);
   bool packing = false;
   for (auto &r : current)
   {
      require (r.kind != RowKind::Covering, "no early-exit covering premise");
      packing |= r.kind == RowKind::Packing;
   }
   require (packing && !SCIPisFeasLE (scip, 1. + 2. * SCIPfeastol (scip), 1.),
            "accepted packing checks must consume the full row");
   checked (SCIPcatchEvent (scip, SCIP_EVENTTYPE_LPEVENT, event, nullptr, nullptr));
   checked (SCIPsolve (scip));
   auto *data = reinterpret_cast<Data *> (SCIPsepaGetData (SCIPfindSepa (scip, "optionzonotopes")));
   require (data->applicable && data->applied == 0 && observed.calls > 0 && observed.accepted > 0,
            "native set-cover point remains accepted at LP events; invalid batch refuses publication");
   // At the smallest permitted tolerance the early-exit threshold rounds to
   // one. Such packing/partitioning rows must also refuse as premises.
   Fixture tinyFixture;
   SCIP_VAR *ta = nullptr, *tb = nullptr;
   checked (SCIPgetTransformedVar (tinyFixture.scip, tinyFixture.vars[2], &ta));
   checked (SCIPgetTransformedVar (tinyFixture.scip, tinyFixture.vars[3], &tb));
   SCIP_VAR *tinyvars[] = { ta, tb };
   for (bool partition : { false, true })
   {
      SCIP_CONS *cons = nullptr;
      if (partition)
         checked (SCIPcreateConsBasicSetpart (tinyFixture.scip, &cons, "tiny-part", 2, tinyvars));
      else
         checked (SCIPcreateConsBasicSetpack (tinyFixture.scip, &cons, "tiny-pack", 2, tinyvars));
      checked (SCIPaddCons (tinyFixture.scip, cons));
      checked (SCIPreleaseCons (tinyFixture.scip, &cons));
   }
   checked (SCIPsetRealParam (tinyFixture.scip, "numerics/feastol", 1e-17));
   require (!SCIPpremiseLPChecks (tinyFixture.scip), "epsilon above feastol refuses");
   Work tiny;
   for (auto &r : nativeRows (tinyFixture.scip, tiny))
      require (r.kind != RowKind::Packing && r.kind != RowKind::Partitioning,
               "rounded early-exit threshold cannot certify a full row");
   for (auto *&v : vars)
      checked (SCIPreleaseVar (scip, &v));
   checked (SCIPfree (&scip));
}

static void
checkBoundaryContainment (bool nulloption)
{
   Fixture f (false, false, 1., false, false, nulloption, true);
   require (!f.data.comps.empty () && f.data.comps[0].nulloption == nulloption,
            "exercise the requested explicit or null option path");
   auto cuts = f.cuts ();
   require (!cuts.empty (), "boundary fixture must publish rows");
   std::vector<SCIP_VAR *> vars;
   std::map<SCIP_VAR *, int> index;
   for (auto *v : f.vars)
   {
      SCIP_VAR *t = nullptr;
      checked (SCIPgetTransformedVar (f.scip, v, &t));
      index[t] = vars.size ();
      vars.push_back (t);
   }
   std::vector<Raw> rows;
   for (int i = 0; i < SCIPgetNConss (f.scip); ++i)
   {
      Raw r;
      require (rawrow (f.scip, SCIPgetConss (f.scip)[i], r), "boundary oracle reads complete native rows");
      rows.push_back (r);
   }
   SCIP_LPI *lp = nullptr;
   checked (SCIPlpiCreate (&lp, SCIPgetMessagehdlr (f.scip), "independent-native-boundary", SCIP_OBJSEN_MAXIMIZE));
   checked (SCIPlpiSetRealpar (lp, SCIP_LPPAR_FEASTOL, 1e-10));
   checked (SCIPlpiSetIntpar (lp, SCIP_LPPAR_LPITLIM, 500));
   std::vector<double> lhs, rhs, val, obj (vars.size ()), lo, hi;
   std::vector<int> beg, ind, cols;
   double eps = SCIPfeastol (f.scip), inside = .9999 * eps;
   for (auto &r : rows)
   {
      lhs.push_back (SCIPisInfinity (f.scip, -r.lhs) ? -SCIPlpiInfinity (lp)
                     : r.lhs - inside * std::max (1., std::abs (r.lhs)));
      rhs.push_back (SCIPisInfinity (f.scip, r.rhs) ? SCIPlpiInfinity (lp)
                     : r.rhs + inside * std::max (1., std::abs (r.rhs)));
   }
   for (size_t j = 0; j < vars.size (); ++j)
   {
      cols.push_back (j);
      lo.push_back (SCIPvarGetLbGlobal (vars[j]) - inside);
      hi.push_back (SCIPvarGetUbGlobal (vars[j]) + inside * std::max (1., std::abs (SCIPvarGetUbGlobal (vars[j]))));
      beg.push_back (ind.size ());
      for (size_t i = 0; i < rows.size (); ++i)
         for (size_t k = 0; k < rows[i].vars.size (); ++k)
            if (index.at (rows[i].vars[k]) == (int)j)
            {
               ind.push_back (i);
               val.push_back (rows[i].vals[k]);
            }
   }
   checked (SCIPlpiLoadColLP (lp, SCIP_OBJSEN_MAXIMIZE, vars.size (), obj.data (), lo.data (), hi.data (),
                             nullptr, rows.size (), lhs.data (), rhs.data (), nullptr, ind.size (),
                             beg.data (), ind.data (), val.data ()));
   int accepted = 0;
   for (int option = 0; option < 2 + nulloption; ++option)
   {
      for (int j = 2; j < 4; ++j)
      {
         lo[j] = (option == j - 2 ? 1. : 0.) - inside;
         hi[j] = (option == j - 2 ? 1. : 0.) + inside;
      }
      checked (SCIPlpiChgBounds (lp, vars.size (), cols.data (), lo.data (), hi.data ()));
      for (auto &cut : cuts)
      {
         std::fill (obj.begin (), obj.end (), 0.);
         for (auto &kv : cut.a)
            obj[index.at (kv.first)] = kv.second;
         checked (SCIPlpiChgObj (lp, vars.size (), cols.data (), obj.data ()));
         checked (SCIPlpiSolveDual (lp));
         require (SCIPlpiIsOptimal (lp), "independent boundary LP must solve");
         std::vector<double> point (vars.size ());
         checked (SCIPlpiGetSol (lp, nullptr, point.data (), nullptr, nullptr, nullptr));
         require (acceptedCurrent (f, point), "boundary oracle point must pass the complete native check");
         ++accepted;
         for (auto &row : cuts)
            require (f.activity (row, point) <= exact (row.rhs), "all cuts contain native boundary extrema");
      }
   }
   require (accepted == (int)cuts.size () * (2 + nulloption), "all alternatives and normals tested");
   checked (SCIPlpiFree (&lp));
}

static void
checkCorruptedDuals ()
{
   Fixture f;
   Envelope e;
   e.vars = { f.vars[0] };
   e.A = { { { 0, 1 } }, { { 0, 1 } } };
   e.b = { 5, 100 };
   e.lo = { 0 };
   e.hi = { 10 };
   Work w;
   ProposalLP lp (f.scip, e, w, f.data, {}, -1);
   double first = (1 / lp.scales[0]).convert_to<double> ();
   double second = (1 / lp.scales[1]).convert_to<double> ();
   for (auto dual : std::vector<std::vector<double>>{ { first, -second }, { -first, -second },
                                                     { NAN, INFINITY }, { 0., 0. } })
      require (lp.repair ({ 1 }, dual) >= 5,
               "negative, invalid and missing dual proposals cannot understate exact support");
}

static void
checkUnrelatedRowsDoNotRepeatPerComponent ()
{
   Fixture f (false, false, 1., true);
   SCIP_VAR *noise = nullptr;
   checked (SCIPcreateVarBasic (f.scip, &noise, "unrelated", 0., 1., 0., SCIP_VARTYPE_CONTINUOUS));
   checked (SCIPaddVar (f.scip, noise));
   for (int i = 0; i < 500; ++i)
      row (f.scip, { noise }, { 1. }, -SCIPinfinity (f.scip), 1.);
   checked (SCIPtransformProb (f.scip));
   capture (f.scip, f.data);
   Work scan;
   auto snapshot = nativeRows (f.scip, scan);
   std::vector<Form> flow, selectors;
   for (int i : f.data.comps[0].B)
      flow.push_back (expand (f.scip, f.data.vars[i], scan));
   for (int i : f.data.comps[0].G)
      selectors.push_back (expand (f.scip, f.data.vars[i], scan));
   Work component;
   component.left = 2000;
   auto env = envelope (f.scip, snapshot, flow, selectors, component);
   require (!env.index.count (noise) && component.left > 0,
            "unrelated rows must not be scanned again for every component");
   checked (SCIPreleaseVar (f.scip, &noise));
}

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
      currentRowRegressions ();
      looseSubstitutionRegression ();
      checkAggregation ();
      checkSelectorTypes ();
      checkStopAndLPBudgets ();
      checkSetcoverPublication ();
      checkBoundaryContainment (false);
      checkBoundaryContainment (true);
      checkExactEnvelopeRounding (false);
      checkExactEnvelopeRounding (true);
      checkExactEnvelopeRounding (false, true);
      checkExactEnvelopeRounding (true, true);
      checkCorruptedDuals ();
      checkUnrelatedRowsDoNotRepeatPerComponent ();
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
      Fixture scaled;
      require (!scaled.data.comps.empty (), "partition refusal must start with a real component");
      SCIP_CONS *partition = SCIPgetConss (scaled.scip)[0];
      checked (SCIPdelCons (scaled.scip, partition));
      SCIP_VAR *sa = nullptr, *sb = nullptr;
      checked (SCIPgetTransformedVar (scaled.scip, scaled.vars[2], &sa));
      checked (SCIPgetTransformedVar (scaled.scip, scaled.vars[3], &sb));
      row (scaled.scip, { sa, sb }, { 1e-12, 1e-12 }, 1e-12, 1e-12);
      bool ambiguous = false;
      try
      {
         scaled.cuts ();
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
