/* Certified projected hulls of native affine multiple-choice relations. */
#include "scip/sepa_optionzonotopes.h"
#include "lpi/lpi.h"
#include "scip/cons_linear.h"
#include "scip/cons_setppc.h"
#include "scip/cons_varbound.h"
#include "scip/interrupt.h"
#include "scip/lp.h" /* Restore run-local lifetime after sepastore's root promotion. */
#include "scip/option_hull.hpp"
#include "scip/premise_lp.h"
#include "scip/scipdefplugins.h"
#include <chrono>
#include <cstring>

namespace
{
using namespace optionhull;
using Clock = std::chrono::steady_clock;
using SparseRow = std::map<int, Q>;
enum class RowKind
{
   Linear,
   Varbound,
   Partitioning,
   Packing,
   Covering
};
struct Form
{
   std::map<SCIP_VAR *, Q> a, mag;
   Q c = 0, cmag = 0;
   int ops = 0;
};
struct Native
{
   Form form;
   Q side;
   RowKind kind;
};
struct Data
{
   SCIP_Bool enabled = FALSE;
   bool captured = false, applicable = false, acted = false;
   Work work;
   std::vector<SCIP_VAR *> vars;
   std::vector<Component> comps;
   int lastRun = -1, proposals = 0, offered = 0, applied = 0, snapshots = 0;
   double seconds = 0;
   std::map<std::string, int> refusals;
   // Scalar slots cover the rational matrix, numeric load buffers and native
   // LP copies. The bit limit separately bounds each rational's storage.
   long lpstorage = 0, lppeak = 0, lpstorageLimit = 1048576;
};
inline void
checked (SCIP_RETCODE r)
{
   if (r != SCIP_OKAY)
      throw Refusal ("native API");
}
/* The capture runs in the init-presolve stage. There, with a stored solution, upstream SCIPisStopped() calls
 * SCIPgetGap(), which this stage does not allow (a stage error in debug builds). Outside the stages from
 * presolving to solved, only the interrupt flags and the time limit are read. */
bool
stopped (SCIP *scip)
{
   SCIP_STAGE stage = SCIPgetStage (scip);
   if (stage >= SCIP_STAGE_PRESOLVING && stage <= SCIP_STAGE_SOLVED)
      return SCIPisStopped (scip) != FALSE;
   double limit = SCIPinfinity (scip);
   return SCIPisSolveInterrupted (scip) || SCIPinterrupted ()
          || (SCIPgetRealParam (scip, "limits/time", &limit) == SCIP_OKAY && SCIPgetSolvingTime (scip) >= limit);
}
void
watchStop (SCIP *scip, Work &w)
{
   if (!w.stop)
   {
      w.stop = [] (void *p) { return stopped (static_cast<SCIP *> (p)); };
      w.stopdata = scip;
   }
   w.checkpoint ();
}
inline double
elapsed (Clock::time_point t)
{
   return std::chrono::duration<double> (Clock::now () - t).count ();
}
void
add (Form &out, const Form &f, const Q &s, Work &w)
{
   w.charge (f.a.size () + f.mag.size () + 1);
   for (auto &kv : f.a)
   {
      out.a[kv.first] = w.number (out.a[kv.first] + s * kv.second);
      if (out.a[kv.first] == 0)
         out.a.erase (kv.first);
   }
   for (auto &kv : f.mag)
      out.mag[kv.first] = w.number (out.mag[kv.first] + absq (s) * kv.second);
   out.c = w.number (out.c + s * f.c);
   out.cmag = w.number (out.cmag + absq (s) * f.cmag);
   out.ops += f.ops + 2;
}
Form
expand (SCIP *scip, SCIP_VAR *v, Work &w, int depth = 0)
{
   w.charge ();
   if (depth > 64)
      throw Refusal ("aggregation depth");
   Form f;
   switch (SCIPvarGetStatus (v))
   {
   case SCIP_VARSTATUS_LOOSE:
   case SCIP_VARSTATUS_COLUMN:
      f.a[v] = 1;
      f.mag[v] = 1;
      return f;
   case SCIP_VARSTATUS_ORIGINAL:
   {
      SCIP_VAR *t = nullptr;
      checked (SCIPgetTransformedVar (scip, v, &t));
      if (!t)
         throw Refusal ("missing transformed variable");
      return expand (scip, t, w, depth + 1);
   }
   case SCIP_VARSTATUS_FIXED:
      f.c = exact (SCIPvarGetLbGlobal (v));
      f.cmag = absq (f.c);
      return f;
   case SCIP_VARSTATUS_AGGREGATED:
   {
      f.c = exact (SCIPvarGetAggrConstant (v));
      f.cmag = absq (f.c);
      add (f, expand (scip, SCIPvarGetAggrVar (v), w, depth + 1), exact (SCIPvarGetAggrScalar (v)), w);
      return f;
   }
   case SCIP_VARSTATUS_MULTAGGR:
   {
      int n = SCIPvarGetMultaggrNVars (v);
      if (n > 64)
         throw Refusal ("aggregation width");
      f.c = exact (SCIPvarGetMultaggrConstant (v));
      f.cmag = absq (f.c);
      for (int i = 0; i < n; ++i)
         add (f, expand (scip, SCIPvarGetMultaggrVars (v)[i], w, depth + 1),
              exact (SCIPvarGetMultaggrScalars (v)[i]), w);
      return f;
   }
   case SCIP_VARSTATUS_NEGATED:
      f.c = exact (SCIPvarGetNegationConstant (v));
      f.cmag = absq (f.c);
      add (f, expand (scip, SCIPvarGetNegationVar (v), w, depth + 1), Q (-1), w);
      return f;
   default:
      throw Refusal ("unsupported variable mapping");
   }
}
struct Raw
{
   std::vector<SCIP_VAR *> vars;
   std::vector<double> vals;
   double lhs, rhs;
   RowKind kind;
};
bool
rawrow (SCIP *scip, SCIP_CONS *cons, Raw &out)
{
   const char *name = SCIPconshdlrGetName (SCIPconsGetHdlr (cons));
   if (!strcmp (name, "linear"))
   {
      int n = SCIPgetNVarsLinear (scip, cons);
      if (n > 1024)
         return false;
      auto vv = SCIPgetVarsLinear (scip, cons);
      auto aa = SCIPgetValsLinear (scip, cons);
      out.vars.assign (vv, vv + n);
      out.vals.assign (aa, aa + n);
      out.lhs = SCIPgetLhsLinear (scip, cons);
      out.rhs = SCIPgetRhsLinear (scip, cons);
      out.kind = RowKind::Linear;
   }
   else if (!strcmp (name, "setppc"))
   {
      int n = SCIPgetNVarsSetppc (scip, cons);
      if (n > 1024)
         return false;
      auto vv = SCIPgetVarsSetppc (scip, cons);
      out.vars.assign (vv, vv + n);
      out.vals.assign (n, 1.);
      auto type = SCIPgetTypeSetppc (scip, cons);
      out.kind = type == SCIP_SETPPCTYPE_COVERING ? RowKind::Covering
                 : type == SCIP_SETPPCTYPE_PACKING ? RowKind::Packing
                                                  : RowKind::Partitioning;
      out.lhs = type == SCIP_SETPPCTYPE_PACKING ? -SCIPinfinity (scip) : 1.;
      out.rhs = type == SCIP_SETPPCTYPE_COVERING ? SCIPinfinity (scip) : 1.;
   }
   else if (!strcmp (name, "varbound"))
   {
      out.kind = RowKind::Varbound;
      out.vars = { SCIPgetVarVarbound (scip, cons), SCIPgetVbdvarVarbound (scip, cons) };
      out.vals = { 1., SCIPgetVbdcoefVarbound (scip, cons) };
      out.lhs = SCIPgetLhsVarbound (scip, cons);
      out.rhs = SCIPgetRhsVarbound (scip, cons);
   }
   else
      return false;
   std::set<SCIP_VAR *> unique (out.vars.begin (), out.vars.end ());
   return unique.size () == out.vars.size ();
}
void
capture (SCIP *scip, Data &d)
{
   watchStop (scip, d.work);
   d.captured = true;
   int n = SCIPgetNVars (scip);
   if (n > 262144)
      throw Refusal ("capture variables");
   if (SCIPgetNConss (scip) > 32768)
      throw Refusal ("capture rows");
   d.work.charge (n);
   std::vector<SCIP_VAR *> vars (SCIPgetVars (scip), SCIPgetVars (scip) + n);
   std::map<SCIP_VAR *, int> index;
   std::vector<Bound> bounds;
   int binaries = 0;
   for (int i = 0; i < n; ++i)
   {
      d.work.charge ();
      index[vars[i]] = i;
      auto *v = vars[i];
      Bound b;
      double lo = SCIPvarGetLbGlobal (v), hi = SCIPvarGetUbGlobal (v);
      b.lower = !SCIPisInfinity (scip, -lo);
      b.upper = !SCIPisInfinity (scip, hi);
      if (b.lower)
         b.lo = exact (lo);
      if (b.upper)
         b.hi = exact (hi);
      b.integer = SCIPvarGetType (v) == SCIP_VARTYPE_BINARY || SCIPvarGetType (v) == SCIP_VARTYPE_INTEGER;
      binaries += b.integer && b.lower && b.upper && b.lo == 0 && b.hi == 1;
      bounds.push_back (b);
   }
   if (binaries < 2)
      return;
   std::vector<Row> rows;
   long refs = 0;
   for (int i = 0; i < SCIPgetNConss (scip); ++i)
   {
      d.work.charge ();
      SCIP_CONS *con = SCIPgetConss (scip)[i];
      if (!SCIPconsIsChecked (con) || SCIPconsIsLocal (con) || SCIPconsIsModifiable (con))
         continue;
      Raw raw;
      if (!rawrow (scip, con, raw))
         continue;
      refs += raw.vars.size () + 1;
      if (refs > 262144)
         throw Refusal ("capture references");
      Row r;
      bool ok = true;
      for (size_t j = 0; j < raw.vars.size (); ++j)
      {
         d.work.charge ();
         auto it = index.find (raw.vars[j]);
         if (it == index.end ())
         {
            ok = false;
            break;
         }
         Q a = exact (raw.vals[j]);
         if (a != 0)
            r.a[it->second] = a;
      }
      if (!ok || r.a.empty ())
         continue;
      if (!SCIPisInfinity (scip, raw.rhs))
      {
         r.b = exact (raw.rhs);
         rows.push_back (r);
      }
      if (!SCIPisInfinity (scip, -raw.lhs))
      {
         for (auto &kv : r.a)
            kv.second = -kv.second;
         r.b = -exact (raw.lhs);
         rows.push_back (r);
      }
   }
   d.comps = detect (rows, bounds, d.work);
   d.applicable = !d.comps.empty ();
   if (d.applicable)
   {
      d.vars = vars;
      for (auto *v : d.vars)
         checked (SCIPcaptureVar (scip, v));
   }
}
struct Snapshot
{
   std::vector<Native> rows;
   std::map<SCIP_VAR *, std::vector<int>> incidence;
   std::vector<int> constants;
   auto begin () const { return rows.begin (); }
   auto end () const { return rows.end (); }
};
Snapshot
nativeRows (SCIP *scip, Work &w)
{
   watchStop (scip, w);
   std::vector<Native> rows;
   if (SCIPgetNConss (scip) > 32768)
      throw Refusal ("current rows");
   long refs = 0;
   for (int i = 0; i < SCIPgetNConss (scip); ++i)
   {
      w.charge ();
      auto *cons = SCIPgetConss (scip)[i];
      if (!SCIPconsIsChecked (cons) || !SCIPconsIsEnforced (cons) || SCIPconsIsLocal (cons)
          || SCIPconsIsModifiable (cons) || !SCIPconsIsActive (cons) || !SCIPconsIsEnabled (cons))
         continue;
      Raw r;
      if (!rawrow (scip, cons, r))
         continue;
      // Covering stops at the first partial sum >= 1 and can skip negative
      // near-zero selectors. It does not certify a slab on the full sum.
      if (r.kind == RowKind::Covering)
         continue;
      if ((r.kind == RowKind::Linear || r.kind == RowKind::Varbound)
          && !SCIPpremiseRowLPStable (scip, (int)r.vals.size (), r.vals.data ()))
         continue;
      // Packing/partitioning stop only at 1+2*feastol. Retain them only when
      // that actual binary64 threshold is itself natively rejected: then an
      // accepted check must have read every term. Tiny feastols can round
      // the threshold to 1 and invalidate that implication.
      if ((r.kind == RowKind::Packing || r.kind == RowKind::Partitioning)
          && SCIPisFeasLE (scip, 1. + 2. * SCIPfeastol (scip), 1.))
         continue;
      refs += r.vars.size () + 1;
      if (refs > 262144)
         throw Refusal ("current row references");
      // Current premises must expose their actual checked scalar values. Do
      // not borrow obsolete global bounds on inactive aggregated variables.
      std::set<SCIP_VAR *> columns;
      for (auto *v : r.vars)
      {
         if (SCIPvarGetStatus (v) == SCIP_VARSTATUS_NEGATED)
            v = SCIPvarGetNegationVar (v);
         if (SCIPvarIsActive (v))
            columns.insert (v);
      }
      if (columns.size () != r.vars.size ())
         continue;
      Form f;
      for (size_t j = 0; j < r.vars.size (); ++j)
         add (f, expand (scip, r.vars[j], w), exact (r.vals[j]), w);
      if (f.a.size () > 64)
         continue;
      bool cancelled = false;
      for (auto &kv : f.mag)
         cancelled |= !f.a.count (kv.first);
      if (cancelled)
         continue; // No box for a literal-only nuisance column.
      if (!SCIPisInfinity (scip, r.rhs))
         rows.push_back ({ f, exact (r.rhs), r.kind });
      if (!SCIPisInfinity (scip, -r.lhs))
      {
         Form g;
         add (g, f, Q (-1), w);
         rows.push_back ({ g, -exact (r.lhs), r.kind });
      }
   }
   Snapshot snapshot;
   snapshot.rows.swap (rows);
   for (size_t i = 0; i < snapshot.rows.size (); ++i)
   {
      auto &a = snapshot.rows[i].form.a;
      w.charge (a.size () + 1);
      if (a.empty ())
         snapshot.constants.push_back (i);
      for (auto &kv : a)
         snapshot.incidence[kv.first].push_back (i);
   }
   return snapshot;
}
struct Envelope
{
   std::vector<SCIP_VAR *> vars;
   std::map<SCIP_VAR *, int> index;
   std::vector<SparseRow> A;
   Vec b, lo, hi;
   Q eps, epsn, S;
};
Q
error (const Form &f, const Envelope &e, Work &w)
{
   Q mag = f.cmag;
   for (auto &kv : f.mag)
   {
      int i = e.index.at (kv.first);
      mag += kv.second * maxq (absq (e.lo[i]), absq (e.hi[i]));
   }
   Q unit = Q (1) / Q (Z (1) << 53);
   int ops = 4 * f.ops + 16;
   Q gamma = Q (ops) * unit / (1 - Q (ops) * unit);
   return w.number (gamma * mag + Q (ops) / Q (Z (1) << 1074));
}
Q
magnitude (const Form &f, const Envelope &e)
{
   Q a = f.cmag;
   for (auto &kv : f.mag)
   {
      int i = e.index.at (kv.first);
      a += kv.second * maxq (absq (e.lo[i]), absq (e.hi[i]));
   }
   return a;
}
Envelope
envelope (SCIP *scip, const Snapshot &snapshot, const std::vector<Form> &flow,
          const std::vector<Form> &selector, Work &w)
{
   watchStop (scip, w);
   std::set<SCIP_VAR *> selected;
   for (auto &f : flow)
      for (auto &kv : f.a)
         selected.insert (kv.first);
   for (auto &f : selector)
      for (auto &kv : f.a)
         selected.insert (kv.first);
   auto incident = [&] (SCIP_VAR *v, std::set<int> &out, int after)
   {
      auto found = snapshot.incidence.find (v);
      if (found == snapshot.incidence.end ())
         return;
      w.charge (found->second.size () + 1);
      for (int i : found->second)
         if (i > after)
            out.insert (i);
   };
   // Same three ordered closure passes as a full scan. If a new variable
   // touches an earlier row, the next pass sees it; later rows enter this
   // pass's ordered queue. Unrelated rows are never scanned per component.
   for (int pass = 0; pass < 3; ++pass)
   {
      std::set<int> todo;
      for (auto *v : selected)
         incident (v, todo, -1);
      while (!todo.empty ())
      {
         int i = *todo.begin ();
         todo.erase (todo.begin ());
         auto &r = snapshot.rows[i];
         w.charge (r.form.a.size () + 1);
         if (r.kind == RowKind::Covering)
            continue;
         if (r.form.a.size () > 8)
            continue;
         bool touch = false;
         std::set<SCIP_VAR *> extra;
         for (auto &kv : r.form.a)
         {
            touch |= selected.count (kv.first) > 0;
            if (!selected.count (kv.first))
               extra.insert (kv.first);
         }
         if (touch && extra.size () <= 1 && selected.size () + extra.size () <= 64)
            for (auto *v : extra)
            {
               selected.insert (v);
               incident (v, todo, i);
            }
      }
   }
   if (selected.empty () || selected.size () > 64)
      throw Refusal ("certificate columns");
   Envelope e;
   // The integrality test adds feastol before taking the floor. Allow
   // rounding of that addition near one as well as bound comparisons.
   e.eps = exact (SCIPfeastol (scip)) + Q (1) / Q (Z (1) << 50);
   e.epsn = exact (SCIPepsilon (scip));
   e.S = exact (SCIPinfinity (scip));
   Q ratio = e.eps / (1 - e.eps);
   for (auto *v : selected)
   {
      w.charge ();
      if (!SCIPvarIsActive (v))
         throw Refusal ("inactive certificate column");
      double l = SCIPvarGetLbGlobal (v), u = SCIPvarGetUbGlobal (v);
      if (SCIPisInfinity (scip, -l) || SCIPisInfinity (scip, u))
         throw Refusal ("missing independent box");
      Q lo = exact (l), hi = exact (u);
      lo -= ratio * maxq (1, absq (lo));
      hi += ratio * maxq (1, absq (hi));
      if (lo <= -e.S || hi >= e.S)
         throw Refusal ("sentinel bound");
      e.index[v] = e.vars.size ();
      e.vars.push_back (v);
      e.lo.push_back (lo);
      e.hi.push_back (hi);
   }
   w.charge (snapshot.constants.size () + 1);
   std::set<int> candidates (snapshot.constants.begin (), snapshot.constants.end ());
   for (auto *v : selected)
      incident (v, candidates, -1);
   for (int i : candidates)
   {
      auto &r = snapshot.rows[i];
      w.charge (r.form.a.size () + 1);
      if (r.kind == RowKind::Covering)
         continue;
      bool subset = true;
      for (auto &kv : r.form.a)
         subset &= selected.count (kv.first) > 0;
      if (!subset)
         continue;
      Q err = error (r.form, e, w), mag = magnitude (r.form, e);
      if (mag + err >= e.S)
         throw Refusal ("clipped premise");
      Q displacement = 0, substitution = 0;
      for (auto &kv : r.form.mag)
      {
         int j = e.index.at (kv.first);
         displacement += kv.second * ratio * maxq (1, maxq (absq (e.lo[j]), absq (e.hi[j])));
         if (!SCIPvarIsIntegral (kv.first))
            substitution += e.epsn * (kv.second + 1);
      }
      // Redundancy deletion can use maintained activities on the node box.
      Q tau = e.epsn + ratio * maxq (1, maxq (absq (r.side), mag)) + displacement;
      w.charge (r.form.a.size ());
      SparseRow a;
      for (auto &kv : r.form.a)
         a[e.index.at (kv.first)] = kv.second;
      e.A.push_back (a);
      e.b.push_back (r.side - r.form.c + tau + err + substitution);
      if (e.A.size () > 2048)
         throw Refusal ("certificate rows");
   }
   return e;
}
struct LPReservation
{
   Data &data;
   long slots, nonzeros = 0;
   LPReservation (Data &d, const Envelope &e, const std::vector<Form> &sel, int option, Work &w)
       : data (d), slots (0)
   {
      // Count and reserve sparse entries before copying rows or constructing
      // the native LPI. No repeated scans of unrepresented zero coefficients.
      w.checkpoint ();
      long cols = e.vars.size (), rows = e.A.size () + (option >= 0 ? 2 * sel.size () : 0);
      if (cols < 1 || cols > 64 || rows > 2112 || e.b.size () != e.A.size ())
         throw Refusal ("LP dimensions");
      w.charge (e.A.size () + sel.size () + 1);
      for (auto &row : e.A)
      {
         w.charge (row.size ());
         nonzeros += row.size ();
      }
      if (option >= 0)
         for (auto &f : sel)
         {
            w.charge (f.a.size ());
            nonzeros += 2 * f.a.size ();
         }
      w.charge (5 * nonzeros + 8 * rows + 8 * cols + 1);
      long needed = 4 * nonzeros + 8 * rows + 8 * cols + 1;
      if (needed > data.lpstorageLimit - data.lpstorage)
         throw Refusal ("LP storage limit");
      slots = needed;
      data.lpstorage += slots;
      data.lppeak = std::max (data.lppeak, data.lpstorage);
   }
   ~LPReservation () { data.lpstorage -= slots; }
   LPReservation (const LPReservation &) = delete;
   LPReservation &operator= (const LPReservation &) = delete;
};
struct ProposalLP
{
   LPReservation reservation;
   SCIP_LPI *lpi = nullptr;
   SCIP *owner;
   Envelope &e;
   Work &w;
   Data &data;
   std::vector<SparseRow> A;
   Vec b, scales;
   ProposalLP (SCIP *scip, Envelope &env, Work &work, Data &d, const std::vector<Form> &sel, int option)
       : reservation (d, env, sel, option, work), owner (scip), e (env), w (work), data (d)
   {
      A.reserve (e.A.size () + (option >= 0 ? 2 * sel.size () : 0));
      for (auto &row : e.A)
      {
         w.checkpoint ();
         A.push_back (row);
      }
      b = e.b;
      if (option >= 0)
         for (size_t k = 0; k < sel.size (); ++k)
         {
            w.checkpoint ();
            SparseRow a;
            for (auto &kv : sel[k].a)
               a[e.index.at (kv.first)] = kv.second;
            Q v = Q ((int)k == option) - sel[k].c;
            A.push_back (a);
            b.push_back (v + e.eps);
            for (auto &kv : a)
               kv.second = -kv.second;
            A.push_back (a);
            b.push_back (-v + e.eps);
         }
      try
      {
         w.checkpoint ();
         checked (SCIPlpiCreate (&lpi, SCIPgetMessagehdlr (scip), "option-hull-support", SCIP_OBJSEN_MAXIMIZE));
         std::vector<double> obj (e.vars.size (), 0.), lb, ub, lhs (A.size (), -SCIPlpiInfinity (lpi)), rhs;
         std::vector<int> beg, ind;
         std::vector<double> val;
         for (size_t j = 0; j < A.size (); ++j)
         {
            w.checkpoint ();
            Q max = absq (b[j]);
            for (auto &kv : A[j])
               max = maxq (max, absq (kv.second));
            int ex = 0;
            std::frexp (max.convert_to<double> (), &ex);
            Q sc = exact (std::ldexp (1., -ex));
            scales.push_back (sc);
            rhs.push_back (up (b[j] * sc));
            beg.push_back (ind.size ());
            for (auto &kv : A[j])
            {
               ind.push_back (kv.first);
               val.push_back ((kv.second * sc).convert_to<double> ());
            }
         }
         for (size_t j = 0; j < e.vars.size (); ++j)
         {
            w.checkpoint ();
            lb.push_back (-up (-e.lo[j]));
            ub.push_back (up (e.hi[j]));
         }
         w.checkpoint ();
         // Columns only: the LP is empty and already maximizes, and SCIPlpiLoadColLP
         // requires non-null row arrays even for zero rows.
         checked (SCIPlpiAddCols (lpi, e.vars.size (), obj.data (), lb.data (), ub.data (), nullptr, 0,
                                  nullptr, nullptr, nullptr));
         w.checkpoint ();
         checked (SCIPlpiAddRows (lpi, A.size (), lhs.data (), rhs.data (), nullptr,
                                  ind.size (), beg.data (), ind.data (), val.data ()));
         checked (SCIPlpiSetIntpar (lpi, SCIP_LPPAR_LPITLIM, 500));
         // SoPlex is serial and has no THREADS parameter. Other interfaces
         // must accept an explicit one-thread limit before proposing duals.
         if (std::strncmp (SCIPlpiGetSolverName (), "SoPlex", 6) != 0)
            checked (SCIPlpiSetIntpar (lpi, SCIP_LPPAR_THREADS, 1));
         checked (SCIPlpiSetIntpar (lpi, SCIP_LPPAR_LPINFO, 0));
      }
      catch (...)
      {
         if (lpi)
            SCIPlpiFree (&lpi);
         throw;
      }
   }
   ~ProposalLP ()
   {
      if (lpi)
         SCIPlpiFree (&lpi);
   }
   Q
   support (const Vec &normal)
   {
      w.checkpoint ();
      if (++data.proposals > 4096)
         throw Refusal ("LP proposal budget");
      w.charge (2 * A.size () + 4 * normal.size () + 1);
      std::vector<double> obj;
      std::vector<int> indices;
      for (size_t i = 0; i < normal.size (); ++i)
      {
         obj.push_back (normal[i].convert_to<double> ());
         indices.push_back (i);
      }
      checked (SCIPlpiChgObj (lpi, normal.size (), indices.data (), obj.data ()));
      std::vector<double> dual (A.size (), 0.);
      double remaining;
      checked (SCIPgetRealParam (owner, "limits/time", &remaining));
      if (!SCIPisInfinity (owner, remaining))
      {
         remaining -= SCIPgetSolvingTime (owner);
         if (remaining <= 0.)
         {
            w.stopped = true;
            throw Refusal ("caller stopped");
         }
         // Only the caller's deadline, never a proposal wall-clock slice.
         checked (SCIPlpiSetRealpar (lpi, SCIP_LPPAR_LPTILIM, remaining));
      }
      w.checkpoint ();
      if (SCIPlpiSolveDual (lpi) == SCIP_OKAY && SCIPlpiIsOptimal (lpi))
      {
         if (SCIPlpiGetSol (lpi, nullptr, nullptr, dual.data (), nullptr, nullptr) != SCIP_OKAY)
            std::fill (dual.begin (), dual.end (), 0.);
      }
      w.checkpoint ();
      return repair (normal, dual);
   }
   Q
   repair (const Vec &normal, const std::vector<double> &dual)
   {
      // Two exact sparse residual scans, even when every numeric dual is zero.
      w.charge (2 * reservation.nonzeros + 2 * A.size () + 4 * normal.size ());
      if (normal.size () != e.vars.size () || dual.size () != A.size ())
         throw Refusal ("dual dimensions");
      // Numeric multipliers are proposals. Clamp to nonnegative, interpret
      // dyadically, and repair EVERY residual by exact independent box rows.
      Q best = 0;
      for (size_t j = 0; j < normal.size (); ++j)
         best += maxq (normal[j] * e.lo[j], normal[j] * e.hi[j]);
      for (int sign : { 1, -1 })
      {
         Vec residual = normal;
         Q h = 0;
         for (size_t i = 0; i < A.size (); ++i)
         {
            w.checkpoint ();
            if (std::isfinite (dual[i]) && sign * dual[i] > 0)
            {
               Q lam = exact (sign * dual[i]) * scales[i];
               h = w.number (h + lam * b[i]);
               for (auto &kv : A[i])
                  residual[kv.first] = w.number (residual[kv.first] - lam * kv.second);
            }
         }
         for (size_t j = 0; j < normal.size (); ++j)
            if (residual[j] != 0)
               h = w.number (h + maxq (residual[j] * e.lo[j], residual[j] * e.hi[j]));
         best = minq (best, h);
      }
      return best;
   }
   ProposalLP (const ProposalLP &) = delete;
   ProposalLP &operator= (const ProposalLP &) = delete;
};
struct Cut
{
   std::map<SCIP_VAR *, double> a;
   double rhs;
};
std::vector<Cut>
certify (SCIP *scip, Data &data, const Component &comp, const Snapshot &current)
{
   Work &w = data.work;
   watchStop (scip, w);
   std::vector<Form> flow, selector;
   for (int i : comp.B)
      flow.push_back (expand (scip, data.vars[i], w));
   for (int i : comp.G)
   {
      Form f = expand (scip, data.vars[i], w);
      // SCIPvarIsBinary also accepts continuous implied-integer variables;
      // the integral handler does not check those. Only explicit native types
      // and a unit/complement mapping establish our selector slabs.
      auto *v = f.a.size () == 1 ? f.a.begin ()->first : nullptr;
      bool integral = v && (SCIPvarGetType (v) == SCIP_VARTYPE_BINARY
                            || SCIPvarGetType (v) == SCIP_VARTYPE_INTEGER)
                      && SCIPvarGetLbGlobal (v) >= 0. && SCIPvarGetUbGlobal (v) <= 1.;
      bool ok = f.a.empty () ? (f.c == 0 || f.c == 1)
                             : integral
                                   && ((f.a.begin ()->second == 1 && f.c == 0)
                                       || (f.a.begin ()->second == -1 && f.c == 1));
      if (!ok)
         throw Refusal ("selector mapping");
      selector.push_back (f);
   }
   Envelope e = envelope (scip, current, flow, selector, w);
   Form group;
   for (auto &f : selector)
      add (group, f, Q (1), w);
   Vec groupnormal (e.vars.size ());
   for (auto &kv : group.a)
      groupnormal[e.index.at (kv.first)] = kv.second;
   Q uppergroup, lowergroup;
   {
      ProposalLP global (scip, e, w, data, selector, -1);
      uppergroup = global.support (groupnormal) + group.c;
      lowergroup = -global.support (neg (groupnormal)) + group.c;
   }
   Q tau = maxq (absq (uppergroup - 1), absq (lowergroup - 1));
   if (comp.nulloption)
      tau = maxq (Q (0), uppergroup - 1);
   if (Q (selector.size ()) * e.eps + tau >= 1)
      throw Refusal ("partition acceptance envelope");
   int K = comp.G.size () + comp.nulloption;
   struct Direction
   {
      const Vec *dir;
      Vec n, h;
      Q scale, mappingError, constant;
   };
   w.charge (comp.normals.size () * (3 * e.vars.size () + K + 1));
   std::vector<Direction> directions;
   for (auto &dir : comp.normals)
   {
      w.checkpoint ();
      Form normal;
      for (size_t j = 0; j < comp.coordinates.free.size (); ++j)
         add (normal, flow[comp.coordinates.free[j]], dir[j], w);
      // Select the native dyadic normal before computing ANY support.
      Vec n (e.vars.size ());
      for (auto &kv : normal.a)
         n[e.index.at (kv.first)] = exact (kv.second.convert_to<double> ());
      Q size = 0;
      for (auto &v : n)
         size = maxq (size, absq (v));
      if (size == 0)
         continue;
      int ex = 0;
      std::frexp (size.convert_to<double> (), &ex);
      Q sc = exact (std::ldexp (1., -ex));
      for (auto &v : n)
         v = exact ((v * sc).convert_to<double> ());
      Q normalScale = sc, mappingError = 0;
      for (size_t j = 0; j < e.vars.size (); ++j)
      {
         Q residual = normalScale * normal.a[e.vars[j]] - n[j];
         mappingError += maxq (residual * e.lo[j], residual * e.hi[j]);
      }
      directions.push_back ({ &dir, n, {}, normalScale, mappingError, normal.c });
   }
   // Retain support values, never K dense LPs. The reservation also protects
   // future callers from retaining multiple LPs beyond the cumulative cap.
   for (int k = 0; k < K; ++k)
   {
      w.checkpoint ();
      ProposalLP lp (scip, e, w, data, selector, k);
      for (auto &direction : directions)
         direction.h.push_back (exact (up (lp.support (direction.n))));
   }
   std::vector<Cut> cuts;
   bool deep = false;
   for (auto &direction : directions)
   {
      w.checkpoint ();
      auto &dir = *direction.dir;
      auto &n = direction.n;
      auto &h = direction.h;
      Q normalScale = direction.scale, mappingError = direction.mappingError;
      Q sc;
      int ex;
      Form out;
      for (size_t j = 0; j < e.vars.size (); ++j)
         if (n[j] != 0)
         {
            out.a[e.vars[j]] = n[j];
            out.mag[e.vars[j]] = absq (n[j]);
         }
      Q delta = 0;
      for (auto &v : h)
         delta += e.eps * absq (v);
      if (comp.nulloption)
      {
         out.c = -h.back ();
         out.cmag = absq (h.back ());
         Q round = 0;
         Vec differences;
         for (int k = 0; k < K - 1; ++k)
         {
            Q d = exact ((h[k] - h.back ()).convert_to<double> ());
            round += absq (d - (h[k] - h.back ()));
            differences.push_back (d);
         }
         delta = (1 + e.eps) * round;
         for (auto &v : differences)
            delta += e.eps * absq (v);
         for (int k = 0; k < K - 1; ++k)
            add (out, selector[k], -differences[k], w);
      }
      else
         for (int k = 0; k < K; ++k)
            add (out, selector[k], -h[k], w);
      // Combine selector substitutions before storing; final rounding changes
      // are paid over B0, never silently discarded.
      Q extra = 0;
      std::map<SCIP_VAR *, Q> a;
      for (auto &kv : out.a)
      {
         Q stored = exact (kv.second.convert_to<double> ());
         int j = e.index.at (kv.first);
         extra += absq (stored - kv.second) * maxq (absq (e.lo[j]), absq (e.hi[j]));
         if (stored != 0)
            a[kv.first] = stored;
      }
      if (a.size () < 2)
         continue;
      Q largest = absq (delta - out.c);
      for (auto &kv : a)
         largest = maxq (largest, absq (kv.second));
      std::frexp (largest.convert_to<double> (), &ex);
      sc = exact (std::ldexp (1., -ex));
      Form final;
      for (auto &kv : a)
      {
         Q z = exact ((kv.second * sc).convert_to<double> ());
         if (z / sc != kv.second)
            throw Refusal ("inexact cut scaling");
         final.a[kv.first] = z;
         final.mag[kv.first] = absq (z);
      }
      final.ops = 4 * final.a.size () + 8;
      Q base = (delta + extra - out.c) * sc;
      Q unit = Q (1) / Q (Z (1) << 53), gamma = Q (final.ops) * unit / (1 - Q (final.ops) * unit);
      Q mag = magnitude (final, e),
        allow = (gamma * (mag + absq (base)) + Q (final.ops) / Q (Z (1) << 1074)) / (1 - gamma);
      double side = up (base + allow);
      final.c = -exact (side);
      final.cmag = absq (exact (side));
      if (magnitude (final, e) + error (final, e, w) >= e.S)
         throw Refusal ("clipped cut");
      Q min = 0, max = 0;
      Cut cut;
      for (auto &kv : final.a)
      {
         Q z = absq (kv.second);
         if (min == 0 || z < min)
            min = z;
         max = maxq (max, z);
         cut.a[kv.first] = kv.second.convert_to<double> ();
      }
      if (min == 0 || max / min > 1000000000)
         continue;
      cut.rhs = side;
      // An already accepted incumbent may use the LP-row bypass route.
      // Refuse a row that does not contain it in the actual stored variables.
      auto *best = SCIPgetBestSol (scip);
      if (best)
      {
         Q activity = 0;
         for (auto &kv : cut.a)
            activity += exact (kv.second) * exact (SCIPgetSolVal (scip, best, kv.first));
         if (activity > exact (side))
            continue;
      }
      // The actual stored row must retain the nominal joint-hull gap. Bound
      // every outward change, including aggregation and binary64 normal/side
      // rounding, back in the source free coordinates at the barycentre.
      Q mean = 0;
      for (auto &v : h)
         mean += v / K;
      Q certified
          = (mean + delta + extra + (exact (side) - base) / sc + mappingError) / normalScale
            + direction.constant;
      Q sup = dot (dir, comp.comparison[0], w), lo = 0, hi = 0;
      bool first = true;
      for (auto &p : comp.comparison)
         sup = maxq (sup, dot (dir, p, w));
      for (auto &pts : comp.points)
         for (auto &p : pts)
         {
            Vec reduced;
            for (int j : comp.coordinates.free)
               reduced.push_back (p[j]);
            Q value = dot (dir, reduced, w);
            if (first)
            {
               lo = hi = value;
               first = false;
            }
            lo = minq (lo, value);
            hi = maxq (hi, value);
         }
      deep |= sup - certified > maxq (Q (1) / 1000000, (hi - lo) / 20);
      cuts.push_back (cut);
   }
   w.checkpoint ();
   if (!deep)
      throw Refusal ("numerical depth");
   return cuts;
}
SCIP_DECL_CONSINIT (captureInit)
{
   auto *d = reinterpret_cast<Data *> (SCIPconshdlrGetData (conshdlr));
   if (d->enabled)
   {
      d->work = Work ();
      d->captured = false;
      d->applicable = false;
      d->acted = false;
      d->lastRun = -1;
      d->proposals = d->offered = d->applied = d->snapshots = 0;
      d->lpstorage = d->lppeak = 0;
      d->seconds = 0.;
      d->refusals.clear ();
   }
   return SCIP_OKAY;
}
SCIP_DECL_CONSINITPRE (captureInitpre)
{
   auto *d = reinterpret_cast<Data *> (SCIPconshdlrGetData (conshdlr));
   if (!d->enabled || d->captured || SCIPgetSubscipDepth (scip) > 0 || SCIPisReoptEnabled (scip))
      return SCIP_OKAY;
   auto t = Clock::now ();
   try
   {
      capture (scip, *d);
   }
   catch (const Refusal &e)
   {
      ++d->refusals[e.what ()];
   }
   catch (const std::bad_alloc &)
   {
      ++d->refusals["allocation"];
   }
   d->seconds += elapsed (t);
   return SCIP_OKAY;
}
SCIP_DECL_CONSEXIT (captureExit)
{
   auto *d = reinterpret_cast<Data *> (SCIPconshdlrGetData (conshdlr));
   if (d->enabled)
   {
      SCIPinfoMessage (scip, nullptr, "[feature] name=option-zonotopes applicable=%d acted=%d seconds=%.9f\n",
                       int (d->applicable), int (d->acted), d->seconds);
      SCIPinfoMessage (scip, nullptr, "option-zonotopes snapshots=%d proposals=%d offered=%d submitted=%d\n",
                       d->snapshots, d->proposals, d->offered, d->applied);
      for (auto &kv : d->refusals)
         SCIPinfoMessage (scip, nullptr, "option-zonotopes refused=%s count=%d\n", kv.first.c_str (),
                          kv.second);
   }
   for (auto *&v : d->vars)
      SCIP_CALL (SCIPreleaseVar (scip, &v));
   d->vars.clear ();
   d->comps.clear ();
   d->captured = false;
   return SCIP_OKAY;
}
SCIP_DECL_CONSFREE (captureFree)
{
   delete reinterpret_cast<Data *> (SCIPconshdlrGetData (conshdlr));
   SCIPconshdlrSetData (conshdlr, nullptr);
   return SCIP_OKAY;
}
SCIP_DECL_CONSENFOLP (captureEnfolp)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}
SCIP_DECL_CONSENFOPS (captureEnfops)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}
// SCIP calls none of the enforcement callbacks, since the handler needs constraints and never has any;
// the relaxation callback only keeps relaxation solutions enforceable by the remaining handlers.
SCIP_DECL_CONSENFORELAX (captureEnforelax)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}
SCIP_DECL_CONSCHECK (captureCheck)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}
SCIP_DECL_CONSLOCK (captureLock) { return SCIP_OKAY; }
SCIP_DECL_SEPAEXECLP (separateRoot)
{
   *result = SCIP_DIDNOTRUN;
   auto *d = reinterpret_cast<Data *> (SCIPsepaGetData (sepa));
   if (!d->enabled || d->comps.empty () || SCIPgetDepth (scip) != 0 || SCIPgetSubscipDepth (scip) > 0
       || SCIPinProbing (scip) || SCIPinDive (scip) || d->lastRun == SCIPgetNRuns (scip))
      return SCIP_OKAY;
   d->lastRun = SCIPgetNRuns (scip);
   auto t = Clock::now ();
   std::vector<Cut> staged;
   try
   {
      watchStop (scip, d->work);
      if (!SCIPpremiseLPChecks (scip) || SCIPisReoptEnabled (scip) || SCIPisExact (scip))
         throw Refusal ("unsupported acceptance settings");
      auto rows = nativeRows (scip, d->work);
      ++d->snapshots;
      for (auto &comp : d->comps)
      {
         try
         {
            auto cuts = certify (scip, *d, comp, rows);
            if (d->offered + (int)staged.size () + (int)cuts.size () > 4096)
               throw Refusal ("output budget");
            staged.insert (staged.end (), cuts.begin (), cuts.end ());
         }
         catch (const Refusal &e)
         {
            ++d->refusals[e.what ()];
            if (d->work.stopped)
               throw;
            if (d->work.left < 0)
               break;
         }
      }
   }
   catch (const Refusal &e)
   {
      if (d->work.stopped)
         staged.clear ();
      ++d->refusals[e.what ()];
   }
   catch (const std::bad_alloc &)
   {
      staged.clear ();
      ++d->refusals["allocation"];
   }
   d->seconds += elapsed (t);
   if (d->work.stopped || SCIPisStopped (scip))
      return SCIP_OKAY;
   *result = SCIP_DIDNOTFIND;
   for (auto &cut : staged)
   {
      ++d->offered;
      SCIP_ROW *row = nullptr;
      SCIP_Bool infeasible = FALSE;
      std::string name = "optionzonotope_" + std::to_string (d->offered);
      SCIP_CALL (SCIPcreateEmptyRowSepa (scip, &row, sepa, name.c_str (), -SCIPinfinity (scip), cut.rhs, TRUE,
                                         FALSE, FALSE));
      SCIP_CALL (SCIPcacheRowExtensions (scip, row));
      for (auto &kv : cut.a)
         SCIP_CALL (SCIPaddVarToRow (scip, row, kv.first, kv.second));
      SCIP_CALL (SCIPflushRowExtensions (scip, row));
      bool unchanged = SCIProwGetNNonz (row) == (int)cut.a.size () && SCIProwGetNNonz (row) >= 2
                       && SCIProwGetConstant (row) == 0.;
      for (int j = 0; j < SCIProwGetNNonz (row) && unchanged; ++j)
      {
         auto *v = SCIPcolGetVar (SCIProwGetCols (row)[j]);
         auto it = cut.a.find (v);
         unchanged = it != cut.a.end () && it->second == SCIProwGetVals (row)[j];
      }
      if (unchanged)
      {
         SCIP_CALL (SCIPaddRow (scip, row, TRUE, &infeasible));
         // SCIP normally globalizes every root cut on entry to sepastore.
         // Restore locality while the shared row is still staged, before the
         // LP consumes it. No pool insertion and no single-column conversion.
         // There is no public setter for the local flag; the public
         // SCIPmarkRowNotRemovableLocal changes only removability. This
         // internal call enforces the run-local lifetime pinned by the native
         // restart test (local flags, fresh row IDs, no pool additions).
         SCIP_CALL (SCIProwChgLocal (row, TRUE));
         ++d->applied;
         d->acted = true;
         *result = infeasible ? SCIP_CUTOFF : SCIP_SEPARATED;
      }
      SCIP_CALL (SCIPreleaseRow (scip, &row));
      if (infeasible)
         break;
   }
   return SCIP_OKAY;
}
} // namespace

extern "C" SCIP_RETCODE
SCIPincludeSepaOptionzonotopes (SCIP *scip)
{
   auto *d = new Data;
   SCIP_CONSHDLR *handler = nullptr;
   SCIP_SEPA *sepa = nullptr;
   SCIP_CALL (SCIPincludeConshdlrBasic (scip, &handler, "optionzonotopes",
                                        "native affine option hull capture", -100000001, -100000001, -1,
                                        TRUE, captureEnfolp, captureEnfops, captureCheck, captureLock,
                                        reinterpret_cast<SCIP_CONSHDLRDATA *> (d)));
   SCIP_CALL (SCIPsetConshdlrEnforelax (scip, handler, captureEnforelax));
   SCIP_CALL (SCIPsetConshdlrInit (scip, handler, captureInit));
   SCIP_CALL (SCIPsetConshdlrInitpre (scip, handler, captureInitpre));
   SCIP_CALL (SCIPsetConshdlrExit (scip, handler, captureExit));
   SCIP_CALL (SCIPsetConshdlrFree (scip, handler, captureFree));
   // No copy callbacks: the handler needs constraints and never has any, so a
   // sub-SCIP copy stays valid without it, and the helper and its root-local
   // LP rows are deliberately not installed in sub-SCIPs.
   SCIP_CALL (SCIPincludeSepaBasic (scip, &sepa, "optionzonotopes",
                                    "certified projected multiple-choice hull rows", 1000001, 0, 1., FALSE,
                                    FALSE, separateRoot, nullptr, reinterpret_cast<SCIP_SEPADATA *> (d)));
   SCIP_CALL (SCIPaddBoolParam (scip, "constraints/optionzonotopes/enabled",
                                "certify native multiple-choice hull rows", &d->enabled, FALSE, TRUE,
                                nullptr, nullptr));
   return SCIP_OKAY;
}
