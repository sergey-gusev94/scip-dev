/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#ifndef SCIP_FLOOR_AUDIT_HPP
#define SCIP_FLOOR_AUDIT_HPP

#include "scip/cons_linear.h"
#include "scip/pub_event.h"
#include "scip/pub_var.h"
#include "scip/scip.h"
#include "scip/solution_adoption.h"
#include <boost/multiprecision/cpp_int.hpp>
#include <cmath>
#include <utility>
#include <vector>

namespace scip_floor
{
/** Audits a published floor in its original coordinates, even after presolve rewrites the row. */
class Audit
{
   using Rational = boost::multiprecision::cpp_rational;

   std::vector<std::pair<SCIP_VAR*, Rational>> terms;
   Rational lhs = 0;
   const char* name;
   SCIP_EVENTHDLR* handler = nullptr;
   int filterpos = -1;

   static SCIP_DECL_EVENTEXEC(check)
   {
      auto& audit = *reinterpret_cast<Audit*>(SCIPeventhdlrGetData(eventhdlr));
      const char* reason = "stored solution below the certified floor or activity unavailable";
      try
      {
         if( audit.accepts(scip, SCIPeventGetSol(event)) )
            return SCIP_OKAY;
      }
      catch( const std::bad_alloc& )
      {
         reason = "audit allocation failed";
      }

      SCIPmarkBoundAuditFailed(scip);
      SCIPwarningMessage(scip, "%s: %s, solve stopped\n", audit.name, reason);
      return SCIP_OKAY;
   }

   static SCIP_DECL_EVENTEXIT(exit)
   {
      auto& audit = *reinterpret_cast<Audit*>(SCIPeventhdlrGetData(eventhdlr));
      if( audit.filterpos >= 0 )
      {
         SCIP_CALL( SCIPdropEvent(scip, SCIP_EVENTTYPE_SOLFOUND, eventhdlr, nullptr, audit.filterpos) );
         audit.filterpos = -1;
      }
      audit.terms.clear();
      return SCIP_OKAY;
   }

public:
   explicit Audit(const char* feature) : name(feature) {}

   SCIP_RETCODE include(SCIP* scip)
   {
      SCIP_CALL( SCIPincludeEventhdlrBasic(scip, &handler, name, "audit later solutions against the floor",
         check, reinterpret_cast<SCIP_EVENTHDLRDATA*>(this)) );
      SCIP_CALL( SCIPsetEventhdlrExit(scip, handler, exit) );
      return SCIP_OKAY;
   }

   /** Snapshot the verified row before adding it, while each variable still maps identically to an original. */
   bool snapshot(SCIP* scip, SCIP_CONS* cons)
   {
      terms.clear();
      lhs = Rational(SCIPgetLhsLinear(scip, cons));
      const int nvars = SCIPgetNVarsLinear(scip, cons);
      SCIP_VAR** vars = SCIPgetVarsLinear(scip, cons);
      const double* coefs = SCIPgetValsLinear(scip, cons);
      terms.reserve(nvars);
      for( int j = 0; j < nvars; ++j )
      {
         SCIP_VAR* orig = vars[j];
         double scalar = 1.0;
         double constant = 0.0;
         if( SCIPvarGetOrigvarSum(&orig, &scalar, &constant) != SCIP_OKAY
            || orig == nullptr || scalar != 1.0 || constant != 0.0 )
            return false;
         terms.emplace_back(orig, Rational(coefs[j]));
      }
      return true;
   }

   bool accepts(SCIP* scip, SCIP_SOL* sol) const
   {
      Rational activity = 0;
      for( const auto& term : terms )
      {
         const double value = SCIPgetSolVal(scip, sol, term.first);
         if( !std::isfinite(value) || SCIPisInfinity(scip, std::fabs(value)) || value == SCIP_UNKNOWN || value == SCIP_INVALID )
            return false;
         activity += term.second * Rational(value);
      }
      return activity >= lhs;
   }

   /** Subscribe once the row is installed, covering presolving and all subsequent search runs. */
   SCIP_RETCODE arm(SCIP* scip)
   {
      return SCIPcatchEvent(scip, SCIP_EVENTTYPE_SOLFOUND, handler, nullptr, &filterpos);
   }
};
}

#endif
