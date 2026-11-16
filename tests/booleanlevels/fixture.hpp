/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#ifndef BOOLEANLEVELS_TEST_FIXTURE_HPP
#define BOOLEANLEVELS_TEST_FIXTURE_HPP
#include "scip/cons_nonlinear.h"
#include "scip/pub_presol.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <string>
#include <vector>
#define CALL(x) do { if ((x) != SCIP_OKAY) std::abort(); } while (0)
struct LevelFixture
{
   SCIP *scip = nullptr;
   SCIP_VAR *z = nullptr;
   std::vector<SCIP_VAR *> x;
   double lower = 0, upper = 0;
   bool maximize;
   LevelFixture(bool max = false, const std::string &extra = "", int sides = 0, double offset = 0, int columns = 128)
       : x(columns), maximize(max)
   {
      CALL(SCIPcreate(&scip));
      CALL(SCIPincludeDefaultPlugins(scip));
      CALL(SCIPcreateProbBasic(scip, "level_publication"));
      CALL(SCIPsetIntParam(scip, "display/verblevel", 0));
      if (max) CALL(SCIPsetObjsense(scip, SCIP_OBJSENSE_MAXIMIZE));
      for (int i = 0; i < int(x.size()); ++i)
      {
         std::string name = "x" + std::to_string(i);
         CALL(SCIPcreateVarBasic(scip, &x[i], name.c_str(), -SCIPinfinity(scip), SCIPinfinity(scip),
                                 0, SCIP_VARTYPE_INTEGER));
         CALL(SCIPaddVar(scip, x[i]));
         CALL(SCIPchgVarLb(scip, x[i], 0));
         CALL(SCIPchgVarUb(scip, x[i], 1));
      }
      CALL(SCIPcreateVarBasic(scip, &z, "z", -SCIPinfinity(scip), SCIPinfinity(scip), 1,
                              SCIP_VARTYPE_CONTINUOUS));
      CALL(SCIPaddVar(scip, z));
      if (offset) CALL(SCIPaddOrigObjoffset(scip, offset));
      std::string text = "[nonlinear] <source>: <z>";
      for (int i = 0; i + 1 < int(x.size()); ++i)
      {
         std::string u = "<x" + std::to_string((37*i)%int(x.size())) + ">";
         std::string v = "<x" + std::to_string((37*(i+1))%int(x.size())) + ">";
         text += (max ? " - " : " + ") + u + (max ? " - " : " + ") + v
                 + (max ? " + 2*" : " - 2*") + u + "*" + v;
      }
      text += extra + (max ? " <= 0;" : " >= 0;");
      SCIP_CONS *row = nullptr;
      SCIP_Bool success = FALSE;
      CALL(SCIPparseCons(scip, &row, text.c_str(), TRUE, TRUE, TRUE, TRUE, TRUE,
                         FALSE, FALSE, FALSE, FALSE, FALSE, &success));
      assert(success);
      // 1: equality; 2: ranged; 3: both sides infinite by SCIP's convention.
      if (sides == 1)
      {
         CALL(SCIPchgLhsNonlinear(scip, row, 0));
         CALL(SCIPchgRhsNonlinear(scip, row, 0));
      }
      if (sides == 2)
      {
         CALL(SCIPchgLhsNonlinear(scip, row, max ? -1000 : 0));
         CALL(SCIPchgRhsNonlinear(scip, row, max ? 0 : 1000));
      }
      if (sides == 3)
      {
         CALL(SCIPchgLhsNonlinear(scip, row, -1e20));
         CALL(SCIPchgRhsNonlinear(scip, row, 1e20));
      }
      CALL(SCIPaddCons(scip, row));
      CALL(SCIPreleaseCons(scip, &row));
      CALL(SCIPsetBoolParam(scip, "presolving/booleanlowreach/enabled", TRUE));
      CALL(SCIPsetBoolParam(scip, "presolving/booleanlowreach/levels", TRUE));
      CALL(SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE));
      CALL(SCIPsetRealParam(scip, "limits/time", 30));
   }
   void incumbent(double value, bool inverted = false, double r = 0)
   {
      SCIP_SOL *sol = nullptr;
      CALL(SCIPcreateOrigSol(scip, &sol, nullptr));
      for (int i = 0; i < int(x.size()); ++i)
         CALL(SCIPsetSolVal(scip, sol, x[(37*i)%int(x.size())], inverted ? 1-i%2 : i%2));
      if (r) CALL(SCIPsetSolVal(scip, sol, x[0], r));
      CALL(SCIPsetSolVal(scip, sol, z, value));
      SCIP_Bool stored = FALSE;
      CALL(SCIPaddSolFree(scip, &sol, &stored));
      assert(stored);
   }
   static SCIP_DECL_PRESOLEXEC(observe)
   {
      auto *f = reinterpret_cast<LevelFixture *>(SCIPpresolGetData(presol));
      SCIP_VAR *v = nullptr;
      CALL(SCIPgetTransformedVar(scip, f->z, &v));
      f->lower = SCIPvarGetLbGlobal(v);
      f->upper = SCIPvarGetUbGlobal(v);
      if (SCIPgetBestSol(scip))
      {
         SCIP_Bool feasible = FALSE;
         CALL(SCIPcheckSol(scip, SCIPgetBestSol(scip), FALSE, TRUE, TRUE, TRUE, TRUE, &feasible));
         assert(feasible);
      }
      *result = SCIP_DIDNOTFIND;
      CALL(SCIPinterruptSolve(scip));
      return SCIP_OKAY;
   }
   void run()
   {
      SCIP_PRESOL *observer = nullptr;
      CALL(SCIPincludePresolBasic(scip, &observer, "levelobserver", "inspect before generic presolve",
                                 99999998, 1, SCIP_PRESOLTIMING_FAST, observe,
                                 reinterpret_cast<SCIP_PRESOLDATA *>(this)));
      CALL(SCIPpresolve(scip));
   }
   bool tightened() const
   {
      return SCIPpresolGetNChgBds(SCIPfindPresol(scip, "booleanlowreachlevels")) != 0;
   }
   ~LevelFixture()
   {
      for (auto &v : x) CALL(SCIPreleaseVar(scip, &v));
      CALL(SCIPreleaseVar(scip, &z));
      CALL(SCIPfree(&scip));
   }
};
#endif
