/* Native premise admission: c++14, SCIP headers and libscip; no Criterion needed. */
#include "scip/presol_mixfix.cpp"
#include "scip/scipdefplugins.h"
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <cassert>
#include <iostream>

int main() {
   int checks = 0;
   for (int mode = 0; mode < 4; ++mode) {
      SCIP *scip = nullptr;
      SCIP_CALL_ABORT(SCIPcreate(&scip));
      SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
      SCIPsetMessagehdlrQuiet(scip, TRUE);
      SCIP_CALL_ABORT(SCIPcreateProbBasic(scip, "premise-flags"));
      SCIP_VAR *variable = nullptr;
      SCIP_CALL_ABORT(SCIPcreateVarBasic(scip, &variable, "z", 0, 1, 0, SCIP_VARTYPE_BINARY));
      SCIP_CALL_ABORT(SCIPaddVar(scip, variable));
      SCIP_CONS *constraint = nullptr;
      SCIP_Real coefficient = 1;
      SCIP_CALL_ABORT(SCIPcreateConsLinear(scip, &constraint, "premise", 1, &variable,
                                         &coefficient, -SCIPinfinity(scip), 1,
                                         TRUE, TRUE, TRUE, mode != 1, TRUE,
                                         mode == 2, mode == 3, FALSE, FALSE, FALSE));
      SCIP_CALL_ABORT(SCIPaddCons(scip, constraint));
      // Insertion globalizes an original row; set the local flag explicitly
      // through the public API to exercise capture's scope refusal.
      if (mode == 2)
         SCIP_CALL_ABORT(SCIPsetConsLocal(scip, constraint, TRUE));
      assert(SCIPconsIsChecked(constraint) == (mode != 1));
      assert(SCIPconsIsLocal(constraint) == (mode == 2));
      assert(SCIPconsIsModifiable(constraint) == (mode == 3));
      bool refused = false;
      try {
         mixfix::Budget budget;
         Capture capture(scip, budget);
         auto problem = capture.run();
         assert(problem.rows.size() == 1);
      } catch (const mixfix::Refusal &) {
         refused = true;
      }
      assert(refused == (mode != 0));
      ++checks;
      SCIP_CALL_ABORT(SCIPreleaseCons(scip, &constraint));
      SCIP_CALL_ABORT(SCIPreleaseVar(scip, &variable));
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
   std::cout << checks << " native original-row admission checks passed\n";
}
