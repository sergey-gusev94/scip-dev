// Native cutoff regression on an unmodified baseline, using the production
// adapter's independently checked witness and outward bound as test inputs.
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <cmath>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <vector>
static double external_bound;
static bool published = false;
static SCIP_DECL_RELAXEXEC(publish)
{
   (void)relax;
   *result = SCIP_DIDNOTRUN;
   *lowerbound = -SCIPinfinity(scip);
   if (published || SCIPgetDepth(scip) != 0)
      return SCIP_OKAY;
   published = true;
   double internal = std::nextafter(SCIPtransformObj(scip, external_bound), -INFINITY);
   std::cout << std::setprecision(17) << "publication integral=" << SCIPisObjIntegral(scip)
             << " origscale=" << SCIPgetOrigObjscale(scip) << " transscale=" << SCIPgetTransObjscale(scip)
             << " origoffset=" << SCIPgetOrigObjoffset(scip) << " transoffset=" << SCIPgetTransObjoffset(scip)
             << " internal=" << internal << " cutoff=" << SCIPgetCutoffbound(scip) << '\n';
   SCIP_CALL(SCIPupdateNodeLowerbound(scip, SCIPgetCurrentNode(scip), internal));
   *result = SCIP_SUCCESS;
   return SCIP_OKAY;
}
static SCIP_RETCODE run(int argc, char **argv)
{
   if (argc != 6)
      return SCIP_ERROR;
   SCIP *scip = nullptr;
   SCIP_RELAX *relax = nullptr;
   SCIP_CALL(SCIPcreate(&scip));
   SCIP_CALL(SCIPincludeDefaultPlugins(scip));
   SCIP_CALL(SCIPsetIntParam(scip, "display/verblevel", 0));
   SCIP_CALL(SCIPsetIntParam(scip, "parallel/maxnthreads", 1));
   SCIP_CALL(SCIPsetRealParam(scip, "limits/time", 60));
   SCIP_CALL(SCIPsetRealParam(scip, "limits/gap", 0));
   SCIP_CALL(SCIPsetLongintParam(scip, "limits/nodes", 1));
   SCIP_CALL(SCIPsetBoolParam(scip, "misc/scaleobj", std::atoi(argv[5]) != 0));
   SCIP_CALL(SCIPreadProb(scip, argv[1], nullptr));
   if (std::atoi(argv[5]) == 2)
      for (int i = 0; i < SCIPgetNOrigVars(scip); ++i)
      {
         auto *v = SCIPgetOrigVars(scip)[i];
         if (SCIPvarGetObj(v) == 1.0)
         {
            SCIP_CALL(SCIPchgVarObj(scip, v, std::sqrt(2.0)));
         }
      }

   std::ifstream file(argv[2]);
   std::size_t n;
   file >> n;
   std::vector<double> values(n);
   for (auto &value : values)
      file >> value;
   if (!file || n != static_cast<std::size_t>(SCIPgetNOrigVars(scip)))
      return SCIP_ERROR;
   SCIP_SOL *sol = nullptr;
   SCIP_CALL(SCIPcreateOrigSol(scip, &sol, nullptr));
   for (int v = 0; v < SCIPgetNOrigVars(scip); ++v)
   {
      auto var = SCIPgetOrigVars(scip)[v];
      auto index = std::strtoul(SCIPvarGetName(var) + 1, nullptr, 10);
      if (index >= n)
         return SCIP_ERROR;
      SCIP_CALL(SCIPsetSolVal(scip, sol, var, values[index]));
   }
   SCIP_Bool feasible = FALSE, stored = FALSE;
   SCIP_CALL(SCIPcheckSolOrig(scip, sol, &feasible, TRUE, TRUE));
   if (!feasible)
      return SCIP_ERROR;
   double z = SCIPgetSolOrigObj(scip, sol);
   external_bound = std::strtod(argv[3], nullptr);
   if (std::atoi(argv[4]))
   {
      SCIP_CALL(SCIPaddSol(scip, sol, &stored));
   }
   SCIP_CALL(SCIPfreeSol(scip, &sol));
   SCIP_CALL(SCIPincludeRelaxBasic(scip, &relax, "rootpub", "publication ABI diagnostic", 1000000, 0, publish,
                                   nullptr));
   SCIP_CALL(SCIPsolve(scip));
   std::cout << std::setprecision(17) << "result status=" << SCIPgetStatus(scip) << " witness=" << z
             << " checked=" << feasible << " stored=" << stored << " published=" << published
             << " primal=" << SCIPgetPrimalbound(scip) << " dual=" << SCIPgetDualbound(scip)
             << " nodes=" << SCIPgetNNodes(scip) << " seconds=" << SCIPgetSolvingTime(scip) << '\n';
   SCIP_CALL(SCIPfree(&scip));
   return SCIP_OKAY;
}
int main(int argc, char **argv) { return run(argc, argv) == SCIP_OKAY ? 0 : 1; }
