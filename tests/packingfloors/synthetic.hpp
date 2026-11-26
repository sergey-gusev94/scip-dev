// Shared recognized packing fixtures for the native owner and lifecycle tests.
#pragma once
#include "scip/event_packingfloors.h"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <algorithm>
#include <cassert>
#include <string>
#include <vector>

static SCIP_VAR* addVariable(SCIP* scip, const std::string& name, double lo, double hi, double obj = 0)
{
   SCIP_VAR* var = nullptr;
   assert(SCIPcreateVarBasic(scip, &var, name.c_str(), lo, hi, obj, SCIP_VARTYPE_CONTINUOUS) == SCIP_OKAY);
   assert(SCIPaddVar(scip, var) == SCIP_OKAY);
   SCIP_VAR* result = var;
   SCIPreleaseVar(scip, &var);
   return result;
}

static void addRow(SCIP* scip, const std::string& row)
{
   SCIP_CONS* cons = nullptr;
   SCIP_Bool success = FALSE;
   std::string text = "[nonlinear] <row" + std::to_string(SCIPgetNOrigConss(scip)) + ">: " + row + ";";
   assert(SCIPparseCons(scip, &cons, text.c_str(), TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE,
                        &success) == SCIP_OKAY);
   assert(success);
   assert(SCIPaddCons(scip, cons) == SCIP_OKAY);
   SCIPreleaseCons(scip, &cons);
}

static SCIP* synthetic(const std::string& variant, int blocks = 1, int n = 4)
{
   SCIP* scip = nullptr;
   assert(SCIPcreate(&scip) == SCIP_OKAY);
   SCIPincludeDefaultPlugins(scip);
   if(!SCIPfindEventhdlr(scip, "packingfloors"))
      SCIPincludeEventhdlrPackingfloors(scip);
   SCIPcreateProbBasic(scip, "synthetic packing");
   SCIPsetIntParam(scip, "display/verblevel", 0);
   SCIPsetIntParam(scip, "presolving/maxrounds", 0);
   SCIPsetLongintParam(scip, "limits/nodes", 20);
   SCIPsetRealParam(scip, "limits/time", 10);
   SCIPsetRealParam(scip, "limits/memory", 4000);
   SCIPsetIntParam(scip, "lp/threads", 1);
   SCIPsetBoolParam(scip, "constraints/packingfloors/enabled", TRUE);
   // These fixtures check the carrier-bound mode; the outside-tree default is checked separately.
   SCIPsetBoolParam(scip, "constraints/packingfloors/outsidetree", FALSE);
   bool fixed = variant == "fixed carrier";
   if(fixed)
      SCIPsetIntParam(scip, "presolving/maxrounds", 1);
   addVariable(scip, "z", fixed ? 10 : -10, fixed ? 10 : 100, variant == "scaled objective" ? 2 : 1);
   if(variant == "max objective")
      SCIPsetObjsense(scip, SCIP_OBJSENSE_MAXIMIZE);
   for(int k = 0; k < blocks; ++k)
   {
      std::string prefix = "b" + std::to_string(k);
      double lb = variant == "negative sides" ? -3 : .5;
      for(int i = 0; i < n; ++i)
      {
         bool pin = variant == "fixed coordinate" && i == 0;
         addVariable(scip, prefix + "x" + std::to_string(i), lb, pin ? lb : 6);
         addVariable(scip, prefix + "y" + std::to_string(i), lb, pin ? lb : 6);
      }
      double sideHi = variant == "unbounded" ? SCIPinfinity(scip) : 6;
      double sideLo = variant == "negative sides" ? -2 : 1;
      addVariable(scip, prefix + "W", sideLo, sideHi);
      if(variant != "square")
         addVariable(scip, prefix + "H", sideLo, sideHi);
      addVariable(scip, prefix + "A", 0, 100);
      std::vector<std::string> rows;
      for(int i = 0; i < n; ++i)
      {
         std::string xi = "<" + prefix + "x" + std::to_string(i) + ">",
                     yi = "<" + prefix + "y" + std::to_string(i) + ">";
         rows.push_back(xi + " - <" + prefix + "W> <= -0.5");
         rows.push_back(yi + " - <" + prefix + "H> <= -0.5");
         for(int j = 0; j < i; ++j)
         {
            if(variant == "incomplete" && i == 1 && j == 0)
               continue;
            std::string scale = variant == "nonunit" ? "2" : "1";
            rows.push_back(scale + "*(" + xi + "-<" + prefix + "x" + std::to_string(j) + ">)^2 + " + scale + "*(" + yi +
                           "-<" + prefix + "y" + std::to_string(j) + ">)^2 >= " + scale);
         }
      }
      rows.push_back("<" + prefix + "A> - <" + prefix + "W>*<" + prefix + "H> == 0");
      rows.push_back("<z> - <" + prefix + (variant == "infinite row side" ? "A> <= 1e20" : "A> == -1.25"));
      if(variant == "permuted")
         std::reverse(rows.begin(), rows.end());
      for(auto row : rows)
      {
         if(variant == "square")
         {
            const std::string height = "<" + prefix + "H>";
            size_t position;
            while((position = row.find(height)) != std::string::npos)
               row.replace(position, height.size(), "<" + prefix + "W>");
         }
         addRow(scip, row);
      }
   }
   return scip;
}
