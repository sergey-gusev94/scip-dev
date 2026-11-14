/** Regressions for scipopt/scip#285, including the nauty wrong-optimum model. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/prop_symmetry.h"
#include "scip/symmetry_graph.h"
#include "include/scip_test.h"

static void addCons(SCIP* scip, const char* text)
{
   SCIP_CONS* cons;
   SCIP_Bool success;
   SCIP_CALL( SCIPparseCons(scip, &cons, text, TRUE, TRUE, TRUE, TRUE, TRUE,
         FALSE, FALSE, FALSE, FALSE, FALSE, &success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip, cons) );
   SCIP_CALL( SCIPreleaseCons(scip, &cons) );
}

static void createModel(SCIP** scip, const char* constraint, SCIP_Bool signedvars)
{
   SCIP_VAR* var;
   int i;
   SCIP_CALL( SCIPcreate(scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(*scip) );
   SCIP_CALL( SCIPsetIntParam(*scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPcreateProbBasic(*scip, "duplicates") );
   SCIP_CALL( SCIPsetObjsense(*scip, SCIP_OBJSENSE_MAXIMIZE) );
   for( i = 0; i < 2; ++i )
   {
      SCIP_CALL( SCIPcreateVarBasic(*scip, &var, i == 0 ? "x" : "y",
            signedvars ? -10.0 : 1.0, signedvars ? 10.0 : 8.0,
            signedvars ? 0.0 : 1.0, SCIP_VARTYPE_INTEGER) );
      SCIP_CALL( SCIPaddVar(*scip, var) );
      SCIP_CALL( SCIPreleaseVar(*scip, &var) );
   }
   addCons(*scip, constraint);
   if( !signedvars )
      addCons(*scip, "[linear] <c2>: <x>[I] + <y>[I] <= 16;");
}

static void checkSymmetry(const char* constraint, SCIP_Bool hasswap)
{
   SCIP* scip;
   int nperms;
   int** perms;
   int npermvars;
   SCIP_VAR** permvars;
   createModel(&scip, constraint, FALSE);
   addCons(scip, "[linear] <c3>: <x>[I] + <y>[I] <= 15;");
   SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 0) );
   SCIP_CALL( SCIPpresolve(scip) );
   SCIP_CALL( SCIPgetSymmetry(scip, &npermvars, &permvars, NULL, &nperms, &perms,
         NULL, NULL, NULL, NULL, NULL, NULL, NULL) );
   cr_expect_eq(nperms, hasswap ? 1 : 0);
   SCIP_CALL( SCIPfree(&scip) );
}

Test(repeatedvars, unequal_multiplicities)
{
   checkSymmetry("[nonlinear] <c1>: <x>*<x>*<x>*<y>*<y> <= 800;", FALSE);
}
Test(repeatedvars, symmetric_repeated_products)
{
   checkSymmetry("[nonlinear] <c1>: <x>*<x>*<y> + <y>*<y>*<x> <= 800;", TRUE);
   checkSymmetry("[nonlinear] <c1>: <x>*<x>*<x>*<y>*<y> + <y>*<y>*<y>*<x>*<x> <= 800;", TRUE);
}

static void checkOptimum(SCIP_Bool earlysymmetry)
{
   SCIP* scip;
   createModel(&scip, "[nonlinear] <c1>: <x>*<x>*<y> <= 8;", FALSE);
   if( earlysymmetry )
      SCIP_CALL( SCIPsetIntParam(scip, "propagating/symmetry/symtiming", 0) );
   else
      SCIP_CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 0) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_expect_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), 9.0, 1e-6, "expected 9, got %.17g", SCIPgetPrimalbound(scip));
   SCIP_CALL( SCIPfree(&scip) );
}
Test(repeatedvars, upstream_optimum) { checkOptimum(FALSE); }
Test(repeatedvars, early_symmetry_optimum) { checkOptimum(TRUE); }

Test(repeatedvars, signed_squares)
{
   SCIP* scip;
   SYM_GRAPH* graph;
   SCIP_Bool success;
   int root = -1;
   int i;
   int j;
   createModel(&scip, "[nonlinear] <c1>: <x>*<x> + 2*<y>*<y> >= 2;", TRUE);
   SCIP_CALL( SCIPtransformProb(scip) );
   SCIP_CALL( SCIPcreateSymgraph(scip, SYM_SYMTYPE_SIGNPERM, &graph,
         SCIPgetVars(scip), SCIPgetNVars(scip), 20, 20, 1, 50) );
   SCIP_CALL( SCIPgetConsSignedPermsymGraph(scip, SCIPgetConss(scip)[0], graph, &success) );
   cr_assert(success);
   /* The only neighbor of the constraint node is the root sum. A square must not add linear terms to it. */
   for( i = 0; i < SCIPgetSymgraphNEdges(graph); ++i )
   {
      int a = SCIPgetSymgraphEdgeFirst(graph, i);
      int b = SCIPgetSymgraphEdgeSecond(graph, i);
      if( a == 0 ) root = b;
      if( b == 0 ) root = a;
   }
   cr_assert_geq(root, 0);
   for( i = 0; i < SCIPgetSymgraphNEdges(graph); ++i )
   {
      int a = SCIPgetSymgraphEdgeFirst(graph, i);
      int b = SCIPgetSymgraphEdgeSecond(graph, i);
      cr_expect_not((a == root && b < 0) || (b == root && a < 0));
   }
   SCIP_CALL( SCIPcomputeSymgraphColors(scip, graph, (SYM_SPEC) 0) );
   /* Every backend must receive a simple graph, including for signed squares. */
   for( i = 0; i < SCIPgetSymgraphNEdges(graph); ++i )
      for( j = 0; j < i; ++j )
      {
         int a = SCIPgetSymgraphEdgeFirst(graph, i);
         int b = SCIPgetSymgraphEdgeSecond(graph, i);
         int c = SCIPgetSymgraphEdgeFirst(graph, j);
         int d = SCIPgetSymgraphEdgeSecond(graph, j);
         cr_expect_not((a == c && b == d) || (a == d && b == c));
      }
   SCIP_CALL( SCIPfreeSymgraph(scip, &graph) );
   SCIP_CALL( SCIPfree(&scip) );
}
