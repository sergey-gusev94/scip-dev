/* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * */
/*                                                                           */
/*                  This file is part of the program and library             */
/*         SCIP --- Solving Constraint Integer Programs                      */
/*                                                                           */
/*  Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)                      */
/*                                                                           */
/*  Licensed under the Apache License, Version 2.0 (the "License");          */
/*  you may not use this file except in compliance with the License.         */
/*  You may obtain a copy of the License at                                  */
/*                                                                           */
/*      http://www.apache.org/licenses/LICENSE-2.0                           */
/*                                                                           */
/*  Unless required by applicable law or agreed to in writing, software      */
/*  distributed under the License is distributed on an "AS IS" BASIS,        */
/*  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. */
/*  See the License for the specific language governing permissions and      */
/*  limitations under the License.                                           */
/*                                                                           */
/*  You should have received a copy of the Apache-2.0 license                */
/*  along with SCIP; see the file LICENSE. If not visit scipopt.org.         */
/*                                                                           */
/* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * */

/**@file   flower_domain_zero.c
 * @brief  domain-only zero products are not normalized product edges
 */

#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/expr_var.h"
#include "scip/expr_pow.h"
#include "scip/expr_product.h"
#include "scip/cons_nonlinear.h"
#include "scip/sepa_flower.c"
#include "include/scip_test.h"

Test(flower_domain_zero, exclude_zero_edge)
{
   SCIP* scip;
   SCIP_VAR* x;
   SCIP_VAR* y;
   SCIP_EXPR* xexpr;
   SCIP_EXPR* yexpr;
   SCIP_EXPR* sqrtexpr;
   SCIP_EXPR* zeroexpr;
   SCIP_EXPR* ordinaryexpr;
   SCIP_EXPR* children[2];
   SCIP_CONS* conszero;
   SCIP_CONS* consordinary;
   SCIP_CONS* transformedordinary;
   SCIP_VAR* ordinaryaux;
   SCIP_SEPADATA* sepadata;
   SCIP_Bool cutoff;
   SCIP_HYPERGRAPH_EDGEDATA* data;

   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "zero-product-flower") );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPsetPresolving(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetHeuristics(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetSeparating(scip, SCIP_PARAMSETTING_OFF, TRUE) );
   SCIP_CALL( SCIPsetBoolParam(scip, "separating/flower/scanproduct", TRUE) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &x, "x", 1.0, 2.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPcreateVarBasic(scip, &y, "y", -1.0, 2.0, 0.0, SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip, x) );
   SCIP_CALL( SCIPaddVar(scip, y) );
   SCIP_CALL( SCIPcreateExprVar(scip, &xexpr, x, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprVar(scip, &yexpr, y, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprPow(scip, &sqrtexpr, yexpr, 0.5, NULL, NULL) );
   children[0] = xexpr;
   children[1] = sqrtexpr;
   SCIP_CALL( SCIPcreateExprProduct(scip, &zeroexpr, 2, children, 0.0, NULL, NULL) );
   SCIP_CALL( SCIPcreateExprProduct(scip, &ordinaryexpr, 2, children, 1.0, NULL, NULL) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &conszero, "zero", zeroexpr, -SCIPinfinity(scip), 1.0) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip, &consordinary, "ordinary", ordinaryexpr, -SCIPinfinity(scip), 10.0) );
   SCIP_CALL( SCIPaddCons(scip, conszero) );
   SCIP_CALL( SCIPaddCons(scip, consordinary) );
   SCIP_CALL( TESTscipSetStage(scip, SCIP_STAGE_SOLVING, FALSE) );
   SCIP_CALL( SCIPgetTransformedCons(scip, consordinary, &transformedordinary) );
   SCIP_CALL( SCIPconstructLP(scip, &cutoff) );
   cr_assert_not(cutoff);
   ordinaryaux = SCIPgetExprAuxVarNonlinear(SCIPgetExprNonlinear(transformedordinary));
   cr_assert_not_null(ordinaryaux);
   sepadata = SCIPsepaGetData(SCIPfindSepa(scip, "flower"));
   cr_assert_null(sepadata->hypergraph);
   SCIP_CALL( constructHypergraph(scip, sepadata) );
   /* Only the ordinary product is a scalable hyperedge. The domain-only zero must be absent. */
   cr_assert_eq(SCIPhypergraphGetNEdges(sepadata->hypergraph), 1);
   data = SCIPhypergraphEdgeData(sepadata->hypergraph, 0);
   cr_expect_eq(data->coefficient, 1.0);
   cr_expect_eq(data->var, ordinaryaux);
   SCIP_CALL( SCIPreleaseCons(scip, &consordinary) );
   SCIP_CALL( SCIPreleaseCons(scip, &conszero) );
   SCIP_CALL( SCIPreleaseExpr(scip, &ordinaryexpr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &zeroexpr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &sqrtexpr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &yexpr) );
   SCIP_CALL( SCIPreleaseExpr(scip, &xexpr) );
   SCIP_CALL( SCIPreleaseVar(scip, &y) );
   SCIP_CALL( SCIPreleaseVar(scip, &x) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_expect_eq(BMSgetMemoryUsed(), 0);
}
