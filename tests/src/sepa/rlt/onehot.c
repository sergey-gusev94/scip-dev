/* Native set-row RLT identity and tolerance regressions.
 * SPDX-License-Identifier: Apache-2.0
 */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/sepa_rlt.c"
#ifdef ONEHOT_STANDALONE
#include <assert.h>
#define Test(suite, name) static void test_##name(void)
#define cr_assert(x) assert(x)
#define cr_assert_eq(x, y) assert((x) == (y))
#include "include/scip_test.c"
#else
#include "include/scip_test.h"
#endif
#define CALL(x) do { SCIP_RETCODE ret = (x); cr_assert_eq(ret, SCIP_OKAY); } while(0)

static void create(SCIP** scip)
{
   CALL( SCIPcreate(scip) ); CALL( SCIPincludeDefaultPlugins(*scip) );
   CALL( SCIPcreateProbBasic(*scip, "onehot unit") );
   CALL( SCIPsetPresolving(*scip, SCIP_PARAMSETTING_OFF, TRUE) );
   CALL( SCIPsetHeuristics(*scip, SCIP_PARAMSETTING_OFF, TRUE) );
   CALL( SCIPsetIntParam(*scip, "display/verblevel", 0) );
}
static SCIP_VAR* variable(SCIP* scip, const char* name, SCIP_Bool binary)
{
   SCIP_VAR* v;
   if( binary )
   { CALL( SCIPcreateVarBasic(scip, &v, name, 0.0, 1.0, 0.0, SCIP_VARTYPE_BINARY) ); }
   else
   { CALL( SCIPcreateVarImpl(scip, &v, name, 0.0, 1.0, 0.0, SCIP_VARTYPE_CONTINUOUS,
      SCIP_IMPLINTTYPE_STRONG, TRUE, FALSE, NULL, NULL, NULL, NULL, NULL) ); }
   CALL( SCIPaddVar(scip, v) ); return v;
}
static SCIP_VAR* transformed(SCIP* scip, SCIP_VAR* var)
{
   SCIP_VAR* v; CALL( SCIPgetTransformedVar(scip, var, &v) ); return v;
}

Test(onehot, native_and_source_accepts_both_operand_orders)
{
   int reversed;
   for( reversed = 0; reversed < 2; ++reversed )
   {
      SCIP* scip;
      SCIP_VAR *x[2], *j, *y[2];
      SCIP_CONS* cons;
      SCIP_Real vals[2] = { 1., 1. };
      OH_STATE state = { 0 };
      int i;
      create(&scip);
      x[0] = variable(scip, "x0", TRUE);
      x[1] = variable(scip, "x1", TRUE);
      j = variable(scip, "j", TRUE);
      CALL( SCIPcreateConsBasicLinear(scip, &cons, "packing", 2, x, vals, -SCIPinfinity(scip), 1.) );
      CALL( SCIPaddCons(scip, cons) );
      CALL( SCIPreleaseCons(scip, &cons) );
      for( i = 0; i < 2; ++i )
      {
         SCIP_VAR* operands[2];
         y[i] = variable(scip, i == 0 ? "y0" : "y1", FALSE);
         operands[reversed] = x[i];
         operands[1-reversed] = j;
         CALL( SCIPcreateConsBasicAnd(scip, &cons, "product", y[i], 2, operands) );
         CALL( SCIPaddCons(scip, cons) );
         CALL( SCIPreleaseCons(scip, &cons) );
      }
      CALL( SCIPtransformProb(scip) );
      state.enabled = TRUE;
      CALL( ohInit(scip, &state) );
      cr_assert(state.admitted);
      for( i = 0; i < 2; ++i )
      {
         CALL( SCIPreleaseVar(scip, &y[i]) );
         CALL( SCIPreleaseVar(scip, &x[i]) );
      }
      CALL( SCIPreleaseVar(scip, &j) );
      CALL( SCIPfree(&scip) );
   }
}

Test(onehot, active_and_then_unproved_native_merge)
{
   SCIP* scip; SCIP_VAR *x, *j, *y, *tx, *tj, *ty; SCIP_CONS* cons; SCIP_CONS* tcons;
   OH_PRODUCT* products; OH_EXPR expr; int np, work = 0;
   SCIP_Bool infeasible, redundant, aggregated;
   SCIP_Real scalar = 1.0, constant = 0.0;
   create(&scip); x = variable(scip, "x", TRUE); j = variable(scip, "j", TRUE); y = variable(scip, "y", FALSE);
   { SCIP_VAR* operands[2] = { x, j }; CALL( SCIPcreateConsBasicAnd(scip, &cons, "product", y, 2, operands) ); }
   CALL( SCIPaddCons(scip, cons) );
   /* Stop at a native presolving stage so an actual aggregation is legal. */
   CALL( SCIPsetIntParam(scip, "presolving/maxrounds", 1) );
   CALL( TESTscipSetStage(scip, SCIP_STAGE_PRESOLVING, FALSE) );
   tx = transformed(scip, x); tj = transformed(scip, j); ty = transformed(scip, y);
   CALL( SCIPgetTransformedCons(scip, cons, &tcons) );
   CALL( ohProducts(scip, &products, &np, &work) );
   cr_assert(ohProduct(tx, tj, products, np, &expr, NULL)); SCIPfreeBufferArray(scip, &products);
   /* Test the reader on the transformed snapshot left by an unproved merge.
    * This deliberately does not claim an equivalent model reduction. */
   CALL( SCIPdelCons(scip, tcons) );
   CALL( SCIPaggregateVars(scip, ty, tx, 1.0, -1.0, 0.0, &infeasible, &redundant, &aggregated) );
   cr_assert(!infeasible && aggregated);
   cr_assert(SCIPvarIsActive(tj) && SCIPvarGetLbGlobal(tj) == 0.0 && SCIPvarGetUbGlobal(tj) == 1.0);
   CALL( SCIPgetProbvarSum(scip, &ty, &scalar, &constant) );
   cr_assert(ty == tx && scalar == 1.0 && constant == 0.0);
   work = 0; CALL( ohProducts(scip, &products, &np, &work) );
   cr_assert(!ohProduct(tx, tj, products, np, &expr, NULL));
   SCIPfreeBufferArray(scip, &products);
   CALL( SCIPreleaseCons(scip, &cons) ); CALL( SCIPreleaseVar(scip, &y) );
   CALL( SCIPreleaseVar(scip, &j) ); CALL( SCIPreleaseVar(scip, &x) ); CALL( SCIPfree(&scip) );
}

Test(onehot, varbound_triple_requires_nonnegative_resultant)
{
   SCIP* scip; SCIP_VAR *x, *j, *y; SCIP_CONS* cons; OH_PRODUCT* products; OH_EXPR expr;
   int np, work = 0; SCIP_VAR* vars[3]; SCIP_Real vals[3] = {1., 1., -1.};
   create(&scip); x = variable(scip, "x", TRUE); j = variable(scip, "j", TRUE); y = variable(scip, "y", FALSE);
   CALL( SCIPchgVarLb(scip, y, -1.0) );
   CALL( SCIPcreateConsBasicVarbound(scip, &cons, "upperx", x, y, -1., 0., SCIPinfinity(scip)) );
   CALL( SCIPaddCons(scip, cons) ); CALL( SCIPreleaseCons(scip, &cons) );
   CALL( SCIPcreateConsBasicVarbound(scip, &cons, "upperj", j, y, -1., 0., SCIPinfinity(scip)) );
   CALL( SCIPaddCons(scip, cons) ); CALL( SCIPreleaseCons(scip, &cons) );
   vars[0]=x; vars[1]=j; vars[2]=y;
   CALL( SCIPcreateConsBasicLinear(scip, &cons, "lower", 3, vars, vals, -SCIPinfinity(scip), 1.) );
   CALL( SCIPaddCons(scip, cons) ); CALL( SCIPreleaseCons(scip, &cons) );
   CALL( SCIPtransformProb(scip) );
   CALL( ohProducts(scip, &products, &np, &work) );
   cr_assert(!ohProduct(transformed(scip,x), transformed(scip,j), products,np,&expr,NULL));
   SCIPfreeBufferArray(scip, &products);
   /* Raising a global bound is legal at the transformed stage. */
   CALL( SCIPchgVarLbGlobal(scip, transformed(scip,y), 0.0) );
   work=0; CALL( ohProducts(scip, &products, &np, &work) );
   cr_assert(ohProduct(transformed(scip,x), transformed(scip,j), products,np,&expr,NULL));
   SCIPfreeBufferArray(scip, &products);
   CALL( SCIPreleaseVar(scip,&y) ); CALL( SCIPreleaseVar(scip,&j) ); CALL( SCIPreleaseVar(scip,&x) ); CALL( SCIPfree(&scip) );
}

Test(onehot, accepted_and_errors_keep_outward_rows)
{
   SCIP* scip; SCIP_VAR* x[3]; SCIP_VAR* y[3]; SCIP_VAR* j;
   SCIP_CONS* ands[3]; SCIP_CONS* pack; OH_PRODUCT* products; OH_GROUP group;
   SCIP_ROW* row; SCIP_SOL* sol; SCIP_RESULT result; SCIP_VAR* tx[3];
   SCIP_Real vals[3] = {1.,1.,1.}; int np, work=0, i; SCIP_Bool infeasible;
   create(&scip); j=variable(scip,"j",TRUE);
   for(i=0;i<3;++i)
   {
      char name[20]; SCIP_VAR* operands[2];
      SCIPsnprintf(name,sizeof(name),"x%d",i); x[i]=variable(scip,name,TRUE);
      SCIPsnprintf(name,sizeof(name),"y%d",i); y[i]=variable(scip,name,FALSE);
      operands[0]=x[i]; operands[1]=j;
      SCIPsnprintf(name,sizeof(name),"and%d",i);
      CALL( SCIPcreateConsBasicAnd(scip,&ands[i],name,y[i],2,operands) ); CALL( SCIPaddCons(scip,ands[i]) );
   }
   CALL( SCIPchgVarObj(scip,y[0],1e9) );
   CALL( SCIPcreateConsBasicLinear(scip,&pack,"pack",3,x,vals,-SCIPinfinity(scip),1.) ); CALL( SCIPaddCons(scip,pack) );
   CALL( TESTscipSetStage(scip,SCIP_STAGE_SOLVING,FALSE) ); CALL( SCIPconstructLP(scip,&infeasible) ); cr_assert(!infeasible);
   for(i=0;i<3;++i) tx[i]=transformed(scip,x[i]);
   group.vars=tx; group.n=3; group.eq=FALSE;
   CALL( ohProducts(scip,&products,&np,&work) );
   CALL( ohRow(scip,SCIPfindSepa(scip,"rlt"),&group,transformed(scip,j),products,np,NULL,TRUE,&row) ); cr_assert(row != NULL);
   CALL( SCIPcreateSol(scip,&sol,NULL) ); CALL( SCIPsetSolVal(scip,sol,transformed(scip,j),1.) );
   for(i=0;i<3;++i)
   {
      SCIP_CONS* tcons;
      CALL( SCIPsetSolVal(scip,sol,tx[i],i==0 ? 1. : 0.) );
      CALL( SCIPsetSolVal(scip,sol,transformed(scip,y[i]),(i==0 ? 1. : 0.)-0.9*SCIPfeastol(scip)) );
      CALL( SCIPgetTransformedCons(scip,ands[i],&tcons) );
      CALL( SCIPcheckCons(scip,tcons,sol,FALSE,TRUE,FALSE,&result) ); cr_assert_eq(result,SCIP_FEASIBLE);
   }
   cr_assert(SCIPgetRowSolActivity(scip,row,sol) <= SCIProwGetRhs(row));
   cr_assert(SCIPgetRowSolActivity(scip,row,sol) > 1. + 2.6*SCIPfeastol(scip));
   CALL( SCIPreleaseRow(scip,&row) );
   CALL( ohRow(scip,SCIPfindSepa(scip,"rlt"),&group,transformed(scip,j),products,np,NULL,FALSE,&row) ); cr_assert(row != NULL);
   for(i=0;i<3;++i)
   {
      SCIP_CONS* tcons;
      SCIP_Real value = (i==0 ? 1. : 0.)+0.9*SCIPfeastol(scip);
      CALL( SCIPsetSolVal(scip,sol,transformed(scip,y[i]),value) );
      cr_assert(SCIPisFeasGE(scip,value,0.) && SCIPisFeasLE(scip,value,1.));
      CALL( SCIPgetTransformedCons(scip,ands[i],&tcons) );
      CALL( SCIPcheckCons(scip,tcons,sol,FALSE,TRUE,FALSE,&result) ); cr_assert_eq(result,SCIP_FEASIBLE);
   }
   cr_assert(SCIPgetRowSolActivity(scip,row,sol) > 2.6*SCIPfeastol(scip));
   cr_assert(SCIPgetRowSolActivity(scip,row,sol) <= SCIProwGetRhs(row));
   CALL( SCIPfreeSol(scip,&sol) ); CALL( SCIPreleaseRow(scip,&row) ); SCIPfreeBufferArray(scip,&products);
   CALL( SCIPreleaseCons(scip,&pack) );
   for(i=0;i<3;++i) { CALL( SCIPreleaseCons(scip,&ands[i]) ); CALL( SCIPreleaseVar(scip,&y[i]) ); CALL( SCIPreleaseVar(scip,&x[i]) ); }
   CALL( SCIPreleaseVar(scip,&j) ); CALL( SCIPfree(&scip) );
}

/* A clique in SCIP's table can come from native tolerance-based reasoning
 * without a checked row that certifies its rounded count. Neither its zero
 * product nor its complemented-literal substitutions are premises. */
Test(onehot, clique_table_is_not_a_premise)
{
   int mode;
   for( mode = 0; mode < 4; ++mode )
   {
      SCIP* scip; SCIP_VAR *x, *j, *z, *tx, *tj; SCIP_VAR* vars[3];
      SCIP_Bool values[3]; SCIP_Bool infeasible; int changes = 0; OH_EXPR expr; OH_PRODUCT dummy;
      create(&scip); x = variable(scip,"x",TRUE); j = variable(scip,"j",TRUE); z = variable(scip,"z",TRUE);
      CALL( SCIPsetIntParam(scip,"presolving/maxrounds",1) );
      CALL( SCIPsetRealParam(scip,"presolving/clqtablefac",SCIPinfinity(scip)) );
      CALL( TESTscipSetStage(scip,SCIP_STAGE_PRESOLVING,FALSE) );
      tx = transformed(scip,x); tj = transformed(scip,j); vars[0]=tx; vars[1]=tj; vars[2]=transformed(scip,z);
      values[2]=TRUE; values[0] = mode < 2; values[1] = mode == 0 || mode == 2;
      CALL( SCIPaddClique(scip,vars,values,3,FALSE,&infeasible,&changes) ); cr_assert(!infeasible);
      cr_assert(SCIPgetNCliques(scip) > 0); /* the clique is in the table */
      cr_assert(!ohProduct(tx,tj,&dummy,0,&expr,NULL));
      {
         OH_GROUP* groups; int ngroups = -1, groupwork = 0;
         CALL( ohGroups(scip,&groups,&ngroups,&groupwork,TRUE) );
         cr_assert_eq(ngroups,0); /* the clique is not a one-hot group */
         ohFreeGroups(scip,&groups,ngroups);
      }
      {
         OH_SETS sets={0}; int work=0;
         sets.work=&work;
         cr_assert(!ohProduct(tx,tj,&dummy,0,&expr,&sets));
      }
      CALL( SCIPreleaseVar(scip,&z) ); CALL( SCIPreleaseVar(scip,&j) ); CALL( SCIPreleaseVar(scip,&x) ); CALL( SCIPfree(&scip) );
   }
}

Test(onehot, active_shared_row_zero_without_clique_storage)
{
   SCIP* scip; SCIP_VAR *x, *z, *j, *y0, *y1, *tx, *tz, *tj;
   SCIP_VAR* operands[2]; SCIP_VAR* vars[2]; SCIP_Real vals[2]={1.,1.};
   SCIP_CONS* cons; SCIP_Bool infeasible; SCIP_ROW* row;
   OH_GROUP groups[2]; SCIP_VAR* g0[2]; SCIP_VAR* g1[2];
   OH_PRODUCT* products; OH_EXPR expr; OH_SETS sets;
   int np, work=0, i, g, t=0; int* head; int next[4]; int ids[4];
   create(&scip);
   x=variable(scip,"x",TRUE); z=variable(scip,"z",TRUE); j=variable(scip,"j",TRUE);
   y0=variable(scip,"y0",FALSE); y1=variable(scip,"y1",FALSE);
   operands[0]=x; operands[1]=j;
   CALL( SCIPcreateConsBasicAnd(scip,&cons,"product0",y0,2,operands) );
   CALL( SCIPaddCons(scip,cons) ); CALL( SCIPreleaseCons(scip,&cons) );
   operands[0]=z;
   CALL( SCIPcreateConsBasicAnd(scip,&cons,"product1",y1,2,operands) );
   CALL( SCIPaddCons(scip,cons) ); CALL( SCIPreleaseCons(scip,&cons) );
   vars[0]=x; vars[1]=z;
   CALL( SCIPcreateConsBasicLinear(scip,&cons,"partition",2,vars,vals,1.,1.) );
   CALL( SCIPaddCons(scip,cons) ); CALL( SCIPreleaseCons(scip,&cons) );
   vars[1]=j;
   CALL( SCIPcreateConsBasicLinear(scip,&cons,"packing",2,vars,vals,-SCIPinfinity(scip),1.) );
   CALL( SCIPaddCons(scip,cons) ); CALL( SCIPreleaseCons(scip,&cons) );
   CALL( SCIPsetRealParam(scip,"presolving/clqtablefac",0.) );
   CALL( TESTscipSetStage(scip,SCIP_STAGE_SOLVING,FALSE) );
   CALL( SCIPconstructLP(scip,&infeasible) ); cr_assert(!infeasible);
   tx=transformed(scip,x); tz=transformed(scip,z); tj=transformed(scip,j);
   cr_assert(!SCIPvarsHaveCommonClique(tx,TRUE,tj,TRUE,FALSE));
   g0[0]=tx; g0[1]=tz; g1[0]=tx; g1[1]=tj;
   qsort(g0,2,sizeof(*g0),ohVarCmp); qsort(g1,2,sizeof(*g1),ohVarCmp);
   groups[0].vars=g0; groups[0].n=2; groups[0].eq=TRUE;
   groups[1].vars=g1; groups[1].n=2; groups[1].eq=FALSE;
   CALL( SCIPallocBufferArray(scip,&head,SCIPgetNTotalVars(scip)) );
   for(i=0;i<SCIPgetNTotalVars(scip);++i) head[i]=-1;
   for(g=0;g<2;++g) for(i=0;i<2;++i)
   {
      int id=SCIPvarGetIndex(groups[g].vars[i]);
      next[t]=head[id]; ids[t]=g; head[id]=t++;
   }
   sets.groups=groups; sets.head=head; sets.next=next; sets.groupids=ids; sets.work=&work;
   CALL( ohProducts(scip,&products,&np,&work) );
   cr_assert(ohProduct(tx,tj,products,np,&expr,&sets) && expr.n==0);
   cr_assert(!ohIncompatible(tz,tj,&sets));
   CALL( ohRow(scip,SCIPfindSepa(scip,"rlt"),&groups[0],tj,products,np,&sets,TRUE,&row) );
   cr_assert(row != NULL && SCIProwGetNNonz(row)==2 && SCIProwGetRhs(row)<1e-3);
   CALL( SCIPreleaseRow(scip,&row) ); SCIPfreeBufferArray(scip,&products); SCIPfreeBufferArray(scip,&head);
   CALL( SCIPreleaseVar(scip,&y1) ); CALL( SCIPreleaseVar(scip,&y0) );
   CALL( SCIPreleaseVar(scip,&j) ); CALL( SCIPreleaseVar(scip,&z) ); CALL( SCIPreleaseVar(scip,&x) );
   CALL( SCIPfree(&scip) );
}

Test(onehot, unsafe_premise_forms_are_refused)
{
   int mode;
   for( mode=0; mode<9; ++mode )
   {
      SCIP* scip; SCIP_VAR *x,*z; SCIP_VAR* vars[4]; SCIP_CONS* cons; OH_GROUP* groups;
      SCIP_Real vals[4]={1.,1.,1.,1.}; SCIP_Real lhs=1.,rhs=1.; int n, work=0, nvars=2;
      create(&scip); x=variable(scip,"x",TRUE); z=variable(scip,"z",TRUE);
      vars[0]=x; vars[1]=z;
      if( mode==2 ) { nvars=3; vars[1]=x; vars[2]=z; }
      if( mode==3 )
      {
         nvars=4; vars[1]=x; vars[2]=x; vars[3]=z;
         vals[0]=0x1p60; vals[2]=-0x1p60;
      }
      if( mode==4 ) lhs=0.;  /* boxed packing row, not an equality */
      if( mode==5 ) lhs=-1e12;  /* uncertified row scale: refuse */
      if( mode==6 )
      { vals[0]=vals[1]=0.75*SCIPinfinity(scip); lhs=-SCIPinfinity(scip); rhs=vals[0]; }
      if( mode==7 || mode==8 )
      {
         /* Both signs exceed SCIP's infinity threshold despite finite doubles. */
         lhs=rhs=(mode==7 ? 10. : -10.)*SCIPinfinity(scip);
      }
      CALL( SCIPcreateConsBasicLinear(scip,&cons,"partition",nvars,vars,vals,lhs,rhs) );
      cr_assert_eq(SCIPgetNVarsLinear(scip,cons),nvars);
      CALL( SCIPsetConsModifiable(scip,cons,(SCIP_Bool)(mode==1)) );
      CALL( SCIPaddCons(scip,cons) ); CALL( SCIPtransformProb(scip) );
      CALL( ohGroups(scip,&groups,&n,&work,FALSE) );
      cr_assert_eq(n,mode==0 || mode==4 ? 1 : 0);
      ohFreeGroups(scip,&groups,n);
      CALL( SCIPreleaseCons(scip,&cons) ); CALL( SCIPreleaseVar(scip,&z) );
      CALL( SCIPreleaseVar(scip,&x) ); CALL( SCIPfree(&scip) );
   }
}

Test(onehot, exact_power_two_scaling_preserves_outward_rhs)
{
   SCIP* scip; SCIP_VAR *x,*z; SCIP_ROW* row; SCIP_SOL* sol;
   SCIP_Bool infeasible; SCIP_Real oldrhs, expected, largest=0.; int i;
   create(&scip); x=variable(scip,"x",TRUE); z=variable(scip,"z",TRUE);
   CALL( TESTscipSetStage(scip,SCIP_STAGE_SOLVING,FALSE) );
   CALL( SCIPconstructLP(scip,&infeasible) ); cr_assert(!infeasible);
   oldrhs=nextafter(3.*1048576.+1e-4,INFINITY);
   CALL( SCIPcreateEmptyRowSepa(scip,&row,SCIPfindSepa(scip,"rlt"),"scale_test",
      -SCIPinfinity(scip),oldrhs,FALSE,TRUE,TRUE) );
   CALL( SCIPaddVarToRow(scip,row,transformed(scip,x),3.*1048576.) );
   CALL( SCIPaddVarToRow(scip,row,transformed(scip,z),-1048576.) );
   CALL( ohScaleRow(scip,SCIPfindSepa(scip,"rlt"),&row) );
   for(i=0;i<SCIProwGetNNonz(row);++i) largest=MAX(largest,fabs(SCIProwGetVals(row)[i]));
   cr_assert(largest>=1. && largest<2. && SCIProwIsModifiable(row));
   expected=ldexp(oldrhs,-21);
   cr_assert(SCIProwGetRhs(row)>=expected && SCIProwGetRhs(row)<=nextafter(expected,INFINITY));
   CALL( SCIPcreateSol(scip,&sol,NULL) );
   CALL( SCIPsetSolVal(scip,sol,transformed(scip,x),1.) );
   CALL( SCIPsetSolVal(scip,sol,transformed(scip,z),0.) );
   cr_assert(SCIPgetRowSolActivity(scip,row,sol)<=SCIProwGetRhs(row));
   CALL( SCIPfreeSol(scip,&sol) ); CALL( SCIPreleaseRow(scip,&row) );
   CALL( SCIPreleaseVar(scip,&z) ); CALL( SCIPreleaseVar(scip,&x) ); CALL( SCIPfree(&scip) );
}

Test(onehot, weak_operand_is_not_a_product_identity)
{
   SCIP* scip; SCIP_VAR *x, *j, *y; SCIP_VAR* operands[2]; SCIP_CONS* cons;
   OH_PRODUCT* products; int np, work=0;
   create(&scip);
   CALL( SCIPcreateVarImpl(scip,&x,"weak",0.,1.,0.,SCIP_VARTYPE_CONTINUOUS,
      SCIP_IMPLINTTYPE_WEAK,TRUE,FALSE,NULL,NULL,NULL,NULL,NULL) ); CALL( SCIPaddVar(scip,x) );
   j=variable(scip,"j",TRUE); y=variable(scip,"y",FALSE); operands[0]=x; operands[1]=j;
   CALL( SCIPcreateConsBasicAnd(scip,&cons,"and",y,2,operands) ); CALL( SCIPaddCons(scip,cons) );
   CALL( SCIPtransformProb(scip) ); CALL( ohProducts(scip,&products,&np,&work) ); cr_assert_eq(np,0);
   SCIPfreeBufferArray(scip,&products); CALL( SCIPreleaseCons(scip,&cons) );
   CALL( SCIPreleaseVar(scip,&y) ); CALL( SCIPreleaseVar(scip,&j) ); CALL( SCIPreleaseVar(scip,&x) ); CALL( SCIPfree(&scip) );
}

Test(onehot, pure_potts_gate_and_negative_cost)
{
   int signedcost;
   for(signedcost=0;signedcost<3;++signedcost)
   {
      SCIP* scip; SCIP_VAR* x[4]; SCIP_VAR* carrier; SCIP_CONS* cons; SCIP_Real ones[2]={1.,1.};
      SCIP_EXPR* children[4]; SCIP_EXPR* expr; SCIP_Real coefs[4]={1.,1.,-1.,1.}; int i;
      OH_STATE state = {0};
      create(&scip);
      for(i=0;i<4;++i) { char name[8]; SCIPsnprintf(name,sizeof(name),"x%d",i); x[i]=variable(scip,name,TRUE); }
      carrier=variable(scip,"objective",FALSE); CALL( SCIPchgVarUb(scip,carrier,SCIPinfinity(scip)) );
      CALL( SCIPchgVarObj(scip,carrier,1.) );
      for(i=0;i<2;++i)
      {
         CALL( SCIPcreateConsBasicLinear(scip,&cons,"partition",2,x+2*i,ones,1.,1.) );
         CALL( SCIPaddCons(scip,cons) ); CALL( SCIPreleaseCons(scip,&cons) );
      }
      for(i=0;i<2;++i)
      {
         SCIP_EXPR* factors[2];
         {
            SCIP_EXPR* scaled[2];
            CALL( SCIPcreateExprValue(scip,&scaled[0],756.,NULL,NULL) );
            CALL( SCIPcreateExprVar(scip,&scaled[1],x[i],NULL,NULL) );
            CALL( SCIPcreateExprProduct(scip,&factors[0],2,scaled,1.,NULL,NULL) );
            CALL( SCIPreleaseExpr(scip,&scaled[1]) ); CALL( SCIPreleaseExpr(scip,&scaled[0]) );
         }
         CALL( SCIPcreateExprVar(scip,&factors[1],x[i+2],NULL,NULL) );
         CALL( SCIPcreateExprProduct(scip,&children[i],2,factors,1.,NULL,NULL) );
         CALL( SCIPreleaseExpr(scip,&factors[1]) ); CALL( SCIPreleaseExpr(scip,&factors[0]) );
      }
      CALL( SCIPcreateExprVar(scip,&children[2],carrier,NULL,NULL) );
      {
         SCIP_EXPR* factors[2];
         CALL( SCIPcreateExprVar(scip,&factors[0],x[0],NULL,NULL) );
         CALL( SCIPcreateExprVar(scip,&factors[1],x[1],NULL,NULL) );
         CALL( SCIPcreateExprProduct(scip,&children[3],2,factors,1.,NULL,NULL) );
         CALL( SCIPreleaseExpr(scip,&factors[1]) ); CALL( SCIPreleaseExpr(scip,&factors[0]) );
      }
      if(signedcost==1) coefs[0] = -1.;
      if(signedcost==2) coefs[3] = -1.;
      CALL( SCIPcreateExprSum(scip,&expr,4,children,coefs,0.,NULL,NULL) );
      {
         OH_PRODUCT pairs[3]; int np=0,work=0; SCIP_HASHMAP* seen;
         CALL( SCIPhashmapCreate(&seen,SCIPblkmem(scip),3) );
         ohSourcePairs(scip,expr,pairs,&np,seen,&work,0);
         cr_assert_eq(np,3); SCIPhashmapFree(&seen);
      }
      CALL( SCIPcreateConsBasicNonlinear(scip,&cons,"objective link",expr,-SCIPinfinity(scip),0.) );
      CALL( SCIPaddCons(scip,cons) ); CALL( SCIPreleaseCons(scip,&cons) ); CALL( SCIPreleaseExpr(scip,&expr) );
      for(i=0;i<4;++i) { CALL( SCIPreleaseExpr(scip,&children[i]) ); }
      CALL( SCIPtransformProb(scip) ); state.enabled=TRUE; CALL( ohInit(scip,&state) );
      {
         OH_GROUP* groups; int ng, work=0;
         CALL( ohGroups(scip,&groups,&ng,&work,FALSE) );
         cr_assert(ohPotts(scip,groups,ng,&work) == (signedcost == 0));
         ohFreeGroups(scip,&groups,ng);
      }
      CALL( SCIPreleaseVar(scip,&carrier) );
      for(i=0;i<4;++i) { CALL( SCIPreleaseVar(scip,&x[i]) ); }
      CALL( SCIPfree(&scip) );
   }
}

Test(onehot, incompatible_existing_column_keeps_outward_allowance)
{
   SCIP* scip; SCIP_VAR *x,*j,*z,*y; SCIP_VAR* vars[3]; SCIP_CONS* cons; SCIP_CONS* tcons;
   OH_PRODUCT product; OH_CANDIDATE candidate; SCIP_ROW* row; SCIP_SOL* sol;
   SCIP_RESULT result; SCIP_Bool infeasible; int changes=0;
   create(&scip); x=variable(scip,"x",TRUE); j=variable(scip,"j",TRUE);
   z=variable(scip,"z",TRUE); y=variable(scip,"y",FALSE);
   vars[0]=x; vars[1]=j;
   CALL( SCIPcreateConsBasicAnd(scip,&cons,"and",y,2,vars) ); CALL( SCIPaddCons(scip,cons) );
   CALL( SCIPsetRealParam(scip,"presolving/clqtablefac",SCIPinfinity(scip)) );
   CALL( TESTscipSetStage(scip,SCIP_STAGE_SOLVING,FALSE) );
   vars[0]=transformed(scip,x); vars[1]=transformed(scip,j); vars[2]=transformed(scip,z);
   (void)infeasible; (void)changes;
   product.a=vars[0]; product.b=vars[1]; product.y=transformed(scip,y);
   candidate.group=-1; candidate.mult=vars[0];
   CALL( ohCandidateRow(scip,SCIPfindSepa(scip,"rlt"),&candidate,NULL,&product,1,NULL,FALSE,&row) );
   cr_assert(SCIProwIsModifiable(row)); /* no integer-rounded singleton bound */
   CALL( SCIPcreateSol(scip,&sol,NULL) );
   CALL( SCIPsetSolVal(scip,sol,vars[0],0.9*SCIPfeastol(scip)) );
   CALL( SCIPsetSolVal(scip,sol,vars[1],1.-0.9*SCIPfeastol(scip)) );
   CALL( SCIPsetSolVal(scip,sol,vars[2],0.) );
   CALL( SCIPsetSolVal(scip,sol,product.y,1.8*SCIPfeastol(scip)) );
   CALL( SCIPgetTransformedCons(scip,cons,&tcons) );
   CALL( SCIPcheckCons(scip,tcons,sol,FALSE,TRUE,FALSE,&result) ); cr_assert_eq(result,SCIP_FEASIBLE);
   cr_assert(SCIPgetRowSolActivity(scip,row,sol) <= SCIProwGetRhs(row));
   CALL( SCIPfreeSol(scip,&sol) ); CALL( SCIPreleaseRow(scip,&row) ); CALL( SCIPreleaseCons(scip,&cons) );
   CALL( SCIPreleaseVar(scip,&y) ); CALL( SCIPreleaseVar(scip,&z) ); CALL( SCIPreleaseVar(scip,&j) ); CALL( SCIPreleaseVar(scip,&x) );
   CALL( SCIPfree(&scip) );
}

Test(onehot, lp_premise_coefficient_stability)
{
   static const struct { SCIP_Real value; SCIP_Bool stable; } cases[] = {
      { 2.0000000005, FALSE }, { -2.0000000005, FALSE }, { 1e-10, FALSE },
      { 4503599627370497.0, FALSE }, { 0.0, TRUE }, { -2.0, TRUE },
      { 2.0, TRUE }, { 2.25, TRUE }, { -0.125, TRUE }
   };
   SCIP* scip;
   size_t i;
   create(&scip);
   for( i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i )
      cr_assert_eq(SCIPpremiseRowLPStable(scip, 1, &cases[i].value), cases[i].stable);
   CALL( SCIPfree(&scip) );
}

Test(onehot, rejects_premise_changed_by_lp_rounding)
{
   SCIP* scip;
   SCIP_VAR* x[4];
   SCIP_Real nearby = 2.0000000005;
   OH_GROUP* groups;
   int ng, work = 0;
   int i;
   create(&scip);
   for( i = 0; i < 4; ++i )
   {
      char name[8];
      SCIPsnprintf(name, sizeof(name), "x%d", i);
      x[i] = variable(scip, name, TRUE);
   }
   for( i = 0; i < 2; ++i )
   {
      SCIP_CONS* cons;
      SCIP_Real common = i == 0 ? nearby : 2.0;
      SCIP_Real vals[2] = { common, common };
      CALL( SCIPcreateConsBasicLinear(scip, &cons, "packing", 2, x+2*i, vals, -SCIPinfinity(scip), common) );
      CALL( SCIPaddCons(scip, cons) );
      CALL( SCIPreleaseCons(scip, &cons) );
   }
   CALL( SCIPtransformProb(scip) );
   cr_assert( SCIPisIntegral(scip, nearby) && SCIPround(scip, nearby) == 2.0 );
   CALL( ohGroups(scip, &groups, &ng, &work, TRUE) );
   cr_assert_eq(ng, 1);
   cr_assert(ohContains(&groups[0], transformed(scip, x[2])));
   ohFreeGroups(scip, &groups, ng);

   CALL( SCIPsetBoolParam(scip, "lp/checkprimfeas", FALSE) );
   cr_assert(!SCIPpremiseLPChecks(scip));
   CALL( SCIPsetBoolParam(scip, "lp/checkprimfeas", TRUE) );
   CALL( SCIPsetBoolParam(scip, "constraints/linear/checkrelmaxabs", TRUE) );
   cr_assert(!SCIPpremiseLPChecks(scip));
   CALL( SCIPsetBoolParam(scip, "constraints/linear/checkrelmaxabs", FALSE) );
   cr_assert(SCIPpremiseLPChecks(scip));
   CALL( SCIPsetRealParam(scip, "numerics/epsilon", 2.0 * SCIPfeastol(scip)) );
   cr_assert(!SCIPpremiseLPChecks(scip));
   for( i = 0; i < 4; ++i )
      CALL( SCIPreleaseVar(scip, &x[i]) );
   CALL( SCIPfree(&scip) );
}

#ifdef ONEHOT_STANDALONE
int main(void)
{
   test_native_and_source_accepts_both_operand_orders();
   test_active_and_then_unproved_native_merge();
   test_varbound_triple_requires_nonnegative_resultant();
   test_accepted_and_errors_keep_outward_rows();
   test_clique_table_is_not_a_premise();
   test_active_shared_row_zero_without_clique_storage();
   test_unsafe_premise_forms_are_refused();
   test_exact_power_two_scaling_preserves_outward_rhs();
   test_weak_operand_is_not_a_product_identity();
   test_pure_potts_gate_and_negative_cost();
   test_incompatible_existing_column_keeps_outward_allowance();
   test_lp_premise_coefficient_stability();
   test_rejects_premise_changed_by_lp_rounding();
   puts("onehot native identity and acceptance tests passed");
   return 0;
}
#endif
