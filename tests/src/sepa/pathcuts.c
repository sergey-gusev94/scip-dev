/**@file pathcuts.c
 * @brief Regression tests for physical fan export and strict carrier admission.
 */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/scip_general.h"
static int stopafter=-1;
static int failadd=-1;
static SCIP_RETCODE testAddVarToRow(SCIP* solver, SCIP_ROW* row, SCIP_VAR* var, SCIP_Real value)
{
   if( failadd==0 ) return SCIP_NOMEMORY;
   if( failadd>0 ) --failadd;
   return SCIPaddVarToRow(solver,row,var,value);
}
static SCIP_Bool testIsStopped(SCIP* solver)
{
   if( stopafter==0 ) (void)SCIPinterruptSolve(solver);
   if( stopafter>0 ) --stopafter;
   return SCIPisStopped(solver);
}
#undef SCIPisStopped
#define SCIPisStopped(solver) testIsStopped(solver)
#define SCIPaddVarToRow(solver,row,var,value) testAddVarToRow(solver,row,var,value)
#include "scip/sepa_pathcuts.c"
#undef SCIPaddVarToRow
#undef SCIPisStopped
#include "include/scip_test.h"
#include "scip/struct_stat.h"

static SCIP* scip;
static SCIP_VAR* vars[11];
static VERTEX v[4];
static SCIP_VAR* products[3];

static void setup(void)
{
   int i;
   stopafter=-1; failadd=-1;
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   if( SCIPfindSepa(scip,"pathcuts")==NULL ) SCIP_CALL( SCIPincludeSepaPathcuts(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip,"fan") );
   for( i=0; i<11; ++i )
   {
      char name[16];
      SCIPsnprintf(name,sizeof(name),"v%d",i);
      SCIP_CALL( SCIPcreateVarBasic(scip,&vars[i],name,-100.0,100.0,0.0,SCIP_VARTYPE_CONTINUOUS) );
      SCIP_CALL( SCIPaddVar(scip,vars[i]) );
   }
   for( i=0; i<4; ++i )
   { v[i].var=vars[i]; v[i].square=vars[i+4]; v[i].lb=0.0; v[i].ub=1.0; }
   for( i=0; i<3; ++i ) products[i]=vars[i+8];
}
/* TESTscipSetStage deliberately interrupts in BEFORENODE. These paused
 * arithmetic/source fixtures need a live callback; clear only that synthetic
 * stop. Explicit interruption tests below still use the real public API. */
static void setSolvingStage(void)
{
   SCIP_CALL( TESTscipSetStage(scip,SCIP_STAGE_SOLVING,FALSE) );
   scip->stat->userinterrupt=FALSE;
   scip->stat->status=SCIP_STATUS_UNKNOWN;
   cr_assert(!SCIPisStopped(scip));
}
static void setupLP(void)
{
   SCIP_Bool infeasible;
   SCIP_ROW* row;
   setup();
   /* Keep these artificial independent columns for arithmetic-only fixtures. */
   SCIP_CALL( SCIPsetIntParam(scip,"presolving/maxrounds",0) );
   setSolvingStage();
   SCIP_CALL( SCIPconstructLP(scip,&infeasible) );
   cr_assert(!infeasible);
   SCIP_CALL( SCIPcreateEmptyRowUnspec(scip,&row,"existing_columns",-SCIPinfinity(scip),SCIPinfinity(scip),FALSE,FALSE,TRUE) );
   {
      int i;
      for( i=0; i<11; ++i )
      {
         SCIP_VAR* transformed;
         SCIP_CALL( SCIPgetTransformedVar(scip,vars[i],&transformed) );
         SCIP_CALL( SCIPaddVarToRow(scip,row,transformed,1.0) );
         cr_assert_eq(SCIPvarGetStatus(transformed),SCIP_VARSTATUS_COLUMN);
         if( i<4 ) v[i].var=transformed;
         else if( i<8 ) v[i-4].square=transformed;
         else products[i-8]=transformed;
      }
   }
   SCIP_CALL( SCIPreleaseRow(scip,&row) );
}
static void teardown(void)
{
   int i;
   for( i=10; i>=0; --i ) SCIP_CALL( SCIPreleaseVar(scip,&vars[i]) );
   SCIP_CALL( SCIPfree(&scip) );
   cr_assert_eq(BMSgetMemoryUsed(),0);
}

Test(pathcuts,strong_gap_and_recession,.init=setupLP,.fini=teardown)
{
   const int s[5]={3,3,1,3,3};
   /* The released full-PSD/all-exact-triple witness before strict mixing. */
   const double m[4]={0.105,0.276,0.276,0.105};
   const double q[4]={0.06,0.181,0.181,0.06};
   const double p[3]={0.095,0.0,0.095};
   CUT cut;
   double margin;
   int i;
   cr_assert(certify(v,products,s,0,&cut));
   margin=-cut.lhs;
   for( i=0; i<4; ++i )
   {
      margin+=cut.coef[i]*m[i]+cut.coef[i+4]*q[i];
      cr_assert_geq(cut.coef[i+4],0.0);
   }
   for( i=0; i<3; ++i ) margin+=cut.coef[i+8]*p[i];
   cr_assert_lt(margin,-0.004); /* Strict violation survives physical export. */
}

Test(pathcuts,reflections_and_nonunit_bounds,.init=setupLP,.fini=teardown)
{
   const int scales[2][5]={{3,3,1,3,3},{7,8,2,2,0}};
   int k,mask,atom,i;
   for( i=0; i<4; ++i ) { v[i].lb=-2.0-i; v[i].ub=1.0+i; }
   for( k=0; k<2; ++k ) for( mask=0; mask<16; ++mask )
   {
      CUT cut;
      cr_assert(certify(v,products,scales[k],mask,&cut));
      for( atom=0; atom<81; ++atom )
      {
         long double w[4],literal[4],a,b,g,d,e,fan,activity;
         int code=atom;
         for( i=0; i<4; ++i )
         {
            long double z=(code%3)*0.5L;
            code/=3; w[i]=v[i].lb+(v[i].ub-v[i].lb)*z;
            literal[i]=((mask>>i)&1)?1-z:z;
         }
         a=scales[k][0]*literal[0]; b=scales[k][1]*literal[1]; g=scales[k][2];
         d=scales[k][3]*literal[2]; e=scales[k][4]*literal[3];
         fan=a*a+b*b+g*g+d*d+e*e-2*a*b-2*b*g-2*g*d-2*d*e+2*a*g+2*b*d+2*g*e;
         activity=-cut.lhs;
         for( i=0; i<4; ++i ) activity+=cut.coef[i]*w[i]+cut.coef[i+4]*w[i]*w[i];
         for( i=0; i<3; ++i ) activity+=cut.coef[i+8]*w[i]*w[i+1];
         cr_assert_geq(fan,0.0L);
         cr_assert_geq(activity,-1e-17L); /* Long-double evaluation is diagnostic. */
      }
   }
}

Test(pathcuts,refuse_ambiguous_and_degenerate_export,.init=setupLP,.fini=teardown)
{
   const int s[5]={7,8,2,2,0};
   CUT cut;
   SCIP_VAR* saved=products[0];
   products[0]=v[0].square;
   cr_assert(!certify(v,products,s,5,&cut));
   products[0]=saved;
   v[0].ub=v[0].lb;
   cr_assert(!certify(v,products,s,5,&cut));
   v[0].ub=SCIPinfinity(scip);
   cr_assert(!certify(v,products,s,5,&cut));
}

Test(pathcuts,off_does_no_discovery,.init=setup,.fini=teardown)
{
   SCIP_SEPA* sepa=SCIPfindSepa(scip,"pathcuts");
   SCIP_SEPADATA* data=SCIPsepaGetData(sepa);
   SCIP_RESULT result=SCIP_SUCCESS;
   SCIP_Bool enabled=TRUE;
   SCIP_CALL( SCIPgetBoolParam(scip,"separating/pathcuts/enabled",&enabled) );
   cr_assert(!enabled);
   data->points=7;
   /* A discovery call here in PROBLEM stage would be invalid. */
   SCIP_CALL( sepaExeclpPathcuts(scip,sepa,&result,FALSE,-1) );
   cr_assert_eq(result,SCIP_DIDNOTRUN);
   cr_assert_eq(data->points,7);
   cr_assert(!data->done);
}

Test(pathcuts,strict_native_carriers,.init=setup,.fini=teardown)
{
   const char* input="[nonlinear] <carrier>: -1 <= <v0>^2 + <v1>^2 + <v2>^2 + <v3>^2 + <v0>*<v1> + <v1>*<v2> + <v2>*<v3> <= 1";
   SCIP_CONS* cons;
   SCIP_Bool success,infeasible;
   VERTEX vertices[MAXVERTICES];
   EDGE edges[MAXEDGES];
   int nv,ne;
   SCIP_CALL( SCIPparseCons(scip,&cons,input,TRUE,TRUE,TRUE,TRUE,TRUE,FALSE,FALSE,FALSE,FALSE,FALSE,&success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip,cons) );
   SCIP_CALL( SCIPreleaseCons(scip,&cons) );
   setSolvingStage();
   SCIP_CALL( SCIPconstructLP(scip,&infeasible) );
   cr_assert(!infeasible);
   SCIP_CALL( collect(scip,vertices,&nv,edges,&ne,&success) );
   cr_assert(success);
   cr_assert_eq(nv,4);
   cr_assert_eq(ne,3);
   /* Repeated callback collection retains no variables or iterator. */
   SCIP_CALL( collect(scip,vertices,&nv,edges,&ne,&success) );
   cr_assert(success);
   cr_assert_eq(nv,4); cr_assert_eq(ne,3);
}

Test(pathcuts,refuse_one_sided_and_nested_sources,.init=setup,.fini=teardown)
{
   const char* input="[nonlinear] <unsupported>: <v0>^2 - <v1>^2 + sin(<v2>)^2 + <v2>*<v3> <= 1";
   SCIP_CONS* cons;
   SCIP_Bool success,infeasible;
   VERTEX vertices[MAXVERTICES];
   EDGE edges[MAXEDGES];
   int nv,ne;
   SCIP_CALL( SCIPparseCons(scip,&cons,input,TRUE,TRUE,TRUE,TRUE,TRUE,FALSE,FALSE,FALSE,FALSE,FALSE,&success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip,cons) );
   SCIP_CALL( SCIPreleaseCons(scip,&cons) );
   setSolvingStage();
   SCIP_CALL( SCIPconstructLP(scip,&infeasible) );
   cr_assert(!infeasible);
   SCIP_CALL( collect(scip,vertices,&nv,edges,&ne,&success) );
   cr_assert(success);
   cr_assert_eq(nv,1); /* Positive direct square only, no hypograph/nested carrier. */
   cr_assert_eq(ne,0); /* A one-sided product is not graph equality. */
}

Test(pathcuts,iterator_cap_is_clean_refusal,.init=setup,.fini=teardown)
{
   SCIP_EXPRITER* iters[SCIP_EXPRITER_MAXNACTIVE];
   VERTEX vertices[MAXVERTICES];
   EDGE edges[MAXEDGES];
   SCIP_Bool success;
   int nv,ne,i;
   for( i=0; i<SCIP_EXPRITER_MAXNACTIVE-1; ++i )
   {
      SCIP_CALL( SCIPcreateExpriter(scip,&iters[i]) );
      SCIP_CALL( SCIPexpriterInit(iters[i],NULL,SCIP_EXPRITER_DFS,FALSE) );
   }
   SCIP_CALL( collect(scip,vertices,&nv,edges,&ne,&success) );
   cr_assert(!success);
   cr_assert_eq(nv,0); cr_assert_eq(ne,0);
   for( i=SCIP_EXPRITER_MAXNACTIVE-2; i>=0; --i ) SCIPfreeExpriter(&iters[i]);
}

Test(pathcuts,duplicate_registration_keeps_owner,.init=setup,.fini=teardown)
{
   SCIP_SEPA* owner=SCIPfindSepa(scip,"pathcuts");
   SCIP_SEPADATA* data=SCIPsepaGetData(owner);
   SCIP_Longint used=BMSgetMemoryUsed();
   cr_assert_eq(SCIPincludeSepaPathcuts(scip),SCIP_INVALIDDATA);
   cr_assert_eq(SCIPfindSepa(scip,"pathcuts"),owner);
   cr_assert_eq(SCIPsepaGetData(owner),data);
   cr_assert_eq(BMSgetMemoryUsed(),used);
}

Test(pathcuts,copy_has_fresh_state_and_copied_switch,.init=setup,.fini=teardown)
{
   SCIP* target;
   SCIP_SEPADATA* source=SCIPsepaGetData(SCIPfindSepa(scip,"pathcuts"));
   SCIP_SEPADATA* copy;
   SCIP_Bool valid;
   SCIP_CALL( SCIPsetBoolParam(scip,"separating/pathcuts/enabled",TRUE) );
   source->done=TRUE; source->points=MAXPOINTS;
   SCIP_CALL( SCIPcreate(&target) );
   SCIP_CALL( SCIPcopy(scip,target,NULL,NULL,"copy",TRUE,FALSE,FALSE,FALSE,&valid) );
   cr_assert(valid);
   cr_assert_not_null(SCIPfindSepa(target,"pathcuts"));
   copy=SCIPsepaGetData(SCIPfindSepa(target,"pathcuts"));
   cr_assert_neq(copy,source);
   cr_assert(copy->enabled);
   cr_assert(!copy->done);
   cr_assert_eq(copy->points,0);
   SCIP_CALL( SCIPsetBoolParam(target,"separating/pathcuts/enabled",FALSE) );
   cr_assert(source->enabled);
   SCIP_CALL( SCIPfree(&target) );
}

Test(pathcuts,stop_refuses_discovery_and_publication,.init=setupLP,.fini=teardown)
{
   SCIP_SEPA* sepa=SCIPfindSepa(scip,"pathcuts");
   SCIP_SEPADATA* data=SCIPsepaGetData(sepa);
   SCIP_RESULT result=SCIP_DIDNOTFIND;
   SCIP_Bool success;
   VERTEX vertices[MAXVERTICES];
   EDGE edges[MAXEDGES];
   CUT cut;
   int nv,ne;
   SCIP_CALL( SCIPsetBoolParam(scip,"separating/pathcuts/enabled",TRUE) );
   SCIP_CALL( SCIPinterruptSolve(scip) );
   cr_assert(SCIPisStopped(scip));
   SCIP_CALL( sepaExeclpPathcuts(scip,sepa,&result,FALSE,-1) );
   cr_assert_eq(result,SCIP_DIDNOTRUN);
   cr_assert_eq(data->points,0);
   SCIP_CALL( collect(scip,vertices,&nv,edges,&ne,&success) );
   cr_assert(!success);
   cr_assert_eq(nv,0); cr_assert_eq(ne,0);
   /* An uninitialized proposal must never be inspected after stop. */
   SCIP_CALL( publish(scip,sepa,&cut,&result) );
   cr_assert_eq(result,SCIP_DIDNOTRUN);
   cr_assert_eq(SCIPgetNCuts(scip),0);
}

Test(pathcuts,reset_for_next_enabled_solve,.init=setup,.fini=teardown)
{
   SCIP_SEPA* sepa=SCIPfindSepa(scip,"pathcuts");
   SCIP_SEPADATA* data=SCIPsepaGetData(sepa);
   SCIP_CALL( SCIPsetBoolParam(scip,"separating/pathcuts/enabled",TRUE) );
   data->done=TRUE; data->points=MAXPOINTS;
   SCIP_CALL( sepaInitsolPathcuts(scip,sepa) );
   cr_assert(!data->done);
   cr_assert_eq(data->points,0);
}

Test(pathcuts,nonviolated_row_is_released,.init=setupLP,.fini=teardown)
{
   const int s[5]={3,3,1,3,3};
   CUT cut;
   SCIP_RESULT result=SCIP_DIDNOTFIND;
   int uses[11],i;
   cr_assert(certify(v,products,s,0,&cut));
   /* Reject by directed live violation without adding any cut. */
   cut.lhs=-1e10;
   for( i=0; i<11; ++i ) uses[i]=SCIPvarGetNUses(cut.vars[i]);
   SCIP_CALL( publish(scip,SCIPfindSepa(scip,"pathcuts"),&cut,&result) );
   cr_assert_eq(result,SCIP_DIDNOTFIND);
   cr_assert_eq(SCIPgetNCuts(scip),0);
   for( i=0; i<11; ++i ) cr_assert_eq(SCIPvarGetNUses(cut.vars[i]),uses[i]);
}

Test(pathcuts,stop_during_source_scan_releases_iterator,.init=setup,.fini=teardown)
{
   const char* input="[nonlinear] <carrier>: -1 <= <v0>^2 + <v1>^2 + <v2>^2 + <v3>^2 + <v0>*<v1> + <v1>*<v2> + <v2>*<v3> <= 1";
   SCIP_CONS* cons;
   SCIP_EXPRITER* iters[SCIP_EXPRITER_MAXNACTIVE-1];
   SCIP_Bool success,infeasible;
   VERTEX vertices[MAXVERTICES];
   EDGE edges[MAXEDGES];
   int nv,ne,i;
   SCIP_CALL( SCIPparseCons(scip,&cons,input,TRUE,TRUE,TRUE,TRUE,TRUE,FALSE,FALSE,FALSE,FALSE,FALSE,&success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip,cons) );
   SCIP_CALL( SCIPreleaseCons(scip,&cons) );
   setSolvingStage();
   SCIP_CALL( SCIPconstructLP(scip,&infeasible) );
   stopafter=4; /* Interrupt inside the expression walk, after iterator creation. */
   SCIP_CALL( collect(scip,vertices,&nv,edges,&ne,&success) );
   cr_assert(!success);
   cr_assert(SCIPisStopped(scip));
   for( i=0; i<SCIP_EXPRITER_MAXNACTIVE-1; ++i )
   {
      SCIP_CALL( SCIPcreateExpriter(scip,&iters[i]) );
      SCIP_CALL( SCIPexpriterInit(iters[i],NULL,SCIP_EXPRITER_DFS,FALSE) );
   }
   for( i=SCIP_EXPRITER_MAXNACTIVE-2; i>=0; --i ) SCIPfreeExpriter(&iters[i]);
}

Test(pathcuts,pending_row_refuses_discovery,.init=setupLP,.fini=teardown)
{
   SCIP_ROW* row;
   SCIP_Bool infeasible;
   SCIP_RESULT result=SCIP_SUCCESS;
   SCIP_SEPA* sepa=SCIPfindSepa(scip,"pathcuts");
   SCIP_SEPADATA* data=SCIPsepaGetData(sepa);
   SCIP_CALL( SCIPsetBoolParam(scip,"separating/pathcuts/enabled",TRUE) );
   SCIP_CALL( SCIPcreateEmptyRowUnspec(scip,&row,"pending",0.0,SCIPinfinity(scip),FALSE,FALSE,TRUE) );
   SCIP_CALL( SCIPaddVarToRow(scip,row,v[0].var,1.0) );
   SCIP_CALL( SCIPaddRow(scip,row,TRUE,&infeasible) );
   SCIP_CALL( SCIPreleaseRow(scip,&row) );
   cr_assert_gt(SCIPgetNCuts(scip),0);
   SCIP_CALL( sepaExeclpPathcuts(scip,sepa,&result,FALSE,-1) );
   cr_assert_eq(result,SCIP_DIDNOTRUN);
   cr_assert_eq(data->points,0);
}

Test(pathcuts,nonroot_refuses_discovery,.init=setupLP,.fini=teardown)
{
   SCIP_RESULT result=SCIP_SUCCESS;
   SCIP_SEPA* sepa=SCIPfindSepa(scip,"pathcuts");
   SCIP_CALL( SCIPsetBoolParam(scip,"separating/pathcuts/enabled",TRUE) );
   SCIP_CALL( SCIPstartProbing(scip) );
   SCIP_CALL( SCIPnewProbingNode(scip) );
   cr_assert_gt(SCIPgetDepth(scip),0);
   SCIP_CALL( sepaExeclpPathcuts(scip,sepa,&result,FALSE,-1) );
   cr_assert_eq(result,SCIP_DIDNOTRUN);
   cr_assert_eq(SCIPsepaGetData(sepa)->points,0);
   SCIP_CALL( SCIPendProbing(scip) );
}

Test(pathcuts,row_build_error_releases_captured_variables,.init=setupLP,.fini=teardown)
{
   const int s[5]={3,3,1,3,3};
   CUT cut;
   SCIP_RESULT result=SCIP_DIDNOTFIND;
   int uses[11],i;
   cr_assert(certify(v,products,s,0,&cut));
   for( i=0; i<11; ++i ) uses[i]=SCIPvarGetNUses(cut.vars[i]);
   failadd=4; /* Fail after several native variable captures and row links. */
   cr_assert_eq(publish(scip,SCIPfindSepa(scip,"pathcuts"),&cut,&result),SCIP_NOMEMORY);
   cr_assert_eq(result,SCIP_DIDNOTFIND);
   cr_assert_eq(SCIPgetNCuts(scip),0);
   for( i=0; i<11; ++i ) cr_assert_eq(SCIPvarGetNUses(cut.vars[i]),uses[i]);
}

Test(pathcuts,vertex_cap_refuses_whole_graph,.init=setup,.fini=teardown)
{
   char input[8192]="[nonlinear] <many>: ";
   SCIP_CONS* cons;
   SCIP_Bool success,infeasible;
   VERTEX vertices[MAXVERTICES];
   EDGE edges[MAXEDGES];
   int nv,ne,i;
   for( i=0; i<MAXVERTICES+1; ++i )
   {
      SCIP_VAR* var;
      char name[32],term[48];
      SCIPsnprintf(name,sizeof(name),"cap%d",i);
      SCIP_CALL( SCIPcreateVarBasic(scip,&var,name,-2.0,2.0,0.0,SCIP_VARTYPE_CONTINUOUS) );
      SCIP_CALL( SCIPaddVar(scip,var) );
      SCIP_CALL( SCIPreleaseVar(scip,&var) );
      SCIPsnprintf(term,sizeof(term),"%s<%s>^2",i?" + ":"",name);
      strcat(input,term);
   }
   strcat(input," <= 100");
   SCIP_CALL( SCIPparseCons(scip,&cons,input,TRUE,TRUE,TRUE,TRUE,TRUE,FALSE,FALSE,FALSE,FALSE,FALSE,&success) );
   cr_assert(success);
   SCIP_CALL( SCIPaddCons(scip,cons) );
   SCIP_CALL( SCIPreleaseCons(scip,&cons) );
   setSolvingStage();
   SCIP_CALL( SCIPconstructLP(scip,&infeasible) );
   SCIP_CALL( collect(scip,vertices,&nv,edges,&ne,&success) );
   cr_assert(!success);
   cr_assert_eq(nv,MAXVERTICES);
   cr_assert_eq(ne,0);
}
