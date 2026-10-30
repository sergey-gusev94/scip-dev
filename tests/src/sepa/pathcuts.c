/**@file pathcuts.c
 * @brief Regression tests for physical fan export and strict carrier admission.
 */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/sepa_pathcuts.c"
#include "include/scip_test.h"

static SCIP* scip;
static SCIP_VAR* vars[11];
static VERTEX v[4];
static SCIP_VAR* products[3];

static void setup(void)
{
   int i;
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
static void setupLP(void)
{
   SCIP_Bool infeasible;
   SCIP_ROW* row;
   setup();
   /* Keep these artificial independent columns for arithmetic-only fixtures. */
   SCIP_CALL( SCIPsetIntParam(scip,"presolving/maxrounds",0) );
   SCIP_CALL( TESTscipSetStage(scip,SCIP_STAGE_SOLVING,FALSE) );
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
   SCIP_CALL( TESTscipSetStage(scip,SCIP_STAGE_SOLVING,FALSE) );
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
   SCIP_CALL( TESTscipSetStage(scip,SCIP_STAGE_SOLVING,FALSE) );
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
