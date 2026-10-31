/* Licensed under the Apache License, Version 2.0. */
/* Standalone native contract regression; also built by the normal test CMake scan. */
#include "scip/scipdefplugins.h"
#include "scip/scip.h"
/* Fault boundaries wrap real native APIs only in this standalone test unit. */
static SCIP_RETCODE testCreate(SCIP*, SCIP_ROW**, SCIP_SEPA*, const char*, SCIP_Real, SCIP_Real, SCIP_Bool, SCIP_Bool, SCIP_Bool);
static SCIP_RETCODE testVars(SCIP*, SCIP_ROW*, int, SCIP_VAR**, SCIP_Real*);
static SCIP_RETCODE testRelease(SCIP*, SCIP_ROW**);
static SCIP_RETCODE testAdd(SCIP*, SCIP_ROW*, SCIP_Bool, SCIP_Bool*);
static SCIP_Real testScore(SCIP*, SCIP_SOL*, SCIP_ROW*);
static SCIP_Bool testNew(SCIP*, SCIP_ROW*);
static SCIP_Bool testStopped(SCIP*);
static SCIP_Bool testApplicable(SCIP*, SCIP_ROW*);
static SCIP_Real testPrimal(SCIP_VAR*);
#undef SCIPvarGetLPSol
#define SCIPvarGetLPSol testPrimal
#define SCIPcreateEmptyRowSepa testCreate
#define SCIPaddVarsToRow testVars
#define SCIPreleaseRow testRelease
#define SCIPaddRow testAdd
#define SCIPgetCutEfficacy testScore
#define SCIPisCutNew testNew
#undef SCIPisStopped
#define SCIPisStopped testStopped
#define SCIPisCutApplicable testApplicable
#include "scip/sepa_sharedscalar.c"
#undef SCIPvarGetLPSol
#undef SCIPcreateEmptyRowSepa
#undef SCIPaddVarsToRow
#undef SCIPreleaseRow
#undef SCIPaddRow
#undef SCIPgetCutEfficacy
#undef SCIPisCutNew
#undef SCIPisStopped
#undef SCIPisCutApplicable
#include <stdlib.h>
#include "scip/struct_var.h"
#include "scip/struct_lp.h"
#define CHECK(x) do { if( !(x) ) { fprintf(stderr,"CHECK failed at %d: %s\n",__LINE__,#x); exit(1); } } while(0)
#define CALL(x) CHECK((x) == SCIP_OKAY)

static SCIP_CONS* makeEdge(SCIP* scip, SCIP_VAR* x, SCIP_VAR* y, double p, double sign,
   double other, double constant, double lhs, double rhs, int swap)
{
   SCIP_EXPR* vx; SCIP_EXPR* vy; SCIP_EXPR* power; SCIP_EXPR* sum; SCIP_EXPR* children[2];
   SCIP_CONS* cons; SCIP_Real coefs[2];
   CALL(SCIPcreateExprVar(scip,&vx,x,NULL,NULL));
   CALL(SCIPcreateExprVar(scip,&vy,y,NULL,NULL));
   CALL(SCIPcreateExprPow(scip,&power,vx,p,NULL,NULL));
   children[swap]=power;children[1-swap]=vy;coefs[swap]=sign;coefs[1-swap]=other;
   CALL(SCIPcreateExprSum(scip,&sum,2,children,coefs,constant,NULL,NULL));
   CALL(SCIPcreateConsBasicNonlinear(scip,&cons,"graph",sum,lhs,rhs));
   CALL(SCIPreleaseExpr(scip,&sum));CALL(SCIPreleaseExpr(scip,&power));
   CALL(SCIPreleaseExpr(scip,&vx));CALL(SCIPreleaseExpr(scip,&vy));
   return cons;
}

static void sourceTests(void)
{
   SCIP* scip; SCIP_VAR* x; SCIP_VAR* v; SCIP_VAR* t; SCIP_CONS* cons; GRAPHEDGE edge;
   SCIP_SEPA* sepa; SCIP_SEPADATA* data; SCIP_VAR* negated; UNITROW unit; int i; int sign; int swap;
   CALL(SCIPcreate(&scip)); CALL(SCIPincludeDefaultPlugins(scip));CALL(SCIPcreateProbBasic(scip,"contracts"));
   CALL(SCIPcreateVarBasic(scip,&x,"x",-2,3,0,SCIP_VARTYPE_CONTINUOUS));CALL(SCIPaddVar(scip,x));
   CALL(SCIPcreateVarBasic(scip,&v,"v",-10,10,0,SCIP_VARTYPE_CONTINUOUS));CALL(SCIPaddVar(scip,v));
   CALL(SCIPcreateVarBasic(scip,&t,"t",-30,30,0,SCIP_VARTYPE_CONTINUOUS));CALL(SCIPaddVar(scip,t));
   for(i=2;i<=3;++i)for(sign=-1;sign<=1;sign+=2)for(swap=0;swap<2;++swap)
   {
      cons=makeEdge(scip,x,i==2?v:t,i,sign,-sign,0,0,0,swap);
      CHECK(graphEdge(scip,cons,&edge));CHECK(edge.x==x&&edge.y==(i==2?v:t)&&edge.power==i);
      CALL(SCIPreleaseCons(scip,&cons));
   }
   /* Each changes a distinct premise, including a one-sided epigraph. */
   for(i=0;i<9;++i)
   {
      cons=makeEdge(scip,x,v,i==0?4:(i==8?nextafter(2.0,3.0):2),1,i==1?-0.5:-1,i==2?0.25:0,
         i==3?-SCIPinfinity(scip):0,i==4?0.25:0,0);
      if(i==5)CALL(SCIPsetConsLocal(scip,cons,TRUE));
      if(i==6)CALL(SCIPsetConsChecked(scip,cons,FALSE));
      if(i==7)CALL(SCIPsetConsEnforced(scip,cons,FALSE));
      CHECK(!graphEdge(scip,cons,&edge));CALL(SCIPreleaseCons(scip,&cons));
   }
   CALL(SCIPgetNegatedVar(scip,x,&negated));
   CHECK(SCIPvarIsOriginal(negated)); /* broad predicate includes a negated original */
   CHECK(SCIPvarGetStatus(negated)==SCIP_VARSTATUS_NEGATED);
   CHECK(unitColumn(negated)==NULL);
   cons=makeEdge(scip,negated,v,2,1,-1,0,0,0,0);CHECK(!graphEdge(scip,cons,&edge));CALL(SCIPreleaseCons(scip,&cons));
   cons=makeEdge(scip,x,negated,3,1,-1,0,0,0,0);CHECK(!graphEdge(scip,cons,&edge));CALL(SCIPreleaseCons(scip,&cons));
   for(i=0;i<8;++i)
   {
      SCIP_VAR* vars[2]={x,v};SCIP_Real vals[2]={i==0?-1.0:1.0,i==0?1.0:-1.0};
      if(i==1)vals[0]=nextafter(1.0,2.0);
      if(i==2)vals[1]=-0.5;
      CALL(SCIPcreateConsBasicLinear(scip,&cons,"unit",2,vars,vals,i==3?-1.0:0.0,i==4?1.0:0.0));
      if(i==5)CALL(SCIPsetConsLocal(scip,cons,TRUE));
      if(i==6)CALL(SCIPsetConsChecked(scip,cons,FALSE));
      if(i==7)CALL(SCIPsetConsEnforced(scip,cons,FALSE));
      CHECK(unitRow(scip,cons,&unit)==(i==0));CALL(SCIPreleaseCons(scip,&cons));
   }
   CHECK(finiteEndpoint(scip,-2)&&finiteEndpoint(scip,0)&&finiteEndpoint(scip,0.8));
   CHECK(!finiteEndpoint(scip,SCIPinfinity(scip))&&!finiteEndpoint(scip,-SCIPinfinity(scip)));
   CHECK(!finiteEndpoint(scip,NAN)&&!finiteEndpoint(scip,INFINITY)&&!finiteEndpoint(scip,0x1p-1074));
   CHECK(!finiteEndpoint(scip,1e7));
   cons=makeEdge(scip,x,v,2,1,-1,0,0,0,0);CALL(SCIPaddCons(scip,cons));CALL(SCIPreleaseCons(scip,&cons));
   CALL(SCIPsetBoolParam(scip,"separating/sharedscalar/enabled",TRUE));
   CALL(SCIPtransformProb(scip));
   CHECK(SCIPsepaGetData(SCIPfindSepa(scip,"sharedscalar"))->ngraphs==0); /* missing cube */
   CALL(SCIPfreeTransform(scip));CALL(SCIPsetBoolParam(scip,"separating/sharedscalar/enabled",FALSE));
   cons=makeEdge(scip,x,t,3,1,-1,0,0,0,1);CALL(SCIPaddCons(scip,cons));CALL(SCIPreleaseCons(scip,&cons));
   sepa=SCIPfindSepa(scip,"sharedscalar");data=SCIPsepaGetData(sepa);
   CALL(SCIPtransformProb(scip));CHECK(data->graphs==NULL&&data->ngraphs==0); /* OFF */
   CALL(SCIPfreeTransform(scip));
   CALL(SCIPsetBoolParam(scip,"separating/sharedscalar/enabled",TRUE));
   CALL(SCIPtransformProb(scip));CHECK(data->ngraphs==1);CHECK(data->graphs[0].lb==-2&&data->graphs[0].ub==3);
   CHECK(unitColumn(x)==NULL); /* loose has no LP column */
   CALL(SCIPfreeTransform(scip));CHECK(data->ngraphs==0&&data->graphs==NULL);
   CALL(SCIPsetRealParam(scip,"limits/time",0));
   CALL(SCIPtransformProb(scip));CHECK(data->ngraphs==0);CALL(SCIPfreeTransform(scip));
   CALL(SCIPsetRealParam(scip,"limits/time",1e20));
   CALL(SCIPchgVarLb(scip,x,3));
   CALL(SCIPtransformProb(scip));CHECK(data->ngraphs==0);CALL(SCIPfreeTransform(scip));
   CALL(SCIPchgVarLb(scip,x,-2));
   CALL(SCIPtransformProb(scip));CHECK(data->ngraphs==1); /* fresh acquisition */
   CALL(SCIPfreeTransform(scip));
   /* More than the admitted equality count refuses the entire source cache. */
   for(i=0;i<MAXEDGES;++i)
   {
      cons=makeEdge(scip,x,v,2,1,-1,0,0,0,0);CALL(SCIPaddCons(scip,cons));CALL(SCIPreleaseCons(scip,&cons));
   }
   CALL(SCIPtransformProb(scip));CHECK(data->graphs==NULL&&data->ngraphs==0);CALL(SCIPfreeTransform(scip));
   CALL(SCIPreleaseVar(scip,&x));CALL(SCIPreleaseVar(scip,&v));CALL(SCIPreleaseVar(scip,&t));
   CALL(SCIPfree(&scip));CHECK(BMSgetMemoryUsed()==0);
   puts("PASS source grammar, sign/order, epigraph, bounds, OFF, transform/reset lifetime");
}

/** Independent synthetic map records point to a real live native LP column.
 * No solver-owned object is mutated; real renamed-alias coverage is separate below.
 */
static void aliasBoundaryTests(SCIP_VAR* active)
{
   SCIP_VAR orig; SCIP_VAR link;
   memset(&orig,0,sizeof(orig));memset(&link,0,sizeof(link));
   orig.varstatus=SCIP_VARSTATUS_ORIGINAL;orig.data.original.transvar=&link;
   link.varstatus=SCIP_VARSTATUS_AGGREGATED;link.data.aggregate.var=active;
   link.data.aggregate.scalar=1;link.data.aggregate.constant=0;
   CHECK(unitColumn(&orig)==NULL); /* even stored 1/0 has no original proof here */
   orig.data.original.transvar=active;CHECK(unitColumn(&orig)==active);orig.data.original.transvar=&link;
   link.data.aggregate.scalar=3.0*(1.0/3.0);CHECK(link.data.aggregate.scalar==1.0);
   CHECK(unitColumn(&orig)==NULL); /* rounded compression is never original authority */
   link.data.aggregate.scalar=nextafter(1.0,2.0);CHECK(unitColumn(&orig)==NULL);
   link.data.aggregate.scalar=1;link.data.aggregate.constant=0x1p-1074;CHECK(unitColumn(&orig)==NULL);
   link.data.aggregate.constant=0;link.varstatus=SCIP_VARSTATUS_MULTAGGR;CHECK(unitColumn(&orig)==NULL);
   link.varstatus=SCIP_VARSTATUS_FIXED;CHECK(unitColumn(&orig)==NULL);
   link.varstatus=SCIP_VARSTATUS_LOOSE;CHECK(unitColumn(&orig)==NULL);
   link.varstatus=SCIP_VARSTATUS_AGGREGATED;link.deleted=TRUE;CHECK(unitColumn(&orig)==NULL);
   link.deleted=FALSE;link.data.aggregate.var=&link;CHECK(unitColumn(&orig)==NULL); /* bounded cycle */
}

static void rowBoundaryTests(SCIP* scip, SCIP_SEPA* sepa, SCIP_VAR* v, SCIP_VAR* t)
{
   SCIP_ROW* row;
   CALL(SCIPcreateEmptyRowSepa(scip,&row,sepa,"unpublished-test",-SCIPinfinity(scip),0,FALSE,FALSE,TRUE));
   CALL(SCIPaddVarToRow(scip,row,v,-0.8));CALL(SCIPaddVarToRow(scip,row,t,1));
   CHECK(physicalRow(row,v,t,-0.8,1));CHECK(!physicalRow(row,v,t,-nextafter(0.8,1),1));
   CALL(SCIPchgRowRhs(scip,row,0.25));CHECK(!physicalRow(row,v,t,-0.8,1));CALL(SCIPreleaseRow(scip,&row));
   CALL(SCIPcreateEmptyRowSepa(scip,&row,sepa,"tiny-test",-SCIPinfinity(scip),0,FALSE,FALSE,TRUE));
   CALL(SCIPaddVarToRow(scip,row,v,0x1p-1074));CALL(SCIPaddVarToRow(scip,row,t,1));
   CHECK(!physicalRow(row,v,t,0x1p-1074,1));CALL(SCIPreleaseRow(scip,&row));
   CALL(SCIPcreateEmptyRowSepa(scip,&row,sepa,"duplicate-test",-SCIPinfinity(scip),0,FALSE,FALSE,TRUE));
   CALL(SCIPaddVarToRow(scip,row,v,-0.8));CALL(SCIPaddVarToRow(scip,row,v,1));
   CHECK(!physicalRow(row,v,v,-0.8,1));CALL(SCIPreleaseRow(scip,&row));
}

static SCIP_Longint storedlp = -1;
static int reoptimized;
static int contractsDone;
static int ordinaryCreates;
static int ordinaryReleases;
static int applied;
static int accepted;
static int weak;
static int nonviolated;
static SCIP_DECL_EVENTEXEC(readback)
{
   SCIP_ROW* row;
   if(SCIPeventGetType(event)==SCIP_EVENTTYPE_LPSOLVED)
   {
      if(applied && !reoptimized && SCIPgetLPSolstat(scip)==SCIP_LPSOLSTAT_OPTIMAL && SCIPgetNLPs(scip)>storedlp)
      {
         int k;int present=0;
         for(k=0;k<SCIPgetNLPRows(scip);++k)
            if(SCIProwGetOriginSepa(SCIPgetLPRows(scip)[k])==SCIPfindSepa(scip,"sharedscalar"))++present;
         CHECK(present==1);reoptimized=1;
         printf("REOPT lp=%lld prior=%lld iterations=%lld objective=%a rows=%d\n",SCIPgetNLPs(scip),storedlp,SCIPgetNLPIterations(scip),SCIPgetLPObjval(scip),present);
      }
      return SCIP_OKAY;
   }
   row=SCIPeventGetRow(event);
   SCIP_SEPA* owner=SCIProwGetOriginSepa(row);
   SCIP_SEPADATA* data;
   SCIP_SEPADATA audit;
   SCIP_VAR* v;SCIP_VAR* t;int i;int matched=0;
   if(owner==NULL||strcmp(SCIPsepaGetName(owner),"sharedscalar"))return SCIP_OKAY;
   data=SCIPsepaGetData(owner);audit=*data;audit.work=MAXWORK;
   CHECK(SCIProwGetLhs(row)==-SCIPinfinity(scip));
   for(i=0;i<data->ngraphs;++i)
   {
      GRAPH* g=&data->graphs[i];
      if(!currentGraph(scip,&audit,g,&v,&t))continue;
      if(physicalRow(row,v,t,g->lb,-1)||physicalRow(row,v,t,-g->ub,1))matched=1;
   }
   CHECK(matched);
   if(accepted==0)
   {
      SCIP_VAR* a=SCIPcolGetVar(SCIProwGetCols(row)[0]);
      SCIP_VAR* b=SCIPcolGetVar(SCIProwGetCols(row)[1]);
      SCIP_Real saved=data->deadline;SCIP_RESULT result;int points=data->points;
      aliasBoundaryTests(a);rowBoundaryTests(scip,owner,a,b);
      for(i=0;i<data->ngraphs;++i)
      {
         GRAPH bad=data->graphs[i];SCIP_ROW* probe;SCIP_VAR* pv;SCIP_VAR* pt;
         if(!currentGraph(scip,&audit,&data->graphs[i],&pv,&pt))continue;
         bad.lb=nextafter(bad.lb,-INFINITY);CHECK(!currentGraph(scip,&audit,&bad,&v,&t));
         bad=data->graphs[i];bad.square.y=bad.cube.y;CHECK(!currentGraph(scip,&audit,&bad,&v,&t));
         if(data->graphs[i].ub==0)continue;
         CALL(SCIPcreateEmptyRowSepa(scip,&probe,owner,"unpublished-controls",-SCIPinfinity(scip),0,FALSE,FALSE,TRUE));
         CALL(SCIPaddVarToRow(scip,probe,pv,-data->graphs[i].ub));CALL(SCIPaddVarToRow(scip,probe,pt,1));
         CHECK(physicalRow(probe,pv,pt,-data->graphs[i].ub,1));
         if(SCIPgetCutEfficacy(scip,NULL,probe)<=0)++nonviolated;
         else if(!SCIPisCutEfficacious(scip,NULL,probe))++weak;
         CALL(SCIPreleaseRow(scip,&probe));
      }
      data->deadline=0;CALL(sepaExeclpSharedscalar(scip,owner,&result,FALSE,0));
      CHECK(result==SCIP_DIDNOTRUN&&data->points==points);data->deadline=saved;
      data->points=MAXPOINTS;CALL(sepaExeclpSharedscalar(scip,owner,&result,FALSE,0));
      CHECK(result==SCIP_DIDNOTRUN);data->points=points;
   }
   if(SCIPeventGetType(event)==SCIP_EVENTTYPE_ROWADDEDSEPA)++accepted;
   if(SCIPeventGetType(event)==SCIP_EVENTTYPE_ROWADDEDLP)
   {
      ++applied;storedlp=SCIPgetNLPs(scip);
      CHECK(inLP(scip,&audit,SCIPcolGetVar(SCIProwGetCols(row)[0]),SCIPcolGetVar(SCIProwGetCols(row)[1]),SCIProwGetVals(row)[0],SCIProwGetVals(row)[1]));
   }
   printf("READBACK event=%s lhs=%a rhs=%a constant=%a local=%d n=%d efficacy=%a",
      SCIPeventGetType(event)==SCIP_EVENTTYPE_ROWADDEDLP?"LP":"SEPA",SCIProwGetLhs(row),SCIProwGetRhs(row),SCIProwGetConstant(row),SCIProwIsLocal(row),SCIProwGetNNonz(row),SCIPgetCutEfficacy(scip,NULL,row));
   for(i=0;i<SCIProwGetNNonz(row);++i)printf(" %s:%a",SCIPvarGetName(SCIPcolGetVar(SCIProwGetCols(row)[i])),SCIProwGetVals(row)[i]);
   puts("");
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT(eventInit)
{
   SCIP_CALL(SCIPcatchEvent(scip,SCIP_EVENTTYPE_ROWADDEDSEPA|SCIP_EVENTTYPE_ROWADDEDLP|SCIP_EVENTTYPE_LPSOLVED,eventhdlr,NULL,NULL));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(eventExit)
{
   SCIP_CALL(SCIPdropEvent(scip,SCIP_EVENTTYPE_ROWADDEDSEPA|SCIP_EVENTTYPE_ROWADDEDLP|SCIP_EVENTTYPE_LPSOLVED,eventhdlr,NULL,-1));
   return SCIP_OKAY;
}

static void installContracts(SCIP* scip);

int main(int argc,char** argv)
{
   SCIP* scip;SCIP_EVENTHDLR* eventhdlr;SCIP_SEPADATA* data;SCIP_SEPA* sepa;SCIP* copy;
   int i;int renamed=0;SCIP_Bool valid;SCIP_SEPADATA audit;
   if(argc==1){sourceTests();return 0;}
   CHECK(argc==2 || argc==3);
   CALL(SCIPcreate(&scip));CALL(SCIPincludeDefaultPlugins(scip));
   CALL(SCIPincludeEventhdlrBasic(scip,&eventhdlr,"jc04-readback","native row contract",readback,NULL));
   CALL(SCIPsetEventhdlrInit(scip,eventhdlr,eventInit));CALL(SCIPsetEventhdlrExit(scip,eventhdlr,eventExit));
   if(argc==2)installContracts(scip);else contractsDone=1;
   CALL(SCIPsetBoolParam(scip,"separating/sharedscalar/enabled",TRUE));
   CALL(SCIPsetIntParam(scip,"lp/threads",1));CALL(SCIPsetIntParam(scip,"parallel/maxnthreads",1));
   CALL(SCIPsetLongintParam(scip,"limits/nodes",1));CALL(SCIPsetRealParam(scip,"limits/time",1e20));
   { char norm;SCIP_Bool enabled;CALL(SCIPgetCharParam(scip,"separating/efficacynorm",&norm));CALL(SCIPgetBoolParam(scip,"separating/sharedscalar/enabled",&enabled));printf("CONFIG norm=%c enabled=%d time=1e20 nodes=1 lpthreads=1 parallelthreads=1\n",norm,enabled); }
   CALL(SCIPreadProb(scip,argv[1],NULL));CALL(SCIPsolve(scip));
   sepa=SCIPfindSepa(scip,"sharedscalar");data=SCIPsepaGetData(sepa);
   CHECK(accepted==1&&applied==1&&reoptimized&&contractsDone&&data->added&&data->ngraphs==78);
   CHECK(ordinaryCreates<=data->opportunities&&ordinaryReleases==ordinaryCreates);
   CHECK(SCIPsepaGetNCutsApplied(sepa)==1&&SCIPsepaGetNCutsAdded(sepa)==1);audit=*data;audit.work=MAXWORK;
   for(i=0;i<data->ngraphs;++i)
   {
      SCIP_VAR* v;SCIP_VAR* t;GRAPH* g=&data->graphs[i];
      if(currentGraph(scip,&audit,g,&v,&t))
      {
         const char* name=SCIPvarGetName(g->square.y);
         printf("SOURCE graph=%d x=%s square=%s cube=%s v=%s t=%s lb=%a ub=%a\n",i,SCIPvarGetName(g->square.x),name,SCIPvarGetName(g->cube.y),SCIPvarGetName(v),SCIPvarGetName(t),g->lb,g->ub);
         if(strcmp(SCIPvarGetName(v)+2,name))++renamed;
      }
   }
   CHECK(renamed>0&&nonviolated>0&&weak>0);
   {
      SCIP_RESULT result;
      CALL(sepaExeclpSharedscalar(scip,sepa,&result,FALSE,0));CHECK(result==SCIP_DIDNOTRUN);
   }
   CALL(SCIPcreate(&copy));CALL(SCIPcopy(scip,copy,NULL,NULL,"copy",TRUE,FALSE,FALSE,FALSE,&valid));
   CHECK(SCIPfindSepa(copy,"sharedscalar")==NULL);CALL(SCIPfree(&copy));
   printf("ACTIVATION accepted=%d applied=%d source_triples=%d renamed=%d points=%d nonviolated=%d weak=%d opportunities=%d creates=%d releases=%d workleft=%d\n",accepted,applied,data->ngraphs,renamed,data->points,nonviolated,weak,data->opportunities,ordinaryCreates,ordinaryReleases,data->work);
#ifdef SELECTION_METERS
   printf("METERS C=%lld P=%lld G=%lld U=%lld L=%lld T=%lld F=%lld cpu=%g\n",meterC,meterP,meterG,meterU,meterL,meterT,meterF,meterCPU);
#endif
   CALL(SCIPprintStatistics(scip,NULL));
   CALL(SCIPfreeTransform(scip));CHECK(data->graphs==NULL&&data->ngraphs==0&&!data->added);
   CALL(SCIPfree(&scip));CHECK(BMSgetMemoryUsed()==0);puts("PASS ordinary-route activation/readback and copy/reset lifetime");
   return 0;
}

/* Run destructive boundary probes against a callback-local copy of the acquired
 * source cache at a genuine optimal root LP. Only the add boundary is intercepted
 * in these probes. The ordinary run afterwards uses every real API, including add.
 */
#ifdef SHARED_SCALAR_NATIVE_ALLOCATION_TEST
/* Defined only by the separately instrumented native lp.c test object. */
int sharedscalarAllocationFault;
#endif
static int probing;
static int fault;
static int creations;
static int releases;
static int live;
static int peak;
static int scores;
static int adds;
static int firstindex;
static SCIP_ROW* latesttrial;
static int selectedindex;
static SCIP_Real selectedscore;
static SCIP_VAR* selectedv;
static SCIP_VAR* selectedt;
static SCIP_Real selectedcv;
static SCIP_Real selectedct;
static SCIP_SEPADATA* probeData;
static SCIP_Real testPrimal(SCIP_VAR* v)
{
   SCIP_Real value=SCIPvarGetLPSol(v);
   if(probing && creations==1 && fault==30)probeData->work=0;
   if(probing && creations==1 && fault==31)probeData->deadline=0;
   return value;
}
static SCIP_RETCODE testCreate(SCIP* s, SCIP_ROW** r, SCIP_SEPA* sep, const char* n,
   SCIP_Real l, SCIP_Real u, SCIP_Bool local, SCIP_Bool mod, SCIP_Bool rem)
{
   SCIP_RETCODE rc;
#ifdef SHARED_SCALAR_NATIVE_ALLOCATION_TEST
   SCIP_Longint membefore=SCIPgetMemUsed(s);
#endif
   if(probing && fault==1 && ++creations==2)return SCIP_NOMEMORY;
   if(probing && fault!=1)++creations;
#ifdef SHARED_SCALAR_NATIVE_ALLOCATION_TEST
   if(probing && creations==2 && (fault==24 || fault==25))sharedscalarAllocationFault=fault-23;
#endif
   rc=SCIPcreateEmptyRowSepa(s,r,sep,n,l,u,local,mod,rem);
#ifdef SHARED_SCALAR_NATIVE_ALLOCATION_TEST
   if(sharedscalarAllocationFault)
   {
      CHECK(rc==SCIP_NOMEMORY && *r==NULL && SCIPgetMemUsed(s)==membefore);
      printf("NATIVE-ALLOCATION fault=%d memory_before=%lld memory_after=%lld row_null=%d\n",sharedscalarAllocationFault,membefore,SCIPgetMemUsed(s),*r==NULL);
      sharedscalarAllocationFault=0;
   }
#endif
   if(probing && rc==SCIP_OKAY){latesttrial=*r;++live;if(live>peak)peak=live;if(creations==1)firstindex=SCIProwGetIndex(*r);}
   if(!probing && rc==SCIP_OKAY){++ordinaryCreates;printf("TRIAL create=%d work=%d lp=%lld\n",ordinaryCreates,SCIPsepaGetData(sep)->work,SCIPgetNLPs(s));}
   return rc;
}
static SCIP_RETCODE testVars(SCIP* s, SCIP_ROW* r, int n, SCIP_VAR** vars, SCIP_Real* vals)
{
   SCIP_RETCODE rc;
#ifdef SHARED_SCALAR_NATIVE_ALLOCATION_TEST
   SCIP_Longint membefore=SCIPgetMemUsed(s);
   if(probing && creations==2 && fault>=26 && fault<=29)sharedscalarAllocationFault=fault-23;
#endif
   if(probing && creations==2 && fault==2)return SCIP_ERROR;
   if(probing && creations==2 && fault==3)
   {
      rc=SCIPaddVarsToRow(s,r,1,vars,vals);
      return rc==SCIP_OKAY ? SCIP_ERROR : rc;
   }
   rc=SCIPaddVarsToRow(s,r,n,vars,vals);
#ifdef SHARED_SCALAR_NATIVE_ALLOCATION_TEST
   if(sharedscalarAllocationFault)
   {
      CHECK(rc==SCIP_NOMEMORY && SCIProwGetNNonz(r)==0 && SCIPgetMemUsed(s)==membefore);
      printf("NATIVE-GROWTH fault=%d memory_before=%lld memory_after=%lld entries=%d\n",sharedscalarAllocationFault,membefore,SCIPgetMemUsed(s),SCIProwGetNNonz(r));
      sharedscalarAllocationFault=0;
   }
#endif
   return rc;
}

static SCIP_RETCODE testRelease(SCIP* s, SCIP_ROW** r)
{
   SCIP_RETCODE rc;
   if(probing && fault==21 && releases==0){++releases;return SCIP_ERROR;}
   rc=SCIPreleaseRow(s,r);
   if(probing && fault==19 && releases==0)CALL(SCIPchgRowRhs(s,latesttrial,0.125));
   if(probing && fault==17 && releases==0)probeData->work=129;
   if(probing){++releases;if(rc==SCIP_OKAY)--live;if((fault==4 && releases==1)||(fault==22 && adds==1))return SCIP_ERROR;}
   if(!probing && rc==SCIP_OKAY)++ordinaryReleases;
   return rc;
}
static SCIP_Real testScore(SCIP* s, SCIP_SOL* sol, SCIP_ROW* r)
{
   SCIP_Real value=SCIPgetCutEfficacy(s,sol,r);
   if(probing)
   {
      ++scores;
      if(fault==33 && scores==1)
      { SCIP_SEPADATA audit=*probeData;SCIP_VAR* v;SCIP_VAR* t;int before;
        audit.work=MAXWORK;before=audit.work;CHECK(currentGraph(s,&audit,&audit.graphs[1],&v,&t));
        probeData->work=128+SCREENWORK+before-audit.work+SCIPgetNLPRows(s);
      }
      CHECK(adds==0); /* no acceptance during traversal or final scoring */
      if(fault==5 && scores==2)probeData->work=0;
      if(fault==6 && scores==2)probeData->deadline=0;
      if(fault==7 && scores==2)return NAN;
      if(fault==8 && scores==2)return 0;
      if(fault==9 && scores==2)probeData->graphs[1].lb=nextafter(probeData->graphs[1].lb,-INFINITY);
      if(fault==10 && scores==3)probeData->work=0; /* final publication */
      if(fault==20 && scores==2)probeData->graphs[1].square.y=probeData->graphs[1].cube.y;
   }
   if(!probing)
   {
      int k;SCIP_SEPADATA* d=SCIPsepaGetData(SCIPfindSepa(s,"sharedscalar"));
      printf("SCORE row=%d value=%a applicable=%d threshold=%d new=%d work=%d lp=%lld",SCIProwGetIndex(r),value,SCIPisCutApplicable(s,r),SCIPisCutEfficacious(s,NULL,r),SCIPisCutNew(s,r),d->work,SCIPgetNLPs(s));
      for(k=0;k<SCIProwGetNNonz(r);++k)printf(" %s:%a",SCIPvarGetName(SCIPcolGetVar(SCIProwGetCols(r)[k])),SCIProwGetVals(r)[k]);
      puts("");
   }
   return value;
}
static SCIP_Bool testNew(SCIP* s, SCIP_ROW* r)
{
   if(probing && ((fault==12 && scores==2)||fault==15))return FALSE;
   if(probing && ((fault==18 && scores==2)||(fault==23 && scores==3)))
   {
      SCIP_Bool fresh;
      CALL(SCIPaddPoolCut(s,r));fresh=SCIPisCutNew(s,r);CHECK(!fresh);CALL(SCIPdelPoolCut(s,r));
      return fresh;
   }
   return SCIPisCutNew(s,r);
}
static SCIP_Bool testStopped(SCIP* s)
{
   return (probing && fault==11 && scores>=2) || SCIPisStopped(s);
}
static SCIP_Bool testApplicable(SCIP* s, SCIP_ROW* r)
{
   return !(probing && fault==16 && SCIProwGetIndex(r)!=firstindex) && SCIPisCutApplicable(s,r);
}
static SCIP_RETCODE testAdd(SCIP* s, SCIP_ROW* r, SCIP_Bool force, SCIP_Bool* infeasible)
{
   if(probing)
   {
      CHECK(live==1 && adds==0);++adds;
      if(fault==13)return SCIP_ERROR;
      *infeasible=fault==14;
      selectedindex=SCIProwGetIndex(r);
      selectedscore=SCIPgetCutEfficacy(s,NULL,r);
      selectedv=SCIPcolGetVar(SCIProwGetCols(r)[0]);selectedt=SCIPcolGetVar(SCIProwGetCols(r)[1]);
      selectedcv=SCIProwGetVals(r)[0];selectedct=SCIProwGetVals(r)[1];
      return SCIP_OKAY;
   }
   return SCIPaddRow(s,r,force,infeasible);
}

static SCIP_RESULT probe(SCIP* s, SCIP_SEPA* sep, GRAPH* graphs, int n, int rows, int points,
   int work, int f, int expectedattempts, int expectedadd, SCIP_RETCODE expectedrc)
{
   SCIP_SEPADATA* d=SCIPsepaGetData(sep);
   SCIP_SEPADATA saved=*d;
   SCIP_RESULT result;
   d->graphs=graphs;d->ngraphs=n;d->opportunities=rows;d->points=points;d->work=work;d->added=FALSE;
   probing=1;probeData=d;fault=f;creations=releases=live=peak=scores=adds=0;
   CHECK(sepaExeclpSharedscalar(s,sep,&result,FALSE,0)==expectedrc);
   CHECK(creations==expectedattempts && adds==expectedadd && live==0 && peak<=2);
   CHECK(d->opportunities==rows+((f==30||f==31||f==33)?2:expectedattempts) && d->points==points+(result!=SCIP_DIDNOTRUN));
   if(expectedadd && f!=13)CHECK(d->added && result==(f==14?SCIP_CUTOFF:SCIP_SEPARATED));
   if(f==13)CHECK(!d->added && result==SCIP_DIDNOTFIND);
   printf("CONTRACT fault=%d attempts=%d releases=%d peak=%d scores=%d add=%d result=%d work=%d\n",
      f,creations,releases,peak,scores,adds,result,d->work);
   probing=0;*d=saved;
   return result;
}

/* Fresh production-seam qualification: each physical native row is scored on
 * the SAME two live column primals used by the screen. Restore the LP primals
 * before returning to the solver; these rows never enter its stores.
 */
static void numericTests(SCIP* s, SCIP_SEPA* sep, SCIP_VAR* v, SCIP_VAR* t)
{
   const double cases[][3] = {
      {1, 2, 3}, {-1, 2, 3}, {1e-6, -1e-310, -1e-310},
      {1e6, 0x1p-1000, 0x1p-980}, {-1e6, -1e12, 1e18},
      {0x1.999999999999ap-1, 0x1.0000000000001p+20, 0x1.999999999999cp+19},
      {1e-6, 0x1p-1074, 0x1p-1074}, {1e6, 1e300, 1e306},
      {-1e-6, -1e-300, 1e-306}, {1, -0.0, 0.0}
   };
   SCIP_COL* vc=SCIPvarGetCol(v);SCIP_COL* tc=SCIPvarGetCol(t);
   double vs=vc->primsol,ts=tc->primsol,threshold;char norm;
   int i,sign,k,checks=0,rejects=0;
   CALL(SCIPgetRealParam(s,"separating/minefficacyroot",&threshold));
   CALL(SCIPgetCharParam(s,"separating/efficacynorm",&norm));
   printf("ENV qualified=%d FLT_EVAL_METHOD=%d mantissa=%d round=%d\n",screenEnvironment(),FLT_EVAL_METHOD,DBL_MANT_DIG,fegetround());
   for(i=0;i<(int)(sizeof(cases)/sizeof(cases[0]));++i)for(sign=-1;sign<=1;sign+=2)
   {
      SCIP_ROW* row;double score;
      vc->primsol=cases[i][1];tc->primsol=cases[i][2];
      CALL(SCIPcreateEmptyRowSepa(s,&row,sep,"numeric",-SCIPinfinity(s),0,FALSE,FALSE,TRUE));
      CALL(SCIPaddVarsToRow(s,row,2,(SCIP_VAR*[]){v,t},(SCIP_Real[]){cases[i][0],sign}));
      CHECK(physicalRow(row,v,t,cases[i][0],sign));
      score=SCIPgetCutEfficacy(s,NULL,row);
      for(k=0;k<3;++k)
      {
         double tau=k==0?0:(k==1?MAX(0,score):nextafter(MAX(0,score),INFINITY));
         int reject;
         CALL(SCIPsetRealParam(s,"separating/minefficacyroot",tau));
         reject=screenCandidate(s,v,t,cases[i][0],sign,FALSE,0);
         CHECK(!reject || !SCIPisCutEfficacious(s,NULL,row));
         rejects+=reject;++checks;
         { int b;for(b=-1;b<=1;++b)
           { double best=b<0?nextafter(score,-INFINITY):(b>0?nextafter(score,INFINITY):score);
             reject=screenCandidate(s,v,t,cases[i][0],sign,TRUE,best);
             CHECK(!reject || score<=tau || score<=best);++checks;
           }
         }
      }
      CALL(SCIPreleaseRow(s,&row));
   }
   CHECK(!screenEnvironment() || rejects>0);
   CALL(SCIPsetRealParam(s,"separating/minefficacyroot",threshold));
   vc->primsol=1;tc->primsol=2;
   CALL(SCIPsetCharParam(s,"separating/efficacynorm",'m'));
   CHECK(!screenCandidate(s,v,t,1,-1,FALSE,0));
   CALL(SCIPsetCharParam(s,"separating/efficacynorm",norm));
   vc->primsol=DBL_MAX;CHECK(!screenCandidate(s,v,t,1e6,-1,FALSE,0));
   vc->primsol=NAN;CHECK(!screenCandidate(s,v,t,1,-1,FALSE,0));
   vc->primsol=1;tc->primsol=INFINITY;CHECK(!screenCandidate(s,v,t,1,-1,FALSE,0));
#if defined(__x86_64__) && defined(__SSE2__)
   { unsigned int csr=_mm_getcsr();
     _mm_setcsr(csr|0x8040u);CHECK(!screenEnvironment());
     CHECK(!screenCandidate(s,v,t,1,-1,FALSE,0));_mm_setcsr(csr);
     _mm_setcsr((csr & ~0x80u) & ~0x3fu);CHECK(!screenEnvironment());
     CHECK(!screenCandidate(s,v,t,1,-1,FALSE,0));_mm_setcsr(csr);
   }
#endif
   { int rounding=fegetround();CHECK(fesetround(FE_DOWNWARD)==0);
     CHECK(!screenEnvironment());CHECK(!screenCandidate(s,v,t,1,-1,FALSE,0));
     CHECK(fesetround(rounding)==0);
   }
   { SCIP_ROW* candidate;SCIP_ROW* best;double a,b;SCIP_SEPADATA audit=*SCIPsepaGetData(sep);
     vc->primsol=1;tc->primsol=0.1;audit.work=MAXWORK;
     CALL(SCIPsetRealParam(s,"separating/minefficacyroot",0));
     CALL(SCIPcreateEmptyRowSepa(s,&candidate,sep,"best-bound-candidate",-SCIPinfinity(s),0,FALSE,FALSE,TRUE));
     CALL(SCIPaddVarsToRow(s,candidate,2,(SCIP_VAR*[]){v,t},(SCIP_Real[]){1e-6,1}));
     CALL(SCIPcreateEmptyRowSepa(s,&best,sep,"best-bound-qualified",-SCIPinfinity(s),0,FALSE,FALSE,TRUE));
     CALL(SCIPaddVarsToRow(s,best,2,(SCIP_VAR*[]){v,t},(SCIP_Real[]){1,1}));
     CHECK(physicalRow(candidate,v,t,1e-6,1) && physicalRow(best,v,t,1,1));
     CHECK(SCIPisCutApplicable(s,best) && SCIPisCutEfficacious(s,NULL,best) && SCIPisCutNew(s,best) && !inLP(s,&audit,v,t,1,1));
     a=SCIPgetCutEfficacy(s,NULL,candidate);b=SCIPgetCutEfficacy(s,NULL,best);
     CHECK(a>0 && b>a && SCIPisCutEfficacious(s,NULL,candidate));
     CHECK(!screenCandidate(s,v,t,1e-6,1,FALSE,0));
     CHECK(screenCandidate(s,v,t,1e-6,1,TRUE,b)==screenEnvironment());
     CALL(SCIPreleaseRow(s,&candidate));CALL(SCIPreleaseRow(s,&best));
     CALL(SCIPsetRealParam(s,"separating/minefficacyroot",threshold));
   }
   vc->primsol=vs;tc->primsol=ts;
   printf("PASS production numeric signed/cancellation/subnormal/extreme/native threshold checks=%d rejects=%d and fallback\n",checks,rejects);
}

static void screenedPolicyTests(SCIP* s, SCIP_SEPA* sep, GRAPH* pair)
{
   SCIP_SEPADATA* d=SCIPsepaGetData(sep);SCIP_SEPADATA saved=*d,audit=*d;
   SCIP_VAR *pv[2],*pt[2],*v=NULL,*t=NULL;SCIP_COL* vc;SCIP_COL* tc;
   GRAPH skip;GRAPH many[65];SCIP_RESULT result;double vs,ts;char norm;
   int i,proofwork,skipwork,nativework,found=0;
   if(!screenEnvironment())return;
   for(i=0;i<2;++i)CHECK(currentGraph(s,&audit,&pair[i],&pv[i],&pt[i]));
   for(i=0;i<d->ngraphs;++i)
   {
      audit=*d;audit.work=MAXWORK;
      if(d->graphs[i].lb!=0 || d->graphs[i].ub<=0 || !currentGraph(s,&audit,&d->graphs[i],&v,&t))continue;
      if(v==pv[0] || v==pt[0] || t==pv[0] || t==pt[0] || v==pv[1] || v==pt[1] || t==pv[1] || t==pt[1])continue;
      skip=d->graphs[i];found=1;break;
   }
   CHECK(found);vc=SCIPvarGetCol(v);tc=SCIPvarGetCol(t);vs=vc->primsol;ts=tc->primsol;
   vc->primsol=1;tc->primsol=-1;
   CHECK(screenCandidate(s,v,t,-skip.ub,1,FALSE,0));
   audit=*d;audit.work=MAXWORK;CHECK(currentGraph(s,&audit,&skip,&v,&t));proofwork=MAXWORK-audit.work;
   many[0]=pair[0];for(i=1;i<64;++i)many[i]=skip;many[64]=pair[1];
   d->graphs=many;d->ngraphs=65;d->opportunities=d->points=0;d->work=MAXWORK;d->added=FALSE;
   probing=1;probeData=d;fault=0;creations=releases=live=peak=scores=adds=0;
   CALL(sepaExeclpSharedscalar(s,sep,&result,FALSE,0));
   CHECK(d->opportunities==64 && creations==1 && adds==1 && live==0 && selectedindex==firstindex);
   CALL(sepaExeclpSharedscalar(s,sep,&result,FALSE,0));CHECK(result==SCIP_DIDNOTRUN);
   *d=saved;d->graphs=&skip;d->ngraphs=1;d->opportunities=d->points=0;d->added=FALSE;d->work=MAXWORK;
   creations=releases=live=peak=scores=adds=0;
   CALL(sepaExeclpSharedscalar(s,sep,&result,FALSE,0));skipwork=MAXWORK-d->work;
   CHECK(skipwork==128+proofwork+SCREENWORK && d->opportunities==1 && creations==0);
   for(i=1;i<64;++i){CALL(sepaExeclpSharedscalar(s,sep,&result,FALSE,0));CHECK(d->opportunities==i+1 && d->points==i+1);}
   CALL(sepaExeclpSharedscalar(s,sep,&result,FALSE,0));CHECK(result==SCIP_DIDNOTRUN && creations==0 && adds==0);
   d->opportunities=d->points=0;d->work=128+proofwork+SCREENWORK;
   CALL(sepaExeclpSharedscalar(s,sep,&result,FALSE,0));CHECK(d->work==0 && d->opportunities==1 && creations==0 && adds==0);
   CALL(SCIPgetCharParam(s,"separating/efficacynorm",&norm));CALL(SCIPsetCharParam(s,"separating/efficacynorm",'m'));
   d->opportunities=d->points=0;d->work=MAXWORK;
   CALL(sepaExeclpSharedscalar(s,sep,&result,FALSE,0));nativework=MAXWORK-d->work;
   CHECK(creations==1 && live==0 && nativework==skipwork+32);
   CALL(SCIPsetCharParam(s,"separating/efficacynorm",norm));
   probing=0;vc->primsol=vs;tc->primsol=ts;*d=saved;
   for(i=30;i<=33;++i)if(i!=32)probe(s,sep,pair,2,0,0,MAXWORK,i,1,0,SCIP_OKAY);
   puts("PASS actual skipped opportunities/candidate65 exclusion/repeated callback persistence/exact screen debit+native debit/screen work+deadline abort with best cleanup");
}

static SCIP_DECL_SEPAEXECLP(contractExec)
{
   SCIP_SEPA* sep=SCIPfindSepa(scip,"sharedscalar");
   SCIP_SEPADATA* d=SCIPsepaGetData(sep);
   GRAPH pair[2];GRAPH many[65];GRAPH bad;
   SCIP_Real low=SCIPinfinity(scip),high=-1;
   SCIP_VAR* hv=NULL;SCIP_VAR* ht=NULL;
   SCIP_Real hcv=0,hct=0;
   int i;int j;SCIP_RESULT r;
   *result=SCIP_DIDNOTFIND;
   if(contractsDone || d->ngraphs==0 || !selectionCurrent(scip,d,SCIPgetNLPs(scip)))return SCIP_OKAY;
   /* Independent enumeration uses native rows/norms on this actual LP. It changes
    * only the audit copy of work and never renews the production envelope. */
   for(i=0;i<d->ngraphs;++i)
   {
      SCIP_SEPADATA audit=*d;SCIP_VAR* v;SCIP_VAR* t;
      audit.work=MAXWORK;
      if(!currentGraph(scip,&audit,&d->graphs[i],&v,&t) || d->graphs[i].ub==0)continue;
      {
         SCIP_ROW* row;SCIP_Real e;
         CALL(SCIPcreateEmptyRowSepa(scip,&row,sep,"audit",-SCIPinfinity(scip),0,FALSE,FALSE,TRUE));
         CALL(SCIPaddVarToRow(scip,row,v,-d->graphs[i].ub));CALL(SCIPaddVarToRow(scip,row,t,1));
         e=SCIPgetCutEfficacy(scip,NULL,row);
         if(SCIPisCutEfficacious(scip,NULL,row)&&SCIPisCutNew(scip,row)&&!inLP(scip,&audit,v,t,-d->graphs[i].ub,1))
         {
            if(e<low){low=e;pair[0]=d->graphs[i];}
            if(e>high){high=e;pair[1]=d->graphs[i];hv=v;ht=t;hcv=-d->graphs[i].ub;hct=1;}
         }
         CALL(SCIPreleaseRow(scip,&row));
      }
   }
   if(!(high>low && low>0))return SCIP_OKAY;
   CHECK(pair[0].lb==0 && pair[1].lb==0);
   contractsDone=1;
   numericTests(scip,sep,hv,ht);
   screenedPolicyTests(scip,sep,pair);
   printf("CONTRACT native later-better low=%a high=%a\n",low,high);
   probe(scip,sep,pair,2,0,0,MAXWORK,0,2,1,SCIP_OKAY);
   CHECK(selectedscore==high);
   CHECK((selectedv==hv && selectedcv==hcv && selectedt==ht && selectedct==hct)
      ||(selectedv==ht && selectedcv==hct && selectedt==hv && selectedct==hcv));
   /* Equal real native scores from identical sources preserve the first source.
    * Strict tie is also observed below via release order (no extra replacement).
    */
   many[0]=pair[1];many[1]=pair[1];
   probe(scip,sep,many,2,0,0,MAXWORK,0,2,1,SCIP_OKAY);CHECK(selectedscore==high && selectedindex==firstindex);
   for(i=0;i<65;++i)many[i]=pair[1];
   probe(scip,sep,many,65,0,0,MAXWORK,0,64,1,SCIP_OKAY);
   probe(scip,sep,pair,2,63,63,MAXWORK,0,1,1,SCIP_OKAY);CHECK(selectedscore==low);
   probe(scip,sep,pair,2,64,0,MAXWORK,0,0,0,SCIP_OKAY);
   probe(scip,sep,pair,2,0,64,MAXWORK,0,0,0,SCIP_OKAY);
   probe(scip,sep,pair,2,0,0,1,0,0,0,SCIP_OKAY);
   bad=pair[0];bad.lb=nextafter(bad.lb,-INFINITY);
   probe(scip,sep,&bad,1,0,0,MAXWORK,0,0,0,SCIP_OKAY);
   for(j=1;j<=23;++j)
   {
      GRAPH saved=pair[1];
      if(j==17)continue;
      r=probe(scip,sep,pair,2,0,0,MAXWORK,j,j==1?2:2,
         (j==7||j==8||j==12||j==13||j==14||j==16||j==18||j==22)?1:0,
         (j==1?SCIP_NOMEMORY:((j>=2&&j<=4)||j==13||j==21||j==22?SCIP_ERROR:SCIP_OKAY)));
      (void)r;pair[1]=saved;
   }
#ifdef SHARED_SCALAR_NATIVE_ALLOCATION_TEST
   probe(scip,sep,pair,2,0,0,MAXWORK,24,2,0,SCIP_NOMEMORY);
   probe(scip,sep,pair,2,0,0,MAXWORK,25,2,0,SCIP_NOMEMORY);
   for(i=26;i<=29;++i)probe(scip,sep,pair,2,0,0,MAXWORK,i,2,0,SCIP_NOMEMORY);
#endif
   {
      SCIP_SEPADATA saved=*d;int previous;
      d->graphs=pair;d->ngraphs=1;d->opportunities=d->points=0;d->added=FALSE;d->work=MAXWORK;
      probing=1;probeData=d;fault=15;creations=releases=live=peak=scores=adds=0;
      for(i=0;i<64;++i)
      {
         previous=d->work;CALL(sepaExeclpSharedscalar(scip,sep,&r,FALSE,0));
         CHECK(r==SCIP_DIDNOTFIND && d->points==i+1 && d->opportunities==i+1 && d->work<previous);
      }
      CALL(sepaExeclpSharedscalar(scip,sep,&r,FALSE,0));CHECK(r==SCIP_DIDNOTRUN && creations==64 && adds==0 && live==0);
      /* 63 genuine no-match calls spend points but no rows. The 64th publishes. */
      d->graphs=&bad;d->opportunities=d->points=0;d->work=MAXWORK;fault=0;creations=scores=adds=0;
      for(i=0;i<63;++i){CALL(sepaExeclpSharedscalar(scip,sep,&r,FALSE,0));CHECK(r==SCIP_DIDNOTFIND && d->opportunities==0);}
      d->graphs=pair;CALL(sepaExeclpSharedscalar(scip,sep,&r,FALSE,0));CHECK(r==SCIP_SEPARATED && d->points==64 && d->added && live==0);
      probing=0;*d=saved;
   }
   {
      GRAPH alias;SCIP_Bool found=FALSE;
      for(i=0;i<d->ngraphs;++i)
         if(unitColumn(d->graphs[i].square.y)==NULL)
         {
            SCIP_SEPADATA audit=*d;SCIP_VAR* v;SCIP_VAR* t;
            if(currentGraph(scip,&audit,&d->graphs[i],&v,&t))
            {
               alias=d->graphs[i];audit=*d;audit.work=8;
               CHECK(graphColumn(scip,&audit,alias.square.y)==NULL && audit.work<=0);found=TRUE;break;
            }
         }
      CHECK(found);many[0]=pair[1];many[1]=pair[1];many[2]=alias;
      probe(scip,sep,many,3,0,0,MAXWORK,17,2,0,SCIP_OKAY);
   }
   {
      int init;SCIP_Real fac;
      CALL(SCIPgetIntParam(scip,"memory/arraygrowinit",&init));CALL(SCIPgetRealParam(scip,"memory/arraygrowfac",&fac));
      CALL(SCIPsetIntParam(scip,"memory/arraygrowinit",0));CALL(SCIPsetRealParam(scip,"memory/arraygrowfac",1));
      probe(scip,sep,pair,2,0,0,MAXWORK,0,2,1,SCIP_OKAY);CHECK(selectedscore==high);
      CALL(SCIPsetIntParam(scip,"memory/arraygrowinit",init));CALL(SCIPsetRealParam(scip,"memory/arraygrowfac",fac));
   }
   puts("PASS cumulative 64 callback/materialization and real last-callback publication");
   puts("PASS native tournament/64 cap/last callback/partial errors/global refusal and two-owner cleanup");
   return SCIP_OKAY;
}
static void installContracts(SCIP* s)
{
   SCIP_SEPA* sep;
   CALL(SCIPincludeSepaBasic(s,&sep,"selection-contracts","native bounded selection tests",-999999,0,1,FALSE,TRUE,contractExec,NULL,NULL));
}
