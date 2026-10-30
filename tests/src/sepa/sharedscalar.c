/* Licensed under the Apache License, Version 2.0. */
/* Standalone native contract regression; also built by the normal test CMake scan. */
#include "scip/scipdefplugins.h"
#include "scip/sepa_sharedscalar.c"
#include <stdlib.h>
#include "scip/struct_var.h"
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

static int applied;
static int accepted;
static int weak;
static int nonviolated;
static SCIP_DECL_EVENTEXEC(readback)
{
   SCIP_ROW* row=SCIPeventGetRow(event);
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
      ++applied;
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
   SCIP_CALL(SCIPcatchEvent(scip,SCIP_EVENTTYPE_ROWADDEDSEPA|SCIP_EVENTTYPE_ROWADDEDLP,eventhdlr,NULL,NULL));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(eventExit)
{
   SCIP_CALL(SCIPdropEvent(scip,SCIP_EVENTTYPE_ROWADDEDSEPA|SCIP_EVENTTYPE_ROWADDEDLP,eventhdlr,NULL,-1));
   return SCIP_OKAY;
}

int main(int argc,char** argv)
{
   SCIP* scip;SCIP_EVENTHDLR* eventhdlr;SCIP_SEPADATA* data;SCIP_SEPA* sepa;SCIP* copy;
   int i;int renamed=0;SCIP_Bool valid;SCIP_SEPADATA audit;
   if(argc==1){sourceTests();return 0;}
   CHECK(argc==2);
   CALL(SCIPcreate(&scip));CALL(SCIPincludeDefaultPlugins(scip));
   CALL(SCIPincludeEventhdlrBasic(scip,&eventhdlr,"jc04-readback","native row contract",readback,NULL));
   CALL(SCIPsetEventhdlrInit(scip,eventhdlr,eventInit));CALL(SCIPsetEventhdlrExit(scip,eventhdlr,eventExit));
   CALL(SCIPsetBoolParam(scip,"separating/sharedscalar/enabled",TRUE));
   CALL(SCIPsetIntParam(scip,"lp/threads",1));CALL(SCIPsetIntParam(scip,"parallel/maxnthreads",1));
   CALL(SCIPsetLongintParam(scip,"limits/nodes",1));CALL(SCIPsetRealParam(scip,"limits/time",1e20));
   CALL(SCIPreadProb(scip,argv[1],NULL));CALL(SCIPsolve(scip));
   sepa=SCIPfindSepa(scip,"sharedscalar");data=SCIPsepaGetData(sepa);
   CHECK(accepted==1&&applied==1&&data->added&&data->ngraphs==78);
   CHECK(SCIPsepaGetNCutsApplied(sepa)==1&&SCIPsepaGetNCutsAdded(sepa)==1);audit=*data;audit.work=MAXWORK;
   for(i=0;i<data->ngraphs;++i)
   {
      SCIP_VAR* v;SCIP_VAR* t;GRAPH* g=&data->graphs[i];
      if(currentGraph(scip,&audit,g,&v,&t))
      {
         const char* name=SCIPvarGetName(g->square.y);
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
   printf("ACTIVATION accepted=%d applied=%d source_triples=%d renamed=%d points=%d nonviolated=%d weak=%d rows=%d workleft=%d\n",accepted,applied,data->ngraphs,renamed,data->points,nonviolated,weak,data->rows,data->work);
   CALL(SCIPfreeTransform(scip));CHECK(data->graphs==NULL&&data->ngraphs==0&&!data->added);
   CALL(SCIPfree(&scip));CHECK(BMSgetMemoryUsed()==0);puts("PASS ordinary-route activation/readback and copy/reset lifetime");
   return 0;
}
