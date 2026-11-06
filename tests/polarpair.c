/* Standalone correctness checks linked to SCIP; no Criterion dependency. */
#include <assert.h>
#include "scip/scipdefplugins.h"
#include "../src/scip/sepa_polarpair.c"
static int checked=0;
static SCIP_DECL_SEPAEXECLP(testRows)
{
   SCIP_VAR* v[3];double c[3];SCIP_RESULT r=SCIP_DIDNOTFIND;
   (void)allowlocal;(void)depth;(void)result;
   v[0]=SCIPfindVar(scip,"t_p");v[1]=SCIPfindVar(scip,"t_u");v[2]=SCIPfindVar(scip,"t_v");
   assert(v[0] && v[1] && v[2]);
   c[0]=ldexp(1.,-20);c[1]=-ldexp(1.,-40);c[2]=-2+ldexp(1.,-40);
   SCIP_CALL(addrow(scip,SCIPfindSepa(scip,"polarpair"),v,c,3,0,&r));
   assert(r==SCIP_DIDNOTFIND);++checked;
   return SCIP_OKAY;
}
int main(void)
{
   SCIP* s=NULL;SCIP_VAR *p,*u,*v,*b,*c;SCIP_CONS* cons;SCIP_SEPA* test=NULL;
   double x[3]={1e300,-1e300,1e-300},a[3];int64_t sum=0;int i;
   direction(x,3,a);for(i=0;i<3;++i){int64_t k=(int64_t)(a[i]*PP_GRID);sum+=k*k;}
   assert(sum<=(int64_t)PP_GRID*PP_GRID);++checked;
   {
      double proposal[3]={2,3,-1},d[3];int ix,jx,k;
      direction(proposal,3,d);
      for(ix=-1;ix<=1;++ix)for(jx=-1;jx<=1;++jx)for(k=-1;k<=1;++k)
      {
         double xi=3.0*ix,xj=2.0*jx,phi=.7*k;
         double pp=xi*xj*cos(phi),qq=xi*xj*sin(phi),ui=xi*xi,uj=xj*xj;
         double activity=2*d[0]*pp+2*d[1]*qq+(d[2]-1)*ui-(d[2]+1)*uj;
         assert(activity<=1e-10);++checked;
      }
      for(ix=-1;ix<=1;ix+=2)for(k=-1;k<=1;++k)
      {
         double xx=2.0*ix,phi=.8*k,point[2]={3,4},dir[2];
         direction(point,2,dir);
         assert(dir[0]*xx*cos(phi)+dir[1]*xx*sin(phi)-ix*xx<=1e-10);++checked;
      }
   }

   SCIP_CALL(SCIPcreate(&s));SCIP_CALL(SCIPincludeDefaultPlugins(s));if(!SCIPfindSepa(s,"polarpair"))SCIP_CALL(SCIPincludeSepaPolarpair(s));
   SCIP_CALL(SCIPincludeSepaBasic(s,&test,"testpolar","row regression",100000,1,1,FALSE,FALSE,testRows,NULL,NULL));
   /* A bound-feasible point can violate the exact sign cone by > feastol. */
   SCIP_CALL(SCIPcreateProbBasic(s,"tolerance"));
   SCIP_CALL(SCIPcreateVarBasic(s,&p,"radius",0,1,0,SCIP_VARTYPE_CONTINUOUS));SCIP_CALL(SCIPaddVar(s,p));
   {
      SCIP_SOL* sol=NULL;SCIP_Bool feasible=FALSE;double sign,rhs;
      double r=-.75*SCIPfeastol(s);
      SCIP_CALL(SCIPcreateOrigSol(s,&sol,NULL));SCIP_CALL(SCIPsetSolVal(s,sol,p,r));
      SCIP_CALL(SCIPcheckSolOrig(s,sol,&feasible,FALSE,TRUE));assert(feasible);
      SCIP_CALL(radiusmargin(s,p,&sign,&rhs));assert(sign==1);
      assert(-2*r>SCIPfeastol(s));assert(-2*r<=rhs);++checked;
      SCIP_CALL(SCIPfreeSol(s,&sol));
   }
   SCIP_CALL(SCIPreleaseVar(s,&p));SCIP_CALL(SCIPfreeProb(s));
   SCIP_CALL(SCIPcreateProbBasic(s,"rowtest"));
   SCIP_CALL(SCIPcreateVarBasic(s,&p,"p",0,10,-1,SCIP_VARTYPE_CONTINUOUS));SCIP_CALL(SCIPaddVar(s,p));
   SCIP_CALL(SCIPcreateVarBasic(s,&u,"u",0,SCIPinfinity(s),0,SCIP_VARTYPE_CONTINUOUS));SCIP_CALL(SCIPaddVar(s,u));
   SCIP_CALL(SCIPcreateVarBasic(s,&v,"v",0,SCIPinfinity(s),0,SCIP_VARTYPE_CONTINUOUS));SCIP_CALL(SCIPaddVar(s,v));
   {SCIP_VAR* vs[3]={p,u,v};double co[3]={1,1,1};SCIP_CALL(SCIPcreateConsBasicLinear(s,&cons,"keep",3,vs,co,1,SCIPinfinity(s)));SCIP_CALL(SCIPaddCons(s,cons));SCIP_CALL(SCIPreleaseCons(s,&cons));}
   SCIP_CALL(SCIPcreateVarBasic(s,&b,"b",0,1,-100,SCIP_VARTYPE_BINARY));SCIP_CALL(SCIPaddVar(s,b));
   SCIP_CALL(SCIPcreateVarBasic(s,&c,"c",0,1,-100,SCIP_VARTYPE_BINARY));SCIP_CALL(SCIPaddVar(s,c));
   {SCIP_VAR* vs[2]={b,c};double co[2]={1,1};SCIP_CALL(SCIPcreateConsBasicLinear(s,&cons,"fractional",2,vs,co,-SCIPinfinity(s),1.5));SCIP_CALL(SCIPaddCons(s,cons));SCIP_CALL(SCIPreleaseCons(s,&cons));}
   SCIP_CALL(SCIPreleaseVar(s,&b));SCIP_CALL(SCIPreleaseVar(s,&c));
   SCIP_CALL(SCIPsetIntParam(s,"presolving/maxrounds",0));SCIP_CALL(SCIPsetIntParam(s,"lp/solvefreq",1));SCIP_CALL(SCIPsetLongintParam(s,"limits/nodes",1));
   SCIP_CALL(SCIPsolve(s));SCIP_CALL(SCIPreleaseVar(s,&p));SCIP_CALL(SCIPreleaseVar(s,&u));SCIP_CALL(SCIPreleaseVar(s,&v));SCIP_CALL(SCIPfree(&s));
   printf("checked=%d\n",checked);assert(checked>=36);return 0;
}
