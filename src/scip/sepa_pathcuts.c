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

/**@file sepa_pathcuts.c
 * @brief bounded root fan cuts on authenticated direct quadratic carriers
 *
 * For nonnegative a,b,g,d,e the fan
 * a^2+b^2+g^2+d^2+e^2-2ab-2bg-2gd-2de+2ag+2bd+2ge >= 0:
 * if e>=a use (b-g+d-e)^2+a^2+2ag+2(e-a)b, otherwise use
 * (a-b+g-d)^2+e^2+2eg+2(a-e)d. Substitute four box literals.
 * No compact-moment, triple-law or PSD premise is used here.
 *
 * Only active direct variable children are admitted; export requires existing LP columns. Positive expression locks
 * license upward square auxiliaries; both locks license product equalities.
 * Global bounds normalize the actual transformed children, not variable names
 * or an assumed original-variable correspondence. Aggregated maps are refused.
 * All pointers are borrowed within one callback; rows capture their variables.
 * No expression, variable, iterator or row is retained between callbacks.
 *
 * Interval expansion encloses the exact dyadic physical polynomial. A directed
 * graph-box coefficient reserve and final nonnegative square coefficients prove
 * validity on the entire square epigraph, without bounding its upward slack.
 * Aliased roles are refused, so physical coalescing is the identity. Row cleanup
 * is deliberately avoided and the constructed row is checked before insertion.
 *
 * This is bounded discovery, not complete pricing or a speed claim. At most 16
 * pending-zero root points, 1024 paths/point, 16 reflections and two fixed scale
 * vectors are proposed. Only the best floating proposal is certified per point;
 * at most one row is offered per solve. Ordinary strengthening is unchanged.
 */
#include "scip/sepa_pathcuts.h"
#include "scip/cons_nonlinear.h"
#include "scip/expr_var.h"
#include "scip/expr_pow.h"
#include "scip/expr_product.h"
#include "scip/intervalarith.h"
#include <math.h>
#include <string.h>

#define MAXVERTICES 128
#define MAXEDGES 512
#define MAXVISITS 20000
#define MAXPATHS 1024
#define MAXPOINTS 16
#define IINF 1e100

typedef struct { SCIP_VAR* var; SCIP_VAR* square; SCIP_Real lb; SCIP_Real ub; } VERTEX;
typedef struct { SCIP_VAR* a; SCIP_VAR* b; SCIP_VAR* var; } EDGE;
typedef struct { SCIP_VAR* vars[11]; SCIP_Real coef[11]; SCIP_Real lhs; } CUT;
struct SCIP_SepaData { SCIP_Bool enabled; SCIP_Bool done; int points; };

/* Every arithmetic operation affecting validity uses the directed library. */
static SCIP_INTERVAL point(SCIP_Real x) { SCIP_INTERVAL r; SCIPintervalSet(&r,x); return r; }
static SCIP_INTERVAL plus(SCIP_INTERVAL a, SCIP_INTERVAL b)
{ SCIP_INTERVAL r; SCIPintervalAdd(IINF,&r,a,b); return r; }
static SCIP_INTERVAL times(SCIP_INTERVAL a, SCIP_INTERVAL b)
{ SCIP_INTERVAL r; SCIPintervalMul(IINF,&r,a,b); return r; }
static SCIP_INTERVAL divide(SCIP_INTERVAL a, SCIP_INTERVAL b)
{ SCIP_INTERVAL r; SCIPintervalDiv(IINF,&r,a,b); return r; }
static SCIP_INTERVAL scale(SCIP_INTERVAL a, SCIP_Real b) { return times(a,point(b)); }
static SCIP_INTERVAL minus(SCIP_INTERVAL a, SCIP_INTERVAL b) { return plus(a,scale(b,-1.0)); }
static SCIP_Bool finiteInterval(SCIP_INTERVAL a)
{ return isfinite(a.inf) && isfinite(a.sup) && a.inf <= a.sup && a.inf > -1e40 && a.sup < 1e40; }

/** Certifies physical expansion of fixed nonnegative integral scales. */
static SCIP_Bool certify(
   VERTEX v[4], SCIP_VAR* products[3], const int s[5], int mask, CUT* cut)
{
   SCIP_INTERVAL a[4], b[4], co[11], bounds[11], constant, rhs;
   SCIP_Real magn = 0.0;
   SCIP_Real factor;
   int r[4] = {s[0],s[1],s[3],s[4]};
   int lin[4] = {2*s[2]*s[0],-2*s[2]*s[1],-2*s[2]*s[3],2*s[2]*s[4]};
   int cross[3] = {-2*s[0]*s[1],2*s[1]*s[3],-2*s[3]*s[4]};
   int i,j,exponent;
   constant = point((SCIP_Real)s[2]*s[2]);
   for( i=0; i<11; ++i ) co[i]=point(0.0);
   for( i=0; i<4; ++i )
   {
      SCIP_INTERVAL width = minus(point(v[i].ub),point(v[i].lb));
      int reflect = (mask>>i)&1;
      if( !finiteInterval(width) || width.inf <= 0.0 ) return FALSE;
      b[i]=divide(point(reflect ? -1.0 : 1.0),width);
      a[i]=minus(point((SCIP_Real)reflect),scale(b[i],v[i].lb));
      constant=plus(constant,plus(scale(times(a[i],a[i]),r[i]*r[i]),scale(a[i],lin[i])));
      co[i]=plus(scale(times(a[i],b[i]),2*r[i]*r[i]),scale(b[i],lin[i]));
      co[i+4]=scale(times(b[i],b[i]),r[i]*r[i]);
      cut->vars[i]=v[i].var; cut->vars[i+4]=v[i].square;
      SCIPintervalSetBounds(&bounds[i],v[i].lb,v[i].ub);
      SCIPintervalSquare(IINF,&bounds[i+4],bounds[i]);
   }
   for( i=0; i<3; ++i )
   {
      constant=plus(constant,scale(times(a[i],a[i+1]),cross[i]));
      co[i]=plus(co[i],scale(times(b[i],a[i+1]),cross[i]));
      co[i+1]=plus(co[i+1],scale(times(a[i],b[i+1]),cross[i]));
      co[i+8]=scale(times(b[i],b[i+1]),cross[i]);
      cut->vars[i+8]=products[i];
      bounds[i+8]=times(bounds[i],bounds[i+1]);
   }
   if( !finiteInterval(constant) ) return FALSE;
   for( i=0; i<11; ++i )
   {
      /* No mixed recession direction, affine substitution or new LP column. */
      if( cut->vars[i]==NULL || SCIPvarGetStatus(cut->vars[i])!=SCIP_VARSTATUS_COLUMN ) return FALSE;
      for( j=0; j<i; ++j ) if( cut->vars[i]==cut->vars[j] ) return FALSE;
      if( !finiteInterval(co[i]) || !finiteInterval(bounds[i]) ) return FALSE;
      magn=MAX(magn,MAX(REALABS(co[i].inf),REALABS(co[i].sup)));
   }
   if( magn==0.0 ) return FALSE;
   (void)frexp(magn,&exponent);
   factor=ldexp(1.0,-exponent); /* a positive exact power of two */
   if( !isfinite(factor) || factor<=0.0 ) return FALSE;
   rhs=scale(constant,-factor);
   for( i=0; i<11; ++i )
   {
      SCIP_INTERVAL delta;
      co[i]=scale(co[i],factor);
      cut->coef[i]=co[i].inf+(co[i].sup-co[i].inf)*0.5;
      if( !isfinite(cut->coef[i]) || REALABS(cut->coef[i])>1.0 ) return FALSE;
      /* Keep small coefficients out of SCIP's numerical zero handling. */
      if( cut->coef[i]!=0.0 && REALABS(cut->coef[i])<1e-8 ) return FALSE;
      if( i>=4 && i<8 && cut->coef[i]<0.0 ) return FALSE;
      delta=minus(point(cut->coef[i]),co[i]);
      rhs=plus(rhs,times(delta,bounds[i]));
   }
   if( !finiteInterval(rhs) ) return FALSE;
   cut->lhs=rhs.inf;
   return TRUE;
}

/** Collect a bounded strict direct-carrier graph. Overflow refuses this point. */
static SCIP_RETCODE collect(
   SCIP* scip, VERTEX* vertices, int* nv, EDGE* edges, int* ne, SCIP_Bool* success)
{
   SCIP_CONSHDLR* ch=SCIPfindConshdlr(scip,"nonlinear");
   SCIP_EXPRITER* it=NULL;
   int c,visits=0;
   SCIP_RETCODE ret;
   *nv=0; *ne=0; *success=FALSE;
   if( ch==NULL || SCIPisStopped(scip) || !SCIPintervalHasRoundingControl() ) return SCIP_OKAY;
   SCIP_CALL( SCIPcreateExpriter(scip,&it) );
   ret=SCIPexpriterInit(it,NULL,SCIP_EXPRITER_DFS,FALSE);
   if( ret!=SCIP_OKAY )
   {
      SCIPfreeExpriter(&it);
      /* The shared iterator-slot cap is a supported discovery refusal. */
      return ret==SCIP_MAXDEPTHLEVEL ? SCIP_OKAY : ret;
   }
   for( c=0; c<SCIPconshdlrGetNConss(ch); ++c )
   {
      SCIP_CONS* cons=SCIPconshdlrGetConss(ch)[c];
      SCIP_EXPR* e;
      if( c>=5000 || SCIPisStopped(scip) ) goto TERMINATE;
      if( !SCIPconsIsActive(cons) || SCIPconsIsLocal(cons) ) continue;
      for( e=SCIPexpriterRestartDFS(it,SCIPgetExprNonlinear(cons)); !SCIPexpriterIsEnd(it); e=SCIPexpriterGetNext(it) )
      {
         SCIP_Bool square;
         SCIP_EXPR** kids;
         SCIP_VAR *a,*b,*q;
         SCIP_Real lb,ub;
         int k;
         if( ++visits>MAXVISITS || SCIPisStopped(scip) ) goto TERMINATE;
         square=SCIPisExprPower(scip,e) && SCIPgetExponentExprPow(e)==2.0;
         if( !square && !(SCIPisExprProduct(scip,e) && SCIPexprGetNChildren(e)==2 && SCIPgetCoefExprProduct(e)==1.0) ) continue;
         kids=SCIPexprGetChildren(e);
         if( !SCIPisExprVar(scip,kids[0]) || (!square && !SCIPisExprVar(scip,kids[1])) ) continue;
         a=SCIPgetVarExprVar(kids[0]); b=square?a:SCIPgetVarExprVar(kids[1]); q=SCIPgetExprAuxVarNonlinear(e);
         if( q==NULL || !SCIPvarIsActive(a) || !SCIPvarIsActive(b) || !SCIPvarIsActive(q)
            || SCIPgetExprNLocksPosNonlinear(e)<=0 ) continue;
         if( square )
         {
            lb=SCIPvarGetLbGlobal(a); ub=SCIPvarGetUbGlobal(a);
            if( !isfinite(lb) || !isfinite(ub) || lb<=-1e8 || ub>=1e8 || ub-lb<1e-8 ) continue;
            for( k=0; k<*nv && vertices[k].var!=a; ++k ) {}
            if( k<*nv ) continue;
            if( *nv==MAXVERTICES ) goto TERMINATE;
            vertices[*nv].var=a; vertices[*nv].square=q; vertices[*nv].lb=lb; vertices[*nv].ub=ub; ++*nv;
         }
         else if( a!=b && SCIPgetExprNLocksNegNonlinear(e)>0 )
         {
            for( k=0; k<*ne; ++k )
               if( (edges[k].a==a && edges[k].b==b) || (edges[k].a==b && edges[k].b==a) ) break;
            if( k<*ne ) continue;
            if( *ne==MAXEDGES ) goto TERMINATE;
            edges[*ne].a=a; edges[*ne].b=b; edges[*ne].var=q; ++*ne;
         }
      }
   }
   *success=TRUE;
TERMINATE:
   SCIPfreeExpriter(&it);
   return SCIP_OKAY;
}

/** Untrusted floating ranking; only certify() and the final live row authorize output. */
static SCIP_Real propose(SCIP* scip, VERTEX v[4], SCIP_VAR* products[3], const int s[5], int mask)
{
   SCIP_Real m[4],q[4],p[3],value=(SCIP_Real)s[2]*s[2];
   int r[4]={s[0],s[1],s[3],s[4]};
   int lin[4]={2*s[2]*s[0],-2*s[2]*s[1],-2*s[2]*s[3],2*s[2]*s[4]};
   int cross[3]={-2*s[0]*s[1],2*s[1]*s[3],-2*s[3]*s[4]};
   int i;
   for( i=0; i<4; ++i )
   {
      SCIP_Real w=v[i].ub-v[i].lb;
      m[i]=(SCIPgetSolVal(scip,NULL,v[i].var)-v[i].lb)/w;
      q[i]=(SCIPgetSolVal(scip,NULL,v[i].square)-2*v[i].lb*SCIPgetSolVal(scip,NULL,v[i].var)+v[i].lb*v[i].lb)/(w*w);
   }
   for( i=0; i<3; ++i )
   {
      SCIP_Real w=(v[i].ub-v[i].lb)*(v[i+1].ub-v[i+1].lb);
      p[i]=(SCIPgetSolVal(scip,NULL,products[i])-v[i].lb*SCIPgetSolVal(scip,NULL,v[i+1].var)
         -v[i+1].lb*SCIPgetSolVal(scip,NULL,v[i].var)+v[i].lb*v[i+1].lb)/w;
      if( (mask>>i)&1 ) p[i]=m[i+1]-p[i];
      if( (mask>>(i+1))&1 ) p[i]=(((mask>>i)&1)?1-m[i]:m[i])-p[i];
   }
   for( i=0; i<4; ++i )
   {
      if( (mask>>i)&1 ) { q[i]=1-2*m[i]+q[i]; m[i]=1-m[i]; }
      value+=r[i]*r[i]*q[i]+lin[i]*m[i];
   }
   for( i=0; i<3; ++i ) value+=cross[i]*p[i];
   return value;
}

static SCIP_RETCODE publish(SCIP* scip, SCIP_SEPA* sepa, CUT* cut, SCIP_RESULT* result)
{
   SCIP_ROW* row=NULL;
   SCIP_Bool infeasible=FALSE;
   SCIP_RETCODE ret;
   int i,n=0;
   if( SCIPisStopped(scip) ) return SCIP_OKAY;
   /* Every variable remains active: SCIP must not substitute an affine map. */
   SCIP_CALL( SCIPcreateEmptyRowSepa(scip,&row,sepa,"pathcuts_fan",cut->lhs,SCIPinfinity(scip),FALSE,FALSE,TRUE) );
   for( i=0; i<11; ++i )
   {
      if( cut->coef[i]==0.0 ) continue;
      ret=SCIPaddVarToRow(scip,row,cut->vars[i],cut->coef[i]);
      if( ret!=SCIP_OKAY ) { SCIP_CALL( SCIPreleaseRow(scip,&row) ); return ret; }
      ++n;
   }
   /* Check the exact stored physical row, including no coefficient loss. */
   if( SCIProwGetNNonz(row)==n && SCIProwGetConstant(row)==0.0 && SCIProwGetLhs(row)==cut->lhs )
   {
      SCIP_Bool same=TRUE;
      SCIP_INTERVAL activity=point(0.0);
      for( i=0; i<SCIProwGetNNonz(row); ++i )
      {
         SCIP_VAR* var=SCIPcolGetVar(SCIProwGetCols(row)[i]);
         SCIP_Real val=SCIProwGetVals(row)[i];
         int j;
         for( j=0; j<11 && cut->vars[j]!=var; ++j ) {}
         if( j==11 || cut->coef[j]!=val ) same=FALSE;
         activity=plus(activity,times(point(val),point(SCIPgetSolVal(scip,NULL,var))));
      }
      if( !SCIPisStopped(scip) && same && finiteInterval(activity) && minus(point(cut->lhs),activity).inf>1e-5 && SCIPisCutEfficacious(scip,NULL,row) )
      {
         ret=SCIPaddRow(scip,row,FALSE,&infeasible);
         if( ret!=SCIP_OKAY ) { SCIP_CALL( SCIPreleaseRow(scip,&row) ); return ret; }
         *result=infeasible?SCIP_CUTOFF:SCIP_SEPARATED;
         SCIPverbMessage(scip,SCIP_VERBLEVEL_HIGH,NULL,"pathcuts: certified root row, round %d, pending before 0, lhs %a\n",SCIPgetNSepaRounds(scip),cut->lhs);
         for( i=0; i<11; ++i ) if( cut->coef[i]!=0.0 )
            SCIPverbMessage(scip,SCIP_VERBLEVEL_HIGH,NULL,"pathcuts: term %s %a\n",SCIPvarGetName(cut->vars[i]),cut->coef[i]);
      }
   }
   SCIP_CALL( SCIPreleaseRow(scip,&row) );
   return SCIP_OKAY;
}

static SCIP_RETCODE separateRoot(SCIP* scip, SCIP_SEPA* sepa, SCIP_RESULT* result)
{
   SCIP_SEPADATA* data=SCIPsepaGetData(sepa);
   VERTEX vertices[MAXVERTICES],v[4],bestv[4];
   EDGE edges[MAXEDGES];
   SCIP_VAR* adj[MAXVERTICES][MAXVERTICES];
   SCIP_VAR *products[3],*bestproducts[3]={NULL,NULL,NULL};
   const int scales[2][5]={{3,3,1,3,3},{7,8,2,2,0}};
   SCIP_Bool success;
   SCIP_Real best=-1e-5;
   int nv,ne,i,j,a,b,c,d,mask,k,bestmask=0,bestk=0,paths=0;
   CUT cut;
   *result=SCIP_DIDNOTRUN;
   if( SCIPisStopped(scip) || data->done || SCIPgetDepth(scip)!=0 || SCIPgetNCuts(scip)!=0 || SCIPgetLPSolstat(scip)!=SCIP_LPSOLSTAT_OPTIMAL ) return SCIP_OKAY;
   if( data->points>=MAXPOINTS ) { data->done=TRUE; return SCIP_OKAY; }
   ++data->points;
   *result=SCIP_DIDNOTFIND;
   SCIP_CALL( collect(scip,vertices,&nv,edges,&ne,&success) );
   if( !success || nv<4 ) return SCIP_OKAY;
   memset(adj,0,sizeof(adj));
   for( k=0; k<ne; ++k )
   {
      for( i=0; i<nv && vertices[i].var!=edges[k].a; ++i ) {}
      for( j=0; j<nv && vertices[j].var!=edges[k].b; ++j ) {}
      if( i<nv && j<nv ) adj[i][j]=adj[j][i]=edges[k].var;
   }
   for( b=0; b<nv; ++b )
   {
      if( SCIPisStopped(scip) ) return SCIP_OKAY;
      for( c=0; c<nv; ++c ) if( adj[b][c]!=NULL )
      for( a=0; a<nv; ++a ) if( a!=c && adj[a][b]!=NULL )
         for( d=0; d<nv; ++d ) if( d!=a && d!=b && adj[c][d]!=NULL )
         {
            if( SCIPisStopped(scip) ) return SCIP_OKAY;
            /* Keep both directions: the asymmetric second scale vector needs them. */
            if( paths++>=MAXPATHS ) goto PRICED;
            v[0]=vertices[a]; v[1]=vertices[b]; v[2]=vertices[c]; v[3]=vertices[d];
            products[0]=adj[a][b]; products[1]=adj[b][c]; products[2]=adj[c][d];
            for( mask=0; mask<16; ++mask ) for( k=0; k<2; ++k )
            {
               SCIP_Real value=propose(scip,v,products,scales[k],mask);
               if( isfinite(value) && value<best )
               {
                  best=value; bestmask=mask; bestk=k;
                  memcpy(bestv,v,sizeof(v)); memcpy(bestproducts,products,sizeof(products));
               }
            }
         }
   }
PRICED:
   if( !SCIPisStopped(scip) && bestproducts[0]!=NULL && certify(bestv,bestproducts,scales[bestk],bestmask,&cut) )
   {
      SCIP_CALL( publish(scip,sepa,&cut,result) );
      if( *result==SCIP_SEPARATED || *result==SCIP_CUTOFF )
      {
         data->done=TRUE;
         SCIPverbMessage(scip,SCIP_VERBLEVEL_HIGH,NULL,"pathcuts: source mask %d scale %d paths %d\n",bestmask,bestk,MIN(paths,MAXPATHS));
         for( i=0; i<4; ++i )
            SCIPverbMessage(scip,SCIP_VERBLEVEL_HIGH,NULL,"pathcuts: vertex %s %s %a %a %a %a %a\n",
               SCIPvarGetName(bestv[i].var),SCIPvarGetName(bestv[i].square),bestv[i].lb,bestv[i].ub,
               SCIPgetSolVal(scip,NULL,bestv[i].var),SCIPgetSolVal(scip,NULL,bestv[i].square),
               SCIPgetBestSol(scip)!=NULL?SCIPgetSolVal(scip,SCIPgetBestSol(scip),bestv[i].var):SCIP_INVALID);
         for( i=0; i<3; ++i )
            SCIPverbMessage(scip,SCIP_VERBLEVEL_HIGH,NULL,"pathcuts: product %s %a\n",SCIPvarGetName(bestproducts[i]),SCIPgetSolVal(scip,NULL,bestproducts[i]));
      }
   }
   return SCIP_OKAY;
}
static SCIP_DECL_SEPAEXECLP(sepaExeclpPathcuts)
{
   *result=SCIP_DIDNOTRUN;
   if( !SCIPsepaGetData(sepa)->enabled ) return SCIP_OKAY;
   return separateRoot(scip,sepa,result);
}
static SCIP_DECL_SEPAINITSOL(sepaInitsolPathcuts)
{
   SCIP_SEPADATA* data=SCIPsepaGetData(sepa);
   if( data->enabled ) { data->done=FALSE; data->points=0; }
   return SCIP_OKAY;
}
static SCIP_DECL_SEPAFREE(sepaFreePathcuts)
{
   SCIP_SEPADATA* data=SCIPsepaGetData(sepa);
   if( data!=NULL ) SCIPfreeBlockMemory(scip,&data);
   SCIPsepaSetData(sepa,NULL);
   return SCIP_OKAY;
}
static SCIP_DECL_SEPACOPY(sepaCopyPathcuts)
{
   SCIP_CALL( SCIPincludeSepaPathcuts(scip) );
   return SCIP_OKAY;
}
SCIP_RETCODE SCIPincludeSepaPathcuts(SCIP* scip)
{
   SCIP_SEPA* sepa=NULL;
   SCIP_SEPADATA* data=NULL;
   /* Register the owner and its NULL-safe destructor before allocating data.
    * A duplicate inclusion or failing basic registration cannot leak our data. */
   SCIP_CALL( SCIPincludeSepaBasic(scip,&sepa,"pathcuts","bounded certified root fan path cuts",-1000000,0,1.0,FALSE,TRUE,sepaExeclpPathcuts,NULL,NULL) );
   SCIP_CALL( SCIPsetSepaFree(scip,sepa,sepaFreePathcuts) );
   SCIP_CALL( SCIPallocBlockMemory(scip,&data) );
   data->enabled=FALSE; data->done=FALSE; data->points=0;
   SCIPsepaSetData(sepa,data);
   SCIP_CALL( SCIPsetSepaCopy(scip,sepa,sepaCopyPathcuts) );
   SCIP_CALL( SCIPsetSepaInitsol(scip,sepa,sepaInitsolPathcuts) );
   SCIP_CALL( SCIPaddBoolParam(scip,"separating/pathcuts/enabled","enable bounded certified root fan path cuts",
      &data->enabled,FALSE,FALSE,NULL,NULL) );
   return SCIP_OKAY;
}
