/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Licensed under Apache-2.0. */
#include "scip/rectangle_layouts.hpp"
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include <stdexcept>
using namespace rectanglelayouts;
static void check(bool yes){if(!yes)throw std::runtime_error("rectangle layout certificate regression");}
int main()
{
   Problem p;p.n=2;p.lo={0,0};p.hi={38,38};p.c={1,1};p.e={20,20};
   std::vector<Row> rows{{0,1,5}};Budget b(5);auto a=solve(p,rows,nullptr,b,128);
   auto optimum=polish(p,rows,a.x,b);check(optimum.valid&&optimum.optimum==125&&a.lower<=125);
   check(!feasible(p,rows,{Q(0),Q(5)-Q(1)/10000000}));
   check(empty(p,{{0,1,40}},b));check(!empty(p,{{0,1,38}},b));
   Problem q;q.n=1;q.lo={0};q.hi={1};q.c={3};q.e={-2};
   auto aq=solve(q,{},nullptr,b);auto exact=polish(q,{},aq.x,b);check(exact.valid&&exact.optimum==-Q(1)/3);
   auto x=rounded(q,{},exact);Q v=value(q,{Q(x[0])});
   check(v>exact.optimum&&precisionGap(exact.optimum,v,1e-9));
   check(!precisionGap(0,Q(1)/10000000000,1e-12));
   check(!precisionGap(0,Q(2)/1000000000,1e-6));
   check(!precisionGap(1,0,1e-9));
   /* A native accepted near-boundary point is still not exactly feasible. */
   SCIP*s=nullptr;check(SCIPcreate(&s)==SCIP_OKAY);check(SCIPincludeDefaultPlugins(s)==SCIP_OKAY);
   check(SCIPcreateProbBasic(s,"boundary")==SCIP_OKAY);
   SCIP_VAR*z=nullptr;check(SCIPcreateVarBasic(s,&z,"z",0,10,0,SCIP_VARTYPE_CONTINUOUS)==SCIP_OKAY);
   check(SCIPaddVar(s,z)==SCIP_OKAY);SCIP_CONS*c=nullptr;double coef=1;
   check(SCIPcreateConsBasicLinear(s,&c,"row",1,&z,&coef,5,SCIPinfinity(s))==SCIP_OKAY);
   check(SCIPaddCons(s,c)==SCIP_OKAY);SCIP_SOL*sol=nullptr;
   check(SCIPcreateOrigSol(s,&sol,nullptr)==SCIP_OKAY);check(SCIPsetSolVal(s,sol,z,5-1e-7)==SCIP_OKAY);
   SCIP_Bool accepted=FALSE;check(SCIPcheckSolOrig(s,sol,&accepted,FALSE,TRUE)==SCIP_OKAY);check(accepted);
   check(Q(5-1e-7)<5);SCIPfreeSol(s,&sol);SCIPreleaseCons(s,&c);SCIPreleaseVar(s,&z);SCIPfree(&s);
   return 0;
}
