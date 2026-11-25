/* Stored-row regression for shared service. SPDX-License-Identifier: Apache-2.0 */
#include "scip/sepa_sharedservice.cpp"
#include "scip/scipdefplugins.h"
#include <cstdlib>

namespace {
SCIP_VAR* original[7];
bool checked=false;
void require(bool condition, const char* message) {
   if(!condition) { SCIPerrorMessage("sharedservice row test: %s\n",message);std::abort(); }
}
static SCIP_DECL_SEPAEXECLP(checkStoredRows) {
   *result=SCIP_DIDNOTRUN;
   if(checked) return SCIP_OKAY;
   SCIP_VAR *p,*u,*v,*service;
   SCIP_CALL( SCIPgetTransformedVar(scip,original[0],&p) );
   SCIP_CALL( SCIPgetTransformedVar(scip,original[1],&u) );
   SCIP_CALL( SCIPgetTransformedVar(scip,original[2],&v) );
   SCIP_CALL( SCIPgetTransformedVar(scip,original[3],&service) );
   SCIP_VAR *selector0,*selector1;
   SCIP_CALL( SCIPgetTransformedVar(scip,original[4],&selector0) );
   SCIP_CALL( SCIPgetTransformedVar(scip,original[5],&selector1) );
   Group group{{service,p,selector0,Q(1)/3,Q(7)},
               {service,u,selector1,Q(2)/7,Q(3)}};
   // coefficient construction uses active transformed columns in production;
   // this check exercises exact arithmetic independently of those mappings.
   std::vector<double> anchors{1.25,128.0};
   auto mixed=coefficients(group,anchors);
   for(size_t i=0;i<group.size();++i) {
      Q k(anchors[i]);const auto& m=group[i];
      require(Q(mixed.at(m.t))<=m.c/m.alpha*k*k/2,"load rounding strengthened support");
      require(Q(mixed.at(m.y))<=-m.c*(k-1)*(k-1)/2,"indicator rounding strengthened support");
   }
   SCIP_ROW* mixedrow=nullptr;
   SCIP_CALL( SCIPcreateEmptyRowSepa(scip,&mixedrow,sepa,"independent-anchors",-SCIPinfinity(scip),0,FALSE,FALSE,FALSE) );
   for(const auto& x:mixed) {SCIP_CALL( SCIPaddVarToRow(scip,mixedrow,x.first,x.second) );}
   require(storedRowIsValid(scip,mixedrow,mixed,service),"mixed rational support changed during conversion");
   SCIP_CALL( SCIPreleaseRow(scip,&mixedrow) );
   double nearinteger=1.0-SCIPfeastol(scip);
   require(SCIPisFeasIntegral(scip,nearinteger),"integrality boundary was not exercised");
   require(Q(1)-Q(nearinteger)>Q(SCIPfeastol(scip)),"integrality rounding was not exercised");
   require(Q(1)-Q(nearinteger)<=acceptanceTolerance(scip),"integrality envelope missed an accepted value");
   const double tiny=std::ldexp(1.0,-40);
   Row proposed{{p,std::ldexp(1.0,-19)},{u,-tiny},{v,-(2.0-tiny)},{service,-1.0}};
   // This is a certified rotated-cone support. Its direction has squared norm <1.
   Q a(std::ldexp(1.0,-20)), c(1.0-tiny);
   require(a*a+c*c<=1,"support direction is not certified");
   std::map<SCIP_VAR*,Q> point{{p,Q(1LL<<21)},{u,Q(1LL<<42)},{v,Q(1)},{service,Q(0)}};
   require(point[p]*point[p]==point[u]*point[v],"graph point is not exact");
   Q proposedActivity=0;for(const auto& x:proposed) proposedActivity+=Q(x.second)*point[x.first];
   require(proposedActivity<=0,"proposed support excludes the graph point");
   SCIP_ROW* row=nullptr;
   SCIP_CALL( SCIPcreateEmptyRowSepa(scip,&row,sepa,"dropped-unbounded-term",-SCIPinfinity(scip),0.0,FALSE,FALSE,FALSE) );
   for(const auto& x:proposed) { SCIP_CALL( SCIPaddVarToRow(scip,row,x.first,x.second) ); }
   Q storedActivity=0;
   for(int j=0;j<SCIProwGetNNonz(row);++j)
      storedActivity+=Q(SCIProwGetVals(row)[j])*point[SCIPcolGetVar(SCIProwGetCols(row)[j])];
   require(storedActivity>=2,"native conversion did not exercise coefficient loss");
   require(!storedRowIsValid(scip,row,proposed,service),"unsafe converted row was accepted");
   SCIP_CALL( SCIPreleaseRow(scip,&row) ); // refused before insertion

   // A second valid cone support survives conversion and is checked in sepastore.
   Row safe{{p,0.5},{u,-1.0},{v,-2.0},{service,-1.0}};
   SCIP_CALL( SCIPcreateEmptyRowSepa(scip,&row,sepa,"certified-stored-row",-SCIPinfinity(scip),0.0,FALSE,FALSE,FALSE) );
   for(const auto& x:safe) { SCIP_CALL( SCIPaddVarToRow(scip,row,x.first,x.second) ); }
   require(storedRowIsValid(scip,row,safe,service),"safe converted row was refused");
   SCIP_Bool infeasible=FALSE;
   SCIProwLock(row);
   SCIP_RETCODE rc=SCIPaddRow(scip,row,TRUE,&infeasible);
   SCIProwUnlock(row);SCIP_CALL( rc );
   bool found=false;
   for(int j=0;j<SCIPgetNCuts(scip);++j) if(SCIPgetCuts(scip)[j]==row) {
      found=true;require(storedRowIsValid(scip,SCIPgetCuts(scip)[j],safe,service),"stored cut lost its certificate");
   }
   require(found && !infeasible,"safe cut was not stored");
   SCIP_CALL( SCIPreleaseRow(scip,&row) );
   checked=true;*result=SCIP_SEPARATED;return SCIP_OKAY;
}
}

int main() {
   SCIP* scip=nullptr;SCIP_CALL( SCIPcreate(&scip) );SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip,"stored-row-certificate") );
   // Weak implied-integrality metadata does not activate native integrality
   // checks. The selector predicate is used again after column mapping.
   SCIP_VAR* implied=nullptr;SCIP_Bool infeasible=FALSE;
   SCIP_CALL( SCIPcreateVarBasic(scip,&implied,"implied-selector",0,1,0,SCIP_VARTYPE_CONTINUOUS) );
   SCIP_CALL( SCIPaddVar(scip,implied) );
   SCIP_CALL( SCIPchgVarImplType(scip,implied,SCIP_IMPLINTTYPE_WEAK,&infeasible) );
   require(!infeasible && SCIPvarIsBinary(implied),"implied selector fixture did not exercise the native trap");
   require(!binary(implied),"continuous implied selector passed the typed guard");
   SCIP_CALL( SCIPreleaseVar(scip,&implied) );
   const char* names[]={"p","u","v","service","a","b","c"};
   for(int j=0;j<7;++j) {
      SCIP_CALL( SCIPcreateVarBasic(scip,&original[j],names[j],0.0,j<4?SCIPinfinity(scip):1.0,j<4?0.0:1.0,j<4?SCIP_VARTYPE_CONTINUOUS:SCIP_VARTYPE_BINARY) );
      SCIP_CALL( SCIPaddVar(scip,original[j]) );
   }
   for(int j=0;j<3;++j) {
      SCIP_VAR* vars[]={original[4+j],original[4+(j+1)%3]};SCIP_Real vals[]={1.0,1.0};SCIP_CONS* cons=nullptr;
      SCIP_CALL( SCIPcreateConsBasicLinear(scip,&cons,"cover",2,vars,vals,1.0,SCIPinfinity(scip)) );
      SCIP_CALL( SCIPaddCons(scip,cons) );SCIP_CALL( SCIPreleaseCons(scip,&cons) );
   }
   SCIP_VAR* servicevars[]={original[0],original[3]};SCIP_Real servicecoefs[]={1.0,1.0};SCIP_CONS* servicecons=nullptr;
   SCIP_CALL( SCIPcreateConsBasicLinear(scip,&servicecons,"service-link",2,servicevars,servicecoefs,1.0,SCIPinfinity(scip)) );
   SCIP_CALL( SCIPaddCons(scip,servicecons) );SCIP_CALL( SCIPreleaseCons(scip,&servicecons) );
   SCIP_EXPR* expr=nullptr;SCIP_CONS* cone=nullptr;
   SCIP_CALL( SCIPparseExpr(scip,&expr,"<p>^2-<u>*<v>",nullptr,nullptr,nullptr) );
   SCIP_CALL( SCIPcreateConsBasicNonlinear(scip,&cone,"cone",expr,-SCIPinfinity(scip),0.0) );
   SCIP_CALL( SCIPaddCons(scip,cone) );SCIP_CALL( SCIPreleaseCons(scip,&cone) );SCIP_CALL( SCIPreleaseExpr(scip,&expr) );
   SCIP_SEPA* sepa=nullptr;
   SCIP_CALL( SCIPincludeSepaBasic(scip,&sepa,"storedrowtest","stored-row certificate test",1000000,0,1.0,FALSE,FALSE,checkStoredRows,nullptr,nullptr) );
   SCIP_CALL( SCIPsetIntParam(scip,"presolving/maxrounds",0) );
   SCIP_CALL( SCIPsetIntParam(scip,"display/verblevel",0) );
   SCIP_CALL( SCIPsetLongintParam(scip,"limits/nodes",1) );
   SCIP_CALL( SCIPsetHeuristics(scip,SCIP_PARAMSETTING_OFF,TRUE) );
   SCIP_CALL( SCIPsolve(scip) );require(checked,"stored-row test never ran");
   for(auto& var:original) { SCIP_CALL( SCIPreleaseVar(scip,&var) ); }
   SCIP_CALL( SCIPfree(&scip) );return 0;
}
