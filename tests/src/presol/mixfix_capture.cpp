/* Native premise admission: c++14, SCIP headers and libscip; no Criterion needed. */
#include "scip/presol_mixfix.cpp"
#include "scip/scipdefplugins.h"
#include "scip/pub_presol.h"
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <cassert>
#include <iostream>

int main() {
   int checks = 0;
   for (int mode = 0; mode < 4; ++mode) {
      SCIP *scip = nullptr;
      SCIP_CALL_ABORT(SCIPcreate(&scip));
      SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(scip));
      SCIPsetMessagehdlrQuiet(scip, TRUE);
      SCIP_CALL_ABORT(SCIPcreateProbBasic(scip, "premise-flags"));
      SCIP_VAR *variable = nullptr;
      SCIP_CALL_ABORT(SCIPcreateVarBasic(scip, &variable, "z", 0, 1, 0, SCIP_VARTYPE_BINARY));
      SCIP_CALL_ABORT(SCIPaddVar(scip, variable));
      SCIP_CONS *constraint = nullptr;
      SCIP_Real coefficient = 1;
      SCIP_CALL_ABORT(SCIPcreateConsLinear(scip, &constraint, "premise", 1, &variable,
                                         &coefficient, -SCIPinfinity(scip), 1,
                                         TRUE, TRUE, TRUE, mode != 1, TRUE,
                                         mode == 2, mode == 3, FALSE, FALSE, FALSE));
      SCIP_CALL_ABORT(SCIPaddCons(scip, constraint));
      // Insertion globalizes an original row; set the local flag explicitly
      // through the public API to exercise capture's scope refusal.
      if (mode == 2)
         SCIP_CALL_ABORT(SCIPsetConsLocal(scip, constraint, TRUE));
      assert(SCIPconsIsChecked(constraint) == (mode != 1));
      assert(SCIPconsIsLocal(constraint) == (mode == 2));
      assert(SCIPconsIsModifiable(constraint) == (mode == 3));
      bool refused = false;
      try {
         mixfix::Budget budget;
         Capture capture(scip, budget);
         auto problem = capture.run();
         assert(problem.rows.size() == 1);
      } catch (const mixfix::Refusal &) {
         refused = true;
      }
      assert(refused == (mode != 0));
      ++checks;
      SCIP_CALL_ABORT(SCIPreleaseCons(scip, &constraint));
      SCIP_CALL_ABORT(SCIPreleaseVar(scip, &variable));
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
   std::cout << checks << " native original-row admission checks passed\n";
}

static void nativeContracts() {
   SCIP *s=nullptr;SCIP_CALL_ABORT(SCIPcreate(&s));SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(s));SCIPsetMessagehdlrQuiet(s,TRUE);
   // Other default plugins may grow; mixfix must never enter or reorder this array.
   SCIP_CALL_ABORT(SCIPsetIntParam(s,"presolving/milp/priority",-2000));
   assert(SCIPfindPresol(s,"mixfix")==nullptr);
   SCIP_Bool enabled=FALSE;
   SCIP_CALL_ABORT(SCIPgetBoolParam(s,"presolving/mixfix/enabled",&enabled));
   assert(enabled);
   const int npresols=SCIPgetNPresols(s);
   std::vector<SCIP_PRESOL*> presols(SCIPgetPresols(s),SCIPgetPresols(s)+npresols);
   SCIP_CALL_ABORT(SCIPsetBoolParam(s,"presolving/mixfix/enabled",TRUE));
   SCIP_CALL_ABORT(SCIPsetBoolParam(s,"presolving/mixfix/enabled",FALSE));
   assert(SCIPgetNPresols(s)==npresols);
   for(int j=0;j<npresols;++j)assert(SCIPgetPresols(s)[j]==presols[j]);
   SCIP_CALL_ABORT(SCIPcreateProbBasic(s,"native-contracts"));
   SCIP_VAR *x=nullptr,*z=nullptr;
   SCIP_CALL_ABORT(SCIPcreateVarBasic(s,&x,"x",0,2,0,SCIP_VARTYPE_CONTINUOUS));SCIP_CALL_ABORT(SCIPaddVar(s,x));
   SCIP_CALL_ABORT(SCIPcreateVarBasic(s,&z,"z",0,1,0,SCIP_VARTYPE_BINARY));SCIP_CALL_ABORT(SCIPaddVar(s,z));
   SCIP_CONS *cons=nullptr;double coefficient=.3;
   SCIP_CALL_ABORT(SCIPcreateConsBasicLinear(s,&cons,"decimal",1,&x,&coefficient,-SCIPinfinity(s),SCIPinfinity(s)));
   SCIP_CALL_ABORT(SCIPaddCons(s,cons));
   Budget b;auto p=Capture(s,b).run();
   Q tau=Q(SCIPfeastol(s))+Q(1)/1000000000000LL;
   assert(p.delta==tau/(1-tau)+Q(1)/1000000000000LL);
   int index=0;while(SCIPgetOrigVars(s)[index]!=x)++index;
   assert(p.boxupper[index]>=Q(20000015)/10000000);assert(p.boxlower[index]<0);
   assert(!p.rows[0].haslower&&!p.rows[0].hasupper);
   Q magnitude=maxq(absq(p.boxlower[index]),absq(p.boxupper[index]));
   Q count=96, rounding=count/(Q(I(1)<<53)-count)*maxq(1,absq(Q(.3))*magnitude)+Q(1)/1000000000000LL;
   Q reconstruction=absq(Q(.3)-Q(3)/10)*magnitude;
   assert(decimal(.3)==Q(3)/10&&reconstruction>0);
   assert(decimal(1e-7)==Q(1)/10000000);
   Q large=1;for(int j=0;j<100;++j)large*=10;
   assert(decimal(-1e100)==-large);
   assert(p.rows[0].error==(tau+rounding)/(1-tau)+reconstruction+Q(SCIPepsilon(s)));
   SCIP_CALL_ABORT(SCIPreleaseCons(s,&cons));
   // Repeat columns after creation: the original checker sums stored entries.
   SCIP_VAR *duplicates[]={x,x};double repeated[]={1,.3};
   SCIP_CALL_ABORT(SCIPcreateConsBasicLinear(s,&cons,"duplicate",2,duplicates,repeated,0,0));
   SCIP_CALL_ABORT(SCIPaddCons(s,cons));
   assert(SCIPgetNVarsLinear(s,cons)==2);
   bool refused=false;try{Budget work;Capture(s,work).run();}catch(const Refusal&){refused=true;}assert(refused);
   SCIP_CALL_ABORT(SCIPdelCons(s,cons));SCIP_CALL_ABORT(SCIPreleaseCons(s,&cons));
   SCIP_CALL_ABORT(SCIPtransformProb(s));
   SCIP_VAR *target=nullptr;double value=0;
   assert(!installCap(s,x,Q(1)/10000000000LL,target,value));
   assert(!installCap(s,x,Q(1)/10000000,target,value));
   assert(installCap(s,x,Q(1)/10000,target,value)&&Q(value)>=Q(1)/10000);
   assert(!installCap(s,z,Q(1)/2,target,value));
   // A rational immediately above a binary64 grid point must publish upward.
   Q cap=Q(.01)+Q(1)/(I(1)<<100);
   assert(installCap(s,x,cap,target,value)&&Q(value)>=cap);
   SCIP_CALL_ABORT(SCIPchgVarLbGlobal(s,SCIPvarGetTransVar(x),.25));
   assert(!installCap(s,x,Q(1)/5,target,value));
   assert(!installCap(s,x,Q(1)/4-Q(1)/10000000,target,value));
   SCIP_CALL_ABORT(SCIPsetRealParam(s,"numerics/epsilon",1e-4));
   assert(SCIPepsilon(s)>SCIPfeastol(s));
   assert(!installCap(s,x,Q(5001)/20000,target,value));
   SCIP_CALL_ABORT(SCIPreleaseVar(s,&x));SCIP_CALL_ABORT(SCIPreleaseVar(s,&z));SCIP_CALL_ABORT(SCIPfree(&s));
}
struct RunNativeContracts {RunNativeContracts(){nativeContracts();}} runNativeContracts;

static std::string integrationMessages;

static SCIP_DECL_MESSAGEINFO(captureIntegrationInfo)
{
   integrationMessages += msg;
}

static void captureIntegrationMessages(SCIP* scip)
{
   SCIP_MESSAGEHDLR* handler = nullptr;
   SCIP_CALL_ABORT(SCIPmessagehdlrCreate(&handler, FALSE, nullptr, FALSE,
      nullptr, nullptr, captureIntegrationInfo, nullptr, nullptr));
   SCIP_CALL_ABORT(SCIPsetMessagehdlr(scip, handler));
   SCIP_CALL_ABORT(SCIPmessagehdlrRelease(&handler));
   integrationMessages.clear();
}

static void scaledSuprema() {
   for (int mode=0;mode<6;++mode) {
      double massscale=mode==0?.001:mode==1?1000:1;
      double gatescale=mode==2?.0001:mode==3?10000:1;
      double specscale=mode==4?.0001:mode==5?10000:1;
      SCIP *s=nullptr;SCIP_CALL_ABORT(SCIPcreate(&s));SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(s));SCIPsetMessagehdlrQuiet(s,TRUE);
      SCIP_CALL_ABORT(SCIPcreateProbBasic(s,"scaled-tolerance-supremum"));
      SCIP_VAR *f,*stock,*x,*z;
      SCIP_CALL_ABORT(SCIPcreateVarBasic(s,&f,"f",0,1,0,SCIP_VARTYPE_CONTINUOUS));
      SCIP_CALL_ABORT(SCIPcreateVarBasic(s,&stock,"stock",0,1,0,SCIP_VARTYPE_CONTINUOUS));
      SCIP_CALL_ABORT(SCIPcreateVarBasic(s,&x,"quality",0,1,0,SCIP_VARTYPE_CONTINUOUS));
      SCIP_CALL_ABORT(SCIPcreateVarBasic(s,&z,"z",0,1,0,SCIP_VARTYPE_BINARY));
      for(auto v:{f,stock,x,z})SCIP_CALL_ABORT(SCIPaddVar(s,v));
      SCIP_CONS *cons=nullptr;
      SCIP_VAR *vs[]={stock,f};double coefficients[]={1,-1};
      SCIP_CALL_ABORT(SCIPcreateConsBasicLinear(s,&cons,"volume",2,vs,coefficients,0,0));SCIP_CALL_ABORT(SCIPaddCons(s,cons));SCIP_CALL_ABORT(SCIPreleaseCons(s,&cons));
      SCIP_VAR *q1[]={stock},*q2[]={x};double qa[]={massscale},la[]={-.3*massscale};
      SCIP_CALL_ABORT(SCIPcreateConsBasicQuadraticNonlinear(s,&cons,"mass",1,&f,la,1,q1,q2,qa,0,0));SCIP_CALL_ABORT(SCIPaddCons(s,cons));SCIP_CALL_ABORT(SCIPreleaseCons(s,&cons));
      vs[0]=stock;vs[1]=z;coefficients[0]=gatescale;coefficients[1]=-gatescale;
      SCIP_CALL_ABORT(SCIPcreateConsBasicLinear(s,&cons,"gate",2,vs,coefficients,-SCIPinfinity(s),0));SCIP_CALL_ABORT(SCIPaddCons(s,cons));SCIP_CALL_ABORT(SCIPreleaseCons(s,&cons));
      vs[0]=x;coefficients[0]=specscale;coefficients[1]=.8*specscale;
      SCIP_CALL_ABORT(SCIPcreateConsBasicLinear(s,&cons,"spec",2,vs,coefficients,-SCIPinfinity(s),specscale));SCIP_CALL_ABORT(SCIPaddCons(s,cons));SCIP_CALL_ABORT(SCIPreleaseCons(s,&cons));
      Budget work;auto problem=Capture(s,work).run();auto proof=Certifier(problem,work).run();
      int column=0;while(SCIPgetOrigVars(s)[column]!=stock)++column;
      assert(proof.caps.count(column));
      // Exact supremum of the model with absolute tau row bands (scaled
      // original rows), |z-b|<=tau and expanded variable endpoints. In b=1,
      // x is largest at z=1-tau; eliminating f gives this linear quotient.
      // In b=0, the gate is tight at z=tau and x=.3 is feasible.
      Q tau=Q(SCIPfeastol(s));
      Q q=-Q(la[0])/Q(qa[0]), binarycoef=Q(coefficients[1])/Q(specscale);
      Q mass=tau/absq(Q(massscale));
      Q spec=tau*maxq(1,absq(Q(specscale)))/absq(Q(specscale));
      Q on=(mass+q*tau)/(q-(1-binarycoef+spec+binarycoef*tau));
      Q off=tau+tau/absq(Q(gatescale));
      Q supremum=maxq(on,off);
      assert(proof.caps.at(column)>=supremum);
      // Positive near-tolerance flow, zero stock limit, and no zero fixing.
      assert(proof.caps.at(column)>0);
      // Exercise the actual event initialization through ordinary presolving.
      // Zero rounds leaves the stored bounds visible, without other tightening.
      captureIntegrationMessages(s);
      SCIP_CALL_ABORT(SCIPsetIntParam(s, "presolving/maxrounds", 0));
      // The switch turns the feature off completely.
      SCIP_CALL_ABORT(SCIPsetBoolParam(s, "presolving/mixfix/enabled", FALSE));
      SCIP_CALL_ABORT(SCIPpresolve(s));
      assert(SCIPvarGetUbGlobal(SCIPvarGetTransVar(stock)) == 1.0);
      assert(integrationMessages.find("[feature] name=mixfix ") == std::string::npos);
      SCIP_VAR* target = nullptr;
      double expected = 0.0;
      assert(installCap(s, stock, proof.caps.at(column), target, expected));
      SCIP_CALL_ABORT(SCIPfreeTransform(s));
      SCIP_CALL_ABORT(SCIPsetBoolParam(s, "presolving/mixfix/enabled", TRUE));
      integrationMessages.clear();
      SCIP_CALL_ABORT(SCIPpresolve(s));
      assert(SCIPvarGetUbGlobal(SCIPvarGetTransVar(stock)) == expected);
      assert(integrationMessages.find("[feature] name=mixfix applicable=1 acted=1") != std::string::npos);
      assert(integrationMessages.find("[feature] name=mixfix ") == integrationMessages.rfind("[feature] name=mixfix "));

      if (mode == 0)
      {
         // An explicitly enabled sub-SCIP must still skip the feature.
         SCIP_CALL_ABORT(SCIPfreeTransform(s));
         SCIPsetSubscipDepth(s, 1);
         integrationMessages.clear();
         SCIP_CALL_ABORT(SCIPpresolve(s));
         assert(SCIPvarGetUbGlobal(SCIPvarGetTransVar(stock)) == 1.0);
         assert(integrationMessages.find("[feature] name=mixfix ") == std::string::npos);

      }
      if (mode == 3)
      {
         // Use unit mass scaling, as required by the network sink partition.
         // A one-record network forces stock >= .1 at quality <= .2,
         // but its only receipt has quality .3. Pin the actual added row,
         // so an independent later infeasibility proof cannot hide its loss.
         SCIP_CALL_ABORT(SCIPfreeTransform(s));
         SCIP_VAR* inventory = nullptr;
         SCIP_CALL_ABORT(SCIPcreateVarBasic(s, &inventory, "inventory", 0, 1, 0,
            SCIP_VARTYPE_CONTINUOUS));
         SCIP_CALL_ABORT(SCIPaddVar(s, inventory));
         SCIP_VAR* ivars[] = {inventory, stock};
         double icoefs[] = {1.0, -1.0};
         SCIP_CALL_ABORT(SCIPcreateConsBasicLinear(s, &cons, "inventory-demand",
            2, ivars, icoefs, -.1, -.1));
         SCIP_CALL_ABORT(SCIPaddCons(s, cons));
         SCIP_CALL_ABORT(SCIPreleaseCons(s, &cons));
         SCIP_CALL_ABORT(SCIPreleaseVar(s, &inventory));
         integrationMessages.clear();
         SCIP_CALL_ABORT(SCIPtransformProb(s));
         assert(SCIPfindCons(s, "mixfix-certificate") != nullptr);
         assert(integrationMessages.find("name=\"mass\"") != std::string::npos);
         assert(integrationMessages.find("name=\"stock\"") != std::string::npos);
         assert(integrationMessages.find("type=binary") != std::string::npos);
         SCIP_CALL_ABORT(SCIPsolve(s));
         assert(SCIPgetStatus(s) == SCIP_STATUS_INFEASIBLE);
         assert(integrationMessages.find("[feature] name=mixfix ") == integrationMessages.rfind("[feature] name=mixfix "));
      }
      for (auto var : {f, stock, x, z})
         SCIP_CALL_ABORT(SCIPreleaseVar(s, &var));
      SCIP_CALL_ABORT(SCIPfree(&s));
   }
}
struct RunScaledSuprema {RunScaledSuprema(){scaledSuprema();}} runScaledSuprema;

static void compactAuditContracts()
{
   const std::string fraction = "123456789012345678901234567890123/7";
   Budget budget;
   std::string text = compactAudit("a=" + fraction + " b=" + fraction + " short=-1/2", budget);
   assert(text.find("rational id=0 value=" + fraction) != std::string::npos);
   assert(text.find("a=@0 b=@0 short=-1/2") != std::string::npos);
   assert(text.find("rational id=") == text.rfind("rational id="));
}
struct RunCompactAuditContracts
{
   RunCompactAuditContracts() { compactAuditContracts(); }
} runCompactAuditContracts;

/* An event handler included before the default plugins initializes before
 * mixfix and stores a solution there. Real candidates, supplied by the user or
 * kept from an earlier solve, are checked at transformation and would be
 * dropped on this infeasible model, so the test stores an unchecked one. */
static bool storeSolution = false;
static SCIP_DECL_EVENTEXEC(storeSolutionExec) { return SCIP_OKAY; }
static SCIP_DECL_EVENTINIT(storeSolutionInit)
{
   if (!storeSolution)
      return SCIP_OKAY;
   SCIP_SOL* sol = nullptr;
   SCIP_Bool stored = FALSE;
   SCIP_CALL(SCIPcreateOrigSol(scip, &sol, nullptr));
   SCIP_CALL(SCIPaddSolFree(scip, &sol, &stored));
   assert(stored);
   return SCIP_OKAY;
}

static void storedSolutionRefusal()
{
   for (int store = 0; store < 2; ++store)
   {
      SCIP* s = nullptr;
      SCIP_CALL_ABORT(SCIPcreate(&s));
      SCIP_EVENTHDLR* handler = nullptr;
      storeSolution = store != 0;
      SCIP_CALL_ABORT(SCIPincludeEventhdlrBasic(s, &handler, "storesolution", "stores a solution at init",
         storeSolutionExec, nullptr));
      SCIP_CALL_ABORT(SCIPsetEventhdlrInit(s, handler, storeSolutionInit));
      SCIP_CALL_ABORT(SCIPincludeDefaultPlugins(s));
      SCIPsetMessagehdlrQuiet(s, TRUE);
      SCIP_CALL_ABORT(SCIPsetBoolParam(s, "presolving/mixfix/enabled", TRUE));
      SCIP_CALL_ABORT(SCIPcreateProbBasic(s, "stored-solution"));
      // The one-record network of scaledSuprema, mode 3: demand forces
      // stock >= .1 at quality <= .2, but the only receipt has quality .3.
      SCIP_VAR *f, *stock, *x, *z, *inventory;
      SCIP_CALL_ABORT(SCIPcreateVarBasic(s, &f, "f", 0, 1, 0, SCIP_VARTYPE_CONTINUOUS));
      SCIP_CALL_ABORT(SCIPcreateVarBasic(s, &stock, "stock", 0, 1, 0, SCIP_VARTYPE_CONTINUOUS));
      SCIP_CALL_ABORT(SCIPcreateVarBasic(s, &x, "quality", 0, 1, 0, SCIP_VARTYPE_CONTINUOUS));
      SCIP_CALL_ABORT(SCIPcreateVarBasic(s, &z, "z", 0, 1, 0, SCIP_VARTYPE_BINARY));
      SCIP_CALL_ABORT(SCIPcreateVarBasic(s, &inventory, "inventory", 0, 1, 0, SCIP_VARTYPE_CONTINUOUS));
      for (auto v : {f, stock, x, z, inventory})
         SCIP_CALL_ABORT(SCIPaddVar(s, v));
      SCIP_CONS* cons = nullptr;
      SCIP_VAR* vs[] = {stock, f};
      double coefficients[] = {1, -1};
      SCIP_CALL_ABORT(SCIPcreateConsBasicLinear(s, &cons, "volume", 2, vs, coefficients, 0, 0));
      SCIP_CALL_ABORT(SCIPaddCons(s, cons));
      SCIP_CALL_ABORT(SCIPreleaseCons(s, &cons));
      SCIP_VAR *q1[] = {stock}, *q2[] = {x};
      double qa[] = {1}, la[] = {-.3};
      SCIP_CALL_ABORT(SCIPcreateConsBasicQuadraticNonlinear(s, &cons, "mass", 1, &f, la, 1, q1, q2, qa, 0, 0));
      SCIP_CALL_ABORT(SCIPaddCons(s, cons));
      SCIP_CALL_ABORT(SCIPreleaseCons(s, &cons));
      vs[1] = z;
      coefficients[0] = 10000;
      coefficients[1] = -10000;
      SCIP_CALL_ABORT(SCIPcreateConsBasicLinear(s, &cons, "gate", 2, vs, coefficients, -SCIPinfinity(s), 0));
      SCIP_CALL_ABORT(SCIPaddCons(s, cons));
      SCIP_CALL_ABORT(SCIPreleaseCons(s, &cons));
      vs[0] = x;
      coefficients[0] = 1;
      coefficients[1] = .8;
      SCIP_CALL_ABORT(SCIPcreateConsBasicLinear(s, &cons, "spec", 2, vs, coefficients, -SCIPinfinity(s), 1));
      SCIP_CALL_ABORT(SCIPaddCons(s, cons));
      SCIP_CALL_ABORT(SCIPreleaseCons(s, &cons));
      vs[0] = inventory;
      vs[1] = stock;
      coefficients[0] = 1;
      coefficients[1] = -1;
      SCIP_CALL_ABORT(SCIPcreateConsBasicLinear(s, &cons, "inventory-demand", 2, vs, coefficients, -.1, -.1));
      SCIP_CALL_ABORT(SCIPaddCons(s, cons));
      SCIP_CALL_ABORT(SCIPreleaseCons(s, &cons));
      captureIntegrationMessages(s);
      SCIP_CALL_ABORT(SCIPtransformProb(s));
      if (store)
      {
         // The stored solution makes the certificate refuse: no contradiction row.
         assert(SCIPgetNSols(s) > 0);
         assert(SCIPfindCons(s, "mixfix-certificate") == nullptr);
         assert(integrationMessages.find("[feature] name=mixfix applicable=1 acted=0") != std::string::npos);
      }
      else
      {
         // Control: without a stored solution the same model is proved infeasible.
         assert(SCIPgetNSols(s) == 0);
         assert(SCIPfindCons(s, "mixfix-certificate") != nullptr);
         assert(integrationMessages.find("[feature] name=mixfix applicable=1 acted=1") != std::string::npos);
      }
      if (!store)
      {
         // With reoptimization enabled the feature does not run.
         SCIP_CALL_ABORT(SCIPfreeTransform(s));
         SCIP_CALL_ABORT(SCIPenableReoptimization(s, TRUE));
         integrationMessages.clear();
         SCIP_CALL_ABORT(SCIPtransformProb(s));
         assert(SCIPfindCons(s, "mixfix-certificate") == nullptr);
         assert(integrationMessages.find("[feature] name=mixfix ") == std::string::npos);
      }
      for (auto var : {f, stock, x, z, inventory})
         SCIP_CALL_ABORT(SCIPreleaseVar(s, &var));
      SCIP_CALL_ABORT(SCIPfree(&s));
   }
   storeSolution = false;
   std::cout << "stored-solution refusal checks passed\n";
}
struct RunStoredSolutionRefusal
{
   RunStoredSolutionRefusal() { storedSolutionRefusal(); }
} runStoredSolutionRefusal;
