/* Standalone native adapter regression and production census driver.
 * Include the private implementation to exercise its source representation;
 * link against the benchmark's libscip. No test-only production interface.
 */
#include "scip/scip.h"
static SCIP_RETCODE observed_update(SCIP *, SCIP_NODE *, SCIP_Real);
static SCIP_Bool observed_interrupt(SCIP *);
// Observe the actual native calls made by the private implementation. The
// production module has no test hook, and both observers forward to SCIP.
#define SCIPupdateNodeLowerbound observed_update
// The polling fixture runs at SCIP_STAGE_TRANSFORMED, where stopped()
// reads the interrupt flag without asking SCIP for solving-stage bounds.
#define SCIPisSolveInterrupted observed_interrupt
#include "../src/scip/presol_trimlosscells.cpp"
#undef SCIPisSolveInterrupted
#undef SCIPupdateNodeLowerbound
#include "scip/scipdefplugins.h"
#include <functional>
#include <iostream>
#include <sstream>
#include <iomanip>

static bool observe_publication = false, publication_seen = false, observe_polls = false;
static std::uint64_t observed_polls = 0;
static SCIP_RETCODE observed_update(SCIP *scip, SCIP_NODE *node, SCIP_Real bound)
{
   auto result = SCIPupdateNodeLowerbound(scip, node, bound);
   if (observe_publication && result == SCIP_OKAY)
   {
      publication_seen = true;
      double scale = SCIPgetOrigObjscale(scip) * SCIPgetTransObjscale(scip);
      double offset = SCIPgetOrigObjoffset(scip) + scale * SCIPgetTransObjoffset(scip);
      std::cout << std::setprecision(17) << "PUBLICATION internal=" << bound
                << " local=" << SCIPgetLocalDualbound(scip) << " dual=" << SCIPgetDualbound(scip)
                << " scale=" << scale << " offset=" << offset << "\n";
      SCIP_CALL(SCIPinterruptSolve(scip));
   }
   return result;
}
static SCIP_Bool observed_interrupt(SCIP *scip)
{
   if (observe_polls)
      ++observed_polls;
   return SCIPisSolveInterrupted(scip);
}

static void require(bool ok, const char *message)
{
   if (!ok)
      throw std::runtime_error(message);
}
static SCIP_VAR *variable(SCIP *scip, const char *name, double lb, double ub, double obj, SCIP_VARTYPE type)
{
   SCIP_VAR *v = nullptr;
   require(SCIPcreateVarBasic(scip, &v, name, lb, ub, obj, type) == SCIP_OKAY, "create variable");
   require(SCIPaddVar(scip, v) == SCIP_OKAY, "add variable");
   SCIP_VAR *stored = v;
   require(SCIPreleaseVar(scip, &v) == SCIP_OKAY, "release variable");
   return stored;
}
static void row(SCIP *scip, const char *text)
{
   SCIP_CONS *c = nullptr;
   SCIP_Bool ok = FALSE;
   require(SCIPparseCons(scip, &c, text, TRUE, TRUE, TRUE, TRUE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE,
                         &ok) == SCIP_OKAY &&
               ok,
           "parse row");
   require(SCIPaddCons(scip, c) == SCIP_OKAY, "add row");
   require(SCIPreleaseCons(scip, &c) == SCIP_OKAY, "release row");
}
static SCIP *fixture(const std::string &kind)
{
   SCIP *s=nullptr; require(SCIPcreate(&s)==SCIP_OKAY && SCIPincludeDefaultPlugins(s)==SCIP_OKAY,"fixture plugins");
   SCIPsetMessagehdlrQuiet(s,TRUE); require(SCIPcreateProbBasic(s,"guard") == SCIP_OKAY,"fixture problem");
   for(int j=0;j<2;++j)
   {
      std::string n=std::to_string(j);
      variable(s,("y"+n).c_str(),0,1,j?10:0,SCIP_VARTYPE_BINARY);
      variable(s,("m"+n).c_str(),0,3,1,SCIP_VARTYPE_INTEGER);
      variable(s,("a"+n).c_str(),0,2,0,SCIP_VARTYPE_INTEGER);
      row(s,("[nonlinear] <l"+n+">: <y"+n+"> - <m"+n+"> <= 0;").c_str());
      row(s,("[nonlinear] <u"+n+">: <m"+n+"> - 3*<y"+n+"> <= 0;").c_str());
      row(s,("[nonlinear] <w"+n+">: <a"+n+"> <= 2;").c_str());
      row(s,("[nonlinear] <v"+n+">: <a"+n+"> >= 1;").c_str());
   }
   if(kind=="grid identity") row(s,"[nonlinear] <d>: <m0>*<m0>*<a0> + <m1>*<m1>*<a1> >= 8;");
   else if(kind=="unpaired affine use") row(s,"[nonlinear] <d>: <m0>*<a0> + <m1>*<a1> + 10*<y0> >= 8;");
   else if(kind=="duplicate slot term") row(s,"[nonlinear] <d>: <m0>*<a0> + <m0>*<a0> + <m1>*<a1> >= 8;");
   else row(s,"[nonlinear] <d>: <m0>*<a0> + <m1>*<a1> >= 4;");
   if(kind=="heterogeneous patterns") row(s,"[nonlinear] <extra>: <a0> <= 1;");
   if(kind=="noninteger local row") row(s,"[nonlinear] <extra>: 0.1*<a0> <= 0;");
   if(kind=="row acceptance margin") row(s,"[nonlinear] <extra>: 1000000*<a0> <= 2000000;");
   if(kind=="unowned variable") variable(s,"unused",0,1,0,SCIP_VARTYPE_BINARY);
   if(kind=="shared activation")
   {
      // Replace the second pair with the same activation while keeping the
      // two original binary variables in the source.
      for(auto name:{"l1","u1"}) require(SCIPdelCons(s,SCIPfindCons(s,name))==SCIP_OKAY,"delete link");
      row(s,"[nonlinear] <l1new>: <y0> - <m1> <= 0;");
      row(s,"[nonlinear] <u1new>: <m1> - 3*<y0> <= 0;");
   }
   if(kind=="cap fee order") require(SCIPchgVarUb(s,SCIPfindVar(s,"m0"),2)==SCIP_OKAY,"change cap");
   return s;
}
static void guard_refusal(const std::string &guard)
{
   SCIP *s=fixture(guard); require(SCIPtransformProb(s)==SCIP_OKAY,"guard transform");
   bool caught=false;
   try {trimloss::Budget b(60); trimloss::Source source(s,b); trimloss::Decoded d(source); trimloss::Certificate c(d);}
   catch(const trimloss::Refusal &e){caught=std::string(e.what())==(guard=="duplicate slot term"?"slot term":guard); if(!caught)std::cerr<<guard<<" got "<<e.what()<<"\n";}
   require(SCIPfree(&s)==SCIP_OKAY,"free guard"); require(caught,guard.c_str());
}
static void encoded_guard(const std::string &guard, bool lower=false)
{
   SCIP *s=nullptr; require(SCIPcreate(&s)==SCIP_OKAY && SCIPincludeDefaultPlugins(s)==SCIP_OKAY,"encoded fixture");
   SCIPsetMessagehdlrQuiet(s,TRUE); require(SCIPcreateProbBasic(s,"encoded")==SCIP_OKAY,"problem");
   auto *y=variable(s,"y",0,1,0,SCIP_VARTYPE_BINARY);
   auto *b1=variable(s,"b1",0,1,1,SCIP_VARTYPE_BINARY); auto *b2=variable(s,"b2",0,1,2,SCIP_VARTYPE_BINARY);
   auto *x=variable(s,"x",lower?1+std::ldexp(1.,-30):1,guard=="fractional image bound"&&!lower?2-std::ldexp(1.,-30):3,0,SCIP_VARTYPE_CONTINUOUS);
   variable(s,"a",1,guard=="unmatched affine use"?1:2,0,guard=="unmatched affine use"?SCIP_VARTYPE_BINARY:SCIP_VARTYPE_INTEGER);
   row(s,"[nonlinear] <def>: <x> - <b1> - 2*<b2> == 1;"); row(s,"[nonlinear] <amo>: <b1> + <b2> <= 1;");
   row(s,"[nonlinear] <lo>: <y> - <b1> - 2*<b2> <= 0;"); row(s,"[nonlinear] <up>: <b1> + 2*<b2> - 2*<y> <= 0;");
   row(s,"[nonlinear] <w>: <a> <= 2;"); row(s,"[nonlinear] <l>: <a> >= 1;");
   row(s,"[nonlinear] <d>: <x>*<a> - <a> >= 2;");
   if(guard=="unmatched affine use")
   {
      // Three stored values must fail proportionality, not root rationality.
      require(SCIPdelCons(s,SCIPfindCons(s,"def"))==SCIP_OKAY,"replace definition");
      row(s,"[nonlinear] <defnew>: <x> - 3*<b1> - 8*<b2> == 1;");
      require(SCIPchgVarUb(s,x,9)==SCIP_OKAY,"encoding bound");
      require(SCIPdelCons(s,SCIPfindCons(s,"d"))==SCIP_OKAY,"replace demand");
      variable(s,"xa",4,4,0,SCIP_VARTYPE_CONTINUOUS);
      row(s,"[nonlinear] <da>: <xa> - 3*<a> == 1;"); row(s,"[nonlinear] <aa>: <a> <= 1;");
      row(s,"[nonlinear] <dnew>: (<x>*<xa>)^0.5 - <b1> - 2*<b2> - <a> >= 2;");
      row(s,"[nonlinear] <extra>: <x> <= 9;");
   }
   require(SCIPtransformProb(s)==SCIP_OKAY,"encoded transform"); bool caught=false;
   try {trimloss::Budget b(60); trimloss::Source source(s,b); trimloss::Decoded d(source); trimloss::Certificate c(d);}
   catch(const trimloss::Refusal &e){caught=std::string(e.what())==guard;if(!caught)std::cerr<<guard<<" got "<<e.what()<<"\n";}
   (void)y;(void)b1;(void)b2;
   require(SCIPfree(&s)==SCIP_OKAY,"free encoded");require(caught,guard.c_str());
}
static void prepaid_checks()
{
   for(bool cancel:{false,true})
   {
      SCIP *s=nullptr;require(SCIPcreate(&s)==SCIP_OKAY&&SCIPincludeDefaultPlugins(s)==SCIP_OKAY,"poll fixture");
      SCIPsetMessagehdlrQuiet(s,TRUE);require(SCIPcreateProbBasic(s,"poll")==SCIP_OKAY,"poll problem");
      variable(s,"unused",0,1,0,SCIP_VARTYPE_BINARY);
      for(int i=0;i<40;++i){auto n=std::to_string(i);variable(s,("a"+n).c_str(),0,2,i?0:1,SCIP_VARTYPE_INTEGER);variable(s,("c"+n).c_str(),0,2,0,SCIP_VARTYPE_INTEGER);
         row(s,("[nonlinear] <d"+n+">: <a"+n+">*<c"+n+"> >= 1;").c_str());row(s,("[nonlinear] <r"+n+">: <a"+n+"> + <c"+n+"> <= 2;").c_str());}
      require(SCIPtransformProb(s)==SCIP_OKAY,"poll transform");trimloss::Budget b(60);trimloss::Source source(s,b);
      // Suppress charge-triggered polling to isolate the prepaid body polls.
      b.nextcheck=UINT64_MAX;
      if(cancel){b.solver=s;require(SCIPinterruptSolve(s)==SCIP_OKAY,"interrupt");}
      else b.start-=std::chrono::seconds(10);
      bool caught=false;try{trimloss::Decoded d(source);}catch(const trimloss::Refusal &e){caught=std::string(e.what())==(cancel?"cancelled":"time budget");}
      require(SCIPfree(&s)==SCIP_OKAY,"free poll");require(caught,"prepaid body checks deadline and cancellation");
   }
}

static void upper_link_poll_test()
{
   SCIP *s=fixture("");
   for(int i=0;i<2050;++i)
      row(s,("[nonlinear] <extra"+std::to_string(i)+">: <m0> <= 3;").c_str());
   require(SCIPtransformProb(s)==SCIP_OKAY,"upper poll transform");
   trimloss::Budget b(60);trimloss::Source source(s,b);
   b.nextcheck=UINT64_MAX;b.solver=s;observed_polls=0;observe_polls=true;
   {trimloss::Decoded d(source);}
   observe_polls=false;
   // Two upper scans alone cross four 1024-candidate boundaries. The lower
   // scans contribute five polls, so removing the upper polls fails this.
   require(observed_polls>=8 && observed_polls<32,"upper-link polling is bounded and amortized");
   require(SCIPfree(&s)==SCIP_OKAY,"free upper poll fixture");
}

static void accepted_fractional_reproducers()
{
   for (bool image : {false, true})
   {
      SCIP *s=nullptr;
      require(SCIPcreate(&s)==SCIP_OKAY && SCIPincludeDefaultPlugins(s)==SCIP_OKAY,"fractional fixture");
      SCIPsetMessagehdlrQuiet(s,TRUE);
      require(SCIPcreateProbBasic(s,"accepted fractional point")==SCIP_OKAY,"fractional problem");
      std::map<SCIP_VAR*,double> point;
      if (image)
      {
         point[variable(s,"y",0,1,0,SCIP_VARTYPE_BINARY)]=1;
         point[variable(s,"m",0,2,1,SCIP_VARTYPE_INTEGER)]=1;
         point[variable(s,"b",0,1,0,SCIP_VARTYPE_BINARY)]=1;
         point[variable(s,"x",1,2-std::ldexp(1.,-30),0,SCIP_VARTYPE_CONTINUOUS)]=2;
         row(s,"[nonlinear] <on>: <y> - <m> <= 0;");
         row(s,"[nonlinear] <cap>: <m> - 2*<y> <= 0;");
         row(s,"[nonlinear] <def>: <x> - <b> == 1;");
         row(s,"[nonlinear] <amo>: <b> <= 1;");
         row(s,"[nonlinear] <width>: <x> <= 2;");
         row(s,"[nonlinear] <demand>: <m>*<x> >= 2;");
      }
      else
      {
         for(int j=0;j<3;++j)
         {
            auto n=std::to_string(j);
            point[variable(s,("y"+n).c_str(),0,1,(j+1)/10.,SCIP_VARTYPE_BINARY)]=j<2;
            point[variable(s,("m"+n).c_str(),0,15,1,SCIP_VARTYPE_INTEGER)]=j==0?10:(j==1?1:0);
            point[variable(s,("a"+n).c_str(),0,5,0,SCIP_VARTYPE_INTEGER)]=j==1?0:4;
            point[variable(s,("b"+n).c_str(),0,5,0,SCIP_VARTYPE_INTEGER)]=j==1?3:0;
            row(s,("[nonlinear] <l"+n+">: <y"+n+"> - <m"+n+"> <= 0;").c_str());
            row(s,("[nonlinear] <u"+n+">: <m"+n+"> - 15*<y"+n+"> <= 0;").c_str());
            row(s,("[nonlinear] <w"+n+">: 460*<a"+n+"> + 570*<b"+n+"> <= 1900;").c_str());
            row(s,("[nonlinear] <v"+n+">: 460*<a"+n+"> + 570*<b"+n+"> >= 1700;").c_str());
            row(s,("[nonlinear] <k"+n+">: <a"+n+"> + <b"+n+"> <= 5;").c_str());
            row(s,("[nonlinear] <decimal"+n+">: 0.1*<m"+n+"> <= 1;").c_str());
         }
         row(s,"[nonlinear] <da>: <m0>*<a0> + <m1>*<a1> + <m2>*<a2> >= 40;");
         row(s,"[nonlinear] <db>: <m0>*<b0> + <m1>*<b1> + <m2>*<b2> >= 3;");
      }
      require(SCIPtransformProb(s)==SCIP_OKAY,"fractional transform");
      {
         trimloss::SolOwner sol(s);
         require(SCIPcreateOrigSol(s,&sol.value,nullptr)==SCIP_OKAY,"fractional sol");
         for(auto &p:point) require(SCIPsetSolVal(s,sol.value,p.first,p.second)==SCIP_OKAY,"fractional value");
         SCIP_Bool ok=FALSE;
         require(SCIPcheckSolOrig(s,sol.value,&ok,FALSE,TRUE)==SCIP_OKAY && ok,"fractional point accepted natively");
         require(std::fabs(SCIPgetSolOrigObj(s,sol.value)-(image?1.:11.3))<1e-12,"fractional point objective");
         bool refused=false;
         try {trimloss::Budget b(60);trimloss::Source source(s,b);trimloss::Decoded d(source);trimloss::Certificate c(d);}
         catch(const trimloss::Refusal &e) {refused=std::string(e.what())==(image?"fractional image bound":"noninteger local row");}
         require(refused,"accepted fractional reproducer refuses");
      }
      require(SCIPfree(&s)==SCIP_OKAY,"free fractional fixture");
   }
}

static void acceptance_test(bool encoded, bool implied = false)
{
   SCIP *scip = nullptr;
   require(SCIPcreate(&scip) == SCIP_OKAY && SCIPincludeDefaultPlugins(scip) == SCIP_OKAY, "fixture");
   SCIPsetMessagehdlrQuiet(scip, TRUE);
   require(SCIPcreateProbBasic(scip, "acceptance") == SCIP_OKAY, "problem");
   auto *y = variable(scip, "y", 0, 1, 0, SCIP_VARTYPE_BINARY);
   auto *m = variable(scip, "m", 0, 1, 1000000, implied && !encoded ? SCIP_VARTYPE_CONTINUOUS : SCIP_VARTYPE_INTEGER);
   auto *a = variable(scip, "a", 1, 1, 0, SCIP_VARTYPE_INTEGER);
   row(scip, "[linear] <on>: <y> - <m> <= 0;");
   row(scip, "[linear] <cap>: <m> - <y> <= 0;");
   row(scip, "[linear] <width>: <a> <= 2;");
   row(scip, "[linear] <lower>: <a> >= 1;");
   SCIP_VAR *xm = nullptr;
   if (encoded)
   {
      xm = variable(scip, "xm", 1, 4, 0, implied ? SCIP_VARTYPE_CONTINUOUS : SCIP_VARTYPE_INTEGER);
      variable(scip, "xa", 4, 4, 0, SCIP_VARTYPE_CONTINUOUS);
      row(scip, "[linear] <amo_m>: <m> <= 1;");
      row(scip, "[linear] <amo_a>: <a> <= 1;");
      row(scip, "[nonlinear] <define_m>: <xm> - 3*<m> == 1;");
      row(scip, "[nonlinear] <define_a>: <xa> - 3*<a> == 1;");
      row(scip, "[nonlinear] <demand>: (<xm>*<xa>)^0.5 - <m> - <a> >= 2;");
   }
   else
      row(scip, "[nonlinear] <demand>: <m>*<a> >= 1;");
   if (implied)
   {
      SCIP_Bool infeasible = FALSE;
      require(SCIPchgVarImplType(scip, encoded ? xm : m,
                                 encoded ? SCIP_IMPLINTTYPE_STRONG : SCIP_IMPLINTTYPE_WEAK,
                                 &infeasible) == SCIP_OKAY &&
                  !infeasible,
              "implied metadata");
   }
   require(SCIPtransformProb(scip) == SCIP_OKAY, "fixture transform");
   {
      trimloss::Budget budget(60);
      trimloss::Source source(scip, budget);
      if (implied && !encoded)
      {
         bool refused = false;
         try
         {
            trimloss::Decoded bad(source);
         }
         catch (const trimloss::Refusal &)
         {
            refused = true;
         }
         require(refused, "weakly implied direct factor refuses");
         require(SCIPfree(&scip) == SCIP_OKAY, "free implied fixture");
         return;
      }
      trimloss::Decoded decoded(source);
      trimloss::Certificate certificate(decoded);
      trimloss::Search search(decoded);
      require(!search.witness.empty() && search.bound == 1000000, "fixture optimum");
      trimloss::SolOwner owner(scip);
      require(SCIPcreateOrigSol(scip, &owner.value, nullptr) == SCIP_OKAY, "accepted point");
      double epsilon = std::ldexp(1.0, implied ? -20 : (encoded ? -23 : -21));
      require(SCIPsetSolVal(scip, owner.value, y, 1) == SCIP_OKAY, "point y");
      require(SCIPsetSolVal(scip, owner.value, m, 1 - epsilon) == SCIP_OKAY, "point m");
      require(SCIPsetSolVal(scip, owner.value, a, 1) == SCIP_OKAY, "point a");
      if (encoded)
      {
         require(SCIPsetSolVal(scip, owner.value, xm, 4 - 3 * epsilon) == SCIP_OKAY, "point xm");
         require(SCIPsetSolVal(scip, owner.value, SCIPfindVar(scip, "xa"), 4) == SCIP_OKAY, "point xa");
      }
      SCIP_Bool ok = FALSE;
      require(SCIPcheckSolOrig(scip, owner.value, &ok, FALSE, TRUE) == SCIP_OKAY && ok,
              "near-tolerance original acceptance");
      require(trimloss::Q(SCIPgetSolOrigObj(scip, owner.value)) >= search.bound - certificate.delta,
              "accepted objective allowance");
      if (implied)
      {
         auto index = source.ids.at(xm);
         require(!source.vars[index].integral, "defined implied coordinate uses row allowance");
         require(3 * trimloss::Q(epsilon) <= certificate.eta[index], "implied image rounding envelope");
      }
      require(SCIPgetSolOrigObj(scip, owner.value) < 1000000, "nonzero acceptance loss");
   }
   require(SCIPfree(&scip) == SCIP_OKAY, "free fixture");
}
static void stored_duplicate_refusal()
{
   SCIP *scip = nullptr;
   require(SCIPcreate(&scip) == SCIP_OKAY && SCIPincludeDefaultPlugins(scip) == SCIP_OKAY, "duplicate fixture");
   SCIPsetMessagehdlrQuiet(scip, TRUE);
   require(SCIPcreateProbBasic(scip, "duplicate") == SCIP_OKAY, "problem");
   variable(scip, "y", 0, 1, 0, SCIP_VARTYPE_BINARY);
   auto *m = variable(scip, "m", 0, 1, 1, SCIP_VARTYPE_INTEGER);
   variable(scip, "a", 1, 1, 0, SCIP_VARTYPE_INTEGER);
   row(scip, "[linear] <on>: <y> - <m> <= 0;");
   row(scip, "[linear] <cap>: <m> - <y> <= 0;");
   row(scip, "[linear] <width>: <a> <= 1;");
   row(scip, "[nonlinear] <demand>: <m>*<a> >= 1;");
   SCIP_VAR *vars[] = {m, m, m};
   double coefs[] = {std::ldexp(1.0, 60), 1, -std::ldexp(1.0, 60)};
   SCIP_CONS *cons = nullptr;
   require(SCIPcreateConsBasicLinear(scip, &cons, "cancellation", 3, vars, coefs,
                                    -SCIPinfinity(scip), 0) == SCIP_OKAY, "stored row");
   require(SCIPgetNVarsLinear(scip, cons) == 3, "stored duplicate columns");
   require(SCIPaddCons(scip, cons) == SCIP_OKAY && SCIPreleaseCons(scip, &cons) == SCIP_OKAY, "add row");
   require(SCIPtransformProb(scip) == SCIP_OKAY, "transform");
   bool refused = false;
   try
   {
      trimloss::Budget budget(60);
      trimloss::Source source(scip, budget);
   }
   catch (const trimloss::Refusal &)
   {
      refused = true;
   }
   require(refused, "stored floating cancellation refuses");
   require(SCIPfree(&scip) == SCIP_OKAY, "free duplicate fixture");
}
static void zero_side_acceptance_test()
{
   SCIP *scip = nullptr;
   require(SCIPcreate(&scip) == SCIP_OKAY && SCIPincludeDefaultPlugins(scip) == SCIP_OKAY,
           "zero-side fixture");
   SCIPsetMessagehdlrQuiet(scip, TRUE);
   require(SCIPsetBoolParam(scip, "constraints/linear/checkrelmaxabs", TRUE) == SCIP_OKAY,
           "relative zero-side check");
   require(SCIPcreateProbBasic(scip, "zero-side") == SCIP_OKAY, "problem");
   auto *y = variable(scip, "y", 0, 1, 0, SCIP_VARTYPE_BINARY);
   auto *b = variable(scip, "b", 0, 1, 0, SCIP_VARTYPE_BINARY);
   auto *a = variable(scip, "a", 2, 2, 0, SCIP_VARTYPE_INTEGER);
   auto *x = variable(scip, "x", 0, 128, 7812.5, SCIP_VARTYPE_CONTINUOUS);
   row(scip, "[linear] <on>: <y> - <b> <= 0;");
   row(scip, "[linear] <cap>: <b> - <y> <= 0;");
   row(scip, "[linear] <amo>: <b> <= 1;");
   row(scip, "[linear] <width>: <a> <= 2;");
   row(scip, "[linear] <lower>: <a> >= 2;");
   SCIP_VAR *vars[] = {x, b};
   double coefs[] = {1, -128};
   SCIP_CONS *definition = nullptr;
   require(SCIPcreateConsBasicLinear(scip, &definition, "definition", 2, vars, coefs, 0, 0) == SCIP_OKAY,
           "definition");
   require(SCIPaddCons(scip, definition) == SCIP_OKAY && SCIPreleaseCons(scip, &definition) == SCIP_OKAY,
           "store definition");
   row(scip, "[nonlinear] <demand>: 0.0078125*<x>*<a> >= 1;");
   require(SCIPtransformProb(scip) == SCIP_OKAY, "transform");
   {
      trimloss::Budget budget(60);
      trimloss::Source source(scip, budget);
      trimloss::Decoded decoded(source);
      trimloss::Certificate certificate(decoded);
      trimloss::Search search(decoded);
      require(!search.witness.empty() && search.bound == 1000000, "zero-side optimum");
      trimloss::SolOwner owner(scip);
      require(SCIPcreateOrigSol(scip, &owner.value, nullptr) == SCIP_OKAY, "accepted point");
      require(SCIPsetSolVal(scip, owner.value, y, 1) == SCIP_OKAY, "point y");
      require(SCIPsetSolVal(scip, owner.value, b, 1 - std::ldexp(1.0, -20)) == SCIP_OKAY, "point b");
      require(SCIPsetSolVal(scip, owner.value, a, 2) == SCIP_OKAY, "point a");
      require(SCIPsetSolVal(scip, owner.value, x, 128 * (1 - std::ldexp(1.0, -20)) - std::ldexp(1.0, -13)) ==
                  SCIP_OKAY,
              "point x");
      SCIP_Bool ok = FALSE;
      require(SCIPcheckSolOrig(scip, owner.value, &ok, FALSE, TRUE) == SCIP_OKAY && ok,
              "zero-side native acceptance");
      require(trimloss::Q(SCIPgetSolOrigObj(scip, owner.value)) >= search.bound - certificate.delta,
              "scaled zero-side allowance");
      require(SCIPgetSolOrigObj(scip, owner.value) < 999999, "nontrivial allowance");
   }
   require(SCIPfree(&scip) == SCIP_OKAY, "free fixture");
}
static void refusal_tests(trimloss::Decoded &d)
{
   using namespace trimloss;
   auto refuses = [&](Source &source)
   {
      bool refused = false;
      try
      {
         Decoded bad(source);
      }
      catch (const Refusal &)
      {
         refused = true;
      }
      require(refused, "mutated source must refuse");
   };
   if (d.ys.size() > 1)
   {
      Source shared = d.s;
      for (auto &r : shared.rows)
      {
         auto t = r.affine.find(d.ys[1]);
         if (t != r.affine.end())
         {
            auto q = t->second;
            r.affine.erase(t);
            r.affine[d.ys[0]] += q;
         }
      }
      refuses(shared);
      Source cross = d.s;
      auto r = cross.rows.front();
      r.affine = {{d.ms[0], 1}, {d.ms[1], 1}};
      r.terms.clear();
      r.haslhs = false;
      r.hasrhs = true;
      r.rhs = 100;
      r.constant = 0;
      cross.rows.push_back(r);
      refuses(cross);
   }
   for (auto &kv : d.counts)
      if (kv.second.selectors.size() > 1)
      {
         Source hole = d.s;
         hole.vars[kv.second.selectors.front()].ub = 0;
         refuses(hole);
         Source pairing = d.s;
         bool changed = false;
         for (auto &n : pairing.nodes)
            if (n.op == 'r' && n.value == Q(1) / 2)
            {
               n.value = 1;
               changed = true;
               break;
            }
         require(changed, "native sqrt representation");
         refuses(pairing);
         break;
      }
}
static void labelled_oracle(trimloss::Decoded &d)
{
   using namespace trimloss;
   int tested = 0;
   for (int slots = 1; slots <= 3; ++slots)
      for (int cap = 1; cap <= 2; ++cap)
         for (int first = 1; first <= 4; ++first)
            for (int second = 1; second <= 4; ++second)
               for (int fee = -1; fee <= 1; ++fee)
               {
                  d.b = Budget(60);
                  d.caps.assign(slots, cap);
                  d.order.resize(slots);
                  std::iota(d.order.begin(), d.order.end(), 0);
                  d.fees.assign(slots, Q(fee));
                  d.alpha = Q(1);
                  d.offset = Q(1) / 3;
                  d.weights = {1, 1};
                  d.demand = {first, second};
                  d.width = 2;
                  d.knife = 0;
                  d.patterns = {{0, 1}, {0, 2}, {1, 0}, {1, 1}, {2, 0}};
                  bool found = false;
                  Q optimum = 0;
                  std::function<void(int, long long, long long, Q)> visit =
                      [&](int j, long long a, long long c, Q z)
                  {
                     if (j == slots)
                     {
                        if (a >= first && c >= second && (!found || z < optimum))
                        {
                           found = true;
                           optimum = z;
                        }
                        return;
                     }
                     visit(j + 1, a, c, z);
                     for (int m = 1; m <= cap; ++m)
                        for (auto &p : d.patterns)
                           visit(j + 1, a + m * p[0], c + m * p[1], z + m + fee);
                  };
                  visit(0, 0, 0, d.offset);
                  try
                  {
                     Search search(d);
                     require(found && !search.witness.empty() && search.bound == optimum,
                             "labelled oracle mismatch");
                  }
                  catch (const Refusal &)
                  {
                     require(!found, "feasible oracle refused");
                  }
                  ++tested;
               }
   // Labelled assignment with binding rank caps, signed/tied fees and
   // independent resource/knife generation (no production pruning).
   d.b=Budget(60);d.caps={10,2,2};d.order={0,1,2};d.fees={0,0,0};
   d.weights={2,1};d.width=2;d.knife=2;d.demand={9,7};d.offset=0;d.alpha=1;
   d.patterns={{1,0},{0,2}};
   {
      Search search(d);
      require(search.bound==13 && search.witness.size()==3,"rank cap optimum");
      for(std::size_t j=0;j<search.witness.size();++j)
         require(search.witness[j].first<=d.caps[j],"rank cap witness");
   }
   for (auto caps : std::vector<V>{{3,3},{3,1},{3,2,1},{2,2,1},{10,2,2}})
      for (V fee : std::vector<V>{{-1,0,1},{0,0,0},{0,2,2}})
         for (V weights : std::vector<V>{{1,1},{1,2}})
            for (int knife : {1,2})
               for (int a=1;a<=6;++a) for(int c=0;c<=6;++c)
               {
                  d.b=Budget(60);d.caps=caps;d.order.resize(caps.size());std::iota(d.order.begin(),d.order.end(),0);
                  d.fees.clear();for(std::size_t j=0;j<caps.size();++j)d.fees.push_back(Q(fee[j]));
                  d.weights=weights;d.width=knife==1?1:3;d.knife=knife;d.demand={a,c};d.offset=0;d.alpha=1;d.patterns.clear();
                  for(int x=0;x<=2;++x)for(int y=0;y<=2;++y)
                     if(x+y>0&&x+y<=knife&&weights[0]*x+weights[1]*y<=d.width)d.patterns.push_back({x,y});
                  if(d.patterns.empty())continue;
                  bool found=false;Q best=0;
                  std::function<void(int,long long,long long,Q)> rec=[&](int j,long long x,long long y,Q cost){
                     if(j==static_cast<int>(caps.size())){if(x>=a&&y>=c&&(!found||cost<best)){found=true;best=cost;}return;}
                     rec(j+1,x,y,cost);
                     for(int mu=1;mu<=caps[j];++mu)for(auto &p:d.patterns)rec(j+1,x+mu*p[0],y+mu*p[1],cost+mu+d.fees[j]);
                  };rec(0,0,0,0);
                  try{Search search(d);require(found&&search.bound==best&&!search.witness.empty(),"resource oracle mismatch");
                      for(std::size_t j=0;j<search.witness.size();++j)require(search.witness[j].first<=caps[j],"rank cap witness");}
                  catch(const Refusal &){require(!found,"resource oracle feasible refused");}
               }
   require(tested == 288, "oracle count");
}
static bool map_allowance_checked=false;
static SCIP_DECL_PRESOLEXEC(map_allowance_callback)
{
   *result=SCIP_DIDNOTFIND;
   if(map_allowance_checked)return SCIP_OKAY;
   try
   {
      using namespace trimloss;
      auto *data=static_cast<Data*>(scip->set->trimlosscellsplugin);
      require(data && data->certificate && !data->point.empty(),"captured allowance fixture");
      auto &c=*data->certificate;
      auto *z=variable(scip,"transformed_bound_probe",-1,3,0,SCIP_VARTYPE_CONTINUOUS);
      SolOwner sol(scip);require(SCIPcreateSol(scip,&sol.value,nullptr)==SCIP_OKAY,"current allowance point");
      for(std::size_t i=0;i<data->point.size();++i)
         require(SCIPsetSolVal(scip,sol.value,data->source->vars[i].var,data->point[i].convert_to<double>())==SCIP_OKAY,"allowance value");
      require(SCIPsetSolVal(scip,sol.value,z,3)==SCIP_OKAY && adoption(scip,sol.value,data),"in-bound adoption accepted");
      for(Q endpoint:{Q(-1),Q(3)})
      {
         Q limit=endpoint+(endpoint<0?-c.boundtau(endpoint):c.boundtau(endpoint));
         double value=endpoint<0?downward(limit):-downward(-limit);
         require((endpoint<0?Q(value)<limit:Q(value)>limit),"one ulp outside certified bound allowance");
         require(SCIPsetSolVal(scip,sol.value,z,value)==SCIP_OKAY,"outside current bound");
         SCIP_Bool ok=FALSE;
         require(SCIPcheckSolOrig(scip,sol.value,&ok,FALSE,TRUE)==SCIP_OKAY && ok,"original rows accept transformed-bound probe");
         require(!adoption(scip,sol.value,data),"transformed bounds reject unchecked point");
      }
      SCIP_VAR *m=nullptr;require(SCIPgetTransformedVar(scip,SCIPfindVar(scip,"m0"),&m)==SCIP_OKAY,"map identity variable");
      require(SCIPchgVarObj(scip,m,1.25)==SCIP_OKAY,"coefficient discrepancy");
      Q scale=Q(SCIPgetOrigObjscale(scip))*Q(SCIPgetTransObjscale(scip));
      require(scale==1 && SCIPgetOrigObjoffset(scip)==0 && SCIPgetTransObjoffset(scip)==0,"identity objective units");
      Q coefficient_error=0,unweakened=0,magnitude=0;
      for(std::size_t i=0;i<data->source->vars.size();++i)
      {
         SCIP_VAR *v=nullptr;require(SCIPgetTransformedVar(scip,data->source->vars[i].var,&v)==SCIP_OKAY && SCIPvarIsActive(v),"identity map");
         Q lo(SCIPvarGetLbGlobal(v)),hi(SCIPvarGetUbGlobal(v));
         Q radius=std::max(Q(absq(lo)+c.boundtau(lo)),Q(absq(hi)+c.boundtau(hi)));
         Q current(SCIPvarGetObj(v)),diff=current-get(data->source->objective,static_cast<int>(i));
         coefficient_error+=absq(diff)*radius;
         unweakened+=absq(diff)*std::max(absq(lo),absq(hi));
         magnitude+=absq(current)*radius;
      }
      Q gamma=c.u*(4*SCIPgetNVars(scip)+16);
      Q evaluation=gamma*(magnitude+1)/(1-gamma);
      Q actual=certify_map(scip,*data);
      require(actual==coefficient_error+evaluation && actual>unweakened+evaluation,"map error covers tolerance-accepted active values");
      map_allowance_checked=true;
      SCIP_CALL(SCIPinterruptSolve(scip));
   }
   catch(const std::exception &e){std::cerr<<e.what()<<"\n";return SCIP_ERROR;}
   return SCIP_OKAY;
}
static void map_allowance_test()
{
   SCIP *s=fixture("");SCIP_PRESOL *p=nullptr;
   require(SCIPsetBoolParam(s,"presolving/trimlosscells/enabled",TRUE)==SCIP_OKAY,"enable allowance test");
   require(SCIPincludePresolBasic(s,&p,"allowancetest","active bound allowances",500000000,1,SCIP_PRESOLTIMING_FAST,map_allowance_callback,nullptr)==SCIP_OKAY,"allowance test presolver");
   require(SCIPpresolve(s)==SCIP_OKAY && map_allowance_checked,"map allowance callback ran");
   require(SCIPfree(&s)==SCIP_OKAY,"free allowance fixture");
}
static bool aggregation_checked=false;
static SCIP_DECL_PRESOLEXEC(aggregation_guard_callback)
{
   *result=SCIP_DIDNOTFIND;
   if(aggregation_checked)return SCIP_OKAY;
   auto *data=static_cast<trimloss::Data*>(scip->set->trimlosscellsplugin);
   if(!data||!data->certificate){std::cerr<<"missing captured certificate\n";return SCIP_ERROR;}
   SCIP_VAR *z[]={variable(scip,"added_continuous1",0,3,0,SCIP_VARTYPE_CONTINUOUS),variable(scip,"added_continuous2",0,3,0,SCIP_VARTYPE_CONTINUOUS)};
   SCIP_VAR *m=nullptr;SCIP_CALL(SCIPgetTransformedVar(scip,SCIPfindVar(scip,"m0"),&m));
   SCIP_Real scalars[]={.5,.5};SCIP_Bool infeasible=FALSE,aggregated=FALSE;
   SCIP_CALL(SCIPmultiaggregateVar(scip,m,2,z,scalars,0,&infeasible,&aggregated));
   if(infeasible||!aggregated){std::cerr<<"aggregation refused by SCIP\n";return SCIP_ERROR;}
   bool caught=false;try{(void)trimloss::certify_map(scip,*data);}catch(const trimloss::Refusal &e){caught=std::string(e.what())=="noninteger aggregation";if(!caught)std::cerr<<"aggregation got "<<e.what()<<"\n";}
   if(!caught){std::cerr<<"aggregation map accepted status="<<SCIPvarGetStatus(m)<<" type="<<SCIPvarGetType(z[0])<<" scalar="<<(SCIPvarGetStatus(m)==SCIP_VARSTATUS_MULTAGGR?SCIPvarGetMultaggrScalars(m)[0]:0)<<"\n";return SCIP_ERROR;}
   aggregation_checked=true;SCIP_CALL(SCIPinterruptSolve(scip));return SCIP_OKAY;
}
static void aggregation_guard_test()
{
   SCIP *s=fixture("");SCIP_PRESOL *p=nullptr;SCIPsetMessagehdlrQuiet(s,FALSE);
   require(SCIPsetBoolParam(s,"presolving/trimlosscells/enabled",TRUE)==SCIP_OKAY,"enable aggregation test");
   require(SCIPincludePresolBasic(s,&p,"guardtest","fractional aggregation",500000000,1,SCIP_PRESOLTIMING_FAST,aggregation_guard_callback,nullptr)==SCIP_OKAY,"test presolver");
   require(SCIPpresolve(s)==SCIP_OKAY && aggregation_checked,"noninteger aggregation guard");
   require(SCIPfree(&s)==SCIP_OKAY,"free aggregation test");
}
static void adoption_radius_test()
{
   SCIP *s=fixture("");require(SCIPtransformProb(s)==SCIP_OKAY,"radius transform");
   trimloss::Data d;d.budget=std::make_unique<trimloss::Budget>(60);d.source=std::make_unique<trimloss::Source>(s,*d.budget);
   d.decoded=std::make_unique<trimloss::Decoded>(*d.source);d.certificate=std::make_unique<trimloss::Certificate>(*d.decoded);
   trimloss::Search search(*d.decoded);auto point=d.decoded->lift(search.witness);
   int m=d.decoded->ms.front();double eps=std::ldexp(1.,-22);point[m]-=trimloss::Q(eps);
   d.certificate->eta[m]=trimloss::Q(eps)/2;
   trimloss::SolOwner owner(s);require(SCIPcreateOrigSol(s,&owner.value,nullptr)==SCIP_OKAY,"radius sol");
   for(std::size_t j=0;j<point.size();++j)require(SCIPsetSolVal(s,owner.value,d.source->vars[j].var,point[j].convert_to<double>())==SCIP_OKAY,"radius point");
   SCIP_Bool ok=FALSE;require(SCIPcheckSolOrig(s,owner.value,&ok,FALSE,TRUE)==SCIP_OKAY&&ok,"native radius point accepted");
   require(!trimloss::adoption(s,owner.value,&d),"adoption integrality radius");
   // Keep all coordinates integral and within active bounds, but lose
   // covering production. The original-row check must independently reject.
   point=d.decoded->lift(search.witness);
   point[d.decoded->items.front().front()]=1;
   for(std::size_t j=0;j<point.size();++j)
      require(SCIPsetSolVal(s,owner.value,d.source->vars[j].var,point[j].convert_to<double>())==SCIP_OKAY,"noncovering adoption point");
   require(SCIPcheckSolOrig(s,owner.value,&ok,FALSE,TRUE)==SCIP_OKAY&&!ok,"original covering row rejects");
   require(!trimloss::adoption(s,owner.value,&d),"adoption original rows");
   SCIP_CALL_ABORT(SCIPfreeSol(s,&owner.value));d.certificate.reset();d.decoded.reset();d.source.reset();
   require(SCIPfree(&s)==SCIP_OKAY,"free radius test");
}
static bool adoption_checked = false;
static SCIP_DECL_RELAXEXEC(adoption_callback)
{
   *result = SCIP_DIDNOTRUN;
   *lowerbound = -SCIPinfinity(scip);
   if (adoption_checked)
      return SCIP_OKAY;
   try
   {
      auto *d = static_cast<trimloss::Data *>(scip->set->trimlosscellsplugin);
      // The library registers its own copy of the check, so match the data.
      bool registered = false;
      for (int i = 0; i < scip->set->nadoptionchecks; ++i)
         registered = registered || scip->set->adoptiondata[i] == d;
      require(d && d->published && registered, "persistent acceptance hook");
      // The check is also enforced: a refused node solution branches or keeps the node open instead of closing it.
      require(SCIPconshdlrGetNConss(SCIPfindConshdlr(scip, "adoption")) == 1, "enforced acceptance hook");
      {
         trimloss::SolOwner owner(scip);
         require(SCIPcreateOrigSol(scip, &owner.value, nullptr) == SCIP_OKAY, "unchecked fixture");
         for (std::size_t i = 0; i < d->point.size(); ++i)
            require(SCIPsetSolVal(scip, owner.value, d->source->vars[i].var,
                                  d->point[i].convert_to<double>()) == SCIP_OKAY,
                    "original lift");
         bool eliminated = false, improved = false;
         for (std::size_t i = 0; i < d->source->vars.size(); ++i)
         {
            SCIP_VAR *t = nullptr;
            require(SCIPgetTransformedVar(scip, d->source->vars[i].var, &t) == SCIP_OKAY, "transformed map");
            if (!eliminated && d->source->vars[i].binary && SCIPvarGetStatus(t) == SCIP_VARSTATUS_MULTAGGR)
            {
               require(SCIPsetSolVal(scip, owner.value, d->source->vars[i].var, -1) == SCIP_OKAY,
                       "eliminated bound violation");
               eliminated = true;
            }
            if (!improved && trimloss::get(d->source->objective, static_cast<int>(i)) > 0 && d->point[i] > 0)
            {
               require(SCIPsetSolVal(scip, owner.value, d->source->vars[i].var, -1) == SCIP_OKAY,
                       "improved unchecked objective");
               improved = true;
            }
         }
         require(eliminated && improved, "binary aggregation fixture");
         require(!trimloss::adoption(scip, owner.value, d), "original restrictions survive aggregation");
         SCIP_Bool stored = FALSE;
         require(SCIPaddSol(scip, owner.value, &stored) == SCIP_OKAY && !stored,
                 "unchecked adoption is guarded");
      }
      {
         // A covered later incumbent below the published floor is reported
         // as a contract failure (and the solve is interrupted).
         trimloss::SolOwner owner(scip);
         require(SCIPcreateOrigSol(scip, &owner.value, nullptr) == SCIP_OKAY, "later fixture");
         for (std::size_t i = 0; i < d->point.size(); ++i)
            require(SCIPsetSolVal(scip, owner.value, d->source->vars[i].var,
                                  d->point[i].convert_to<double>()) == SCIP_OKAY,
                    "later witness");
         auto saved = d->safe;
         int before = d->failures;
         d->safe = trimloss::Q(SCIPgetSolOrigObj(scip, owner.value)) + 1;
         require(trimloss::reportBelowFloor(scip, owner.value, *d) && d->failures == before + 1,
                 "covered later incumbent below the floor is reported");
         d->safe = trimloss::Q(SCIPgetSolOrigObj(scip, owner.value));
         require(!trimloss::reportBelowFloor(scip, owner.value, *d), "incumbent at the floor is not reported");
         d->safe = saved;
      }
      int restartlimit = -1;
      require(SCIPgetIntParam(scip, "presolving/maxrestarts", &restartlimit) == SCIP_OKAY &&
                  restartlimit == 0,
              "certified map stays fixed");
      adoption_checked = true;
      SCIPinterruptSolve(scip);
   }
   catch (const std::exception &e)
   {
      std::cerr << e.what() << "\n";
      return SCIP_ERROR;
   }
   return SCIP_OKAY;
}
template <class T> static std::string array(const T &items)
{
   std::ostringstream out;
   out << '[';
   bool first = true;
   for (auto x : items)
   {
      if (!first)
         out << ',';
      first = false;
      out << x;
   }
   return out.str() + ']';
}
int main(int argc, char **argv)
{
   SCIP *scip = nullptr;
   if (SCIPcreate(&scip) != SCIP_OKAY || SCIPincludeDefaultPlugins(scip) != SCIP_OKAY)
      return 2;
   SCIPsetMessagehdlrQuiet(scip, TRUE);
   int exitcode = 0;
   try
   {
      if (argc == 2 && std::string(argv[1]) == "--selftest")
      {
         {
            trimloss::Budget platformbudget(60);
            trimloss::checkPlatform(platformbudget);
            int rounding = std::fegetround();
            require(std::fesetround(FE_DOWNWARD) == 0, "change rounding");
            bool refused = false;
            try
            {
               trimloss::checkPlatform(platformbudget);
            }
            catch (const trimloss::Refusal &)
            {
               refused = true;
            }
            require(std::fesetround(rounding) == 0 && refused, "rounding refusal and restore");
         }
         for (trimloss::Q q : {trimloss::Q(1) / trimloss::Q(trimloss::Z(1) << 1500),
                               trimloss::Q(trimloss::Z(1) << 1500), trimloss::Q(2)})
         {
            auto lo = trimloss::sqrtdown(q), hi = trimloss::sqrtup(q);
            require(lo * lo <= q && hi * hi > q && hi <= lo * (1 + trimloss::Q(1) / trimloss::Q(trimloss::Z(1) << 60)),
                    "bounded rational root enclosure");
         }
         for(auto guard:{"grid identity","unpaired affine use","duplicate slot term","heterogeneous patterns","noninteger local row","row acceptance margin","unowned variable","shared activation","cap fee order"}) guard_refusal(guard);
         encoded_guard("fractional image bound"); encoded_guard("fractional image bound",true);
         encoded_guard("unmatched affine use"); prepaid_checks(); upper_link_poll_test();
         adoption_radius_test(); map_allowance_test(); aggregation_guard_test();
         accepted_fractional_reproducers();
         acceptance_test(false);
         acceptance_test(true);
         acceptance_test(false, true);
         acceptance_test(true, true);
         zero_side_acceptance_test();
         stored_duplicate_refusal();
         std::cout << "native acceptance tests passed\n";
         require(SCIPfree(&scip) == SCIP_OKAY, "free");
         return 0;
      }
      require(argc == 3, "usage: trimlosscells-test --scan|--test FILE.nl");
      require(SCIPreadProb(scip, argv[2], nullptr) == SCIP_OKAY, "read");
      if (std::string(argv[1]) == "--publication")
      {
         SCIPsetMessagehdlrQuiet(scip,FALSE);
         require(SCIPsetBoolParam(scip,"presolving/trimlosscells/enabled",TRUE)==SCIP_OKAY,"enable publication");
         require(SCIPsetRealParam(scip,"limits/time",60)==SCIP_OKAY,"publication time");
         require(SCIPpresolve(scip)==SCIP_OKAY,"publication presolve");
         auto *data=static_cast<trimloss::Data*>(scip->set->trimlosscellsplugin);
         require(data && data->search && !data->point.empty(),"publication certificate");
         // Exercise a witness-free publication at default objective scaling.
         // An incumbent at z would let SCIP immediately cut off the root and
         // report the incumbent as its dual, hiding the bound just submitted.
         data->point.clear();
         observe_publication=true;
         require(SCIPsolve(scip)==SCIP_OKAY && publication_seen,"default-scaling publication observed");
         observe_publication=false;
         require(SCIPfree(&scip)==SCIP_OKAY,"free publication fixture");
         return 0;
      }
      if (std::string(argv[1]) == "--publication-incumbent")
      {
         // A stored incumbent below the floor refuses publication. Store the
         // exact witness, then raise the proved bound above its value.
         SCIPsetMessagehdlrQuiet(scip,FALSE);
         require(SCIPsetBoolParam(scip,"presolving/trimlosscells/enabled",TRUE)==SCIP_OKAY,"enable guard");
         require(SCIPsetRealParam(scip,"limits/time",60)==SCIP_OKAY,"guard time");
         require(SCIPpresolve(scip)==SCIP_OKAY,"guard presolve");
         auto *data=static_cast<trimloss::Data*>(scip->set->trimlosscellsplugin);
         require(data && data->search && !data->point.empty(),"guard certificate");
         SCIP_SOL *sol=nullptr; SCIP_Bool stored=FALSE;
         require(SCIPcreateOrigSol(scip,&sol,nullptr)==SCIP_OKAY,"guard witness");
         for (std::size_t i=0;i<data->point.size();++i)
            require(SCIPsetSolVal(scip,sol,data->source->vars[i].var,data->point[i].convert_to<double>())==SCIP_OKAY,"guard point");
         require(SCIPtrySolFree(scip,&sol,FALSE,FALSE,TRUE,TRUE,TRUE,&stored)==SCIP_OKAY && stored,"guard incumbent stored");
         data->point.clear();
         data->search->bound+=1000;
         observe_publication=true;
         require(SCIPsolve(scip)==SCIP_OKAY && !publication_seen,"incumbent below the floor refuses publication");
         observe_publication=false;
         require(SCIPfree(&scip)==SCIP_OKAY,"free guard fixture");
         std::cout << "incumbent guard test passed\n";
         return 0;
      }
      if (std::string(argv[1]) == "--adoption")
      {
         SCIPsetMessagehdlrQuiet(scip,FALSE);
         require(SCIPsetBoolParam(scip, "presolving/trimlosscells/enabled", TRUE) == SCIP_OKAY, "enable");
         require(SCIPsetRealParam(scip, "limits/time", 60) == SCIP_OKAY, "limit");
         require(SCIPsetBoolParam(scip, "misc/scaleobj", FALSE) == SCIP_OKAY, "open-gap fixture");
         // Nonidentity transport keeps this a continuing, paid-bound test.
         require(SCIPaddOrigObjoffset(scip, 1.0) == SCIP_OKAY, "paid objective offset");
         int savedrestart = -1;
         require(SCIPgetIntParam(scip, "presolving/maxrestarts", &savedrestart) == SCIP_OKAY,
                 "saved restart setting");
         SCIP_RELAX *relax = nullptr;
         require(SCIPincludeRelaxBasic(scip, &relax, "adoptiontest", "test callback", 1000000, 1,
                                       adoption_callback, nullptr) == SCIP_OKAY,
                 "callback");
         require(SCIPsolve(scip) == SCIP_OKAY && adoption_checked, "adoption callback ran");
         require(SCIPfreeTransform(scip) == SCIP_OKAY, "reset proof");
         int restoredrestart = -1;
         require(SCIPgetIntParam(scip, "presolving/maxrestarts", &restoredrestart) == SCIP_OKAY &&
                     restoredrestart == savedrestart,
                 "restore restart setting");
         require(SCIPfree(&scip) == SCIP_OKAY, "free");
         std::cout << "aggregated binary and unchecked adoption tests passed\n";
         return 0;
      }
      // Perturb a whole roll-cost class, retaining the admitted structure.
      // The two independent coefficients defeat bounded integral scaling.
      bool nonintegral = std::string(argv[1]) == "--test-nonintegral";
      bool better = std::string(argv[1]) == "--better-incumbent";
      bool reserved = std::string(argv[1]) == "--completion-reserve";
      bool stop = std::string(argv[1]) == "--solution-limit";
      bool completion = std::string(argv[1]) == "--completion" || better || reserved || stop;
      if (nonintegral || completion)
         for (int i = 0; i < SCIPgetNOrigVars(scip); ++i)
         {
            auto *v = SCIPgetOrigVars(scip)[i];
            if (SCIPvarGetObj(v) == 1.0)
               require(SCIPchgVarObj(scip, v, std::sqrt(2.0)) == SCIP_OKAY, "nonintegral roll cost");
         }
      if (completion)
      {
         using trimloss::Q;
         SCIPsetMessagehdlrQuiet(scip, FALSE);
         require(SCIPsetBoolParam(scip, "presolving/trimlosscells/enabled", TRUE) == SCIP_OKAY, "enable");
         require(SCIPsetRealParam(scip, "limits/time", 60) == SCIP_OKAY, "time");
         require(SCIPsetLongintParam(scip, "limits/nodes", 2) == SCIP_OKAY, "nodes");
         require(SCIPpresolve(scip) == SCIP_OKAY, "presolve");
         auto *d = static_cast<trimloss::Data *>(scip->set->trimlosscellsplugin);
         require(d && d->search && !d->point.empty() && !SCIPisObjIntegral(scip), "nonintegral proof");
         const Q m = d->search->bound;
         if (stop)
         {
            require(SCIPgetNSols(scip) == 0 && SCIPsetIntParam(scip, "limits/solutions", 1) == SCIP_OKAY,
                    "stop on the first witness");
            observe_publication = true;
            require(SCIPsolve(scip) == SCIP_OKAY && SCIPgetStatus(scip) == SCIP_STATUS_SOLLIMIT &&
                    !publication_seen && !d->published, "no publication after solution limit");
            require(SCIPgetNSols(scip) == 1 && trimloss::absq(Q(SCIPgetPrimalbound(scip)) - m) <= Q(1) / 1000000000,
                    "witness retained at solution limit");
            require(SCIPfree(&scip) == SCIP_OKAY, "free solution limit");
            return 0;
         }
         if (better)
         {
            // Lower one positive activation fee within integrality tolerance.
            // All used patterns here have multiplicity strictly below the cap.
            SCIP_SOL *sol = nullptr;
            SCIP_Bool stored = FALSE;
            require(SCIPcreateOrigSol(scip, &sol, nullptr) == SCIP_OKAY, "incumbent");
            bool changed = false;
            for (std::size_t i = 0; i < d->point.size(); ++i)
            {
               auto &v = d->source->vars[i];
               double x = d->point[i].convert_to<double>();
               if (!changed && v.binary && x == 1 && SCIPvarGetObj(v.var) > 0)
               {
                  x -= SCIPfeastol(scip) / 2;
                  changed = true;
               }
               require(SCIPsetSolVal(scip, sol, v.var, x) == SCIP_OKAY, "incumbent coordinate");
            }
            require(SCIPtrySolFree(scip, &sol, FALSE, TRUE, TRUE, TRUE, TRUE, &stored) == SCIP_OKAY && stored,
                    "near-integer incumbent accepted");
            const Q value(SCIPgetSolOrigObj(scip, SCIPgetBestSol(scip)));
            require(m - d->certificate->delta < value && value < m - Q(1) / 1000000000, "inside paid interval");
         }
         if (reserved)
         {
            // Enter the root with only publication time left, without sleeping.
            d->budget->spent = 0.9 * d->budget->share;
         }
         observe_publication = better || reserved;
         require(SCIPsolve(scip) == SCIP_OKAY && d->published, "root publication");
         if (better || reserved)
            require(publication_seen && !d->exact && Q(d->internal) < Q(SCIPgetPrimalbound(scip)),
                    "paid publication keeps the interval open");
         else
         {
            require(d->exact && SCIPgetStatus(scip) == SCIP_STATUS_OPTIMAL && SCIPgetNNodes(scip) == 1 &&
                    SCIPgetNLPIterations(scip) == 0, "cut off before the root LP");
            require(SCIPgetDualbound(scip) == SCIPgetPrimalbound(scip) &&
                    trimloss::absq(Q(SCIPgetPrimalbound(scip)) - m) <= Q(1) / 1000000000,
                    "reported optimum within precision");
         }
         require(SCIPfree(&scip) == SCIP_OKAY, "free completion");
         return 0;
      }
      require(SCIPtransformProb(scip) == SCIP_OKAY, "transform");
      trimloss::Budget budget(60);
      trimloss::Source source(scip, budget);
      trimloss::Decoded decoded(source);
      trimloss::Certificate certificate(decoded);
      if (std::string(argv[1]) == "--test" || nonintegral)
      {
         require(trimloss::Q(0.1) * 10 != 1, "stored dyadic exactness");
         refusal_tests(decoded);
         trimloss::Search search(decoded);
         require(!search.witness.empty(), "complete search witness");
         if (std::string(argv[2]).find("tls12.nl") != std::string::npos)
         {
            auto savedbudget = budget;
            budget.work = 10000000000ULL - 1000000;
            budget.reserve = 0;
            trimloss::Search partial(decoded);
            require(partial.witness.empty() && partial.verdicts.empty() && partial.bound == search.bound,
                    "witness-free active cell preserves only the safe floor");
            budget = savedbudget;
         }
         auto point = decoded.lift(search.witness);
         require(source.check(point) == search.bound, "exact original witness");
         trimloss::SolOwner owner(scip);
         require(SCIPcreateOrigSol(scip, &owner.value, nullptr) == SCIP_OKAY, "original solution");
         for (std::size_t i = 0; i < point.size(); ++i)
            require(SCIPsetSolVal(scip, owner.value, source.vars[i].var, point[i].convert_to<double>()) ==
                        SCIP_OKAY,
                    "set point");
         SCIP_Bool ok = FALSE;
         require(SCIPcheckSolOrig(scip, owner.value, &ok, FALSE, TRUE) == SCIP_OKAY && ok,
                 "native original witness");
         require(trimloss::Q(SCIPgetSolOrigObj(scip, owner.value)) >= search.bound - certificate.delta,
                 "native objective envelope");
         std::cout << "PROOF {\"cost\":\"" << search.bound << "\",\"delta\":\"" << certificate.delta
                   << "\",\"work\":" << budget.work << ",\"seconds\":" << budget.seconds() << ",\"point\":[";
         for (std::size_t i = 0; i < point.size(); ++i)
         {
            if (i)
               std::cout << ',';
            std::cout << '"' << point[i] << '"';
         }
         std::cout << "],\"names\":[";
         for (std::size_t i = 0; i < source.vars.size(); ++i)
         {
            if (i)
               std::cout << ',';
            std::cout << '"' << SCIPvarGetName(source.vars[i].var) << '"';
         }
         std::cout << "],\"verdicts\":[";
         bool first = true;
         for (auto v : search.verdicts)
         {
            if (!first)
               std::cout << ',';
            first = false;
            std::cout << '[' << std::get<0>(v) << ',' << std::get<1>(v) << ','
                      << (std::get<2>(v) ? "true" : "false") << ']';
         }
         std::cout << "]}\n";
         // Every original row, bound and type is checked independently again
         // after deliberately corrupting a lifted coordinate.
         point[decoded.ms.front()] = source.vars[decoded.ms.front()].ub + 1;
         bool refused = false;
         try
         {
            (void)source.check(point);
         }
         catch (const trimloss::Refusal &)
         {
            refused = true;
         }
         require(refused, "corrupt lift refusal");
         auto saved = source.vars[decoded.ms.front()].ub;
         source.vars[decoded.ms.front()].ub = 0;
         refused = false;
         try
         {
            trimloss::Decoded bad(source);
         }
         catch (const trimloss::Refusal &)
         {
            refused = true;
         }
         source.vars[decoded.ms.front()].ub = saved;
         require(refused, "declared cap refusal");
         trimloss::Budget cancelled(0);
         refused = false;
         try
         {
            cancelled.charge();
         }
         catch (const trimloss::Limit &)
         {
            refused = true;
         }
         require(refused, "time refusal");
         if (std::string(argv[2]).find("tln2.nl") != std::string::npos)
         {
            auto toy = decoded;
            labelled_oracle(toy);
         }
      }
      std::cout << "SCAN {\"accepted\":true,\"caps\":" << array(decoded.caps)
                << ",\"patterns\":" << decoded.patterns.size() << ",\"work\":" << budget.work
                << ",\"weights\":" << array(decoded.weights) << ",\"demand\":" << array(decoded.demand)
                << ",\"width\":" << decoded.width << ",\"knife\":" << decoded.knife
                << ",\"pattern_vectors\":[";
      for (std::size_t i = 0; i < decoded.patterns.size(); ++i)
         std::cout << (i ? "," : "") << array(decoded.patterns[i]);
      std::cout << "],\"content_domains\":[";
      for (std::size_t i = 0; i < decoded.items.size(); ++i)
      {
         std::cout << (i ? ",[" : "[");
         for (std::size_t j = 0; j < decoded.ms.size(); ++j)
         {
            trimloss::V values;
            for (auto &entry : decoded.counts.at(decoded.items[i][j]).domain)
               values.push_back(entry.first);
            std::cout << (j ? "," : "") << array(values);
         }
         std::cout << ']';
      }
      std::cout << "]}\n";
   }
   catch (const std::exception &e)
   {
      if (argc > 1 && std::string(argv[1]) != "--scan")
         exitcode = 1;
      std::string message = e.what();
      for (char &c : message)
         if (c == '"' || c == '\\' || c == '\n')
            c = ' ';
      std::cout << "SCAN {\"accepted\":false,\"reason\":\"" << message << "\"}\n";
   }
   if (SCIPfree(&scip) != SCIP_OKAY)
      return 2;
   return exitcode;
}
