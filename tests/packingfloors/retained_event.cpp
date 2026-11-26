// Exercise the registered production callback, not the included private copy.
#include "scip/event_packingfloors.h"
#define SCIPincludeEventhdlrPackingfloors testIncludeEventhdlrPackingfloors
#define SCIPpackingfloorsIsBuiltin testPackingfloorsIsBuiltin
#define SCIPpackingfloorsCaptured testPackingfloorsCaptured
#include "scip/event_packingfloors.cpp"
#undef SCIPincludeEventhdlrPackingfloors
#undef SCIPpackingfloorsIsBuiltin
#undef SCIPpackingfloorsCaptured
#include "synthetic.hpp"
#include <iostream>

struct RetainedEventCheck
{
   bool enabled;
   int filter = -1;
   int roots = 0;
   int captureleft = 0;
   SCIP_VAR* carrier = nullptr;
   double lower = 0;
   double upper = 0;
};

static SCIP_DECL_EVENTEXEC(checkRetainedEvent)
{
   auto* probe = reinterpret_cast<RetainedEventCheck*>(SCIPeventhdlrGetData(eventhdlr));
   assert(SCIPgetDepth(scip) == 0);
   auto* state = reinterpret_cast<Data*>(SCIPeventhdlrGetData(SCIPfindEventhdlr(scip, "packingfloors")));
   assert(!state->blocks.empty() && state->filter >= 0);
   if(probe->enabled)
   {
      assert(state->done);
      assert(SCIPvarGetLbGlobal(probe->carrier) > 2.5);
      assert(SCIPvarGetLbGlobal(probe->carrier) > probe->lower);
      assert(SCIPvarGetLbGlobal(probe->carrier) <= 4 - 1.25);
   }
   else
   {
      assert(!state->done);
      assert(state->reader->budget.left == probe->captureleft);
      assert(SCIPvarGetLbGlobal(probe->carrier) == probe->lower);
      assert(SCIPvarGetUbGlobal(probe->carrier) == probe->upper);
   }
   ++probe->roots;
   SCIP_CALL(SCIPinterruptSolve(scip));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT(catchRetainedEvent)
{
   auto* probe = reinterpret_cast<RetainedEventCheck*>(SCIPeventhdlrGetData(eventhdlr));
   SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, &probe->filter));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(dropRetainedEvent)
{
   auto* probe = reinterpret_cast<RetainedEventCheck*>(SCIPeventhdlrGetData(eventhdlr));
   SCIP_CALL(SCIPdropEvent(scip, SCIP_EVENTTYPE_NODEFOCUSED, eventhdlr, nullptr, probe->filter));
   return SCIP_OKAY;
}
int main()
{
   for(bool enabled : {false, true})
   {
      SCIP* scip = synthetic("ordinary");
      RetainedEventCheck probe{enabled};
      SCIP_EVENTHDLR* observer = nullptr;
      SCIP_CALL_ABORT(SCIPincludeEventhdlrBasic(scip, &observer, "retained-packing-check",
         "observe the production root event", checkRetainedEvent,
         reinterpret_cast<SCIP_EVENTHDLRDATA*>(&probe)));
      SCIP_CALL_ABORT(SCIPsetEventhdlrInit(scip, observer, catchRetainedEvent));
      SCIP_CALL_ABORT(SCIPsetEventhdlrExit(scip, observer, dropRetainedEvent));
      SCIP_CALL_ABORT(SCIPtransformProb(scip));
      auto* state = reinterpret_cast<Data*>(SCIPeventhdlrGetData(SCIPfindEventhdlr(scip, "packingfloors")));
      assert(!state->blocks.empty() && state->filter >= 0 && !state->done);
      probe.captureleft = state->reader->budget.left;
      SCIP_CALL_ABORT(SCIPgetTransformedVar(scip, state->reader->vars[state->blocks[0].carrier], &probe.carrier));
      probe.lower = SCIPvarGetLbGlobal(probe.carrier);
      probe.upper = SCIPvarGetUbGlobal(probe.carrier);
      SCIP_CALL_ABORT(SCIPsetBoolParam(scip, "constraints/packingfloors/enabled", enabled));
      SCIP_CALL_ABORT(SCIPsolve(scip));
      assert(probe.roots == 1);
      SCIP_CALL_ABORT(SCIPfree(&scip));
   }
   std::cout << "retained packing subscription: disabled does no work; enabled control publishes\n";
}
