/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#ifdef NDEBUG
#undef NDEBUG
#endif
#include "fixture.hpp"
#include "scip/pub_event.h"

static bool revokePermission;
static int submissions;

static SCIP_DECL_EVENTEXEC(witnessStored)
{
   assert(SCIPeventGetType(event) & SCIP_EVENTTYPE_BESTSOLFOUND);
   assert(SCIPallowWeakDualReds(scip));
   ++submissions;
   if (revokePermission)
      SCIP_CALL(SCIPsetBoolParam(scip, "misc/allowweakdualreds", FALSE));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT(catchSubmission)
{
   SCIP_CALL(SCIPcatchEvent(scip, SCIP_EVENTTYPE_BESTSOLFOUND, eventhdlr, nullptr, nullptr));
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT(dropSubmission)
{
   SCIP_CALL(SCIPdropEvent(scip, SCIP_EVENTTYPE_BESTSOLFOUND, eventhdlr, nullptr, -1));
   return SCIP_OKAY;
}
static void check(bool levels, bool maximize, bool revoke)
{
   LevelFixture model(maximize, "", 0, 0, levels ? 128 : 8);
   CALL(SCIPsetBoolParam(model.scip, "presolving/booleanlowreach/levels", levels));
   SCIP_EVENTHDLR *handler = nullptr;
   CALL(SCIPincludeEventhdlrBasic(model.scip, &handler, "revokeweakdual",
      "change permission during native witness submission", witnessStored, nullptr));
   CALL(SCIPsetEventhdlrInit(model.scip, handler, catchSubmission));
   CALL(SCIPsetEventhdlrExit(model.scip, handler, dropSubmission));
   revokePermission = revoke;
   submissions = 0;
   assert(SCIPallowWeakDualReds(model.scip));
   model.run();
   // The real route must submit its checked witness; a structurally refused
   // test would not exercise the permission change at publication.
   assert(submissions == 1 && SCIPgetBestSol(model.scip) != nullptr);
   assert(bool(SCIPallowWeakDualReds(model.scip)) == !revoke);
   const char *owner = levels ? "booleanlowreachlevels" : "booleanlowreach";
   assert(SCIPpresolGetNChgBds(SCIPfindPresol(model.scip, owner)) == (revoke ? 0 : 1));
   if (revoke)
      assert(SCIPisInfinity(model.scip, -model.lower) && SCIPisInfinity(model.scip, model.upper));
   else
   {
      const int optimum = levels ? 127 : 7;
      assert(maximize ? model.upper == optimum : model.lower == -optimum);
   }
}
int main()
{
   for (bool levels : {false, true})
      for (bool maximize : {false, true})
         for (bool revoke : {false, true})
            check(levels, maximize, revoke);
}
