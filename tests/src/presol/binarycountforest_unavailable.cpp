/* Licensed under the Apache License, Version 2.0. */
/* Exercise the actual unavailable branch, without claiming a no-Boost rebuild. */
#include "scip/scip.h"
#undef SCIP_WITH_BINARYCOUNTFOREST
#define SCIPincludePresolBinarycountforest SCIPincludePresolBinarycountforestUnavailableTest
#include "scip/presol_binarycountforest.cpp"
#include <cstdio>
#include <cstdlib>
#define CHECK(x) do { if(!(x)) std::abort(); } while(0)
int main()
{
   SCIP* s; SCIP_Bool enabled;
   CHECK(SCIPcreate(&s)==SCIP_OKAY);
   CHECK(SCIPincludePresolBinarycountforestUnavailableTest(s)==SCIP_OKAY);
   CHECK(SCIPgetBoolParam(s,"presolving/binarycountforest/enabled",&enabled)==SCIP_OKAY && !enabled);
   CHECK(SCIPsetBoolParam(s,"presolving/binarycountforest/enabled",TRUE)==SCIP_INVALIDCALL);
   CHECK(SCIPgetBoolParam(s,"presolving/binarycountforest/enabled",&enabled)==SCIP_OKAY && !enabled);
   CHECK(SCIPfree(&s)==SCIP_OKAY);
   std::puts("PASS unavailable branch rejects enable and resets default OFF");
}
