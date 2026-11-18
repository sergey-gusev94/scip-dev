/* Compile this same public-API probe against baseline and candidate libraries. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/pub_sepa.h"
#include <cstdio>
#include <cstring>
#include <stdexcept>
static void call(SCIP_RETCODE code){if(code!=SCIP_OKAY)throw std::runtime_error("SCIP API error");}
static void order(SCIP* s,const char* label)
{
   SCIP_SEPA** sep=SCIPgetSepas(s);std::printf("ORDER %s",label);
   for(int i=0;i<SCIPgetNSepas(s);++i)
      if(std::strcmp(SCIPsepaGetName(sep[i]),"frustratedcycles")!=0)std::printf(" %s:%d",SCIPsepaGetName(sep[i]),SCIPsepaGetPriority(sep[i]));
   std::printf("\n");
}
static void solve(SCIP* s)
{
   call(SCIPcreateProbBasic(s,"sort lifecycle"));SCIP_VAR* x=nullptr;
   call(SCIPcreateVarBasic(s,&x,"x",0,1,1,SCIP_VARTYPE_BINARY));call(SCIPaddVar(s,x));call(SCIPreleaseVar(s,&x));call(SCIPsolve(s));
}
int main(int argc,char** argv)
{
   try
   {
      SCIP* s=nullptr;call(SCIPcreate(&s));call(SCIPincludeDefaultPlugins(s));call(SCIPsetIntParam(s,"display/verblevel",0));
      if(SCIPfindSepa(s,"frustratedcycles"))call(SCIPsetBoolParam(s,"separating/frustratedcycles/enabled",argc>1 && std::strcmp(argv[1],"on")==0));
      order(s,"initial");order(s,"cached");solve(s);call(SCIPprintStatistics(s,nullptr));order(s,"statistics");
      call(SCIPfreeTransform(s));call(SCIPsolve(s));order(s,"resolve");call(SCIPfreeProb(s));order(s,"free");solve(s);order(s,"new_problem");
      call(SCIPsetSepaPriority(s,SCIPfindSepa(s,"cgmip"),123456));order(s,"public_priority");
      call(SCIPsetIntParam(s,"separating/gomory/priority",2000000));call(SCIPsetIntParam(s,"separating/mixing/priority",-49));order(s,"parameter_priority");
      call(SCIPprintStatistics(s,nullptr));order(s,"statistics_after_priority");call(SCIPfreeTransform(s));call(SCIPsolve(s));order(s,"resolve_after_priority");call(SCIPfree(&s));return 0;
   }catch(const std::exception& error){std::fprintf(stderr,"%s\n",error.what());return 1;}
}
