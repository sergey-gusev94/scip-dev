// Standalone tests and full-set census using the production recognizer.
// Build: see tests/packingfloors/README.md.
#include "scip/scipdefplugins.h"
#include "scip/event_packingfloors.cpp"
#include <cassert>
#include <fstream>
#include <iostream>
int main(int argc,char**argv){
   if(argc==1){Budget b(2000000);assert(window(1,0,2)<=2);assert(window(1,0,2)>1.999999);assert(window(1,1,2)<=std::sqrt(.75));assert(window(1,2,2)==0);assert(window(0,0,2)==0);assert(composition(5,1,0,b)<=4);assert(composition(5,1,0,b)>3.999999);std::cout<<"geometry tests passed\n";return 0;}
   SCIP*s=nullptr;if(SCIPcreate(&s)!=SCIP_OKAY)return 1;SCIPincludeDefaultPlugins(s);SCIPsetIntParam(s,"display/verblevel",0);
   if(std::string(argv[1])=="scan"){
      std::ifstream names(argv[2]);std::string name;while(std::getline(names,name)){if(name.empty()||name[0]=='#')continue;try{std::string path=std::string(argv[3])+"/"+name+".nl";if(SCIPreadProb(s,path.c_str(),nullptr)!=SCIP_OKAY)throw Refuse();Reader rd(s);std::vector<Row>rows;for(int i=0;i<SCIPgetNOrigConss(s);++i){try{rows.push_back(rd.row(SCIPgetOrigConss(s)[i]));}catch(Refuse&){if(rd.budget.left<0)throw;}}auto blocks=recognize(rd,rows);std::cout<<name<<" "<<blocks.size()<<"\n"<<std::flush;}catch(Refuse&){std::cout<<name<<" 0 refused\n"<<std::flush;}SCIPfreeProb(s);}SCIPfree(&s);return 0;
   }
   if(!SCIPfindEventhdlr(s,"packingfloors"))SCIPincludeEventhdlrPackingfloors(s);
   SCIPsetBoolParam(s,"constraints/packingfloors/enabled",atoi(argv[2]));SCIPsetLongintParam(s,"limits/nodes",atoll(argv[3]));SCIPsetRealParam(s,"limits/time",atof(argv[4]));
   SCIPsetIntParam(s,"display/verblevel",4);if(SCIPreadProb(s,argv[1],nullptr)!=SCIP_OKAY)return 1;if(SCIPsolve(s)!=SCIP_OKAY)return 1;std::cout<<"RESULT "<<SCIPgetStatus(s)<<" "<<SCIPgetPrimalbound(s)<<" "<<SCIPgetDualbound(s)<<" "<<SCIPgetNNodes(s)<<" "<<SCIPgetNLPIterations(s)<<"\n";SCIPfree(&s);return 0;
}
