/* Standalone feature driver for linking against the pinned baseline objects. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/presol_onoffhull.h"
int main(int argc,char** argv) {
 SCIP* scip=nullptr;SCIP_RETCODE rc=SCIPcreate(&scip);
 if(rc==SCIP_OKAY)rc=SCIPincludeDefaultPlugins(scip);
 if(rc==SCIP_OKAY)rc=SCIPincludePresolOnOffHull(scip);
 if(rc==SCIP_OKAY)rc=SCIPprocessShellArguments(scip,argc,argv,"scip.set");
 SCIP_RETCODE fr=SCIPfree(&scip);return rc==SCIP_OKAY&&fr==SCIP_OKAY?0:1;
}
