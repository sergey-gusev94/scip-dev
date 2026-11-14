/** Regression for scipopt/scip#281: this call must link against shared libscip. */
#include "scip/scip.h"
#include "include/scip_test.h"

Test(partialsols, exported_count)
{
   SCIP* scip;
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPcreateProbBasic(scip, "p") );
   cr_expect_eq(SCIPgetNPartialSols(scip), 0);
   SCIP_CALL( SCIPfree(&scip) );
}
