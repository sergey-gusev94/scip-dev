/** Regression for scipopt/scip#266: integer exponents outside the int range. */
#include "scip/scip.h"
#include "scip/scipdefplugins.h"
#include "scip/intervalarith.h"
#include "include/scip_test.h"

Test(largeexponent, intervals)
{
   SCIP_Real exponents[] = {2147483648.0, 2147483649.0, -2147483648.0, -2147483649.0};
   SCIP_INTERVAL domains[] = {{-1.0, -0.5}, {-0.5, 0.5}, {-2.0, 1.0}};
   int i;
   int j;
   for( i = 0; i < 4; ++i )
      for( j = 0; j < 3; ++j )
      {
         SCIP_INTERVAL result;
         SCIPintervalPowerScalar(1e20, &result, domains[j], exponents[i]);
         cr_assert_leq(result.inf, result.sup);
         if( j == 0 )
         {
            SCIP_Real atminusone = i % 2 == 0 ? 1.0 : -1.0;
            cr_expect_leq(result.inf, atminusone);
            cr_expect_geq(result.sup, atminusone);
         }
         if( j == 1 && i < 2 )
         {
            cr_expect_leq(result.inf, 0.0);
            cr_expect_lt(result.sup, 1e-10);
         }
      }
}

static void checkModel(const char* model)
{
   SCIP* scip;
   SCIP_CALL( SCIPcreate(&scip) );
   SCIP_CALL( SCIPincludeDefaultPlugins(scip) );
   SCIP_CALL( SCIPsetIntParam(scip, "display/verblevel", 0) );
   SCIP_CALL( SCIPreadProb(scip, model, NULL) );
   SCIP_CALL( SCIPsolve(scip) );
   cr_expect_eq(SCIPgetStatus(scip), SCIP_STATUS_OPTIMAL);
   cr_expect_float_eq(SCIPgetPrimalbound(scip), -1.0, 1e-6);
   SCIP_CALL( SCIPfree(&scip) );
}

Test(largeexponent, upstream_model) { checkModel("src/scip/big-exponent.cip"); }
Test(largeexponent, inverse_model) { checkModel("src/scip/inverse-big-exponent.cip"); }

Test(largeexponent, inverse_intervals)
{
   SCIP_Real exponents[] = {2147483648.0, 2147483649.0, -2147483648.0, -2147483649.0};
   SCIP_INTERVAL domain = {-2.0, -0.5};
   int i;
   int negative;
   for( i = 0; i < 4; ++i )
      for( negative = 0; negative < 2; ++negative )
      {
         SCIP_INTERVAL image;
         SCIP_INTERVAL result;
         SCIPintervalSetBounds(&image, negative ? -1.0 : 0.5, negative ? -0.5 : 1.0);
         SCIPintervalPowerScalarInverse(1e20, &result, domain, exponents[i], image);
         if( negative == i % 2 )
         {
            cr_expect_not(SCIPintervalIsEmpty(1e20, result));
            cr_expect_leq(result.inf, -1.0);
            cr_expect_geq(result.sup, -1.0);
         }
         else
            cr_expect(SCIPintervalIsEmpty(1e20, result));
      }
}
