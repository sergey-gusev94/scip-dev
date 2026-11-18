/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */

/**@file   solution_adoption.c
 * @brief  checks that every solution must pass before SCIP stores it
 */

#include "scip/solution_adoption.h"
#include "scip/scip.h"
#include "scip/struct_scip.h"
#include "scip/struct_set.h"

SCIP_Bool SCIPaddAdoptionCheck(
   SCIP*                 scip,
   SCIP_ADOPTIONCHECK    check,
   void*                 data
   )
{
   SCIP_SET* set = scip->set;
   int i;

   assert(check != NULL);
   for( i = 0; i < set->nadoptionchecks; ++i )
      if( set->adoptionchecks[i] == check && set->adoptiondata[i] == data )
         return TRUE;
   if( set->nadoptionchecks == SCIP_MAXADOPTIONCHECKS )
      return FALSE;
   set->adoptionchecks[set->nadoptionchecks] = check;
   set->adoptiondata[set->nadoptionchecks] = data;
   ++set->nadoptionchecks;
   return TRUE;
}

void SCIPremoveAdoptionCheck(
   SCIP*                 scip,
   SCIP_ADOPTIONCHECK    check,
   void*                 data
   )
{
   SCIP_SET* set = scip->set;
   int i;
   int j;

   for( i = 0; i < set->nadoptionchecks; ++i )
   {
      if( set->adoptionchecks[i] != check || set->adoptiondata[i] != data )
         continue;
      for( j = i + 1; j < set->nadoptionchecks; ++j )
      {
         set->adoptionchecks[j - 1] = set->adoptionchecks[j];
         set->adoptiondata[j - 1] = set->adoptiondata[j];
      }
      --set->nadoptionchecks;
      return;
   }
}

SCIP_Bool SCIPsetAdoptionChecksPass(
   SCIP_SET*             set,
   SCIP_SOL*             sol
   )
{
   int i;

   for( i = 0; i < set->nadoptionchecks; ++i )
      if( !set->adoptionchecks[i](set->scip, sol, set->adoptiondata[i]) )
         return FALSE;
   return TRUE;
}

SCIP_Bool SCIPadoptionAcceptedByOriginal(
   SCIP*                 scip,
   SCIP_SOL*             sol,
   SCIP_Real             feastol,
   SCIP_Bool             allowrelmaxabs
   )
{
   SCIP_Bool relmaxabs = TRUE;
   SCIP_Bool feasible = FALSE;

   if( !(SCIPfeastol(scip) <= feastol) )
      return FALSE;
   if( SCIPgetBoolParam(scip, "constraints/linear/checkrelmaxabs", &relmaxabs) != SCIP_OKAY
      || (relmaxabs && !allowrelmaxabs) )
      return FALSE;
   if( SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE) != SCIP_OKAY )
      return FALSE;
   return feasible;
}
