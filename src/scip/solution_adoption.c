/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */

/**@file   solution_adoption.c
 * @brief  checks that every solution must pass before SCIP stores it
 */

#include "scip/solution_adoption.h"
#include "scip/scip.h"
#include "scip/struct_scip.h"
#include "scip/struct_set.h"

/** adds the constraint that activates the adoption handler's enforcement in the transformed problem, if needed */
static
SCIP_Bool activateEnforcement(
   SCIP*                 scip
   )
{
   SCIP_CONSHDLR* conshdlr = SCIPfindConshdlr(scip, "adoption");
   SCIP_CONS* cons = NULL;

   if( conshdlr == NULL )
      return FALSE;
   if( SCIPconshdlrGetNConss(conshdlr) > 0 )
      return TRUE;
   if( SCIPcreateCons(scip, &cons, "adoption", conshdlr, NULL, FALSE, FALSE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE,
         FALSE, FALSE) != SCIP_OKAY )
      return FALSE;
   if( SCIPaddCons(scip, cons) != SCIP_OKAY )
   {
      (void)SCIPreleaseCons(scip, &cons);
      return FALSE;
   }
   return SCIPreleaseCons(scip, &cons) == SCIP_OKAY;
}

SCIP_Bool SCIPaddAdoptionCheck(
   SCIP*                 scip,
   SCIP_ADOPTIONCHECK    check,
   void*                 data
   )
{
   SCIP_SET* set = scip->set;
   SCIP_STAGE stage = SCIPgetStage(scip);
   int i;

   assert(check != NULL);
   /* the check must also be enforced, which needs the transformed problem */
   if( stage < SCIP_STAGE_TRANSFORMED || stage > SCIP_STAGE_SOLVING || !activateEnforcement(scip) )
      return FALSE;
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
   SCIP_STAGE stage = SCIPgetStage(scip);
   SCIP_VAR** vars;
   SCIP_Bool relmaxabs = TRUE;
   SCIP_Bool feasible = FALSE;
   int nvars;
   int i;

   /* SCIPcheckSolOrig is not available in these stages; no solution is stored in them while a check is
    * registered */
   if( stage < SCIP_STAGE_TRANSFORMED || stage > SCIP_STAGE_SOLVED )
      return FALSE;

   /* The tolerance premises belong to the certificate, not to the solution. If they changed after
    * registration, refusing solutions one by one could cut off nodes on a false basis: stop instead. */
   if( !(SCIPfeastol(scip) <= feastol) || SCIPgetBoolParam(scip, "constraints/linear/checkrelmaxabs", &relmaxabs)
      != SCIP_OKAY || (relmaxabs && !allowrelmaxabs) )
   {
      SCIPwarningMessage(scip, "adoption: acceptance tolerances changed after a certificate was registered; "
         "contract failure, stopping the solve\n");
      if( stage == SCIP_STAGE_SOLVING )
         (void)SCIPinterruptSolve(scip);
      return FALSE;
   }

   if( SCIPcheckSolOrig(scip, sol, &feasible, FALSE, TRUE) != SCIP_OKAY || !feasible )
      return FALSE;

   /* For a transformed solution, the integrality check inside SCIPcheckSolOrig takes the active transformed
    * variables, so an original integer variable that presolve aggregated is not checked: check it here, as
    * SCIP's integrality check does. */
   vars = SCIPgetOrigVars(scip);
   nvars = SCIPgetNOrigVars(scip);
   for( i = 0; i < nvars; ++i )
   {
      if( SCIPvarGetType(vars[i]) == SCIP_VARTYPE_CONTINUOUS )
         continue;
      if( !SCIPisFeasIntegral(scip, SCIPgetSolVal(scip, sol, vars[i])) )
         return FALSE;
   }
   return TRUE;
}

/*
 * constraint handler enforcing the registered checks
 */

#define CONSHDLR_NAME          "adoption"
#define CONSHDLR_DESC          "enforces the checks of features whose bounds cover only the original model's acceptance"
#define CONSHDLR_ENFOPRIORITY  -9999999 /**< after every other handler accepted the solution */
#define CONSHDLR_CHECKPRIORITY -9999999
#define CONSHDLR_EAGERFREQ     -1
#define CONSHDLR_NEEDSCONS     TRUE  /**< inactive, and invisible to gates that list rowless handlers, until a check is registered */

struct SCIP_ConshdlrData
{
   SCIP_Longint          nenforefusals;      /**< refused solutions in enforcement */
   SCIP_Longint          nunresolved;        /**< refusals no branching could separate */
};

/** runs the registered checks on the solution to enforce (NULL: the LP or pseudo solution) */
static
SCIP_RETCODE enforceAdoption(
   SCIP*                 scip,
   SCIP_CONSHDLR*        conshdlr,
   SCIP_SOL*             sol,
   SCIP_Bool             pseudo,
   SCIP_Bool             solinfeasible,
   SCIP_RESULT*          result
   )
{
   SCIP_CONSHDLRDATA* data = SCIPconshdlrGetData(conshdlr);
   SCIP_SOL* current = sol;
   SCIP_Bool accepted;

   *result = SCIP_FEASIBLE;
   if( scip->set->nadoptionchecks == 0 || solinfeasible )
      return SCIP_OKAY;
   if( current == NULL )
   {
      if( pseudo )
      {
         SCIP_CALL( SCIPcreatePseudoSol(scip, &current, NULL) );
      }
      else
      {
         SCIP_CALL( SCIPcreateLPSol(scip, &current, NULL) );
      }
   }
   accepted = SCIPsetAdoptionChecksPass(scip->set, current);
   if( sol == NULL )
   {
      SCIP_CALL( SCIPfreeSol(scip, &current) );
   }
   if( accepted )
      return SCIP_OKAY;

   ++data->nenforefusals;
   *result = SCIP_INFEASIBLE;
   if( SCIPgetNPseudoBranchCands(scip) == 0 && SCIPgetNContVars(scip) > 0 )
   {
      /* no branching separates the solution: stop with the node open */
      if( data->nunresolved++ == 0 )
         SCIPwarningMessage(scip, "adoption: a solution accepted by every other constraint handler fails a registered "
            "check and only continuous variables are unfixed; stopping the solve with the node open\n");
      SCIP_CALL( SCIPinterruptSolve(scip) );
   }
   return SCIP_OKAY;
}

static
SCIP_DECL_CONSENFOLP(consEnfolpAdoption)
{
   SCIP_CALL( enforceAdoption(scip, conshdlr, NULL, FALSE, solinfeasible, result) );
   return SCIP_OKAY;
}

static
SCIP_DECL_CONSENFOPS(consEnfopsAdoption)
{
   SCIP_CALL( enforceAdoption(scip, conshdlr, NULL, TRUE, solinfeasible, result) );
   return SCIP_OKAY;
}

static
SCIP_DECL_CONSENFORELAX(consEnforelaxAdoption)
{
   SCIP_CALL( enforceAdoption(scip, conshdlr, sol, FALSE, solinfeasible, result) );
   return SCIP_OKAY;
}

/** feasibility checks accept: storage is guarded in primal.c, and a check here would recurse through
 *  SCIPcheckSolOrig, which calls this handler on the original problem */
static
SCIP_DECL_CONSCHECK(consCheckAdoption)
{
   *result = SCIP_FEASIBLE;
   return SCIP_OKAY;
}

static
SCIP_DECL_CONSLOCK(consLockAdoption)
{
   return SCIP_OKAY;
}

/** sub-SCIPs need no copy: their solutions reach this SCIP through its own storage routes */
static
SCIP_DECL_CONSCOPY(consCopyAdoption)
{
   *cons = NULL;
   *valid = TRUE;
   return SCIP_OKAY;
}

static
SCIP_DECL_CONSHDLRCOPY(conshdlrCopyAdoption)
{
   SCIP_CALL( SCIPincludeConshdlrAdoption(scip) );
   *valid = TRUE;
   return SCIP_OKAY;
}

static
SCIP_DECL_CONSINIT(consInitAdoption)
{
   SCIP_CONSHDLRDATA* data = SCIPconshdlrGetData(conshdlr);

   data->nenforefusals = 0;
   data->nunresolved = 0;
   scip->set->nadoptionrefusals = 0;
   return SCIP_OKAY;
}

/** a restart may drop the activating constraint: restore it while checks are registered */
static
SCIP_DECL_CONSINITSOL(consInitsolAdoption)
{
   if( scip->set->nadoptionchecks > 0 && !activateEnforcement(scip) )
   {
      SCIPerrorMessage("adoption: cannot activate enforcement of the registered checks\n");
      return SCIP_ERROR;
   }
   return SCIP_OKAY;
}

static
SCIP_DECL_CONSEXITSOL(consExitsolAdoption)
{
   SCIP_CONSHDLRDATA* data = SCIPconshdlrGetData(conshdlr);

   if( scip->set->nadoptionchecks > 0 || scip->set->nadoptionrefusals > 0 || data->nenforefusals > 0 )
      SCIPinfoMessage(scip, NULL, "[adoption] checks=%d storage_refusals=%" SCIP_LONGINT_FORMAT
         " enforcement_refusals=%" SCIP_LONGINT_FORMAT " unresolved=%" SCIP_LONGINT_FORMAT "\n",
         scip->set->nadoptionchecks, scip->set->nadoptionrefusals, data->nenforefusals, data->nunresolved);
   return SCIP_OKAY;
}

static
SCIP_DECL_CONSFREE(consFreeAdoption)
{
   SCIP_CONSHDLRDATA* data = SCIPconshdlrGetData(conshdlr);

   SCIPfreeBlockMemory(scip, &data);
   SCIPconshdlrSetData(conshdlr, NULL);
   return SCIP_OKAY;
}

SCIP_RETCODE SCIPincludeConshdlrAdoption(
   SCIP*                 scip
   )
{
   SCIP_CONSHDLRDATA* data;
   SCIP_CONSHDLR* conshdlr = NULL;

   SCIP_CALL( SCIPallocBlockMemory(scip, &data) );
   data->nenforefusals = 0;
   data->nunresolved = 0;
   SCIP_CALL( SCIPincludeConshdlrBasic(scip, &conshdlr, CONSHDLR_NAME, CONSHDLR_DESC, CONSHDLR_ENFOPRIORITY,
         CONSHDLR_CHECKPRIORITY, CONSHDLR_EAGERFREQ, CONSHDLR_NEEDSCONS, consEnfolpAdoption, consEnfopsAdoption,
         consCheckAdoption, consLockAdoption, data) );
   SCIP_CALL( SCIPsetConshdlrEnforelax(scip, conshdlr, consEnforelaxAdoption) );
   SCIP_CALL( SCIPsetConshdlrCopy(scip, conshdlr, conshdlrCopyAdoption, consCopyAdoption) );
   SCIP_CALL( SCIPsetConshdlrInit(scip, conshdlr, consInitAdoption) );
   SCIP_CALL( SCIPsetConshdlrInitsol(scip, conshdlr, consInitsolAdoption) );
   SCIP_CALL( SCIPsetConshdlrExitsol(scip, conshdlr, consExitsolAdoption) );
   SCIP_CALL( SCIPsetConshdlrFree(scip, conshdlr, consFreeAdoption) );
   return SCIP_OKAY;
}
