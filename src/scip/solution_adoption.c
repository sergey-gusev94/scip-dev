/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */

/**@file   solution_adoption.c
 * @brief  checks that every solution must pass before SCIP stores it
 */

#include "scip/solution_adoption.h"
#include "scip/scip.h"
#include "scip/lp.h"
#include "scip/relax.h"
#include "scip/set.h"
#include "scip/struct_scip.h"
#include "scip/struct_set.h"
#include "scip/tree.h"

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
   for( int i = 0; i < SCIPconshdlrGetNConss(conshdlr); ++i )
      if( !SCIPconsIsDeleted(SCIPconshdlrGetConss(conshdlr)[i]) )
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

/** inserts an entry; registering the same entry again has no effect, a conflicting one fails */
static
SCIP_Bool insertEntry(
   SCIP_SET*             set,
   SCIP_ADOPTIONCHECK    check,
   SCIP_ADOPTIONENFORCE  enforce,
   SCIP_ADOPTIONFINAL    final,
   void*                 data,
   SCIP_Bool*            inserted
   )
{
   int i;

   *inserted = FALSE;
   for( i = 0; i < set->nadoptionchecks; ++i )
      if( set->adoptionchecks[i] == check && set->adoptiondata[i] == data )
         return set->adoptionenforce[i] == enforce && set->adoptionfinal[i] == final;
   if( set->nadoptionchecks == SCIP_MAXADOPTIONCHECKS )
      return FALSE;
   set->adoptionchecks[set->nadoptionchecks] = check;
   set->adoptionenforce[set->nadoptionchecks] = enforce;
   set->adoptionfinal[set->nadoptionchecks] = final;
   set->adoptiondata[set->nadoptionchecks] = data;
   ++set->nadoptionchecks;
   *inserted = TRUE;
   return TRUE;
}

SCIP_Bool SCIPaddAdoptionCheck(
   SCIP*                 scip,
   SCIP_ADOPTIONCHECK    check,
   void*                 data
   )
{
   SCIP_STAGE stage = SCIPgetStage(scip);
   SCIP_Bool inserted;

   assert(check != NULL);
   /* the check must also be enforced, which needs the transformed problem */
   if( stage < SCIP_STAGE_TRANSFORMED || stage > SCIP_STAGE_SOLVING )
      return FALSE;
   if( !insertEntry(scip->set, check, NULL, NULL, data, &inserted) )
      return FALSE;
   if( !activateEnforcement(scip) )
   {
      if( inserted )
         SCIPremoveAdoptionCheck(scip, check, data);
      return FALSE;
   }
   return TRUE;
}

SCIP_Bool SCIPaddAdoptionHooks(
   SCIP*                 scip,
   SCIP_ADOPTIONCHECK    check,
   SCIP_ADOPTIONENFORCE  enforce,
   SCIP_ADOPTIONFINAL    final,
   void*                 data
   )
{
   SCIP_Bool inserted;

   assert(check != NULL && enforce != NULL);
   return insertEntry(scip->set, check, enforce, final, data, &inserted);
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
         set->adoptionenforce[j - 1] = set->adoptionenforce[j];
         set->adoptionfinal[j - 1] = set->adoptionfinal[j];
         set->adoptiondata[j - 1] = set->adoptiondata[j];
      }
      --set->nadoptionchecks;
      return;
   }
}

SCIP_Bool SCIPsetAdoptionChecksPass(
   SCIP_SET*             set,
   SCIP_SOL*             sol,
   SCIP_Bool             ownenforcement
   )
{
   SCIP_Bool accepted = TRUE;
   int i;

   /* no short cut: a check with its own enforcement may audit every candidate */
   for( i = 0; i < set->nadoptionchecks; ++i )
      if( (set->adoptionenforce[i] != NULL) == ownenforcement
         && !set->adoptionchecks[i](set->scip, sol, set->adoptiondata[i]) )
         accepted = FALSE;
   return accepted;
}

SCIP_Bool SCIPsetHasAdoptionEnforcement(
   SCIP_SET*             set
   )
{
   int i;

   for( i = 0; i < set->nadoptionchecks; ++i )
      if( set->adoptionenforce[i] != NULL )
         return TRUE;
   return FALSE;
}

SCIP_RETCODE SCIPsetAdoptionEnforce(
   SCIP_SET*             set,
   SCIP_SOL*             sol,
   SCIP_RESULT*          result
   )
{
   int i;

   *result = SCIP_FEASIBLE;
   for( i = 0; i < set->nadoptionchecks && *result == SCIP_FEASIBLE; ++i )
      if( set->adoptionenforce[i] != NULL )
      {
         SCIP_CALL( set->adoptionenforce[i](set->scip, sol, result, set->adoptiondata[i]) );
      }
   return SCIP_OKAY;
}

void SCIPmarkBoundAuditFailed(
   SCIP*                 scip
   )
{
   scip->set->boundauditfailed = TRUE;
}

SCIP_RETCODE SCIPsetAdoptionFinal(
   SCIP_SET*             set
   )
{
   SCIP_RETCODE first = set->boundauditfailed ? SCIP_INVALIDDATA : SCIP_OKAY;
   int i;

   /* every hook runs; the first error is returned */
   for( i = 0; i < set->nadoptionchecks; ++i )
      if( set->adoptionfinal[i] != NULL )
      {
         SCIP_RETCODE code = set->adoptionfinal[i](set->scip, set->adoptiondata[i]);

         if( first == SCIP_OKAY )
            first = code;
      }
   return first;
}

/** number of checks the adoption constraint handler enforces */
static
int nHandlerChecks(
   SCIP_SET*             set
   )
{
   int n = 0;
   int i;

   for( i = 0; i < set->nadoptionchecks; ++i )
      if( set->adoptionenforce[i] == NULL )
         ++n;
   return n;
}

SCIP_Bool SCIPadoptionPremisesHold(
   SCIP*                 scip,
   SCIP_Real             feastol,
   SCIP_Bool             allowrelmaxabs
   )
{
   SCIP_Bool relmaxabs = TRUE;

   return SCIPfeastol(scip) <= feastol
      && SCIPgetBoolParam(scip, "constraints/linear/checkrelmaxabs", &relmaxabs) == SCIP_OKAY
      && (!relmaxabs || allowrelmaxabs);
}

int SCIPgetNAdoptionChecks(
   SCIP*                 scip
   )
{
   return nHandlerChecks(scip->set);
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
   SCIP_Bool feasible = FALSE;
   int nvars;
   int i;

   /* SCIPcheckSolOrig is not available in these stages; no solution is stored in them while a check is
    * registered */
   if( stage < SCIP_STAGE_TRANSFORMED || stage > SCIP_STAGE_SOLVED )
      return FALSE;

   /* The tolerance premises belong to the certificate, not to the solution. If they changed after
    * registration, stop the solve: enforcement then keeps the node open instead of refusing on a false basis. */
   if( !SCIPadoptionPremisesHold(scip, feastol, allowrelmaxabs) )
   {
      if( !SCIPisStopped(scip) )
         SCIPwarningMessage(scip, "adoption: acceptance tolerances changed after a certificate was registered; "
            "contract failure, stopping the solve\n");
      if( stage == SCIP_STAGE_SOLVING && !SCIPisStopped(scip) )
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

/** runs the registered checks on a solution of the node: the solution to enforce (NULL: the LP or pseudo solution) */
static
SCIP_RETCODE adoptsSolution(
   SCIP*                 scip,
   SCIP_SOL*             sol,
   SCIP_Bool             pseudo,
   SCIP_Bool*            accepted
   )
{
   SCIP_SOL* current = sol;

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
   *accepted = SCIPsetAdoptionChecksPass(scip->set, current, FALSE);
   if( sol == NULL )
   {
      SCIP_CALL( SCIPfreeSol(scip, &current) );
   }
   return SCIP_OKAY;
}

/** enforces the registered checks
 *
 *  A refused solution never closes or cuts off the node. With unfixed integer variables, SCIP branches on them.
 *  For a pseudo solution with continuous variables or active pricers, SCIP solves the LP, whose solution is
 *  enforced next. Otherwise, and whenever the solve is stopping (for example after a changed premise), the solve
 *  stops with the node kept open as a single child, so its lower bound stays in the reported dual bound: under
 *  the acceptance tolerances even a node whose variables are all fixed can contain points the checks accept.
 */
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
   SCIP_NODE* child;
   SCIP_Bool accepted;

   *result = SCIP_FEASIBLE;
   if( nHandlerChecks(scip->set) == 0 || solinfeasible )
      return SCIP_OKAY;
   SCIP_CALL( adoptsSolution(scip, sol, pseudo, &accepted) );
   /* SCIP stores the relaxation solution instead of the enforced one when the node closes under this condition
    * (solve.c, addCurrentSolution) */
   if( accepted && sol == NULL && SCIPrelaxationIsSolValid(scip->relaxation)
      && SCIPrelaxationIsLpIncludedForSol(scip->relaxation) && (!SCIPtreeHasFocusNodeLP(scip->tree)
         || SCIPsetIsGT(scip->set, SCIPrelaxationGetSolObj(scip->relaxation),
            SCIPlpGetObjval(scip->lp, scip->set, scip->transprob))) )
   {
      SCIP_SOL* relaxsol;

      SCIP_CALL( SCIPcreateRelaxSol(scip, &relaxsol, NULL) );
      accepted = SCIPsetAdoptionChecksPass(scip->set, relaxsol, FALSE);
      SCIP_CALL( SCIPfreeSol(scip, &relaxsol) );
   }
   if( accepted )
      return SCIP_OKAY;

   ++data->nenforefusals;
   if( !SCIPisStopped(scip) && (SCIPgetNPseudoBranchCands(scip) > 0
         || (pseudo && (SCIPgetNContVars(scip) > 0 || SCIPgetNActivePricers(scip) > 0))) )
   {
      *result = SCIP_INFEASIBLE;
      return SCIP_OKAY;
   }

   if( data->nunresolved++ == 0 )
      SCIPwarningMessage(scip, "adoption: a solution accepted by the other constraint handlers fails a registered "
         "check and no branching separates it; stopping the solve with the node open\n");
   /* keep a limit status if a limit already stops the solve */
   if( !SCIPisStopped(scip) )
   {
      SCIP_CALL( SCIPinterruptSolve(scip) );
   }
   SCIP_CALL( SCIPcreateChild(scip, &child, 1.0, SCIPgetLocalTransEstimate(scip)) );
   *result = SCIP_BRANCHED;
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

/** the copy in a sub-SCIP is inert (its registry is empty): sub-SCIP solutions reach this SCIP through its own
 *  storage routes and are checked there; copying keeps the sub-SCIP copy valid */
static
SCIP_DECL_CONSCOPY(consCopyAdoption)
{
   SCIP_CONSHDLR* target = SCIPfindConshdlr(scip, CONSHDLR_NAME);

   *valid = FALSE;
   if( target == NULL )
      return SCIP_OKAY;
   SCIP_CALL( SCIPcreateCons(scip, cons, name != NULL ? name : SCIPconsGetName(sourcecons), target, NULL, FALSE,
         FALSE, TRUE, FALSE, FALSE, FALSE, FALSE, FALSE, FALSE, FALSE) );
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
   if( nHandlerChecks(scip->set) > 0 && !activateEnforcement(scip) )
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

   if( nHandlerChecks(scip->set) > 0 || scip->set->nadoptionrefusals > 0 || data->nenforefusals > 0 )
      SCIPinfoMessage(scip, NULL, "[adoption] checks=%d storage_refusals=%" SCIP_LONGINT_FORMAT
         " enforcement_refusals=%" SCIP_LONGINT_FORMAT " unresolved=%" SCIP_LONGINT_FORMAT "\n",
         nHandlerChecks(scip->set), scip->set->nadoptionrefusals, data->nenforefusals, data->nunresolved);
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
