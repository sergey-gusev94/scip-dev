/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */

/**@file   solution_adoption.h
 * @brief  checks that every solution must pass before SCIP stores it
 *
 * A paid bound proved on the original model is valid only for points that pass the original model's checks.
 * SCIP's presolve can make the presolved checks accept more, for example by dividing a row by the greatest
 * common divisor of its coefficients or by turning a single-variable row into a variable bound. A feature that
 * installs such a bound in the presolved search registers an adoption check: SCIP then stores a solution, on
 * every route (add, try, the free and exact variants), only if every registered check accepts it. The stored
 * solutions, and so the primal bound, then lie in the set the certificate covers.
 *
 * A feature registers its check before installing the result it protects. Reductions derived from the result
 * can outlive the search tree, so the feature keeps the check registered until the transformed problem is freed.
 * The registry checks solutions at storage time. If a result requires the same check on previously stored
 * solutions, the feature runs it on those solutions before installation, as ratio objectives does.
 *
 * Refusing to store a solution is not enough on its own: when enforcement accepts a node's solution, SCIP closes
 * the node as a feasible leaf, and a refused solution would take the node's region with it. The constraint
 * handler "adoption" (included with the default plugins) therefore runs the registered checks in enforcement, at
 * a priority below the handlers that can reject a solution. The first registration adds one constraint of this
 * handler to the transformed problem (it stays, and does nothing once no check is registered); before that the
 * handler is inactive. Pedigree lifting, nuclear root bounds, and log-space monomials register before presolve
 * ends when they act. SCIP then skips component decomposition and, with the default timing after presolve,
 * symmetry handling. If symmetry is computed before presolve, nuclear and log-space register too late to skip it.
 * The constraint also disables symmetry handling in sub-SCIP copies and in presolve after a restart. Features
 * check their tolerance premises before installing a bound. A premise changed later is detected at the next
 * check, which stops the solve with the node open. A refused solution never closes or
 * cuts off its node: SCIP branches on unfixed integer variables; otherwise the handler stops the solve with the
 * node kept open, so its lower bound stays in the reported dual bound and the solve claims no optimality.
 */
#ifndef SCIP_SOLUTION_ADOPTION_H
#define SCIP_SOLUTION_ADOPTION_H

#include "scip/def.h"
#include "scip/type_result.h"
#include "scip/type_retcode.h"
#include "scip/type_scip.h"
#include "scip/type_set.h"
#include "scip/type_sol.h"

#ifdef __cplusplus
extern "C" {
#endif

/** a check a solution must pass before it is stored; must not store solutions itself */
typedef SCIP_Bool (*SCIP_ADOPTIONCHECK)(SCIP* scip, SCIP_SOL* sol, void* data);

/** a feature's own enforcement of its check, called when every constraint handler accepted the node's solution
 *  (@p sol is the relaxation solution if it is enforced, otherwise NULL for the LP or pseudo solution); the result
 *  is SCIP_FEASIBLE, SCIP_INFEASIBLE, SCIP_CUTOFF or SCIP_REDUCEDDOM */
typedef SCIP_RETCODE (*SCIP_ADOPTIONENFORCE)(SCIP* scip, SCIP_SOL* sol, SCIP_RESULT* result, void* data);

/** a feature's final hook, called when the solving loop ends or fails; an error return prevents a conclusive
 *  status (the solve then returns that error after its normal cleanup) */
typedef SCIP_RETCODE (*SCIP_ADOPTIONFINAL)(SCIP* scip, void* data);

/** registers a check, in the stages from TRANSFORMED to SOLVING; registering the same check and data again has no
 *  effect
 *
 *  @return FALSE if the registry is full, the stage is wrong, or the enforcing constraint handler is missing; the
 *          caller must then not install its bound
 */
SCIP_EXPORT
SCIP_Bool SCIPaddAdoptionCheck(
   SCIP*                 scip,               /**< SCIP data structure */
   SCIP_ADOPTIONCHECK    check,              /**< check to register */
   void*                 data                /**< data passed to the check */
   );

/** registers a check with the feature's own enforcement and optional final hook, in any stage
 *
 *  The check runs on every solution candidate that passes SCIP's objective and duplicate filters, before SCIP's own
 *  feasibility check (after the original-model check for an original solution), so a feature can audit them; SCIP calls @p enforce in node processing after every constraint handler accepted the solution, and
 *  @p final when the solving loop ends or fails. The adoption constraint handler does not enforce such a check.
 *
 *  @return FALSE if the registry is full or the check and data are registered with other hooks; the feature must
 *          then not act
 */
SCIP_EXPORT
SCIP_Bool SCIPaddAdoptionHooks(
   SCIP*                 scip,               /**< SCIP data structure */
   SCIP_ADOPTIONCHECK    check,              /**< check to register */
   SCIP_ADOPTIONENFORCE  enforce,            /**< the feature's enforcement of the check */
   SCIP_ADOPTIONFINAL    final,              /**< final hook, or NULL */
   void*                 data                /**< data passed to the callbacks */
   );

/** removes a check registered with the same data; does nothing if it is not registered */
SCIP_EXPORT
void SCIPremoveAdoptionCheck(
   SCIP*                 scip,               /**< SCIP data structure */
   SCIP_ADOPTIONCHECK    check,              /**< registered check */
   void*                 data                /**< data it was registered with */
   );

/** includes the constraint handler that enforces the registered checks */
SCIP_EXPORT
SCIP_RETCODE SCIPincludeConshdlrAdoption(
   SCIP*                 scip                /**< SCIP data structure */
   );

/** whether every registered check of one kind accepts the solution; called by SCIP before it stores a solution */
SCIP_Bool SCIPsetAdoptionChecksPass(
   SCIP_SET*             set,                /**< global SCIP settings */
   SCIP_SOL*             sol,                /**< solution candidate */
   SCIP_Bool             ownenforcement      /**< checks with their own enforcement (TRUE) or the handler's (FALSE)? */
   );

/** whether a registered check has its own enforcement */
SCIP_Bool SCIPsetHasAdoptionEnforcement(
   SCIP_SET*             set                 /**< global SCIP settings */
   );

/** calls the registered checks' own enforcement until one reports a result other than SCIP_FEASIBLE */
SCIP_RETCODE SCIPsetAdoptionEnforce(
   SCIP_SET*             set,                /**< global SCIP settings */
   SCIP_SOL*             sol,                /**< enforced relaxation solution, or NULL */
   SCIP_RESULT*          result              /**< result of the enforcement */
   );

/** Records a bound audit failure from a solution event. SCIP stops after the event and returns
 *  SCIP_INVALIDDATA from the solve. The failure persists until the transformed problem is freed. */
SCIP_EXPORT
void SCIPmarkBoundAuditFailed(
   SCIP*                 scip                /**< global SCIP data structure */
   );

/** calls every registered final hook; returns the first error */
SCIP_RETCODE SCIPsetAdoptionFinal(
   SCIP_SET*             set                 /**< global SCIP settings */
   );

/** whether the acceptance tolerances are those a certificate paid for: numerics/feastol at most @p feastol, and
 *  constraints/linear/checkrelmaxabs off unless the certificate allows it; check before installing a bound */
SCIP_EXPORT
SCIP_Bool SCIPadoptionPremisesHold(
   SCIP*                 scip,               /**< SCIP data structure */
   SCIP_Real             feastol,            /**< feasibility tolerance the certificate paid for */
   SCIP_Bool             allowrelmaxabs      /**< does the certificate allow constraints/linear/checkrelmaxabs? */
   );

/** number of registered checks the adoption handler enforces; reductions that keep one point judged by the presolved checks alone (such as
 *  solving independent components) must not run while it is positive */
SCIP_EXPORT
int SCIPgetNAdoptionChecks(
   SCIP*                 scip                /**< SCIP data structure */
   );

/** the common check of a certificate proved on the original model: the solution passes SCIP's check of the
 *  original model (bounds, constraints, and integrality of every original integer variable, including those
 *  presolve aggregated), under the acceptance tolerances the certificate paid for
 *
 *  @return FALSE if the solution fails the original check; also FALSE, with a warning and an interrupt of the
 *          solve, if numerics/feastol exceeds @p feastol or constraints/linear/checkrelmaxabs is set although the
 *          certificate does not allow it (a changed premise, not a property of the solution)
 */
SCIP_EXPORT
SCIP_Bool SCIPadoptionAcceptedByOriginal(
   SCIP*                 scip,               /**< SCIP data structure */
   SCIP_SOL*             sol,                /**< solution candidate */
   SCIP_Real             feastol,            /**< feasibility tolerance the certificate paid for */
   SCIP_Bool             allowrelmaxabs      /**< does the certificate allow constraints/linear/checkrelmaxabs? */
   );

#ifdef __cplusplus
}
#endif

#endif
