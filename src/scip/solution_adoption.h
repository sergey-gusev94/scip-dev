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
 * A check is registered before the feature's incumbent guard compares the bound with the stored solutions, and
 * stays registered until the transformed problem is freed.
 *
 * Refusing to store a solution is not enough on its own: when enforcement accepts a node's solution, SCIP closes
 * the node as a feasible leaf, and a refused solution would take the node's region with it. The constraint
 * handler "adoption" (included with the default plugins) therefore runs the registered checks in enforcement, at
 * a priority below the handlers that can reject a solution. The first registration adds one constraint of this
 * handler to the transformed problem, and removing the last check deletes it; without checks the handler is
 * inactive. While checks are registered, the solve may not raise numerics/feastol, and
 * constraints/linear/checkrelmaxabs is fixed. The constraint turns off symmetry handling, whose reductions are
 * judged by the presolved model alone. A refused solution never closes or
 * cuts off its node: SCIP branches on unfixed integer variables; otherwise the handler stops the solve with the
 * node kept open, so its lower bound stays in the reported dual bound and the solve claims no optimality.
 */
#ifndef SCIP_SOLUTION_ADOPTION_H
#define SCIP_SOLUTION_ADOPTION_H

#include "scip/def.h"
#include "scip/type_retcode.h"
#include "scip/type_scip.h"
#include "scip/type_set.h"
#include "scip/type_sol.h"

#ifdef __cplusplus
extern "C" {
#endif

/** a check a solution must pass before it is stored; must not store solutions itself */
typedef SCIP_Bool (*SCIP_ADOPTIONCHECK)(SCIP* scip, SCIP_SOL* sol, void* data);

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

/** whether every registered check accepts the solution; called by SCIP before it stores a solution */
SCIP_Bool SCIPsetAdoptionChecksPass(
   SCIP_SET*             set,                /**< global SCIP settings */
   SCIP_SOL*             sol                 /**< solution candidate */
   );

/** whether numerics/feastol may change to @p feastol: while checks are registered, the solve may not raise it
 *  above its value at the first registration (called by SCIPchgFeastol; the final check after the solve may) */
SCIP_EXPORT
SCIP_Bool SCIPadoptionAllowsFeastol(
   SCIP*                 scip,               /**< SCIP data structure */
   SCIP_Real             feastol             /**< new feasibility tolerance */
   );

/** whether the acceptance tolerances are those a certificate paid for: numerics/feastol at most @p feastol, and
 *  constraints/linear/checkrelmaxabs off unless the certificate allows it; check before installing a bound */
SCIP_EXPORT
SCIP_Bool SCIPadoptionPremisesHold(
   SCIP*                 scip,               /**< SCIP data structure */
   SCIP_Real             feastol,            /**< feasibility tolerance the certificate paid for */
   SCIP_Bool             allowrelmaxabs      /**< does the certificate allow constraints/linear/checkrelmaxabs? */
   );

/** number of registered checks; reductions that keep one point judged by the presolved checks alone (such as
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
