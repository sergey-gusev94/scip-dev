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
 */
#ifndef SCIP_SOLUTION_ADOPTION_H
#define SCIP_SOLUTION_ADOPTION_H

#include "scip/def.h"
#include "scip/type_scip.h"
#include "scip/type_set.h"
#include "scip/type_sol.h"

#ifdef __cplusplus
extern "C" {
#endif

/** a check a solution must pass before it is stored; must not store solutions itself */
typedef SCIP_Bool (*SCIP_ADOPTIONCHECK)(SCIP* scip, SCIP_SOL* sol, void* data);

/** registers a check; registering the same check and data again has no effect
 *
 *  @return FALSE if the registry is full, in which case the caller must not install its bound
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

/** whether every registered check accepts the solution; called by SCIP before it stores a solution */
SCIP_Bool SCIPsetAdoptionChecksPass(
   SCIP_SET*             set,                /**< global SCIP settings */
   SCIP_SOL*             sol                 /**< solution candidate */
   );

/** the common check of a certificate proved on the original model: the acceptance tolerances are those the
 *  certificate paid for, and the solution passes SCIP's check of the original model (bounds, integrality and
 *  all original constraints)
 *
 *  @return FALSE if numerics/feastol exceeds @p feastol, if constraints/linear/checkrelmaxabs is set although the
 *          certificate does not allow it, or if the solution fails the original check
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
