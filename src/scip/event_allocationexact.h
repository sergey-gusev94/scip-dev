/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */

/**@file   event_allocationexact.h
 * @brief  exact optimum of private quadratic allocation models by a search over the openings
 *
 * With constraints/allocationexact/enabled (default FALSE), the node solve calls
 * SCIPexecuteAllocationExactRoot() at the start of the root node, before the root LP and heuristics. It recognizes
 * an original model whose flows each lie in one demand balance and one on/off link and carry a positive square
 * cost in a single cost epigraph, proves the optimum m by an exact search over the openings
 * (allocation_exact.hpp), and publishes m only under the exact-optimum exception (optimum_publication.h).
 */

#ifndef SCIP_EVENT_ALLOCATIONEXACT_H
#define SCIP_EVENT_ALLOCATIONEXACT_H

#include "scip/scip.h"

#ifdef __cplusplus
extern "C" {
#endif

/** includes the plugin and its switch */
SCIP_EXPORT
SCIP_RETCODE SCIPincludeEventhdlrAllocationexact(
   SCIP*                 scip                /**< SCIP data structure */
   );

/** runs the attempt once per solve, at the root node; returns at once if switched off */
SCIP_EXPORT
SCIP_RETCODE SCIPexecuteAllocationExactRoot(
   SCIP*                 scip                /**< SCIP data structure */
   );

#ifdef __cplusplus
}
#endif

#endif
