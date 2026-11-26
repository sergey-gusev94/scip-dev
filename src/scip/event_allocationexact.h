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

/** is this the built-in handler, and not another handler under its name? */
SCIP_EXPORT
SCIP_Bool SCIPallocationExactIsBuiltin(
   SCIP_EVENTHDLR*       eventhdlr           /**< event handler */
   );

/** can the root attempt still act? TRUE if the switch is on now and the class capture accepts the stored original
 *  model, or fails for a reason other than a refusal. Valid in stages PROBLEM to SOLVED.
 *
 *  The answer is a snapshot at the time of the call. The capture reads only the original model, which the solve
 *  does not change, so a refusal here is a refusal at the root, unless the original model is changed afterwards.
 *  The plugin catches no events. The answer can change if the switch is turned on later in the solve, and the
 *  capture compares with SCIP's infinity value at the time of the call.
 *
 *  Cost: a model with fewer than three original rows or three original variables is refused before any expression
 *  is read. Otherwise the call runs one full capture, which reads the cost expression exactly and builds a dense
 *  table of openings by demand rows. */
SCIP_EXPORT
SCIP_Bool SCIPallocationExactActive(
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
