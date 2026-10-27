# Exact binary interaction-count forests

This default-off presolver fixes the binary coordinates to one global minimizer only after a complete exact count optimization and original/live feasibility validation. It installs no rounded objective bound. Incomplete work produces no reduction.

For a supported source, eliminating the unique free continuous objective carrier gives the signed minimization polynomial

    f(x) = c + sum_i a_i x_i + sum_{i<j} q_ij x_i x_j,  x_i in {0,1}.

Original integer or binary coordinates must have the exact original box [0,1]. The parser first preserves the supported quadratic expression and its domains, then uses x_i^2=x_i. Every finite binary64 coefficient is interpreted as its exact dyadic rational value. The objective-carrier coefficient may introduce a non-dyadic rational when eliminated; one positive common denominator clears all objective coefficients before the dynamic program. Integer and rational numerators/denominators are capped at 4096 bits.

The carrier row is oriented as a*e+p(x)<=r. For original objective c_e*e+sum_i c_i*x_i+c_0 and sense sign s (1 for minimization, -1 for maximization), k=-s*c_e/a must be positive. Then the signed objective is bounded below by

    f(x) = k*(p(x)-r) + s*sum_i c_i*x_i + s*c_0,

and the carrier e=(r-p(x))/a attains it. The carrier is free, continuous, not implied integer, occurs in exactly this one original row, and has no quadratic term. All other original rows are checked at the chosen cube minimizer. If it violates even one row, the method declines. It does not solve a constrained count allocation.

Two coordinates share an interaction type when their edge weights to every other coordinate agree, excluding the compared pair. This relation is an equivalence relation: for three distinct pairwise compared coordinates the three mutual weights coincide, while equality to every external coordinate is transitive. Every internal pair of a type has one weight w_gg; every pair between two types has one weight w_gh. Group construction proposes these classes, and a separate check of every original pair verifies the complete identity, including zero weights.

Unary coefficients need not coincide. Sort each class g's original coordinates by (a_i, original index), and let P_g(k) be the sum of its k cheapest coefficients. For a binary vector with class counts k_g, all its pair contributions are fixed. Its linear contribution is at least sum_g P_g(k_g), with equality attained by selecting the cheapest members in each group. Thus its full-cube minimum equals the minimum of

    c + sum_g [P_g(k_g) + w_gg*k_g*(k_g-1)/2]
      + sum_{g<h} w_gh*k_g*k_h,  0<=k_g<=size(g), integral.

The quotient graph connects types with nonzero cross weight. It must be a forest. Root each component and define A_g(l) as the best subtree cost conditional on count l at g. A leaf starts with its local prefix and internal-pair cost. The exact child-to-parent message is

    M_{g->p}(k) = min_l [A_g(l) + w_gp*k*l].

Removing the parent edge separates the child subtree from the rest of the forest; conditional on the parent count its only remaining interaction is w_gp*k*l. Induction therefore proves the recurrence. Each root minimum gives its component optimum. Stored minimizing counts permit a full traceback, and the cheapest original members realize those counts. The reconstructed objective is independently evaluated in the original polynomial and compared exactly with the sum of component minima. The implementation uses full count-table messages, avoiding an unnecessary monotone-search layer at these small limits.

At most 128 source integer/binary coordinates and 24 source rows are admitted. An ordinary interaction forest uses singleton classes. Otherwise at most eight interaction types are admitted. For a dense quotient forest with n<=128, t<=8, the number of state-pair evaluations is at most n^2/4+(t-1)*n+(t-1): the forest is bipartite, so sum_edges size(g)*size(h) is at most the product of its two side populations; the other terms expand (size(g)+1)*(size(h)+1). This is at most 4999. Ordinary singleton forests use four state pairs per edge. All capture, arithmetic, grouping, validation and message work share a 262144-operation cap; a stop request is checked every 256 charged operations. The source grammar recursion is bounded by 64 and a polynomial by 8400 monomials. These are conservative work limits, not a hard wall-clock guarantee.

A complete cube optimum is a lower bound for the original model's feasible subset. If the reconstructed point satisfies every source row with its exact carrier, it attains that lower bound and is a global original optimum. Current SCIP source authority is then checked before fixing any coordinate: no pricing, Benders, reoptimization/disabled strong dual reductions, solution counting, exact-solving mode, or unknown constraint handler that works without constraint objects. Supported original constraints and live constraints are linear or quadratic nonlinear rows. Live rows must be active, enabled, checked, enforced and nonmodifiable; all original canonical row sides must still be present exactly. Every live row and bound is checked at the exact reconstructed full point, and live boxes cannot expand source boxes. The live objective must retain a positive proportional mapping of the source objective on unfixed coordinates.

All original coordinates and the carrier must have supported transformed types/statuses. Every active and fixed/aggregated live variable must belong to this map. Original/global/local holes, global cliques, variable lower/upper bounds and binary implications are refused because they can encode feasibility outside the explicit rows. Unknown inactive coordinates are refused. These conservative guards close the live model; checking only the chosen point against explicit rows is insufficient.

Canonical polynomial feasibility does not establish that the unreduced native expression can evaluate a witness. Before fixing, a separate callback-free binary64 replay visits every operand of every original and live row, including operands erased by zero multiplication, power zero or exact cancellation. It follows the stock sum child order, product order and powers zero, one and two. Every intermediate must be finite and have absolute value strictly below `SCIP_INVALID`; the rounded full point must additionally be finite below SCIP's infinity threshold, satisfy original/global/local bounds, and satisfy each raw row under SCIP's feasibility comparisons. These are conservative numerical admission checks, not a second mathematical proof or an equivalence with arbitrary native feasibility callbacks. They share the existing work/depth limits. No solution checker or user callback is invoked, so this validation adds no callback window in which the captured model can change.

This distinction matters for an expression such as `ordinary_row + 0*huge_child`: its exact polynomial may equal the ordinary row while the native child evaluates to `SCIP_INVALID`. The earlier implementation could fix the mathematically optimal coordinates on such an input even though the original native point check failed. The retained reproducer still gave the correct ordinary optimum near -2; no wrong optimum or status was demonstrated. The corrected implementation declines before any fixing, while its finite-child control remains admitted.

The presolver fixes only the integral 0/1 coordinates. The original carrier remains for SCIP's ordinary model. Its exact optimum need not be binary64 representable, but its rounded value must pass the separate numerical admission checks above. Builds without Boost retain the default-off switch; explicitly enabling the unsupported feature fails clearly. Default-off execution reads only its switch.

The source of ideas is minlp-notes, solver_improvements/unpacked/discopt-latest/discopt/docs/performance-research/binary-count-forest.tex, especially lines14-74. Its old measurements are prioritization evidence only. The fresh implementation deliberately reuses the reviewed native source-capture/publication guard pattern from this campaign's Q03, while the grouping, integer scaling and dynamic program are new. This is a discrete count optimization, with no continuous hull or OBBT machinery.
