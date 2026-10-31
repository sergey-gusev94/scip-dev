# Bounded signed Potts objective elimination

`presolving/pottselimination/enabled = TRUE` enables an optional presolver for a complete static one-hot model. Its default is `FALSE`. Disabled execution returns immediately after reading that switch.

The original decision variables must be binary, or integer with bounds exactly `[0,1]`, and must be covered once by disjoint exactly-one rows. Groups have a common label count between 2 and 16. The remaining variable is a continuous objective carrier with unit objective coefficient. Its only nonlinear row defines or bounds the objective polynomial in the correct direction. Current proof rows must be enabled, active, checked, enforced and undeleted; original rows must also be checked and enforced. Native cliques, implications, variable lower/upper bounds and original/global/local domain holes cause conservative refusal. Original columns must map directly to the complete active variable set; fixed or aggregated original extras decline. Other original rows, fixed/restricted decision domains, active pricers, active Benders decompositions, reoptimization and unsupported expression operators decline. There are at most 128 groups and 1,024 Boolean coordinates.

The capture accepts finite integer source coefficients of magnitude below `2^40` and quadratic Boolean polynomials. It visits every operand, including operands of zero factors and zeroth powers. It also checks original expression syntax before using the transformed expression, so canceled log or reciprocal domains cannot justify a proof. Coefficient collection, Boolean square folding, objective sense and carrier elimination use checked integer arithmetic. Intermediate magnitudes must stay below `2^51`.

For labels `a,b`, each group-pair matrix must have the exact form

    M(a,b) = A(a) + B(b) + w [a=b] + c.

This includes signed `w` and arbitrary unary fields. With

    R(a,b) = M(a,b) - M(a,0) - M(0,b) + M(0,0),

recognition sets `w = R(1,1)/2` and checks every entry against

    R(a,b) = w ([a=b] - [a=0] - [b=0] + 1).

It then uses `A(a)=M(a,0)-w[a=0]`, `B(b)=M(0,b)-w[b=0]` and `c=-M(0,0)+w`. Costs are scaled by two to retain possible half-integral gauges exactly. Products between different labels in the same one-hot group vanish on every feasible assignment.

Complete min-sum bucket elimination minimizes this categorical objective. A deterministic min-fill ordering chooses which group to eliminate. For each full separator assignment it tries every eliminated label, adds the owned factors, records the least cost and stores an attaining label. The separator contains every remaining distinction used by a factor. Induction therefore proves each message is the exact conditional minimum; reverse traceback attains the final sum. Resource refusal retains the ordinary solver and publishes no incomplete minimum.

When every unary row is constant across labels, simultaneous label permutation is an exact symmetry. The specialized engine retains every separator partition into at most `q` label classes, encoded as a restricted-growth string. An eliminated vertex joins each existing class or one fresh class when fewer than `q` are present. These are all extension orbits. Incoming factors are queried after canonical renaming of their projected labels. Induction preserves exact conditional minima because every factor and the minimized interior are invariant under the same global label permutation. Traceback maps recorded classes to actual separator labels and chooses an unused actual label for a fresh class. Labels used only in an eliminated interior impose no additional boundary distinction. The general engine remains available when unary fields break this symmetry.

The ordinary table cap is 16,384 states per separator, 262,144 charged table/trace entries (not an allocator-byte cap) and two million counted planning/evaluation operations. Recognition and publication share a cooperative 200 ms allowance; a running native call is not forcibly interrupted. All work is charged to the complete solve. There is no instance-name, reference-objective or measured-runtime dispatch.

The proof is derived from the complete current live rows, objective and domains; retained original syntax supplies an additional domain guard. Before native publication the code independently evaluates the captured objective at the recovered Boolean point. It checks the carrier's current bounds and asks SCIP to check the point against both the live transformed problem and every original constraint. A valid point may be stored, and the exact carrier endpoint is installed only after the final deadline check. Original constraints remain present. The bound follows from complete minimization over all one-hot assignments, and is valid for every original feasible point; a failed chosen point causes refusal. This does not assert exact-real correctness of arbitrary native SCIP paths.

The independent kernel test enumerates all label assignments on random small signed models, rather than reproducing elimination. The native regression test checks both objective senses, integer/binary inputs, nonconstant unary gauges, unsupported additional rows and non-Potts matrices against exact finite optima. It also compares disabled outcomes and LP counts. Local timings do not support speed claims; the minlp-bench protocol decision run measures complete solve speed.

Commands:

    c++ -std=c++17 -O2 -Isrc tests/src/presol/pottselimination.cpp -o /tmp/test-potts
    /tmp/test-potts
    python tests/regression/potts_elimination.py /path/to/candidate/bin/scip --baseline /path/to/baseline/bin/scip

CMake also provides `unittest-presol-pottselimination`, independent of Criterion, and the `presol-potts-native` CTest when Python is available.

The Criterion target `unittest-presol-potts_registration` compiles the default-plugin registry with the PaPILO macro disabled. It verifies that the optional MILP presolver is absent while Potts and its default-off parameter remain available; the feature has no PaPILO dependency.

The same native test target checks a disabled carrier row, a transformed model with an original feasibility row removed, and a valid positive control. These cases distinguish usable live-row authority from retained syntax and require original feasibility before storing a recovered point.

Four additional public-API cases independently remove the checked or enforced flag from either the original carrier row or its live copy. The other owner retains both flags, and the live row stays enabled and active. Each case withholds the source attainer and carrier floor. A checked but unenforced row cannot authorize a proof merely because a candidate point satisfies its syntax.

The inactive variable inventory must also be empty. A variable introduced only in the transformed problem can be multiaggregated while leaving the original and active variable counts equal. Its retained bounds still restrict feasible points. A separate public-API regression creates such a bounded owner for `(x1+x2)/4` and verifies refusal even though the original-to-active map is complete and the active columns have no clique, implication or variable-bound metadata.

Native clique tables and implication/variable-bound metadata have owners outside the explicit row handlers. The complete transformed and original point checkers do not by themselves establish compliance with those tables. The feature therefore requires the metadata-free root scope above before computing a proof or storing an attainer. Public-API tests add a clique, an implication, a variable lower bound and a variable upper bound that exclude the source minimum while leaving a higher-valued admissible point. They verify that the native point checkers miss this metadata and that the enabled feature now withholds both its source attainer and carrier bound. These are closed-scope admission probes, not claims of a default SCIP defect: asserted native metadata is not itself an explicit primal row, and the ordinary solver can also return the relaxed value. Separate no-constraint checker and active-countsols tests confirm that the existing complete point-check path retains those constraint handlers' authority.

The cooperative stop/deadline check also runs during original syntax traversal,
at kernel entry and each elimination/traceback step, and after each 256 charged
kernel operations. Refusal unwinds incomplete local tables. Allocations and
native calls remain noninterruptible. Native error returns release the owned
candidate solution before propagating the original error. Tests inject a
checker error and kernel interruption, check ordinary copied-model publication,
and verify duplicate-registration allocation cleanup. These changes preserve
complete-table mathematics, deterministic ordering, caps and the source grammar.
