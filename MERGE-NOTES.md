# Option zonotopes integration

The capture constraint handler uses `needscons=TRUE` and owns no constraints.
Its initialization callbacks still capture nominal data, and its explicit copy
callback preserves valid subproblem copies. It does not enter the rowless-handler
inventories of partition-patterns, reflection-rescue, finite-fibers,
integer-quadratic or binary-aliases. No allowlist patch is needed. The production
feature registers no event handler; the lifetime and containment observers are
test-only.

Resolve the adjacent blocks in `tests/CMakeLists.txt` by keeping both. The solver
source list and default-plugin registration merge mechanically. The measured branch remains default off. This integration enables the switch
by default in a separate decision commit. Test the main-based merge with option zonotopes off and on; include
partition-patterns on `sonet17v4` and reflection-rescue on `autocorr_bern25-19`,
plus the ordinary off-check controls. Do not merge main into the decision branch.
