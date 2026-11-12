# Packing-floor checks

Build the standalone tests against an existing shared baseline build. The build
script reuses its CMake link recipe and keeps assertions enabled:

```
python3 tests/packingfloors/compile_checks.py BASELINE_BUILD SCRATCH/scip-check
SCRATCH/scip-check
SCRATCH/scip-check plugins
```

`plugins` compares existing separators and both propagator priority orders,
with the switch off and on, and prints plugin counts. Event handlers have no
priority setting; the feature registers one event handler and no separator or
propagator.

With the public MINLPLib NL corpus in `NLDIR`, run the tolerance and aggregation
regressions under the process memory and time wrapper:

```
~/agent-tools/solver.sh 80 SCRATCH/scip-check witness NLDIR/kall_congruentcircles_c71.nl
~/agent-tools/solver.sh 80 SCRATCH/scip-check mapping NLDIR/kall_diffcircles_8.nl
~/agent-tools/solver.sh 80 SCRATCH/scip-check mapping NLDIR/kall_diffcircles_9.nl
~/agent-tools/solver.sh 80 SCRATCH/scip-check mapping NLDIR/kall_diffcircles_10.nl
```

The witness is accepted by SCIP after presolve and lies below the nominal
exact-model floor. The production certificate must preserve it. The mapping
checks use SCIP's actual reconstruction of aggregated variables and the
production affine-map enclosure. These are test cases, never recognition rules.

The full-set census uses exactly the production capture and recognition entry:

```
~/agent-tools/slot.sh ~/agent-tools/solver.sh 1800 SCRATCH/scip-check scan FULL_SET NLDIR
```

The remaining command form is `scip-check FILE ENABLED NODES SECONDS`. It solves
the original model and prints status, objective, bound, nodes and LP iterations.
Production-binary off-checks should also compare these quantities against the
baseline under a fixed node budget and a nonbinding time limit.

The no-argument checks also generate 2,400 near-tight placements (mixed and
negative margins, fixed coordinates, arbitrary pair distances, both axes),
compare small subset orders exhaustively, interrupt incomplete minima, and
improve 350 box placements before checking the production dispersion cap.
Synthetic SCIP models exercise incomplete graphs, nonunit rows, row order,
objective sign and scale, infinite/negative side domains, fixed coordinates and
carriers, and two independently recognized blocks sharing numeric work.
A test event handler forces a restart after root publication, checks the bound
against a known feasible placement, and exhausts conversion work before the
restart to verify that the next attempt has a fresh conversion budget.

Budget scope: capture has one 100,000-visit budget for the original model. Each
root attempt has a separate 100,000-visit conversion budget and one two-million
numeric budget across all blocks and supported links. A restart renews both
attempt budgets; it does not recapture the original model. Exhaustion may retain
a complete certificate or a certified partial-cover fallback, never an
unfinished minimum. A later block receives only the remaining work.
