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
