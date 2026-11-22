# Original-row nuclear peaking bound

`presolving/nuclear/enabled = TRUE` enables the feature; the default is TRUE following the on-main decision.
It replaces the earlier C implementation on `main`, including typed
reloads (F1), donor copies (F2), and discretionary amounts (F3). Recognition uses
stored original coefficients and variable pointers. Model names, incumbent
solutions, reference bounds and calibration values are never inputs.

The feature certifies a containing upper bound on the terminal eigenvalue whose
negative is minimized. It retains every original row and tightens only the
transformed carrier with a checked unit-scale, zero-offset original mapping.
Before registering the original-model adoption check, the presolver checks the
paid feasibility tolerance and verifies that stored solutions pass the original
checks and respect the cap. It refuses a tightening if SCIP would round the cap
or treat the improvement as insignificant. The check covers storage and node
enforcement. Its registration in the first presolve round disables symmetry
handling and component decomposition. The audit compares every subsequent
stored carrier value with the cap exactly, from installation until SCIP frees the
transformed problem. Recognition requires original problem entry with
reoptimization disabled and excludes sub-SCIPs.
Selector aliases in physical or average roles refuse. Every F3 node requires
exactly one fresh selector, including fresh-only nodes. No additional rows are added.
Publication uses only variable-bound tightening, not the presolve
`SCIPupdateLocalDualbound` API affected by scipopt/scip#279. An interrupted
presolve can retain the variable cap without reporting a finite objective bound.
Depletion is not published in this version.

The complete proof and acceptance allowances are in minlp-bench's
`report/topics/nuclear-root-bounds/method.tex`. The implementation captures sums
of scalar monomials of degree at most two, including explicit selector copies.
Unsupported handlers, ambiguous roles, unsafe tolerance contractions, nonpositive
fuel floors or denominator reserves, nonfinite arithmetic, unsupported rounding
platforms and exhausted budgets refuse without changing the problem. Arithmetic
uses exact rationals and upward/downward binary64 enclosures. A fixed multiplier
is solved by exact knapsack/Dinkelbach steps. Power iteration and optional native
LPs only propose multipliers; the final rational inequality alone authorizes a
bound. LP proposals use one thread, at most 32 solves, 10000 iterations per solve,
and the caller's solve deadline. There is no component wall-clock slice.
A failed optional proposal keeps an already-certified bound.

The deterministic limits are 32768 variables and rows, 1024 terms or children per
expression, depth 512, one million visits, 500000 captured terms, 4096 structural
rational bits and 200 million work units. The gate is class C: native full-model
capture can cost seconds on large models. Disabled mode performs no capture.
Before rational row capture, a pointer-only screen requires a possible bilinear
equality. It marks expressions on enqueue, so repeated children do not fill the
queue. Its independent limit covers the full capture's one million visits plus
32768 rows; at most one million distinct nodes can be pending. Each inspected
reference would require a full uncached capture visit, so the one-million
reference limit cannot exclude a model full capture can admit. The screen never
reduces the full recognizer's work allowance or its acceptance expression counts.
Absence refuses only after a complete search. A candidate product still needs
the complete recognizer and numerical certificate.

Polynomial and majorant expansion has a separate 32-million-unit allowance,
charged per expression reference, generated term, merge insertion and validation
scan. The existing total work and caller deadline remain; a plausible rejected
model can consume the remaining caller deadline (60 seconds in the benchmark).
This is class C, without a subsecond claim for successful or plausible recognition.

Generate independent fixtures, then compile and run the focused standalone test:

```sh
python3 tests/nuclear/fixtures.py /scratch/nuclear-fixtures
c++ -std=c++17 -I src -I "$BUILD" tests/nuclear/native.cpp \
  "$BUILD/src/CMakeFiles/libscip.dir/scip/presol_nuclear.cpp.o" \
  -L "$BUILD/lib" -Wl,-rpath,"$BUILD/lib" -lscip -o /scratch/nuclear-native
~/agent-tools/solver.sh 120 /scratch/nuclear-native /scratch/nuclear-fixtures
```

The build directory must contain the candidate `libscip`, not a baseline library.
The tests cover all reload grammars, F3 selector ownership, directed conversion,
fixed-vector optimization, lattice spacing, unsupported rounding, repeated
transformation and original-bound preservation. Native MINLPLib activation and
switch-off comparisons are separate measurements recorded in the topic memo.

The comparison uses `main` with `presolving/nuclear/enabled = TRUE` as the
base and this branch with the same option as the candidate. Other parameters
and feature defaults are identical. The switch name is unchanged; FALSE
disables nuclear capture and publication entirely. Main's earlier plugin is
removed, with one registration and the existing capture/arm hook retained.
