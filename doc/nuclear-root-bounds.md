# Bounded original F1 price cap

`presolving/nuclear/enabled = TRUE` enables one original-model recognition before
transformation in the ordinary `SCIPpresolve` route. Its default is FALSE.
Already transformed entry does no source capture. Manual transformation alone
therefore does not enable the feature. No optimum, incumbent or feasible
completion is inferred. Performance is unmeasured.

The implementation follows the published OT02 proof at report commit
`3dbdf186668e3c7b9817c269116f9a3c5b1e0b79`, including its validated finite-price
and dyadic arithmetic leaves. Its source base is SCIP
`b4a481d944097755c652877421d4d40ba043f3fa` in this private replay.
The immutable published d0/AB5 feature and its historical OFF judgment remain separate.

The complete original objective must minimize minus one terminal eigenvalue,
with zero offset and unit objective scale. Source identifiers come from original variable pointers.
Names, row positions, expected dimensions, fixture identifiers and saved role
maps never admit a problem. Original linear and nonlinear expressions are
expanded into sorted degree-at-most-two polynomials with exact dyadic
coefficients. Supported expressions are values, variables, sums, products and
squares. Constants move to finite sides exactly. All original rows must be
original, global, in the problem, enforced, checked and nonmodifiable; this
conservatively refuses even an irrelevant row with unsupported authority.
Active pricers refuse. Every extra row stays in SCIP.

One index holds exact canonical row signatures; another holds linear-variable
incidences. Discovery finds burn chains, their fluxes and peaking rows,
all-time eigenvalue and normalization rows, invariant nonnegative G and
positive V, direct explicit binary/integer unit selectors, reload and node equalities,
V-weighted type groups, and complete predecessor averages. Distinct fresh
types remain distinct. Ambiguous ownership, shared roles, incomplete chains,
nonconstant coefficients, unsupported forms and predecessor cycles refuse.
The final all-time eigen and normalization rows and node equalities are
reconstructed against the signature index. Other witnesses are checked in
full during their constructive discovery. Conservative refusal needs no
backtracking. F2, F3, binary copies and burn-aware strengthening are deferred.

For completeness, write the checked source as

```
k[i,t+1] = k[i,t] - a*phi[i,t]*k[i,t],  a > 0,
lambda[t]*phi[i,t] = sum_j G[i,j]*phi[j,t]*k[j,t],
sum_i V[i]*phi[i,t]*k[i,t] = 1,
phi[i,t]*k[i,t] <= c[i,t].
```

The physical variables are nonnegative and V is positive. Each reload is
`k[i,0] = K*sum_fresh y[i,f] + sum_nonfresh y[i,h]*kappa[h]`, with K positive
and common, unit integral selectors, and exactly one selector per node.
Each type's V-weighted selector sum is one. Each nonfresh kappa equals the
same V-weighted sum of predecessor selectors times same-node terminal k.
Acyclic predecessor links end in a fresh type. Induction from fresh fuel and
burn monotonicity gives `0 <= k <= K`. The original kappa domains may be
unbounded: their checked averages supply nonnegativity.

Set `p[i] = phi[i,T]*k[i,T]`. The source gives `V'p = 1` and `0 <= p <= c`.
Multiply each terminal eigen equation by `V[i]*K` and sum. Since lambda is
nonnegative and `p[i] <= K*phi[i,T]`,
`lambda[T] <= A'p`, where `A[j] = sum_i V[i]*K*G[i,j]`.
For any finite real beta,

```
A'p = beta + sum_i (A[i]-beta*V[i])*p[i]
    <= beta + sum_i c[i]*max(0,A[i]-beta*V[i]).
```

The fixed policy beta is binary64 `0x1.3333333333333p+0`; the exported cap is
computed from the discovered source. Every sparse product, sum, subtraction,
positive part and accumulation uses SCIP's existing directed intervals.
The upper endpoint is the bound. Operands and results must be finite and
strictly within both the native infinity sentinel and +/-1e20. The latter
also makes hardware overflow in a single interval operation unreachable.
Point conversion requires an exactly representable dyadic and checks it by
binary64 decoding. Input bit/exponent bounds precede conversion. No division
or dense eigensolver is used.

Exact dyadics have a sign, odd unsigned 128-bit magnitude (at most 120 stored
bits), and exponent between -4096 and 4096. Shifts and products are guarded
before formation. Aligned sum operands have at most 120 bits, so the raw sum
fits 121 bits; product operand bit lengths sum to at most 127. Zero is
canonical. Equality is structural on normalized values; only exact signs and
equality are needed for recognition. The implementation requires the ordinary
qualified GNU/SSE2 binary64 environment, gradual underflow, no FTZ/DAZ or
fast-math, and SCIP rounding control. It restores the incoming rounding mode
on interval success and every interval failure.

There is one shared budget for acquisition, indexing, discovery and price.
The caps are 1024 original variables, 1024 rows, 64 terms per polynomial,
1024 children per expression, depth 64, 20000 visits, 1024 sparse G entries,
and 2000000 work units. The fixed context is about 3.97 MB; bounded recursive
polynomial temporaries use less than 0.5 MB, and other bounded stack arrays
less than 0.1 MB. Allocation also refuses if the native memory limit cannot cover SCIP's current
usage plus this context and 600000 bytes of bounded stack allowance.
There are no phase allocations or renewed budgets. A work
unit charges an indexed/term/candidate/probe step; dyadic normalization reserves
128 units for its bounded shifts. Context initialization is charged in
64-byte units, with a further 262144-unit fixed allowance for dimension-bounded
scalar operations, fixed scalar initialization. Full polynomial copies and dynamic row/type/average-array
initializations are charged before their memory operations in 64-byte units. Dynamic inner loops
charge their iterations. The absolute caps remain authoritative even on
nonmatches. Every tick checks the active SCIP solving clock against the
inherited time limit and checks SCIP's ordinary stop conditions. Source work
starts after existing solving clocks, never with a new grace period.

A borrowed original pointer crosses only the synchronous transform call;
its problem owns it throughout. Only after successful transformation are the
original and transformed targets captured in per-SCIP presolver data. The
first eligible PRESOLVING callback requires an active transformed original
variable with exact original pointer, unit coefficient and zero offset.
It preserves stronger bounds, uses `SCIPtightenVarUbGlobal`, distinguishes
native infeasibility from refusal, and reads the stored bound through the
owned pointer after tightening, since variable arrays can reorder. State is
released on consumption, refusal, transform exit and plugin free. Copying
includes fresh data with no certificate or pointers. FreeTransform followed
by source edits must recognize afresh. No original bound is changed.

Standalone native regression runner: compile `tests/nuclear/native.c` with
the same flags/includes as SCIP, link against SCIP and its ordinary libraries,
then run it with the authentic original nuclearva NL path. Its inclusion of
the production C file under renamed public symbols exposes arithmetic/resource
boundaries without adding production test APIs. The default plugins and
ordinary presolve hook still execute the independently compiled production
module. The runner checks all-row deletions, authority, objective, deadline,
rounding and interval failures, copy/reset/source edits and stronger bounds.
`tests/nuclear/fixtures.py OUTPUT` generates independent small literal F1
models, mutations, renaming/permutation and harmless extras. Run the native
runner as `native fixture.cip 1` for an expected match or `... 0` for refusal.
These are native model-reader tests; no external source reader is introduced.

Local native activation and deterministic OFF qualification are separate from
ROOT's full-corpus experiment and performance decision. The historical
8-CW cap and all previous reviewed deferrals remain separate evidence.

Private b4 requalification also checks failed duplicate and invalid-stage plugin
inclusion: an explicit INIT/PROBLEM guard also applies in Release builds.
Private data is freed when basic inclusion returns an error, before
a presolver owns it. Successful inclusion installs its destructor first.
No changed selection policy, source grammar, cap or performance claim follows.
