# Exact concave rank-one cardinality reduction

This default-off presolver fixes one optimizing binary vector for a complete
model whose canonically minimized objective is

\[
 F(x)=c+\sum_i a_i x_i-\frac{(\sum_i u_i x_i)^2}{D},\qquad D>0,
 \quad x_i\in\{0,1\},\quad L\le\sum_i x_i\le U.
\]

The goal is to replace exponential binary search by a bounded exact sweep.
Objective evaluation and numerical bounds remain with SCIP's ordinary nonlinear
handler. The reduction does not declare a unique optimum or publish an exact
objective bound. It requires SCIP's strong dual reduction permission because it
retains one optimum and may remove other optimizing points.

The source of the idea is `solver_improvements` theory2691. The derivation and
code here were written afresh against frozen baseline
`a767087e2e1cc3908eb4fbb9581b2336a9a4529b`. Historical prototype experiments are
not measurements of this implementation.

## Why prefixes suffice

For every real scalar s,

\[
 -s^2/D=\min_{\lambda\in\mathbb R}\{D\lambda^2/4-\lambda s\}.
\]

The minimizing parameter is `2*s/D`. The finite binary minimum and the real
minimum can be interchanged, giving

\[
 \min_x F(x)=\min_\lambda\left[c+D\lambda^2/4+
    \min_{k=L,\ldots,U}\sum_{i\text{ in the }k\text{ cheapest lines}}
          (a_i-\lambda u_i)\right].
\]

For any fixed parameter and cardinality k, the minimizing set consists of the k
smallest affine scores. Pairwise score order changes only at a crossing of lines
with unequal slopes. The initial order at negative infinity is ascending
`(u_i,a_i,i)`. Sweeping all exact crossings covers the orders in every open
interval, including both unbounded intervals.

Breakpoint optima do not require enumerating tie choices. Choose a globally
optimal binary vector x and its parameter `lambda*=2*(u'x)/D`. At that parameter,
x minimizes the inner linear cardinality problem. Every other minimizing tie
choice y satisfies

\[
 F(y)=\min_\lambda G(y,\lambda)\le G(y,\lambda^*)
     =G(x,\lambda^*)=F(x).
\]

Global optimality gives the reverse inequality. Therefore either adjacent order
provides an optimizing prefix at that cardinality. Persistent identical lines
can use their stable index order. Signed slopes, zero slopes, zero/all-variable
cardinalities and nonunique optima are all covered.

Before building pair events, a cheaper certificate is attempted. Sort the
weights u and use allowed-cardinality prefixes to find the exact attainable
range `[l,h]` of `r=u'x`. Concavity gives `-r^2 >= -(l+h)*r+l*h` on that range.
Therefore `c*D+l*h+sum_i (a_i*D-(l+h)*u_i)*x_i` is an exact lower bound on
`D*F(x)`. Its minimum uses one affine score sort and prefix scan over the same
count interval. A minimizing witness at either endpoint attains the bound and
is globally optimal. Opposite u orders within equal-score ties find an endpoint
witness whenever one exists. If no endpoint witness attains the bound, the
complete kinetic sweep runs. This preliminary certificate costs `O(n log n)`
and introduces no numerical tolerance.

## Simultaneous events and work

For each unequal-slope pair, the event is the exact rational
`(a_i-a_j)/(u_i-u_j)`, normalized to a positive denominator. Events are sorted and
grouped by exact cross-products. No floating-point event comparison is used.

At one parameter, crossing pairs form connected components. Every component is
checked to occupy a contiguous block of the current order and to have one exact
score height. Different components at the same parameter may have different
heights. Each block is reordered by descending slope, then stable index, which
is the order immediately after the event.

Prefix sums of a and u change only inside a reordered block; the sum after its
last position stays unchanged. The sweep updates only those prefixes and checks
only their allowed cardinalities after all blocks at the event are processed.
Unchanged prefixes already supplied the same candidate set. It records the best
event and count, then replays only up to that event to construct the witness
once. Finally it evaluates the original parsed quadratic directly at the witness
and compares with the rank-one numerator.

Only event endpoints enter the disjoint-set structure. Component metadata is
initialized and checked only for touched vertices; there is no per-event scan of
all variables. Every vertex in a nontrivial component touches a crossing pair,
so the sum of component sizes over all events is at most twice the number of
pairs. Event sorting and block sorting cost `O(n^2 log n)` comparisons; block
verification, prefix updates and candidate evaluations total `O(n^2)`, apart
from the standard disjoint-set factor. Storage is `O(n^2)`. Bit complexity is
bounded separately by the admitted integer coefficient range.

## Exact recognition and arithmetic

There are at most 70 Boolean coordinates and 32 full unweighted cardinality
rows. Each row contains each coordinate exactly once, with coefficient one and
no carrier after reversing a uniformly negative unit row if necessary. Their
bounds intersect with `[0,n]`; ceiling and floor define the
allowed integer count interval. Contradictory or unsupported rows are declined
for ordinary SCIP handling.

The sole nonlinear row is an objective epigraph for minimization or hypograph
for maximization. Both source forms are `f(x)-carrier`, with upper bound zero
for minimization and lower bound zero for maximization. Maximization negates f
before recognition. Only a resulting negative rank-one quadratic is accepted.
The original variables may also carry integer linear objective costs, as SCIP's
NL reader normally separates the objective's linear and nonlinear parts. Those
costs are added to the canonically minimized a vector. The raw nonlinear row
polynomial is retained separately for the source/live comparison and native
carrier evaluation. Original objective offsets stay with SCIP.

The parser accepts integer-valued literals, variables, sums, products and powers
0, 1 or 2. It traverses every operand before applying zero coefficients or zero
exponents. Logs, divisions, fractional powers, foreign variables and unsupported
higher-degree expressions are declined even when an outer operation might
cancel them. A bounded sparse term vector supports factored affine squares as
well as expanded quadratics. Diagonal `x_i^2` terms stay separate during the
rank test; they are not replaced by `x_i` before recognition.

Every literal, intermediate term coefficient and accumulated polynomial
coefficient must be an integer of magnitude at most `2^40`. Intermediate term
vectors have at most 8192 terms. The source walk, copies, products, rank checks
and arithmetic kernels charge a 200,000-unit work budget, with stop/time polls every 64 units.
Depth is at most 64. The time guard checks a 0.1-second elapsed solving-clock
allowance; fixed-size sorts and final native feasibility checks are not a strict
wall-time guarantee. Shared-expression revisits consume the same budget and
cannot cause unbounded path expansion.

Let `q_ii` be square coefficients and `q_ij` cross coefficients. Define the
symmetric Hessian by `H_ii=2*q_ii`, `H_ij=q_ij`. Choose a negative diagonal pivot
`H_pp`, put `u_i=H_pi` and `D=-2*H_pp`, and check every equality
`H_ij*H_pp=u_i*u_j` exactly. This proves
`q_ii=-u_i^2/D` and `q_ij=-2*u_i*u_j/D`, including zero rows and columns.

Proof arithmetic uses signed 128-bit integers. With the source cap, `|H_ij|`
and `|u_i|` are at most `2^41`, and `D<=2^42`. Prefix linear sums are below
`2^47`, prefix slope sums below `2^48`, and objective numerators below `2^97`.
Rank products and rational event/height cross-products are below `2^85`.
Their sums, differences and comparisons therefore cannot overflow signed
128-bit arithmetic. Prefix sums and event numerators/denominators safely fit
signed 64-bit integers. Platforms without a native 128-bit integer register the
same parameter and decline the feature.

## Native model authority

Recognition starts from all original variables and constraints. Coordinates must
be explicit binary or integer variables with original bounds exactly `[0,1]`
and bounded integer linear objective coefficients. The one continuous carrier must have free
original bounds, objective coefficient one and no implied-integrality metadata.
The source rows must be enforced, checked, global and nonmodifiable.

Before using the certificate, every original variable must map to one loose live
variable with the same Boolean domain and bounds, and no extra active or inactive variable
is admitted. Every original row must map to an active, enabled, checked,
enforced live row of the same handler. Cardinality bounds, row orientation and full unit-variable
sets must match exactly. The live nonlinear row must have the same bounds and
the same exact parsed polynomial. Every live objective coefficient must equal
its original coefficient after SCIP's minimization sense normalization. Other
objective rescalings are conservatively declined. An original integer `[0,1]`
coordinate may become binary during SCIP transformation; both domains are
exactly `{0,1}`. Continuous or implied-integral substitutes are refused. SCIP
retains objective offsets.

The feature refuses active pricing, active Benders, reoptimization, native
cliques, variable lower/upper bounds, implications, original/global/local holes,
and any local-bound change. It also refuses unknown handlers that act without
constraint objects and active solution counting. This closes restriction stores
that a visible row census or a complete-point check alone can miss.

The source and live row census also limits which feasibility callbacks can run:
all constraints belong to the built-in linear and nonlinear handlers. Unknown
handlers requiring constraint objects have no admitted objects, and unknown
handlers operating without objects are refused. SCIP exposes no public setter
for replacing a handler's feasibility-check callback, and handler names are
unique. Under that native plugin contract, the complete-point checks cannot
introduce an arbitrary foreign checker between the authority audit and fixing.

The witness is checked against the full original and live problems. SCIP's
native expression evaluator determines the carrier value for that check. Only
Boolean coordinates are fixed; the carrier is left to ordinary processing. No
SCIP dual bound or incumbent is submitted by the feature.

Switch: `presolving/concavecardinality/enabled=TRUE`; default false.
Branch: `feat/concave-cardinality`. Local qualification commands and outcomes
are recorded in the campaign evidence packet and PR description. Local runs do
not support timing claims, and no PR may be merged in this campaign.


## Corrected b4 replay and error lifetime

The private corrected-source replay uses baseline
`b4a481d944097755c652877421d4d40ba043f3fa`. It retains the same mathematical,
source/live, permission and publication contracts. The live audit and execution
callback unwind their buffer plans and temporary witness on SCIP API errors,
preserving the first error. Duplicate inclusion is rejected before allocating
plugin data; failed basic inclusion releases that data. The registered
presolver receives its destructor before the remaining optional setup.

New local regressions inject a mapped-row error and an expression-evaluation
error, check buffer and witness cleanup, and check duplicate registration.
Additional cases cover copied original models and offsets, live-polynomial
changes, source depth and zero-power domain refusals, and interrupted/expired
search. These checks establish no official-library speed benefit. The old
published head, cohort and measured OFF recommendation remain unchanged.
