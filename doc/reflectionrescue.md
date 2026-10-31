# Exact reflection-section rescue

`presolving/reflectionrescue/enabled=TRUE` enables a bounded exact original-model
presolver. Its default is false. It is a separate source and memory contract
from small-window Boolean optimization: the original polynomial must have
natural reach greater than 16, and the verified section has reach at most 24.
The private corrected-source preparation starts from baseline
`b4a481d944097755c652877421d4d40ba043f3fa`. Its mandatory self-comparison
and reviewed freeze remain required before feature dispatch.

The original model must have 25–36 full binary coordinates (declared binary or
integer with exact bounds zero and one), one free continuous variable carrying
the sole unit objective coefficient, and one static checked/enforced nonlinear
ranged row. The row is a polynomial of Boolean degree at most four, with a
linear unit carrier coefficient. Stored binary64 constants are accepted only
when they are bounded exact integers. The complete original and transformed
source must agree. This is an exact finite optimization, not a new relaxation,
novelty claim, or inherited performance result.

## Reflection section

Write the oriented objective as `f(x)=sum_M c_M product_(i in M) x_i` on the full
Boolean cube. With `chi_S(x)=(-1)^(sum_(i in S)x_i)`, its Walsh coefficients are

`a_S = (-1)^|S| sum_(M containing S) c_M / 2^|M|`.

Multiplying every coefficient by 16 gives exact integers because the degree is
at most four. For a bit translation `x -> x xor g`, each character is multiplied
by `(-1)^(S dot g)`. Uniqueness of the character expansion proves that its full
reflection group is precisely the nullspace of every nonzero support `S` over
the two-element field. Gaussian elimination computes that nullspace; every
returned vector is checked against every nonzero support independently.
Only dimensions one through three are admitted.

Choose as many coordinate pivots as the group dimension, such that restriction
of the group basis to those columns has full rank. Every orbit has exactly one
point with these pivot coordinates zero: invertibility supplies a unique group
element cancelling the pivot bits. Thus minimizing the coordinate section is
exact. Substitution sets pivot coordinates to zero, so monomials containing a
pivot disappear and the remaining coordinates retain their original order.
Every allowed pivot tuple is inspected (at most 8,192 proposals); choose the
lexicographic minimum `(actual reduced reach, surviving term count, pivots)`.
A complete optimum on this section, lifted with zero pivots, is an original
Boolean optimum. No feasibility symmetry of an unknown constraint is assumed.

## Window recurrence and traceback

Group every surviving nonconstant monomial by its largest coordinate. Let `W`
be the reduced reach, padded to at least two, and retain the preceding `r=W-1`
bits in a state, oldest bit least significant. If fewer coordinates remain,
retain all of them. The initial table is the exact objective on the first `r`
bits, charging the constant and every term wholly inside that prefix. A subset
zeta transform evaluates it.

At later coordinate `i`, every newly charged term contains `x_i`. Hence its
new cost is zero at `x_i=0`, or a polynomial `Q_i` in the preceding `r` bits
at `x_i=1`. A separate zeta transform evaluates `Q_i` on all old states.
For every suffix `q` of length `r-1`, the two predecessors are `2q` and `2q+1`.
Their minima become

`next[q] = min(current[2q], current[2q+1])`,

`next[q+2^(r-1)] = min(current[2q]+Q_i[2q], current[2q+1]+Q_i[2q+1])`.

Inductively, each state contains the exact minimum charged cost over all
assignments with that retained suffix. Every unfinished term depends only on
the retained/future coordinates because its reach is at most `W`. The two
predecessors therefore cover every compatible past without losing future
cost information. Each source term is charged once, at its largest index.
The final table's minimum is the complete section optimum. One packed bit per
new state records the forgotten predecessor bit; reverse traversal reconstructs
all original coordinates. Strict comparison chooses the zero predecessor on
ties, without claiming a globally lexicographically smallest witness.

## Arithmetic and resource refusal

The sum of absolute original objective coefficients must be below `2^30`.
Every source truth-table value, zeta partial sum and compatible DP transition
is a sum of disjoint source coefficients, so it remains within this bound.
The dense arithmetic is therefore exact signed 32-bit arithmetic. Walsh
normalization uses 64-bit integers with magnitude below sixteen times that
source mass. Source parsing has separate checked 64-bit limits below `2^50`.

The source has at most 20,000 terms, 3,000,000 charged extraction operations,
depth 128, fanout 20,000 and 400,000 cached polynomial records per reader.
All operands are visited before zero multiplication, cancellation or zero
powers; repeated binary factors use idempotence only for verified binary
coordinates. A nonconstant factor involving the continuous carrier is never
folded as a Boolean square. Unsupported functions or domains decline.
Memoized DAG values avoid repeated expansion, and copied terms are charged.

The proposal phase has 150 million charged work units; dense search has two
billion. Before dense allocations, the forecast reserves three 32-bit tables,
one byte-choice scratch per state, and all packed traceback bits, at most
160 MiB. The native implementation does not need the reserved byte scratch.
This is a dense-array payload bound, not a bound on total allocator or process
RSS. Source maps, factors, solver storage and runtime overhead remain separate.
The native callback polls SCIP's stop state and an eight-second optional
steady-clock ceiling, including capture and publication. It checks before
work starts, in charged chunks and after complete search. A cooperative check
does not preempt one in-flight bounded transform block.

An incomplete enumeration, transform, source read or traceback publishes
nothing. Before native point submission, validation refusal also changes
nothing. A later cancellation can leave the already checked incumbent;
it never publishes a partial or stale carrier bound. Resource refusal is
not infeasibility. The adapter also
declines an empty/unsupported reflection group or any nonrepresentable source
coefficient rather than guessing a symmetry or rounding objective data.

## Native authority and publication

Every original column maps directly to a distinct loose transformed column;
all original/live binary domains, types and objective coefficients agree.
The carrier is free in the original source, and its exact attaining value
must lie in its current box. Original/current rows retain their exact sides
and canonical polynomial and are checked, enforced, nondeleted and static;
the current row must also be active and enabled. Original rows need not remain
active after transformation. Objective offsets stay with SCIP.

The producer refuses copied sub-SCIPs, nonroot depth, disabled weak dual
reductions, active pricing/Benders, reoptimization, global cliques,
any fixed/aggregated/multiaggregated/negated stored variable owner, original,
global or local holes, implications or variable bounds on every mapped column.
It requires the standard rowless constraint-handler and event-handler set,
and refuses additional rowless checks, custom event handlers, active counting
and unmapped handler constraint stores. Every handler's complete constraint
array and checked-constraint array must contain exactly the captured live row,
and no other owner, including inactive retained constraints outside SCIP's
global array. Registered constraint and event handler counts are each capped
at 128 before their inventory walks. General numerical solution checks do
not establish ownership of those hidden restrictions.

For a unit carrier objective in minimized direction `d` and row coefficient
`a`, choose the finite lower side when `d*a>0`, otherwise the upper side.
This gives the objective bound `d*z >= d*a*(side-p(x))`. The original carrier
value `z=d*minimum` binds that side. The original range contains that side;
binary domains and the current carrier box are checked exactly. The source
polynomial replay equals the complete DP optimum before any native API action.

The full source is captured again before constructing a point and after its
native feasibility checks. The complete point passes both current and
original SCIP checks, then is submitted as an incumbent. Source and hidden
stores are checked once more after submission. Only then is the proved carrier
bound tightened. No binary is fixed, no partial lower bound is published,
and no unknown constrained feasible set is replaced by an objective orbit
section. With the feature disabled the callback returns after its switch read.

Local tests, independent whole-code/math reviews, real NL activation, repeated
disabled comparisons and the protocol decision run are separate obligations.
The historical 35-variable autocorrelation result is motivation; no speed
claim follows from a smaller state table or a local correctness check.
