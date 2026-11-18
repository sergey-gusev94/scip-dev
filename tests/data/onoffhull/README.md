`ball-hull-plus-compact.cip` reproduces the independent math panel's SCIP 10.0
wrong-answer case, using MINLPLib's `p_ball_10b_5p_2d_h` data
(https://www.minlplib.org/p_ball_10b_5p_2d_h.html).

It keeps the private copies, links, aggregation and checked perspective rows.
For each ball it also includes the compact row `sum((x-c)^2)-1 <= M*sum(y_other)`,
where M is the maximum of that quadratic over the aggregate column box. There
are 50 such rows. The source perspective rows are rebuilt in the same written
form as the review's reproducer, with alpha=0.0001, beta=0.9999 and the model's
stored centers and off-state correction. This expression tree matters for the
presolve regression. The fixture is regression data, not an implementation of
the feature or a certificate of exact-real equivalence.

Bundled SCIP 10.0 reports an optimal value of 21.236081799589 on this file,
against the reference value approximately 18.718578. The baseline fork solves
it correctly. The test rejects an excessive proved bound, infeasibility, or a
wrong completed optimum. Local release checks additionally require completion
on the baseline, main and feature builds. The feature itself adds no compact
rows on nonlinear hull blocks.
