`ball-hull-plus-compact.cip` is a regression fixture derived from MINLPLib's
`p_ball_10b_5p_2d_h` (https://www.minlplib.org/p_ball_10b_5p_2d_h.html).
It retains every source hull row and adds the 50 compact quadratic rows on the
aggregate coordinates. The constants are read from the NL model as binary64
values; active rows and inactive-box maxima are recomputed with rational arithmetic.

This construction exposed a presolve wrong answer in bundled SCIP 10.0 during
independent design review (objectives above 21 against approximately 18.7186).
The baseline fork solves it correctly. The regression checks both the final
incumbent and the proved bound, with default presolve enabled. The feature itself
adds no compact rows on nonlinear hull blocks.
