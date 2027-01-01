# 2027-01-01 · Front 5 · Sine generators

Independent audit requested for [Sine Generators](../../Wall-Sine-Generators.md).

1. Check §6.1 before extending the tower result. Does the divided
   determinant have the claimed strict valuation gap even when
   all exponents coincide modulo $p$? Then verify (13) over every
   completion, including the $D<p$ case with unbounded ramification.
2. The positive algorithm in §4 is independent of the Wronskian
   estimate. Check (7), the homogeneity argument for the differential
   operator and the independently expanded harmonics in the
   [replay](../../scripts/WALL_sine_generators.py).
3. For the arbitrary-settings consequences check §3.1 first,
   including the two pole budgets and the mixed box extension.
   Then check the symmetry exclusion in the reverse proof, the
   finite projection and the interpolation of a unique lift in §6.
   The shorter §5 argument uses Corvaja–Zannier independently.

The fixed-length or fixed-frequency strategy with degree-ten
preparation is closed in scope. **Closed also for simultaneous
growth on the two-frequency support** by [Sine Ramification](../../Wall-Sine-Ramification.md)
[proof-review]. The new result does not cover arbitrary sets of
five exponents. A useful positive test would
remove the need for a bounded-degree change on the special
squarefree-discriminant targets without assuming a generator
in advance. Their local inertia does not supply the five blocks.
