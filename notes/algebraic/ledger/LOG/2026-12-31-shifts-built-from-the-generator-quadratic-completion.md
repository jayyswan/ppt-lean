# 2026-12-31 · Claude Code (Opus 5.5) · Front 4 · shifts built from the generator (quadratic completion)

- Mechanism: instead of fixing the shift polynomial g (Scalar Norms), take g = Q^2 - F R^2/c with F the minimal polynomial of a. Then F(z) = c(Q(z)/R(z))^2 at every root, so the Relative Offsets numerator test holds identically [exact, §1]; control on x^3-4x+1 gives all ideal exponents of b even.
- Layer 1 [proof-review]: for deg g = n+1, decompositions g = A^2 - eB^2 are Mumford pairs on twists c'y^2 = F (genus (n-1)/2), so the parity problem returns as a Mordell–Weil requirement; for deg g = 2n+2 layer 1 is free and G(a) stays a square in KJ_1 (checked on 4 degree-7 instances [exact]).
- No late repair [proof-review, §3]: a failed square test cannot be fixed by enlarging an admissible tower. Numerator primes are never inert.
- Tests (rule 2(b)/(c), 1 h each): degree 3 (x^3-2): 62/7909 quartics inert-only, all fail dyadic local squareness; wider run 326/39181 inert-only, none dyadic-square (poles above 2 must be imposed) [exact per instance]; degree 7 (S7, disc 34554953): 905520 trials, 2 layer-2 hits, both reducible via the cyclic quartic ramified at 3, 5 [numerical; factorizations exact].
- Break point (QC-tower): higher layers need thin resolvent conditions; heuristically general type [untested]. Wall unchanged; nothing for M, M_8; no Lean.
- Note notes/algebraic/Wall-Quadratic-Completion.md; scripts notes/algebraic/scripts/WALL_quadratic_completion_*.py (+ .out, n7hits.pkl).

<!-- migrated from LOG/2026-12.md line 1487 -->
