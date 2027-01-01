# 2027-01-01 · Claude Code (Opus 5.5) · Front 4 · choose the helper after the field (direction 2 of the directions note)

- Mechanism: pick the 2-group helper g of Scalar Norms after K, even after the generator a, with discriminant on primes that cost no tests.
- Decided [proof-review]: primes with a single prime of K above them ("solitary", density 1/n) leave C_R(Q) unchanged, so tests T_0 chosen for K alone serve every such helper split at T_0 (Lemma 1, Corollary 2). The circularity T <- g <- a is gone.
- Geometry: arbitrary helpers give a rational pair variety; the 2-group condition is the whole obstruction. Hurwitz weight (n-6)/2 on helper coordinates (a 2-group has at most one transposition per letter). Fixed generator: general type for n >= 7 (Theorem 3, proof-review); total space general type [heuristic, singularities unchecked]; n = 5 weight -1/2.
- Shortcuts g = UV with U = V mod f_a collide at the primes of U(a) (Lemma 4) and reduce to the unit case, whose fibres are of general type.
- Test: fibre ramification count for m = n+1, n = 3,5,7 [exact]: disc_X of the pencil has degree 2m-2, squarefree; genus matches the Hurwitz prediction.
- Outcome: direction 2 merges with direction 1 (expected count over all m). Wall unchanged.
- Note notes/algebraic/Wall-Helper-After-Field.md; script notes/algebraic/scripts/WALL_helper_after_fibre.py (+ .out).

<!-- migrated from LOG/2027-01.md line 7 -->
