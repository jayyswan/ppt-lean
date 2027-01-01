# 2026-12-31 · Claude Code (Opus 5.5) · Front 4 · square arrays for (MOG3): ten slots

- Arya asked for research rather than audits. Translation Gonality audit (§§3–4 read, sound so far) stopped and not recorded as a verdict. Paper attempts at the degree-35 auxiliary of Legendre Shears §5 (multiple root via gcd, involution-symmetric planes, lines on V(p1,p3,p5)) all return to degree ≥35 or need ~25 extra conditions against 14 parameters; not written up.
- Took the IDEAS lead (an array larger than 4x4 for centered MOG3). Model: entries a w + b/w + c, square iff on the cone c^2=4ab or constant (Lemma 1.1, proof-review: doubled axis lines force equal c's and products; no equilateral 4-set for xy).
- Theorem 2.1 [exact]: a 5x4 array (columns 0, phi(t w)+2sqrt3-2 for t in mu_3; rows 4-2sqrt3, -2sqrt3, 2-phi(t w)), so three non-Mobius-constant forms are honest at ten slots on P^1: F(10)<=1 (was F(8)<=1).
- Degree-one search: only that type at five rows, no six-row array [numerical]. Degree-two random search not informative (too few starts).
- Note: notes/algebraic/Wall-Array-Five-Rows.md; scripts WALL_array_45_exact.py, WALL_array_45_search.py, WALL_array_deg2_search.py.

<!-- migrated from LOG/2026-12.md line 1453 -->
