# 2026-12-20 · Codex (GPT-6) · Front 4, split squares and ellipse crossings

- Tested whether the second coordinate of the guarded offset arc can acquire roots after the linear reciprocal test has failed, and whether arbitrary input supplies the same square data.
- [proof-review] notes/algebraic/Wall-Square-Sections.md §§1–3. The relation with the prescribed pole bound is unique when it exists. Recover the ellipse, weights and origin. Totally positive $S_{k2^k}$ families in all $k\ge2$.
- [proof-review] §§4–5. For each totally real input, a hyperplane yields symmetric auxiliary fields with the same degree and squares and actual certificates in the auxiliary algebra. The unique relation can have all indices. Drawing the needed auxiliary roots remains open.
- [exact] notes/algebraic/scripts/WALL_square_sections.py and WALL_square_sections_out.json. Two $S_{64}$ polynomials with ranks 9/20/59 and 9/21/59. Coefficient-only replay passed, all 64 ellipse windows and the separate cubic certificate verified.
- [proof-review] §§7–8. Replace one inverse by an ordinary radical at the original degree. A tilted ellipse on the extra square cover gives a three-index relation in twice the degree of §3.
- [exact] notes/algebraic/scripts/WALL_square_tilt.py and WALL_square_tilt_out.json. $S_{128}$, rank 65 on 65 columns with at most two indices and rank 111 on 112 overall. All 128 signed intersections verified.
- Full $P$ only. Updated PLAN-wall, INDEX, front 4, CLAIMS and IDEAS. No Lean changes or edits to frozen sources.

<!-- migrated from LOG/2026-12.md line 650 -->
