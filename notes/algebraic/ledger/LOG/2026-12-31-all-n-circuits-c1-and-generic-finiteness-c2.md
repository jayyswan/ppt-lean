# 2026-12-31 · Claude Code (Opus 5.5) · Front 4 · all-n circuits (C1) and generic finiteness (C2)

- Coordinator: take the all-n problems (C1), (C2); leave Joint Variety Lemma 4.1 to the separate audit thread.
- (C1) settled [proof-review; base cases exact]: the D-move (delete x1y1, x2y2; new row v~y1,y2,u; new helper u~v,x1,x2,x3) keeps bipartite rigidity circuits, all column degrees and distinct helper neighbourhoods (Lemma D, four sparsity cases). From pebble-checked n=6 seeds this gives circuits for every n>=6, r0=1,2,3. Exact re-check of D-chains to n=40 (scripts/WALL_circuit_induction.py + .out).
- Determinant identity: each circuit form = rational monomial x det[prod_{i in R_a} w_{i,h_l}], so forms cost O(k^3). Rank test extended: full for 6<=n<=19, r0=1,2,3 [exact mod p] (scripts/WALL_canonical_map_rank_det.py + .out; agrees with the k! version on 36/36 vectors). So Corollary G, Theorem C at k=n-5 and (RU) extend to n<=19, under the Lemma 4.1 proviso.
- (C2) uniform attempt: equivariant fibrations give monotonicity in rows (Viehweg) but cannot cross the diagonal m=n-2; scale separation of helper parameters breaks at ties (helpers forced to degree 4), leaving lemma (W) on block Wronskians. (C2) open.
- Note: notes/algebraic/Wall-Canonical-Forms.md §§5-7.

<!-- migrated from LOG/2026-12.md line 1409 -->
