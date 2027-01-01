# 2026-12-30 UTC · Claude Code (Opus) · Front 4, (MOG$_3$) counterexample search (Moving Gonality §5 Next (a))

- Gate and outcomes written first ([MOG3 Search §0](../../Wall-MOG3-Search.md)). Mechanisms: (M1) Mordell–Weil combinations on $E'$ with square $Z$; (M2) Galois-orbit slots by base change.
- (M1) [`WALL_mog3_search.py`](../../scripts/WALL_mog3_search.py): 5,954 rational families (1, 2 or 3 built-in slots), about 209,000 classes, specialisation filter with controls. No unforced square $Z$. Evidence only.
- [`WALL_mog3_n2third.py`](../../scripts/WALL_mog3_n2third.py): 105 third forms on the N2 family (rank-2 group on $E_B$). No further honest $s_k$ for $k\le12$.
- (M2) [`WALL_mog3_galois.py`](../../scripts/WALL_mog3_galois.py) [exact fibres]: cyclic $m=3..6$, at most two moving forms. Lemma G [proof-review]: Galois orbits transpose the problem.
- [`WALL_mog3_example.py`](../../scripts/WALL_mog3_example.py) [exact]: six honest slots with non-Möbius-constant forms over $\mathbb P^1$, so $F(6)\le1$.
- About 5 min of compute used of a 1 h box. Stopped at the drift line. Updated Front 4, CLAIMS, IDEAS. No Lean changes.

<!-- migrated from LOG/2026-12.md line 1300 -->
