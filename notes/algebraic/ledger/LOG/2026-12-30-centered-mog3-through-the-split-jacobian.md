# 2026-12-30 · Claude Code (Opus 5.5) · Front 4 · centered MOG3 through the split Jacobian

- Mechanism: push slots to the five elliptic quotients of the genus-5 curve of three centered forms; look for a forced relation or a rank-free height bound.
- The curve is the Humbert curve of {0, inf, -T_j}. A slot is a point of C_123 whose image on E' (or E'') is in 2E(K) [proof-review, standard] ([Humbert Arrays §1](../../Wall-Humbert-Arrays.md)).
- Lemma A [proof-review]: over a rational base the non-isotriviality hypothesis is automatic.
- Prior-work check: the transposed problem is Guy D14 (a+b squares). Parametric 4x4 arrays (J. Lagrange; Choudhry 2025, arXiv 2508.07806) settle the 'first open instance' of Wall-MOG3-Search: F(8) <= 1 [cited; instances exact].
- Height attempt: uniform Mordell–Lang (Gao–Ge–Kühne, statement read) plus Shioda–Tate gives n <= c^{O(deg T)} only. The break is a rank-free count = (MOG3^s); not smaller. Adjunction heuristic refuted at 3xN.
- Direction review: centered MOG3 has now been searched, placed and framed without a smaller break; do not restate it again. Next: 4x5 array over Qbar(mu) (time-boxed exact search from Choudhry's families) or route (BP).
- Script: notes/algebraic/scripts/WALL_humbert_arrays.py (+ .out).

<!-- migrated from LOG/2026-12.md line 1380 -->
