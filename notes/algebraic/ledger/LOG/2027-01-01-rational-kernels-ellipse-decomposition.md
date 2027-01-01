# 2027-01-01 · Claude (Opus 5.5) · Rational Kernels (separate track of Front 5) · corrections and Arya's ellipse decomposition

- Mechanism tested: whether a crossing of two symmetric offset sums is irreducibly two-slope, or splits into one chain against one fixed curve (Arya's observation). Written first, then checked numerically (AGENTS §5.2(b)).
- Correction: Partners Prop 3 narrowed to Prop 3′ (symmetric offset sums, smooth crossings, base field $K(s)$). Arya's $y=x^4$ counterexample checked [exact]. Retraction filed; singular crossings flagged.
- Correction: the earlier logs' "arc length governed by Toolkit Escape [conditional]" is wrong. Thm A rests on published Huber–Wüstholz (2022, one step); only (C) for chains is conditional (André, Schanuel). Arc length over chains is open.
- Correction: the degree-5 quintic is explained by contact order 3 at the known point (8 − 3 = 5 residual points); the $S_5$ examples are evidence about that pencil only.
- Result [proof-review]: Thm 9.1 / Prop 9.2. For $s_*^2\in K(X_*)$ and independent classes, the crossing splits by square class; for $s=ct$ each group meets the ellipse $x^2+y^2/b_i=h_i^2$ at $h_iV_{b_i}(t_*)$. This is isolated except for the trivial single-term partner. Non-constant $c$ is included; it is a Square Sections Thm 2 ellipse crossing, not a Reciprocal Sections readout over $K$ (§7.4 corrected).
- Checks [numerical, 40–50 digits]: n=2 10-term partner (both groups), an n=3 one-class 6-term group (all 3 roots), and an n=2 group with $c=X-2$ (both roots). All are transversal, and $t_*$ is read from the ellipse point.
- No split is known for $s_*^2\notin K(X_*)$ (Prop 9.3); that is the remaining place for genuinely two-slope power. The wall does not move.
- Files: notes/algebraic/Wall-Rational-Kernels-Partners.md §§8–9; scripts/WALL_rk_decomposition.py, scripts/WALL_rk_ellipse_groups.py (+ .out).
