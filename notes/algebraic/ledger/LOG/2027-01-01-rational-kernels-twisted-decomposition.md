# 2027-01-01 · Claude (Opus 5.5) · Rational Kernels (separate track of Front 5) · crossings with s*² not in K(X*)

- Question (Arya): does the open case of Partners Prop 9.3 give genuinely two-slope crossings, and what do they buy?
- Mechanism tested: twisted decomposition over $K_1=K(X_*,s_*^2)$ via Kummer theory in $L_*/K_1$; falsifiable on the $n=2$ main component.
- Result [proof-review], Thm 10.1: every partner radical lies in $K_1^\times\cdot$monomial, so per-term witnesses are needed in $K_1$. The crossing splits into components pairing a $W$-group with the $Z$-terms merged by $K_1$. It reduces to ellipse crossings when nothing is merged; otherwise it is a single class over $K_1$.
- $n=2$: $K_1=K_0(\rho_1\rho_2)$ always merges both classes, so every nontrivial crossing is one genuine two-term component.
- Check [numerical, 2500 digits, scripts/WALL_rk_main_component.py]: the §5 real point has $Q\ne0$, witnesses $(s^2+\beta_j)(X+2)\in K_1^2$ to $10^{-2529}$, and no single-term crossing. algdep finds no relation of degree $\le48$ for its settings.
- Outcome: independent classes of $Z$ never accumulate. The multi-class structure costs a larger witness field (for $n=2$ the genus goes from 0 to 5). The wall does not move.
- Open, outside scope: singular crossings, non-symmetric placements, arc length.
- Files: notes/algebraic/Wall-Rational-Kernels-Partners.md §10; scripts/WALL_rk_main_component.py (+ .out).
