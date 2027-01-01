# 2027-01-01 · Claude (Opus 5.5) · Front 4 · Rational Kernels partners, exact n=2

- Mechanism: symmetric two-term partner at a second slope, in the field form of [Partners §2](../../Wall-Rational-Kernels-Partners.md). Test: can the two spare parameters make the shift curve degenerate?
- Built the 16 × 18 system over Q (scripts/WALL_rk_partner_system.py → .sing).
- [exact, Singular over Q] $Q=0$ is exactly the trivial reparametrisation $W(s)=Z(s/P_0)$. $P=0$ (the genus-0 locus) has no $K$-points.
- [proof-review + exact arithmetic] $782=F(-2)F(-3)$ gives a $D_4$ quartic, so every nontrivial partner has $d=4$ and genus-5 shift curves. The degeneration cannot happen for $n=2$. For general $n$ the genus is fixed by $d\ge\deg X_*$.
- Not finished: 0-dim slice of the main component (msolve ran out of memory, Singular std stopped after about 20 minutes). Degree and field of the main component are open.
- Next: test $s^2\in A$ partners for $n\ge3$; parametrise $C_s$ before eliminating.
- Scripts: notes/algebraic/scripts/WALL_rk_partner_{system.py,system.sing,P0.sing,Q0.sing,slicestd.sing,tomsolve.sing,reduced.sing} and .out files. Wall unchanged.
