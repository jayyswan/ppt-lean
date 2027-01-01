# 2026-12-22 · Odd narrow class number makes the Elliptic Shifts square test a valuation test (Claude Code)

* [Odd Narrow §1](../../../Wall-Odd-Narrow.md) [proof-review]. **Lemma S:** $F$ totally real with $h^+(F)$ odd; $d\gg0$ with all finite valuations even $\Rightarrow d\in F^{\times2}$.
* [§2](../../../Wall-Odd-Narrow.md) [proof-review]. **Theorem G:** $h^+(K)$ odd, $J$ real cyclic of degree $2^r$ ramified only at $q$, one prime of $K$ over $q$ with odd $e$ $\Rightarrow h^+(KJ)$ odd. Iterable (later steps need odd $n$). Check [numerical]: `scripts/WALL_odd_helpers_genus.gp` (inert $q$ gives $h^+=1$, split $q$ gives 2).
* [§3](../../../Wall-Odd-Narrow.md) [proof-review]. **Prop. R:** for odd $h^+(K)$, $t=a/c^2$, $N(c^2Y+a)$ a square coprime to ${\rm disc}D$ $\Rightarrow Y+t\in K^{\times2}$. Rational shifts are points of $v^2=N(t+Y)$ up to $p$-adic conditions; honest and projective rational columns coincide there. Cor. R′: $n-3$ such points with $t_j>0$ give $s\in P$. Check [numerical]: `scripts/WALL_odd_helpers_shifts.gp` (19/19 odd-$h^+$ cases square; 16/35 even-$h^+$ cases not).
* [§4](../../../Wall-Odd-Narrow.md) [proof-review]. **Theorem C:** odd $h^+(K)$ and an ES helper field in an odd tower $\Rightarrow$ $\chi_d=0$, no local square test at 2, $S_0$, and the helper is in $L$. Degrees: odd $n\ge11$, $n\ne2^m+1$. [§5] Lemma B: even $h^+(K)$ persists under base change disjoint from $H^+_K$.
* **Break point (CYC$_k$):** rational $u$ with $G_{u^{2k}}$ having a root generating a cyclic $2^r$-field ramified at one prime inert in $K$. Heuristically finitely many (pre-registered failure). Not searched.

<!-- migrated from FRONTS/trinomial-and-PRC.md line 766 -->
