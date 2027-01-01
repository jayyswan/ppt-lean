# Odd Towers C′, E, F

- **Field / scope:** (C′) existence step (HJ) open; all $n\ge5$, but needs an $n$-cycle in $G$ (a prime inert in $K$): vacuous for $G=A_n$, $n$ even (audit S1). (E) rank growth not proved; Mordell–Weil cosets give at most two forms whatever the rank (`Wall-Rank-Growth.md` Cor. MW, 2026-12-23, [proof-review]). **Scope (2026-12-23, `Wall-Infinite-Bases.md` §4, [proof-review]):** (F) and the reading "at most two fixed forms on infinitely many generators" are proved for *honest* witnesses over a fixed number field; for projective witnesses (Arena B, any Euclidean base) the object is the union of twists $X_T=R_{K/F}(\Gamma_T)/V$, whose finiteness off the diagonal is open. Full $P$.
- **Tag and source:** **[proof-audited]** 2026-12-22 (`Audit-Entry-Steps-Odd-Towers.md`, same model family; Remark H heuristic); [exact] `notes/algebraic/scripts/WALL_odd_towers_general.py` · `notes/algebraic/Wall-Odd-Towers-General.md`

(C′) $h^+(K)$ odd, $J$ one-step odd-tower field, $t\in\mathcal O_J$, $t\gg0$: $(-1)^nD(-t)$ even valuations off ${\rm disc}D$ + local conditions at ${\rm disc}D$ $\Rightarrow Y+t^\sigma\in(KJ)^{\times2}$; $\ge n-3$ such conjugates $\Rightarrow s\in P$. Contains Odd Narrow C. (E) conjugate quadratic pair honest at $s$ iff $s$ from $E_t(K)$, $E_t$ elliptic over $\mathbb Q$. (F) fixed Galois-stable shift set of size $m$: honest generators $=\Gamma_T(K)$, genus $1+2^{m-1}(m-2)$, finite for $m\ge3$.

<!-- migrated from CLAIMS.md line 333 -->
