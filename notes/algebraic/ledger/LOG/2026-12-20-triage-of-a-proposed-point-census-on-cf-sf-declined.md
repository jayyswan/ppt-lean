# 2026-12-20 · Claude Code · Front 4, triage of a proposed point census on $C_f$/$S_f$ (declined, not run)

- Proposed to Jason: search random totally real $S_D$ inputs ($D=9$–$12$) for certificate points over solvable fields of growing degree. Prior-work check: Ampleness §5 (high-degree shifts with the full drop exist), Sweeps §§1–8, Pairs, Certificate §7(3) ("do not search for curves on $S_f$ for specific $f$").
- [proof-review] Why no outcome moves a node. $C_f$ is a smooth intersection of $D-2$ quadrics in $\mathbb P^{D-1}$ (Ampleness §3), so Lazarsfeld gives geometric gonality $\ge2^{D-3}$. By Frey (Doyle–Poonen Lemma 5.1), $C_f$ has only finitely many points of degree $<2^{D-4}$ over $\mathbb Q$, over all fields at once and solvable or not. For $D\ge9$, $2^{D-4}>3D-7$, so Theorem A/C certificates come from that fixed finite set or have degree $\ge2^{D-4}$ (32 at $D=9$), which no census can sample. Below the threshold counts cannot grow with degree, and a hit would settle one $f$ only (drift stop).
- No script, no computation. The open point is unchanged: produce an exceptional shift without first solving $f$ (Ampleness §5), or node (RD$_f$).

<!-- migrated from LOG/2026-12.md line 645 -->
