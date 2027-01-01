# 2026-12-18 - Claude Code (Opus 5.5) - Wall-Complex: the wall factors into an order-free half and a real-descent half

- **Front:** `FRONTS/trinomial-and-PRC.md`, following `Wall-Ladder.md` §5 and `Wall-Arith.md` §6 (arithmetic inventory). Write-first: paper proofs only, no computation.
- **Uniform statement:** does the wall for $M$ factor into an order-free part and an order-dependent part, and which part do RD and the ladder exclude?
- **Mechanism:** the complex trinomial closure $T_\mathbb C(\mathbb Q)$ contains $M$ and $\mathbb Q^{\rm solv}$. The Tschirnhaus curve $\Gamma_n=\{p_1=\dots=p_{n-2}=0\}$ is geometrically irreducible (it is the Galois closure of the tree dessin $T_n$).
- **Outcome `[proof-review]`:**
  - Thm 1: a trinomial-closed field is algebraically closed iff it is PAC (complex S98.3).
  - Thm 2: wall $\Rightarrow W_\mathbb C$ $\Leftarrow$ $\mathbb Q^{\rm solv}$ PAC; $W_\mathbb C\iff\mathbb Q^{\rm tr}\subseteq T_\mathbb C(\mathbb Q)$; over generic bases $W_\mathbb C$ gives RD $\le1$, so it is arithmetic.
  - Prop 2.2: degree $\le5$ and $A_5/S_5$ sextics lie in $T_\mathbb C(\mathbb Q)$; first open case $A_6/S_6$ sextics.
  - Thm C: $M=\mathbb R_{\rm alg}\iff W_\mathbb C\wedge\mathrm{CRT}(M)$.
  - Prop 3.2: CRT is not excluded by RD or the ladder; $\mathrm{CRT}_5\Rightarrow$ totally real quintics, and it is finer ($S_5\wr C_2$ has no index-5 subgroup); base-agnostic $\mathrm{CRT}_5\Rightarrow\neg$N1$_5$.
  - Cor 4.1: an order-free disproof would refute $\mathbb Q^{\rm solv}$ PAC.
- **Break points:** $W_\mathbb C$ needs $T_\mathbb C$-points on twists of $\Gamma_{n}$ (genus $\ge49$) with no sign condition, and no known existence theorem produces trinomial-tower fields. For $\mathrm{CRT}_5$, the Isaacs reduction has nothing to grip at the first step; the totally real constraint enters only through the Bring composite.
- **Literature:** two web searches (real resolvent degree; real ultraradicals / casus irreducibilis) found nothing on real RD lower bounds. Fichou–Monnier–Quarez arXiv:2607.03408 ("Real radiciality and monoreal extensions", abstract only) is about polynomials with exactly one real root in every real closure, and does not touch trinomials or lower bounds.
- **Artifacts:** `notes/algebraic/Wall-Complex.md`; CLAIMS row Wall-Complex; PLAN-wall §3 status and log; FRONT §4; INDEX; IDEAS Lead Z (with an outreach question for Jason).

<!-- migrated from LOG/2026-12.md line 363 -->
