# 2026-12-22 · Gonality excludes low-weight families at the Governing Field break point (Claude Code)

* [Helper Gonality §§1–2](../../../Wall-Helper-Gonality.md) [proof-review], built on Offset Gonality Thm 1 and §4. **Interpolation weight**: $b(Y)$ is the least $a+\deg B_1$ over interpolations $Y_i=\psi(\alpha_i)$, where the slots $\alpha_i$ are fixed and distinct and $\psi=A/B$ has degree $a$ over the base, with $B=B_1B_2^2$. Fixed, Möbius and translated generators have $b\le2$, and $Y=\phi(y)^2$ has $b\le2\deg\phi$. Always $b\le n$.
* **Theorem A.** Suppose (T2) holds for an algebraic helper orbit $t$ of degree $k_t\ge2$ over a base curve of gonality $\gamma$ ((T1) implies (T2)). Then $m(m+1)+2\le k_t\gamma$, where $m=\lfloor n/2b\rfloor-2\ge1$. *Why:* the helper curve becomes a curve of projective square witnesses in $X_b$, and conjugating $t$ over the base makes the map nonconstant. This was the pre-registered failure point, and it held.
* Cor. A1, at $k\le n-2$: $b\le2$ is excluded for $n\ge28$ ($\gamma=1$) and $n\ge44$ ($\gamma=2$). In general $b\lesssim\frac12\sqrt{n/\gamma}$ is excluded. Cor. A2: the same holds over rational bases of any dimension (Bertini). Cor. A3: at fixed generators, every helper of degree $\le n$ fails for $n\ge28$; this extends GF Lemma 1 beyond the ES pencil. The exact thresholds are in `scripts/WALL_helper_gonality.py` [exact].
* **Not covered:**
  * weight $\ge b_{\min}$, which includes all of $9\le n\le27$;
  * rigidly split helpers with $k_t=1$, where (T2) can hold over $\bar{\mathbb Q}$;
  * (T3);
  * non-uniruled bases;
  * sporadic preparations.
* **Break point (strictly smaller):** high-weight or rigidly split families over genus $\le1$ that also have the nodes required by Helper Nodes H′. The density route is **not proven dead**. The earlier "closed in practice" wording is amended, since it rested on a heuristic. Named next mechanism: Offset Gonality Thm 1 for a *moving* slot configuration. Wall status unchanged; no root acquired.

<!-- migrated from FRONTS/trinomial-and-PRC.md line 774 -->
