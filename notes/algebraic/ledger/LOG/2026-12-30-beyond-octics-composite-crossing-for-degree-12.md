# 2026-12-30 UTC · Claude (Opus 5.5) · beyond-octics, composite crossing for degree 12

- Mechanism: one crossing of $y=E(x)$ with rotated $x=H(y)$, $E,H$ $P$-coefficient sextics; target $f\mid H(E(x))-x$ for degree-12 $f$.
- [Composite crossing §1](../../../beyond-octics/Composite-crossing.md): reduces to $\theta\in P[\eta]_{\le6}$, $\eta\in P[\theta]_{\le6}$; square 12×12 system per generator, 10-dim variety $B'_K$ overall.
- §2(A) [numerical] (`beyond-octics/scripts/composite_crossing.py A`): Jacobian rank 12 at 60 digits near Chebyshev data, so totally real degree 12 is reached in codimension 0 over $\mathbb R$ (no trace conditions, no Rolle cap).
- §2(B) [exact mod p] (msolve): fibre counts $N=1,19,330$ for $E,H$ of degree 2,3,4 (field degree 4,6,8), two primes. Degree-12 system timed out.
- Outcome: route, not closure. Break point: a $P$-point on $B'_K$; fibres over a fixed generator are too large for the degree-≤10 closure. Codimension count for level 13 (degree 14): 2.
- Correction (same session): the codimension count $n-12$ and the Porteous fibre (degree 9, $\mathbb Q$) were already in `algebraic/H1.md` and `algebraic/H-deg9.md`; `generalization/MUTUAL-GRAPHS.md` treats the $P$-version through the identity. New here: only the fibre counts 1, 19, 330. Not an all-degree route (bounded parameters).
- Follow-up (same session, wall): checked the Caporaso citation in `Wall-Moving-Gonality.md` §4.3. Thm 2.1 bounds points by base genus, $g$ and modular degree $d$, independent of singular fibres; the (MOG$_3^s$) break point therefore becomes uniformity in $d$, which grows with $k_t$ in case (R1). Recorded in IDEAS.md. No frontier change.

<!-- migrated from LOG/2026-12.md line 1308 -->
