# 2026-12-14 — Claude Code (Opus 5.5) — Lead C: smooth cubic vs drawable genus-1 curves

- **Front:** `FRONTS/totally-real-nonics.md` (IDEAS Lead C; `nonic-levels.md` §5–§6)
- **Mechanism tested:** Replace the undrawable $E_\epsilon: dy^2=x^3+x^2+\epsilon$ by an $F$-isomorphic ellipse offset, then read the nine points $\iota(B\cap E_\epsilon)$ on the drawable curve.
- **Outcome:** Isomorphism classes `[exact]`. Every offset of an ellipse is $w^2=t^4+(4a^2-2)t^2+1$, whatever $d$ is, with Legendre $j(a^2)\in[1728,\infty)$, and both real forms occur. $j(E_\epsilon)=-256/(\epsilon(4+27\epsilon))$, so $\epsilon<0$ matches over $F$ and $\epsilon>0$ never matches. Embedding: the isomorphism does not carry $B$, which leaves D3 §5's partner problem. Partner codim against 2 free $(T,d)$ `[count]`: conic 4, Bézier 3, affine ellipse offset 1. No forcing mechanism. Lead C closed as subsumed by D3 §5.
- **Artifacts:** `notes/algebraic/LeadC-smooth-cubic.md`, `notes/algebraic/scripts/C_smooth_cubic.wl`.

<!-- migrated from LOG/2026-12.md line 56 -->
