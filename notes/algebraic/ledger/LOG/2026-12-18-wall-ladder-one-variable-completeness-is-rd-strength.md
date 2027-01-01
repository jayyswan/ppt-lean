# 2026-12-18 - Claude Code (Opus 5.5) - Wall-Ladder: one-variable completeness is RD-strength

- **Front:** `FRONTS/trinomial-and-PRC.md`, following `Wall-Arith.md` §§3.2, 6. Write-first: paper proofs only, no computation (the statements are about classes of fields and proofs).
- **Uniform statement:** `Wall-Arith.md` §3.2 says the one-variable nodes ($A_\mathbb C$, $A_\mathbb R$, **H**) are untouched by RD. Is that right?
- **Mechanism:** a constant field of transcendence degree $j$ hides $j$ variables. $\overline{K(c_{\le j})}\cong\mathbb C$ (Steinitz), so one-variable completeness climbs one variable at a time.
- **Outcome `[proof-review]`; the verdict was wrong:**
  - Theorem E: $A_\mathbb C(\mathbb C)\Rightarrow\mathrm{RD}\equiv1$, and $\le4$ with octics.
  - Prop 2.1: **H**$(R)\Rightarrow A_\mathbb C(R(i))$. So **H**$(\mathbb R)$, $A_\omega(\mathbb R)$ and (TH) imply RD $\equiv1$, and are false conditionally.
  - Algebraic-constant versions are bottom rungs; conditionally some rung below $n_0$ fails, so their proofs must be arithmetic.
  - Theorem L: $W^{(n)}\iff W^{(0)}\wedge A^{(0)}\wedge\dots\wedge A^{(n-1)}$. Prop 3.2: **H**$(R_{j+1})\Rightarrow A^{(j)}$ (Tarski and o-minimal continuity). N1 for quintics sits at rungs $\le2$ or a pencil over $R_2$.
- **Verdict:** no geometric (constant-agnostic) node is left on the wall map. Every surviving route is arithmetic, conditionally on RD unbounded. Nothing unconditional about $M$.
- **Literature:** one web search found no source; this may be folklore in RD.
- **Artifacts:** `notes/algebraic/Wall-Ladder.md`; CLAIMS row Wall-Ladder; PLAN-wall §3 status and log; FRONT §4; INDEX; IDEAS Lead Y.

<!-- migrated from LOG/2026-12.md line 350 -->
