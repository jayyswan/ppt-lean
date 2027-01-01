# 2026-12-18 - Claude Code (Opus 5.5) - PLAN-wall steps 1-4: A0 settled, A1 literature, henselian form of A_C/A_R

- **Front:** `FRONTS/trinomial-and-PRC.md` (the wall), following `PLAN-wall.md` §4. Write-first: paper proofs only, and no computation was run.
- **Uniform statements:** A0 (specialisation of Level-1 towers), $A_\mathbb C$, $A_\mathbb R$.
- **Outcome `[proof-review]`:**
  - Lemma B and Theorem A: Puiseux coefficients of real trinomial (or degree $\le8$) towers at $F$-points lie in $F$. So specialisation has no exceptional set, and the prescribed-$t_K$ subtlety is gone.
  - Cor. A.3 (scoped negative): a tower anchored at $t_K^\pm$ is equivalent to $\theta\in F$. L1's content is towers anchored elsewhere whose branches reach $t_K$ (radius).
  - Prop. H1–H3: $A_\mathbb R$(point) $\iff$ $R(t)^h\subseteq T_{0^+}(R(t))$; $A_\mathbb C\iff\mathbb C(t)^h\subseteq T_\mathbb C$; $T_{0^+}(F(t))\subseteq\mathrm{PS}_{\rm alg}(F)$, with equality = new node **H**$(F)$. These are "trinomials determine henselianity" statements. The general version (TH) implies the complex trinomial wall over $\mathbb Q$ (F. K. Schmidt).
- **A1:** no source for $A_\mathbb C$, $A_\mathbb R$, or a trinomial henselianity test. The closest are Khovanskii $k$-radicals and the Nagata criterion EP 4.1.3, which needs all coefficients.
- **Not run:** the A2 Belyi-compatible GAP test. It needs explicit models of the maps $u$, so it is not GAP-only.
- **Break point:** **A5 radius**. Germ-level **H** does not control how far a tower stays real; the open/closed bootstrap fails because $F$ is totally disconnected. **H**$(F)$ + A5 $\Rightarrow$ wall.
- **Artifacts:** `notes/algebraic/Wall-L1.md`; node statuses in `PLAN-wall.md` §3; CLAIMS rows Wall-SpecA, Wall-Hensel.

<!-- migrated from LOG/2026-12.md line 299 -->
