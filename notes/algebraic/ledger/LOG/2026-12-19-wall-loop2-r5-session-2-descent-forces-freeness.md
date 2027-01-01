# 2026-12-19 - Claude Code (Opus 5.5) - Wall-Loop2: R5 session 2, descent forces freeness; Theorem F

- **Front:** `FRONTS/trinomial-and-PRC.md`, R5 main line at the (GP) break point of `Wall-Loop.md`. Write-first.
- **Uniform statement:** which solvable pencils on the Tschirnhaus curve $T_f$ (resp. $C_K$) can descend to $k^{\rm solv}$, for all $D\ge6$ at once.
- **Outcome `[proof-review]`:**
  - Lemma O: a descending subfield has $A_D$-normalised stabiliser, so it is stable or **free**. This strengthens K.3 from $\ge D$ to $D!/2$ conjugates, and it empties the planned (GP$_6$) GAP test, which was therefore not run.
  - Correction: (GP) needs solvable *arithmetic* monodromy. With it, every intermediate curve descends (Lemma A).
  - **Theorem F:** if the maximal free intermediate curve has genus $\ge1$, then $N_f\subseteq\hat\kappa_D k^{\rm solv}$, with $\hat\kappa_D$ fixed. Over $\mathbb Q$ that leaves finitely many targets. Proof: de Franchis for genus $\ge2$; optimal elliptic quotients defined over the End-field for genus 1.
  - Lemma E / Cor. E2: equivariant primitive solvable steps are pullback or module type. The stable segment has degree $\le\lfloor42\chi_D\rfloor$ (11 at $D=6$) and is pullback type. Module type is excluded `[exact]` (`notes/algebraic/scripts/WALL_loop2_module_type.g`, 3 s).
  - The free step is primitive affine of degree $n\ge1+\sqrt{g(Y)}$.
  - Prop. B: $n\le168(g(Y)-1)$ when $p\ge173$. Cor. B1: rigid pencils serve finitely many targets.
- **Table:** `[exact]` (`notes/algebraic/scripts/WALL_loop2_numbers.py`).
- **New break point (GP$_0'$), strictly smaller:** a positive-dimensional family of free primitive affine pencils on one of finitely many fixed curves $Y$ (or $p\le167$ with unbounded $k$), then its twisted $k^{\rm solv}$-points. No membership result; the wall's status is unchanged.
- **Next:** a uniform rigidity attempt for primitive affine families with fixed source ($r\le4$ regime), and a literature check of small-$p$ genus bounds.
- **Artifacts:** `notes/algebraic/Wall-Loop2.md`, the two scripts and their outputs; CLAIMS rows Wall-Loop (amended) and Wall-Loop2; PLAN-wall status latest+10 and log; FRONT §4; INDEX front 4; IDEAS Lead K.

<!-- migrated from LOG/2026-12.md line 464 -->
