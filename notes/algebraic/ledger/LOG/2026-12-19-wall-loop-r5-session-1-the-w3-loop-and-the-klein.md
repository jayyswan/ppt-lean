# 2026-12-19 - Claude Code (Opus 5.5) - Wall-Loop: R5 session 1, the W3 loop and the Klein boundary

- **Front:** `FRONTS/trinomial-and-PRC.md`, main line R5 of `Wall-Review-2026-12-19.md` §3: find a measure that strictly drops around the W3 loop at (B-ar). Write-first.
- **Uniform statement:** which measures on auxiliary fields can decrease around the loop (decisive turn: points on $C_K$/$Y_\Pi$; silent turn: points on the Tschirnhaus curve $T_f\cong X_D$), for which classes of constructions.
- **Computation:** exact loop table only (`notes/algebraic/scripts/WALL_loop_numbers.py`, output `WALL_loop_numbers_out.txt`, <1 s) `[exact]`. $g(T_D)$ by adjunction = Riemann–Hurwitz ($D\le12$); gon$(T_D)\ge(D-2)!/2$ (Lazarsfeld); decisive degrees, genera and gonality match digest 07. No sporadic-point sieve, deliberately (per-instance drift; heuristic count $\ll1$).
- **Outcome `[proof-review]`:**
  - Prop 2.1: degree, $m$ and the 2-part are not decreasing measures. Degree drops only at $D\le5$, matching the ledger's quintic results.
  - Theorem K: for $D\ge6$, Galois-stable pencils on $T_f$ over $kL$ have nonsolvable monodromy ($A_D\not\hookrightarrow\mathrm{PGL}_2$). Equivariant targets with a faithful $A_D$-action have genus $\ge1+D!/168$ (Hurwitz). Non-stable solvable pencils have $\ge D$ inequivalent conjugates.
  - Bring–Jerrard is the $D=5$ stable icosahedral ruling pencil, so it has no analogue for $D\ge6$.
  - Lemma K.4: every solvable pencil factors equivariantly onto a faithful $A_D$-curve (primitive or floor case). The same applies to decisive curves for $d\ge6$.
- **Verdict:** a decided, unconditional scoped no-go (the Klein/Bring–Jerrard mechanism class) and a strictly smaller break point, (GP): non-stable solvable pencils with a real arc. No membership result; the wall's status is unchanged.
- **Next:** the (GP$_6$) GAP test (needs explicit $X_6$, genus 49; one session, pre-registered stop), then the Riemann–Hurwitz attempt on primitive solvable pencils.
- **Artifacts:** `notes/algebraic/Wall-Loop.md`, the script and its output; CLAIMS row Wall-Loop; PLAN-wall status latest+9 and log; FRONT §4; INDEX front 4; IDEAS Lead K.

<!-- migrated from LOG/2026-12.md line 450 -->
