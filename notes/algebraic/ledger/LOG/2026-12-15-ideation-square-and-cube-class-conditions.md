# 2026-12-15 — Claude Code (Opus 5.5) — Ideation: square- and cube-class conditions

- **Front:** `FRONTS/trinomial-and-PRC.md` (ideation planned in `Nonic-five-eckardt.md`; Lead F)
- **Question:** can M or P satisfy the "trivial class mod k-th powers" conditions shared by the genus-5 Humbert exception (u(s−θ) ∈ M^×K^{×2}) and the A₉ r = 5 cube class (g f_g′(g) ∈ F^×K^{×3})?
- **Outcome:**
  - Both are F-points on Kummer–Veronese varieties X_{k,m} = {x^k ∈ v F[θ]_{≤m}}, the (μ_k)^{n−1}-covers of ℙ^m branched along n osculating hyperplanes, with K_X = π*((n(k−1)/k − m − 1)H) `[proof]`. Intersections of two quadrics have dense L-points (plane sections are quartics) `[proof]`.
  - Humbert curve = D_u/⟨−1⟩, where D_u is the genus-17 two-covering of w² = ±f(x) (as in Hast, arXiv:2009.10313). So Lead F is exactly two-cover descent. Every admissible class is hit by a degree-2 divisor (ambient dP4), and the obstruction is Θ ∩ (c + 2J(M)) = ∅ `[proof]`.
  - Over M one point gives many: the osculating projection from P₀ has degree 5, and fibres with 1 or 3 real points land in M (quintic theorem, `[proof-review]`). For u = 1, P₀ = [1]. Two totally real S₅ quintics (disc 24217): fibres have 1 or 3 real points for all τ ≠ 0, resp. off two small windows `[numerical]`.
  - The cube class's ambient (3,2,9) has K = π*(3H), general type, so it is strictly harder than the Humbert case.
  - Verdict: the same wall, no route; ideation item closed.
- **Artifacts:** `notes/algebraic/Class-conditions-kummer.md`, `notes/algebraic/scripts/HU_osculating.py`, `HU_osculating_out.txt`.

<!-- migrated from LOG/2026-12.md line 114 -->
