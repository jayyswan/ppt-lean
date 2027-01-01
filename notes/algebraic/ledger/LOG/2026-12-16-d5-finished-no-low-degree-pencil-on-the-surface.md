# 2026-12-16 - Claude Code (Opus 5.5) - D5 finished: no low-degree pencil on the surface of good lines

- **Front:** `FRONTS/totally-real-nonics.md` (B5 lines route, `D5`)
- **Outcome `[proof]`:** D5's open question is answered no.
  - **Uniqueness.** Hodge index allows at most one fibration with fibre Plücker degree ≤ 8 once
    deg > 128 (D₁·D₂ ≤ 128/h < 1). So it is invariant under the whole stabiliser.
  - **No invariant fibres.** A₉ or PSL(2,8) would fix every fibre. No invariant curve of degree ≤ 8
    exists: for A₉ by Hurwitz (genus ≤ 21); for PSL(2,8) by span ≥ 7 plus Castelnuovo (genus ≤ 2).
  - **What it did not need.** No NS(S), no R²; the Galois-invariant-class step is superseded.
- **Outcome `[numerical]`:**
  - **S.** Monodromy saturation gives deg S ≥ 13,946 (2432 real). With fixed loops and injective edges
    only, 13,922 of 13,946 lines are in one component, so S is irreducible.
  - **New components of F₁(X) `[proof]`.**
    - 12,960 ζ₇-planes ⟨L_s, eᵢ − eⱼ⟩;
    - a non-reduced S₉-stable Laurent component ⟨t, 1/t⟩ with Σt^{±1,±3,±5} = 0. Its degree is ≥ 4222,
      in one orbit, so the theorem covers it too;
    - 36 three-dimensional cones through the singular points eᵢ − eⱼ of X.
  - §1's 1466 lines were a mixture of S points and ζ-plane lines.
- **Gap:** Serrano needs smooth ample curves; S may be singular along curves. The nef-and-big version
  was not checked. Still open on this route: F-curves of gonality ≤ 8 that are not in |mH|.
- **Artifacts:** `notes/algebraic/D5.md` §9; `scripts/D5_monodromy.py`, `D5_monodromy_verify.py`,
  `D5_laurent.py`; `HANDOFF-alg-D5.md`.

<!-- migrated from LOG/2026-12.md line 192 -->
