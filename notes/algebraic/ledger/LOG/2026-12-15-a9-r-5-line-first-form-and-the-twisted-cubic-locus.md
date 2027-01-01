# 2026-12-15 — Claude Code (Opus 5.5) — A₉ r = 5: line-first form and the twisted-cubic locus

- **Front:** `FRONTS/nonics-over-P.md` (open case A; follows `Nonic-five-cubic.md`)
- **Mechanism tested:** recast the 27-line construction around a line M of {T(v) = T(v³) = 0}, giving 12 planes N per M, and look for splittings of the 12 into pieces of degree ≤ 8.
- **Outcome:**
  - Line-first identity p₃ = −(T(u)/3)·s·p₂ on N `[proof]`.
  - No pencil member ever has rank ≤ 2, so the §5 6 + 6 split has no analogue `[proof]`.
  - New sufficient locus Z′: the base curve contains a line, 12 = 3 + 9, cubic step. Z′ = geometric progressions V₄ = h·F[g]_{≤3}, and the cubic on V₄ has Waring rank 2 by the residue theorem `[proof-review]`. Normal form: g·f_g′(g) ∈ F^×K^{×3} plus two traces (cube-class condition).
  - Tests `[numerical]`: the fibre over generic g is exactly 2916 = 2²·3⁶ (homotopy, 0 failures); the monodromy orbit is ≥ 200; for signature (5, 2) there are real-type solutions with good conics (p₄ changes sign), so there is no sign obstruction.
  - Verdict: real-feasible, but the same F-point wall (2916-sheeted cover). Untested codim-1 leads: coplanar four (4 + 8), and Eckardt points.
- **Artifacts:** `notes/algebraic/Nonic-five-twisted-cubic.md`; `notes/algebraic/scripts/N5TC_{check,formulas,count,monodromy,monodromy2,real}.py`, `N5TC_{sols,g}_seed.npy`, `N5TC_monodromy_out.txt`.

<!-- migrated from LOG/2026-12.md line 91 -->
