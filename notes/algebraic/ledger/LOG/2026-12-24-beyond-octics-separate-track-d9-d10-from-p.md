# 2026-12-24 · Claude Code · beyond-octics (separate track) · (D9)+(D10) from P-coefficient quintic graphs

- Trigger: the user's question whether P-coefficient sextic graphs help, then a friend's write-up (six images) showing row B5 closes nonics and decics. Earlier replies in the session had said totally real nonics stay out of reach. That holds only for the power-curve engine x⁹ = sextic, and it is withdrawn.
- Mechanism: P-point u ∈ V(p₁,p₃) with an allowed sign pattern (k+s ≥ 4, r−k+s ≥ 4), a Q_u-isotropic plane in S = {T(v) = T(u²v) = 0} avoiding u (Witt count), a binary cubic giving a P-line in V(p₁,p₃), and a binary quintic giving w ∈ V(p₁,p₃,p₅). Then B5 (Bézier (t², e₇t³+e₉t) × quintic graph) gives w ∈ P, which contradicts T(w) = 0 when deg_P α ∈ {9,10}.
- Outcome: (R5) ⇒ (D9)+(D10) over P, every signature [proof-review] (`notes/beyond-octics/D9-D10-quintic-graphs.md`, with a Lean plan in §8, not compiled; no Lean in the container). Conditional on a toolkit rule, not on a conjecture. The UI side already exists (F5 Graph drags under Jason's Q7 rulings, pushed to main 2026-12-22/23); the open step is adding the rule to `Defs.lean`. No wall effect.
- (R5) is equivalent to one extra dial b in y = x⁵ ± x³ + bx² (the quintic analogue of Lemma Q). b² is the B5 invariant I up to a constant.
- Checks: signature table and exact smooth starting points for all 10 signatures [exact] (`notes/beyond-octics/scripts/d10_b5_sign_points.py` → `.out`). End-to-end run, 17 cases [numerical] (`d10_b5_quintic_check.py` → `.out`).
- Friend's write-up corrected: the plane must lie in S and avoid u (balanced signs needed); the conic + binary-sextic decic route can fail; no recovery step is needed; quintics suffice.
- Lesson (also in memory): when assessing a freed primitive, list every toolkit row that uses it first (here B5/W2 was missed).
- Updated: beyond-octics README, CLAIMS (new row), IDEAS §3 Q7, engines front §2, correction note in `notes/ppt-curves/PLAN-probes-screenlock.md` §4.

<!-- migrated from LOG/2026-12.md line 1007 -->
