# 2026-12-15 — Claude Code (Opus 5.5) — A₉ r = 5: the Eckardt divisor (Lead H, item 2)

- **Front:** `FRONTS/nonics-over-P.md` (open case A; IDEAS Lead H)
- **Mechanism tested:** an F-surface S_{x,L} with a unique Eckardt point has an F-line: the three lines through the point come from a real binary cubic over F `[proof]`. This needs neither 27 real lines nor the PSp₄(3) argument. Count the Eckardt surfaces along a line of the spinor ℙ³ of L's at the certificate's x.
- **Outcome:**
  - Eckardt divisor in ℙ¹⁹ has degree 100 (calibration: generic pencil gives exactly 100) `[numerical]`. Weight 75 gives degree **150** along any spinor line (I(f_s) = s¹⁵⁰ I(f̃_{1/s})) `[proof]`. That corrects the "≤ 300" of the previous session.
  - The actual family has exactly 150 distinct nonsingular points (equal to the generic count) `[numerical]`.
  - 20 are real, and 15 of those have a good real line through the Eckardt point. So there is no sign obstruction `[numerical]`.
  - Monodromy over lines: transitive on all 150, primitive (107-point primitive suborbit), contains a 41-cycle and an odd element, so **S₁₅₀** by Jordan `[numerical perms, exact group theory]`. Three points that loops through L_* never moved were a near-base-point effect: they move under loops through a second base point.
  - v-first form: Eckardt at v means the pencil ⟨B_x, T(v·w²)⟩ on a 4-space U_v has a line in its base quartic, the same condition as Z′ `[proof]`, two double roots checked `[numerical]`.
  - Verdict: an F-point on an irreducible degree-150 surface D_x ⊂ ℙ³. Same wall as Z′ and §5. Lead H item 2 closed. Item 1 (coplanar four) is not recommended without a structural reason.
- **Artifacts:** `notes/algebraic/Nonic-five-eckardt.md`; `notes/algebraic/scripts/N5E_*.py`, `N5E_*.npy`, `N5E_perms.txt`, `N5E_monodromy_out.txt`.

<!-- migrated from LOG/2026-12.md line 102 -->
