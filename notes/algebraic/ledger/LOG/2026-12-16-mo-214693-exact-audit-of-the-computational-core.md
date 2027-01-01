# 2026-12-16 - OpenCode (DeepSeek V4.1 Flash Free) - MO-214693: exact audit of the computational core, lefttosolve feasibility

- **Front:** `FRONTS/trinomial-and-PRC.md` (MO 214693)
- **Mechanism tested:** no new mechanism; checked the exact arithmetic behind the claimed negative answer (`trinomial-rounds.md`, Sections 9-10 and the degree-81 computation) and whether the disproof can be filed for the lefttosolve target.
- **Outcome `[exact]`** (all reproduced by `notes/algebraic/scripts/check_trinomial_rounds.py`):
  - `f = X^27 + 2X^9 - 1` irreducible over Q (degree 27), derivative `9x^8(3x^18+2)`, unique real root in (0,1).
  - `N(1+alpha) = -f(-1) = 4` is not a rational cube, so `X^3 - (1+alpha)` is irreducible over `Q(alpha)` (Capelli, p = 3): degree 81, minpoly `(X^3-1)^27+2(X^3-1)^9-1 = f(X^3-1)`, 28 nonzero terms (not a trinomial).
  - `fb mod 3 = h^27`, `h = X^3+2X-1` irreducible mod 3, so all 81 roots form one residue class over the unramified cubic `D = Q_3(theta)`, consistent with local degree `3*27 = 81`.
  - Section 9: `theta^26 = 1+6theta`, `(1+theta)^26 = 7+6theta+3theta^2` mod 9; `l(theta) = 2theta`, `l(1+theta) = 2+2theta+theta^2`, independent modulo F_3.
  - Section 10: in `W = C_3^9 rtimes C_9`, `s^3` and `(as)^3` do not commute and `(as)^9` is nontrivial.
- **Still `[proof-review]`:** the local bound on wild inertia for an *arbitrary* trinomial over `Q_p` (Sections 1-5), the Frobenius/Kummer step (Sections 7-8), and "image of R equals W" (Section 10, first half).
- **Formalization verdict:** no lefttosolve submission is possible today. `tools/lint.py` permits only Mathlib imports after the required one, `formal-conjectures` pins Mathlib as its only dependency, and the OMA format rules ban `attribute`/`notation`/`macro`. TauCeti `NumberTheory/LocalField` (128 files, ~35.6k lines: wild inertia, Hasse-Arf, ramification polygons, Kummer valuation) does hold the background, but it cannot be imported nor cheaply pasted. Bespoke work remains Sections 1-5/8/10 plus the global compositum step.
- **Artifacts:** `notes/algebraic/scripts/check_trinomial_rounds.py`.

<!-- migrated from LOG/2026-12.md line 130 -->
