# 2026-12-21 · Codex (GPT-6) · Front 4, elliptic shifts and unramified squares

- Tried to supply a second simultaneous rational shift in each totally real symmetric input by forcing rational and relative elliptic rank together.
- [proof-review] notes/algebraic/Wall-Elliptic-Shifts.md §§1–2. Two primes with different Frobenius signs suffice. Doubling gives two fixed rational forms at dense primitive slopes. Uses the December 19 Sha finiteness preprint by citation. Leaves $n-5$ forms.
- [proof-review] §§3–5. After fixing the point, one parameter retains geometric group $S_k$. A power substitution makes both norms squares and the quadratic extension unramified everywhere with arbitrary finite prescribed splitting. Test the ordinary class character on (9).
- [proof-review] §§6–7. Comparing two orbits works independently of the rank input. A mixed square suffices with two helpers of degree at most $\lceil n/2\rceil+1$. A congruence procedure produces the helpers.
- [exact] notes/algebraic/scripts/WALL_elliptic_shifts.py passed under Python 3.12, SymPy 1.12. Checked the inverse basis, both norms, real signs, local estimates including 2 and independence of an $S_5$ helper over an $S_{10}$ splitting field.
- Full $P$ only. Forcing a global square for the given input and reading helpers beyond degree eight remain open. No general root acquired. Updated PLAN-wall, INDEX, front 4, CLAIMS and IDEAS. No Lean or frozen-source changes.

<!-- migrated from LOG/2026-12.md line 702 -->
