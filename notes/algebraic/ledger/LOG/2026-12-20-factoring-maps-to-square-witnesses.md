# 2026-12-20 · Codex (GPT-6) · Front 4, factoring maps to square witnesses

- Tested the proposed construction by arbitrarily many smaller steps using the correspondence between two outputs over the same preceding data.
- [proof-review] notes/algebraic/Wall-Offset-Towers.md §§1–4. The hyperelliptic factors indexed by even subsets are pairwise nonisogenous. Every nonbirational map over constants retaining $A_D$ from the linear-shift curve to a curve costs $\ge2^{D-3}$ for $D\ge7$. This includes all lines of quadratic forms.
- [proof-review] §§3, 5. On the whole surface the direct lower bound is $2+(D-6)\max(3,\lfloor D/4\rfloor)$ for $D\ge9$. A corresponding estimate holds for binary forms of higher degree.
- [proof-review] §§4–7. The cost for an auxiliary cover depends on its degree over the witness. Galois steps of arbitrary degrees are allowed. A generic finite shift in a quadratic tower requires coefficient degree of order at least $4^D/\sqrt D$.
- [proof-review] §8. Nonlinear curves satisfy (8) with a geometric lift. General hyperplane sections have full sign monodromy for that lift.
- [exact] notes/algebraic/scripts/WALL_offset_towers.py passed the subset, parity, rank, interpolation, sign and substitution tests. Reran notes/algebraic/scripts/WALL_offset_gonality.py and notes/algebraic/scripts/WALL_moving_line.py successfully.
- Full $P$ only. No new root, Lean change or frozen-source edit. Updated PLAN-wall, INDEX, front 4, CLAIMS and IDEAS.

<!-- migrated from LOG/2026-12.md line 617 -->
