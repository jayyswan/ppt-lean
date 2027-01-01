# 2026-12-19 · Codex (GPT-6) · Front 4, drawing a single offset generator

- Tested a primitive signed sum, a power and hyperbola crossing, Engine S substitutions and arbitrary fixed pencils. Proofs in `notes/algebraic/Wall-Offset-Generators.md`.
- `[proof-review]` In both Chebyshev families all real target roots are in $P$ in every degree. One scalar generates the projective field. All its real conjugates together recover every target root in $P(i)$. The actual generators follow for at most six nonreal roots remaining, including $5\le n\le8$.
- `[proof-review]` This drawing acquires target roots first. For $n\ge9$ the remaining primitive scalar can be taken of degree $2^{d-2}$ over the enlarged solvably closed base. The required sign is positive.
- `[proof-review]` For every $n\ge9$ infinite subfamilies exclude the low-degree five-term substitutions of §§4, 6 for the proposed scalars. The incidence bound (9) gives finiteness for fixed rational pencils for $n\ge8$ and signed-offset level pencils for $n\ge10$.
- `[exact]` Ten checks passed in `notes/algebraic/scripts/WALL_offset_generators.py`. Four traces and square identities passed in `notes/algebraic/scripts/WALL_offset_resolvent.py`. All nineteen earlier checks passed in `WALL_offset_ampleness.py`, `WALL_offset_sweeps.py`, `WALL_offset_pairs.py` in that directory.
- The general generator construction and main wall remain open. Full $P$ only. Updated CLAIMS, front 4, INDEX and IDEAS. No Lean or frozen-source edits.

<!-- migrated from LOG/2026-12.md line 525 -->
