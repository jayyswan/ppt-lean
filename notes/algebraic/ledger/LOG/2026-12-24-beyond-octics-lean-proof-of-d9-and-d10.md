# 2026-12-24 UTC · Claude Code (Sonnet 5.5) · Beyond octics, Lean proof of (D9) and (D10)

- [D9-D10 note](../../../beyond-octics/D9-D10-quintic-graphs.md) §0 [Lean]. `Pconstructible.root_Pconstructible_deg10_coeffs` (`Pptc/Algebraic/Decic/AllDecics.lean`): every real root of a nonzero polynomial of degree at most 10 with $P$ coefficients lies in $P$. `lean_verify`: `propext`, `Classical.choice`, `Quot.sound` only, no `sorry`. Unconditional, since `poly_graph` already takes $P$ coefficients (commit `0c0cf1d`).
- Modules in `Pptc/Algebraic/Decic/`: `QuinticEngine` (row B5 crossing), `Resolvent`, `DegreeAtMost10` (minimal polynomial argument), `RootValues`, `RootClasses`, `ConeSets`, `ConePoint` (Lemma 3), `WittCount` and `IsotropicPlane` (Lemma 4), `BinaryQuintic` (Step 4), `TschirnhausDatum`, `AllDecics`.
- Route differs from the note's table in the middle step: the starting point is a value pattern at the complex roots ($\pm1$ on $m=4-s$ real roots each, $0$ on the $n-8$ others, $\pm i$ on pairs), with $T(x_0^2e)=8-(8-4s)^2/n>0$ for $n\ge9$; the definite subspaces are kernels of linear conditions on root values. No signature table or exceptional points are needed.
- Separate track, so `AGENTS.md` §5 does not apply. Not wall progress. Degree $\ge11$ not examined. Note's Scope and Toolkit-status lines marked as superseded. `Pptc.lean` and `Pptc/INDEX.md` updated.

<!-- migrated from LOG/2026-12.md line 1033 -->
