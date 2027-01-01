# 2026-12-25 UTC · Claude Code (Opus 5.5) · Beyond octics, level-11 modular equation vs sextic families

- Question: does the level-11 modular equation (degree 12, first open level of [H4 §2.3](../../H4.md)) lie identically on the egg hypersurface of [Sextic interactions §2](../../../beyond-octics/Sextic-interactions.md) or the odd-trace hypersurface of [Odd traces §1](../../../beyond-octics/Odd-traces-11-12.md)? Yes would solve 11-division for every modulus in $P$.
- [Level 11](../../../beyond-octics/Level11-modular.md) [exact mod p]: no. 63 inputs (PARI `polmodular` for 20 invariants at three values each, plus Legendre-$\lambda$ factors at three moduli): pole gcd trivial in two charts at three primes, odd-trace rank 105. Controls: the egg input gives gcd degree 1; an input with odd traces zero gives rank 104.
- Scope: egg row and its conic/Bézier degenerations, not the power-5/2 row. The odd-trace test is in each invariant's own coordinate. Field-level landing (other generators) is untested.
- Side facts [exact]: discriminant class $-11$, so Galois's degree-11 resolvent lives over $\mathbb Q(\sqrt{-11})(j)$ and is irrelevant over $P$. 61 of 63 inputs have exactly two real roots, as expected for real moduli.
- Lead: degree twelve in signature (2 real, 5 pairs) would solve level 11 for every modulus. A $P$-line in $V(p_1,p_3,p_5)$ would suffice via a binary septic. Untested.
- Scripts: `notes/beyond-octics/scripts/level11_export.gp`, `level11_egg.py`, `level11_inputs.txt`. README updated. Separate track; not wall progress. No Lean edits.

<!-- migrated from LOG/2026-12.md line 1039 -->
