# 2026-12-19 · Codex (GPT-6) · Full $P$ via offsets and pointed curves

- Front 4. Tested whether an arbitrary linear relation on ellipse offsets recovers its specified slope in every degree, even when the final curve is singular.
- `[proof-review]` A large circle offset and its subtraction keep the inputs regular and recover the slope via the preceding arc. No primitive-coordinate assumption. The cubic base needs $n-2$ square forms.
- `[proof-review]` If $s\notin P$ has degree $n$ over $L$, every square-class fibre of $s-z$ on $\mathbb P^1(\mathbb Q^{\rm solv})$ has size $\le3n-7$. Complex norms and real projective neighbors give the two bounds.
- `[proof-review]` A single solvable parameter of degree $>3D-8$ on $C_f$ suffices for all real roots of rational irreducible $f$ of degree $D$. For $A_D,S_D$ the test reduces to one square in a number field. Arbitrarily high degree alone fails.
- `[conditional]` Ampleness of $\mathbb Q^{\rm solv}$ implies $P=\mathbb R_{\rm alg}$. Exceptional-shift existence is open. No claim for $M$ or $M_8$.
- Proof and open step in `notes/algebraic/Wall-Offset-Ampleness.md`. `[exact]` SymPy script `notes/algebraic/scripts/WALL_offset_ampleness.py` passed, including contact orders 3 and 4, cyclic gaps, split norms and sign identities.
- Updated CLAIMS, front 4, INDEX and IDEAS. No Lean or frozen-source changes.

<!-- migrated from LOG/2026-12.md line 498 -->
