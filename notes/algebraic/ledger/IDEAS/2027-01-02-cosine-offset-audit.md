# 2027-01-02 · Front 5 · Audit and next test for cosine shifts

[Composition](../../Wall-Cosine-Offset-Composition.md) [proof-review].

1. Audit [Reciprocal Sections §6.1](../../Wall-Reciprocal-Sections.md)
   first for the uniqueness claim. Check the rank induction
   and whether deleting the exceptional image rules out a
   second normalized presentation. The base ranks 20 and
   55 were replayed. The drawing does not rely on uniqueness.
2. Check the joint Hilbert specialization over the prescribed
   shift field, the choice of split primes and the real open.
   Check the local unit hypotheses before transferring the
   order-three obstruction to any other shifted model.
3. The [coefficient replay](../../scripts/WALL_cosine_offset_composition.py)
   works in a specified residue class. It does not determine
   this class for an arbitrary polynomial.

**Completed in scope.** Cosines supply conjugate shifts in
an unbounded family. **Open.** For a prescribed $f$ of degree
$n$, use a totally real cosine field $F$ of degree $>n$ for
one projective identity in [Local Sections §10](../../Wall-Local-Sections.md).
Demand $u$ primitive and totally positive in $F$ and
$v^2=\lambda(1+u(X+c)^2)$ modulo $f$ with $v$ over $F$
and $\lambda\in F^\times$. All the conjugate settings
are then available. Force the individual identity.
[Offset Sweeps](../../Wall-Offset-Sweeps.md) shows why
multiplying over the orbit is insufficient. No existence
claim for an arbitrary prescribed field.
