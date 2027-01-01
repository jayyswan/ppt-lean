# 2027-01-01 · Claude (Opus 5.5) · Front 4 · Rational Kernels: witness forcing and Arya's quartic

- Following the user's review: kept Rational Kernels separate, qualified novelty (Elliptic Shifts, Helper After Field, Count Before Searching) and dropped "negative count ⇒ abandon".
- [exact] Arya's degree-4 construction checked. The $a^2,a^3$ conditions are linear in $A$, and one quadratic in $B$ remains. Its discriminant is $4r^4f(1/r-p_3)$, so the settings lie in $\mathbb Q(\sqrt{f(q)})$, with $u\approx-2r>0$ (scripts/WALL_rk_arya_quartic.py). A degree-4 test is uninformative.
- [proof-review] Proposition 3: for any two offset-class curves over $K$, every radical at the crossing lies in the crossing field. So witnesses are forced term by term by geometry, not by the orbit demand, but in the crossing field, where $Z$'s classes are free. Scalar multipliers give projective witnesses. Arc length is outside the class and is governed by Toolkit Escape [conditional].
- [exact] Degree-5 slice ($f=a^5-a-1$, $r=-1/10,-1/7$): the fibre is an irreducible $S_5$ quintic, not isomorphic to the input field (PARI polgalois / nfisisom). Permitted fields were stated; other slices were not searched.
- Claims: rational-kernels-witness-forcing.md, arya-quartic-projective-witnesses.md (credited to Arya). Wall unchanged.
