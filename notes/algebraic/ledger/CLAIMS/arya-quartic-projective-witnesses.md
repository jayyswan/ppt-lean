# Arya's quartic projective witnesses (2027-01-01)

- **Field / scope:** Any monic quartic algebra $A=\mathbb Q[a]/f$; settings $\lambda,u$ in the real quadratic fields $\mathbb Q(\sqrt{f(q)})$, $q\in\mathbb Q$ with $f(q)>0$. Degree 4 only. At degree 5 the same coordinate slice (a hyperplane with contact order 3 at the known point of the degree-8 genus-5 projective witness curve, leaving 5 residual points) gave irreducible $S_5$ quintics in two instances; this is evidence about that pencil only.
- **Tag:** [exact]. Construction due to Arya; checked and refined by Claude (the discriminant is $4r^4f(1/r-p_3)$).
- **Source:** [Rational Kernels Partners §8.1](../../Wall-Rational-Kernels-Partners.md), notes/algebraic/scripts/WALL_rk_arya_quartic.py

With $v=A+Ba+a^2+ra^3$, the conditions $[v^2]_{a^2}=[v^2]_{a^3}=0$ are linear in $A$ and together quadratic in $B$. Hence $v^2=\lambda(1+ua)$ with $\lambda,u\in\mathbb Q(\sqrt{f(1/r-p_3)})$. Small negative $r$ gives $u\approx-2r>0$. This yields arbitrarily many positive projective settings without the root.
