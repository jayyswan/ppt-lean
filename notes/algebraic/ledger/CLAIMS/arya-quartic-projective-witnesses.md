# Arya's quartic projective witnesses (2027-01-01)

- **Field / scope:** Any monic quartic algebra $A=\mathbb Q[a]/f$; settings $\lambda,u$ in the real quadratic fields $\mathbb Q(\sqrt{f(q)})$, $q\in\mathbb Q$ with $f(q)>0$. Degree 4 only. The same slice at degree 5 gives $S_5$ quintic auxiliaries in one instance.
- **Tag:** [exact]. Construction due to Arya; checked and refined by Claude (the discriminant is $4r^4f(1/r-p_3)$).
- **Source:** [Rational Kernels Partners §8.1](../../Wall-Rational-Kernels-Partners.md), notes/algebraic/scripts/WALL_rk_arya_quartic.py

With $v=A+Ba+a^2+ra^3$, the conditions $[v^2]_{a^2}=[v^2]_{a^3}=0$ are linear in $A$ and together quadratic in $B$. Hence $v^2=\lambda(1+ua)$ with $\lambda,u\in\mathbb Q(\sqrt{f(1/r-p_3)})$. Small negative $r$ gives $u\approx-2r>0$. This yields arbitrarily many positive projective settings without the root.
