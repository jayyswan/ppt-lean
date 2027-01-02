# Adaptive cosine pairs · Decidable coefficient search and a 3-adic obstruction

- **Field and scope** Full $P$. Prescribed totally real $K=\mathbb Q(a)$ of odd degree $n\ge5$, group $S_n$, all $a_i>2$. Helper $H_c=C_m+cC_{m-1}$, $m>n$, rational $|c|<1$ with denominators in a fixed finite set.
- **Tag** [proof-review]; inversion (7) rechecked by hand in the 2027-01-02 review; [exact] replay of the small controls.
- **Source** [Adaptive Cosine Pairs §§1–3](../../Wall-Adaptive-Cosine-Pairs.md), [script](../../scripts/WALL_adaptive_cosine_pairs.py).

(A) At each fixed frequency $m$, the set of $c$ for which the pair
identity (2) holds is finite and effectively computable. Three input
conjugates give an $S$-unit equation over a field of degree at most
$8n(n-1)(n-2)$, with $S$ fixed before $c$. Each success gives the pair
and the offset drawing of the prescribed root. No bound on the
frequencies to try, and the unit-equation search may be impractically large.

(B) For each $D\ge0$ and odd $n\ge12(2\cdot3^D-1)+1$ there are
prescribed generators (totally real $S_n$, odd squarefree discriminant,
split at 2) for which every frequency, every $c$ with
$v_3(\operatorname{disc}F)\le1$, and every rational projective change of
rows and columns whose relative 3-adic determinant valuation is at most $D$
fails. Unbounded 3-adic rescaling of the columns removes this local
obstruction, so (B) says nothing about new generators, nonlinear readouts
or unbounded changes.
