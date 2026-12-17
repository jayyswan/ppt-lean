# P8 checkpoint (a): the twisted Fano scheme $F(Q_{5,K})$ (2026-12-17)

Option (a) of the P8 Session-124 checkpoint (`ledger/IDEAS.md` Lead D item 1; `S123.5`). It asks for
the smoothness, canonical class and rationally connected subfamilies of $F(Q_{5,K})$ and
$\mathrm{Sec}_4(D_K)$. These are the two line families of `S122.4`, and both close $K$ if they have
a $P$-point. Options (b) and its extension are already closed (`Cubic-type-rows.md`, `Row-census-2.md`).

**Mechanism tested.** A $P$-line on $Q_{5,K}$ along which $Q_4$ has a real root gives $K\subset P$
(`S122.4`). The test asks whether such lines have a *structured* source that the general count misses:

- a rational singular point of $Q_{5,K}$ (a vertex for lines);
- a point where the cone of lines through it drops below degree $h! = 120$;
- an excess component of $F$;
- an $S_9$-invariant subvariety of $Q_5$ with low-degree line families.

Any one of these could have failed the "no route" expectation.

**Verdict: no structured route; (a) is the per-member wall.**
- $Q_5$ is **not** smooth. It is singular along 280 block lines, and so is $Q_4$ (§2) `[exact]`.
- No $F$-point of $\mathbb P(K^0)$ lies on these lines when $K/F$ is primitive (Lemma 1) `[proof]`.
- $F = F_1(Q_5)$ has pure dimension 6 (§3) `[exact mod p]` + `[proof]`. So $F$ is a local complete
  intersection with $\omega_F = \mathcal O_F(7)$ and Plücker degree $46{,}625$ `[exact]`.
- Lines through any point of $Q_5$ form a cone of degree 120, at general points and on the
  singular lines alike.
- The 4-secant family reduces to the same thing: one can force a rational double point on a
  member $X_L$, but that still gives a degree-120 cone (§4).

The only P8 option left is (c), re-targeting.

Labels: `[exact]` exact over $\mathbb Q$ (Singular, SymPy); `[exact mod p]` Gröbner over
$\mathbb F_{32003}$ and $\mathbb F_{1000003}$ for random choices; `[proof]` complete argument here;
`[unchecked]` stated but not verified.

## 1. Set-up

$K/F$ is a nonic field, and $K^0$ is its trace-zero space, so $\mathbb P(K^0) \cong \mathbb P^7_F$.
Write $p_k(z) = \mathrm{Tr}(z^k)$. The two forms are $Q_4 = 6p_4 - p_2^2$ and
$Q_5 = 18p_5 - 5p_2p_3$, with $D_K = \{Q_4 = Q_5 = 0\}$ (Tschirnhaus variety of $C(x)^3 + A(x)$,
`S77.1`). In the split model ($z \in \mathbb C^9$, $\sum z_i = 0$) and in terms of elementary symmetric functions:
$$Q_5 = 30\,(3e_5 - 2e_2e_3), \qquad Q_4 = 8\,(e_2^2 - 3e_4)\qquad\text{`[exact]`, `scripts/Q5F\_identities.py`}.$$
`S122.4` showed numerically that real lines on $Q_5$ form a 6-dimensional primitive family, with
$Q_4|_\ell$ real-rooted on about 92% of them.

## 2. Singular locus `[exact]`

At a singular point the gradient restricted to $\sum z_i = 0$ vanishes. So
$g(z_i) = 90z_i^4 - 15p_2z_i^2 - 10p_3z_i$ is independent of $i$, and $z$ takes $k \le 4$ distinct
values. For $Q_4$ the corresponding $g(z) = 24z^3 - 4p_2 z$ allows $k \le 3$. All 18 value patterns
were solved over $\mathbb Q$ (`scripts/Q5F_sing_partitions.sing`, output `_out.txt`), saturating by
distinctness:

| pattern | $\operatorname{Sing}Q_5$ | $\operatorname{Sing}Q_4$ |
| --- | --- | --- |
| $(3,3,3)$ | the line $a\mathbf 1_{B_1} + b\mathbf 1_{B_2} + c\mathbf 1_{B_3}$, $a+b+c = 0$ | same |
| $(6,3)$ | the point $(1^6, (-2)^3)$ | same |
| all 16 others | none | none |

So $\operatorname{Sing}Q_5 = \operatorname{Sing}Q_4 = \bigcup_\pi L_\pi$. This is a union of **280 block lines**,
one for each partition $\pi$ of $\{1..9\}$ into three triples. The 84 points of type $(6,3)$ lie on them.

**Why both forms vanish on $L_\pi$ (hand check).** On $L_\pi$ the characteristic polynomial is
$(x^3 + ux + v)^3$. So $e_2 = 3u$, $e_3 = -3v$, $e_4 = 3u^2$, $e_5 = -6uv$, and
$3e_5 - 2e_2e_3 = 0 = e_2^2 - 3e_4$. Hence $L_\pi \subset D_K$ as well. In the twisted model
$L_\pi = \mathbb P(k^0)$ for a cubic subalgebra $k \subset K$.

**Local type** (`scripts/Q5F_cone.sing`, point $(1^3, 2^3, (-3)^3)$):
- $Q_5$ has multiplicity exactly 2 along $L_\pi$;
- the Hessian has rank 6, with kernel spanned by $p$ and the direction of $L_\pi$, so the transversal
  singularity is an ordinary double point ($A_1$ along a curve);
- the lines of $Q_5$ through a point of $L_\pi$ form a 2-dimensional cone of degree
  $120 = 2\cdot3\cdot4\cdot5$, a complete intersection.

**Lemma 1 (no singular point descends)** `[proof]`. Let $K/F$ have no intermediate field (primitive
Galois group, e.g. $A_9$, $S_9$, $\mathrm{PSL}(2,8)$, $\mathrm{P\Gamma L}(2,8)$). Then every $F$-point
of $\mathbb P(K^0)$ has 9 distinct coordinates, so it avoids $\operatorname{Sing}Q_5$, every $L_\pi$, and
every coordinate-coincidence locus.

*Proof.* A nonzero $z \in K^0$ is not in $F$, so it generates $K$ and has 9 distinct conjugates. A
point of $L_\pi$ has repeated coordinates. $\square$

**Scope.**
- Over $P$ the hypothesis is harmless. If $K\otimes_{\mathbb Q} P$ is not a primitive degree-9
  field, a root of $K$ has degree $\le 8$ over $P$, or lies in a cubic tower over $P$; either way
  $K \subset P$.
- Imprimitive $K$ (a cubic subfield) has the $\mathbb Q$-line $\mathbb P(k^0) \subset D_K$, but such
  $K$ are solvable and already in $L$.
- Lemma 1 also kills any rational vertex for cones of lines on $Q_{5,K}$, $Q_{4,K}$ or $D_K$.

## 3. $F$ has pure dimension 6; canonical class and degree

Every component of $F$ has dimension $\ge 6$, because $F$ is the zero scheme of a section of the
rank-6 bundle $\mathrm{Sym}^5S^*$ on the 12-dimensional $G(2,8)$.

**Claim:** no component has dimension $\ge 7$ `[exact mod p]` + `[proof]`.

**Inputs.**
- (i) Lines through a random point of $Q_5$ form a curve of degree 120
  (`scripts/Q5F_conegen.sing`, $p = 32003$ and $1000003$).
- (ii) For three random $\mathbb P^4 \supset \Pi$, no line of $Q_5$ lies in the $\mathbb P^4$ and meets
  the plane $\Pi$. This is a general translate of the Schubert cycle $\sigma_{4,3}$ (5 unknowns,
  6 equations, Gröbner basis $= 1$; `scripts/Q5F_puredim.sing`).

**Argument.** Let $Z$ be a component of dimension $z \ge 7$, and let $W \subset Q_5$ be the union of
its lines.

- **Case $W = Q_5$.** The lines of $Z$ through a general point form a family of dimension
  $\ge z - 5 \ge 2$. This contradicts (i) by semicontinuity.
- **Case $\dim W \le 5$, $z \ge 8$.** Through a general point of $W$ the lines form a family of
  dimension $\ge z - 4 \ge 4$, so $W$ is a $\mathbb P^5$. A hypersurface in $\mathbb P^7$ that contains
  a $\mathbb P^5$ is singular along a locus of dimension $\ge 2\cdot5 - 7 = 3$. But
  $\dim\operatorname{Sing} Q_5 = 1$. If $\dim W \le 4$, the fibre dimension $\ge z - 3$ exceeds
  $\dim W - 1$, which is impossible.
- **Case $\dim W \le 5$, $z = 7$.** Write $[Z] = c_5\sigma_5 + c_{41}\sigma_{41} + c_{32}\sigma_{32}$,
  with all $c \ge 0$. Then:
  - $c_5 = Z\cdot\sigma_{6,1} = 0$: no line of $Q_5$ passes through a general point of $\mathbb P^7$;
  - $c_{41} = Z\cdot\sigma_{5,2} = 0$: a general line misses $W$, which has codimension $\ge 2$;
  - $c_{32} = Z\cdot\sigma_{4,3} = 0$ by (ii).

  So $[Z] = 0$, which is absurd. $\square$

**Consequences.** $F$ is a 6-dimensional local complete intersection, and
$\omega_F = (\omega_G\otimes\det\mathrm{Sym}^5S^*)|_F = \mathcal O_F(-8+15) = \mathcal O_F(7)$. This
holds as the dualizing sheaf, with no smoothness needed. It replaces the
"[Recalled; $Q_5$'s singularities not checked]" of `Cubic-type-rows.md` §5.

By Schubert calculus, $\deg F = \int_{G(2,8)} c_6(\mathrm{Sym}^5S^*)\,\sigma_1^6 = 46{,}625$, and
$\omega_F^6 = 7^6\cdot 46{,}625$ `[exact]`. The controls give 27 lines on a cubic surface and 2875
on a quintic threefold (`scripts/Q5F_schubert.py`).

$F$ is smooth at general points: `S122.4` found tangent rank 6 at 120 real lines.

*Not checked:* whether $F$ has canonical singularities. If it does, $F$ is of general type.
Lines meeting $\operatorname{Sing}Q_5$ form a 3-dimensional locus of $F$, namely
$280 \times (1 + 2)$.

## 4. Structured sources of $P$-lines, one by one

1. **Rational singular point, as a vertex.** None, by Lemma 1.
2. **Lines through a $P$-point $p$ of $Q_{5,K}$.** $P$-points are dense, since a $P$-line cuts a
   quintic and $P$ has its real roots. But the cone of lines through $p$ is a complete intersection of
   type $(1,2,3,4,5)$: a curve of degree 120 at general $p$. On $L_\pi$ it is a $(2,3,4,5)$ surface,
   also of degree 120. A $P$-point on it costs a 0-cycle of degree 120. This is `S123.2`'s $h!$ for
   $h = 5$.
3. **Points where the cone degenerates.**
   - A reducible cone needs $Q_2(p;\cdot)|_{T_p}$ of rank $\le 2$, which is 10 conditions on the
     6-fold.
   - Dropping the quadric condition entirely needs 21 conditions.
   - Neither happens at a general $P$-point.
4. **Invariant subvarieties of $Q_5$.** The degree-$\le 5$ invariants on $K^0$ are generated by
   $p_2, p_3, p_4, p_5$, and $Q_5$ is a combination of $p_5$ and $p_2p_3$ alone. So the invariant
   complete intersections inside $Q_5$ are:
   - $V(p_3, p_5)$, which is `D5.md`'s $X$. Its good line component is the surface $S$, already
     closed (no pencil of degree $\le 8$; the theorem also covers the Laurent component). Its cones
     have vertices $e_i - e_j$, with repeated coordinates, so by Lemma 1 they never descend;
   - $V(p_2, p_5)$, which has no real points, since $p_2$ is definite for totally real $K$.

   For $\mathrm{PSL}(2,8)$ there are extra invariants in degrees 4 and 5, not enumerated here; see §5.
5. **4-secants ($\mathrm{Sec}_4(D_K)$, dimension 8).**
   - A 4-secant is a line on $X_L = \{Q_5 + L\,Q_4 = 0\}$ for some linear form $L$. Then
     $Q_4|_\ell \mid Q_5|_\ell$, and the 4 points of $Q_4|_\ell$ lie on $D_K$.
   - The freedom in $L$ allows one forced singularity `[proof]`. For a $P$-point $p$ with
     $Q_4(p) \ne 0$, put $\lambda = -Q_5(p)/Q_4(p)$ and
     $L = -(\nabla Q_5(p) + \lambda\nabla Q_4(p))/Q_4(p)$. Then $X_L$ is singular at $p$; by Euler,
     $L(p) = \lambda$ is consistent.
   - The lines through that double point form a $(2,3,4,5)$ surface of degree 120.
   - A triple point would need the Hessian of $Q_5 + L Q_4$ at $p$ to vanish on $T_p$: 21 further
     conditions on the 7 free coordinates of $p$.
   - So $L$ buys exactly one vertex, of the same degree as in item 2.
   - The weaker secant forms (a $P$-line meeting $D_K$ in a real point of degree $\le 4$ over $P$)
     are equivalent to $D_K(P) \ne \varnothing$ itself `[proof]`, because $P$ contains real points
     of degree $\le 8$.

## 5. Consequences and what would reopen (a)

- **P8 checkpoint:** (a) is closed as *no structured route*. The per-member core stays a $P$-point
  on a 6-dimensional lci target with ample $\omega$, or equivalently on $D_K$ ($K_D = \mathcal O(1)$).
  This is the same wall as the meta-results (`INDEX` §1). Of the checkpoint options only (c),
  re-targeting, remains.
- **Reopening (a)** would need one of two things:
  - a $P$-rational cone of lines of degree $\le 8$;
  - a positive-dimensional unirational subvariety of $F$ defined over $F$, with a real line on which
    $Q_4$ changes sign.

  The only candidates not enumerated here are $\mathrm{PSL}(2,8)$-invariant complete intersections
  in $Q_5$ built from the non-symmetric degree-4 and degree-5 invariants. If attempted, start with
  Molien's series for $\mathrm{PSL}(2,8)$ on the 8-dimensional representation. Not recommended
  without a structural reason: every invariant subfamily found so far (`D5`'s $S$, the
  Eckardt and twisted-cubic loci of `nonics-over-P`) has been of general type or had huge monodromy.
- **By-product for other fronts:** $\operatorname{Sing}D_K \supseteq \bigcup L_\pi$, and the block
  lines are the only singularities of $Q_4$ and $Q_5$. Every $D_K$-based argument may therefore
  assume that the $F$-points are smooth points of $Q_4$ and $Q_5$ (Lemma 1).

## Scripts

All in `notes/algebraic/scripts/`, with `_out.txt` outputs.

| Script | What it checks |
| --- | --- |
| `Q5F_sing_partitions.sing` | singular locus, all 18 value patterns, $Q_5$ and $Q_4$, over $\mathbb Q$ |
| `Q5F_cone.sing` | multiplicity, Hessian rank and cone of lines at a block-line point |
| `Q5F_conegen.sing` | cone of lines at a random point mod $p$ |
| `Q5F_puredim.sing` | the $\sigma_{4,3}$ emptiness test mod $p$ |
| `Q5F_schubert.py` | Plücker degree, with controls |
| `Q5F_identities.py` | the $e_k$ identities and vanishing on $L_\pi$ |
