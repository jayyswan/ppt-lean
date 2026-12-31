# Families of doubled points for the cyclic offset test

2026-12-30 UTC · Claude Code (Opus) · Front 4 · full $P$ · [proof-review]

> **Prior work (correction, same day).** The family question here is the
> centered-form case of the family node **(MOG$_3$; $F$)** of
> [Moving Gonality §4.2](Wall-Moving-Gonality.md), with forms
> $X^2+1/u_\sigma$. Proposition F1 is the fixed-slot case of
> [Offset Gonality Theorem 1](Wall-Offset-Gonality.md), which is stronger
> for $n\ge28$. Proposition F2 and the Möbius sublocus of §4 are covered
> by Moving Gonality (D2)–(D3). §3 is kept as a self-contained check in the
> centered shape, but it is **not new**. The new content is §1, the
> polynomial form in §2 and §5. The break point (F-mix) is the
> non-isotrivial case (MOG$_3^s$) of Moving Gonality §4.3, not a new node.

## 0. Mechanism, gate and test

**Missing construction in $P$.** [Global Factors §8.3](Wall-Global-Factors.md#L852)
needs a generator $t$ of the prescribed odd-degree field $K$ and a
totally positive $u$ with at least $n+1$ distinct conjugates in an
admissible helper $J$ (real, cyclic of 2-power degree $m$, inside
$\mathbb Q(\zeta_q)$, $q$ inert in $K$) such that
$$
            1+ut^2=w^2\qquad\text{in }KJ .                         \tag{10}
$$
The conjugate metrics $Y^2+1/u^\sigma$ then give the signed offset
reading and the prescribed root. By [Cyclic Torsion §4](Wall-Cyclic-Torsion.md)
[proof-audited] and [its audit §2](Audit-Cyclic-Torsion-Frobenius.md),
(10) is equivalent to $[P-O]\in2\operatorname{Jac}(C)(J)$ for the point
$P=(u,\cdot)$ of $C:y^2=f(x)=N_{K/\mathbb Q}(x+1/t^2)$. Here $[P-O]$ has
infinite order and is new modulo division from proper subfields.

**Mechanism.** An infinite supply of solutions of (10) would come from
an **algebraic family**: a curve of geometric genus at most one, defined
over $\mathbb Q$, on the variety of all solutions $(t,u,w)$. Rational
curves give points over $\mathbb Q$ by parametrization, and elliptic
curves of positive rank do too. Such a family would make (10) a
specialization problem instead of a sporadic-point problem.

**Uniform statement (relevance gate).** (F) *For $n\ge5$, the solution
variety $\mathcal W_{K,J}$ of §2 contains a curve of genus at most one,
outside the scaling orbits and the trivial loci, along which $t$ is
primitive in $K$ and $u$ has at least $n+1$ distinct conjugates.*
A proof of (F) for all eligible $K$, with a real arc on which $u$ is
totally positive, would settle the full wall through §8.3. A disproof is a no-go for every family construction of the point.
That leaves only sporadic points, for which no method is known.

**Test that can fail.** §3 tries to exclude the families whose $t$, or
whose $u$, moves only by a scalar. The test fails if some such family
survives the genus count.

**Outcome.** (i) With the local tests of §8.3 the helper needs no list
$T$. The point test is exactly an honest point of $C$ over $J$ near the
rational point $(0,1)$ at finitely many places, and every such point is
automatically doubled (§1). (ii) The solution variety has a scaling
action, and (10) is a polynomial identity over $J$ (§2). (iii) Families
whose $t$ moves only by a scalar, or whose $u$ moves only by a scalar
(with at least four distinct conjugates), are single scaling orbits
(§3) [proof-review]. **Break point:** curves of genus at most one on
which both projective classes $[t]\in\mathbb P^{n-1}$ and
$[u]\in\mathbb P^{m-1}$ move (§4). The point problem itself is open.

## 1. Local tests give honest doubled points [proof-review]

**Lemma R.** Let $J$ be real cyclic of degree $2^r$ and ramified at
exactly one finite prime. Let $S$ be a finite set of rational primes
containing 2. If $u\in J$ is close to 0 at all places over $S$ and
$D(u)=N(1+ut^2)$ has even valuation at every finite prime of $J$
outside $S$, then $D(u)\in J^{\times2}$. Thus $(u,\sqrt{D(u)})\in C(J)$
up to the change of coordinates of [Cyclic Torsion §1](Wall-Cyclic-Torsion.md).

*Proof.* Near $u=0$, $D(u)$ is close to $D(0)=1$, so it is a local square
at every place over $S$. This includes the places over 2, once the
closeness exceeds $v(4)$. Hence $J(\sqrt{D(u)})/J$ is unramified at all
finite places. The assertion of [Global Factors §8.2](Wall-Global-Factors.md#L805)
holds over $\mathbb Q$ with **empty** $T$, since $\mathbb Q$ has no
nontrivial quadratic extension unramified at all finite primes.
Every step of the tower
$\mathbb Q\subset J_1\subset\dots\subset J$ is quadratic and ramified at
exactly one finite prime. The induction of §8.2 therefore applies and
shows that $J$ has no nontrivial quadratic extension unramified at all
finite places. $\square$

The list $T$ of §8.2 is needed only over $K$, to pass from the norm
$D(u)$ to (10) in $KJ$. So the sufficient point test of §8.3 is
**equivalent** to the following. There is a point $P\in C(J)$ with $u$
having at least $n+1$ distinct conjugates, totally positive, and close
to $0$ at the places over $S\cup T_0$. Combined with
[audit §2](Audit-Cyclic-Torsion-Frobenius.md) $(\ast)$:

> On $C(J)$, a sufficiently small adelic neighbourhood of $(0,1)$ at
> $S\cup T_0$ lies in $O+2\operatorname{Jac}(C)(J)$.

This is a Selmer phenomenon: the local conditions and §8.2 kill the
$x-T$ image. It shows that the doubling in the assignment costs nothing
beyond an honest $J$-point near $(0,1)$. The cost is entirely the
existence of a $J$-point of a fixed curve of genus $(n-1)/2$, with
enough conjugates, over some admissible $J$.

## 2. The solution variety [proof-review]

Let
$$
 \mathcal W_{K,J}=\{(t,u,w):\ t\in K,\ u\in J,\ w\in KJ,\ w^2=1+ut^2\},
$$
viewed by Weil restriction as a variety over $\mathbb Q$ of dimension
$n+m$. Over $\overline{\mathbb Q}$ its coordinates are slots $t_i$,
$u_\sigma$ and $w_{i\sigma}$ with $w_{i\sigma}^2=1+u_\sigma t_i^2$. The
points needed are $\mathbb Q$-points with $t$ primitive and $u$ having
at least $n+1$ distinct conjugates. The direct identity needs no local
tests, so here $J$ may be **any** Galois totally real field inside
$P_{\rm Alg}$.

* **Scaling.** $c\cdot(t,u,w)=(ct,u/c^2,w)$ for $c\in\mathbb G_m$
  preserves $\mathcal W$ and the metrics up to the positive scalar
  $c^2$. Each solution gives a rational curve of solutions. These
  orbits carry no new metrics, so the relevant object is
  $\mathcal W/\mathbb G_m$, of dimension $n+m-1$. Only the products
  $z_{i\sigma}=u_\sigma t_i^2$ matter, a rank-one matrix with every
  $1+z_{i\sigma}$ a square.
* **Trivial loci.** $u=0$ ($w=\pm1$) and $t=0$. Over $\mathbb Q$, a
  slot of $t$ (or of $u$) vanishes only if all do, because $K$ and $J$
  are fields.
* **Polynomial form.** For a fixed $t$ put $f=N(x-a)$, $a=-1/t^2$. By
  the norm computation of [Cyclic Torsion §1](Wall-Cyclic-Torsion.md),
  (10) holds iff
  $$
            f(x)=h(x)^2+(x-u)\,s(x)^2,\qquad h,s\in J[x],\ \deg h,\deg s\le g, \tag{$\star$}
  $$
  with $s$ monic. Indeed, if $u-a=r(a)^2$ with $\deg r<n$, reduce
  $r^2-(x-u)$ modulo $f$. Conversely, evaluate $(\star)$ at $a$. For a
  fixed $f$ the solutions of $(\star)$ over $\overline{\mathbb Q}$ form
  the curve $D_t/\{\pm1\}$, where $D_t$ is the unramified
  $(\mathbb Z/2)^{n-1}$-cover of $C$ of genus $1+2^{n-2}(n-3)$. Over
  $\mathbb Q$ the only automorphisms of $D_t$ in the sign group are
  $\pm1$. The $S_n$-stable subgroups of $(\mathbb Z/2)^n$ are $0$,
  $\langle\mathbf 1\rangle$, the even vectors and everything, so the
  only rational quotients are $C$ and $D_t/\pm1$.

## 3. Families that move by a scalar [proof-review]

Let $\Gamma$ be an irreducible smooth projective curve over
$\overline{\mathbb Q}$ of genus $\gamma$, with functions $t_i,u_\sigma$
satisfying $1+u_\sigma t_i^2\in\overline{\mathbb Q}(\Gamma)^{\times2}$
for all $i\le n$ and $\sigma$. Assume the $t_i^2$ are pairwise distinct
and nonzero as functions. Assume at least $m'$ of the $u_\sigma$ are
pairwise distinct and nonzero.

**Two genus formulas.** For distinct nonzero constants $c_1,\dots,c_k$
the curve $w_j^2=1+c_jv$ ($j\le k$) is a $(\mathbb Z/2)^k$-cover of the
$v$-line, branched at the $k$ points $-1/c_j$ with inertia $e_j$ and at
$\infty$ with inertia $\sum e_j$. It is irreducible, and
Riemann–Hurwitz gives
$$
            g_k=1+2^{k-2}(k-3).
$$
So $g_n\ge17$ for $n\ge5$, and $g_k\ge5$ for $k\ge4$, while $g_3=1$.

**Proposition F1 ($t$ moves by a scalar).** If $t_i=c\,t_i^0$ with
constants $t_i^0$ and one function $c$, then either every
$v_\sigma=c^2u_\sigma$ is constant, so that $\Gamma$ lies in the scaling
orbit of a solution at $t^0$, or $\gamma\ge g_n$.

*Proof.* $1+v_\sigma(t_i^0)^2=1+u_\sigma t_i^2$ is a square for every $i$.
A nonconstant $v_\sigma$ maps $\Gamma$ onto the curve of the formula
with $c_i=(t_i^0)^2$, of genus $g_n$. $\square$

**Proposition F2 ($u$ moves by a scalar).** If $u_\sigma=c\,u_\sigma^0$
with constants $u^0_\sigma$, $m'\ge4$ of them distinct, then either
$\Gamma$ lies in one scaling orbit or $\gamma\ge g_{m'}\ge5$.

*Proof.* Put $s_i=c\,t_i^2$. Then $1+u_\sigma^0s_i=1+u_\sigma t_i^2$ is
a square for every $\sigma$. A nonconstant $s_i$ maps $\Gamma$ onto the
curve of the formula with the $m'$ distinct $u^0_\sigma$, of genus
$g_{m'}$. If every $s_i$ is constant, then $t_i^2/t_j^2$ is constant,
so $t_i=c'\,t_i^0$ for constants $t_i^0$ (with $(t_i^0)^2=s_i$) and the
function $c'=t_1/t_1^0$, which satisfies $c'^2=1/c$. We are in F1 with $v_\sigma=c'^2u_\sigma=u^0_\sigma$
constant. $\square$

**Consequence.** For $n\ge5$ and $u$ with at least four distinct
conjugates, every curve of genus at most one in $\mathcal W_{K,J}$
along which $[t]$ or $[u]$ is constant is a single scaling orbit. So it
carries only one family of metrics. This includes every $\mathbb Q$-curve
whose $t$ is a scalar multiple of a fixed generator, and every curve
whose $u$ is a scalar multiple of a fixed helper element. Both
excluded cases need nothing from the arithmetic of $J$.

**Scope.** These are geometric statements over $\overline{\mathbb Q}$. They
exclude neither sporadic points nor curves of genus at least two with
many rational points, and they do not touch the mixed case.

## 4. Break point

**(F-mix).** Does $\mathcal W_{K,J}/\mathbb G_m$, for $n\ge5$, contain a
curve of genus at most one on which both $[t]$ and $[u]$ move?

*Reduction.* Fix $\tau$ with $u_\tau\ne0$ and put $r_\sigma=u_\sigma/u_\tau$,
not all constant. Each slot gives a section $z_i=u_\tau t_i^2$ of the
family of curves
$$
     \mathcal C_r:\quad w_\tau^2=1+z,\qquad w_\sigma^2=1+r_\sigma z
$$
over $\Gamma$, of fibre genus $g_m$. Its isomorphism type is governed by the
branch configuration $\{-1,\infty\}\cup\{-1/r_\sigma\}$ modulo
$\mathrm{PGL}_2$. It is isotrivial only if the points $1-1/r_\sigma$
move by one common scalar. That isotrivial sublocus needs a separate
treatment. Off it, for $m\ge4$, the function-field Mordell theorem
(Manin, Grauert) allows only finitely many sections. What remains
open is whether $n$ of them can exist with every ratio $z_i/z_j$ a
square, together with the Galois structure of slots. The finiteness
result alone gives no contradiction. A height bound for sections of
non-isotrivial families over a base of genus at most one is the next
tool to try. It would have to beat the fact that the trivial section
$z=0$ always exists.

*The isotrivial sublocus is already settled.* Isotriviality means
$u_\sigma=\mathsf M(\kappa_\sigma)$ for one Möbius map $\mathsf M$ with
coefficients in $\overline{\mathbb Q}(\Gamma)$ and constants
$\kappa_\sigma$. The family $\mathcal C_r$ is the quotient of the curve of
forms $\Gamma_Q$ of Moving Gonality by $X\mapsto-X$, so $\Gamma_Q$ is then
isotrivial too, and the forms are constant up to a Möbius map in $X$
(Moving Gonality (D2)). If the configuration is not constant up to the
same map, (D3) gives $\operatorname{gon}\Gamma\ge2^{m-1}/4\ge8$ for
$m\ge6$, which excludes genus at most one. Otherwise the whole family is
the orbit of one solution under varying Möbius maps. A direct check
also shows that no Möbius family can hold identically in the constants:
$1+\mathsf M(\kappa)\mathsf M'(\kappa')$ has bilinear numerator $N$ and
denominator $RR'$, and $NRR'$ square forces $N=cRR'$, a constant.

So (F-mix) is exactly the **non-isotrivial** case, (MOG$_3^s$) of
Moving Gonality §4.3 in the centered shape. The previous thread on that
node recommends a proof through the split Jacobian rather than a further
search ([MOG$_3$ search](Wall-MOG3-Search.md)). In the centered shape the
split is explicit. The curve of three forms $w_j^2=X^2+c_j$ has genus
five, and its Jacobian is isogenous to the product of the five elliptic
curves $v^2=(X^2+c_j)(X^2+c_k)$ (three of them), $v^2=\prod_j(y+c_j)$ and
$v^2=y\prod_j(y+c_j)$ with $y=X^2$. Every slot gives a point on each of
them, with the same $X$- or $y$-coordinate.

*Dimension count* [heuristic, untested]. For rational curves with
$\deg t_i=d$ and $\deg u_\sigma=e$, the parameters minus conditions
are about
$n(2d+1)+m(2e+1)-nm(e+2d)/2-3$. This decreases in $n$ and in $m$ and
equals $5-5d-3e/2<0$ at $(n,m)=(5,3)$, so it is negative for $n\ge5$,
$m\ge3$ and all $d,e\ge1$. The count treats $u$ as primitive. This predicts that (F-mix) fails. It is not a
closure (PLAN-wall §0). The parity constraints at poles were not
included.

## 5. Two further observations [proof-review]

**Quadratic points halve the curve.** Let $u\in H_0$ with
$\delta=D(u)\notin H_0^{\times2}$ and $H=H_0(\sqrt\delta)$. As $[KH_0:H_0]$
is odd, $\delta$ is not a square in $KH_0$. An element of $KH_0$ is a
square in $KH$ iff it lies in $(KH_0)^{\times2}\cup\delta(KH_0)^{\times2}$.
The first case is impossible for $1+ut^2$, since its norm is $\delta$.
Hence (10) over $H$ holds iff $(1+ut^2)\delta\in(KH_0)^{\times2}$. Since
$\delta=N(t)^2f(u)$ and $1+ut^2=t^2(u-a)$, this is iff
$(u-a)f(u)\in(K\otimes H_0)^{\times2}$. That equation defines a model of
$D_t/\{\pm1\}$. Its function field is generated by the even products of
the $\sqrt{u-a_i}$, because the complements of singletons have even size
when $n$ is odd. This curve has genus $1+2^{n-3}(n-4)$. So a doubled point
over $H$ whose $u$ lies in the index-two subfield is the same as an
$H_0$-point of $D_t/\{\pm1\}$. This halves both the genus and the field
degree, but the problem is of the same kind.

**The Klein boundary does not apply here.** Theorem K and Lemma O of
[Wall-Loop2 §§1–3](Wall-Loop2.md) use that the Tschirnhaus curve is the
twist of a fixed $S_D$-variety $X_D$ over $\mathbb Q$, so the Galois action
becomes $\sigma_*\circ\xi_\sigma^*$ with $\xi_\sigma\in S_D$ acting on
$X_D$. The offset varieties $C_t$, $D_t$, $S_t$ and $\mathcal W$ are fibres,
over the point $[t]$ of $\mathrm{Conf}_n/S_n$, of families whose fibres
over ordered configurations have no $S_n$-action. A permutation of slots
moves the ordered configuration. So the stable-or-free dichotomy, and the
genus bound $1+D!/168$ for equivariant descent, have no analogue for
solvable pencils on these curves. The offset route is not blocked by the
obstruction that stopped the trinomial-tower line. It is blocked by the
gonality and family results cited above.

**Status.** (F) and (F-mix) are open. If (F-mix) fails, the cyclic
offset route rests on sporadic $J$-points of the genus-$(n-1)/2$ curve
$C$ near $(0,1)$ (§1). That would be a different arithmetic problem,
with no known supply. No negative conclusion for the route, for
$P_{\rm Alg}$ or for $M,M_8$.
