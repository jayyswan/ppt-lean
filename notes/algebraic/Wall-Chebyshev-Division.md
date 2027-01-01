# Division points on the fixed Chebyshev curves

2026-12-31 UTC · Codex (GPT-6) · Front 4 · full $P$ · [proof-review]

## 0. An arithmetic source to test

The [31 December review](Wall-Review-2026-12-31.md) asks for a
sporadic arithmetic point. For the fixed shifts of
[Scalar Norms §1](Wall-Scalar-Norms.md) consider CM torsion,
division of classes over solvable fields, and rank growth on
smaller abelian varieties transferred to the Chebyshev Jacobian.
Can any of these produce a nonrational argument with the
required local conditions? Such an argument would supply all
the shifts for [Nearby Poles Theorem 1](Wall-Nearby-Poles.md)
[proof-audited], recovering a prescribed root in full $P$.

Test every layer of the Chebyshev recursion. A split upper
factor would leave transfers from smaller dimensions open.
A projection that sends a nonrational argument to a solvable
one would allow division there. If neither occurs, the entire
construction by those transfers and division is excluded. Check
the differential characters, their stabilizers and the curve
maps by exact arithmetic within one hour. A failure invalidates
the corresponding proof step. This concerns a different curve
and field of definition from [Cyclic Torsion](Wall-Cyclic-Torsion.md).

## 1. The scalar twist is forced [proof-review]

Let $K$ be the prescribed totally real $S_n$ field of odd
degree $n\ge5$, $N$ its normal closure, and $m=2^r\ge n-1$.
Put $C_1=X$, $C_{2b}=C_b^2-2$. Use $g=C_m$, its roots $z_j$
and their splitting field $J$ as in Scalar Norms. Suppose
$a\in K\setminus\mathbb Q$ passes the square-witness test of
[Common Shifts §1](Wall-Common-Shifts.md). Only the conclusion
that all $d_j$ there are squares in $E=KJ$ is used. Then
$$
 C_m(a)=\delta b^2,\qquad b\in K^\times,\qquad
 [\delta]=[N_{K/\mathbb Q} C_m(a)]\in\mathbb Q^\times/\mathbb Q^{\times2}.
                                                               \tag{1}
$$
Indeed $\prod h_j=C_m(a)/(a-z_1)^m$, so the product of the
$d_j$ makes $C_m(a)/N_{K/\mathbb Q} C_m(a)$ square in $E$.
A square root transforms by a sign under
$\operatorname{Gal}(E/K)=\operatorname{Gal}(J/\mathbb Q)$,
so the square class over $K$ is rational. Its norm is square,
and the norm on rational classes is the identity by oddness.
This proves (1), including uniqueness of the rational class.
It does not use finiteness of the list of twists.

**Four twists for the original target.** With $R=\{2\}$,
the original even-valuation and split-pole test of Scalar
Norms (1) is equivalent to a nonrational point coordinate with those
poles on one of
$$
                 H_{m,\delta}:\quad \delta y^2=C_m(x),
                 \qquad \delta=1,-1,2,-2.                       \tag{2}
$$
There is a direct proof using only the defining property of
the bottom tests of [Relative Tests §2](Wall-Relative-Tests.md).
Put $c=C_m(a)$. Then $c/N_{K/\mathbb Q}c$ has square norm
and even valuations off 2. At the split tests $c$ is locally
square at every slot since $a$ is a pole and $m$ is even.
So $c/N_{K/\mathbb Q}c$ is locally square there too. Detection
of the bottom group makes it square in $K$. Even valuations
away from 2 force the norm class into the displayed list.
Conversely (2) gives all the required parities. The
poles remain part of this equivalence. One may even arrange
a two-twist sufficient target by including an odd split test
$p\equiv3\bmod4$. Such primes exist by Chebotarev because $NJ$
is totally real, so one can prescribe complex conjugation on
$NJ(i)$. At a pole $C_m(a)$ is locally square by its monic even
degree and odd residue characteristic. Since $\sqrt2\in J$,
this excludes both negative choices. Adding a test strengthens
the target and need not preserve its solutions.

The general common-shift test permits infinitely many candidate
rational classes. Membership on a rational twist alone does
not check its common residues and local tests.

## 2. The factors [proof-review]

Use smooth projective models. For each $d=4,8,\ldots,m$ put
$$
 B_{d,\delta}:\quad \delta v^2=u C_{d/2}(u-2),\qquad
 A_{d,\delta}=\operatorname{Jac}(B_{d,\delta}),\quad g_d=d/4 .
$$
The right side has simple roots since $C_{d/2}(-2)=2$ and
$C_{d/2}$ is separable. The genus is $g_d$ and the single
infinity $O_d$ is rational. The two maps from $H_{d,\delta}$
are
$$
 (x,y)\mapsto (x^2-2,y)\in H_{d/2,\delta},\qquad
 (x,y)\mapsto (x^2,xy)\in B_{d,\delta}.
$$
Pulling back the usual hyperelliptic differentials gives
odd and even powers of $x$ times $dx/y$, respectively, up to
triangular changes of basis. Thus the two pushforwards give
an isogeny on Jacobians. Iteration down to the genus-zero
$H_{2,\delta}$ gives
$$
       \operatorname{Jac}(H_{m,\delta})
                 \ \sim_{\mathbb Q}\ \prod_{d=4,8,\ldots,m}A_{d,\delta}.
                                                               \tag{3}
$$
The projection of $(a,b)$ to $B_{d,\delta}$ is
$$
        Q_d=(x_d^2,x_db),\qquad x_d=C_{m/d}(a).                  \tag{4}
$$
The identity $C_e(C_f(x))=C_{ef}(x)$ here uses only powers
of two. The field of $x_d^2$ is $K$. In fact one can recover
$a$ by a sequence of square roots from $x_d^2$, and each
step inside the odd-degree field has degree one. This also
shows $x_d\ne0$.

## 3. Simplicity and division [proof-review]

Here are the details for the particular CM factors in (3).
The background facts used are the complex torus description of
Jacobians and Poincaré reducibility. See Milne,
[Jacobian Varieties §2](https://www.jmilne.org/math/articles/1986c.pdf#page=7)
and [Abelian Varieties, isogenies](https://www.jmilne.org/math/CourseNotes/AV110.pdf#page=42).
We give the character and field arguments explicitly.

Write $\zeta=\zeta_{2d}$ and $F_d=\mathbb Q(\zeta)$. On
$$
        D:\quad \delta w^2=t^{2d}+1
$$
use the rotation $R:(t,w)\mapsto(\zeta t,w)$, inversion
$I:(t,w)\mapsto(1/t,w/t^d)$, and
$J_0:(t,w)\mapsto(-t,-w)$. The map to $B_{d,\delta}$ is given
by $x=t+t^{-1},\ y=w/t^{d/2}$ and then $(u,v)=(x^2,xy)$.
It has degree four and is the quotient by $I,J_0$, which
commute. Indeed the displayed expressions are invariant and
recover $t$ with at most four choices, then $w$ uniquely
at the generic point.

On the holomorphic differentials $e_k=t^{k-1}dt/w$,
$1\le k<d$, the three pullbacks act by
$\zeta^k e_k,-e_{d-k},(-1)^{k+1}e_k$. The invariant part has
basis $e_k-e_{d-k}$ for odd $1\le k<d/2$. On the Jacobian,
$R-R^{-1}$ commutes with both involutions, since
$IRI$ is $R^{-1}$ followed by the hyperelliptic involution,
which acts by $-1$. Thus the difference of the induced
pushforwards restricts to the invariant isogeny factor,
giving a rational endomorphism $S$ of $A_{d,\delta}$ over
$F_d$. Equivalently use pullback from $B$, the difference,
and pushforward to $B$ divided by four. On holomorphic
differentials its eigenvalues are
$$
                   \zeta^k-\zeta^{-k},\qquad
                   k\text{ odd},\quad 1\le k<d/2 .               \tag{5}
$$
One may reverse the common sign by switching the convention
for the rotation. This has no effect below.

On rational first cohomology the conjugate eigenvalues also
occur. The field
$$
    D_d=\mathbb Q(\zeta-\zeta^{-1})
        =F_d^{\langle d-1\rangle}
$$
has degree $d/2=2g_d$. Indeed the only coincidences of the
odd exponents are $k$ and $d-k$ modulo $2d$, by the quadratic
equation for $\zeta^k$ from the difference. Equation (5) and
its conjugate realize each embedding once. In particular
$\mathbb Q[S]\cong D_d$ and first cohomology is a line over
that field.

**Simplicity.** The holomorphic embeddings are the classes of
odd residues in $(0,d)$ modulo the pairing $k\sim d-k$.
Their stabilizer in $\operatorname{Gal}(D_d/\mathbb Q)$ is
trivial. Indeed a stabilizer element preserves the half
containing 1, hence has an odd representative $1\le h<d/2$.
If $h>1$, the open interval $(d/h,2d/h)$ has length greater
than 2 and lies inside $(0,d)$. An odd integer there is sent
to the opposite half.

For clarity, a geometric endomorphism acts rationally on first
cohomology and preserves the holomorphic and antiholomorphic
spaces. In the eigenbasis over $F_d$, a nonzero matrix entry
between two distinct embeddings would yield nonzero entries
between all their simultaneous Galois translates, by rationality.
Since $D_d/\mathbb Q$ is abelian and its embeddings form a
regular set under its Galois group, the relative multiplier of
the two embeddings would preserve the holomorphic half. This
contradicts the stabilizer calculation. Every endomorphism is
therefore diagonal and commutes with $D_d$. On a line over
$D_d$ the rational centralizer is $D_d$ itself. This proves
$\operatorname{End}^0_{\overline{\mathbb Q}} A_{d,\delta}=D_d$.
There is no nontrivial idempotent, so Poincaré reducibility
gives geometric simplicity. The different $d$ give nonisogenous
factors by dimension.

**Division.** Write $S_0=\mathbb Q^{\rm solv}$, allowing complex
numbers. Every torsion point of $A_{d,\delta}$ is in $S_0$.
In fact on each rational Tate module, the action of $D_d$
gives a free rank-one module over $D_d\otimes\mathbb Q_\ell$.
This follows directly from the complex period lattice tensored
with $\mathbb Q_\ell$, since $\ell^j$-torsion is that lattice
modulo $\ell^j$, compatibly with endomorphisms. The Galois action
over $F_d$ commutes with $D_d$, so lies in the units of a
commutative algebra. All torsion fields over $F_d$ are abelian,
and $F_d/\mathbb Q$ is abelian.

More generally every division of a point over $S_0$ stays
over $S_0$. For a fixed multiple take a finite solvable normal
field defining the point and the relevant torsion. The action
on its division points over that field is by translations, so
abelian. Taking the compositum of the conjugate extensions
preserves solvability. These conclusions carry across (3)
by the isogeny and its reverse up to multiplication.

## 4. Excluding transfers even with arbitrary smaller factors [proof-review]

**Theorem.** Let $A=\operatorname{Jac}(H_{m,\delta})$ and
let $P=(a,b)$ be as in (1), for *any* rational twist. Take
a base point $O$ on $H_{m,\delta}$ over $S_0$, for example
either infinity. No nonzero multiple of $[P-O]$ belongs to
$$
              A(S_0)+B(\overline{\mathbb Q})                    \tag{6}
$$
for any proper abelian subvariety $B\subsetneq A$ over
$\overline{\mathbb Q}$. In particular torsion, arbitrary
division of solvable-field classes and homomorphic transfers
from any finite product of abelian varieties of dimension
individually less than $m/4$ cannot supply the class, even
in combination and even allowing arbitrary input points
on those smaller varieties.

**Proof.** Under (3) a proper abelian subvariety must miss a
factor. By reducibility it decomposes up to isogeny into
simple varieties, and a nonzero projection of one of them
to a simple factor is an isogeny. No one simple constituent
can hit two of the pairwise nonisogenous factors. Hitting
every factor would therefore force full dimension. A product
of varieties of individual dimension below $m/4$ in particular
has zero projection to $A_{m,\delta}$.

On a missed factor (6) would make a nonzero multiple of
$[Q_d-O_d]$ rational over $S_0$, since the image of the
chosen base point is over $S_0$. By §3 the class itself is
over $S_0$. The Abel map based at $O_d$ is injective because
the genus is positive, so $Q_d$ is over $S_0$. This contradicts
(4), since $K$ cannot lie in a solvable normal extension.
This argument also excludes any prescribed proper subset of
the factors as a source, regardless of the available ranks
on that subset.

**Size of the required growth.** Put $F=\mathbb Q(\zeta_{2m})$.
On every $A_{d,\delta}$ the point $[Q_d-O_d]$ gives
$$
 \begin{aligned}
  \operatorname{rank} A_{d,\delta}(K)-\operatorname{rank} A_{d,\delta}(\mathbb Q)
      &\ge1,\\
  \operatorname{rank} A_{d,\delta}(NF)-\operatorname{rank} A_{d,\delta}(F)
      &\ge (n-1)d/2 .
 \end{aligned}                                                  \tag{7}
$$
The first follows directly from nondivision. For the second,
the $n$ conjugates give a $D_d$-linear map of permutation
modules to Mordell–Weil points tensored with $\mathbb Q$,
modulo those over $F$. The group over $F$ contains $A_n$ and
fixes the endomorphisms. The map is nonzero by nondivision
and kills the constants by trace. The sum-zero representation
is absolutely irreducible by double transitivity. Indeed over
$\mathbb C$ the permutation centralizer has dimension two by
the two orbits on ordered pairs, and the constants already
account for one simple summand. Thus the map embeds the
sum-zero part. This gives (7) by $[D_d:\mathbb Q]=d/2$.
Summing yields at least $r-1$ new ranks for $A$ over $K$
relative to $\mathbb Q$, and $(n-1)(m-2)$ over $NF$ relative
to $F$.

**Break point.** For the original parity target it suffices
to produce one of the points (2) with the prescribed poles.
The growth must occur on **all** factors at the same twist.
Even proving the rank inequalities for that twist would leave
the problem of putting the classes on the image of the curve.
This is an obstruction to the indicated arithmetic sources.
It neither disproves existence of the point nor treats the
moving-generator curve of [Global Factors (9)](Wall-Global-Factors.md#L852).
No conclusion for $M$ or $M_8$ is drawn.

## 5. Controls [exact]

[Replay](scripts/WALL_chebyshev_division.mjs) checks the
projection by polynomial multiplication for all 21 pairs
$4\le d\le m\le128$ of powers of two and checks the homogeneous
identity for $C_d(t+t^{-1})$ in that range. For the nine
layers through 1024 it computes the entire stabilizer of the
holomorphic half and checks that the invariant characters and
their conjugates account for every embedding once. At $d=12$
the multiplier 3 already collapses the twelve odd residues to
four classes. These checks concern the identities in §§2–3.
They do not verify geometric simplicity or Mordell–Weil ranks
by computation.
