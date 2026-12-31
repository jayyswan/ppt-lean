# Fixing the shifts before choosing the input generator

2026-12-31 UTC · Codex (GPT-6) · Front 4 · full $P$ · [proof-review]

## 0. Construction and failure tests

[Relative Offsets §4](Wall-Relative-Offsets.md) asks for a square
determinant with cyclic additive quotient. The intended use is
to produce enough projective square witnesses to draw a prescribed
root. Try **norm to the input field first**, so that the primes
where shifts collide can be specified *before* the generator
is chosen. Then try taking the remaining norm to $\mathbb Q$
along a rational pencil.

If this works, a single fixed polynomial per degree suffices,
with no condition on the discriminant of the chosen generator.
If an odd pole singles out a shift, or ramification in the
input hides a bad valuation, the reversal fails. If the
cross-collisions in the pencil cannot be confined to a fixed
set, the final rational norm is insufficient. Check the
collision, parity and pole calculations exactly within an hour.
No count on a particular field is a wall result.

## 1. One polynomial independent of the input [proof-review]

Let $K$ be a totally real $S_n$ field of odd degree $n\ge5$.
Fix **any** monic separable $g\in\mathbb Z[X]$ of even degree
$m\ge n-1$ whose roots $z_1,\ldots,z_m$ are all real, with
splitting field $J$ a 2-extension. Two options are
$$
 g(X)=\prod_{j=0}^{n-2}(X-j)
 \qquad\text{or}\qquad
 g(X)=C_{2^r}(X),\quad C_1(X)=X,\quad C_{2d}=C_d^2-2,
 \quad 2^r\ge n-1.
$$
The first has $J=\mathbb Q$. For the second,
$C_m(2\cos t)=2\cos(mt)$, so the $m$ roots come from the odd
powers of a primitive $4m$-th root of unity. The discriminant
has no odd prime factor. The derivative is $m$ times the product
of $C_1,C_2,\ldots,C_{m/2}$ at the powers of two, and each
zero of one of those polynomials maps first to $-2$, then $2$
and stays there. Thus the derivative and $C_m$ have no common
zero modulo an odd prime.

Choose $R$ containing 2 and the primes dividing the discriminant
of $g$. Further finite exclusions from parity are allowed,
including all primes up to any prescribed bound. Choose $T$ by
[Relative Tests §§2–3](Wall-Relative-Tests.md) for $K,R,J$.
These rational primes split completely in both fields, and
the choices so far make **no reference to a generator of $K$**.

**Theorem.** It suffices to find one $a\in K\setminus\mathbb Q$
such that
$$
 \begin{aligned}
 & v(a)<0 &&\text{at every place over }T,\\
 & v(g(a))\equiv0\bmod 2 &&\text{at all finite places of }K
                          \text{ outside }R.                    \tag{1}
 \end{aligned}
$$
There is no condition at the places over $R$. There is no
integrality condition on $a$. Poles of arbitrary order work
at all places outside $R$. At $T$ one can replace the poles by
$a$ close at **all** places over $p$ to a common rational
$p$-adic number off the zeros of $g$, with the closeness
depending on that value and $g$. In this variant impose parity
only outside $R\cup T$.

**Proof.** $K$ has no proper intermediate field since the
point stabilizer in $S_n$ is maximal. Put $E=KJ$ and write
$$
     h_j=(a-z_j)/(a-z_1), \qquad
     d_j=h_j/N_{E/J}(h_j).
$$
These are defined and nonzero. At a good integral place of $K$
the distinct linear factors of $g(a)$ remain pairwise coprime
over each place of $E$ there. At most one is a nonunit, and
its valuation is even by (1), since extending an even valuation
multiplies it by a ramification index. At a pole every factor
has the same valuation. Thus $h_j$ has even valuations outside
$R$ in the pole version. Norm takes even valuations above a
prime to an even valuation by the residue-degree formula, so
$d_j$ does too. This argument is insensitive to the index,
discriminant or denominators of $a$.

At a pole over $T$ each $h_j$ is 1 in the residue field, hence
a local square. So is its norm, and hence $d_j$. For the other
local choice, at each fixed place of $J$ above $p\in T$, the
$n$ values of $h_j$ have the same local square class, by openness
and complete splitting. Dividing by their product kills this
class by oddness. Thus the same conclusion holds in both cases,
also giving even valuation at $T$.

Now $N_{E/J}(d_j)=N_{E/J}(h_j)^{1-n}$ is square. The extension
$J$ ramifies only in $R$. By Relative Tests each $d_j$ is a
square in $E$. Thus all $m$ shifts give the ratios of
[Relative Offsets §3](Wall-Relative-Offsets.md). In detail,
over the field $L$ of real solvable numbers send the two shifts
bounding the real slot of $a$ to $0,\infty$ by a projectivity
$M$ positive on that arc. Then $s=\sqrt{M(a)}\in L(a)$,
and $s^2-M(z_j)$ for the remaining shifts are squares there.
These are scalar-adjusted ratios, with the signs fixed by
positivity. The degree of $s$ over $L$ is $n$ since $a$ is
recovered by $M^{-1}(s^2)$ and $A_n$ survives solvable base
change. Use the $n-3$ positive definite quadratics of
[Nearby Poles Theorem 1](Wall-Nearby-Poles.md) [proof-audited in
[the second audit](Audit-Reciprocal-Lift-Second.md)]. The offsets
and intersections are those of [Front 5](ledger/FRONTS/engines-and-ppt-primitives.md)
and [Defs](../../Pptc/Defs.lean#L438) [Lean for the constructors].
The power basis of $a$ then recovers the original root. There
is no claim of a primitive for taking a general norm root.

**What this buys.** With the second choice of $g$, $R=\{2\}$
works in every such degree. With the first choice, (1) concerns
the product of $n-1$ consecutive translates of a single
generator in $K$ itself, with $R$ the primes at most $n-2$
including 2. Individual shifts need not be defined by new
arithmetic extensions. This changes the sufficient problem.
It does not convert an arbitrary solution with moving shifts
into one with the fixed list.

## 2. A single rational value with free prime support [proof-review]

Fix **any** integral generator $b$ of the input. Let $b_i$ be
its conjugates. Set
$$
        H(X)=\prod_{i=1}^n\prod_{j=1}^m (1+X(b_i-z_j))
             =N_{K/\mathbb Q}\big(X^m g(b+1/X)\big).
                                                               \tag{2}
$$
It is integral, $H(0)=1$, of degree $nm$ and squarefree. Indeed
the $b_i$ are distinct and not in $J$. A nonzero difference
$b_i-b_l$ cannot belong to $J$ since $A_n$ acts doubly
transitively fixing $J$ in the compositum. It can even exchange
the two entries, so a fixed difference would be zero. This
rules out every collision among the $b_i-z_j$.

Enlarge $R$ to include primes dividing the leading coefficient
or discriminant of $H$, **then** choose $T$. No dependence on
the rational argument remains. It suffices to find a nonzero
$x\in\mathbb Q$ such that
$$
       v_p(x)>0\ (p\in T),\qquad
       v_p(H(x))\equiv0\bmod 2\ (p\notin R).                    \tag{3}
$$
The value at zero is excluded. Put $a=b+1/x$. At an integral
$x$ and a good prime, reduction of (2) has simple roots of full
degree. At most one factor in a splitting field can have
positive valuation. The splitting field locally is unramified
because the roots lift from a separable reduction of full
degree. The splitting field of (2) contains the $b_i$ by
averaging $b_i-z_j$ over $j$, and then the $z_j$. Hence even
valuation of $H(x)$ implies even valuation of every factor in
that unramified extension, giving (1) since $m$ is even. At
a pole of $x$ the leading coefficient is a unit and every
$b_i-z_j$ is a unit. Then $g(b_i+1/x)$ is a unit. At $T$ we
have the required poles. This proves the assertion.

**The additive quotient.** Write $x=c/d$ in coprime integers,
$d\ne0$. In the degree-$m$ helper algebra use the étale order
$\mathcal A=\mathbb Z[Z]/(g)$ and the element
$$
                    A=\prod_i(d+c(b_i-Z))\in\mathcal A.
$$
For every $p\notin R$ its additive cokernel has cyclic
$p$-primary part. If $p\mid d$ the element is a unit locally.
Otherwise at most one geometric slot vanishes, so that slot
is Frobenius fixed and the corresponding local factor is
$\mathbb Z_p$. The assertion also holds in the maximal order
since the discriminant primes of $g$ were excluded. Thus the
cyclicity demand in [Relative Offsets §4](Wall-Relative-Offsets.md)
is automatic off $R$ along this pencil. Inside $R$ neither
cyclicity nor square determinant is needed. The determinant is
$d^{nm}H(x)$.

## 3. What is still missing

For fixed data, (3) tests finitely many twists
$H(X)=eY^2$, where $e$ ranges over signed squarefree products
of primes in $R$. Each smooth projective curve has genus
$nm/2-1$ and finitely many rational points by Faltings. The
same applies to (1) over $K$ with finitely many classes of
even valuation outside $R$ and genus $m/2-1$ for $m\ge6$.
For the variant allowing more freedom at $T$ include $T$ in
that finite support. These finiteness statements are ineffective.
The point $x=0$ supplies all local approximations for (3), since
one can move slightly away from zero at each specified place on
the twist $e=1$. It gives no affine generator.

A solution of (1) for every prescribed field in the odd
unbounded-degree test of [Global Factors §6](Wall-Global-Factors.md)
[proof-review] would suffice for the full wall. This section
does not prove such existence. The determinant method tests
a smaller family of generators than (1). The freedom to vary
the whole generator and the possibility of using other lists
of shifts remain important.

## 4. Determinant controls [exact]

[Replay](scripts/WALL_scalar_norms.mjs) checks the discriminant
$2^{m-1}m^m$ of $C_m$ for the powers of two through 32.
For $b^3=2$ and shifts $0,1,2,3$ it checks the homogeneous
identity against multiplication matrices. The degree-12
polynomial has leading coefficient 300, and 41 is good.
At arguments 8 and 500 the first factor has valuation 1 and
2 respectively, with all others units. The two orientations
of a pole, $x=1/41$ and $x=41$, both give a unit homogeneous
determinant.

For the collision control take $b$ of polynomial
$X(X-1)(X-3)+c$, with $c=5,25$, and use shifts 0 and 1.
Both input discriminants are units at 5. The norm of
$b(b-1)$ is $c^2$ but the valuation pairs at the two
different linear primes are $(1,1)$ and $(2,2)$ respectively.
Thus a rational square alone loses the necessary parity.
These cubic controls test the proof steps only.
