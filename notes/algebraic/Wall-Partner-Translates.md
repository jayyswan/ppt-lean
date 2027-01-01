# Rational partners and translated copies of the sign orbit

## 1. The proposed escape

[Partners §11](Wall-Rational-Kernels-Partners.md#L851) suggests
escaping the individual square witnesses by drawing a rational
curve of high degree through the crossing orbit. Test all lengths
of affine and signed offset chains from two types of base below.
If they admit unboundedly many real intersections with their own
translates, a single sign flip gives no obstruction. A uniform
bound would rule them out for the independent many-term orbit,
even with arbitrary real drawing constants. The same test with
reflections addresses a growing number of real input conjugates
and only a few terms. This is a paper argument.

**Theorem [proof-review].** Let $K\subseteq P$, $t^2=X>0$
algebraic over $K$ and
$$
 p=Z(t)=\sum_{i=1}^k h_i (t,-b_i)/\sqrt{X+b_i},
 \quad h_i,b_i\in K,\quad h_i\ne0,\quad b_i>0 .
$$
Assume $X,X+b_1,\ldots,X+b_k$ independent modulo squares over
$K(X)$. Let $W$ be an irreducible plane curve defined over $K$,
geometrically rational, smooth at $p$, and different from the
image of $Z$. Suppose an open arc of $W$ is produced by any
finite chain of invertible real affine maps, restrictions and
ordinary signed offsets on regular pieces from either

* a real rational parametrization of projective degree at most
  six (three homogeneous forms of degree at most six), or
* any real power-law arc with rational exponent in arbitrary
  invertible affine placement.

Then $W$ cannot contain $p$ in either of the following ranges.

1. $k\ge15$. One positive input root suffices.
2. $[K(X):K]=N\ge645$, all conjugates of $X$ over $K$ are
   positive real and $K(p)=K(t,\sqrt{X+b_i}:1\le i\le k)$.
   There is no lower bound on $k$ beyond $k\ge1$.

The constants are coarse. Polynomial graphs through degree six,
cubic Béziers and conics are among the first bases. See
[Defs](../../Pptc/Defs.lean#L239) and
[Front 5](ledger/FRONTS/engines-and-ppt-primitives.md).
There is no assumption that arbitrary rational parametrizations
can be drawn. The statement is about the rational image of a
chain. It does not cover higher-genus partners, arbitrary
rational bases of unbounded complexity, or a crossing singular
on $W$. See [Partner Nodes](Wall-Partner-Nodes.md) for pure
offset sums at singular points.

## 2. Two constraints on a rational image [proof-review]

Here are the details needed from
[Double Offsets §§5–6](Wall-Double-Offsets.md#L490), including
the field argument to check its scope. Work over $\mathbb C$,
write $R(u)$ for the base after all affine maps, $z$ for its
tangent slope and $l=(-z,1)^t$. A line stays a line. Otherwise
shrink to a regular analytic piece. As an offset preserves the
tangent line direction, transporting each normal displacement
into the final frame gives
$$
 R(u)+\sum_i c_i M_i l/\sqrt{q_i(z)},\qquad q_i=l^tM_i l .
$$
Here $M_i=A_iA_i^t$ for the subsequent linear transformation
$A_i$, by pulling the final normal back as a covector and
normalizing it. Combine proportional metrics and drop zero
coefficients. The $q_i$ have disjoint simple nonreal root pairs.

There can be **at most one** surviving radical in $\mathbb C(u)$.
Two would embed the field of a genus-one curve into the rational
function field. Indeed their joint cover of the $z$-line has
degree four, four branch points of index two and genus one by
Riemann–Hurwitz. A rational curve cannot map nontrivially to it.

There can also be **at most one** surviving radical outside
$\mathbb C(u)$. To see this, the image field contains $z$ by
implicit differentiation and the tangent intercept
$h=h_R+\sum c_i\sqrt{q_i}$ with $h_R\in\mathbb C(u)$. In a
finite normal closure over $\mathbb C(z)$ average over the
subgroup fixing $J=\mathbb C(z)(\sqrt{q_i}:i)$. This subgroup
is normal, so averaging preserves every intermediate field
by commuting with its fixing group. The average of $h_R$
lies in $J\cap\mathbb C(u)$. Every intermediate subfield of
the multiquadratic $J$ is spanned by the sign monomials in it.
Thus each radical outside $\mathbb C(u)$ still has a nonzero
coefficient in the average of $h$. The same monomial argument
puts all these radicals in the image field. Two again contradict
rationality. This step takes place in function fields only.

For base degree $d\le6$ the slope map has degree $h\le 2d-2$
by differentiating homogeneous coordinates. On the common
cover of the $u$-line, of degree at most two, the base poles
for a general affine linear form have total degree at most
$2d$. Each $M_i l/\sqrt{q_i}$ contributes at most $4h$
more, since poles can occur only over the two zeros of $q_i$
with order bounded by the pulled-back multiplicity. It is
regular over $z=\infty$. Thus the plane degree of $W$ is
at most $2d+8h\le92$, by intersecting with a general line.

For a nonlinear power base take affine coordinates in which
$R=(u^a,u^b)$, $a>0$, $b$ a nonzero integer, $\gcd(a,b)=1$,
$a\ne b$. Its slope is $(b/a)u^{b-a}$. Each radical gives a
double cover of the $u$-line branched at $2|b-a|$ simple
points, so none belongs to $\mathbb C(u)$. If an offset
survives there is just one. Its radical is in the image field,
so subtracting the displacement recovers $R$, hence $u$.
The image has genus $|b-a|-1$. Rationality forces $|b-a|=1$,
so after exchanging coordinates take $b=a+1$.

## 3. Real intersection bounds independent of the power [proof-review]

Use the affine coordinates of the power base. For any nonzero
translation and also for central inversion about any point,
a power with one surviving offset as above has fewer than
400 common smooth real points with the transformed curve.
Indeed all smooth real points have real lifts, since the map
of the normalization is birational and defined over the reals.
With parameter the tangent slope $z$, the two sheets have
abscissae
$$
 x_\epsilon(z)=c z^a+\epsilon\,\frac{Az+B}{\sqrt{q(z)}},
 \qquad \epsilon=\pm1,\quad c\ne0,
$$
where $q$ is a positive definite quadratic and the numerator
is nonzero. The derivative is
$ac z^{a-1}+\epsilon C/q(z)^{3/2}$, $C\ne0$, by the metric
formula. The ordinate derivative is $z$ times this.
On each open half-line there are at most three zeros of the
abscissa derivative. After squaring, use the logarithmic
derivative of $z^{2a-2}q(z)^3$, whose numerator after clearing
$zq$ has degree at most two and is nonzero. Split into at most
16 strictly monotone graph arcs altogether. At most 14 points
are set aside (12 derivative zeros and the two lifts at zero).
Infinity has no finite image.

Write the transformation as $w\mapsto v+\eta w$ with
$\eta=\pm1$. Each pair of graph arcs contributes at most one
intersection plus the number of equal-slope comparisons on
their common abscissa interval, by Rolle's theorem. Equal
slopes require the **same** parameter, so
$$
 (1-\eta)c z^a-v_x+
       (\epsilon-\eta\epsilon')(Az+B)/\sqrt{q(z)}=0 .
$$
If the radical term is present, squaring and clearing gives
a nonzero polynomial with at most 12 monomials. It cannot
vanish identically since $q$ has simple nonreal zeros.
There are at most 11 solutions on each half-line by Descartes'
rule of signs. If the radical term drops out the same bound
holds unless $\eta=1$, $v_x=0$ and the signs agree. In that
case identical parameter intervals give disjoint vertical
translates, and disjoint intervals give no equal-slope pair.
Each comparison parameter belongs to at most one arc pair for
those signs. The total is bounded by
$16^2+4\cdot2\cdot11+2\cdot14=372$.

For a bare power, any **distinct** invertible affine copy has
fewer than 40 common smooth real points. On the original
parametrization write $f,g$ for the two coordinates after the
inverse affine map of the copy. Each is a Laurent polynomial
supported in $\{0,a,b\}$. Away from zeros and $u=0$ solve
$f^b/g^a=1$. Its logarithmic derivative has numerator
$bf'g-ag'f$ with at most five terms, since the exponents
before the derivative shift are among $a,b,2a,a+b,2b$.
On each half-line at most four zeros of $f,g$ together cut
at most five intervals and at most four critical parameters
remain. If the numerator is identically zero the ratio is
constant, and a solution would make the curves identical.
Including the discarded zeros and the origin gives at most
$2(5+4+4)+1=27$. The normalization is the parameter line
completed at infinity since the exponents are coprime.

A nonzero translation cannot preserve a nonlinear irreducible
plane curve, since its iterates force a whole line in the curve.
Also a bare power of degree greater than two cannot admit the
whole group of the two coordinate reflections and their product
in any frame. The group would act faithfully on the normalized
real parameter line. For positive exponents it fixes the unique
pole at infinity, so acts by real affine maps. A finite such
group fixes the average of an orbit and has order at most two.
For opposite signs the two pole orders differ unless $a=-b=1$,
so both poles are fixed individually, with the same bound.

## 4. Applying the bounds [proof-review]

For fixed $t$, all $2^k$ sign choices lie on $W$ by conjugacy.
They are smooth real points and distinct even in the first
coordinate by square-class independence. Flipping just term
one from minus to plus gives $2^{k-1}$ pairs all differing by
the **same** nonzero vector $2h_1V_{b_1}(t)$. Thus $W$ meets
one nonzero translate in at least $2^{k-1}$ points. A line
cannot contain this orbit for $k\ge2$ because two edge
directions are independent. For $k\ge15$ the count exceeds
both $92^2$ and 400. Bézout in the bounded-degree case and
§3 otherwise prove the first assertion.

For the second assertion it remains to consider $k\le14$.
There are $N2^{k+1}$ distinct smooth real points of $W$ in
the orbit, by the field equality and positivity. The orbit
is invariant under both coordinate reflections by flipping
$t$ and all radicals. A power with one offset meets its central
inverse at all those points. A bare power of degree greater
than two meets at least one distinct reflected copy there.
Both counts contradict §3. Finally $Z$ has degree at most
$k2^k$ by its simple poles over $t^2=-b_i$ in the radical
cover (also [Double Offsets §1](Wall-Double-Offsets.md#L73)).
For degree at most 92, Bézout gives $N2^{k+1}\le92k2^k$,
so $N\le46k\le644$. This proves the second assertion.

The obstruction permits dependent first shifts and a new
preparation field that merges sign classes. It makes no
claim about intersections of general higher-genus chains or
the value of $P_{\rm Alg}$.
