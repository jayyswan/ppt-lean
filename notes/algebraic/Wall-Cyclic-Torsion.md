# Torsion and the cyclic offset construction

2026-12-30 UTC · Codex (GPT-6) · Front 4 · full $P$ · [proof-review]

## 0. Mechanism and failure tests

In [Global Factors §8.3](Wall-Global-Factors.md#L852) we need a
generator $t$ of the prescribed odd-degree field $K$ and a totally
positive primitive $u$ of a real cyclic helper $J$ such that
$1+ut^2=w^2$ in $KJ$. Try to force this identity by an odd-order
divisor class on the norm curve. This tests actual points, with
both $t$ and $u$ free. A successful orbit of size at least $n+1$
would give the signed vertical cut, then the original root by
inverting the power basis. The quadratic version tests
[Fresh Mechanisms N1](Wall-Fresh-Mechanisms.md#L132).

The potential obstruction is the prime where $J$ ramifies. Does it
force the projected support of a small torsion divisor to descend,
even for a generator chosen **after** the prime? Two failures would
leave the construction open. The branch points can collide modulo
that prime, and the order of the class may be divisible by it.
A second test is whether pooling rational settings after descent
can still produce arbitrarily many at one generator. For this test
we want 3 inert in the target, which requires extending the split
divisor construction. If the local trace equations lose rank, we
cannot impose that target restriction by this argument.

Within one hour of computation check the ramification boundary,
short divisor relations, collisions and the local moment argument,
including small residue characteristic and a mixed partition.
These are tests of steps in the proofs. A failure of any inequality,
rank, inverse or field condition invalidates its use below.

**Outcome.** Torsion cannot produce a new coordinate in this
cyclic orbit. Even division of classes from lower layers fails in
the range of §4. With 3 inert the number of quadratic torsion
settings in the entire compositum of the indicated helpers is
bounded independently of the generator and of the number of fields.
[Prescribing Frobenius](Wall-Prescribed-Frobenius.md) shows why
this local specification is compatible with the full wall.
The original square test without torsion remains open.

## 1. From a divisor to a setting [proof-review]

Write $n=2g+1$, $K=\mathbb Q(a)$, and
$$
        C:\quad y^2=f(x)=N_{K/\mathbb Q}(x-a).
$$
Use the smooth projective model, with its unique infinity $O$ and
involution $\iota$. Write $[D]$ for the class of
$D-(\deg D)O$ in the Jacobian. In the cyclic test take
$a=-1/t^2$, still primitive since $n$ is odd. Then
$$
          D_t(U)=N(1+Ut^2)=N(t)^2 f(U).
$$
Thus $(u,V)$ on (9) gives $P=(u,V/N(t))$ on $C$.

Suppose $D$ is a finite effective divisor defined over $J$, away
from branch points, and $[D]$ has odd order $b$. There is a
function $A(x)+yB(x)$ over $J$ of divisor $bD-b(\deg D)O$.
Indeed the defining conditions are linear over $J$, and functions
regular off $O$ belong to the affine coordinate ring. Multiplying
by the involute gives
$$
             A^2-fB^2=c\,h_D^b,\qquad
             h_D(X)=\prod_{P\in D}(X-x(P)),
$$
with multiplicities and $c\in J^\times$. This follows by pushing
forward the zeros, or taking the divisor of the product. For
$D=P$ above, the pole order is odd, so $c$ is minus a square
from the leading $B$ term. Evaluation at $a$ makes $u-a$ a
square in $KJ$ because $b$ is odd. Multiplication by $t^2$ gives
exactly (10), with no local tests. For a quadratic divisor one
gets a square up to the scalar $c$, positive in the real embedding
when $a$ is real and $h_D$ is positive definite. The obstruction
below even allows the individual lifted points to be defined over
larger fields.

For the single-coordinate test, the conjugates of $u$ give the
metrics $Y^2+1/u^\sigma$ at $Y=t$. With more than $n$ settings,
take a nonzero $J$-linear relation among $t/w^\sigma$ in the
presented algebra. With coefficients $c_\sigma$ use weights
$c_\sigma/\sqrt{u^\sigma}$. The signed sum vanishes at each
real slot and is nonconstant by the private square-root branches.
The column field is available by
[RealRoots](../../Pptc/Algebraic/Solvable/RealRoots.lean)
[Lean] for real roots of nonzero rational polynomials with solvable
Galois group. The [guard and two cuts](Wall-Projective-Offsets.md#L137)
use whole regular arcs as in [Defs](../../Pptc/Defs.lean#L438).
This explains the target. There is no successful new endpoint
claimed here.

## 2. A local torsion calculation [proof-review]

Let $p$ be odd and $E/\mathbb Q_p$ finite Galois of ramification
index $e$ dividing $2(p-1)$. In a smooth commutative group scheme
over $\mathbb Z_p$, write $G_1(E)$ for points reducing to the
identity. In this notation use integral points of the **given**
model over $\mathcal O_E$ throughout.

**Lemma.** Nonzero torsion in $G_1(E)$ has order $p$, minimum
coordinate valuation $1/(p-1)$ in formal parameters and inertia
action by the mod-$p$ cyclotomic character $\chi$. In particular
there is none if $e<p-1$.

Normalize $v(p)=1$. The group law in the completion at the identity
has linear term $X+Y$. Multiplication by a prime other than $p$
preserves the minimum valuation $r>0$ of a nonzero vector. Write
$$
 [p](X)=pX+p\,O(X^2)+A X^{[p]}+O(X^{2p}),                     \tag{1}
$$
where $X^{[p]}$ means entrywise powers, $A$ is integral and
$O(X^j)$ denotes series with terms of total degree at least $j$.
Indeed modulo $p$ all partials of the multiplication series vanish.
Differentiate its homomorphism identity in the second argument at
zero and use invertibility of the translation differential. Thus
all surviving exponents in each variable are multiples of $p$.

For $r>1/(p-1)$ the linear term wins, and iteration never gives
zero. For $r=1/(p-1)$ the output is zero or has valuation above
the threshold. The only smaller possibility is
$r=1/(2(p-1))$. Here any nonzero output also has valuation above
the threshold since $pr>1/(p-1)$. To check that it is nonzero,
write $X=\pi U$ with $v(\pi)=r$ and $\bar U\ne0$. In case of
cancellation we would need $\bar A\bar U^{[p]}=0$. Lift $\bar U$
to a vector $U_0$ in the maximal unramified subfield. Then
$$
 v(AU_0^{[p]})\ge1,\qquad
 v(U^{[p]}-U_0^{[p]})\ge\min(1+r,pr)>1/2 .
$$
So the $A$ term has valuation strictly greater than $pr+1/2=1+r$.
Also $2pr>1+r$, leaving the linear term alone. This excludes
torsion at the smaller valuation, including when $A$ is singular.

Finally, adjoining $\zeta_p$ preserves the ramification bound.
Indeed the extensions are tame and after unramified base change
tame extensions are obtained by roots of a uniformizer, so the
compositum index is the lcm. On the torsion, reduction of
$X/(\zeta_p-1)$ is additive and injective by the valuation result.
Inertia fixes the residue field and acts on $\zeta_p-1$ to first
order by $\chi$. This proves the lemma.

## 3. Colliding branches and short relations [proof-review]

Assume $p$ is **unramified and inert** in $K$. We make no assumption
on the index or denominators of $a$. Take $h$ to be the **largest**
integer such that $a-c_0\in p^h\mathcal O_{K_p}$ for some
$c_0\in\mathbb Q_p$. In practice, in an integral basis starting with 1 take the
coefficient of 1 as $c_0$ and the minimum valuation of the other
coefficients as $h$. This works also when $p\mid n$.
The reduction of $(a-c_0)/p^h$ lies outside $\mathbb F_p$ and
has odd degree dividing $n$. Its conjugates may repeat, but none
belong to a residue field of 2-power degree.

Put $x=c_0+p^h z$ and divide $y$ by $(\sqrt p)^{hn}$, obtaining
$$
           C':\quad v^2=F(z)=N(z-(a-c_0)/p^h).
$$
This is a monic integral model over $\mathbb Z_p$ after the change
over at most a quadratic extension. Enlarge $E$ to include $\sqrt p$
if needed. Suppose the residue degree of $E$ is a power of two,
as it will be for our applications in 2-extensions. **Every**
$E$-point of $C'$ specializes into the smooth locus of this model.
For integral $z$ the right hand side is a unit. For nonintegral
$z$ the chart with $s=1/z,\ v'=v/z^{g+1}$ has
$v'^2=s(1+\cdots)$ and specialization is the smooth infinity.
Both charts are over $\mathbb Z_p$.

Use the Abel map to the Jacobian of **$C'$**. It extends on the
smooth locus by the [Néron mapping property and existence theorem](https://imag.umontpellier.fr/~romagny/exposes/Neron_models.pdf#page=1).
In particular a difference of sums having the same reductions is
in the formal kernel of §2. This uses the base change of the model
over $\mathbb Z_p$. It requires neither good reduction of the
Jacobian nor compatibility of Néron models with ramified base change.

Encode finite nonbranch points by the free abelian group on them
modulo $e_{\iota P}=-e_P$. The length of a vector is its $\ell^1$
norm, independent of the choice of one point per pair. Let $j$ send
$e_P$ to $[P]$ on $C'$. Galois acts by signed permutations.

* If $j(B)=0$ and $B$ has length $<n$, then $B=0$. Replace
  negative terms by involutes. The resulting effective divisor
  is the zero divisor of a function with only pole at infinity of
  order $<n$. Such a function is a polynomial in $z$, since the
  pole orders of $z,v$ are $2,n$ with opposite parity. Its zeros
  cancel in pairs.
* If $j(B)$ is **torsion in the formal kernel** and
  $3\,\mathrm{length}(B)<n$, again $B=0$. Take inertia $\tau$
  with $\chi(\tau)=2$, possible since the $p$th cyclotomic
  extension is totally ramified. Then $j(\tau B-2B)=0$ by §2.
  The first assertion gives $\tau B=2B$, impossible for a
  nonzero vector under a signed permutation.

This short-relation argument is related to
[Baker–Ribet §2](https://arxiv.org/pdf/math/0212133#page=3).
The formal-kernel hypothesis and the treatment of bad models
above are important here.

## 4. What descends [proof-review]

**Theorem.** Let $J$ be a finite compositum of real cyclic fields
of 2-power degree, each contained in $\mathbb Q(\zeta_p)$ for
an odd prime $p$ unramified and inert in $K$. Allow different
primes. On $C$ take a divisor $D$ consisting of $d$ points with
distinct finite nonbranch coordinates, each coordinate rational
or quadratic over $J$. Assume the monic polynomial $h_D$ lies in
$J[X]$. The choices of square roots defining the points need not
be over $J$.

1. If $6d<n$ and $[D]$ is torsion, then $h_D\in\mathbb Q[X]$.
   The same conclusion holds for $4d<n$.
2. For one such cyclic field of degree $m\ge4$ and $6d<n$,
   if $h_D$ generates $J$ by its coefficients, **no nonzero
   multiple** of $[D]$ is defined over a proper subfield of $J$.

Here "defined over" in 2 refers to the original Jacobian over
$\mathbb Q$. The assertion includes the division hull of the sum
of the lower-layer groups, since the subfields are nested.

**Proof.** At each ramified $p$ take a local Galois field $E$
containing $J$ locally, the coordinates, the ordinates and their
conjugates, and $\sqrt p$. More precisely one adjoins all conjugate
projected roots by square roots, then all ordinates by square roots.
This is a 2-extension. Its ramification index divides $4m_p$,
where $m_p$ is the local ramification index of $J$. Indeed each
multiquadratic layer has cyclic inertia of exponent at most two
at an odd prime. Include $\sqrt p$ in the first layer. All other
conductors are unramified at $p$, so $m_p$ divides $(p-1)/2$
by reality of the prime-conductor factor. This gives exactly
$e\mid 2(p-1)$.

Transfer $D$ to $C'$ and denote its signed vector by $B$. For
each inertia element $\sigma$, $j(\sigma B-B)$ belongs to the
formal kernel by §3. If $[D]$ is torsion, this difference is
torsion. For $6d<n$ the second short-relation test makes
$\sigma B=B$. In particular the projected roots as a set are
fixed, since $D$ has distinct coordinates. The affine change in
$x$ was rational over $\mathbb Q_p$, so inertia fixes the original
polynomial too. These inertia groups generate the global Galois
group of $J$, being the individual conductor factors. This proves 1
in the stated smaller range.

For the refinement, every ramified $p$ here is at least 5. Put
$T_\sigma=j(\sigma B-B)$. These differences are a cocycle on
tame inertia with values in the formal torsion. By §2 and
commutativity of tame inertia,
$$
         (\chi(\rho)-1)T_\sigma=(\chi(\sigma)-1)T_\rho .
$$
One may work in the finite tame compositum with $\mathbb Q_p(\zeta_p)$.
Choose $\rho,\lambda$ with characters $-1,3$. Then
$T_\rho+T_\lambda=0$ and $\rho B+\lambda B=2B$ by $4d<n$.
Equality in the Euclidean triangle inequality gives
$\rho B=\lambda B=B$ since both preserve the Euclidean norm.
Now $T_\sigma=0$ for every $\sigma$ by the identity, and
$\sigma B=B$ by the first short-relation test. This proves 1.

For 2 take $\sigma$ in inertia mapping to the order-two
automorphism of $J$. It can be taken as the $m/2$ power of a lift
of a generator. It fixes $\sqrt p$ since $m/2$ is even. Thus the
change to $C'$ commutes with this $\sigma$. A multiple defined
over a proper subfield would make $j(\sigma B-B)$ torsion.
The $6d<n$ argument now contradicts primitivity. $\square$

**Application to (9).** Already for $n\ge5$ the coordinate of
a torsion point in the Abel image must descend to $\mathbb Q$
in this construction. For $n\ge7$, $m\ge4$, a primitive point
$P\in C(J)$ requires rank growth by at least $m/2$ over the
penultimate field. Indeed $[P]$ is moved modulo torsion by the
last involution. Its nonzero anti-invariant projection in the
rationalized group generates a module over
$\mathbb Q[X]/(X^{m/2}+1)$, a field of degree $m/2$.
This applies to **any** primitive point of (9), with or without
the local tests. For example a direct (10) supplies the point by
$V=N_{KJ/J}w$. No existence follows from rank growth alone.

**Quadratic settings.** For $n\ge9$ and $a$ any generating
coordinate, an odd-torsion construction using the two roots of a
monic positive definite quadratic with coefficients in $J$ can
only give a rational quadratic. This treats N1 in the stated
fields even if the lifted divisor itself requires a larger field.
It leaves general coefficients in $P$ open.

## 5. Pooling settings at the prime 3 [proof-review]

Now require 3 inert and unramified in $K$, and fix $a$ while
pooling settings. This condition on $K$ can be imposed in every
degree of the sufficient test in
[Prescribing Frobenius §3](Wall-Prescribed-Frobenius.md).
In addition to the descended settings in §4, allow coefficients
in **any** number fields split completely at 3. Fix a single
embedding of the algebraic closure into $\overline{\mathbb Q}_3$.
All these coefficients then lie in $\mathbb Q_3$. The same proof
works just assuming this last property for the chosen settings.

* For $n\ge7$ there are at most **three** finite nonbranch
  coordinates in $\mathbb Q_3$ with a torsion lift on $C$. On
  $C'$ each coordinate reduces in $\mathbb P^1(\mathbb F_3)$.
  Above finite residues the two points differ by involution.
  Two torsion lifts in the same projected residue can be given
  matching signs, so their difference is formal torsion of length
  at most two. By §3 they have equal coordinate. Above infinity
  the lift itself would give formal torsion of length one,
  impossible. The local field required for finitely many such
  comparisons is multiquadratic.
* For $n\ge13$ there are at most **eighteen** monic separable
  quadratics with coefficients in $\mathbb Q_3$ away from the
  branch points admitting a torsion lift of the pair. Work now
  in a compositum of two successive multiquadratic layers, first
  for the roots and $\sqrt3$, then for the ordinates. Its
  ramification index divides four. The unordered pair of reduced
  $z$-coordinates is Frobenius-stable. Count lifts up to
  simultaneous involution on the special fibre. If two lifts
  reduce to the same pair of points up to this sign, their
  difference after choosing the sign is formal torsion of length
  at most four. By §3 the original projected pairs coincide.
  If the reduced pair cancels, including twice infinity, the
  class itself would be formal torsion. For a pair of opposite
  finite reductions their Abel images sum to zero by the
  involution identity on the smooth locus.

  There are three repeated finite residues with one allowed sign
  pattern each, three distinct finite rational pairs with at most
  two each, three conjugate pairs from $\mathbb F_9$ with at most
  two each, and three pairs containing infinity once with one
  each. The sum is $3+6+6+3=18$.

Thus at $n\ge23$ even **pooling** all these quadratic torsion
settings cannot reach the $n-3$ distinct forms of
[Nearby Poles Theorem 1](Wall-Nearby-Poles.md)
[proof-audited, [second audit](Audit-Reciprocal-Lift-Second.md)].
This conclusion is about the supply for that sufficient test.
It allows a different generator for each input, but counts forms at
one generator. It does not preclude a dependence using fewer forms,
nontorsion classes, or the unrestricted N1 proposal. In (9) the
same pooling already fails to supply $n+1$ shifts by the first bound.

## 6. Remaining arithmetic

The torsion strategy and construction by division from smaller cyclic
layers are **closed in the scopes of §4**. No rank hypothesis enters
the exclusion. The direct question is to produce a point on (9)
whose class is new modulo division, with the local tests of
[Global Factors §8.3](Wall-Global-Factors.md#L852), or to supply
$w$ directly. The condition actually needed in §1 is divisibility
by **two**, which is compatible with infinite order and with the
lower bound on rank. There is no negative conclusion for the
offset construction as a whole, for $P_{\rm Alg}$, or for $M,M_8$.
