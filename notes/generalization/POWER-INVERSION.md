# When a prescribed length produces an algebraic number

2026-12-27 UTC · Codex · full $P$ · [proof-review]

**Result.** On a nonlinear rational power curve under an invertible
algebraic affine map, one algebraic arc length between distinct
algebraic points implies all such lengths are algebraic. The exact
test is a Legendre derivative in §1. In the algebraic case the
inverse constructs all real roots of an explicit polynomial family.
In §3 one marked arc of a sheared $x^{23/22}$, with settings
prepared by degrees through ten, gives a **box width of degree 920**
over $\mathbb Q$. Its normal closure has an $S_{46}$ section.
This is an explicit family, not a solution to general degree 46.

**Test.** On a rational power graph allow an arbitrary nonsingular
affine change with algebraic coefficients. Classify when an arc between
two distinct algebraic points can have algebraic length. This tests
the odd/even rule of [R1 §5.6](../offset-inversion/R1-whewell-base.md)
on genuine shears. A disappearing logarithm in an odd case would
disprove the rule there. Outside the elementary cases, test whether
a positive holomorphic integral prevents accidental algebraic values
of a second-kind integral. Failure of that pairing would leave a gap.

For actual root acquisition, use the zero-log shears to invert a
polynomial by `arc_of_length`. Test whether squaring the equation
loses branches or only gives an imprimitive polynomial. At the largest
index guaranteed by the degree-ten theorem, test $F(T)=1$ over
the shear field. A reducible polynomial or a small Galois group
would defeat the proposed full-symmetric example. Require exact
support and a squarefree multi-prime check. These tests concern a
class of permitted constructions, with no claim of arbitrary-degree
closure.

## 1. The dichotomy [proof-review]

Start with $y=x^\lambda$ for rational $\lambda$, on $x>0$,
including zero when allowed. A constant nonzero multiplier can
be absorbed in the affine map. Lines ($\lambda=0,1$) are elementary.
If $0<\lambda<1$ interchange the two coordinates, replacing $\lambda$
by $1/\lambda$ and adjusting the map. In the remaining cases let
$u,v$ be the two independent columns of its linear part. Set
\[
 r=\frac1{\lambda-1},\qquad
 c=\frac{u\cdot(\lambda v)}{|u|\,|\lambda v|},\qquad
 t=\frac{|\lambda v|}{|u|}x^{\lambda-1}.
\]
Thus $|c|<1$, and $r>0$ or $-1<r<0$. Ordinary Euclidean length
is a positive algebraic multiple of
\[
 \int_A^B t^{r-1}\sqrt{Q(t)}\,dt,\qquad Q=1+2ct+t^2,\quad A<B,       \tag{1}
\]
with ordered transformed endpoints. The multiple is
$|u|\,|r|(|u|/|\lambda v|)^r$. Endpoints are finite algebraic, with
$A=0$ allowed only for $r>0$.

**Theorem.** The length is algebraic exactly when
\[
                r=n\in\mathbb Z_{>0},\qquad P_n'(c)=0,               \tag{2}
\]
where $P_n$ is the Legendre polynomial. In this case every such
length is algebraic. Otherwise every such length is transcendental.
For nonintegral $r$ it even lies outside the algebraic linear span
of algebraic numbers and logarithms of algebraic numbers.

Consequently starting at an algebraic point and marking off a
nonzero algebraic length on any of the other graphs gives a
transcendental parameter whenever the arc exists. At least one
plane coordinate is then transcendental by invertibility. This
conclusion concerns the numbers. Using a given start, length and
map in a drawing additionally requires their data to be in $P$.

### 1.1. The integral case and the lost shears

For $r=n$ integral, set $w=\sqrt Q$ and use $s=t+c+w$ as
coordinate on the conic. Then $t+c=(s-(1-c^2)/s)/2$ and
$w=(s+(1-c^2)/s)/2$. On the positive sheet $s>0$ is strictly
increasing. The differential in (1) is a Laurent polynomial in
$s$ times $ds$, so its only possible nonalgebraic contribution
is the $ds/s$ term. Its coefficient is the coefficient of $1/t$
at positive infinity, namely
\[
 [z^{n+1}]\sqrt{1+2cz+z^2}=
 \frac{1-c^2}{n(n+1)}P_n'(-c).                                   \tag{3}
\]
To see this multiply the [Legendre generating series](https://dlmf.nist.gov/18.12#E11)
by $1+2cz+z^2$ and apply the [three-term and derivative identities](https://dlmf.nist.gov/14.10).
For nonzero coefficient the logarithm of the positive algebraic
endpoint ratio different from 1 is transcendental by Hermite–Lindemann.

When (3) vanishes there is a polynomial $B_n$ of degree $n-2$ with
\[
 U=Q^{3/2}B_n,\qquad U'=t^{n-1}\sqrt Q,\qquad
 QB_n'+3(t+c)B_n=t^{n-1}.                                       \tag{4}
\]
Indeed there is then a rational primitive with poles only above
infinity. Take its odd part for $w\mapsto-w$. It is $w$ times a
polynomial by regularity on the smooth affine conic. Differentiation
forces that polynomial to be divisible by the squarefree $Q$.
Leading terms and the absence of odd constants give uniqueness and
the stated degree. Here $n=1$ never qualifies.

At $c=0$ one recovers precisely even $n$ and the older polynomial
in the secant. At $n=3$ **both** $c=\pm1/\sqrt5$ work, with
$B_3=(t-5c/3)/4$. This corrects the unrestricted reading of the
odd-$n$ exclusion in R1 §5.6. It leaves the unsheared rule intact.

### 1.2. Nonintegral $r$ cannot give an algebraic exception

Write $r=k/m$ in lowest terms with $m>1$, allowing negative $k$.
Substitute $t=z^m$. On the smooth completion $C$ of
$Y^2=f(z)=Q(z^m)$ of genus $m-1$, the differential up to a
nonzero constant is
\[
 \eta=z^{k-1}Y\,dz .
\]
Under $z\mapsto\zeta_m z$ it has nontrivial character $k\bmod m$.
Its possible poles over zero and infinity are fixed individually,
so residues vanish. The path misses the poles, since it stays
positive if $k<0$.

**It is not exact.** Otherwise choose a primitive odd under
$Y\mapsto-Y$ and in character $k$ by projection. It has the form
$Y R(z)$ with $R$ Laurent polynomial. At a nonzero branch point
even a simple pole of $R$ would give a pole of the primitive.
Differentiation gives $f\mid R$ in the Laurent ring. Writing
$R=fD$ gives
\[
                  fD'+\tfrac32 f'D=z^{k-1}.
\]
If $l,h$ are the lowest and highest exponents of $D$, both are
$k\bmod m$. The extreme terms on the left have degrees $l-1$ and
$h+2m-1$, with nonvanishing multipliers $l$ and $h+3m$. They
cannot both equal $k-1$.

**The period obstruction.** Let $j\in\{1,\dots,m-1\}$ be $k\bmod m$.
The cohomology class of $\eta$ is nonzero by the primitive criterion
of [Power periods §2](POWER-PERIODS.md). In complex cohomology it is
of the form
\[
             b[\omega_j]+d[\overline{\omega_{m-j}}],
       \qquad \omega_i=z^{i-1}\,dz/Y,\quad (b,d)\ne(0,0).            \tag{5}
\]
Indeed the displayed holomorphic basis for $1\le i<m$ and its
complex conjugate split cohomology by Hodge type and the character
leaves just these two lines. Both holomorphic forms have strictly
positive integrals on the actual path. The coefficients in (5)
need not be algebraic.

Suppose the integral is an algebraic linear combination of algebraic
numbers and logarithms of algebraic numbers. We may move all poles to
one algebraic point $R$ off the path. Indeed the zero residues give
algebraic polar parts of local primitives at the old poles. Take a
rational function $h$ over $\overline{\mathbb Q}$ with these polar
parts, allowing an extra pole at $R$. Riemann–Roch gives this directly.
For $N>2g(C)-2$ adding the allowed old poles to $NR$ increases the
dimension by exactly the number of prescribed coefficients. Replacing
$\eta$ by $\eta-dh$ leaves its class (5) unchanged and changes its
integral by an algebraic number. Use the generalized Jacobian $G$ of
$C$ with modulus a sufficiently large multiple of $R$, and a product
$B$ of additive and multiplicative groups for the comparison.
As in [Power periods §3.3](POWER-PERIODS.md), the
[analytic subgroup theorem](https://home.mathematik.uni-freiburg.de/arithgeom/preprints/huber-einsmotive.pdf#page=59)
gives a connected subgroup $H\subseteq G\times B$ containing the
path logarithm tuple in its Lie algebra and killed there by the
relation. Let $A$ be its image in the ordinary Jacobian $J$.
Then $H\cap(G\times0)$ still maps onto $A$ since $B$ is affine.
Its identity component $U$ does too. The invariant form representing
$\eta-dh$ vanishes on $U$.

It follows that $[\eta]$ restricts to zero on $A$ under the usual
identification $H^1(J,\mathbb C)\simeq H^1(C,\mathbb C)$. Here are
details of this step. The affine kernel of $G\to J$ is a vector
group since the modulus has a single support point. The local
units modulo constants and higher units are just principal units
with the truncated logarithm
([generalized Jacobians §5.5](https://static1.squarespace.com/static/5aff705c5ffd207cc87a512d/t/5b037363aa4a99b7ce1ae0a3/1526952805840/Generalized%2BJacobians.pdf#page=65)).
Thus $H_1(G)\to H_1(J)$ is an isomorphism and the periods agree
with those of $\eta$ by the Abel map. Every loop of $A$ lifts to
$U$ after taking a multiple in homology. A surjective morphism of
connected complex algebraic groups is a Lie group fibration with
finitely many kernel components. Hence all the restricted periods
vanish.

Pullback to $A$ preserves Hodge types. By (5) at least one of
$\omega_j,\omega_{m-j}$ vanishes on $A$ as an invariant form.
The original path's Abel logarithm lies in $\operatorname{Lie}A$,
contradicting strict positivity of that coordinate. This proves
the theorem without any simplicity assumption on the Jacobian.

## 2. A polynomial solved by measuring along the curve [proof-review]

For $n\ge3$ take any **nonzero** root $c$ of $P_n'$ in $P$.
All $n-1$ derivative roots are real, simple and interior to $(-1,1)$
by Legendre orthogonality and Rolle. For $3\le n\le22$ they are
available unconditionally by [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean)
[Lean]. Discard a factor $c$ if present and solve in $c^2$ in degree
$\lfloor(n-1)/2\rfloor\le10$. For larger $n$ the rule requires
the indicated shear to be available.

Set $F=Q^3 B_n^2$. For **any** $h\in P$ all real solutions of
\[
                    F(T)=h,\qquad \deg F=2n+2                      \tag{6}
\]
belong to $P$. For $T\ge0$ draw
\[
 \left(\sqrt{1-c^2}\,x,\ cx+\frac{n}{n+1}x^{1+1/n}\right),
 \qquad 0\le x\le T^n .
\]
The base curve is built on the whole positive axis by `power_law`
and the [affine map theorem](../../Pptc/Geometry/Transforms.lean#L446)
[Lean]. The length to this endpoint is $n(U(T)-U(0))$, by $x=t^n$.
If $h<0$ there are no solutions. Otherwise take each sign in
$n(\pm\sqrt h-B_n(0))$, retaining nonnegative lengths only.
The speed is everywhere positive and $U$ increases to infinity on
this ray. Lay the indicated length from the origin by `arc_of_length`
and use `box_xmax` on the resulting compact arc. The horizontal
coordinate gives $T^n$ after division by $\sqrt{1-c^2}$, then a
power curve gives $T$. Zero is immediate. For negative $T$ use
$-c$ and $-T$, since uniqueness in (4) gives
$B_{n,-c}(t)=(-1)^n B_{n,c}(-t)$. Thus squaring causes no lost
real branch. Algebraic inputs give outputs in $P_{\rm Alg}$.

For reproduction put $b_i=[t^i]B_n$, taking absent indices as zero.
Descending from $j=n-1$ through $1$ use
\[
 (j+2)b_{j-1}+(2j+3)c b_j+(j+1)b_{j+1}=[j=n-1].                  \tag{7}
\]
The constant equation $3cb_0+b_1=0$ is the shear test.

### 2.1. Monodromy

The geometric group of $F(T)-h$ over $\mathbb C(h)$ and the
arithmetic group over $\mathbb Q(c)(h)$ are both $S_{2n+2}$.

Indeed $F'=2t^{n-1}Q^2 B_n$. Also $B_n(0)\ne0$, since otherwise
(4) would force $U$ to vanish to order $n$ at zero, impossible
for $B_n$ of degree $n-2$. Equation (4) makes every root of $B_n$
simple and disjoint from $Q$. Thus the branch partitions over
$0,F(0),\infty$ are respectively
\[
        (3,3,2^{n-2}),\qquad (n,1^{n+2}),\qquad (2n+2).
\]
There is no proper polynomial decomposition $F=G\circ H$.
If $G$ ramifies at $H(0)$, the only point over $H(0)$ under $H$
must be 0 by uniqueness of ramification above $F(0)$. Then
$\deg H$ divides $n$ and $2n+2$, hence equals two. This would
make $F$ even, but its two triple zeros do not sum to zero since
$c\ne0$. Otherwise $H$ has ramification index $n$ at zero, so
$\deg H\ge n$ forces $\deg H=n+1$ among proper divisors of $2n+2$.
Then $G$ is quadratic. Its finite critical value must be zero,
since the alternative is $F(0)$ and the unique ramified point
there was assumed unramified under $G$. This would make every
zero of $F$ even in multiplicity, again impossible.

Therefore the group is primitive. An intermediate block would
give an intermediate rational function field by Lüroth, hence a
polynomial decomposition after moving the unique intermediate
pole to infinity. The $n$-cycle fixes $n+2$ letters, so
[Jones's cycle theorem](https://arxiv.org/abs/1209.5169)
gives at least the alternating group. The full cycle at infinity
is odd, hence the geometric and arithmetic groups are **both**
the full symmetric group for either parity.

Over $\mathbb C(\sqrt h)$, as in the length prescription, the
geometric group is symmetric for even $n$ and alternating for odd
$n$. Indeed the discriminant up to a nonzero constant is
$h^{n+2}(h-F(0))^{n-1}$ by the derivative formula. It becomes a
square exactly for odd $n$, and the index drops by at most two.

## 3. A box width of degree 920 [proof-review, exact, exact mod p]

Take $n=22$ and $c$ the largest positive root of $P_{22}'$.
For a smaller check take $n=6$ with
$c=\sqrt{(15+2\sqrt{15})/33}$. In either case compute $b_0$ by
(7) and put $D=(1+c)/\sqrt{1-c^2}$. Here is the entire prescription
after the coefficient preparation,
\[
 \begin{aligned}
 \Gamma(x)&=\left((1+c)x,\ D\left(cx+\frac n{n+1}x^{1+1/n}\right)\right)
                &&(x\ge0),\\
 \text{length from the origin}&= Dn(1-b_0),\\
 W&=\max\{\text{horizontal coordinate of the marked arc}\}.
 \end{aligned}                                                     \tag{8}
\]
The factor $D$ is a uniform scaling of §2 applied **before**
marking. It makes the width distinguish the conjugate shears.
All input data are in the field generated by $c$ and a square
root. The choice of $c^2$ costs degree ten for the larger example.
No root of (6) is an input.

The prescribed length is positive. Integrate (4) radially from
zero to either complex root of $Q$, continuing the positive square
root until the last point. The root has modulus one, $U$ ends at
zero and $|\sqrt Q|\le2$ on the segment. Thus $|b_0|\le2/n<1$.
There is a unique positive $T$ with $U(T)=1$. The horizontal
coordinate of (8) is strictly increasing and
\[
                       W=(1+c)T^n,\qquad F_c(T)=1.                  \tag{9}
\]

**Exact specialization checks.** The
[replay](scripts/power_inversion.py) checks irreducibility over
$\mathbb Q$ of the monic normalization $H$ of $P_n'(c)/c$,
of degree $n-2$ for both even indices. The actual nonzero degrees
of $F_c(T)-1$ are $\{0,6,7,\ldots,14\}$ and
$\{0,22,23,\ldots,46\}$ respectively. The derivative formula excludes
degrees $1$ through $n-1$. Nonvanishing elsewhere is witnessed by
the union of the supports in each pair of reductions. These are
the equations matched to the marked arc in §2.

| $n$ | prime | $c$ modulo the prime | squarefree factor degrees of $F_c-1$ |
|---|---:|---:|---|
| 6 | 113 | 72 | $1,2,11$ |
| 6 | 173 | 167 | $14$ |
| 22 | 227 | 151 | $46$ |
| 22 | 281 | 153 | $17,29$ |

Each displayed $c$ is a simple root of the good reduction of $H$,
so defines a degree-one place of $K=\mathbb Q(c)$ by Hensel lifting.
All coefficient denominators and leading terms are units as needed
for the monic normalizations. By Frobenius on the distinct reduced
roots, the Galois group over $K$ contains a full cycle and, by
powering, a prime cycle of length $l=11$ or $29$. Since
$l>N/2$ for $N=2n+2$, the transitive group is primitive. In any
proper block system both the block size and the number of blocks
would be smaller than $l$, forcing this element to act trivially.
It fixes at least three letters. Jordan's prime-cycle theorem
([Jones, Thm 1.1](https://arxiv.org/pdf/1209.5169#page=1)) gives
$A_N$, and the full cycle is odd. Thus the group over $K$ is $S_N$.

**Why the box itself retains every conjugate.** Adjoin to $\mathbb Q$
the splitting field of $H$, the $n$th roots of unity and all $n$th
roots of the numbers $(1+c)/(1+c')$ for all pairs of conjugate
shears. Call the resulting Galois extension $E$. Over the splitting
field the remaining group is solvable. The splitting field group
has order at most $(n-2)!$. Thus $\operatorname{Gal}(E/K)$ cannot
have $A_N$ as a composition factor. Over $E$ the group of $F_c-1$
is a normal subgroup of $S_N$ whose quotient is a quotient of
$\operatorname{Gal}(E/K)$. It still contains $A_N$, so $F_c-1$
is still irreducible.

If two conjugate pairs $(c,T),(c',T')$ give the same width,
$T'=\lambda T$ with $\lambda\in E$ and
$\lambda^n=(1+c)/(1+c')$. Hence $F_{c'}(\lambda X)-1$ and
$F_c(X)-1$ are proportional over $E$. By the derivative formula
the two nonzero double zeros of the derivatives are exactly the
two roots of the respective quadratics, with the first pair
scaled by $1/\lambda$. Comparing their products forces
$\lambda^2=1$. Since $n$ is even this implies $c'=c$, and
comparing the sums gives $\lambda=1$ since $c\ne0$. Thus no two
pairs coalesce. All $(n-2)N$ embeddings of $K(T)$ give distinct
widths, proving
\[
        \mathbb Q(W)=K(T),\qquad
        [\mathbb Q(W):\mathbb Q]=
        \begin{cases}56& n=6,\\920& n=22.\end{cases}
\]
In particular the normal closure over $\mathbb Q$ has the
$S_N$ quotient on restriction to the subgroup fixing $K$.
**Independent width check [exact mod p].** The replay checks
the norms in the parameter $T$ by interpolation. Separately,
`check_width` works in the algebra of the monic $H(c)$ and the
monic normalization of $F_c(T)-1$. It computes the characteristic
polynomial of **the box reading** $(1+c)T^n$. For its $i$th power
sum use Newton sums of $T$ at index $ni$, multiply by $(1+c)^i$,
then trace over $c$ by extracting the coefficient of degree
$\deg H-1$ after multiplication by $H'$ and reduction modulo $H$.
This trace formula follows by Lagrange interpolation. Newton's
identities over the prime field recover the width polynomial.

| $n$ | prime | degree | trace | constant term | degree of gcd with derivative |
|---|---:|---:|---:|---:|---:|
| 6 | 1000003 | 56 | 840252 | 141191 | 0 |
| 6 | 1000033 | 56 | 418604 | 104760 | 0 |
| 22 | 1000003 | 920 | 453429 | 680282 | 0 |
| 22 | 1000033 | 920 | 542504 | 842700 | 0 |

All denominators here are prime to the test primes. Squarefreeness
in either reduction proves distinct widths in characteristic zero.
Irreducibility over $\mathbb Q$ uses transitivity on pairs from
the two irreducibility checks above, not irreducibility of the
width polynomial modulo a prime.

**Consequence for towers [proof-review].** No tower over $\mathbb Q$
using arbitrary solvable algebraic steps and polynomial roots of
degrees at most 45 can produce this width for $n=22$. In the normal
closure, each new layer embeds over the preceding normal closure
in a product of conjugate step groups. A subgroup of such a product
has a filtration with quotients in the individual groups by taking
successive projection kernels. None can contribute $A_{46}$, by
solvability or the bound $45!<46!/2$. But the $S_{46}$ section above
requires it. This comparison allows complex algebraic steps and
does not include arbitrary trinomials, transcendental operations,
or other unbounded-degree drawings. It gives no separation from
$M$ or $M_8$, and leaves real closedness open.

## 4. Replay

Run `python notes/generalization/scripts/power_inversion.py` with
SymPy, python-flint and mpmath. The default run replays the listed
places. The optional `--search` rediscovers them. [exact] The test
compares (3) and the obstruction left by (7) to $P_n'$ at every
$3\le n\le22$. [exact mod p] The specializations, support witnesses
and squarefree norms are in §3. [numerical] The last step works
from the speed of (8) by quadrature and length inversion first,
then checks $|U(T)-1|<10^{-60}$ at 75-digit working precision.

| $n$ | $c$ | length marked | width |
|---|---:|---:|---:|
| 6 | 0.830223896278567 | 18.5690357402192 | 5.34270720220210 |
| 22 | 0.985527155878733 | 256.420392506751 | 21.1256310274087 |

The exact settings are (7)–(8). Rounding either input does not
certify a degree. All drawing claims refer to the idealized
constructors in [Defs](../../Pptc/Defs.lean).
