# Changing the generator before a sine crossing

2026-12-20 · Codex (GPT-6) · Front 4, full $P$ · New proofs [proof-review].

**Result in brief [proof-review].** Given $f$, try to replace its root
$x$ by a generator $y$ suitable for the sine crossing. Test $y=R(x)$
and $x=R(y)$ separately. For rational functions of degree at most $d$,
both tests have a sharp dimension threshold $2d+3\ge n$. At equality
the finite choices can require field degrees divisible by every prime
through $n-2$, even after adjoining the input's splitting field (§2).
In the opposite range $n\ge3d+5$, a generic successful presentation
is unique up to scale and its projective generator descends to the
input field (§3). For any finite candidate set, §4 decides whether
earlier octic and solvable steps suffice. The [executable](scripts/WALL_rational_generators.py)
searches for rational certificates directly from coefficients (§6).
No construction for every input is known.

## 0. Mechanism and relevance gate

Use the quotient algebra $K=k[X]/f$ of an arbitrary monic separable input
of degree $n\ge9$, over a real number field $k\subseteq P$. Write $x=X\bmod f$.
Seek a generator $y$ with characteristic polynomial a scaled
$T_n+aT_1+b$. Allow rational functions in **both** directions, separately.
In the direct test $y=R(x)$. In the inverse test $x=R(y)$. The coefficients
must be reached before the crossing. All identities can be checked in $K$.
This targets [front 4](ledger/FRONTS/trinomial-and-PRC.md) §1, item 6
and [PLAN-wall](PLAN-wall.md) §§0–0.2, independently of the input family.

Uniform questions, before computing.

1. For which degrees $d$ can either test with $\deg R\le d$ even
   dominate the space of inputs? At the first dimensionally possible odd
   degree $n=2d+3$, the direct test should be a proper intersection on
   the Chebyshev moment surface. Extraneous points with coincident
   images, zero variance or cancelled denominators would invalidate the
   proposed count. A single transitive fibre with a large prime in its
   size would obstruct preparation by arbitrarily many small degree steps.
2. In the inverse direction can one actually recover the coefficients
   from the input by arithmetic and square roots? Test whether the
   tangent space $U$ of allowable root motions recovers the hidden
   coordinate from $U\cap x^{-1}U$. An extra direction or a second
   inequivalent coordinate would defeat this argument. Success gives
   acquisition on a class of nonlinear changes in unbounded degrees.
3. Test the construction on dense inputs with the change withheld,
   verify the full endpoint characteristic polynomial and the inverse
   in the algebra, and test rejection on a perturbation. These controls
   test individual proof steps and the recovery code. Failure would
   require narrowing the claim.

The tests concern full $P$. No membership conclusion for $M$ or $M_8$
uses a sine crossing. No method here treats a general prior degree step
as a permitted drawing operation.

## 1. Two tests for an arbitrary input [proof-review]

Write $C_0=2$, $C_1=Y$, $C_j=YC_{j-1}-v C_{j-2}$, so that
$$
 F_{v,c,b}(Y)=C_n(Y,v)+cY+b
 =2v^{n/2}T_n(Y/(2\sqrt v))+cY+b.                 \tag{1}
$$
The identity follows from the two recurrences. In particular $C_n$ is
monic with second and fourth lower coefficients $-nv$ and
$n(n-3)v^2/2$. Require $\chi_y=F_{v,c,b}$ squarefree and $v>0$ for the
real construction. Projectivize the vector $y$ after centering it. A
scale $\lambda$ acts on $(v,c,b)$ by weights $(2,n-1,n)$.

Given $f$, use its companion matrix for multiplication by $x$. For
$y=\sum_{j<n}t_jx^j$, compute $\chi_y=\det(YI-y)$ by multiplication
matrices. Impose trace zero, set $v=-[Y^{n-2}]\chi_y/n$, and compare
coefficients of $Y^{n-3},\ldots,Y^2$ in (1). The last two coefficients
determine $c,b$. In this projective space impose one of the following
rank drops, writing $V_d(w)=(1,w,\ldots,w^d)$ with entries as columns
in the input basis.

* **Direct.** Project $yV_d(x)$ to $K/\langle V_d(x)\rangle$ and
  require a nonzero kernel vector $B$. Then $yB(x)=A(x)$.
* **Inverse.** Require a nonzero kernel of
  $[V_d(y),-xV_d(y)]$. Then $x B(y)=A(y)$.

In either test check that the denominator is a unit, and reduce the
rational function by cancelling common factors. These are equations
over the input field. Over a specified number field, in a finite fibre
one can find all rational candidates by elimination, factoring
univariate polynomials there and keeping linear factors. For example,
work in the disjoint affine charts with first nonzero coordinate one,
take univariate elimination in each coordinate, then check the finite
Cartesian product. One can enforce nonvanishing by an auxiliary inverse.
This procedure has no claim of polynomial running time. The same test
works after adjoining previously obtained coefficients. A rational
representative of a projective class costs no root extraction.

**Readout.** Squarefree $\chi_y$ makes $1,y,\ldots,y^{n-1}$ a basis
by the Vandermonde determinant after splitting. Solve linearly for
$x=h(y)$, even in the direct test. The endpoint has powers $n,n-2,\ldots$
through $0$ or $1$ together with $0,1$, deleting any coefficient that
vanishes after adding $cY+b$. The full polynomial identity (1) gives
$$
 \cos(n\theta)+ c\sqrt v\,v^{-n/2}\cos\theta
                  + b/(2v^{n/2})=0,\qquad y=2\sqrt v\cos\theta .
$$
Only $|y|\le2\sqrt v$ is covered. The two transformed sine curves,
restriction to isolate a crossing and the cosine readout are
[C1 §1](C1.md), [engine inventory §1](ledger/FRONTS/engines-and-ppt-primitives.md)
and [Defs](../../Pptc/Defs.lean) (sine, translations, scalings,
restriction and intersection). A zero amplitude on the second curve
uses a horizontal line. All roots are covered if
$|c|\sqrt v+|b|/2<v^{n/2}$, by alternating signs at the $n+1$ extrema.
Even without this inequality a totally real input gives **at least
one** covered root. The real coordinates of $y$ have mean square $2v$.
For other signatures check the interval and requested real branch.
The reverse construction from an inverse candidate works entirely in
$k[Y]/F$ by expressing $Y$ in the power basis of $A(Y)/B(Y)$.

## 2. Sharp dimension threshold and the cost at equality [proof-review]

**Theorem 1.** In characteristic zero the two tests separately dominate
the space of monic inputs over the algebraic closure exactly when
$2d+3\ge n$. Below this bound even allowing all complex coefficients
misses a nonempty Zariski open of inputs. At equality $n=2d+3$ the
generic numbers of projective generators are
$$
 N_{\rm dir}=\frac{(n-2)!}{2}\binom{d+2}{2},\qquad
 N_{\rm inv}=\frac{(n-2)!}{2}\,
 \frac{d^2(d+1)^2+d(d+1)(2d+1)/3}{2}.            \tag{2}
$$
Each count is a single orbit over the generic **coefficient** field.
These are counts over the algebraic closure. They do not assert real
existence at an arbitrary input.

**Dimension and dominance.** Normalize $v=1/4$ over the algebraic
closure. The two tail coefficients and a rational function up to common
scalar give $2d+3$ parameters. Choosing the roots of $F$, and in the
direct case one preimage per root, is finite. This proves necessity.
For sufficiency take distinct real roots $y_i$ of the normalized
Chebyshev polynomial and let the tail vary. Write $R=A/B$ and
$W=A'B-AB'$. In the inverse direction, after row scaling by $B(y_i)^2$,
the tangent columns are evaluations of
$$
  1,Y,\ldots,Y^{2d},\qquad W/F',\quad YW/F'.       \tag{3}
$$
Indeed $\delta A B-A\delta B$ spans the polynomials of degree $\le2d$
for coprime data of exact degree $d$, since the kernel is scaling.
The signs of the two tail columns do not matter. If the first columns
alone do not suffice, take $W$ close to 1 by perturbing the identity
to exact degree $d$. Pair columns with $(y_i^j/F'(y_i))_i$ for
$0\le j<n-2d-1$. These rows annihilate the first columns by Lagrange
interpolation. The remaining one or two rows have full rank by the
positive Gram matrix of $1,Y$ with weights $1/F'(y_i)^2$ at the limit.
In the direct direction use local inverse branches $R(x_i)=y_i$ near
the identity. Scaling the tangent rows by $W(x_i)$ gives the first
columns evaluated at $x_i$ and the two columns $B(x_i)^2(1,y_i)/F'(y_i)$.
The same limiting test works. This also gives open sets of real inputs
with real solutions, since both differentials are surjective there.

**Boundary check at equality.** Split the input temporarily into
ordered distinct $x_i$. In the trace-zero $\mathbb P^{n-2}$ the moment
surface has equations of degrees $3,\ldots,n-2$. It has dimension two:
the normalized $v\ne0$ part is finite over the two tail parameters up
to sign, and $v=0$ gives $Y^n+cY+b$ up to scale, of dimension at most
one. It is a complete intersection of degree $(n-2)!/2$, generically
smooth by the local change from distinct roots to coefficients. The
collision locus has dimension at most one. At $v=0$ all roots have
multiplicity at most two since $c=b=0$ is excluded. At nonzero $v$
normalize to $T_n+aY+b_0$. Its second derivative has simple roots by
interlacing. A triple root $s$ forces $T_n''(s)=0$ and
$(n^2-1)as=-n^2 b_0$ by the Chebyshev differential equation.
Here $a\ne0$, since $T_n$ has simple roots. Thus at most one triple
occurs, in dimension zero.

For the direct test, for fixed $y,A,B$ each $x_i$ is among finitely
many roots of $A-y_iB$ unless the map is constant. A constant would
need at least $n-3>d$ common zeros among the distinct $x_i$, impossible.
The case $B=0$ is impossible as well. Consequently common factors,
lower degree, collisions or $v=0$ each give dimension less than $n$.
In the inverse test a common zero at a value of $y$ occurring $m$ times
costs two conditions on $A,B$ and frees $m$ inputs. There are at most
$d$ distinct common zeros for a nonzero pair, and these evaluations
are independent. Double slots therefore cost no net dimension but
already lie on the collision locus. A triple gains one but its locus
loses two. Every other common factor or degree loss also lowers the
dimension on the distinct locus. Hence generically both tests have
only valid exact-degree solutions. For these, interpolation determines
the map uniquely since $n>2d$. In the direct description generic
preimages are simple, by removing the critical incidence, a proper
closed condition before choosing any preimage. The incidence schemes
are smooth there by the explicit parametrizations and the unique
kernel line. Generic finiteness in characteristic zero gives reduced
generic fibres.

**Count.** With $H$ the hyperplane class, the direct matrix is a map
$\mathcal O(-1)^{d+1}\to\mathcal O^{d+2}$, the inverse matrix a map
$\bigoplus_{j=0}^d\mathcal O(-j)^2\to\mathcal O^{2d+3}$ on the surface.
In either case the target rank exceeds the source rank by one.
For clarity, on the projective bundle of lines in the source $E$ the
kernel condition cuts out $\operatorname{rank}E+1$ hyperplanes of
class $\xi=c_1(\mathcal O(1))$. Their product pushes down to
$c_1(E)^2-c_2(E)$ by the projective bundle relation, valid also for
the fundamental cycle of this complete intersection. Use the
[pushforward](https://stacks.math.columbia.edu/tag/02TV) and
[Chern relation](https://stacks.math.columbia.edu/tag/02TZ) with
$E^\vee$ in the quotient convention.
The two answers are the coefficients of $H^2$ in
$(1-H)^{-d-1}$ and $\prod_{j=0}^d(1-jH)^{-2}$ times the surface degree.
This proves (2).

**One orbit.** Work over the unordered coefficient space. The inverse
incidence is dominated by the irreducible parameter space of the
normalized tail and map, since the $x_i$ are their unordered image
and the matched $y$ is recovered by linear algebra. In the direct case
take the finite cover of the open parameter space choosing one simple
preimage of each root of $F$, without ordering the pairs. It is
geometrically connected. Fix a distinct root set and restrict to
$R(X)=X^d+t$. Loops of $t$ around individual $y_i$ multiply just
the corresponding chosen root by a primitive $d$th root of unity.
This is transitive on all $d^n$ choices. The restricted monodromy
is already transitive, so the smooth finite étale cover of the open
parameter space is irreducible. Its image in the projective incidence
remains irreducible. These arguments use only components meeting the
good locus, which exhaust the generic fibre by the boundary check.
This proves the single-orbit assertion. $\square$

**Corollary 2 (preparing the coefficients).** Fix any number field of
previous constants $k\subseteq P$. For every odd $n=2d+3\ge9$ there
are totally real rational $S_n$ inputs dense in the real open set of
monic polynomials with $n$ distinct real roots for which every
projective generator in each test has exactly the corresponding degree
(2) over $k$. One can require the same degrees even over the compositum
of $k$ with the splitting field of the input.

To see the last strengthening, order the $x_i$. The normalized
ordered $y$-space is irreducible. Indeed $T_n(Y)+aY$ for small
nonzero generic $a$ has simple critical points with distinct critical
values. At $a=0$ each critical value is $\pm1$ and the derivatives
of these values with respect to $a$ are the distinct critical points.
The finite branch loops are transpositions and generate a transitive
group, hence $S_n$. Thus ordering the roots gives a connected cover.
The preceding inverse parametrization and the same $X^d+t$ loops
now work over the ordered base as well. This proves geometric
transitivity even after adjoining the ordered input roots.
Apply [Hilbert irreducibility with real approximation](https://math.stanford.edu/~conrad/vigregroup/vigre02/univtori.pdf#page=12)
to a primitive element of the compositum of the normal closures of
the two generic incidences, the ordered roots and the normal closure
of $k$ over the rational coefficient field. Exclude the proper
closed sets above and the branch and denominator loci. Preserving
the full degree of this Galois cover preserves its action and the
orbits of the subgroup fixing the constants and ordered roots. This
argument uses the multivariable rational specialization theorem, not
a Hilbertianity assumption on $P$.

In particular for every prime $p\le n-2$ dividing $(n-2)!/2$ neither
generator can be prepared by any tower with all step degrees prime
to $p$. The degree of a projective point divides that of any finite
field of definition, by taking coordinate ratios. Even infinite unions
of such nested towers give no exception. Taking the largest prime
$\le n-2$ excludes arbitrary towers of steps of degree below it.
For odd $n\ge13$ this includes unlimited octic steps. Over the
compositum with the splitting field the statement concerns the cost
of **this representation** even though the input roots are then
known. It is not a lower bound on drawing those roots by other means.

The fixed $k$ quantifier matters. The result does not exclude $L$,
solvable steps with unrestricted prime divisors, larger-degree
crossings, or rational functions of higher degree. The below-threshold
dimension exclusion does allow arbitrary earlier constants.

**Other frequencies [proof-review].** The dimension exclusion
persists below $2d+3<n$ for any fixed finite list of pairs
$p>q\ge1$, even selecting $n$ distinct slots out of a higher-degree
$T_p+aT_q+b_0$. Each pair still has two continuous parameters and
finite slot choices. For a fixed finite list of full two-frequency
equations on the phase coordinate $u=\exp(i\theta)$ or its Cayley
transform, the corresponding exclusion is $2d+4<n$. The five
Laurent coefficients up to scaling give at most four parameters.
Replacing $u$ by $\lambda u$ can normalize the ratio of any two
nonzero coefficients over the algebraic closure. This removes one
parameter, since the coordinate change is fractional linear and
absorbed by the rational map in either direction. One monomial has
no roots in the torus. This covers full phase generators with
distinct slots, with no claim about subsequent projection to a
non-generating coordinate. A finite union of proper closed loci
is proper. An unbounded union cannot be excluded over $\mathbb Q$
this way. Neither count in (2) is asserted for these other shapes.

## 3. When a nonlinear change can be recovered [proof-review]

**Theorem 3.** Let $d\ge2$ and $n\ge3d+5$. On a nonempty Zariski
open of the **inverse image family** $x_i=R(y_i)$, with $y_i$ the
roots of (1) and $\deg R=d$, there is just one projective generator
in the inverse test through degree $d$, over the algebraic closure.
Thus for an input over $k$ on this open, the generator is recovered
by arithmetic over $k$. For a real presentation with all the $y_i$
in the crossing interval, every root follows by one positive square
root for normalization and the sine crossing. There are real open
sets of such presentations with $|c|\sqrt v+|b|/2<v^{n/2}$.

The input has no distinguished labeling. Order it temporarily and
work at a generic point over the complex numbers. Write $F=T_n+aY+b_0$
after normalizing the scale. The tangent space $U$ to the ordered
input locus in root coordinates is given by (3) divided by $B^2$.
Indeed (3) has full column rank generically by §2. All competing
presentations of a generic point can be taken generic in the
parameter space: the exceptional proper closed subsets have smaller
dimension, and the ordered parameter space is irreducible by the
branch-loop argument in Corollary 2. The image is taken at a smooth
point. Lower degrees have smaller image dimension. These observations
justify comparing two parametrizations by their **same** $U$.

### 3.1 Recovering a projective coordinate

Use $x$ for coordinatewise multiplication by the input slots. Then
$$
 \{u\in U:xu\in U\}=
 \{(H(y_i)/B(y_i))_i:\deg H\le d\}.                \tag{4}
$$
Indeed write $u=(P+Wl/F')/B^2$ and $xu=(Q+Wm/F')/B^2$, where
$P,Q$ have degree $\le2d$ and $l,m$ degree $\le1$. This gives
$$
 (AP-BQ)+(W/F')(Al-Bm)=0
$$
on the slots. Generically the degree-$\le3d$ columns and
$(W/F')\{A,YA,B,YB\}$ together are independent. Pair with the four
rows $y_i^j/F'(y_i)$, $0\le j\le3$, which kill the polynomial columns
since $n\ge3d+5$. At $B=1,A=(Y+2)^2,F=T_n$ the four polynomials span
all cubics and $W=2(Y+2)>0$ on the slots. The resulting weighted
Gram matrix is nonsingular. This minor stays nonzero upon perturbing
to exact degree $d$. Consequently $Al=Bm$, forcing $l=m=0$ since
$d>1$, and $AP=BQ$ as polynomials. This proves (4).

Represent a basis of (4) by rows. Its projective columns are points
of a rational normal curve of degree $d$, with parameters $y_i$.
The curve is unique: every quadric vanishing on these points vanishes
on the curve, since $n>2d$. The common zeros of the quadrics in
standard coordinates are exactly the curve, by the two-row Hankel
minors (a geometric progression or the endpoint at infinity).
Thus another normalized presentation has $z_i=M(y_i)$ for one
fractional linear $M$, since both parametrize this same curve
isomorphically by the projective line.

### 3.2 Removing the fractional linear ambiguity

Here is a generic argument independent of any pole bound in earlier
work. Write $M=N/L$ with coprime linear forms. The two configurations
$y,z$ are both generic for the family with an arbitrary fractional
linear change of the roots of $T_n+aY+b_0$. Compare the tangent spaces
of that family **at $y$**. Smoothness at generic normalized tuples
follows from invariance under fractional linear changes and generic
smoothness of the image. The tangent from varying the coordinate is
the space of evaluations of quadratics. If $G$ is the new normalized
polynomial, the two other tangent columns, pulled back using $M^{-1}$,
are $L^2/G'(z)$ and $LN/G'(z)$ up to a common scalar. Hence
$$
 L^2/G'(z)=P+l/F'(y),\qquad LN/G'(z)=Q+m/F'(y),
$$
with $P,Q$ quadratic or lower and $l,m$ linear or lower.
The cubics and $(1,y,y^2)/F'(y)$ are independent by the same positive
Gram test with three rows at $F=T_n$. Eliminating $G'$ gives
$NP=LQ$, $Nl=Lm$ identically. Thus $P=LH$ and $l=\lambda L$ with
$\deg H\le1$. Differentiating $L^nG(M)=\text{constant}\cdot F$ at
the roots gives
$$
 L^{n-1}=\text{constant}\cdot(HF'+\lambda)\pmod F .
$$
If $L$ is nonconstant, rescale it to $Y-s$ and make $F$ monic.
Lifting the congruence gives
$$
 (Y-s)^{n-1}=rF'+t(YF'-nF)+u .
$$
The coefficient of $Y^{n-1}$ gives $r=1/n$. At $Y^{n-3}$ and
$Y^{n-5}$ the $t$-term contributes zero by parity of the high
coefficients. Since the second and fourth lower coefficients of
monic $T_n$ are $-n/4,n(n-3)/32$, we get
$s^2=-1/(2(n-1))$ and $s^4=3/(4(n-1)(n-2))$, incompatible.
Thus $M$ is affine, and centering and the second moment give $z=\pm y$.
This proves uniqueness after projectivization. $\square$

**Descent and scope.** In the original power basis of $K$, Galois
acts on solutions of the equations of §1. A unique projective point
has its coordinate ratios in $k$. Force the unit and separability
conditions in §1 before elimination. The tangent argument proves
uniqueness, so the algorithm need not be given $U$ or any root.
For a real representative, a change of scale preserves positivity of
$v$ and the normalized interval condition. The inverse polynomial
$y=h_*(x)$ produced by linear algebra may have degree $n-1$ even
for a small $d$. This gives an actual change of generator applicable
to any input passing the test. The open in Theorem 3 is relative to
a locus of dimension $2d+3<n$. The theorem does not predict success
on general inputs.

### 3.3 Direct rational changes

**Theorem 4 [proof-review].** The same uniqueness and descent hold
on a nonempty Zariski open of the **direct** family $R(x_i)=y_i$,
again for $d\ge2,\ n\ge3d+5$. This is a statement about the image
of the incidence, with no assertion that a generic rational $R$ and
rational tail have a rational polynomial selecting one preimage per
root. Here the procedure of §1 finds the actual map $R$.

**Proof.** The direct tangent space is
$$
 U=\left\{ \frac{P(x)+B(x) (aA(x)+bB(x))/F'(y)}{W(x)}
                :\deg P\le2d,\ a,b\ \text{scalars}\right\}.       \tag{5}
$$
We first justify a rank test on the generic choices of the $x_i$.
Allow any specified four-dimensional space $D$ of polynomials of
degree $\le 2d$ in $X$, or a smaller one. It may depend on $R,F$
and on finitely many algebraic choices fixed when $R$ is changed by
post-translation, as specified below. The columns
$$
 P_{\le 3d}(x),\qquad B(x)D(x)/F'(y)                            \tag{6}
$$
are independent generically. Here and below spaces as lists of columns
mean evaluation of a basis.

First use **all** $d$ preimages in every slot of any subset of at
least $3d+2$ slots. Even the list replacing $D$ by all polynomials
of degree $\le2d$ is independent there. It suffices to specialize to
$R=X^d,F=T_n$, omitting a zero root if present as addressed below.
Group the powers of $X$ by exponent modulo $d$.
On each nonzero fibre the alleged dependence forces
$P_j(y_i)T_n'(y_i)+H_j(y_i)=0$ for each residue, where
$\deg P_j\le3,\deg H_j\le2$. There are at least $3d+1\ge7$ distinct
nonzero slots. At these roots $(1-y_i^2)T_n'(y_i)^2=n^2$ by
differentiating $T_n(\cos\theta)=\cos(n\theta)$. Hence the polynomial
$n^2 P_j^2-(1-Y^2)H_j^2$ of degree $\le6$ vanishes identically.
The simple factors at $\pm1$ force both polynomials to vanish.
The zero fibre was unused, so perturb the specialization to separate
it while retaining rank. This proves the assertion for all the
finitely many subsets at once.

Now take $3d+1+\dim D$ slots. For any subset of at most $3d+1$ of
them the span of their available rows has dimension at least the
subset size, by Vandermonde, and larger subsets have full rank by
the preceding paragraph. Thus one can select independent rows, one
per slot. For completeness, if a nonempty proper subset has equality
in the dimension test, select there by induction and pass to the
quotient by its span for the rest. Otherwise select any nonzero row
in the first slot and pass to its quotient, since all remaining
nonempty subsets had slack. The singleton case is immediate.

The spaces used below are fixed under $R\mapsto R+t$. Take $R,F$
generic and vary this translation. The finite branch sets in the
$t$-line for $R(x_i)=y_i-t$ are pairwise disjoint. For a generic
rational function first fix its finite branch set and then scale
its values so no branch difference is a nonzero $y_i-y_j$.
The finite branch loops generate a transitive action on each
individual fibre and act trivially on
all other fibres. They therefore connect every choice to every
other. The existence of one nonzero determinant gives generic
nonvanishing on every branch, also for a finite list of spaces
fixed along these translations. This proves (6).

Apply (6) first with $D=\langle A,B,XA,XB\rangle$. The calculation
of $U\cap x^{-1}U$ from (5) forces the two tail terms to vanish:
a relation $(aX-b)A+(cX-e)B=0$ is trivial since $\deg R>1$.
Thus the intersection is $P_{\le 2d-1}(x)/W(x)$. Another presentation
$S=C/D_0$, with normalized polynomial $G$ and slots $z$, has the
same intersection. Hence $W_S/W$ acts by multiplication preserving
$P_{\le 2d-1}(x)$. This multiplier is constant: apply it to $1$
and then successively to $X^j$ until the first degree overflow,
which would be $2d<n$. Consequently $W_S$ is proportional to $W$.

Only finitely many pencils $\langle C,D_0\rangle$ have that Wronskian.
Indeed the map from the Grassmannian of two-planes of polynomials
of degree $\le d$ to projective Wronskians is linear in Plücker
coordinates and has no base point in characteristic zero. A positive
dimensional projective fibre would meet a hyperplane from this
linear system avoiding its image, an impossibility. This finite list
is unchanged by $R\mapsto R+t$.

Multiply (5) by $W$ and express the two extra columns of the other
presentation in it. They are $D_0^2/G'(z)$ and $CD_0/G'(z)$ up to
a common scalar. Their coefficients on $BA/F',B^2/F'$ form an
invertible matrix modulo the polynomial columns, by full rank.
Eliminating $G'$ by multiplying the first identity by $C$ and
subtracting $D_0$ times the second gives
$$
 P_{\le3d}(x)+\frac{B(x)}{F'(y)}
    \big[C(aA+bB)-D_0(cA+eB)\big](x)=0,\quad ae-bc\ne0 .
$$
Now (6) applies to the span of the four products from the two
pencils. The bracket vanishes identically. This proves $S=M\circ R$
for a fractional linear map $M$, and §3.2 finishes the proof.
The uses of genericity and equal tangent spaces are justified as
in Theorem 3, using the irreducible ordered incidence in Corollary 2.
$\square$

## 4. What earlier constructions can supply [proof-review]

**Theorem 5 (finite fibres).** For any given real number field of
previous constants $k$, suppose the valid projective candidate set
in §1 over $\bar k$ is finite. There is an exact decision and
construction procedure for preparation by any number of interleaved

* real steps of degree at most eight over the current field, and
* real steps with solvable normal closure over the current field.

This considers only preparation of the specified generator before
one final crossing. It allows arbitrary auxiliary fields, even
fields outside the normal closure of the candidate set.

Compute the finite set by elimination over $k$ with the open
conditions imposed, using coordinate ratios. If empty, stop.
Take the joint normal closure $N/k$ of these coordinates and let
$G=\operatorname{Gal}(N/k)$, with complex conjugation $\iota$ in the
chosen embedding. Starting with $H=G$, replace $H$ by any proper
subgroup $J$ containing $\iota$ such that either
$$
 [H:J]\le8\qquad\text{or}\qquad
 H/\operatorname{core}_H(J)\ \text{is solvable}.
$$
Stop when no such subgroup exists. A candidate is reachable exactly
when its projective coordinates are fixed by the terminal subgroup.
Then check $v>0$ and the interval condition separately. The test
with arbitrary degree bound $m$ in place of eight decides the same
abstract tower problem. Only the bound eight is used as a general
degree rule here.

Indeed each move constructs $N^J$ from $N^H$ by a real primitive
element, since the coset action gives the normal closure group.
Real solvable steps over a previously reached real number field
are legal in full $P$: solvability by radicals in characteristic zero,
complex arithmetic on pairs of real coordinates, and complex roots
by modulus and angle using positive real powers and trigonometry.
The [Lean statement](../../Pptc/Solvable/Main.lean) is for rational
input. This relative version is a paper argument using the
[toolkit](ledger/FRONTS/engines-and-ppt-primitives.md) and
[Defs](../../Pptc/Defs.lean). For the octic rule see
[Octic](../../Pptc/Octic/Main.lean) and
[TotallyReal](../../Pptc/TotallyReal/Main.lean).

Conversely for any such auxiliary tower $k_i$, restrict
$\operatorname{Gal}(\bar k/k_i)$ to $N$, obtaining $H_i$ containing
$\iota$. An index can only decrease on taking images. In a solvable
step the image of the subgroup fixing its normal closure is normal
in $H_i$, lies in $H_{i+1}$ and has solvable quotient. Thus these
images form an allowed chain after dropping repetitions. If $H_*$
is any terminal group, induction gives $H_*\subseteq H_i$ throughout:
$H_*\cap H_{i+1}$ would otherwise be an allowed proper move inside
$H_*$ by the same index bound or restriction of the solvable quotient.
This proves necessity and independence of all choices. It also gives
the earlier numbers explicitly by fixed-field linear algebra once
the finite group and its action have been computed. This procedure
can be very large. The script below does not compute this group.

**Application before selecting any shape.** First run this procedure
on the splitting field of $f$ alone. The terminal fixed field is
reachable. The orbits of the terminal subgroup are the finest
factorization of $f$ achievable by **any** such preparation. Indeed
the image from every other tower contains this subgroup. This
gives a canonical first reduction for arbitrary input. One can
then test the remaining real factors over that reachable field.
If the earlier field was obtained by other allowed constructions,
include it in $k$ first. Any finite list of earlier algebraic
numbers generates a number field.

**Why one extra degree matters.** If $K$ is a field and $y$ is
any generator over the current base, both orientations admit
$d=\lfloor n/2\rfloor$: there are $2d+2>n$ unknown coefficients.
A nontrivial solution has nonzero denominator by linear independence
and hence a unit. For odd $n$ this is just **one degree above** (2).
The obstruction from Corollary 2 cannot be promoted to this degree.
The dimension count now leaves a surface, so Theorem 5 on its own
does not find its points.

The two directions need not give comparably small formulas. If
$y=R(x)$ and $x=S(y)$ on the same $n$ distinct slots and
$\deg R\deg S<n-1$, then $S\circ R$ fixes more points than one
plus its degree. It is the identity, and both maps have degree one.

**Local test for §5.** For prime $n$ at an odd prime $p\ne n$
of irreducible good reduction, can one certify absence of a generator
over *all* previous fields having a place of residue field
$\mathbb F_p$? Work with every reduced projective class, including
$v=0$. Failure of a regular lift modulo $p^2$ should rule out even
ramified solutions with that residue field. A missed chart, singular
seed, or proper subfield after reduction invalidates this conclusion.
This tests a step of the preparation argument on §0's perturbations,
without claiming that a local obstruction survives an arbitrary
extension of the constants.

## 5. Arithmetic recovery and exact rejection

**Lemma 6 [proof-review].** Let $n$ be prime, $p$ an odd prime
different from $n$, and $f$ monic integral at $p$ with irreducible
reduction of degree $n$. Use the equations for (1) and the rational
map as in §1. The following finite test proves nonexistence over
every number field with a residue-degree-one place at $p$.

1. In $\mathbb F_p[X]/f$ enumerate all $y$ with characteristic
   polynomial (1), including $v=0$, up to nonzero scalar. Keep all
   solutions of the linear map test. An unsupported chart or kernel
   dimension greater than one gives no verdict.
2. Normalize $B_0=1$ by common scaling and then $A_1=1$ (direct)
   or $B_1=1$ (inverse) by scaling $y$. Use only these charts when
   both coefficients are units. The system in the $n$ coordinates
   of $y$ and the $2d+3$ free parameters is
   $F(y)=0$ and $A(x)-yB(x)=0$ or $A(y)-xB(y)=0$ in the quotient.
3. At **every** reduced solution require full column rank of its
   Jacobian and inconsistency of the first linear lifting equations
   modulo $p^2$. An empty list also proves exclusion.

Indeed in a hypothetical solution at such a place first make $y$
integral with some unit coordinate. The parameters $v,c,b$ are then
integral by coefficient comparison and $p\nmid n$. The reduction of
$y$ is nonzero of trace zero, hence nonscalar. Prime $n$ makes it
a generator of the finite field. Thus the reduced $F$ must be
irreducible, and all candidates are enumerated by using $v=0,1$
or a nonsquare and taking all roots in that field. Normalize the
pair $A,B$ integrally with at least one unit. The reduced relation
persists, and a zero denominator polynomial would force the numerator
to vanish since both generators have degree $n>d$.
The prescribed charts therefore cover all possibilities unless the
test expressly gives no verdict.

Take the integer representatives of a seed and write the local
solution as seed plus $\delta$. Normalize valuation by $\nu(p)=1$.
If $0<\min\nu(\delta_i)<1$, the linear term has that minimum
valuation by a unit maximal minor. The constant residual has valuation
at least one and all higher terms strictly exceed the minimum.
This is impossible. Thus $\delta/p$ is integral and its reduction
would solve the inconsistent linear system. This includes ramified
places. $\square$

Outside this rejection test the search is sufficient only. A regular
seed lifts one digit at a time by linear algebra. Reconstruct small
rational parameters by the Euclidean algorithm, then verify **over
$\mathbb Q$** the characteristic polynomial, both inverse identities
and the strict real inequality. Lifting and finite fields only search
for a certificate. No $p$-adic quantity is a coefficient in the
drawing. A failed bounded reconstruction alone has no negative force.

**Nontriviality check [proof-review].** Do the positive inverse
controls actually require more than solvable and small-degree steps?
On the good open of Theorem 3 the normalized $T_n+aY+b_0$ has group
$S_n$ generically by Corollary 2 and retains this group on rational
specializations in every real open parameter box by the same Hilbert
argument. The permutation actions on $x$ and $y$ agree by the two
inverse identities. In this case an arbitrary sequence of solvable
or degree-$<n$ steps cannot acquire even one root. The image on the
roots retains $A_n$ at each step, by perfection for solvable steps
and the coset action for smaller indices ($|A_n|>(n-1)!$). Check
this prediction on the already chosen inverse fixtures using
squarefree modular factorizations. If the witnesses fail, only
recovery and the abstract generic statement are warranted.

## 6. Reproduction [exact]

[WALL_rational_generators.py](scripts/WALL_rational_generators.py) uses
Python 3 and python-flint (tested with 3.12 and 0.9.0). Run the file
without arguments for the self-tests. These exercise the proposed
mechanism at the rank threshold, not an enumeration of fields.
The inputs are dense with all $n+1$ coefficients nonzero. The solver
gets only $f,d$, the direction and a prime list. The tests keep a
separate copy of the withheld data for comparison.

In the inverse controls use $v=2,c=2$ and
$A=3+2Y+\sum_{j=2}^dY^j$, $B=1+Y+2\sum_{j=2}^dY^j$.
The input is the characteristic polynomial of $A/B$ modulo (1).
The Jacobian lift recovers the displayed parameters exactly. The
rank in the table is the rank of the $3d+5$ columns in §3.1.
The recovered power-basis polynomial $h$ has $y=h(x)$.

| $n,d,b$ | lift prime | rank | $\deg h$ | nonzero powers of $\chi_y$ | primes for $n,n-1$, swap |
|---|---:|---:|---:|---|---|
| $11,2,2$ | 5 | 11 | 10 | 0,1,3,5,7,9,11 | 5,29,73 |
| $14,3,3$ | 5 | 14 | 13 | 0,1,2,4,6,8,10,12,14 | 3,19,97 |
| $17,4,2$ | 11 | 17 | 16 | 0,1,3,5,7,9,11,13,15,17 | 11,53,5 |

All reductions used for the group test have full degree and are
squarefree. The last-prime profiles are $(2,9),(1,1,1,2,9),(2,15)$.
By Frobenius cycle types the first two witnesses imply double
transitivity and an odd power of the last gives a transposition,
so each group is $S_n$ [proof-review]. In all three cases (1)
matches exactly and the strict inequality of §1 holds. Adding the
lift prime to the constant term preserves every seed and defeats
the bounded recovery. At $n=11,17$ Lemma 6 certifies exclusion
for these perturbed inverse tests, and for the **direct** tests on
the unperturbed inputs at the same $d$. The certificate correctly
withholds exclusion for the successful inverse inputs and for a
perturbation by the square of the prime.

For the separate direct check use $t$ with $C_{11}(t,2)=4$ and
$x=(t+2)/(t+3)$. Here is a command from the scripts directory using
only the expanded input. Coefficients go from constant to leading.

```text
python WALL_rational_generators.py --degree 2 --direct --primes 23 --coeffs "60,-308,-1276,14212,-47256,76384,-53592,-10736,42592,-22066,-66,2053"
```

This returns $y=(x-5x^2/4)/(x-1)^2$, $v=1/4,c=0,b=-255/262144$.
The endpoint has powers $0,1,3,5,7,9,11$. The rank in (6) for
$D=\langle A,B,XA,XB\rangle$ is 11. The direct fixture checks the
other orientation, with no group assertion. The tests also verify
both composition identities and the two coefficient extractions
in (2) by truncated products for $3\le d\le40$. They do not verify
the geometric multiplicities or transitivity proof.

**Limits of the executable.** It seeks rational data, requires irreducible
good reduction at a listed prime, uses the displayed charts, full
Jacobian rank, a finite digit budget and the strict all-roots inequality.
It reports an inconclusive search unless a verified hit or a Lemma 6
exclusion is found. It does not implement general elimination on the
moment surface, the group calculation in Theorem 5 or the drawing UI.

## 7. Where the attempt stops [proof-review]

The preparation problem has different answers in two ranges. When
$n\ge3d+5$ the two relative generic loci have arithmetic inverses.
When $n=2d+3$ the input is unrestricted generically but the cost
of choosing the generator jumps to (2). The generic transitivity
argument alone cannot tell whether solvable steps remove the large
prime factors. A specific remaining question at equality is whether
the terminal subgroup of Theorem 5 fixes any candidate in either
generic permutation action. For the geometric version one can even
drop the real constraint and take all subgroups. A negative answer
there would survive Hilbert specialization preserving the full groups
and exclude solvable steps interleaved with octic steps in this
method. The answer is not needed for Corollary 2. Conversely,
nonempty real fibres at the next degree still need earlier-field
points. The general construction, including unrelated higher-frequency
and offset towers, remains open. No Lean verification of the new
arguments has been made.
