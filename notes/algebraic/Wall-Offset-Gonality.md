# A lower bound for the gonality of every curve of square witnesses

2026-12-20 · Codex (GPT-6) · Front 4 · Full $P$ offset route · [proof-review]

**Result.** Fix any separable polynomial $f$ of degree $D\ge28$. On the
form surface $S_f$, every integral curve other than a sign line has
geometric gonality strictly greater than $D$. In particular, **the curve induction
of [Certificate §5](Wall-Offset-Certificate.md) fails in every such
degree**, even if the curve can be chosen over the algebraic closure.
This settles the large-degree part of $(\mathrm{CI}^{\flat\flat})$ in
[Kummer §§5–7](Wall-Offset-Kummer.md) without assumptions on
self-intersection, smoothness of the image curve, or the Galois group.
It does not settle the existence of individual square witnesses.

There is a version for a **moving** generator. In degrees $D\ge96$ even
a moving rational substitution of degree two, including
[Moving Line §3](Wall-Offset-Moving-Line.md), cannot produce a
nonconstant configuration of two or more distinct positive definite
forms and their slope by a pencil of degree $<D$, modulo projective
changes of slope. Here and below the input is fixed along a pencil.
A single configuration on an individual input, or a family obtained
by changing coordinates on it, is not excluded.

**A single output on a generic input.** In §6 we vary just one root
of the input at a time. For $D\ge97$ there is no formula over the
generic coefficients, of total algebraic degree $<D$, producing even
the **second** square after the shift in Moving Line §3. The shift
can be chosen by the formula. This is a restriction on the algebraic
degree of preparation, not a lower bound on the number of PowerPoint
operations. A single allowed operation can have much higher degree.
For the original finite linear shift of [Ampleness](Wall-Offset-Ampleness.md),
§6.2 gives the sharp minimum degree $2^{D-4}$ over the generic
**ordered** slots and the same lower bound over unordered coefficients.

## 0. Mechanism and relevance gate

[PLAN-wall §0.3](PLAN-wall.md) asks how to produce many square
identities at one generator before drawing the root. An attractive
source would be a curve on $S_f$ with a degree-$k$ map to the line,
$k<D$, whose real fibres meet the positive definite region on an
interval. Under degree descent, specialization at available parameters
would give arbitrarily many distinct forms. This would suffice even
without the moving-line improvement, by [Certificate §2](Wall-Offset-Certificate.md).
The other attempt here is to let the change of generator move too.

The uniform test is whether the evaluations of forms of degree $m$
on a general fibre of a pencil must be both dependent (by the genus)
and independent (by interpolation). A failed genus estimate at a
constant root or a failed separator at a nonreduced point would leave
the corresponding pencils open. Success with a bound exceeding $D-1$
excludes *single* curves, including those outside covering families.
[The script](scripts/WALL_offset_gonality.py) tests the resultant,
separator and integer inequalities of this argument. It does not
search individual inputs. No polynomial endpoint or new drawing
primitive is asserted.

## 1. A theorem for evaluations of binary forms [proof-review]

Work over an algebraically closed field $k$ of characteristic zero.
Choose $D$ distinct slots $\alpha_i$ on the projective line, with
fixed vector representatives. In applications these are the roots
of $f$. For $1\le b<D$ let
$$
 X_b=\{[w]\in\mathbb P^{D-1}:
        w_i^2=Q(\alpha_i)\ \text{for a binary form }Q\text{ of degree }b\}.
$$
Evaluation is injective. The annihilator of its image gives defining
quadrics, and $[w]\mapsto[Q]$ is finite, being a restriction of
coordinatewise squaring. Write $U_b$ for the open set on which $Q$
has $b$ distinct roots, including any root at infinity. Define
$$
 m=\left\lfloor\frac{D}{2b}\right\rfloor-2,\qquad B(m)=m(m+1)+2 .
$$

**Theorem 1.** For $m\ge1$, every integral curve in $X_b$ meeting
$U_b$ has gonality at least $B(m)$ on its normalization.

For $b=2$, $X_2=S_f$. The complement of $U_2$ consists exactly of
the sign lines, since evaluating the square of a linear form gives
its values with independent signs after taking square roots.
For $D=4m+8,\ldots,4m+11$ and $m\ge5$ one has
$B(m)-(4m+11)=m^2-3m-9>0$. Thus the theorem actually gives **strictly
more than $D$** from $D=28$ on. For $b=4$ the corresponding comparison
is $B(m)-(8m+23)=m^2-7m-21>0$ for $m\ge10$.

### Genus bound

Let $C$ be the smooth normalization of such a curve, $L$ the pullback
of $\mathcal O(1)$ and $d=\deg L$. The coefficients of $Q$ are sections
of $L^2$ without common zero. Remove all constant linear factors from
$Q$, obtaining $R$ of degree $c$, $1\le c\le b$. The quotient still
has coefficients in $L^2$ without common zero. Indeed multiplication
by the fixed factor is a linear embedding with a constant left inverse.
A constant projective $Q$ cannot occur on a curve by finiteness.

Let $h$ be the number of slots that were constant roots, $h\le b-c$.
For every remaining slot $R(\alpha_i)$ is a nonzero constant multiple
of $w_i^2$ as a section. We claim
$$
                 g(C)-1\ \ge\ \frac{D-h-4c}{2c}\,d
                         \ \ge\ \frac{D-4b}{2b}\,d
                         \ \ge\ md .                         \tag{1}
$$
The middle inequality follows from $D(b-c)\ge bh$.

In a local frame of $L^2$ with local parameter $u$ take the binary
resultant
$$
                     \operatorname{Res}(R,\partial_u R).
$$
It is unchanged by adding a multiple of $R$ to the second entry.
Bihomogeneity of degree $(c,c)$ therefore makes this a section of
$L^{4c}\otimes K_C^c$. It is nonzero. Over a splitting field of
$k(C)$ the generic roots are simple, and a common root with the
derivative would have derivative zero, hence would be constant in
characteristic zero. One can choose a constant chart avoiding infinity
at the generic point.

At a point of $C$ consider the slots where $w_i$ vanishes to order
$e_i>0$, ignoring the $h$ removed slots. There are at most $c$ of
them. In the Sylvester map
$$
 (A,B)\longmapsto AR+B\,\partial_u R,\qquad
 \deg A=\deg B=c-1,\quad\deg(\text{output})=2c-1
$$
use evaluation at those distinct slots as part of the row basis.
Each such row is divisible by $u^{2e_i-1}$, hence by $u^{e_i}$.
This counts simultaneous zeros even when the special fibre of $R$
has a repeated root. Summing gives
$4cd+c(2g-2)\ge(D-h)d$, as required. In particular (1) applies to
**every** curve meeting the open set, a fact used again for linear
sections.

## 2. Two interpolation facts [proof-review]

**Lemma 2 (pencil).** If a degree-$l$ map $p:C\to\mathbb P^1$
has a general fibre on which sections of $L^j$ give all values, then
$$
                         g(C)-1\le jd-l .                    \tag{2}
$$
Indeed $p_*L^j$ is a vector bundle of rank $l$. Its determinant has
a nonzero global section by wedging $l$ sections independent over the
generic point. Thus its degree is nonnegative. Riemann–Roch and
finiteness of $p$ give $\deg p_*L^j=jd+1-g-l$. This argument only
needs independence on the generic fibre after a field extension,
as ranks are unchanged by scalar extension.

**Lemma 3 (isolated points).** In $\mathbb P^r$ let $Z$ be cut out
by any collection of quadrics. On any finite set of isolated geometric
points of $Z$, degree-$r$ forms give all values. Other components of
$Z$ are allowed, and the isolated local rings need not be reduced.

*Proof.* Use an affine chart containing the chosen points. For a
chosen point $p$ take $r$ linear combinations $F_i$ of the quadrics
isolating $p$ locally. They exist by successively avoiding the finitely
many positive-dimensional local components, since the common ideal
is primary to the maximal ideal locally. They form a regular sequence
in the regular local ring $T$ of the affine space at $p$. Put
$A=T/(F_1,\ldots,F_r)$. Write
$$
 F_i(x)-F_i(y)=\sum_j M_{ij}(x,y)(x_j-y_j)
$$
by telescoping, with $M_{ij}$ of degree at most one. Use $y$ as
the local variable in $A$. For every other chosen point $q$,
$M(q,y)(q-y)=0$ in $A^r$ and some entry of $q-y$ is a unit.
The adjugate gives $\det M(q,y)=0$ in $A$.

On the other hand $\det M(p,y)\ne0$ in $A$. Here is the local
argument to account for multiplicity. The matrix expresses the
$F_i(y)$ in terms of $y_j-p_j$. The natural surjection
$A\to k(p)$ induces an injection
$\operatorname{Ext}^r_T(k(p),T)\to\operatorname{Ext}^r_T(A,T)$,
since the kernel has finite length and its lower Ext groups vanish
by a composition series and the parameter Koszul complex. The two
Koszul resolutions identify this map with $k(p)\to A$ sending $1$
to the determinant, up to sign, by taking the top exterior power.
Thus a $k$-linear functional on $A$ taking this determinant to $1$
applied to $\det M(x,y)$ yields the desired separator of degree at
most $r$. Homogenize and repeat for each point. The case $r=0$ is
immediate. $\square$

## 3. Small spans and the proof of Theorem 1 [proof-review]

**Lemma 4.** If a linear space $\Lambda\simeq\mathbb P^r$ meets
$X_b$ in a positive-dimensional component meeting $U_b$, then
$r\ge m+2$.

*Proof.* For a component of dimension $t\ge1$, cut by $t-1$ general
hyperplanes to get a curve meeting the open set inside a space of
dimension $r'=r-t+1$. Choose an integral curve component there whose
general point is outside all other components. This is possible by
proper intersection with the complement of the open set and with
the other components inside the chosen one. Project this curve by a
general pencil of hyperplanes in the new space. On its normalization
the pencil is basepoint free of degree $d$, its hyperplane degree.
A general fibre consists of $d$ distinct smooth image points, isolated
in the intersection of $X_b$ with the fibre hyperplane $\mathbb P^{r'-1}$.
Lemma 3 gives interpolation in degree $r'-1$. Apply (2) and (1)
to this curve to get $md\le (r'-2)d$. This proves the lemma
even for nonreduced linear sections. $\square$

Now let $C$ be as in §1 with a degree-$l$ pencil. Put $E=k(C)$ and
$F=k(\mathbb P^1)$ for this pencil. Divide the coordinate sections
by one nonzero coordinate, and let $V\subset E$ be the $F$-span of
the ratios. It contains $1$. Write $V^j$ for the span of products.
Then $V^m\ne E$, since equality would interpolate on the generic
fibre, contradicting (1) and (2).

Use the stabilizer field $H=\{x\in E:x V^m\subseteq V^m\}$.
This is a field by injectivity of nonzero multiplication on a
finite-dimensional space. Put $W=HV$ and $r=\dim_H W-1$. We have
$W^m=V^m\ne E$. Every $W^j$ for $1\le j\le m$ has stabilizer $H$,
since any stabilizer also stabilizes its product with $W^{m-j}$.
The linear Kneser inequality of Hou–Leung–Xiang, in
[Bachoc–Serra–Zémor, Theorem 2](https://arxiv.org/pdf/1510.01354#page=2),
applies to the separable extension $E/H$. Iterating it gives
$$
      [E:H]\ \ge\ 1+\dim_H W^m\ \ge\ mr+2.                  \tag{3}
$$

Over an algebraic closure of $H$ the $[E:H]$ embeddings give distinct
points of $U_b$ spanning a projective $r$-space. Indeed $E$ is
generated by the coordinate ratios over $k$ by birationality, and
the split evaluation matrix has rank $\dim_H W$. If $r\le m$,
Lemma 4 makes all these points isolated in the intersection of that
span with $X_b$. Lemma 3 interpolates on them in degree $r$, hence
also $m$, contradicting $W^m\ne E$. These two lemmas are geometric
and apply over the enlarged algebraically closed field. Thus
$r\ge m+1$ and $l\ge [E:H]\ge B(m)$ by (3). $\square$

This uses the intermediate field only for the fibre rank estimate.
It need not be rational. The genus comparison for the original pencil
was made over $\mathbb P^1$ **before** passing to $H$.

## 4. Consequences for actual inputs [proof-review]

* A nonconstant map of projective integral curves $T\to C$ gives
  $\operatorname{gon}(C)\le\operatorname{gon}(T)$ over $k$. On the
  normalizations, push forward the divisors in a pencil on $T$. They
  remain linearly equivalent by the function field norm, have the same
  degree over $k$, and cannot all agree since the map has finite fibres.
  Two distinct such divisors give the bound after removing common points.
  Thus Theorem 1 applies even when the parameter curve only **maps to**
  a curve of witnesses. Rational maps are enough.

* The bound holds for fixed $f$ over any coefficient field of
  characteristic zero by extending constants. If an integral source
  splits geometrically, use a component with nonconstant image. A
  finite map to the line on that component has degree at most the
  original degree. A positive definite binary quadratic has distinct
  roots, so no sign line can meet the desired region. This addresses
  the curve hypothesis of [Certificate §5](Wall-Offset-Certificate.md)
  for each individual input of degree $\ge28$, even with arbitrary
  constant preparation. It is a failure of that hypothesis, **not**
  a disproof of the field induction conclusion.

* Over a fixed number field, if $B(m)>2e$, each fixed integral curve
  meeting $U_b$ has only finitely many points of degree $\le e$ over
  the field. This follows from Frey's theorem as stated in
  [Doyle–Poonen, Lemma 5.1](https://math.mit.edu/~poonen/papers/dyn_gonality.pdf#page=9).
  Normalize, discard finitely many singular points and if needed
  enlarge the number field to define the geometric components, which
  does not increase point degrees. For $S_f$ and $D\ge48$, take
  $e=D-1$, since $m\ge10$ and $B(m)-2(4m+10)=m^2-7m-18>0$.
  Consequently the set of such points **off the lines** on this
  geometrically integral surface is finite or Zariski dense. An
  infinite set with proper closure would have infinitely many points
  on a single curve. This dichotomy supplies no uniform bound on the
  finite alternative and does not apply with an infinite ground field
  such as $P$.

## 5. Letting the generator move [proof-review]

First, a way to try for two squares at once is to arrange
$w^2=q(x)\bmod f$ for a strictly positive binary quartic $q$ with
simple roots. This is the route used in the
[earlier two-square argument, §§1 and 3](../imports/codex-2026-12/workspaces/2026-12-12_can/outputs/two-squares.md).
The general prescribed-extension question for points on elliptic
curves gives context for that construction
([Liu–Lorenzini](https://arxiv.org/abs/1711.03353)).
Here the proposed generalization would **vary** the quartic and
its square witness in the presented algebra while $x$ stays fixed.
It gives a map to $X_4$ meeting $U_4$. Thus for $D\ge96$ the quartic
cannot vary along a pencil of degree below $D$. This says nothing
against a single such quartic obtained by coefficient arithmetic.

More generally, fix the presented algebra $k_0[x]=k_0[X]/f$ over
a real number field $k_0$. Let $T$ be a geometrically integral
parameter curve over $k_0$ with a real arc. Over $k_0(T)$ take a
rational function $\phi=A/B$ of degree $a\ge1$ (coprime binary
forms of degree $a$) and pairwise nonproportional binary quadratics
$Q_1,\ldots,Q_J$, positive definite on the arc. Suppose $B(x)$ is
a unit and the following identities hold in the presented algebra
over $k_0(T)$
$$
        \rho_j^2=Q_j(\phi(x),1),\qquad j=1,\ldots,J.           \tag{4}
$$
One can also allow scalar multiples of the right sides by nonzero
functions on $T$, since projective witnesses suffice.

**Theorem 5.** Suppose $J\ge a$, $m=\lfloor D/(4a)\rfloor-2\ge1$
and $\operatorname{gon}(T)< B(m)$ geometrically. Then after a
possibly varying real projective change of slope, the rational map
and all the projective quadratics are constant. Consequently this
procedure cannot vary the normalized square data. In particular,
this holds for any pencil of degree $<D$ when $B(m)\ge D$.
The use of $J\ge a$ can be replaced by the existence of one
$Q_j(A,B)$ with simple roots at the generic point.

*Proof.* Set $R_j=Q_j(A,B)$, binary forms of degree $2a$ in the
**original** variable. At a general real parameter its two target
roots are conjugate and nonreal. A repeated root of $R_j$ requires
a critical value of $\phi$ at one target root and hence also at
the other. The $J$ pairs are disjoint, while the total ramification
of $\phi$ is $2a-2$. Thus at most $a-1$ indices can be generically
bad. This use of real positivity concerns the parameter curve and
the target quadratics, not the signature of $f$.

For every good index, the values of $B(x)\rho_j$ in split coordinates
give a projective point of $X_{2a}$ with form $R_j$ by (4). They
cannot all vanish since $D>2a$. By Theorem 1 and §4 this map is
constant, so $[R_j]$ is constant. For one such index write the
two factors as $A-\lambda B,A-\mu B$ over an algebraic closure
of the parameter field. Each divides the fixed form and hence is
constant projectively, since its zeros with multiplicities are
chosen from a fixed finite divisor. Their span $\langle A,B\rangle$
is constant. This span descends to the constant field by its
Plücker coordinate ratios, since $T$ is geometrically integral.
Choose a constant real basis $A_0,B_0$ and write
$(A,B)^t=M(A_0,B_0)^t$ with $M\in\mathrm{GL}_2(k_0(T))$.

The new target quadratics $\widehat Q_j=Q_j\circ M$ are positive
definite along a smaller arc. For each good index they are constant
projectively by injectivity of pullback along the nonconstant fixed
map $\phi_0=A_0/B_0$. For a bad index both roots must belong to
the finite constant set of critical values of $\phi_0$ along the
arc. Thus these pairs are constant as well. Projective witnesses
then vary in finite fibres and so are constant. $\square$

**Application to the known first square.** Write $u=x+r$,
$s=(u^2-1)/(2u)$. The map of degree two is ramified over the roots
of $s^2+1$ and
$$
            (u^2-1)^2+(2u)^2=(u^2+1)^2.
$$
This first pullback has double roots and is deliberately outside
$U_4$. Every different positive definite quadratic pulls back to
a simple quartic. For $D\ge96$ and a pencil of degree $<D$, even
if $r$ moves, a second identity forces $r$ to be constant. Indeed
the critical points in the original variable are $-r\pm i$,
unchanged by a projective change of the target. Thus a constant
pencil $\langle A,B\rangle$ fixes $r$, and the second quadratic
is then itself constant projectively. In particular interpolating
along the shifts that guarantee the first form cannot supply a
varying second one in this range.

For general $a$, the numerical test $B(\lfloor D/(4a)\rfloor-2)
\ge D$ allows growing substitution degree, for instance
$4a(\lceil\sqrt D\rceil+2)\le D$. The result also applies to
rational data in several free parameters followed by a finite
algebraic step of total degree $<D$ in this range. Restrict to a
general line in the parameter space on the finite étale locus.
If a projective pullback or the span varies, its differential is
nonzero somewhere there in characteristic zero. A line through the
image with a suitable tangent direction retains variation on some
component, of degree at most the original degree. Use the real arc
for the count of bad pairs before extending constants. Equivalently,
one can take a real line through a regular real parameter on an
open set of admissible data. This extension assumes a genuine
family on a real open set.

## 6. One witness over a generic input [proof-review]

The difference from §5 is that we now seek just **one** projective
witness from each input. Even an output that is isolated over the
input has to survive variation of the input itself.

**Theorem 6.** Let $z_1,\ldots,z_D$ be algebraically independent over
an algebraically closed field $k$ of characteristic zero and set
$F=k(z_1,\ldots,z_D)$. Use the representatives $(z_i,1)$ and assume
$b\ge1$. For $b=1$ exclude the form with its root at infinity.
Put
$$
                    m_*=\left\lfloor\frac{D-1}{2b}\right\rfloor-2\ge1 .
$$
If $E/F$ is finite and $[w]\in X_b(E)$ for the slots $z_i$ has
squarefree form $Q$, then
$$
                         [E:F]\ge B(m_*).
$$
If $[Q]$ is constant, $2^{D-1}$ divides $[E:F]$. The bound
also holds for the degree of a field of preparation over the
**unordered** generic coefficients if the witness is in the
presented algebra there. Base change to the ordered field can only
decrease the degree, and evaluation gives the split witness.

*Proof.* Suppose $[E:F]<B(m_*)$. Fix $i$ and enlarge the constants
to an algebraic closure $K$ of $k(z_j:j\ne i)$ in an algebraic
closure of $E$. The compositum $EK$ has degree at most $[E:F]$
over $K(z_i)$. Delete coordinate $i$ from the witness. The remaining
$D-1>b$ evaluations determine the same projective form and cannot
all vanish. They give a map from the curve of $EK/K$ to the
**constant** evaluation variety for the remaining slots, meeting its
squarefree open set. Theorem 1 and §4 force this map to be constant.
Hence the coefficient ratios of $Q$ are algebraic over
$k(z_j:j\ne i)$.

Repeat for every $i$. The extended derivations $\partial/\partial z_i$
on $E$ all annihilate the ratios. The $dz_i$ form a basis of
$\Omega_{E/k}$ by separability, so the ratios are algebraic over $k$,
hence in $k$. This proves constancy without requiring the extensions
from the separate deletions to be linearly disjoint.

Write $q(Z)=Q(Z,1)$ with constant coefficients after normalization.
It has at least one finite simple root $\lambda$ by the exclusion
in the statement. For $i<D$ the right sides of
$$
                    (w_i/w_D)^2=q(z_i)/q(z_D)
$$
have independent square classes in $F$. Indeed the valuation along
$z_j=\lambda$, $j<D$, is $\delta_{ij}$. The resulting multiquadratic
extension has degree $2^{D-1}$, a contradiction since
$m_*\le(D-1)/2-2$ and $B(m_*)<2^{D-1}$. $\square$

**Scope for linear forms.** For $b=1$ the excluded form gives
the trivial witness $[1:\cdots:1]$ and its sign translates. For
$b\ge2$ no exception is needed.

**Corollary 6.1.** Over a generic degree-$D$ input, for $D\ge29$ a
single nondegenerate quadratic witness at the original generator
requires total degree at least $D$. For $D\ge97$ the same holds
for a simple quartic and thus for a second distinct positive form
at $s=((x+r)^2-1)/(2(x+r))$, even if the shift $r$ is chosen
algebraically along with the data. The normalized pullback of
$(s-p)^2+q^2$ in $u=x+r$ has discriminant
$$
 \operatorname{disc}_u\big((u^2-1-2pu)^2+4q^2u^2\big)
       =4096q^4\big(p^2+(q-1)^2\big)\big(p^2+(q+1)^2\big).
$$
For $p,q$ real with $q>0$ this vanishes precisely for the known
first quadratic. Applying Theorem 6 takes $b=2,4$ respectively
and uses $B(m_*)>D-1$ from §1. More generally $J\ge a$ in (4)
gives the lower bound $B(m_*)$ with $b=2a$ and $m_*\ge1$ whenever
the input and recipe are defined over a real field with an ordering
making the quadratics positive definite. Count critical values over
its real closure as in §5, then extend constants for Theorem 6.
One simple pullback suffices. These arguments allow the generator
and forms to depend on **all** the coefficients.

**What this excludes over the rationals.** Fix a finite list of
algebraic recipes with constants fixed in advance, rational
operations and root choices with product of degree bounds $<D$.
In the respective ranges of Corollary 6.1 these recipes cannot
produce the stated witnesses on a Zariski dense set of rational
inputs. Otherwise one branch, encoding denominators and the
nonvanishing discriminant as open conditions, has a component
dominating coefficient space. Its generic output lives in an
extension of degree at most the product by successively adjoining
the selected roots. Only steps with a nonzero defining polynomial
are counted as root choices. A dominant component contradicts
Theorem 6. Algebraic identities here are in the presented algebra,
so witness verification amounts to polynomial equalities after
division by the monic input. Positivity only enters to select a
simple pullback on the successful real inputs. A finite choice
of which pullback works does not affect the argument.

There are Zariski dense rational inputs with all roots real and
group $S_D$. For instance prescribe squarefree factorization types
$(D),(D-1,1),(2,1^{D-2})$ at three sufficiently large primes by
the Chinese remainder theorem, then use weak approximation in any
open real box of distinct real roots. Frobenius gives a transitive
group with a point stabilizer transitive on the remaining letters
and a transposition, hence $S_D$. Thus every fixed list above misses
inputs in the actual target class. This does not exclude a different
recipe on each input.

### 6.2. The exact generic cost of a finite linear shift [proof-review]

**Theorem 6.2.** For $D\ge4$ over the ordered field
$F=k(z_1,\ldots,z_D)$ above, the smallest degree of a finite extension
containing a tuple
$$
                 w_i^2=a(z_i-t),\qquad a\ne0,\quad t\ne\infty
$$
is exactly $2^{D-4}$. This is the cost of the **joint witness**,
not of the number $t$ alone. In particular, over the unordered
coefficient field, a certificate of the form in
[Ampleness §0](Wall-Offset-Ampleness.md), with the scalar and
polynomial witness over the shift field, requires shift degree
at least $2^{D-4}$ for the generic input.

*Lower bound.* With $N\ge3$ fixed slots, $X_1$ is the smooth
connected curve described in [Ampleness §3](Wall-Offset-Ampleness.md).
The map to the line of forms has degree $2^{N-1}$ with sign group
$\{\pm1\}^N/\{\pm1\}$. Indeed the $N-1$ ratios of distinct linear
factors to the last are independent modulo squares by their simple
zeros, and at each branch value exactly one sign ramifies. Each
individual sign flip fixes the $2^{N-2}$ points over its slot.
For any degree-$l$ map $p$ to the projective line, if $p\ne p\circ
\sigma$ for such a flip, their coincidence divisor has degree $2l$
by pulling back the diagonal. It contains all the fixed points,
so $l\ge2^{N-3}$. If all flips preserve $p$, the map factors through
the full quotient and $l\ge 2^{N-1}$. Forgetting all but three
coordinates maps to a smooth conic with degree $2^{N-3}$, so the
first bound is exact geometrically.

Apply the deletion proof of Theorem 6 with $N=D-1$. If the
extension degree were below $2^{D-4}$, deleting each slot would
force $t$ to be constant. The valuation argument would then require
degree at least $2^{D-1}$. This also proves the unordered lower
bound by extension of constants and evaluation at the ordered roots.

*Attainment over ordered slots.* Use the first four coordinates.
The curve $X_1$ there is a complete intersection of two quadrics
in $\mathbb P^3$ of degree four. Intersect with
$w_1+w_2+w_3+w_4=0$. Of the eight projective sign choices over
infinity exactly three lie in this plane, those with two signs of
each kind up to simultaneous reversal. All three intersections are
simple. In the local chart $w_i^2=1-u z_i$ the derivative of the
sum at $u=0$ is $-\sum_i\epsilon_i z_i/2\ne0$ by algebraic
independence. Thus the remaining degree-one point is rational and
has finite shift. Normalize any nonzero coordinate to one to obtain
$a$ and the four witnesses. For each remaining coordinate adjoin
one square root. This costs at most $2^{D-4}$, attaining the lower
bound. $\square$

The upper bound uses the four ordered slots and then evaluates at
the remaining slots. It provides no construction from unknown roots.
The lower bound holds even with the ordering available. In
particular for every $D\ge9$ it exceeds the sufficient numerical
threshold $3D-7$ of Ampleness, but it does **not** exclude solvable
extensions of that larger degree or bound arithmetic specializations.

## 7. Exact checks and limits

[WALL_offset_gonality.py](scripts/WALL_offset_gonality.py) [exact]
passed with Python 3.12 and SymPy 1.12. Run with assertions enabled.

* In degrees $1$ through $4$ the Sylvester matrix tested simultaneous
  zeros of orders $2,4,\ldots,2c$ and determinant order $c^2$. It
  checked the frame change and detected the zero resultant for a
  fixed root and for a repeated factor.
* Lemma 3 was tested on two nonreduced isolated points coexisting
  with lines. Ordinary evaluation of the determinant at either
  point gave zero. Extracting the nilpotent coefficient in the
  local ring gave both separators.
* A monomial subspace of $\mathbb Q[t]/(t^{12}-2)$ showed why the
  rank argument must account for an intermediate stabilizer. The
  quartic discriminant, the critical pair, the deletion of one
  coordinate and the degree comparisons were checked separately.
* For §6.2 the product of the eight signed sums in the four-slot
  hyperplane test was reduced symbolically. It is linear in the
  finite shift with a nonzero leading coefficient.

These controls do not verify the geometric proofs.

The open arithmetic task is to produce a **single** simultaneous
tuple from the given coefficients. Choices specific to the number
field, changes outside the substitution bound and towers whose
total degree is large all remain possible. Even an infinite set
of $P$-points need not be parametrized by a low-degree pencil. No new number field
is acquired. There is no negative conclusion about real closedness
of $P$, $M_8$ or $M$.
