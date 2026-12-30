# Inverting a Wave diagonal through affine offsets

2026-12-28 UTC · Codex (GPT-6) · Full $P$ in [Defs](../../Pptc/Defs.lean).

**Result [proof-review, exact, exact mod p].** The inverse works at
every finite depth. In degrees 12 and 11 it gives two eight-dimensional
families with **settings recoverable from coefficients**, including
totally real $S_{12}$ and $S_{11}$ examples. In degree 11 even the
discarded slot is recovered. On an open set in each family the
center, gap, squared distance and squared slope parameters are
rational functions of the coefficients. Neither critical-square polynomial at
23 or 24 belongs to the single-offset family in its given coordinate.
The all-degree problem remains open. The companion [length
test](OFFSET-LENGTH-CANCELLATION.md) concerns a different use of
these towers.

## 0. Test written before computing

**Proposed uniform claim.** For any finite list of invertible affine
changes and signed offsets on a single Wave diagonal with vertically
translated guides, pull the drawing back to its initial frame. Every
isolated interior solution of a vertical cut should give the original
parameter in $P$, using only the settings of the drawing. This
includes terminal cusps. The displacement depends on the tangent
alone. Even if the original ordinate contains an integral, the
abscissa of the displacement should be algebraic in the parameter.
Try to invert the last displacement by a circle, then reconstruct
every displacement from the recovered tangent. A compensating
circle should make all intermediate velocities regular.

If successful this would give a tower operation for prescribed
factors. Check whether the extra radical actually lets one avoid
preparing the usual square witnesses. Failure at normalization,
isolation, or recovery invalidates the proposed inverse at that
step. Test the one-layer norm, exceptional cancellations and a
full readout with a one-hour computation limit. If the construction
still needs unavailable settings, look for an independent operation
that supplies its settings by small steps.

**Coefficient test (beyond octics).** Allow a shear and a scaling
before a single offset. Given just the monic norm of degree twelve,
take the polynomial part of its square root at infinity. In the
unknown centered variable $u$, with $r=u-h$, this should be
$(r^2-D)(u^4+A u^2+B)+C r^2+E$. Its odd coefficients should
determine $h,A,B+C$, and the even ones then constrain the center by
a quintic or lower. Try to recover all remaining data, including
the correct signs and guide interval, even for exceptional inputs.
For degree eleven leave the spare root free and test whether
elimination recovers it from coefficients. Require actual real
crossings with independent data and use the two critical inputs
only as tests of this recovery method. Failure to recover the
settings, or a norm with no accessible real branch, would leave a
formal elimination without acquisition.

## 1. Making both sheets [proof-review]

Use one Segoe UI Symbol lower-right triangle with stored size 120
tenths, zero spacing and rise, no equalization, positive spinner
counts (one each suffices) and default stored Wave handles. See
[TextBox](../../Pptc/Defs/TextBox.lean), in particular coupling
of the two guides in `waveMap`. The diagonal goes from $(165,0)$
to $(1599,1434)$ in font coordinates. The vertical sign in
`RowGlyph.toSet` and normalization of the *ink* box send it to
$(v=1-u)$, with other edges $v=1$ and $u=1$.

Specify $w>0,d_0>0$ in $P$ and the preset sign $e=\pm1$. Set
the sideways handle to zero. In coordinates translated horizontally
so the center is $z$, put $U=x-z$, $T=2U/w$. The top cubic and
its derivative are
\[
 g=d_0-\tfrac52 e d_0(T^3-T),\qquad
 q=\alpha+\beta U^2,\qquad
 \alpha=5e d_0/w,\quad\beta=-12\alpha/w^2 .
\]
Indeed the interior controls have vertical shifts $\mp10 e d_0/3$.
Conversely **any** $\alpha\beta<0$ gives $w=\sqrt{-12\alpha/\beta}$
and $d_0=|\alpha|w/5$. The open drawing interval is
$U^2<-3\alpha/\beta$. Measure the known cubic from the left end to
the right by `arc_length`, obtaining $L_g$. Write $J(x)$ for the
length up to $x$. Both guides have strictly positive identical
speed, so the infimum in `arcTrace` amounts to $u=J(x)/L_g$.

For $\ell>0$ set the actual height $H_b=2d_0+\ell L_g$ and first
handle $a=d_0/H_b$. These are in $P$ and give $a\le1/5$ exactly
when $\ell L_g\ge3d_0$. The top guide is unchanged and the lower
one has vertical shift $\ell L_g$. Subtract that shift after
warping. The diagonal becomes
\[
             C(x)=(x,g(x)-\ell J(x)),\qquad
             m=q-\ell\sqrt{1+q^2}.
\]
For the **plus** sheet switch $e$ and reflect vertically, undoing
the constant translation. Both operations preserve the length
test. The lower edge differs vertically by $\ell J(x)>0$ before
reflection at any interior point. The right edge has the rightmost
abscissa. On a short interval with rational endpoints a rational
rectangle therefore keeps just the full diagonal subarc. One
can do this by continuity without specifying an unknown endpoint.
The case $\ell=0$ uses the cubic directly.

## 2. Arbitrary finite affine offsets [proof-review]

**Theorem 1.** Choose either sheet above and a finite list
$c_j,b_j,d_j\in P$, $b_j>0$. For $p\in P$ every real interior
solution of
\[
 x-p=\sum_j d_j\,\frac{m-c_j}{\sqrt{Q_j(m)}},
 \qquad Q_j(s)=(s-c_j)^2+b_j                                      \tag{1}
\]
is in $P$. The construction recovers all intermediate coordinates.
An algebraic output is in $P_{\rm Alg}$ even if the box settings
used a transcendental length. There is no assertion about $M$ or
$M_8$.

Put
\[
 H_j(s)=\frac{(s-c_j,\ c_j(s-c_j)-b_j)}{\sqrt{Q_j(s)}},\qquad
 H'_j(s)=\frac{b_j(1,s)}{Q_j(s)^{3/2}} .
\]
Apply the inverse of the matrix with rows $(1,0),(c_j,\sqrt{b_j})$,
make a signed offset and undo the matrix. This adds $-d_jH_j(m)$
for the appropriate sign since the transformed normal is parallel
to the transpose applied to $(m,-1)$. Every partial velocity remains
parallel to $(1,m)$. Conversely for any invertible affine frames
pulled back to the initial drawing the displacement has the form
$d B(m,-1)^t/\sqrt{(m,-1)B(m,-1)^t}$ with $B$ positive definite.
Normalize its first diagonal entry to one by absorbing a positive
factor into $d$. This gives exactly the list above, locally with
signed coefficients. The cut must be vertical **in the original
frame**. No operation for drawing a sum of graphs is assumed.

Every left-minus-right side of (1) is analytic on the whole real
axis after extending the formula, and is unbounded there since
each summand is bounded. It cannot vanish identically on any
interval. To handle folds use the circular guard of [Offset
Ampleness §1](../algebraic/Wall-Offset-Ampleness.md). Put
$N(s)=(s,-1)/\sqrt{1+s^2}$. If $m'\ne0$ at the desired parameter,
add $R N(m)$ first, with $R$ an integer of sufficiently large
magnitude and $R m'>0$ there. Every guarded partial first
coordinate then has positive derivative there. If $m'=0$, they
all have derivative one, so take $R=1$. A common short cropped
interval suffices. Each input to an offset is the **whole**
regular injective arc, including endpoints, with continuously
differentiable tracing. Undo the guard last, allowing a singular
output $Z=C-\sum d_jH_j(m)$. Thus this also realizes a prescribed
sum if a naive ordering would stop at an intermediate cusp.

Intersect with $X=p$ to get the point $D_*=Z(x)$, using its
**ordinate**. The circle of radius $|R|$ centered there contains
$W(x)$ on the preceding stroke $W=Z+RN(m)$. If the distance were
constant locally then differentiation and regularity of $W$ would
give $W-D_*=\pm R N(m)$, with the plus sign forced locally. This
would make $Z$ constant, contradicting isolation. Analyticity
therefore isolates this second crossing, even at the radius of
curvature. Shrink the original interval for both crossings. The
negative ratio of the two displacement coordinates gives $m$.
Now compute each $H_j(m)$ by field operations and positive square
roots, and add the displacements back. This recovers $C(x)$ and
all the partial strokes, with no need to isolate feet separately
on intermediate curves. For one unguarded nonzero offset the same
circle proof applies directly in its own frame. Zero distance
requires no inversion.

All choices are finite. For algebraic settings of (1) rational
isolation and signs can be checked by real algebraic arithmetic
on the equations with positive radicals. Vertical crop margins
involving integrals can be certified by refining bounds because
the separations are strict. For arbitrary $P$ the assertion uses
existence of rational windows. No algorithm for equality of
arbitrary constructed reals is presumed. The relevant rules are
[Defs](../../Pptc/Defs.lean) and [affine maps](../../Pptc/Geometry/Transforms.lean).

### 2.1. What is left to prepare in a prescribed field

Let $A=F[X]/f$, $F\subset P$, $f$ irreducible, $x=X\bmod f$,
and choose a real embedding. One can also start with a separating
change of generator and invert it by linear algebra. Supply a
legal $q,\ell$ and form $E=F(x,w)$, $w^2=1+q(x)^2$, taking the
field or the specified split factor. Use $s=q(x)\pm\ell w$.
The following tests involve only presented finite algebras.

* Seek $c_j,b_j$ and $\rho_j\in E$ with
  $\rho_j^2=(s-c_j)^2+b_j$. Seek the relation
  $x=p+\sum d_j(s-c_j)/\rho_j$ by linear algebra over $F$.
  A sign at the selected embedding is absorbed into $d_j$.
  In the quadratic case write $\rho_j=u_j+v_j w$, $u_j,v_j\in A$.
  Then the two coefficient identities are
  \[
   u_j^2+(1+q^2)v_j^2=(q-c_j)^2+\ell^2(1+q^2)+b_j,\quad
   u_jv_j=\pm\ell(q-c_j).
  \]
* This test captures the part involving $x-p$ in **any** (1).
  In the compositum of all the square roots over $E$, average
  the equation over its sign automorphisms. Precisely the terms
  with $Q_j(s)$ square in $E$ survive. Thus they suffice by
  themselves, and if none survive then $x=p$. This is the
  square-class argument of [Cusp engines §2](../algebraic/Wall-Cusp-Engines.md)
  with one explicit preliminary quadratic. It also works when
  $m$ is stationary.

The averaging statement is over $E$. For a repeated factor the
slope may really leave $F(x)$. For instance take $F=\mathbb Q$,
$q=1-X^2$, $\ell=1$, $x=0$, $c=1,b=6,d=1,p=1/2$. On the minus
sheet $s=1-\sqrt2$ the displacement is $-1/2$. Reversing both
sheet and sign also works. Preparing enough forms and the relation
from arbitrary coefficients remains open. Sections 3 and 4 bypass
that search on identifiable families.

### 2.2. Test for descent from the preliminary quadratic

Try to recover the signs from an input **factor** by differentiating
the product of all cuts in the independent weights, as for
[algebraic graph offsets §1.1](../beyond-octics/Sextic-offset-inverse.md).
If the first radical is still necessary at a simple factor, the
formula for $m$ must fail. Require exact reconstitution of the
relation and squares at depth two, and a repeated-root control
where the quotient formula must be rejected. One hour maximum
for checking this step of the arbitrary-depth argument.

**Simple-factor descent [proof-review].** Put $L=\ell^2>0$ and
$s_\pm=q\pm\sqrt{L(1+q^2)}$. For $k\ge1$ take the polynomial
\[
 {\cal N}=\prod_{s=s_\pm}\left[
 \left(\prod_j Q_j(s)\right)^{2^{k-1}}
 \prod_{\epsilon\in\{\pm1\}^k}
 \left(X-p-\sum_j \epsilon_j d_j\frac{s-c_j}{\sqrt{Q_j(s)}}\right)
 \right].
\]
Taking all signs makes the exponents even and the clearing factors
suffice. Pairing the sheets removes the preliminary radical. For
$L\ne1$ the degree is $(2k+1)2^{k+1}$, since both slopes grow
quadratically at infinity and each displacement is bounded there.
The leading coefficient is $((1-L)\beta^2)^{k2^k}$. All the
settings except the square root of $L$ may be taken in $F$ with
$L\in F$. Every real zero inside the guide can be read by (1)
using the finite list of signs.

Let the given irreducible $f$ of degree $>2$ with a real root
occur **once** in $\mathcal N$. Then the preliminary radical
and every signed square witness descend to $A=F[X]/f$ without
any extension. Differentiate with respect to independent settings
before reducing and form
\[
 e_j=\frac{\partial_{d_j}{\cal N}}{\partial_p{\cal N}},
 \quad T_j=\frac{b_j e_j^2}{1-e_j^2},\qquad
 y=\frac{T_j-(q-c_j)^2-L(1+q^2)}{2(q-c_j)}.
\]
Indeed at a real root the clearing factors are positive and
exactly one analytic signed factor vanishes. Its $p$-derivative
is $-1$. Hence $e_j$ is its signed displacement per unit weight
and $T_j=(s-c_j)^2$. No $e_j$ is zero since changing that sign
would give a second vanishing factor. Also $e_j^2<1$ and
$q-c_j\ne0$ by the degree assumption. Thus $y=s-q$ independently
of $j$. In $A$ we obtain
\[
 y^2=L(1+q^2),\qquad \rho_j=(q+y-c_j)/e_j,\qquad
 \rho_j^2=Q_j(q+y),\qquad x-p=\sum d_j e_j .
\]
In particular a choice of $q$ for which $L(1+q^2)$ is nonsquare
in $A$ **cannot** acquire this factor with multiplicity one at
any depth. This restriction is exact for that preliminary
radical. It does not force (or exclude) a further list of forms.

[Replay](scripts/wave_acquisition.py) [exact]. In the guide of
§4.1 take $p=21/10$ and the two triples $(c_j,b_j,d_j)$ equal
to $(19/20,1/200,3/2)$ and $(-1/4,1/3,1/10)$. The squarefree
norm has all powers $0$ through $40$. The code verifies all four
identities in the **whole** quotient, including invertibility of
the denominators. For $\mathcal N^2$ its parameter derivative
fails the invertibility test. Each sign equation changes sign
across the guide because $1/10+3/2+1/10<\sqrt3$.

## 3. The hidden degree-twelve drawing [proof-review]

**Theorem 2.** Given a monic degree-twelve input over $F\subseteq P$
which has a real presentation (2) below, all the settings can be
recovered up to a finite list by one sextic and square roots when
$h\ne0$. The presentation itself need only exist over the reals.
For a legal presentation every real root inside the guide is
constructible. If $h=0$ the polynomial is already a sextic in the
centered square. A convenient sufficient condition for every root
to be inside is $|h|+\sqrt D<\sqrt{-3\alpha/\beta}$.

Take one term of (1), $p=z+h$, $r=X-p=U-h$, $D=d^2>0$, $b>0$,
$L=\ell^2$, $M=(q-c)^2$, $V=L(1+q^2)$. Squaring the displacement
gives $(D-r^2)(m-c)^2=b r^2$. Multiplying the two sheet equations
gives
\[
       [(D-r^2)(M+V)-b r^2]^2-4(D-r^2)^2 M V .
\]
At $c=0,b=1$ this is the unsheared cut. For any real zero at
least one real sheet satisfies the squared displacement since
both radicals are real. Necessarily $r^2<D$. Choose the sign of
$d$ to satisfy (1), allowing either sign when both sides vanish.
Thus both sheet choices and both normal signs together remove
every real squaring artifact. For a **fixed** sheet and sign keep
the original equality. Guide endpoints are already known numbers.
The case $L=0$ gives a square of a sextic. At $L=1$ the degree
is eight since $M-V$ has degree at most two and the degree-eight
contribution from $2b r^2(r^2-D)(M+V)$ is positive.

For $L>0$, $L\ne1$, write $H=(1-L)\beta^2$ and divide by $H^2$.
The monic norm becomes
\[
 \begin{aligned}
 N(X)&=(r^2-D)^2 F_4^2+2 r^2(r^2-D)G+k r^4, \tag{2}\\
 F_4&=(M-V)/H=U^4+A U^2+B,\\
 G&=b(M+V)/H^2=C U^4+G_2 U^2+G_0,\qquad k=b^2/H^2 .
 \end{aligned}
\]
These are eight scalar settings $z,h,\alpha,\beta,L,c,b,D$.
The endpoint used in the drawing is exactly (1), hence (2)
does not require a degree-twelve graph.

**Recovery.** Expand $\sqrt{N(U+z)}=\sum_{j\le6} S_j U^j$ formally
at infinity, $S_6=1$. Successively compare coefficients of the
square down to $S_{-1}$, dividing by two. Since
$G/F_4=C+E U^{-2}+O(U^{-4})$, $E=G_2-AC$, binomial expansion gives
\[
 \sqrt N=(r^2-D)F_4+C r^2+E-2h E/U+O(U^{-2}).
\]
Indeed replacing the square root by $(r^2-D)F_4+r^2 G/F_4$
leaves an error of order $U^{-2}$. Write $a=S_5=-2h$.
Then $S_3=aA$, $S_1=a(B+C)$, $S_4=A+h^2-D$,
$S_2=(h^2-D)A+B+C$. Consequently
\[
       P(z)=S_2 a^2-S_4 S_3 a+S_3^2-S_1a=0.                   \tag{3}
\]
The predicted quintic bound in §0 was low by one. The leading
terms $S_j=\binom6j z^{6-j}+\cdots$ for $0\le j\le5$ give
$[z^6]P=-896$. Thus a sextic always suffices by
[AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean) [Lean].

For each real candidate with $a\ne0$ obtain $h,A,D$ as above.
Use $S_{-1}=a E$ and $S_0=h^2(B+C)-DB+E$ to get $B$. Reduce
$N$ modulo $r^2-D$ to get the constant $kD^2$. Now solve for
$G$ by exact polynomial division in (2). For each sign
$\sigma=\pm1$ try
\[
       J_1=G/\sqrt k+\sigma F_4,\qquad J_2=G/\sqrt k-\sigma F_4 .
\]
At the correct sign these are $2M/|H|,2V/|H|$. Write
$[j]J$ for $[U^j]J$. Set
\[
 R=\frac{[2]J_2}{2[4]J_2},\quad
 \beta=\pm\left(\frac{[0]J_2}{[4]J_2}-R^2\right)^{-1/2},\quad
 \alpha=R\beta,\quad
 c=\alpha-\frac{\beta[2]J_1}{2[4]J_1},\quad
 L=\frac{[4]J_2}{[4]J_1},\quad b=\sqrt{k}\,|H|.
\]
Discard undefined operations, require the exact identity, signs
and §1 conditions, and draw both sheets. This recovers every
noncentered presentation. In the centered case $a=0$ determines
$z$ directly and testing evenness suffices.

## 4. A spare that is not supplied [proof-review, exact]

Given monic $f$ of degree eleven set
$N=(X-\tau)f$. The leading jet forces
$\tau=12z+4h+[X^{10}]f$. Compute (3) now in $z,h$ after this
substitution. Its $z^6$ coefficient is **48400**, since the
highest $z$-part of the square root comes from
$(U+z)^{11/2}(U-11z)^{1/2}$ with $S_5=-2h$ of $z$-degree zero.
In particular the $z^3$ coefficient of $S_3$ is $-220$.

For $h\ne0$ use the formulas in §3 to form $W=a D F_4(h)$,
$V_1=aD F_4'(h)$, evaluating in $U$. These are polynomials in
$z,h$. For instance $aDB=h^2 S_1+S_{-1}-aS_0$ and any remaining
division by $a=-2h$ in $aDAh^j$, $j=1,2$, cancels. At $X=z+h$
the other terms of (2) vanish to order at least two. Thus
\[
 A_0=a^2 N(z+h)-W^2,\quad A_1=a^2 N'(z+h)-2WV_1               \tag{4}
\]
must vanish. Compute
\[
 B_*(h)=\gcd(\operatorname{Res}_z(P,A_0),\operatorname{Res}_z(P,A_1)).
\]
For $B_*\ne0$ discard powers of $h$. If its squarefree part has
degree at most ten, recover every real candidate by AllDecics,
then $z$ from (3), $\tau$ from the leading term and the remaining
settings by §3. Otherwise this particular recovery test is
inconclusive. In the centered case solve $S_3(z,0)=0$ and check
evenness. Any valid spare is harmless since the original $f$
filters the readings.

**Further recovery test.** In degree twelve substitute $h=-S_5/2$
in (4) as well. A linear gcd with (3) would give the center
rationally on an open set. Also test whether the discriminant
of $G+t F_4$ in $U^2$, modulo $t^2=k$, selects the signed
square root rationally. Failure of either test leaves the
sextic and square-root construction above in force.

**Generic scope.** This recovers the spare and center rationally
on a nonempty open of the degree-eleven family. In fact the two
resultants have degrees at most 84 and 78 by total degrees
$6,14,13$ and the resultant weight bound (each monomial in a
resultant of degrees $u,v$ has combined coefficient index $uv$).
The replay below attains both bounds with monic gcd $h-1/10$.
At that gap $\gcd_z(P,A_0,A_1)=z-2$. These degree-one gcd tests
persist on an open of the presentation family by the rank tests
for polynomial remainders modulo the monic-normalized $P$ and
for the Sylvester matrix. There is always a common solution on
this family. To see the dimension, freely choose
$z,h,\alpha,\beta,c,D,\tau,v$ and force the spare by setting
\[
 L=\frac{v^2}{1+q(\tau)^2},\qquad
 b=\left(\frac{D}{(\tau-z-h)^2}-1\right)(q(\tau)-c+v)^2.
\]
This is a rational eight-parameter family away from the displayed
denominators. Recovery is generically finite, including the
choice of $v$. It follows that the image has dimension eight.
For degree twelve finiteness follows directly from §3 on $h\ne0$,
again giving dimension eight. The strict inequalities in the
examples give real open pieces in both parameter spaces.

**Rational recovery in both degrees.** For the degree-twelve
example the additional $\gcd_z(P,A_0,A_1)$ with $h=-S_5/2$ is
$z-2$. The same open rank condition gives rational recovery
of the center on this family as well. In either degree, once
$z,h$ are known, take the discriminant of $G+tF_4$ as a
quadratic in $U^2$, reducing the result modulo $t^2-k$.
At $t=b/H$ the discriminant vanishes because this polynomial
is proportional to $M$. At $t=-b/H$ it is nonzero because
$V=L(1+q^2)$ has two distinct roots in $U^2$. The remainder
therefore has degree exactly one. Use its root and take $J_1,J_2$
proportional by the same factor to $G+tF_4,G-tF_4$. Section 3
gives $\alpha/\beta,c/\beta,\beta^2,L,b,D$ by rational
operations alone. Sign reversal of $\alpha,\beta,c$ together
preserves the norm. The actual drawing still uses square roots
and a measurement of the guide to set the height.

### 4.1. End-to-end checks

[wave_acquisition.py](scripts/wave_acquisition.py) [exact, exact mod p]
uses $z=2,h=1/10,\alpha=10,\beta=-10,L=81/100,c=19/20,D=9/4$.
Take $b=1/200$ in degree twelve and $b=1/225$ in degree eleven,
discarding the slot $3$ in the latter case. It reconstructs
the list from the polynomials. The common rational separators
in the script give twelve strict sign changes for each norm.
All degrees $0,\ldots,12$ occur, and $0,\ldots,11$ after division
in the second example. Here $|h|+\sqrt D=8/5<\sqrt3$. Also
$L_g\ge\int |q|\,dx=4|\alpha|w/(3\sqrt3)$ and
$16 L/27>9/25$, so **both handles are legal**. The initial
choice $\ell=1/2$ with the same guide failed the stop test,
since $L_g\le w+\int|q|\,dx$.

| input | irreducible reductions | long cycle | transposition after powering |
|---|---|---|---|
| 12 | 79, 127 | 97 gives $1,11$ | 67 gives $2,3,7$ |
| 11 | 71, 211 | 83 gives $1,10$ | 29 gives $2,9$ |

All reductions here are squarefree. The groups are transitive,
then doubly transitive by the long cycle, hence symmetric by the
transposition. In both cases the unpadded centered cubic matrix
of [Odd traces §1](../beyond-octics/Odd-traces-11-12.md) has rank
105 modulo 1000003, excluding that preparation even over the
complex numbers. This comparison does not address padded cubics
or unrestricted changes of generator.

**Critical squares [exact].** Apply (3)–(4) over $\mathbb Q$ to
the monic polynomials obtained from $P'_{23}(c)$ and $P'_{24}(c)/c$
in $X=c^2$. In both cases the resultant gcd is one. Also
$\gcd_z(S_3(z,0),S_1(z,0))=1$. Thus even allowing a free spare
there is no such single-offset norm in this coordinate, including
affine changes absorbed in the center and scale. The obstruction
does not apply after a general rational change, to multiple
offsets or to other acquisition methods. No advance on the
unconditional degree bound of ten is claimed.

## Replay

From the repository root run the following with Python 3.12,
SymPy 1.12 and python-flint 0.9.0, with assertions enabled.
The scripts check the proofs on their supplied inputs. The
assertions about gcd degrees in the first script are specific
to these tests.

~~~text
python -B notes/generalization/scripts/wave_acquisition.py
python -B notes/generalization/scripts/offset_length_cancellation.py
~~~
