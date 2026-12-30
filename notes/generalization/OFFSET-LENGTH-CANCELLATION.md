# Can offsets cancel a length integral before inversion?

2026-12-28 UTC · Codex (GPT-6) · Full $P$

**Result [proof-review].** For every base in the table, a finite
sequence of invertible affine maps and signed offsets can have
an algebraic arc-length primitive on a regular branch only if
all net offset terms cancel. For ellipses absorb the initial
ellipse as a term, in which case cancellation leaves a point.
The criterion allows arbitrary **real** settings. It is a
statement about the differential as a function, independent of
whether a given endpoint value is algebraic.

| Base on a nonconstant arc | Possibilities after removing the offsets |
|---|---|
| Nonlinear polynomial graph of degree at most six | Exactly two normalized slopes, in §2 |
| Nonlinear rational power | The Legendre test of [Power inversion §1](POWER-INVERSION.md) |
| Nonlinear cubic Bézier, including lower degrees | Polynomial speed or a centered semicubical cusp in the final metric, §3 |
| Sine or exponential graph, ellipse | None |
| Elliptic glyph arc on a straight-guide piece with a genuine mixed term | None, except line images |
| Single vertical-translation Wave diagonal with nonflat guide | None |
| Diagonal on vertically translated nondegenerate ellipse guides | Only the circular cycloid at its matching metric, §5 |

The claims use the [drawing rules](../../Pptc/Defs.lean) locally.
Line segments are trivial and omitted. The table concerns algebraic
functions of the original graph variable, Bézier parameter or guide
abscissa. For the exponential and sine the algebraic differential is
taken in the slope variable. Offsets of the same shape are combined
with their local signs. A final affine metric may be chosen freely.
This result neither classifies special inverse *values* nor excludes
mixing different strokes, using periods, or feeding other inverse
values to the settings.

## Test written before computation

Try to construct an algebraic inverse of unbounded complexity by
making the signed arc length of an arbitrary finite affine offset
sequence an algebraic function. The setting to solve for is a
linear combination of the ellipse differentials in [Sextic
interactions §5](../beyond-octics/Sextic-interactions.md). A
successful cancellation would allow a prescribed length followed
by a box reading with no unknown endpoint correction. Otherwise
seek an unconditional obstruction for whole sequences, allowing
every final positive definite metric, on polynomial graphs, rational
powers, Wave diagonals and cubic Béziers.

Try projecting onto individual square-root characters over the
tangent slope. The potential exception is a base that already
contains the offset radical. In particular test an affine image
of the cubic with velocity $(t^2-1,2t)$ and its rational parallel.
The offset changes its speed by the factor $1+k/(1+t^2)^2$.
A primitive might be an odd rational multiple of the speed radical,
with simple poles at $\pm i$. If this works, check the actual degree
of the inverse. If it fails, test all the poles to decide the whole
cubic class. One hour of computation for symbolic proof checks.
This tests exact differentials, allowing finite algebraic covers.
It does not test individual special values of nonexact integrals.

**Further test.** Use the same diagonal on translated half-ellipse
guides. The base already has an elliptic radical. Try the matched
ellipse offset and test all exceptional branch coincidences. A
surviving cancellation would give another inverse family. Otherwise
seek a sharp result including the ordinary cycloid. On polynomial
graphs check for repeated factors in the speed before assigning
genus. A drop to a conic might invalidate an inherited exclusion.
Also test the straight-guide glyphs by the residue at their
complex parameter pole. A nonzero residue at a real limiting
tangent would persist through every offset.

## 1. The independent terms [proof-review]

Use a finite slope $s$, initial first-coordinate differential
$dx$ and final metric represented up to positive scale by a monic
positive definite quadratic $Q_0(s)$. With distinct monic
$Q_j=(s-c_j)^2+b_j$, $b_j>0$, the signed length differential is
\[
 \omega=\sqrt{Q_0(s)}
 \left(dx+\sum_j d_j\,\frac{b_j\,ds}{Q_j(s)^{3/2}}\right).       \tag{1}
\]
Indeed the coordinate velocities start as $(1,s)dx$, and the
affine displacement formula in [Wave §2](WAVE-ACQUISITION.md)
adds $(1,s)d_j b_j\,ds/Q_j^{3/2}$. An interval of reversed
orientation only changes the overall sign or the signed constants.
This also derives [Sextic interactions §5](../beyond-octics/Sextic-interactions.md)
for a general final metric. All arguments below take place in
function fields in characteristic zero with constants $\mathbb C$.
If a differential has a primitive on a finite algebraic extension,
the normalized trace of that primitive works in the original
field, since trace commutes with differentiation.

**Lemma.** In any algebraic function field $K$ over $\mathbb C(s)$
containing the differential $dx$, exactness of (1) requires
$\sqrt{Q_j(s)}\in K$ for every $d_j\ne0$. In particular there can
be at most $\lfloor\log_2[K:\mathbb C(s)]\rfloor$ such terms.

First, the differentials
$\eta_j=b_j\sqrt{Q_0}\,ds/Q_j^{3/2}$ are independent modulo exact
forms over the constants. Each is nonexact. Follow the positive
branch of $\sqrt{Q_0 Q_j}$ along the real projective line, writing
$\eta_j=b_j\sqrt{Q_0 Q_j}\,ds/Q_j^2$. It closes at infinity and the
differential is regular there. Its integral around the loop is
strictly positive. For $Q_j=Q_0$ use the resulting rational
differential directly. Distinct monic positive definite quadratics
have disjoint simple zeros, so their square classes are independent
over $\mathbb C(s)$. Thus the $\eta_j$ are in distinct sign
characters, including the trivial character when $Q_j=Q_0$.
Projecting a proposed exact combination onto each character and
taking trace proves independence on every further finite cover.

Now adjoin the radicals of (1) to $K$. For any sign automorphism
over $K$, apply it to (1), multiply by its sign on $\sqrt{Q_0}$
and subtract the original. Exactness would give an exact combination
of precisely the terms flipped on $\sqrt{Q_j}$. Independence
forces each such $d_j=0$. The degree bound follows from square-class
independence over $\mathbb C(s)$. This argument permits the offset
radicals to have **arbitrary dependencies over the base curve**.

## 2. Graphs and the genus correction [proof-review, exact]

For a nonlinear polynomial graph take $K=\mathbb C(x)$,
$s=q(x)$ polynomial. No $\sqrt{Q_j(q(x))}$ is rational. Otherwise
it would be polynomial, and its sum and difference with $q-c_j$
would be polynomials with constant nonzero product. For a power
$x^{a/b}$ in lowest terms, set $x=t^b$, $s=(a/b)t^{a-b}$.
Each $Q_j(s)$ has simple zeros at nonzero finite $t$. This proves
the offset assertion. For completeness the remaining power test
interchanges positive exponents below one with their reciprocals.
With resulting exponent $\lambda$ and $r=1/(\lambda-1)$, the
base differential is proportional to
$t^{r-1}\sqrt{t^2+2ct+1}\,dt$, $|c|<1$, after a new slope scaling.
[Power inversion §§1.1–1.2](POWER-INVERSION.md) gives the exact
criterion $r=n\in\mathbb Z_{>0}$ and $P_n'(c)=0$. Only the
Laurent and pole calculations there are used, valid over real
constants. In particular offsets cannot supply a different exact
primitive at a noncritical shear.

For the exponential use $dx$ proportional to $ds/s$. Its product
with $\sqrt{Q_0}$ has a nonzero residue at zero. For sine use
$dx=-ds/\sqrt{1-s^2}$. This field contains none of the nonreal
branch pairs. On the real oval parametrized by $s=\cos t$ the
base integral over the full period of $\sqrt{Q_0(\cos t)}\,dt$
is positive. An initial ellipse is already a single signed
displacement, up to translation, since its inverse normal map
is $B(s,-1)^t/\sqrt{(s,-1)B(s,-1)^t}$. Apply independence to
the combined list.

**Correction to [R1 §4.1](../offset-inversion/R1-whewell-base.md).**
The degree of a speed polynomial gives the claimed genus there
only after accounting for repeated factors. Here is the complete
exact-primitive test for the current polynomial graph constructor.
After completing the square in the final metric and removing an
overall scale, write the differential as
$\sqrt{1+q(x)^2}\,dx$ with $m=\deg q\in[1,5]$. Write
$1+q^2=v^2 R$, $R$ squarefree of degree $2r$ with positive leading
coefficient. Both factors are real, $R>0$ on the real line and
$r\ge1$. An odd primitive on $y^2=R$ must be $y A(x)$ with $A$
polynomial, by regularity at finite places. Differentiation forces
$R\mid A$. Thus
\[
     R B'+\tfrac32 R' B=v,\qquad \deg B=m+1-3r .
\]
For $r\ge2$ only $m=5,r=2$ is possible, and then $v$ is a
multiple of the derivative of a quartic. It would have a real
zero, impossible. For $r=1$ normalize $R=x^2+1$ by a real affine
change and rescaling $v$. In the Laurent ring with coordinate
$z=x+\sqrt{1+x^2}$ the element $q+v\sqrt{1+x^2}$ is a unit
of norm $-1$ under $z\mapsto-1/z$. Hence it is $\pm z^{\pm m}$
with $m$ odd, by reality of the coefficients. Thus up to sign
$q=\sinh(m\,\mathrm{arsinh}\,x)$. The case $m=1$ fails the degree
test. Both remaining possibilities work.

| normalized $q$ | primitive vanishing at zero |
|---|---|
| $4x^3+3x$ | $x(1+x^2)^{3/2}$ |
| $16x^5+20x^3+5x$ | $x(1+x^2)^{3/2}(8x^2+3)/3$ |

These quartic and sextic graphs have genus-zero speed covers.
For a prescribed primitive value $l$ square and set $U=x^2$.
The actual equations are $U(1+U)^3=l^2$ and
$U(1+U)^3(8U+3)^2=9l^2$. The supports run from 0 through 4
and 0 through 6 for $l\ne0$, losing just the constant for zero.
Keep $U\ge0$ and use the original sign. All steps are available
by [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean) [Lean].

## 3. Cubic Béziers [proof-review, exact]

Let $s=y'(t)/x'(t)$ be nonconstant. If the slope map has degree
one there is no square root to absorb. In degree two, absorption
requires the two branch values to be the nonreal conjugate zeros
of one $Q_j$. In that case change $t$ by a real affine map so the
two critical points are $\pm i$. The real pencil of velocity
quadratics then has basis $t^2-1,2t$. Indeed the Wronskian is
proportional to $t^2+1$, and comparing the three coefficients
fixes the three minors of the pencil up to scale. Use an invertible
linear change of plane coordinates to obtain this basis. The
positive quadratic of the possible displacement is now $1+s^2$.
The final metric is still unrestricted.

With a nonzero net offset the length to test is
\[
 Y(1+k/(1+t^2)^2)\,dt,\qquad
 Y^2=(t^2-1)^2+4u t(t^2-1)+4v t^2,\qquad v>u^2 .
\]
This follows from (1) by substituting $s=2t/(t^2-1)$, absorbing
the constant and sign in $k\ne0$. The $1/t$ coefficient at
infinity is $4u(u^2-v)$ up to sign, so exactness forces $u=0$.
Then $Y^2=t^4+2a t^2+1$, $a=2v-1>-1$. At $a=1$ the term
$k\,dt/(1+t^2)$ has nonzero residues. Otherwise $Y^2$ is
squarefree. An odd primitive under $Y\mapsto-Y$ has the form
$Y U(t)$. The only allowed finite poles of $U$ are simple poles
at $\pm i$, and $U$ grows at most linearly at infinity. Taking
the odd part under $t\mapsto-t$ with $Y$ fixed and comparing
leading terms gives $U=t/3+c t/(1+t^2)$. Coefficient comparison
forces $a^2=1$, exhausting the possibilities.

Without offsets write the squared speed as $v^2 R$ as in §2,
of degree at most four, now allowing real velocity zeros.
If $R$ is constant the speed on a regular arc is polynomial.
Otherwise the same degree argument forces $\deg R=2$,
$\deg v=1$ and $v$ proportional to $R'$. This is precisely a
common linear velocity factor whose zero is the center of the
remaining quadratic. After translating $t$ the velocity is
$t(A+tB)$ with $A,B$ independent and orthogonal in the final
metric. The primitive is proportional to $R^{3/2}$ on either
regular side. Both cases use only small degrees.

## 4. Wave diagonals [proof-review]

Use the coordinates of [Wave §1](WAVE-ACQUISITION.md) with center
zero. Set $q=\alpha+\beta x^2$, $\alpha\beta<0$,
$w^2=1+q^2$, $s=q+\lambda w$, $\lambda\ne0$. Work on
$K=\mathbb C(x,w)$. Reflection $x\mapsto-x$ fixes $w,s$ and
extends fixing all the slope radicals in (1) if none introduce
$x$. Indeed over $\mathbb C(q,w)$ the quadratic giving $x$ is
ramified at the two points with $q=\alpha$, where all the
positive definite slope quadratics are finite and nonzero.
Consequently this reflection exists on the whole compositum.
Subtracting its pullback shows that exactness would require
$Y\,dx$ exact, $Y^2=Q_0(s)$.

At finite points the only possible nonreal critical values of
$s$ are the two roots of $s^2+1-\lambda^2$ when $|\lambda|<1$.
Indeed $x=0$ gives real values, $w=0$ is unramified for $s$,
and elsewhere $ds/dq=1+\lambda q/w$. At infinity each branch
has $s$ of pole order two or tending to zero. For the exceptional
quadratic $Y=\pm(w+\lambda q)$, reducing the question to
$w\,dx$ on a cubic graph, excluded by §2.

Otherwise $Q_0(s)$ has simple zeros, including at least one
above each of its two roots, all at finite $x$. An odd primitive
would have the form $Y A$, $A\in K$. At every finite place $A$
is regular, since even a simple pole downstairs at a simple
branch point would give a pole upstairs. At the two infinities
the pole bound on a primitive of $Y\,dx$ gives $A$ at most a
simple pole, whether $Y$ has a double pole or is a unit. Thus
$A=a+bx$. To see this, the affine quartic is smooth, so $A$
is polynomial in $x,w$ reduced to $a(x)+b(x)w$. A nonzero
$b(x)$ has growth at least quadratic at one infinity because
the leading signs of $w$ are opposite. At any simple zero of
$Q_0(s)$ the differential vanishes upstairs, forcing $A=0$
there by differentiating $Y A$ in local parameter $Y$.
Such a zero has $x\ne0$, and reflection supplies the opposite
abscissa. A linear polynomial cannot vanish at both unless
identically zero. Thus no Wave word has an algebraic length
primitive. Its vertical cut in the companion paper works because
it uses a coordinate of the offset instead of integrating its speed.

## 5. A second translated guide [proof-review, exact]

For a nondegenerate axis-aligned ellipse with slope $q$, normalize
the horizontal coordinate to $x=q/\sqrt{q^2+k^2}$, $k>0$,
allowing translation, scale and signs. This follows by implicit
differentiation, with $k$ the vertical to horizontal semiaxis
ratio. A vertical translation proportional to distance along the
guide changes the slope to $s=q+\lambda w$, $w^2=1+q^2$.
This includes the Warp Up/Down diagonal in
[TextBox](../../Pptc/Defs/TextBox.lean) on a graph interval.
We allow all nonzero real $\lambda$ for the obstruction. Change
the sign of $w$ to take $\lambda>0$.

### 5.1. Noncircular guide

Suppose $k\ne1$. Write $v^2=q^2+k^2$, $z=q+w$, so
\[
  s=((1+\lambda)z+(\lambda-1)/z)/2,\qquad
  4z^2v^2=z^4+(4k^2-2)z^2+1 .
\]
The last quartic has four distinct nonzero roots. For
$\lambda\ne1$ the involution of $\mathbb C(z)/\mathbb C(s)$
is $z\mapsto t/z$ with $t=(\lambda-1)/(\lambda+1)$.
No square root of a function of $s$ in $\mathbb C(z,v)$ can
involve $v$. Otherwise it is $v$ times a rational function
of $z$, and its square has odd valuation exactly at the four
roots. This set would be invariant under the involution, but
its product is 1 and the transformed product is $t^4\ne1$.
For $\lambda=1$ one has $s=z$, so no quadratic $Q_j$ has the
four required odd valuations either.

By §1 every surviving offset radical therefore lies in $\mathbb C(z)$.
Flip $v$ and multiply the pullback of (1) by the sign induced on
$\sqrt{Q_0}$. Subtracting isolates the base differential, since
$dx=k^2\,dq/v^3$. When $\lambda\ne1$ this differential has a
nonzero real period. Lift the real projective $q$-line twice.
Starting with $v,w,\sqrt{Q_0(s)}$ positive, all three change sign
on passing infinity, since $s$ has a simple pole in $q$ on both
sheets. The integrand $\sqrt{Q_0(s)}k^2\,dq/v^3$ is regular
at infinity and integrates positively on each traversal. This is
a closed lift, excluding exactness.

When $\lambda=1$ write
$P=(s^2-1)^2+4k^2s^2$. Then $x=(s^2-1)/\sqrt P$ and
\[
       \sqrt{Q_0}\,dx=4k^2s(s^2+1)\sqrt{Q_0/P}\,ds/P .
\]
If $Q_0$ shares a root with $P$, it divides $P$ by reality,
and the displayed differential has nonzero simple-pole residues
at its roots. Otherwise an odd primitive has the form
$A(s)\sqrt{Q_0/P}$ with $A$ polynomial of degree at most one.
Indeed at roots of $P$ the primitive has at most a simple pole
upstairs, already supplied by the radical, and it is regular
elsewhere including infinity. As in §4, $A$ must vanish at both
roots of $Q_0$, impossible.

### 5.2. Circular guide and the possible matching term

Now $k=1$ and $x=(z^2-1)/(z^2+1)$, with $s$ as above. For
$\lambda\ne1$ the only positive definite monic quadratic whose
square root can be in $\mathbb C(z)$ is
$R=s^2+r$, $r=1-\lambda^2>0$, by the discriminant of the
quadratic for $z$. When $\lambda=1$ none is possible.
At $z=i$, $x$ has a simple pole, $s=i$, $ds/dz=\lambda$,
and the possible offset displacement is regular there.
Unless $Q_0=1+s^2$ the derivative of $\sqrt{Q_0(s)}$ is finite
and nonzero there. Thus (1) has a nonzero residue. Write
$Q=1+s^2$ for the remaining metric.

For $\lambda>1$ the positive period proof above applies with
$v=w$. For $\lambda=1$, $x=(s^2-1)/Q$ gives the exact primitive
$-4/\sqrt Q$, the cycloid case. It is attainable on Warp Down
with circular radius one, width two, height $1+\pi$ and first
handle $1/(1+\pi)<33333/100000$. The triangle subtracts the
guide length, and reflection choices account for the sign.
The inverse needs at most a quadratic and the known angle can
be read by inverse trigonometric functions if required.

For $0<\lambda<1$, solve for $x=(-\lambda\pm s\sqrt R)/Q$.
The term from $-\lambda/Q$ is exact. Up to signs it remains
to test
\[
             \sqrt Q\,d\left(s\sqrt R/Q+d\,s/\sqrt R\right),
\]
where $d$ is a constant offset weight. On $y^2=QR$ the
differential has at most double poles over the four roots
and is regular at infinity. A primitive odd under both
$y\mapsto-y$ and $(s,y)\mapsto(-s,y)$ must be $b s/y$, by
the simple pole bound and regularity at infinity. Matching
numerators over $y^3$ gives
\[
          ((2-r)s^2+r)R+d r Q^2=b(r-s^4).
\]
Thus $b=r+d$, $d=-2/(1+r)$ and $3-r+2d=0$, forcing
$(r-1)^2=0$. This contradicts $0<r<1$.

## 6. A residue unchanged by the entire sequence [proof-review, exact]

On any piece with two affine guides, the map in
[TextBox](../../Pptc/Defs/TextBox.lean) is bilinear plus affine
terms in the ink coordinates. A segment goes to a quadratic
parametrization covered by §3. An axis-aligned elliptic glyph
arc goes, up to translation, to
\[
          A\cos t+B\sin t+D\sin 2t .
\]
The assertion is local, so the bounding window of a half disc
or a change of affine piece is immaterial. For $D=0$ this is an
ellipse or a line. Otherwise apply the final linear frame to
these vectors and rotate so $D=(d,0)$ with $d>0$. Put $z=e^{it}$.
The two components of the velocity with respect to $t$ are
\[
 V_1=d(z^{-2}+z^2)+a/z+\bar a z,\qquad
 V_2=b/z+\bar b z .
\]
If $b=0$ the image lies on a line. Otherwise
$\sqrt{V_1^2+V_2^2}=d z^{-2}+a z^{-1}+b^2/(2d)+O(z)$
on one branch. Multiplication by $dz/(iz)$ gives a **nonzero
residue**. But $s=V_2/V_1$ is regular and zero at $z=0$.
All the correction differentials in (1), now written in the
final frame, are regular there because their quadratic forms
are positive definite. Even ramified pullbacks multiply the
residue by a positive integer. No offset can cancel it. This
also covers singular images and does not require a genus count.

[offset_length_cancellation.py](scripts/offset_length_cancellation.py)
[exact] checks the polynomial primitives, both coefficient
comparisons, the Wave square identity, ellipse derivatives and
the glyph residue.
The proofs use exactness alone. The first untested possibility
for this strategy is an algebraic inverse at a *particular*
prescribed value of a nonexact length, where a period or endpoint
identity might suffice.
