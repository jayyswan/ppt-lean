# From a polynomial to a marked arc and back

2026-12-28 UTC · Codex · full $P$ · [proof-review]

## 0. Test before computing

Check the positive chain of [Orientation search §§2,5,7](ORIENTATION-SEARCH.md)
and [Paired lengths §§9–10](PAIRED-LENGTHS.md) with a restricted
search that can actually run. Require the coefficients to supply
the settings and the branch, then give the drawing simulator only
those settings. A polynomial residual computed after getting the
endpoint from box differences checks the entire chain. Omitting
the additive correction should fail. Try a quadratic with no
irrational frame entries and the existing paired quartic of §7.1.
Both are controls, outside the $A_n$ hypothesis. Do not treat the
square filter as necessary here. A positive relation is sufficient
by direct verification. The unrestricted solvable-reference search
would be circular on these inputs since both roots are solvable.
Require independent reference data instead.

To test relevance to the actual targets, bound the degree of the
map from the sign cover to the elliptic sum for **all** primitive
integer weight patterns. If it is below eleven for the small
pairs, this would rule out using such successes to reach the
named targets, even in towers of those steps. If the degree is
large enough, check which of the restrictions disappears. Verify
the degree calculation against the inverse families. One hour
for proof checks. No height search or additional target survey.

## 1. The two-term calculation [proof-review]

Let $0<r<1$, $m=1-r^2$, $d(u)=\sqrt{1-m\sin^2u}$ and
$B_m(u)=\int_0^u r^2/d(v)^3\,dv$. Write $F_m$ for the analogous
integral of $1/d(v)$ and $E=B_m(\pi/2)$. At fixed $u,v$, suppose
the Jacobi sum or difference has amplitude $\beta(m)$, so that
$F_m(v)\pm F_m(u)=F_m(\beta(m))$ on the chosen lift. Put
$C(m)=\cos\beta(m)$ and take $0<\beta<\pi$. Applying the
operator of [Paired lengths §9.1](PAIRED-LENGTHS.md) gives
\[
 B_m(v)\pm B_m(u)= B_m(\beta)+e,\qquad
 e=-\frac{2mr^2 C'(m)}{\sin\beta\, d(\beta)}.                    \tag{1}
\]
Differentiate **before** imposing the special relation. Otherwise
the term $e$ can disappear incorrectly. This computes the
first-order error for a candidate row without constructing an
unknown angle. The admissible rows in this test are $(1,1)$
and $(-1,1)$ in order $u,v$.

### 1.1. A sum with a quarter-turn reference

Let $u=\arctan t$, $v=u+\alpha$ in the first quadrant. The
Jacobi sum lands at $\beta=\pi/2$ exactly when
$\tan u\tan v=1/r$. Indeed its cosine has numerator
$\cos u\cos v-\sin u\sin v\,d(u)d(v)$. At the stated relation
$d(u)d(v)=r$ and both first-kind arguments are between zero
and $K$. Conversely the quarter-turn complement is unique by
strict monotonicity. Equivalently, writing $a=\tan\alpha$,
\[
                     r t^2+(1+r)a t-1=0.                       \tag{2}
\]
For $A t^2+B t-C_0=0$, $0<A<C_0$, $B>0$, solve directly for
$r=A/C_0$ and $a=B/(A+C_0)$. The positive root is below $1/a$
by the signs of (2) at zero and $1/a$. For the derivative keep
$u$ fixed and vary the complementary angle
$v_*(m)=\arctan(1/(rt))$. Differentiating the complement
identity and then freezing $v$ gives
\[
 e=-2mr^2 v_*'(m)/d(v)=-m\sin v\cos v/d(v)=-(1-r)\cos\alpha .
\]
The last equality follows by substituting $\tan v=1/(rt)$.
Thus the required length starting at normal angle zero is
$E-(1-r)\cos\alpha-B_m(\alpha)$. Test $4t^2+9t-8$.

### 1.2. A difference that uses the paired quartic

Take $u=\arctan t$ and $v=u+\pi/2$, with $0<t<1$.
Write $p=\sin u\cos u=t/(1+t^2)$. If the input is
$t^4-h t^2+1=0$ with $h>2$, then $p=1/\sqrt{h+2}$.
Use the fixed ratio $r=1/2$ of the original filter control.
Here $F_m(v)-F_m(u)$ is between zero and $2K$. Jacobi
subtraction gives
\[
 D=d(v)d(u)=\sqrt{1-m+m^2p^2},\quad
 C=\frac{-p(1-D)}{1-mp^2}=\frac{-mp}{1+D},\quad
 D'=\frac{2mp^2-1}{2D}.
\]
The prime holds $p$ constant. Use $\beta=\arccos C$ and
differentiate $C$ in (1). The length from normal zero is
$B_m(\beta)-E+e$. Both positive roots give the same settings,
and the first-quadrant window ending before $u=\pi/4$ picks
the smaller one. Test $4t^4-15t^2+4$ from
[Orientation search §7.1](ORIENTATION-SEARCH.md).

### 1.3. Drawing and readout

Use [Paired lengths §9.2](PAIRED-LENGTHS.md) with the two signed
unit distances, then remove the circular guard. The speed in
the sum is positive. For the difference it is
$r^2(d(v)^{-3}-d(u)^{-3})>0$ on $0\le u<\pi/4$. In each case
the two projections are strictly monotone on the window since
the derivative is the speed times $(-\sin u,\cos u)$. Use
the [arc and offset rules](../../Pptc/Defs.lean) to mark the
computed length, make the outward unit parallel of the whole
marked arc and subtract the two $(x_{\min},y_{\max})$ corners.
The ratio of the second difference to the first is $t$.
The proof uses the arc and its parallel as separate box inputs.
There is no access to a tangent measurement in the readout.

## 2. What this can tell us about larger degrees [proof-review]

**Weight bound.** In (1) of [Orientation search](ORIENTATION-SEARCH.md)
combine orientations modulo $\pi$, and assume the remaining
moving weights are proportional to a primitive integer vector
$(a_1,\ldots,a_k)$ with all entries nonzero. Let the fixed
algebraic data, including reference sines and cosines, be in the
solvable closure $S$ of a number field $F$ as in that note. For
a prescribed target over $F$ of degree $n\ge11$ with group
containing $A_n$, a necessary condition is
\[
                         n\le 2^{k-1}\sum_i a_i^2.               \tag{3}
\]
This includes arbitrary projective changes over $S$ and does
not require any height inequality. In particular **neither
equal magnitudes nor a two-to-one ratio** can acquire such a
target with two directions. This holds at every eccentricity.

**Proof.** Divide by the common scalar and use
[Paired lengths §10 Step 2](PAIRED-LENGTHS.md) to project the
length relation to a rational first-kind relation, taking the
coefficient of $1$ in a rational basis containing $1$. Thus a
positive integer multiple of the weighted Jacobi group sum
lies over $S$. The same holds after mapping each point to
the common Legendre curve of [Orientation search §8.2](ORIENTATION-SEARCH.md),
since the image of the origin is torsion. Call the resulting
weighted sum $U$. Its coordinates lie in a field over $S$
whose normal closure has no $A_n$ section. Indeed after the
torsion of that order has been adjoined the division action is
by translations. The torsion argument is in
[Paired lengths §2](PAIRED-LENGTHS.md). The target still has
degree $n$ over this enlarged field since its normal closure
over $S$ has simple group $A_n$.

Now work geometrically, with $z=e^{2i\theta}$ a variable on
the projective line. Put $\lambda=(1-r)/(1+r)$ and $D=\lambda^{-2}$.
For $w_i=e^{2i\alpha_i}$ let $x_i=-w_i z/\lambda$ and
$y_i^2=x_i(x_i-1)(x_i-D)$. On the smooth projective curve
obtained by adjoining all $y_i$, let $P_i=(x_i,y_i)$ be the
maps to the Legendre curve. The cover of the line has degree
$2^k$. Each radical has two private simple branch points at
the nonzero finite zeros, since $|w_i|=1$, $D>1$ and the
$w_i$ are distinct. Thus each individual sign can flip while
fixing the others. Each $P_i$ has degree $2^{k-1}$ by the
degree-two projection from the elliptic curve to $x$.

For a nonzero invariant holomorphic differential $\omega$ on
the elliptic curve, the forms $P_i^*\omega$ are orthogonal for
the integral inner product on the covering curve. A flip of
one sign reverses precisely one form and preserves the integral.
The squared norm of a pullback is the degree times the original
squared norm, by change of variables. As invariant differentials
add under group addition, the map $\sum_i[a_i]P_i$ therefore
has degree **exactly** $2^{k-1}\sum_i a_i^2$. The point of the
cover at the target belongs to its fibre over $U$. Each conjugate
of the target over the enlarged field gives a different value of
$z$ because the slope and $z$ are related by an invertible
projectivity. The fibre degree gives (3).

**Tower scope.** In particular any finite tower, starting over
$F$, of these algebraic-phase marks with right side in the
stated form, at each step using prior algebraic data and their
solvable extensions, and with right side of (3) at most ten,
introduces no $A_n$ section for $n\ge11$. At each step the
division fields have the same exclusion and the fibre over $U$
costs at most ten, with Galois group contained in a symmetric
group of order at most $10!$. Take normal closures and their
conjugates as in Paired lengths §2. This remains true when
adjoining algebraic roots of degree at most ten between steps.
It says nothing about nonlinear uses of prior transcendental
lengths. For two nonzero weights with irrational ratio, expanding
in a rational basis containing both normalized weights gives
separate single-direction relations, so those do not help either.
The first two-direction primitive ratio beyond this degree
obstruction is $1:3$, whose bound is twenty. A large fibre
alone does not supply a length relation.

## 3. Can the code select the recipe?

**Test before computing.** Independently of the inverse formulas
above, feed both polynomials through the same finite search with
isolator $(0,3/4)$. Enumerate the reduced ratios with denominator
at most three, the first-quadrant rational unit points of
hypotenuse at most five, and both signs at the first direction
(zero rotation). Require a paired edge in the coefficient filter
and a very simple reference test. If either example needs its own
formula to choose settings, the search has failed this check.
Require a correct marked endpoint and an incorrect endpoint after
deleting the computed error. This is a check of sufficiency for
the selected rows, not of the necessity theorem outside its scope.

For a second rotation with cosine $c$ and sine $s$ define
\[
 p=\sin u\sin v=\frac{t(s+ct)}{1+t^2},\qquad
 W=\sin^2u+\sin^2v=1-c^2+2cp.
\]
Only retain $p^2\in\mathbb Q$ by reduction modulo the polynomial.
Use its positive square root. This is a deliberately small search
for reference values. The polynomial it imposes has degree at most
four. For each first weight $\epsilon=\pm1$ use the same formulas
\[
 D^2=1-mW+m^2p^2,\quad
 C=\frac{c-p-\epsilon pD}{1-mp^2},\quad
 D'=\frac{2mp^2-W}{2D}.
\]
Compute $C'$ by the quotient rule and $e$ by (1). Both lifts are
in $(0,2K)$ because $u<v<\pi-u$ on the window. For either sign
the speed is strictly positive since $\sin v>\sin u$. Prefer the
quarter-turn reference, then the smaller denominator, then the
difference. The program selects only by these tests and uses
the formulas in §1 separately for comparison. This restricted
search does not implement the unrestricted orientation or
Mordell–Weil searches.

### 3.1. Does a setting already contain the answer? [proof-review]

In the quadratic case the selected ratio is $1/2$, the rotation
has $(c,s)=(4/5,3/5)$, and the correction is $-2/5$. These
are rational. To measure $B_m(\alpha)$ the ellipse point uses
$d(\alpha)=\sqrt{73}/10$. The endpoint of the starting circular
window has rational normal $(4/5,3/5)$. The algebraic inputs
are therefore in $\mathbb Q(\sqrt{73})$, which does not contain
the target, of discriminant $209$.

In the quartic case $p=2/\sqrt{23}$ and $D=2\sqrt{2/23}$.
For the difference, put $R=5/4+4\sqrt{2/23}$. From §1.2,
\[
 \sin\beta=\sqrt R/(1+D),\qquad d(\beta)=(r^2+D)/(1+D).
\]
All algebraic inputs including $e$ and the reference ellipse
endpoint are in $L(\sqrt R)$ with $L=\mathbb Q(\sqrt2,\sqrt{23})$.
It does not contain $\sqrt7$. Indeed $\sqrt7\notin L$ by its
three quadratic subfields. For $7/R$ to be a square in $L$,
either $7/R$ or $7/(2R)$ would have to be a square in
$\mathbb Q(\sqrt{46})$, by expanding a square in the basis
$1,\sqrt2$. Both have nonsquare norm, since the norm of $R$
is $63/368$. But $(t-1/t)^2=7/4$, so $t$ is absent too.

These are checks of the **algebraic settings**. The procedure
uses actual measured arcs in addition. There is no suggestion
that the inputs could not be solved by simpler radical methods.

### 3.2. Observed runs

[Replay with Python, SymPy and mpmath](scripts/ellipse_roundtrip.py).
The same $3\times3\times2$ search retained six rows per input
[exact]. The chosen pairs passed with witnesses
$Q_0Q_\alpha=(3/2-9t/8)^2$ and $Q_0Q_{\pi/2}=2t^2$ respectively
in the two quotients. Neither individual direction passes the
square test on the quartic. The script checks the selected data
against §1 **after** selection. The endpoint polynomial supports
are $2,1,0$ and $4,2,0$. Both inputs are already solvable.

The drawing function receives only the axis ratio, rotation,
first sign, reference cosine, correction and upper slope bound.
It measures the known arcs in the usual ellipse parametrization,
then uses bisection on the signed length primitive to simulate
the ideal length mark. It implements the frame changes and
normal offsets, differentiates the resulting curve numerically
to form the unit parallel, and recomputes the travelled length
by an independent planar speed integral. It returns the slope
from the two box corners. Only the caller subsequently checks
the polynomial. The model uses no PowerPoint UI.

| [numerical] at 55 decimal digits | Quadratic | Quartic |
|---|---:|---:|
| Weights | $+1,+1$ | $-1,+1$ |
| Marked length | 0.620977311889375 | 0.620875309610262 |
| Recovered slope | 0.6821040368501200 | 0.5375200530620322 |
| Absolute polynomial residual | $3.3\cdot10^{-55}$ | $1.3\cdot10^{-54}$ |
| Residual without correction | 5.32 | 3.16 |

Both speed integrals agreed with the marks within $3\cdot10^{-56}$
[numerical]. With $e$ deleted, the quadratic mark exceeded the
whole available window. Extending only that failed control to
$v=\pi/2$ gave the displayed residual. The quartic control fit
in the original window. These are numerical checks, with the
exact algebraic argument for equality given separately in §1.
The input quartic has degree four over the rationals but only
degree two after adjoining $p$ since $p(1+t^2)=t$. It does
not witness a degree-four extension over the settings.
No high-degree success or unrestricted decision procedure
follows from either run.
