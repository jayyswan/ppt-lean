# One moving shift on a fixed offset hypersurface

2026-12-29 UTC · Codex · Fronts 4–5 · full $P$

## 0. Uniform mechanism and failure tests

Keep the *original* rational metrics and weight pencil of
[Offset hypersurface §§4–5](Wall-Offset-Hypersurface.md).
Can a prescribed input of any signature reach the good
part of its one-equation locus by iterating just one
rational function after a common translation? Try
\[
           D(t)=\frac{(t^2-1)^2}{4t(t^2+1)}
\]
from doubling on $v^2=t^3+t$. Vary the common shift over a
short interval and multiply the lifted arc by powers of two.
If the arc has no constant character, its dilates sample
every open set in the product of the real and complex tori.
If its velocities also span the real tangent space, this
should give actual simple intersections with the coefficient
condition. Another option is to freeze the shift rationally
and finish with the quadratic change of
[Quadratic preliminary](Wall-Quadratic-Preliminary.md).
Neither mechanism allows an algebraic shift for free.

**Falsifiable test.** Within an hour of compute test a
mixed-signature input through the two interpolation rows
of the fixed pencil. Use both conjugate slots, distinct
transformed coordinates, the full interpolation degree
and the actual signed offset equations. Require a simple
joint solution for the input shift and pencil coordinate.
Failure of regularity or of the two-row determinant would
defeat that local certificate. Test also that a nonmoving
fractional linear direction can destroy transversality.
The check is for the uniform analytic and algebraic chain.
It does not test arithmetic availability by numerical
approximation.

## 1. Fixed pencil, arbitrary input [proof-review]

Let $F\subseteq\mathbb R$ and let $f\in F[X]$ be monic
separable of degree $n\ge11$ with a real root. Put
$K=F[X]/(f)$. Fix, **before seeing the input**, the rational
pencil with $k=1+\lceil\log_2 n\rceil$ metrics from
[Offset hypersurface §§4–5](Wall-Offset-Hypersurface.md).
Denote by $\Phi$ the reduced equation of the hypersurface
there for polynomial changes of degree $n-3$. Write
$\chi_z$ for the monic characteristic polynomial of $z$ in
the input algebra, extending scalars when necessary.

**Theorem.** There are two ways to impose
\[
                         \Phi(\chi_z)=0                            \tag{1}
\]
on the smooth open where the offset change and the pencil
coordinate are recovered rationally. Both use just one
unknown real number. In the formulas $D^{\circ j}$ means
$j$ iterations, and $b,c$ are rational with $c\ne0$.

1. **Shift first.** Take
   \[
                    z=D^{\circ j}(a+cX)+b .                      \tag{2}
   \]
   One can fix $b,c$ so that for every sufficiently large
   $j$ there are at least $C2^j$ distinct simple real shifts
   $a$ giving (1) on that open, with $C>0$ independent of
   $j$. They can be sought inside any preassigned open
   subinterval of $(1,2)$, with the threshold and $C$
   allowed to depend on the interval. On the affine-invariant
   offset locus one can take $b=0$.
2. **Quadratic last.** Fix **all** the preliminary settings
   rationally, including $a$, and take
   \[
              t=D^{\circ j}(a+cX)+b,\qquad z=t+\lambda t^2 .        \tag{3}
   \]
   For every sufficiently large $j$ one can choose rational
   $a$ so that (1) has a simple real root $\lambda$ in any
   specified nonempty open interval $J$. Here one can fix
   $b,c$ in advance of $j$, allowing dependence on $J$.
   If $\Phi$ has total degree $\delta$ in the monic
   coefficients, the degree of this auxiliary polynomial
   is at most $n\delta$, **independent of the iteration count**.

In each case $\chi_z$ is separable of degree $n$. Every
setting and the inverse giving the original input roots are
defined over the field of the one scalar. The same two
conclusions hold for the **inverse** hypersurface of
[Inverse hypersurface §§1–4](Wall-Offset-Inverse-Hypersurface.md)
in its stated degree range, with $k=\max(6,1+\lceil\log_2 n\rceil)$
and a suitable fixed rational weight line or plane.

This is a theorem about forcing an exact coefficient condition.
It does not supply $a$ in (2) or $\lambda$ in (3) by the
PowerPoint primitives. Even a large number of simple real
solutions leaves that step open. The real and algebraic
arguments below are separate so that it is clear which
operations would be needed for the drawing.

## 2. Simultaneous real and complex movement [proof-review]

Write the roots of $f$ as $r$ real entries and $s$ conjugate
pairs, $r+2s=n$. Retain one entry of each pair in the real
coordinate space $\mathcal V=\mathbb R^r\times\mathbb C^s$.
Choose $c>0$ rational so small that $|c x_i|<1/4$ for every
root. A coefficient root bound suffices. Use the elliptic
curve
\[
                      E:\quad v^2=u^3+u .
\]
Its tangent formula gives $u(2P)=D(u(P))$. By
[elliptic uniformization](https://math.mit.edu/classes/18.783/2025/LectureNotes14.pdf#page=1)
the complex group is a two-dimensional real torus. The
real group is a circle, since the positive and negative
square-root arcs for $u\ge0$ meet at zero and infinity.
The product $\mathcal T=E(\mathbb R)^r\times E(\mathbb C)^s$
is a real $n$-torus. On $1<a<2$ lift the $a+c x_i$ to
points on $E$, with real lifts on real slots and the
conjugate choices on omitted partners. Write $\gamma(a)$
for the resulting arc in additive local coordinates of
the torus. With the invariant differential $du/(2v)$
its velocity has entries
\[
        \gamma'_i(a)=
               \frac{1}{2\sqrt{(a+c x_i)^3+(a+c x_i)}}.           \tag{4}
\]

**Full span on every subinterval.** No nonzero real linear
functional kills (4) identically. Expanding the real and
imaginary parts gives a complex linear relation among
all $n$ entries, including the conjugates. For each $i$ the
three complex branch points
$-c x_i,\ -c x_i+i_{\mathbb C},\ -c x_i-i_{\mathbb C}$,
where $i_{\mathbb C}^2=-1$, are disjoint from the other
triples. This follows from the bound on $c$ and the distinct
roots. Analytic continuation about one such point changes
just one sign and forces its coefficient to vanish.

**Distribution.** On every compact interval $I$ of positive
length inside $(1,2)$, the images of normalized length
measure in $a$ under $a\mapsto m\gamma(a)$ in $\mathcal T$
(additive coordinates modulo the period lattice) tend to Haar measure as
the positive integer $m$ tends to infinity. Indeed for
each nonconstant character the phase before multiplication
has real analytic derivative, nonzero except at finitely
many points of $I$ by the preceding paragraph. Remove small
neighborhoods of them. Integration by parts on the remaining
intervals bounds the oscillatory integral by $O(1/m)$ there.
Let the removed lengths tend to zero. Trigonometric polynomial
approximation of continuous functions gives the assertion.
In particular every fixed open box in the torus receives
a positive proportion of $I$ for **all** sufficiently large
$m$, including $m=2^j$.

The coordinate projection $\pi:\mathcal T\to
(\mathbb P^1(\mathbb R))^r\times(\mathbb P^1(\mathbb C))^s$
given by $u$ is a local real diffeomorphism at every lift
of a finite target with positive real entries and complex
entries off the branch values $0,\pm i_{\mathbb C}$.
For $m=2^j$ its value on the multiplied arc is exactly
the ordered tuple $D^{\circ j}(a+c x_i)$. At finite final
values the intermediate iterates have no pole because
$D(\infty)=\infty$. One may translate a target by a
rational constant to meet these open conditions. Thus
rational choices of $a$ already suffice for **open**
conditions on the tuple, by continuity and rational density.
The next step treats equality.

## 3. Getting many exact shifts [proof-review]

**General form.** The shift conclusion of §1 applies to
any polynomial condition on the monic coefficients having
a smooth real zero with distinct roots of the input
signature. One can target any given relative neighborhood
of that zero. Here smooth means that the differential
of the condition itself is nonzero. This assertion is
independent of the offset recovery theorems.

Take any smooth real point of the desired hypersurface on
the good open, with the signature of $f$. Order its roots
compatibly with conjugation. The map from distinct ordered
roots to monic coefficients is locally invertible by the
Vandermonde determinant. Hence the pullback of the reduced
equation has nonzero real differential in $\mathcal V$.
After choosing $b$ so the target minus $b$ has lifts as in
§2, let $\theta$ be one such lift and put
\[
               g(w)=\Phi\left(\prod_i
                         (Z-b-\pi_i(w))\right).
\]
Here the omitted partners are restored by conjugation.
The function is real analytic locally, $g(\theta)=0$,
and $dg_\theta\ne0$. Keep the neighborhood small enough
to stay in the prescribed good open on $g=0$.

By the span assertion choose $a_0$ in the desired interval
with $dg_\theta(\gamma'(a_0))\ne0$. Reverse $g$ if
necessary. Choose a short interval about $a_0$ and a box
about $\theta$ so that $dg_w(\gamma'(a))>\eta>0$ for
all such $w,a$. Take a smaller closed interval $I$ in its
interior. For a sufficiently small fixed $h>0$, every
visit of $m\gamma(a)$ with $a\in I$ to a sufficiently
small inner box about $\theta$ has the following property.
Throughout $|t|\le h$ the path
\[
                     t\longmapsto m\gamma(a+t/m)
\]
stays in the first box and its $g$ derivative exceeds
$\eta$. This follows from the uniform upper bound on
$|\gamma'|$. Require $|g|<\eta h/2$ on the inner box.
The two ends now have opposite signs and there is a simple
crossing within $h/m$ of $a$.

The set of visits has length bounded below independently
of large $m$ by §2. Each crossing accounts for at most
$2h/m$ of that length. Thus there are at least $C m$
distinct simple crossings. With $m=2^j$ this proves (2).
Substitution in the coefficient equation gives a rational
function of $a$ over $F$. At the crossings its denominators
are nonzero, so clearing them preserves simplicity.

## 4. An entirely rational start and a quadratic finish [proof-review]

Take a good target tuple $z^*$ with all entries distinct
and nonzero. Let $L$ be the nonzero real differential of
the ordered equation there, extended using conjugate
coordinates. Near $\lambda=0$ choose the inverse
\[
       t_i(\lambda)=
       \frac{2z_i^*}{1+\sqrt{1+4\lambda z_i^*}},\qquad
              t_i+\lambda t_i^2=z_i^* ,
\]
with the square root equal to one initially. The scalar
$L((t_i(\lambda)^2)_i)$ cannot vanish identically. Indeed
the Taylor coefficient of order $l$ in $t_i(\lambda)^2$
is a nonzero multiple of $(z_i^*)^{l+2}$, by the binomial
expansion of the square root or the quadratic recurrence.
For $0\le l<n$ these vectors form a basis by Vandermonde
and the nonzero slots. They are conjugation-compatible and
so also form a real basis of $\mathcal V$.

It follows that there is a nonzero rational $\lambda_0$
as small as desired at which the quadratic path with
$t=t(\lambda_0)$ **held fixed** is transverse. To prescribe
any interval $J$, use affine invariance of the good offset
presentations. Choose a nonzero rational $\lambda_1\in J$
and rescale both $t$ and $z^*$ by $\lambda_0/\lambda_1$.
The new path crosses at $\lambda_1$ with the same
transversality. The generic good open may be taken
affine-invariant, since a common affine change transports
all valid presentations and their inverses. Alternatively
choose the rescaling away from the proper closed exceptional
subset on this orbit, which misses scale one.

The implicit function theorem now gives an ordinary open
neighborhood of the new $t$ for which a simple real
$\lambda\in J$ still works. Choose rational $b$ so the
desired preliminary tuple minus $b$ lifts as in §2.
Use §2 with **rational** $a$ to enter the neighborhood.
This proves (3). In the characteristic polynomial of
$t+\lambda t^2$ the coefficient of $Z^{n-i}$ has degree
at most $i$ in $\lambda$. This gives $n\delta$ after
substitution. An alternative bound uses the weighted degree
of the chosen equation with those coefficient weights.
There is no small upper bound for $\delta$ in this argument.

## 5. The good real targets and the readout [proof-review]

For the direct polynomial change use the mixed real and
complex supply of [Offset hypersurface §4.1](Wall-Offset-Hypersurface.md).
At the fixed rational pencil select $r$ real slots and
$s$ conjugate pairs over its real interval. Use a degree
$n-3$ polynomial close to the identity on their neighborhoods,
and choose the nearby preimages with the correct conjugation.
These choices vary on a full real chart of the marked
incidence. The ordered cover is irreducible by §4 of that
note, and the polynomial preimage cover is irreducible
by its §2.1. Thus this real chart is Zariski dense and
meets the generic uniqueness and smooth opens. Applying
an affine change to the preimages keeps them valid and
can make all real preimages positive. The irreducible
image and reduced coefficient equation are defined over
$\mathbb Q$ by the rational pencil and permutation symmetry.

For the inverse presentation take a general rational
weight line or plane through the same type of real open
in weight space, using the stated larger $k$ if needed.
The argument of [Inverse hypersurface §3](Wall-Offset-Inverse-Hypersurface.md)
applies unchanged. It needs $k\ge6$, enough slots and
$n-6q\ge k+2$, all satisfied in the stated ranges.
Use real rational maps near the identity on the selected
slopes. Again the real chart meets the generic open.
The targets are affine-invariant by postcomposition.
This proves the existence hypotheses in §§3–4 for both
applications, including mixed signatures.

**Acquisition accounting.** Given the polynomial $f$, use
field operations modulo $f$ for the iterates and the
characteristic polynomial. Check distinctness by its
discriminant. Once the chosen scalar is available, invert
the power basis $1,z,\ldots,z^{n-1}$ to obtain $X=B(z)$.
On the direct hypersurface the two interpolation rows
recover the same pencil coordinate $T$ and a polynomial
$h$ of degree $n-3$ with $y=h(z)$ and $\chi_y\mid F_T$,
where $F_T$ is the offset product. Invert once more to
express $z$ in $y$. On the inverse hypersurface the
recovered rational function already gives $z$ in $y$.
The real slopes are read by the signed guarded offsets
and two intersections of [Projective offsets §2](Wall-Projective-Offsets.md)
under [the actual constructors](../../Pptc/Defs.lean).
Apply the two changes by field operations. No elliptic
logarithm, elliptic division or arbitrary rational graph
is a drawing step. The tori were used to prove existence.

For effective algebraic inputs one can enumerate depths,
rational choices and isolating intervals, testing (1),
the regular opens and the recovered identities by real
algebra. In particular the existence proof uses no
unknown input roots as available settings. If $F\subseteq P$
and the one selected scalar belongs to $P$, every real
root belongs to $P$, giving $P_{\mathrm{Alg}}$ for
algebraic outputs. This implication uses the full toolkit.
Neither $M$ nor $M_8$ is addressed.

## 6. A mixed-signature crossing [exact, interval]

Run the [python-flint replay](scripts/WALL_iterated_preliminary.py)
from the repository root.

~~~text
python notes/algebraic/scripts/WALL_iterated_preliminary.py
~~~

The prescribed input is
\[
               (X^2+4)\prod_{\ell=1}^9(X-2\ell)-2 .
\]
It is Eisenstein at two. Separate complex disk Newton
inclusions give nine real roots and one conjugate pair.
Order them near $2,4,\ldots,18,2i,-2i$. Take $c=1/20$,
$b=0$, $j=2$ in (2). The five centres are $0,2,4,-2,-4$,
all squared heights are one, and the weights are
$(1,1/8,1/16,1/32,T)$. Keep the first sign positive.
Encode the other four signs from most to least significant
bit with zero meaning negative. The chosen row indices are
\[
                 1,3,0,9,5,7,10,13,4,3,3 .
\]
Use principal square roots, checking that their arguments
avoid the cut. The optional search only picks initial guesses.
In the proof the decimal guesses are refined and then
certified by 1024-bit complex ball arithmetic.

In the 13 unknowns $a,T,y_1,\ldots,y_{11}$ impose all 11
signed equations $H_i(y_i,T)=0$ and
\[
   M_l=\sum_i \frac{z_i^l y_i}{\prod_{h\ne i}(z_i-z_h)}=0,
                           \qquad l=0,1 .
\]
These two rows say exactly that interpolation of $z_i\mapsto
y_i$ has degree at most eight. After implicit differentiation
of the signed equations the determinant of the two rows
with respect to $(a,T)$ is enclosed in
$433411.957\pm0.000314$. The fixed-inverse Newton map on
the complex polydisk of max radius $10^{-86}$ has centre
step below $3.24\cdot10^{-218}$ and derivative norm below
$2.97\cdot10^{-81}$. Thus it has a unique fixed point there.
The preconditioner is invertible by the derivative bound.
Conjugation with the final two slots exchanged preserves the
disk and the zero set, so $a,T$ are real. In particular
\[
           a\simeq1.5554812833111267,\qquad
           T\simeq0.017451468611744357 .
\]

The three polynomials $\chi_X,\chi_z,\chi_y$ all have
support $0,\ldots,11$. The change $z\mapsto y$ has
degree exactly eight and both interpolants back to $X$
have degree ten. The derivative of each signed sum is
nonzero. The test therefore reaches the signed-cut endpoint
given the exact settings. As a singular control, a translation
**after** the two iterations would replace the rows by
$M_0,M_1+uM_0$. Its derivative vanishes at a match. The
replay checks consistency with that identity.

This is a local check of a single pencil and signature.
It certifies no global uniqueness for these particular
metrics, no computation of the full implicit $\Phi$, and
no constructibility of the shift or weight. Generic recovery
in §5 uses the earlier paper arguments. All the uniform
results here await independent audit.

## 7. Remaining arithmetic problem

The rational preliminary in (3) can place the input in an
open set on which a real root of one *fixed* equation in
$\lambda$ exists and is simple. Its coefficients still vary
with the input. To finish this route, one needs an available
root of that equation for some rational preparation. For
example a factor of degree at most ten carrying a good real
root would suffice by [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean)
[Lean]. Real approximation alone supplies no such factor.
An arithmetic specialization argument must keep all the
transformed coefficients in the same input algebra. Choosing
arbitrary nearby coefficients loses the inverse to $X$.
