# Acquiring the root with one fewer square

2026-12-20 · Codex (GPT-6) · Front 4 · full $P$ only · [proof-review]

**What improves.** With lower degrees available, the old $n-2$
square threshold drops to $n-3$ for every even $n$, and for odd
$n$ whenever a coefficient gcd has degree below $n$. This happens
before the intended root has been drawn. The input-only change in
§3 supplies one of the squares. It leaves $n-4$ to find together.
No previously missing field is claimed solved.

## 0. Relevance gate

[Rational Generators](Wall-Rational-Generators.md) recovers a
generator when a restricted presentation already exists. Its
examples start with the desired crossing. They do not show that
previously available numbers produce a suitable presentation of
an arbitrary field. Here the starting point is a presented algebra
with no assumed sine representation. This concerns the general
certificate in [PLAN-wall](PLAN-wall.md) §0.3.

**Uniform test.** Can we acquire a real slope $s$ of degree $n$ with
$n-3$ square forms using one equation of degree **below** $n$ and
offsets? [Certificate](Wall-Offset-Certificate.md) Theorem P uses
$n-2$. The earlier [two-squares](../imports/codex-2026-12/workspaces/2026-12-12_can/outputs/two-squares.md)
§5 uses six and two auxiliary rank hypotheses in degree nine.
We allow the pole of a cubic Bézier base and the direction of the
intersecting line to vary independently. Test the bidegree, the
behaviour at a conjugate pole, and recovery at a singular output.
If the determinant has a real direction for an available pole,
the resulting kernel actually draws $s$. A sign change carried
entirely by inaccessible poles would defeat the odd-degree argument.
The computational checks below test these proof steps symbolically.
Do not generate another polynomial by expanding a known crossing.

## 1. A lower-degree construction [proof-review]

Let $F\subseteq P$ contain the constants and be closed under positive
square roots, let $K=F(s)\subset\mathbb R$ have degree $n\ge9$,
and let $f$ be its monic minimal polynomial. All calculations before
the drawing are in the presented algebra $F[T]/f$. If a change of
generator has been made, retain the inverse polynomial by linear algebra.
Suppose we have $n-3$ distinct monic positive definite quadratics
$Q_j(t)=(t-p_j)^2+q_j^2$ over $F$ with $\rho_j^2=Q_j(s)$ in $K$.
These are algebra elements, not evaluations at a known real root.

For the degree descent suppose real roots over $F$ of degree
$\le n-1$ are available in $P$. This is automatic at $n=9$ by the
[octic rule](../../Pptc/Octic/Main.lean) and in a least-degree
counterexample over $F=P$. Otherwise the construction explicitly
identifies the smaller equation to solve. No unrestricted degree
rule is being assumed inside the toolkit.

Write $h_j(s)=\rho_j$, $h'_j(s)=(s-p_j)/\rho_j$ and
$D_ch(t)=(t-c)h'(t)-h(t)$. Homogenize each $D_c$ to degree one
in the line direction, using $-h'$ at $c=\infty$. Put
$g_m(t)=(t-z)^{-m}$ for $m=1,2$. In any fixed $F$-basis set
$$
 \Delta(c,z)=f(z)^3\det_K[1,D_ch_1,\ldots,D_ch_{n-3},D_cg_1,D_cg_2].
 \tag{1}
$$
Here the determinant has $n$ column vectors over $F$, evaluated in
$K$ at $s$. The symbol $\det_K$ does not mean a determinant with
scalar entries in $K$.

**Theorem A.** A real projective zero in $c$ at any finite $z\in F$
gives $s\in P$. In particular this works unconditionally under the
stated degree descent for **even** $n$. For odd $n$ it works unless
all the exceptional conditions in §2 hold.

**Proof.** Degree in the direction is $n-1$ homogeneously, so even
$n$ suffices by oddness, including the possibility of an identically
zero equation. At a zero take a nonzero column relation over $F(c)$,
including for a rank drop larger than one. As the determinant is
formed before the extension, the relation holds in $K\otimes_F F(c)$
and at the selected embedding even if the tensor product splits.

With the resulting coefficients the support function is
$H=A g_1+B g_2+\sum d_j h_j$ up to a translation. Draw the arc
$(H',tH'-H)$ and intersect it with the specified line
$Y-cX=\text{constant}$ (vertical at infinity). Indeed, putting
$u=1/(t-z)$, its base is the cubic pair
$$
 X=-Au^2-2Bu^3,\qquad Y=zX-2Au-3Bu^2.
$$
On a small rational interval about the target, $u$ has endpoints
in $F$. The base, if nonzero, is regular there unless
$2A(s-z)+6B=0$, in which case $s$ is already available. Each
square term adds the ellipse displacement of
[Ampleness §1](Wall-Offset-Ampleness.md), with the sign giving the
chosen branch. Only finitely many signs and isolating intervals
are required. They can be selected by exact real algebraic sign
tests. Start with the large guard circle if the base vanishes,
or add it before the ellipse terms otherwise. Choose its radius so
the first coordinate derivatives stay positive on all guarded arcs,
and subtract it in a last offset. The base when present is already a
whole Bézier arc. All subsequent offsets are of whole regular arcs.

The line equation is isolated. Distinct $Q_j$ have disjoint simple
branch pairs, so flipping the individual radicals in the field of
germs forces every $d_j=0$ in any identity. The numerator of
$D_c h_j$ is never identically zero for a projective direction.
The remaining rational expression cannot be constant for a nonzero
base since its derivative is $(t-c)H''$ or $-H''$.
Recover the slope even at a singular final point by intersecting the
guarded penultimate arc with the circle about the crossing of radius
equal to the guard radius, exactly as in Ampleness Lemma 1.
An interval of such intersections would make the last arc constant
there. The normal displacement gives $s$ by a ratio of coordinates.
This removes the derivative-rank and primitive-abscissa tests.
The legal operations are the [engine inventory](ledger/FRONTS/engines-and-ppt-primitives.md)
§1 and [Defs](../../Pptc/Defs.lean) (cubic Bézier, affine maps,
ellipse, offset, restriction and isolated intersection). The endpoint
is geometric. The auxiliary polynomial is (1) in $c$.
$\square$

## 2. The only remaining obstruction to the line argument [proof-review]

**Theorem B.** For odd $n$ under the same degree descent, if $s\notin P$
then (1) is nonzero and must satisfy all of the following.

1. The homogeneous content $J(z)$ of $\Delta$ in the pole variable
   (the gcd of the coefficients in the direction) has odd degree
   $h$ in $[n,2n-9]$. It has exactly one irreducible factor with a
   real zero, with multiplicity one.
2. Up to global sign the primitive quotient $B(c,z)=\Delta(c,z)/J(z)$
   is nonnegative on real projective pairs. On the diagonal
   $B(z,z)=f(z)^2 L(z)$ homogeneously, with $L$ nonzero of even
   degree $2n-9-h\le n-9$ and with no real zero.
3. In particular **content of degree below $n$ suffices for
   acquisition**, without any rank condition. One need not identify
   a conjugate of the input or compute a minor in that field. The
   signs and the exceptional factor tests apply to the entire input.

**Proof.** In split coordinates let $t_i$ be the $n$ roots of $f$.
The last two columns of (1) are
$$
 v_i=-2/(t_i-z)+(c-z)/(t_i-z)^2,\qquad
 w_i=-3/(t_i-z)^2+2(c-z)/(t_i-z)^3=\partial_z v_i .
$$
No term in the determinant uses the same row twice, so clearing
the row poles costs $f(z)^3$. Modulo the constant column,
$$
 v_i=(2ct_i-t_i^2)z^{-3}+(3ct_i^2-2t_i^3)z^{-4}+O(z^{-5}).
$$
The determinant of the last two columns thus starts at order at
least eight in $1/z$ by alternating multilinearity. Homogenize
$\Delta$ to bidegree $(n-1,3n-8)$. At $z=\infty$ the two columns
are, up to sign and nonzero factors, $D_c t^2,D_c t^3$.
Their base is $(2At+3Bt^2,At^2+2Bt^3)$, again a cubic with at
most one possible regularity exception already in the constants.
Thus Theorem A also works at that pole. No factor of $J$ with a
real root of degree below $n$ is possible under nonacquisition:
the root could itself be used as pole, with any direction, since
the equation would vanish identically there. If necessary use the
same tensor-product argument as in §1.

Over the real projective line the primitive quotient cannot vanish
identically as a polynomial in $c$ at **any** $z$, by the gcd
property. At each fixed real $z$, it cannot take both signs in $c$.
Such signs would persist for nearby rational poles outside $J=0$,
giving a real direction and hence acquisition by Theorem A.
Consequently $B$ has a consistent sign as $z$ moves on the unit
circle: the two sets where some $c$ gives a positive or negative
value are disjoint open sets covering that connected circle.
In particular the degree in $z$ of $B$ is even, so $h$ is odd.
Here $n-1$ is even. Odd degree forces a real zero of $J$, so $h\ge n$.

At a finite pole $z=t_i$ scaling row $i$ by $(t_i-z)^3$ leaves
only the last entry, proportional to $c-t_i$. Hence
$\Delta(t_i,t_i)=0$. To conclude the same for $B$ even if $f$
divides $J$, look at the *whole diagonal*. Before division by $J$,
$$
 \Delta(z,z)=6 f(z)^3
     \det_K[1,D_z h_j,(s-z)^{-1},(s-z)^{-2}].
 \tag{2}
$$
The diagonal has a factor $f$. If $f\nmid J$, the primitive
diagonal therefore vanishes at the real root $s$, and by its
constant sign has a double zero there.

**When $f\mid J$ an additional argument is needed.** Set
$c=t_i+\delta$, $z=t_i+e$ at the real slot $t_i=s$.
Up to a unit, after multiplication of its row by $e^3$ the last
two entries are $e(\delta+e),-2\delta-e$.
Let $M(c,z)$ denote the complementary determinant with the $v$
column on the other rows. The coefficient of $e^0$ in the full
determinant is, up to sign, $2\delta M(c,s)$. Divisibility by
$f(z)$ implies $M(c,s)=0$ identically. Its derivative $M_z$
is the complementary determinant with $w$ in place of $v$.
The determinant thus has order at least two at $(s,s)$.
The factor $f$ can occur in $J$ at most twice by the total pole
degree. If it occurred twice, odd degree would require another
odd-degree real factor of degree at least $n$ (including a possible
third copy), exceeding $3n-8$. Thus $B(s,s)=0$ also in this case
and the constant sign again gives at least a double diagonal zero.

The primitive diagonal is not identically zero, as a rational pole
with $c=z$ would then suffice. By irreducibility and separability
the double zero gives $f^2\mid B(z,z)$ over $F$. Its degree leaves
$2n-9-h\ge0$ after division. This forces $h\le2n-9$, so only one
real-rooted irreducible factor in the sense of **having** a real
zero can occur in $J$. The residual $L$ has no real zero: its degree
is less than $n$, so such a zero would be an available pole and
direction simultaneously. This proves the theorem. $\square$

**Finding the pole.** When the content has degree below $n$, check
first for available real zeros of the content, including infinity.
If there are none, the primitive quotient has odd pole degree.
It must then take opposite signs at two directions at some pole,
by the connected-circle argument. Enumeration of rational poles and
pairs of rational directions finds a sign change. Solve just the
degree-$\le n-1$ equation in the line direction there. This procedure
uses only coefficient arithmetic and the specified lower-degree
readout. It never asks for $s$ in order to find the pole.

## 3. Starting with any input [proof-review]

Here is a concrete starting generator for this method. It uses the
one-form parametrization of [Y1a §3](Y1a.md). Let $x$ be the class
of the input variable in a degree-$n$ separable algebra. Take
$u=x+r$ with $r$ an integer, and put
$$
 s=(u-u^{-1})/2,\qquad \rho_1=(u+u^{-1})/2,\qquad
 s^2+1=\rho_1^2 .
$$
Require $u$ a unit and $1,s,\ldots,s^{n-1}$ independent. The first
$1+n+2\binom n2$ distinct integer trials suffice. In split coordinates
the only forbidden values make some $x_i+r=0$ or
$(x_i+r)(x_j+r)=-1$ for $i\ne j$. The tests use just an inverse and
a determinant in the input algebra. Retain $x$ as a polynomial in
$s$ by solving in that basis. Thus the unavailable original root is
recovered once its new slope has been drawn. For a real coefficient
field and a totally real input, positive $u$ in all slots even gives
an order-preserving change. A rational root bound supplies such an $r$.

The first square is known machinery. The new part is what one can
do with **one fewer** further square than the constant-direction
argument. For proposed $p,q$ over a previously reached number field,
factor $Z^2-((s-p)^2+q^2)$ over the presented field to test a
candidate exactly. This is a search for a polynomial representative
of a square root in that field. It never grants the real evaluation
of this polynomial. The method still lacks a way to supply all the
remaining $n-4$ distinct forms at this **same** slope. One may also
start with any other generator meeting the tests.

The construction in Theorem A and the small-content sufficiency in
Theorem B work over a finite earlier number field containing the
displayed constants, without needing square-root closure of that
field. Any square roots in the affine drawing are taken inside $P$.
Irreducibility is used for the detailed exceptional-factor description,
not for the line crossing. When applying this to induction on degree
over $P$, a nontrivial factorization of the input already suffices
by the lower-degree hypothesis.

## 4. Exact checks and use

[WALL_moving_line.py](scripts/WALL_moving_line.py) [exact] computes
(1) directly from rational coefficients. With $t$ the input variable,
write $U=(f(t)-f(z))/(t-z)$. Then in the quotient
$$
 (s-z)^{-1}=-U/f(z),\qquad
 V=f(z)^2 v=2f(z)U+(c-z)(Uf'(z)-U_z f(z)).
$$
Replacing the last two columns by $V,V_z$ multiplies the raw
determinant by $f(z)^4$. Divide the resulting polynomial by $f(z)$
to get (1). For finite $z$ off the input, if the last two kernel
entries of the cleared matrix are $l,m$, use base coefficients
$A=l f(z)^2+2m f(z)f'(z)$ and $B=m f(z)^2$.

Run the script with Python and SymPy. The self-test checked the
derivative, the conjugate-pole limit, the diagonal and the first
Laurent terms at infinity, the cubic coordinates and the column
transformation. It independently compared the determinant with
literal quotient inverses on a split algebra and rejected a false
square. The split algebra tests formulas only. No number-field
success or genericity of the gcd is inferred from it.

The callable function is
`moving_line(f, [(p, q, rho), ...])`, with polynomial expressions
in the script's symbol `t` and rational $q>0$. It returns the
determinant, its finite content and infinity order as a pair, and
the cleared matrix. Zero determinant is signalled by `None` for
the content. Add the degree of the finite content to the infinity
order for $h$. The routine checks supplied squares. It does not
search for them or assume that every real algebraic line direction
is already reachable.
