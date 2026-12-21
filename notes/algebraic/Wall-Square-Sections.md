# Split squares on both sides of the offset problem

2026-12-20 · Codex (GPT-6) · Front 4 · Full $P$ only · [proof-review]

**Result.** The ellipse test in §2 draws all roots of totally real
symmetric polynomials of degree $k2^k$ from a quadratic relation
although *every* linear test on the listed radicals and reciprocals
fails. For the fixed shifts of §3 the input is just the polynomial.
[The 64-root replay](scripts/WALL_square_sections_out.json) is in §6.
Tilting the ellipse gives products of **three** different radicals
in the recovered relation. §8 certifies [128 real crossings](scripts/WALL_square_tilt_out.json)
where even the entire subspace with at most two indices is injective.

**Connection to arbitrary input.** §4 starts from any totally real
polynomial and constructs auxiliary polynomials with exactly the same
degree and prescribed squares. Acquiring enough of their roots would
solve the input. Their unique relation uses all $k$ radicals in one
term, outside this ellipse test. The reduction increases degree very
sharply. The auxiliary acquisition and real closedness remain open.

## 0. Relevance gate and experiments

[PLAN-wall §0.3](PLAN-wall.md) asks for a way to get from an arbitrary
totally real input to a drawing. [Reciprocal Sections](Wall-Reciprocal-Sections.md)
(RS) gets from a linear relation to the roots.
[Reciprocal Extensions](Wall-Reciprocal-Extensions.md) §3 explains why
taking generic steps in succession does not by itself target a given field.

**Positive test.** Fix distinct positive rational shifts $b_1,\ldots,b_k$.
Try to draw all the roots of irreducible degree $N=k2^k$ inputs for which
$w_i^2=x+b_i$ in the root field, even though **no linear relation** among
$1,w_i,1/w_i$ is possible. Cross the two coordinates of one guarded tower
with a conic. The test fails if one cannot recover the weights, if the
abscissa does not give the full degree, or if the two horizontal cuts
cannot deform to a totally real symmetric family. Success gives a
coefficient test and an unconditional drawing in unbounded degrees.

**Test from arbitrary input.** For every totally real $f$ of degree $D$,
try to construct auxiliary inputs of precisely this degree and these same
prescribed shifts at $k=2^{D-1}$. A root should give an actual square
certificate for $f$ over its own field. Require all conjugates real, group
$S_N$, and disjointness from any fixed finite extension. Failure would
leave a mismatch in the degrees, the square conditions, or the arithmetic
of the auxiliary. Success would put a class sufficient for the wall and
a drawn subclass in the same explicit linear algebra problem. It would
not by itself supply the conic. Check that missing step too.

**Proof design before computation.** On the split square cover, the second
coordinate $Y=\sum a_i/w_i$ has simple poles over $-b_i$. The squared first
coordinate is $U=x(\sum a_i/(b_iw_i))^2$. The ratio $U/Y^2$ separates
the groups of poles, and the coefficient of $Y$ left after subtracting
the leading term separates individual poles. Thus a general plane cut of
$[1:Y:Y^2:U]$ should be symmetric of degree twice the reciprocal degree.
For the auxiliary, add $D$ conjugate square roots $v_j^2=x-\alpha_j$ and
use a general **ordinary** hyperplane in all the radicals. Its only poles
are simple poles at infinity, giving degree $2^{k+D-1}=N$. The two
families can be compared by computing the entire kernel of functions
with at most double poles over $-b_i$. The script
[scripts/WALL_square_sections.py](scripts/WALL_square_sections.py)
must check the predicted ranks on both, recover the drawing from the
first input without its weights, and verify the witness in the second
input without evaluating a target root. A small control tests the proof
steps, never an inference to larger degrees.

## 1. One test on a specified list of shifts [proof-review]

For $k\ge 2$ write
$$
 N=k2^k,\quad P_b(X)=\prod_{i=1}^k(X+b_i),\qquad
 B:\quad w_i^2=x+b_i .
$$
Take the smooth projective model of $B$. For a test polynomial
$g\in\mathbb Q[X]$ irreducible of degree $N$ with all roots positive,
put $K=\mathbb Q[X]/g$ and denote the class of $X$ by $x$.
Require $x+b_i$ to be squares in $K$. Compute one $w_i$ for each.
For instance factor $g(T^2-b_i)$. Any square root generates $K$
since its square recovers $x+b_i$. Its degree-$N$ factor
$A(T^2)+T C(T^2)$ gives $w_i=-A(x+b_i)/C(x+b_i)$.
The denominator is nonzero by degree and irreducibility.
The two choices just change signs. This requires rational polynomial
factorization, without evaluating a root.

Let $E_i$ be the reduced divisor over $-b_i$, $E=\sum E_i$, and $I$
the reduced divisor over infinity. All have rational definitions.
Distinct simple zeros prove independence of the square classes, so
$B$ is geometrically integral of covering degree $2^k$. At a finite
branch value just one radical ramifies. At infinity take a square
root of $1/x$ as local parameter, with the other signs specified by
ratios of the radicals. Thus every $E_i$ and $I$ has degree $2^{k-1}$,
$\operatorname{div}(w_i)=E_i-I$ and
$\operatorname{div}(P_b)=2E-2kI$.

**Proposition 1.** Evaluate functions on $B$ at the specified point
in $K$. The columns $1,w_i,1/w_i$ are independent over $\mathbb Q$.
The kernel on $L(2E)$ has dimension at most one. A basis to use for
this latter calculation is
$$
 \frac{x^j w_S}{P_b(x)},\qquad
 w_S=\prod_{i\in S}w_i,\qquad 2j+|S|\le 2k,\qquad j\ge0 .       \tag{1}
$$
When there is a relation, write it as $H/P_b$. The polynomial in
the radicals $H$ is unique up to scalar. Its zeros on the affine
curve are precisely the $N$ conjugate points.

**Proof.** Independence as functions follows by sign characters and
$w_i^2=x+b_i$. Their joint poles are bounded by $E+I$, of degree
$(k+1)2^{k-1}<N$. A relation at the point would vanish at $N$
distinct conjugates. For $2E$ the degree is exactly $N$. A nonzero
relation must exhaust the poles and zeros, so two have constant ratio.
Multiplying by $P_b$ gives functions with poles bounded by $2kI$.
The finite affine cover is smooth by its Jacobian, and its ring
is free on the $w_S$ over $\mathbb Q[x]$. Each sign projection
preserves the pole bound. In one character the pole order is twice
the polynomial degree plus $|S|$, giving (1). This also proves the
claim about the affine zeros. $\square$

The **pair test** uses just the following $k^2+k+1$ functions
inside $L(2E)$, with $z_i=1/w_i$.
$$
        1,\quad z_i,\quad z_i^2,\quad z_i z_j,\quad
                     x z_i z_j\quad(i<j).                     \tag{2}
$$
They are independent as functions by distinct characters and partial
fractions for $1,z_i^2$. We also use the largest size $|S|$ occurring
in (1) with nonzero coefficient. This is unchanged by the choice
of signs. Any relation from (2) has size at most two.

## 2. From the coefficients to an ellipse [proof-review]

**Theorem 2.** Suppose the kernel on (2) is nonzero and has the
following form, with $a_i\ne0$, $A,B_0>0$, and $C^2>4B_0D_0$.
$$
 T=D_0+C Y+B_0Y^2+A U,\qquad
 Y=\sum_i a_i z_i,\qquad U=x\left(\sum_i a_i z_i/b_i\right)^2. \tag{3}
$$
For $C\ne0$ the test and all the data are recovered by rational
arithmetic after obtaining the $w_i$. All real roots of $g$ are in
$P$. If the data of (3) are supplied directly, the drawing also works
for $C=0$.

*Recovering the data.* Pick a nonzero kernel vector. Its coefficients
$l_i$ at $z_i$ are $C a_i$. Use $l_i$ themselves as the weights,
so the new linear coefficient is one. The coefficients $d_i$ at
$z_i^2$ then satisfy
$$
 d_i/l_i^2=\beta-\delta/b_i,\qquad
 D_{\rm raw}=D+\delta\sum_i l_i^2/b_i^2 .
$$
Here $\beta,\delta$ are the new quadratic coefficients, $D_{\rm raw}$
the entry at 1, and $D$ the actual constant of the conic.
Indeed $x z_i^2=1-b_i z_i^2$. Two diagonals determine $\beta,\delta$.
Check the other diagonals and the coefficient pairs
$2l_il_j(\beta,\delta/(b_ib_j))$ for every $i<j$. Check the ellipse
conditions after a possible overall sign change. This is a necessary
and sufficient test for (3) with the stated nonvanishings. It
allows any normalization of the kernel vector.

*Drawing.* For a positive root put $t=\sqrt x$ in the analysis of the
curve. For each possible choice of signs draw
$$
 Z(t)=(X_0,Y)=
 \left(-t\sum_i\frac{a_i}{b_i w_i},\
                   \sum_i\frac{a_i}{w_i}\right),\qquad
 w_i=\pm\sqrt{t^2+b_i}.
$$
The chosen signs specify offset distances, so evaluating $t$ is
unnecessary. This is the guarded construction of
[RS §1](Wall-Reciprocal-Sections.md), with $q_i=\sqrt{b_i}$.
Start on $R(t,-1)/\sqrt{1+t^2}$, scale vertically by $1/q_i$,
offset, and undo the scaling. This adds a signed multiple
$-a_i/b_i$ of $(t,-b_i)/\sqrt{t^2+b_i}$, incorporating the sign
of $w_i$ into $a_i$. Over a compact interval $0<u\le t\le v$,
$R>(1+v^2)^{3/2}\sum |a_i|/b_i^{3/2}$ ensures strictly increasing
first coordinate on all guarded inputs. Subtract the guard by a
last offset. Intersect with the ellipse
$$
               A X_0^2+B_0(Y+C/(2B_0))^2=C^2/(4B_0)-D_0 .
$$
This uses both coordinates of the **same** arc. It is the conic
partner of [R2 §0](R2.md) with a recovered equation. The verified
primitives are in [the inventory §1](ledger/FRONTS/engines-and-ppt-primitives.md)
and [Defs](../../Pptc/Defs.lean) (ellipse, scaling, restriction,
whole regular offsets, isolated intersections and field operations).

The equation is isolated because $T$ is a nonzero function by (2)
and has only the indicated zeros. Rational windows around the
desired parameter suffice. They crop the *starting circle* by its
endpoint abscissae. In the case of a singular crossing recover $t$
as in [Ampleness §1](Wall-Offset-Ampleness.md). Cross the guarded
penultimate arc $W$ with the circle of radius $R$ centred at the
drawn point $D_*=Z(t)$. A nonisolated intersection there would force
$W-D_*$ to be normal to the arc throughout a neighbourhood, hence
$W-D_*=R(t,-1)/\sqrt{1+t^2}$ by continuity. This makes $Z$ constant
there, impossible. A small rational crop isolates the point on the
embedded guarded arc. Read $t=-(W_x-D_{*,x})/(W_y-D_{*,y})$, then
$x=t^2$. No sparse characteristic polynomial is asserted. The
endpoint equation is the drawn ellipse itself. $\square$

**One crossing when the group is $S_N$.** The ordinate $Y$ cannot be
rational in $K$, since $Y-c$ for constant $c$ has pole degree $N/2$
and is nonzero. The letter stabilizer is maximal. Hence $Y$ generates
$K$, and one expresses $x$ in its power basis before drawing.
An equivalent implementation takes the monic gcd with the cleared
equation for the measured ordinate in the variable $x$. The signs
encoded by the field elements match the crossing at each root by
Proposition 1. This eliminates the second circle in this case.

### Recovering a moved origin, including a centred ellipse

Even if the drawing used $x-\lambda$ in place of $x$, the origin
need not be specified for $k\ge3$. Replace $b_i$ in the expression
for $U$ by $b_i+\lambda$, leaving $w_i^2=x+b_i$ unchanged. Require
$b_i+\lambda>0$ and $x>\lambda$ at the desired roots. In (2)
write $n_{ij},m_{ij}$ for the entries at $z_i z_j,xz_i z_j$
and $u_i=a_i/(b_i+\lambda)$. Then
$$
 m_{ij}=2A u_i u_j,\qquad
 r_{ij}=n_{ij}/m_{ij}=(B_0/A)(b_i+\lambda)(b_j+\lambda)-\lambda .
$$
For each $i$ choose distinct $j,l$ different from $i$. The slope
$(r_{ij}-r_{il})/(b_j-b_l)$ is $\rho(b_i+\lambda)$ with
$\rho=B_0/A$. Two slopes determine $\rho$ and $\lambda$.
Normalize $u_1=1$, set $A=m_{12}m_{13}/(2m_{23})$ and
$u_j=m_{1j}/(2A)$ for $j>1$. Now
$a_i=(b_i+\lambda)u_i$ and $B_0=\rho A$. The linear coefficients
give $C$, possibly zero, and the actual constant is the raw
constant minus $A\sum u_i^2$. Verify the complete relation in
(2) and the inequalities. This recovers an equivalent presentation
by rational arithmetic, even with $C=0$. The same construction
uses $t=\sqrt{x-\lambda}$ and returns $x=\lambda+t^2$.

## 3. Totally real symmetric inputs for the ellipse [proof-review]

**Theorem 3.** Fix $b_i=6^{4(i-1)}$. In each $k\ge2$ there are
infinitely many inputs of Theorem 2 with group $S_N$, all roots
positive, with splitting fields linearly disjoint even successively
from a prescribed number field. The same is true at nearby distinct
rational shifts. Thus (3) supplies all the roots of unbounded
symmetric extensions with *no* linear relation on the indicated
square roots and their inverses.

**Proof.** Fix general rational weights. The map given by
$[1:Y:Y^2:U]$ has no base points as a system in $L(2E)$, since
$Y^2$ has double poles along all of $E$. There is no dependence
among the four functions by (2), or by the different limiting
ratios below. We check birationality, as a degree loss here would
invalidate the group conclusion.

At a point over $-b_i$, use $w_i$ as parameter. Put
$y_i=\sum_{j\ne i}a_j/w_j$, $h_i=\sum_{j\ne i}a_j/(b_j w_j)$.
In the field generated by $Y,U$ the following residues are visible.
$$
 \frac{U}{Y^2}\ \longrightarrow\ -\frac1{b_i},\qquad
 \frac{U+Y^2/b_i}{Y}\ \longrightarrow\
  2(y_i/b_i-h_i)=2\sum_{j\ne i}
           (1/b_i-1/b_j)\frac{a_j}{w_j}.                      \tag{4}
$$
In the second limit the remaining radicals have values
$\pm\sqrt{b_j-b_i}$. For each $i$ all $2^{k-1}$ signed sums are
different outside finitely many proper linear conditions on the
weights. If two places over poles of $Y$ lie over the same place
in the subfield, both residues agree, hence they are identical.
Every place above such a pole is a pole of $Y$, and all are simple,
so the ramification indices are one. Over algebraically closed
constants this gives degree one. The image thus has degree
$\deg 2E=N$.

A general hyperplane gives $N$ distinct points with distinct
$x$-values. Indeed pairs over a common $x$ vary in dimension one
and cost two independent hyperplane conditions where the map is
injective. Avoid the finitely many exceptions, branch and polar
points. By [Kadets, Proposition 1.1](https://arxiv.org/pdf/1809.07293#page=1)
sectional monodromy in characteristic zero gives $S_N$. This is
the group on the abscissae too. Concretely the polynomial is
$$
              g(X)=\prod_{\epsilon\in\{\pm1\}^k}
                        (P_b T)(X,\epsilon w) .               \tag{5}
$$
It is a rational polynomial. The factors are regular on the affine
cover, and for general coefficients no factor vanishes above a
branch point. At infinity $Y$ vanishes and $U$ is bounded, so each
factor grows as $X^k$ with nonzero leading coefficient for a general
cut. Thus (5) has degree $N$ without further division. Normalize
to monic if desired. For a simple zero the unique lift is defined
over the root field, since every automorphism fixing the abscissa
must preserve that lift. In particular $x+b_i$ are genuine squares
in that field.

*The real open set.* Take $a_i=6^{k+i-1}$ initially.
At $x=b_i$ the $i$th term has magnitude $6^{k-i+1}/\sqrt2$,
and all others together have magnitude at most
$(2/5)6^{k-i+1}$ by two geometric series. Thus on each sheet
the sign is that of its $i$th term, with magnitude $>1.8$.
At a sufficiently large positive endpoint all sums have magnitude
$<1/2$. Choose two levels $1$ and $3/2$. Between consecutive
knots (including the endpoint) exactly $2^{k-1}$ sheets switch
between above both and below both. Each gives two distinct
intersections of $(Y-1)(Y-3/2)+\eta U=0$ for sufficiently small
$\eta>0$. At the knots the product is positive, and at a point
where $Y=5/4$ it is negative even after the perturbation. The count
is $2k2^{k-1}=N$. The strict inequalities persist in an open box
of weights and hyperplanes. Choose rational weights there satisfying
(4), then take general hyperplanes in the box to separate all the
abscissae. These are genuine ellipses.

*Specialization used here and below.* Since the geometric group
is already $S_N$, the arithmetic group is the same and the
generic splitting field is regular. Adjoin the normal closure of
any fixed finite extension as constants. Hilbert irreducibility
applied to the compositum preserves the full direct product outside
a thin set. The rational parameters avoiding this set meet any
specified real open box by [Serre, §§3.3, 3.5, Theorem 3.5.3](https://indico.math.cnrs.fr/event/11410/attachments/4760/7351/SerreTopicsGaloisTheory.pdf#page=45)
and weak approximation in affine space. Repeating with the old
splitting fields included gives the claimed disjointness. $\square$

## 4. From any totally real input to the same degree and shifts [proof-review]

Here is a separate construction. Let $f\in\mathbb Q[T]$ be monic
separable totally real of degree $D\ge3$. A rational translation
by a root bound puts its roots $\alpha_j$ strictly below all the
$-b_i$. In fact any negative roots avoiding those points work.
Undo the translation at the end. Take
$$
                k=2^{D-1},\qquad N=k2^k=2^{k+D-1}.
$$
Any prescribed distinct positive rational $b_i$ work, including
the fixed list of §3. Let $J$ be any open interval in $(0,\infty)$.

**Theorem 4.** From $f$ and the shifts one can produce infinitely
many rational irreducible $g$ of degree $N$ with all roots in $J$,
group $S_N$ and splitting fields successively disjoint from any
prescribed finite extension, including the splitting field of $f$.
Each has the following properties over $K=\mathbb Q[x]=\mathbb Q[X]/g$.

1. All $x+b_i$ are squares in $K$. There is a certificate, computable
   by rational algebra,
   $$
                 v(T)^2=x-T\pmod{f(T)},\qquad v\in K[T].       \tag{6}
   $$
2. The kernel on (1) is one-dimensional. Its generator has a
   nonzero term with $S=\{1,\ldots,k\}$. In particular the entire
   pair test (2) is injective. This assertion refers to these
   shifts and this generator $x$.
3. One available root from each of $D$ different such polynomials
   suffices to draw every root of $f$. Alternatively all the roots
   of any one such polynomial suffice.

**Construction.** On $B$, add $v_j^2=x-\alpha_j$. This gives a
geometrically integral curve $B'$ over $\mathbb Q$. In rational
coordinates use the coefficients of $v(T)$ of degree $<D$ in (6).
Over the splitting field they are related to the $v_j$ by an
invertible Vandermonde matrix. The new branch points are distinct
from all the old ones. Impose the ordinary hyperplane
$$
 L=c+\sum_i a_i w_i,\qquad
 L+\operatorname{Tr}_{\mathbb Q[T]/f\,/\,\mathbb Q}(d(T)v(T))=0 ,
 \qquad d\in\mathbb Q[T]_{<D}.                              \tag{7}
$$
The trace is extended to the variable coefficient ring.
On the *split* curve $B$ form
$$
 H=\prod_{\tau\in\{\pm1\}^D}
      \left(L+\sum_j \tau_j d(\alpha_j)\sqrt{x-\alpha_j}\right),
 \qquad
 g(X)=\prod_{\epsilon\in\{\pm1\}^k} H(X,\epsilon w).           \tag{8}
$$
The first product is a polynomial in $L$ and the squares of the
hidden terms, invariant under permutations of the roots. One may
use symmetric polynomials in the roots or take the determinant
of multiplication by the left side of (7) in the finite algebra
(6) over $\mathbb Q(x,w_i)$. Hence (8) requires no real value
of an $\alpha_j$. In particular it does not require the elements
$d(\alpha_j)$ as drawing constants.

*Degree and reality.* On $B'$ the system generated by $1,w_i,v_j$
over splitting constants is base point free with simple poles
allowed precisely over infinity. It recovers every affine
coordinate. There are $2^{k+D-1}=N$ points at infinity. As in §3
the general hyperplane gives $N$ distinct abscissae with full
symmetric monodromy. The coefficients of $d$ supply all hyperplanes
in the hidden coordinates after base change. The degree of the
polynomial in (8) is exactly $N$ for a general choice, also seen
by counting $2^{k+D}$ factors of order $X^{1/2}$.

To put *all* the roots inside $J$, first choose
$x_0\in J$ and specialize the equation to $w_1-\sqrt{x_0+b_1}=0$.
The $2^{k+D-1}$ points have all other signs free. Each is real
and transverse since $x$ is unramified there and
$dw_1/dx=1/(2w_1)$. They persist as real points above $J$ under
small perturbations. Pick rational coefficients avoiding the
exceptional algebraic conditions and apply the specialization
argument of §3. The resulting abscissae are distinct. Uniqueness of
the point above each of them gives (6) and the split square roots
in $K$. One can compute the coordinates by solving (6), (7) and
$w_i^2=x+b_i$ in the finite algebra over $K$. Away from branch
points the algebra before (7) is étale, and the quotient by (7)
has dimension one. Row reduction suffices. Enumeration with exact
number field and real root tests also makes the existence choice
effective. No efficiency bound is implied.

*The relation.* Each term of $H$ has pole order at most $2^D=2k$
at infinity on $B$. Hence $H/P_b$ belongs to (1) and vanishes
at our point. It is nonzero as a function. Proposition 1 proves
uniqueness. With $d=0$ we have $H=(c+\sum_i a_i w_i)^{2k}$.
The coefficient of $c^k a_1\cdots a_k$ is
$(2k)!/k!$ times $w_1\cdots w_k$. Reduction by $w_i^2=x+b_i$
cannot cancel this monomial. Thus full support is a nonempty
open condition on the original parameters, imposed together with
the preceding ones. This proves item 2 since $k\ge4$.

*From the auxiliary roots back to the target.* Suppose the
distinct positive $x_1,\ldots,x_D$ have been obtained in $P$.
Use (6) in the $D$-dimensional algebra $P[T]/f$.
All $v_l$ are units, since every $\alpha_j$ is negative. Find
a dependence
$$
                e_0+\sum_{l=1}^D e_l/v_l(T)=0\pmod f .
$$
This is linear algebra over the actual available field. At every
$\alpha_j$ it gives a signed reciprocal equation for the positive
affine radicands $x_l-T$. Distinct shifts and the separate sign
changes in the function field exclude an identity. The zero is
isolated, so [RS Theorem 1](Wall-Reciprocal-Sections.md) draws it.
There is no assumption that $P$ is Galois stable or that the other
conjugates of one available root are available. $\square$

## 5. What is left in the arithmetic problem [proof-review]

**Corollary 5.** Fix once and for all the list $b_i=6^{4(i-1)}$,
and even fix a nonempty open interval $J\subset(0,\infty)$.
For $k=2^m$, $m\ge2$, consider irreducible rational polynomials
of degree $k2^k$ with group $S_{k2^k}$ and all roots in $J$.
Require all the $k$ split squares, a one-dimensional kernel in
(1), and a nonzero term involving the product of all $k$ radicals.
If every such polynomial has **one** root in $P$, then $P$ is real closed.

Indeed §4 provides $D$ different such polynomials for every totally
real input of degree $D\ge3$, with $m=D-1$. The smaller degrees
are already available. Thus $\mathbb Q^{\rm tr}\subseteq P$,
which suffices by [CLAIMS, S81.1 / S92.2](ledger/CLAIMS.md)
[proof-audited]. The converse is immediate. The same proof only
needs hits on $D$ distinct members from (8) for each input.
This is a consequence of the auxiliary construction, **not** a
claim to have reached any of those roots by (3).

**Size and scope.** At $D=9$ this choice is $k=256$, $N=2^{264}$.
It gives an existence argument of unbounded cost. Knowing that
the $x+b_i$ are squares needs no arithmetic guesses on these
auxiliaries, and no new finite field must be drawn to write (8).
But the explicit relation on the split curve is now a norm in
a linear combination of *ordinary* radicals. Although it is
obtained from a single trace hyperplane, it generally contains
terms of all character sizes. The nonvanishing proof in §4 works
with any subset in place of the full one. By uniqueness, looking
for different coefficients for the ellipse with these shifts,
even with a moved origin, cannot fix this. Other presentations,
additional curves or multiple steps are outside that conclusion.
The auxiliary has its own symmetric splitting field disjoint
from the target. The acquisition in §4 uses a further reciprocal
drawing and does not put the target inside that splitting field.

A first positive test is to draw a section with a product of
three distinct radicals, a coefficient readout and a proof that
the triple survives reduction. Section 8 does this on adding
one split square, with the original pole divisor pulled back.
The unbounded products of (8) remain open. The issue is how to
use their particular norm formula without having to draw the
$\alpha_j$ first.

## 6. Two exact controls with the same shifts [exact]

Run [WALL_square_sections.py](scripts/WALL_square_sections.py)
with Python 3, python-flint and SymPy, then run it with
`--read`. The latter passes only the 65 coefficients of the
first polynomial from [the saved file](scripts/WALL_square_sections_out.json)
to the recovery routine. The script uses the fixed shift rule
and the normalization of this control. It uses sign algebra and
Frobenius checks from [WALL_reciprocal_towers.py](scripts/WALL_reciprocal_towers.py).
The saved coefficients are in **increasing** order. No numerical
root approximations are used.

Here $k=4$, $b=(1,1296,1679616,2176782336)$ and $N=64$.
The three column counts from §1 are 9, 21 and 60.

| Control | $1,w_i,1/w_i$ rank | Pair rank | Full rank in (1) | Squarefree factor degrees at the indicated primes |
|---|---:|---:|---:|---|
| Ellipse | 9 | 20 | 59 | $701:(64)$, $61:(1,63)$, $173:(1,2,9,9,43)$ |
| Auxiliary | 9 | 21 | 59 | $47:(64)$, $1163:(1,63)$, $29:(2,31,31)$ |

In each row a full cycle gives transitivity, the long cycle in
a point stabilizer gives double transitivity, and an odd power of
the last permutation gives a transposition. Thus both groups are
$S_{64}$. The ranks use nonzero minors modulo $2^{61}-1$ as lower
bounds, with matching upper bounds from the explicit relations.
For the auxiliary, deleting the three columns with all four indices
leaves rank 57. This forces a four-index term. All four individual
squares were recovered by factoring the degree-128 substitutions
over the rationals and verified by clearing denominators modulo $g$.

**Ellipse.** Up to independent signs, the recovered weights and
partner in the original normalization are
$$
 a=(2592,15552,93312,559872),\qquad
 (Y-1)(Y-2)+X_0^2/60000000=0 .
$$
The mixed coefficients return $\lambda=0$ and $\rho=60000000$.
The constant-one, linear-one normalization gives
$\beta=2/9,\delta=1/270000000$. Short rational reconstruction
proposes the entries. The script checks the entire equation
over $\mathbb Q[x]/g$ and recreates the original primitive
polynomial exactly. The ordinate power basis has rank 64.

The saved drawing data include one guard radius and 64 choices
of signs and rational intervals in $x$. For an interval $[l,r]$
take the circle arc from $t=\sqrt l$ to $\sqrt r$, using the
signed weights and §2. The knot sequence consists of the four
$b_i$ followed by $(4\sum a_i)^2$. Exact square-root bounds
put $Y$ above 2 or below 1 at the selected endpoints, with
$5/4<Y<7/4$ at the intermediate cut. Throughout,
$X_0^2/60000000\le(\sum |a_i|/b_i)^2/60000000<3/16$.
This certifies one crossing in each of the 64 labelled windows.
There are no further zeros on these sheets since (5) is
squarefree of degree 64. To implement the readout without
constructing a large inverse matrix, keep $Y=y(x)/d(x)$ from
the recovery. For measured ordinate $y_*$ take the monic gcd
of $g$ with $y(X)-y_*d(X)$. Its root is the desired $x$.

**Auxiliary.** To test the conjugate block at a manageable size,
take $f(T)=(T+3)^3-4(T+3)+1$, $d(T)=1$ and
$L=-10^7+10^6w_1+3w_2+5w_3+7w_4$. This source has three
negative roots and discriminant 229, with group $S_3$.
Its own roots are already available. Its role here is to test
the production of (6), not to solve a new degree case.
The source and auxiliary splitting fields are disjoint. Their
discriminant characters differ at 1163, and the only possible
common nontrivial quotient is of order two.

Let $p,q,r$ be the elementary symmetric functions of the three
$x-\alpha_j$, so $r=f(x)$, $q=f'(x)$, $p=f''(x)/2$. The norm
in (8) and an explicit witness are
$$
 H=((L^2-p)^2-4q)^2-64rL^2,\quad
 e_2=(L^2-p)/2,\quad e_3=-((L^2-p)^2-4q)/(8L),\qquad
 v(T)=\frac{e_3-L(x-T)}{x-T+e_2}.
$$
Indeed the three signed radicals have sum $-L$ and elementary
functions $e_2,e_3$. In the root field the script checks the
nonzero denominators and
$$
 (e_3-Lz)^2-z(z+e_2)^2=-(z^3-pz^2+qz-r).
$$
The right side at $z=x-T$ vanishes modulo $f(T)$. This verifies
the certificate itself. Fix the positive sign for $w_1$ and
take all 64 signs for the other six radicals. The $10^6w_1-10^7$
term dominates their sum in magnitude with opposite signs at
90 and 110. Thus all 64 roots lie in $(90,110)$.

## 7. A smaller variation at the original RS degree [proof-review]

There is also a direct drawing when one reciprocal in the RS
linear equation is replaced by an ordinary radical. Order the
shifts with $b_1$ smallest. At any real solution with $x>-b_1$
consider
$$
 c+A w_1 + e/w_1+\sum_{i>1} a_i/w_i=0,\qquad w_i^2=x+b_i .
$$
Absorb the signs into the coefficients, take $t=1/\sqrt{x+b_1}$
and divide by $t$. The result is
$$
       A/t^2+c/t+e+\sum_{i>1}a_i/\sqrt{1+(b_i-b_1)t^2}=0 .
$$
The first two terms are the height of the cubic Bézier arc
$(2A/(3t^3)+c/(2t^2), A/t^2+c/t)$ in parameter $1/t$.
Its derivative points along $(1,t)$ up to scale. A zero of
that derivative has $2A+ct=0$ and is already available if the
base is nonzero. On a small regular interval add a sufficiently
large circle guard, the ellipse displacements for the remaining
terms and remove the guard as in §2. Cross at height $-e$.
If the base vanishes start with the guard. Every isolated real
solution is obtained, including at singular outputs by the
second circle.

For $e=0$ and the other weights nonzero this system has poles
$I+\sum_{i>1} E_i$, of degree $k2^{k-1}$. It recovers the affine
coordinates, so the same hyperplane argument as in §3 applies.
To see a totally real box, take $b_1=0$ and the other $k-1$
shifts and weights from the dominance argument in §3. Use $c=-1$
and initially $A=0$. At the $k-1$ knots the corresponding
reciprocal terms dominate. At a sufficiently large fixed final
knot the sum is negative. Choose $A>0$ small enough to preserve
these signs. At a still larger knot the sign is that of $w_1$.
Counting changes between the $k+1$ knots gives $k2^{k-1}$
positive points. This persists for nearby shifts including
small positive $b_1$. General sections separate the abscissae.

On these degree-$k2^{k-1}$ simple sections there is no simultaneous
pure RS relation on the same shifts. Such a relation would exhaust
$E$ as its poles. Dividing the mixed equation by it would then give
a function with divisor $E_1-I$, hence a multiple of $w_1$.
But the mixed equation divided by $w_1$ contains the independent
characters $1/(w_1w_i)$ for $i>1$. This verifies a change in
the class reached with a specified shift list. The conclusion
does not exclude a new list or a change of generator.

## 8. Three indices by tilting the ellipse [proof-review]

**Additional gate after §5.** Try its three-index target on a
split cover with one extra, specified square $s^2=x$. Keep the
pole divisor at $2E$ pulled back from $B$, with no poles allowed
above $x=0$. If an ellipse tilt can distinguish the two signs of
$s$, a section of exact degree $2N$ has a chance of using a
genuine triple while still giving a drawing. If the resultant
repeats, if its real count falls short, or if the relation can be
rewritten with pairs in this space, the proposed demonstration
fails. Check this by an exact norm, the full rank after deleting
higher products, and separated real windows. This changes the
number of squares and the degree together. Compare to (8) with
the same extra square.

Let $B^+$ be the new cover, let $X_0=-s\sum_i a_i z_i/b_i$,
and keep $Y$ as before. We now allow negative $s$ too, by
reflecting the first coordinate of the positive arc. Use
$$
 T^+=D_0+C Y+B_0Y^2+A X_0^2+F X_0Y,\qquad
 A,B_0>0,\quad 0<F^2<4AB_0 .                                \tag{9}
$$
Require a nonempty nondegenerate real ellipse and $C\ne0$.
This is an affine image of a circle by completing squares.

**Proposition 6.** For the same fixed shifts as §3 there are
infinitely many totally positive rational irreducible inputs
of degree $2N$ with group $S_{2N}$ and all $k+1$ squares in
their root field for which (9) draws all roots. The unique
relation for the pulled-back pole divisor requires three
indices and has no larger product. It and the drawing data
are recoverable from the coefficients.

**Proof.** At the poles the new map is unramified. The pulled-back
divisor has degree $2N$, so the proof of Proposition 1 applies
with the same $P_b$ and basis
$x^j s^\nu w_S/P_b$, $\nu\in\{0,1\}$, $2j+\nu+|S|\le2k$.
The part without $s$ in (9) is exactly (3), giving the same
reconstruction. In the odd part the coefficient at
$s z_i z_j$ for $i<j$ equals
$-F a_i a_j(1/b_i+1/b_j)$, which is nonzero. The other terms
are multiples of $s/(x+b_i)$. Thus the kernel recovers the
remaining coefficient by a ratio, followed by verification.
Multiplication by $P_b$ preserves the character of each term.
Uniqueness excludes any relation with at most two indices
in this pole space.

The system $[1:Y:Y^2:U:X_0Y]$ recovers the old function field
by (4) and then $s$ from its last coordinate. It has the full
pole divisor and no base points. The same sectional argument
therefore gives $S_{2N}$. Start in the real box of §3 and turn
on a small nonzero $F$. The strict signs persist for both signs
of $s$. A general cut separates their abscissae, and §3's
specialization gives the inputs. Recovery of $x$ from $Y$ still
works, since its pole degree is half the section degree.
For the auxiliary add the same $s$ and a free term $a_0s$ to
$L$ in (7). The hyperplane degree doubles and $H$ still has
pole bound $2k$ at infinity. The product of all $k+1$ radicals
occurs generically, by the coefficient of $c^{k-1}a_0\cdots a_k$.
Thus §4 also works for precisely these enlarged input conditions.
$\square$

**Tilted control [exact].** [The script](scripts/WALL_square_tilt.py)
adds $X_0Y/60000000$ to the ellipse equation of §6. It first
checks that zero tilt gives the *square* of the degree-64
polynomial. With tilt, the degree-128 polynomial has the following
squarefree factor degrees.
$$
 881:(128),\qquad1879:(1,127),\qquad
 71:(2,3,7,7,11,47,51).
$$
As in §6 this proves $S_{128}$. The five degree-256 substitutions
each recover a square root in the input field. The rank is 111
in 112 columns, and 65 in 65 columns after keeping only products
of at most two indices, **including all their allowed polynomial
multiples**. The same prime and proof of rank as in §6 apply.
Using the coefficients of this polynomial, the fixed list of
shifts and the same normalization as in §6 recovers the ellipse
scale and the tilt up to the permitted signs. Rebuilding the
entire norm checks this reading over the integers.

Use [these instructions](scripts/WALL_square_tilt_out.json)
with **both** first-coordinate reflections for every listed arc.
The script checks $Y>3$ or $Y<1/2$ at the outer endpoints, and
$5/4<Y<7/4$ at the inner ones. With $M=\sum_i|a_i|/b_i$ it
checks $M/60000000<1/10$ and $(M^2+2M)/60000000<3/16$.
These bounds keep the tilted equation positive at the outer
endpoints and negative at the inner ones, for both signs of $s$.
This gives 128 distinct roots by the degree and squarefreeness.
All three controls concern the algebra of the drawing, without
an execution of the strokes in PowerPoint or a Lean formalization.

## 9. Next positive step

An appropriate target for the higher products is **unbounded**
size in the unique relation, with the rational input generator
and pole space stated in advance. Changing which branch value is
infinity can change the count by one. Indeed the characters are
naturally even subsets of the branch values including infinity,
obtained by adding infinity to an odd subset. The distinction
between three and four labels alone should not be used to measure
further progress. The norm in (8) has a product of unbounded size
in this convention as well.

A more specific sufficient task is to attain **one** of the
hyperplane sections (7) with a real root in $P$, with the
coefficients free to choose for the supplied $f$. Repeat with
different abscissae as in §4. The large $k$ was chosen to match
the two degrees and identify the gap in the same linear system.
For this last task alone one can use fewer split terms. Neither
a density statement for freely chosen new targets nor an
iteration of generic symmetric fields supplies the required hit
for the fixed $f$.

