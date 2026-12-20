# Drawing real roots from reciprocal square roots

2026-12-20 · Codex (GPT-6) · Front 4 · Full $P$ · [proof-review]

**From the polynomial alone.** For $k\ge5$ a general member of
the $2k$-dimensional family (4) in degree $N=k2^{k-1}$ determines
its hidden shifts and squared weights up to permutation. If the
input has $N$ distinct real roots, the shifts are all real. Solving
one degree-$k$ equation supplies the inputs for an offset drawing
of every root. Theorem 4 in §6 proves this on a nonempty Zariski
open of the coefficient image. The full toolkit already supplies
the degree-$k$ step through $k=8$. For a direct example start with
[these 81 rational coefficients](scripts/WALL_reciprocal_input.json).
The fixed rule of §6.4 recovers an irreducible quintic and gives
all 80 roots of a totally real $S_{80}$ polynomial [exact].

**The drawing.** Given affine linear forms $L_i$ over $P$, with
as many variables and terms as desired, consider
$$
       w_i^2=L_i(x),\qquad w_i\ne0,\qquad
       \sum_i c_i/w_i=0,\qquad c_i\in P.                    \tag{1}
$$
With one free variable $x$, **every isolated real solution is in
$P$**, in all coordinates. With several variables the $P$-points
are dense on its smooth real hypersurface locus. We construct the points from the linear
forms and weights. There is no need to find square identities in a
target field.

In particular this gives the real-point conclusion of (MS-C)
on smooth complete intersection curves of unbounded gonality.
For $m\ge4$ square coordinates, the curves in §3 have degree
$(m-1)2^{m-3}$ and gonality at least $(m-1)2^{m-4}$. They admit
projections of degree $N=(m-1)2^{m-2}$ for which **all** real
fibres over $P$ are accessible. We produce such projections over
$\mathbb Q$ with geometric group $S_N$ and a totally real interval.
Their rational fibres give infinitely many linearly disjoint totally
real $S_N$ splitting fields inside $P$ for each $m$. See §4.

## 0. Mechanism and relevance gate

Target the positive direction of [PLAN-wall §1](PLAN-wall.md) and
[Wall-Sym §0](Wall-Sym.md). Find a uniform class of real curves for
which the membership test can be solved with a genuine high-degree
projection. Require all of the following.

1. From the equations alone, recover the root at an isolated solution,
   even at a tangency. Failure here loses the fibre assertion.
2. Prove density even for high-gonality smooth projective curves.
   A low-degree rational parametrization of every example would
   miss the intended test.
3. Obtain full symmetric, totally real specializations, with input
   sizes growing without bound. A construction that reached only
   one sign choice or produced only imprimitive equations would
   miss this part.

The idea is to use the **inverse** coordinates as a linear system
on the square cover. With the right change of parameter each inverse
coordinate is the height of a displacement from an ellipse offset,
up to a common factor. The drawing can then use a number of independent
terms that grows with the input. The [script](scripts/WALL_reciprocal_sections.py)
tests the drawing, the polynomial, and total reality and the group
in an exact control for the uniform proof. No instance is used to
infer the general theorem.

For an end-to-end test of the specialization argument, also verify
the projective Jacobian criterion and geometric monodromy on the
same drawn family. The test should include a curve of gonality
strictly above eight. Otherwise a low-degree pencil could already
account for the real-point conclusion on the particular control.
The first such case guaranteed by the bound in §3 uses $m=6$.
Failure of either check leaves the general proof in place but would
prevent claiming a fully specified symmetric cover for that control.

## 1. Drawing from the input equations [proof-review]

Let $P$ denote the algebraic part of the full toolkit. We only need
field operations, positive square roots, circles, axis scaling,
offsets, cropping, and isolated intersections. See
[the inventory](ledger/FRONTS/engines-and-ppt-primitives.md) §1,
[Defs](../../Pptc/Defs.lean) and the guard construction in
[Ampleness §1](Wall-Offset-Ampleness.md). Neither $M$ nor $M_8$
is assumed to support these operations.

**Theorem 1.** Suppose every $L_i(x)=a_i x+b_i$ is positive at
a real $x_*$ and
$$
                     \sum_i d_i/\sqrt{L_i(x_*)}=0            \tag{2}
$$
with $a_i,b_i,d_i\in P$. If the left side is not identically zero
near $x_*$, then $x_*\in P$. Repetitions, constants and arbitrary
signs are allowed.

**Proof.** Take rational $A<x_*<B$ so that every $L_i$ is strictly
positive on $[A,B]$. Make the substitution
$$
 x=\frac{A+Bt^2}{1+t^2},\qquad
 q_i^2=\frac{L_i(A)}{L_i(B)},\qquad
 \lambda_i=\frac{d_i}{\sqrt{L_i(B)}}.
$$
It is increasing for $0<t<\infty$. Dividing (2) by the common
positive factor $\sqrt{1+t^2}$ gives
$$
                  F(t)=\sum_i\frac{\lambda_i}{\sqrt{t^2+q_i^2}}=0.
                                                                  \tag{3}
$$
This step handles radicands of either slope simultaneously.
A constant radicand gives $q_i=1$. All drawing data are available
without $x_*$.

Set
$$
 N(t)=\frac{(t,-1)}{\sqrt{1+t^2}},\qquad
 H_q(t)=\frac{(t,-q^2)}{\sqrt{t^2+q^2}},\qquad
 Z(t)=-\sum_i\frac{\lambda_i}{q_i^2}H_{q_i}(t).
$$
Then $Z_y=F$ and $H'_q=q^2(1,t)/(t^2+q^2)^{3/2}$. The following
instructions construct the curve and extract the solution.

* Isolate the desired zero in a compact interval $[u,v]\subset(0,\infty)$
  with rational endpoints. Start with the arc $R N(t)$ of a circle.
  Cut it from the lower semicircle using the two endpoint abscissae.
  Take an integer
  $R>(1+v^2)^{3/2}\sum_i|\lambda_i|/q_i^3$.
  The first coordinate derivative stays strictly positive on every
  guarded partial sum. Thus every stroke being offset is an entire
  regular simple arc.
* To add $d H_q$, first scale the vertical coordinate by $1/q$.
  The tangent now points along $(1,t/q)$, so the left unit normal
  is $(-t,q)/\sqrt{t^2+q^2}$. Offset by $-d$, then scale back by $q$.
  This adds exactly $d H_q$. Use $d=-\lambda_i/q_i^2$ in turn.
  Retain the last guarded arc $W=R N+Z$. One final offset by $R$
  along its left normal gives $Z$.
* Cross $Z$ with the horizontal axis. Its vertical coordinate is
  (3), so the isolated zero gives the available point $D=Z(t_*)$.
  To read the unknown slope even if $Z'(t_*)=0$, cross $W$ with the
  circle of centre $D$ and radius $R$. This second intersection is
  isolated locally. Otherwise analyticity and differentiation of the
  squared distance give $W-D=R N$ near $t_*$, with the sign fixed at
  $t_*$. This would make $Z$ constant there, contrary to isolation.
  A rational rectangular crop around the desired intersection
  suffices since $W$ is an embedded compact arc. Finally read
  $t_*=-(W_x-D_x)/(W_y-D_y)$ and substitute for $x_*$.

There is no primitive here for adding arbitrary parametrized curves.
Signs of $w_i$ in (1) are absorbed in $d_i$. After the crossing all
the $w_i$ are obtained by ordinary signed square roots. $\square$

**How to select the windows.** For algebraic data, enumerate the
finitely many signs. On each chamber first combine proportional
radicands, using their positive constant ratios. Distinct nonconstant
linear factors have independent square classes by the valuations at
their zeros. Hence the identity test is simply whether all grouped
coefficients, including the constant, vanish. Otherwise multiply
the sum over all independent sign changes as in §2 and clear
denominators. This works also when the constant is zero, with
possible repeated factors. Isolate real roots by rational intervals
and check the signed conditions by real algebraic sign determination.
This specifies $A,B,u,v$ and the second crop using finite decisions
on input data. Root isolation in this description selects a crossing.
No isolated algebraic number is used as a drawing constant.

**Density in several variables.** Fix a sign chamber on the open
set $L_i>0$ and write $F(x)$ for the real analytic sum in (2).
At a real zero, if $F$ is identically zero nearby, rational
approximations of $x$ work. At a regular zero freeze all variables except
one with nonzero partial derivative. Arbitrarily close rational values
for the frozen variables give a nearby root by the implicit function
theorem, and Theorem 1 draws it. More generally the same argument
works wherever the zero set itself is locally a smooth hypersurface
by using a transverse coordinate, even if the equation is repeated.
We make no density claim for an isolated real singularity of a
higher-dimensional variety.

## 2. The polynomial and the field of the squares [proof-review]

Take $k$ distinct rational shifts $b_1,\ldots,b_k$ with $k\ge3$.
In this section we write $x+b_i$ for the linear factors, so the
prescribed shifts in $x-z$ notation are $z_i=-b_i$. Use rational
weights $a_i,c$ with all entries nonzero. Define
$$
 \begin{split}
 P_b(X)&=\prod_{i=1}^k(X+b_i),\qquad
 N=k\,2^{k-1},\\
 G(X)&=P_b(X)^{2^{k-1}}
 \prod_{\epsilon\in\{\pm1\}^k}
       \left(c+\sum_{i=1}^k\frac{\epsilon_i a_i}{\sqrt{X+b_i}}\right).
 \end{split}                                                  \tag{4}
$$
The product is sign invariant. In the formal expansion each inverse
square root occurs only to even powers, at most $2^k$. Hence $G$ is a
polynomial of degree $N$, with leading coefficient $c^{2^k}$. At
$X=-b_i$ the term taking the $i$th summand from every factor survives
alone and is nonzero. These are the complete clearing instructions,
with no extra roots coming from the denominators.

**Every real root of (4) lies in $P$.** This also holds with $P$-valued
weights and distinct $P$-valued shifts. If some radicands are negative
at a root, take the real part of a vanishing signed factor. This is
$c$ plus just the terms with positive radicand. It cannot be identically
zero because $c\ne0$ and the remaining square classes are independent.
Theorem 1, including the constant as one term, applies. More generally
the same argument works for a nonzero norm with arbitrary affine
radicands, using the real or imaginary part that is not an identity.
Zero radicands give only already available parameters. This assertion
is about real zeros of the polynomial, even if the original system
has no real point there.

**Constructing the square witnesses before drawing the root.**
If $G$ is squarefree, one and only one sign choice vanishes above
each root. Indeed all the individual functions are regular in local
branches there, so two vanishing factors would give a multiple root.
Thus the point $(w_i)$ with $w_i^2=x+b_i$ and
$c+\sum_i a_i/w_i=0$ is defined over the root field by uniqueness.
When the weights are rational, compute it explicitly in
$\mathbb Q[X]/(G)$ from
$$
                 w_i=\frac{\partial_c G}{\partial_{a_i}G}
                       \pmod G .                              \tag{5}
$$
Differentiate (4) in the **independent weights before specialization**.
Only the derivative of the zero factor survives. Its derivatives
are $1$ and $1/w_i$. Thus the denominators are units. This argument
does not require factoring $G$ or evaluating it at a selected root.
For a simple real root every $w_i$ is real, so every radicand is
positive.

In particular the projective square identities here are ordinary
squares, with no unknown scalar. At $s=\sqrt{x-A}$ for rational
$A$ between $\max_i(-b_i)$ and the root, the same witnesses give
positive definite forms $s^2+A+b_i$. Alternatively, on an interval
$[A,B]$ as in §1 the horizontal crossing uses (3) directly.

### Prescribing the shifts instead of the field

**Theorem 2.** For *any* distinct rational $b_i$, any nonempty open
interval $J$ where $x+b_i>0$ for all $i$, and any number field $K_0$,
there is an irreducible (4) over $\mathbb Q$ with group $S_N$ and
splitting field linearly disjoint from $K_0$, having a root $x\in J\cap P$.
The field $\mathbb Q(x)$ contains all $k$ prescribed square roots
$\sqrt{x+b_i}$. The weights can be found by enumeration with exact
tests. For the shifts in §4 one can have **all** $N$ roots positive
and thus draw the entire splitting field.

**Proof.** On the smooth projective curve of $w_i^2=X+b_i$ take the
linear system $[1:1/w_1:\cdots:1/w_k]$. The independent square classes
give a geometrically integral degree-$2^k$ cover of the $X$-line.
Above $-b_i$ there are $2^{k-1}$ points and $1/w_i$ has a simple
pole at each, with no other poles. The pole sets are disjoint. The
linear system has no base point after allowing those poles, and on
the open set it recovers the $w_i$ and $X$. Its image is therefore
an integral nondegenerate curve of degree $N$.

A general hyperplane cuts the image in $N$ distinct points. Their
$X$-values are distinct as well. Pairs of different points over the
same $X$ vary in dimension one, while imposing both points on a
hyperplane costs two independent linear conditions. Avoid also the
finitely many exceptional points of the model. By
[Kadets, Proposition 1.1](https://arxiv.org/pdf/1809.07293#page=2)
on sectional monodromy in characteristic zero, the geometric group
is $S_N$. This is the group of (4) since the points and their
abscissae correspond bijectively. The arithmetic group is the same.

Choose $x_0\in J$, take $a_i>0$ and set
$c=-\sum a_i/\sqrt{x_0+b_i}$. The derivative in $X$ of this signed
branch is strictly negative at $x_0$. Hence an open box of weights
gives a real root in $J$. Apply Hilbert irreducibility in that box,
including the normal closure of $K_0$ as a constant extension, using
[Serre, §§3.3 and 3.5](https://indico.math.cnrs.fr/event/11410/attachments/4760/7351/SerreTopicsGaloisTheory.pdf#page=41).
Indeed the generic splitting field is regular since its arithmetic
and geometric groups coincide. Specializing the compositum with
full group preserves disjointness. The thin exceptional set can be
avoided in the box by the auxiliary places of Theorem 3.5.3 and weak
approximation in affine space. Formula (5) and Theorem 1 finish.
Repeat with the previous splitting fields included in $K_0$. $\square$

## 3. Real points on curves of unbounded gonality [proof-review]

Let $m\ge4$, and take any $m$ linear forms $L_i$ on a
three-dimensional space over $P$ with every three independent.
In $\mathbb P^{m-1}$ use the smooth surface $S$ where the vector
$(w_i^2)_i$ is in the image of $L=(L_i)_i$. Write $\pi$ for
the map to the parameter plane. Its geometric sign group is
$\{\pm1\}^m/\pm1$. The independence assumption gives the usual
smooth complete intersection of $m-3$ quadrics. At most two
coordinates vanish and no linear relation between the forms has
support at most two. The square classes of $L_i/L_m$ are independent
by their divisors, giving geometric integrality and degree $2^{m-1}$
for $\pi$. A special case is the split form surface of
[Certificate §3](Wall-Offset-Certificate.md) with $m$ available slots.

Take the additional equation with all $c_i\ne0$
$$
        \Gamma:\quad \sum_{i=1}^m c_i\prod_{j\ne i}w_j=0
                   \quad\text{on }S .                      \tag{6}
$$

**Theorem 3.** If $\Gamma$ is smooth, then it is geometrically
integral. On **every** line of the parameter plane defined over $P$,
every real point of $\Gamma$ above that line is a $P$-point. Moreover
$\Gamma(P)$ is dense in $\Gamma(\mathbb R)$. Smoothness holds for
a nonempty Zariski open set of weights.

**Proof.** The sections in (6) are independent on $S$. They are nonzero
and have pairwise distinct sign transformation laws, as seen by
flipping one coordinate at a time on the affine cone. Their only
common zeros are where precisely two $w_i$ vanish. At such a point
those two coordinates in a projective chart are regular parameters,
since the corresponding two branch lines meet transversely and the
other square roots are étale. The linear part of (6) is a nonzero
multiple of $c_iw_j+c_jw_i$. Hence these points are smooth. Elsewhere
Bertini gives smoothness for general weights. A projective complete
intersection curve is connected over algebraically closed constants
(for instance by the Koszul resolution), so smoothness implies
geometric integrality.

The curve cannot map into a line. That would give a relation of
degree two on it beyond the $m-3$ quadrics, whereas its complete
intersection ideal has no further equation in degree two. Indeed
$m-1>2$. Thus each line cuts a finite fibre set. Off the coordinate
hyperplanes normalize one $w_i=1$. This also normalizes the
corresponding $L_i=1$ and leaves an affine line over $P$ on the
parameter side. The equations are (1) with one variable. Apply
Theorem 1. On the boundary two $w_i$ vanish. The corresponding
parameter is the intersection of two known lines, and the other
coordinates are obtained by square roots after normalizing a
nonzero coordinate.

Choose a pencil of lines over $P$ with centre outside the plane
image. This gives a finite morphism $\Gamma\to\mathbb P^1$.
On each real arc avoid its finitely many ramification points and
use a rational parameter in the resulting open interval. This
proves the density, including near ramification and boundary points.
$\square$

**Size and the plane model.** The degree of $\Gamma$ in its square
coordinates is $a=(m-1)2^{m-3}$. Adjunction gives
$2g-2=(2m-7)a$. The complete intersection gonality bound of
[Lazarsfeld, Exercise 4.12](https://arxiv.org/pdf/alg-geom/9408011#page=24)
gives $\operatorname{gon}_{\mathbb C}(\Gamma)\ge a/2$ since the
smallest defining degree is two. These include curves on which
no pencil of degree at most eight exists even geometrically.

The map to its plane image is birational. Indeed no nonidentity
projective sign preserves $\Gamma$. Otherwise the transformed
section in (6) would be proportional to the original one because
their divisors on the projective surface agree. Independence and
the nonzero weights force all signs equal. Two distinct translates
meet in only finitely many points. Away from these intersections
and the branch locus each fibre on $\Gamma$ is a singleton. Since
$\pi^*\mathcal O(1)=\mathcal O_S(2)$, the plane image has degree
$2a=N=(m-1)2^{m-2}$.

## 4. Full symmetric covers with a totally real interval [proof-review]

We show that the preceding high-gonality class meets the symmetric
family test of [Wall-Sym §0](Wall-Sym.md). First force all the
signed branches of (4) to supply their entire degree in positive
real roots. Write $k=m-1$, fix an integer $R\ge6$ and take
$$
 b_i=R^{4i},\qquad a_i=R^i\quad(1\le i\le k),\qquad
 c=R^{-k-1}.                                                 \tag{7}
$$
At $X=b_i$ the magnitude of term $i$ is $R^{-i}/\sqrt2$. The
sum of magnitudes of earlier terms is at most $R^{-i}/(R-1)$,
using $\sqrt{X+b_j}\ge R^{2i}$. Later terms are bounded in total by
$R^{-i}/(R-1)$ using $\sqrt{X+b_j}\ge R^{2j}$. The constant is
at most $R^{-i}/R$. Since $2/(R-1)+1/R<1/\sqrt2$, the sign of the
sum on each sheet is the prescribed sign $\epsilon_i$ there.
At a sufficiently large positive rational endpoint the sign is
always positive. Every one of the $k$ successive intervals thus
gives a change of sign on exactly $2^{k-1}$ sheets. This accounts
for $N$ distinct **points** on the square cover. The count uses
each sheet separately. It does not initially require the abscissae
to be different.

The strict inequalities persist in an open set of weights. Within
it a Zariski open condition makes the abscissae distinct by the
hyperplane argument in §2. Hence all $N$ roots are simple and
positive there. Theorem 2 with that open set proves the totally
real assertion for (4).

**A single curve with infinitely many totally real symmetric
fibres.** For each $m$ one can keep even the weights fixed. In the
parameter plane with coordinates $[X:V:Z]$ choose
$$
  L_i=X+R^{2i}V+R^{4i}Z\quad(1\le i\le k),\qquad L_m=Z .
$$
Every three are independent by Vandermonde. These are evaluations
of a binary quadratic at $R^{2i}$ and infinity. On $V=0$, $Z=1$
one gets exactly (4) with weights $(a_1,\ldots,a_k,c)$. Choose
rational weights in the above open set also satisfying the smoothness
condition of §3. This is possible by density. Thus the line $V=0$
cuts the plane image in $N$ distinct smooth real points. All nearby
real lines do too, by transversality.

A general pencil on this plane curve has geometric group $S_N$.
Here are details to pass from varying all lines to one pencil.
By Kadets as in §2 the incidence cover over the dual plane has full
geometric group. Take the normalization of the dual plane in its
geometric Galois closure. Pulling back general lines gives an
irreducible curve by Bertini irreducibility, since the linear system
is base point free with two-dimensional image. Equivalently, the
normalization is a normal projective surface finite over the dual
plane. A general such divisor avoids its finite singular locus,
is smooth by Bertini and connected by ampleness. Over the étale open
this says that the restricted $S_N$-torsor is connected, hence the
monodromy of the pencil is still $S_N$.

Choose a rational pencil of this kind, centre off the plane image,
meeting the real open set of totally real lines. Pencils meeting
that open set contain a nonempty Euclidean open in the space of
pencils. Within the chosen pencil mark one rational such line as
parameter zero. This is a degree-$N$ map over $\mathbb Q$ from the
smooth curve (6), with geometric and arithmetic group $S_N$.
Every real point over **every** $P$-parameter lies in $P$ by
Theorem 3. The totally real interval about zero supplies infinitely
many linearly disjoint totally real $S_N$ fields inside $P$ by
the specialization argument of §2.

To use the monic-polynomial convention of Wall-Sym, choose an affine
coordinate on the moving lines separating the $N$ points at zero,
with the point at infinity away from the curve at zero. Substitute
into the plane equation near zero, clearing parameter denominators.
If the leading coefficient is $a(T)$, nonzero at zero, replace the
root $U$ by $a(T)U$ and multiply the substituted equation by
$a(T)^{N-1}$ after division of the variable by $a(T)$. This gives
a monic polynomial in the new variable with the same function field.
One can avoid any finite excluded list of parameters in the interval.

## 5. One crossing per root and exact instructions [proof-review, exact]

For the totally positive simple-root case of (4), there is a way to
omit even the second circle crossing. It also gives a finite test on
the input before drawing. Assume every root lies above
$\max_i(-b_i)$. Pick a rational $A$ strictly between this maximum
and the smallest root and put $x=A+t^2$, $q_i^2=A+b_i$. Instead
of including $c$ inside the sum, cross with the line $y=-c$.
For a sign vector $\epsilon$, the first coordinate of the final
crossing is
$$
           D_x=-t\sum_i\frac{a_i}{(A+b_i)w_i},\qquad
           w_i=\epsilon_i\sqrt{x+b_i}.
$$
Compute $U=\partial_c G$ and $V_i=\partial_{a_i}G$ in the quotient
algebra. By (5),
$$
   D_x^2=\frac{B_A(x)}{C(x)},\qquad
   B_A(X)=(X-A)\left(\sum_i\frac{a_i V_i(X)}{A+b_i}\right)^2,
   \qquad C(X)=U(X)^2.                                       \tag{8}
$$

**Uniform readout.** A suitable $A$ always exists. For each root
$x$, (8) as a rational function of $A$ is $(x-A)$ times a
nonzero square. The sum is nonzero as a function since the poles
are distinct and their residues nonzero. Thus the parity of the
order at $A=x$ distinguishes this function from the one for any
other root. After multiplying by $\prod_i(A+b_i)^2$ a pairwise
collision is a nonzero polynomial of degree at most $2k-1$.
Of any $1+(2k-1)\binom N2$ distinct trials in the interval, one
works. Test separation by checking that $1,B_A/C,\ldots,(B_A/C)^{N-1}$
span the presented algebra. No root is needed for this test.
Express $X$ in that basis and evaluate at $D_x^2$, or take the
monic gcd of $G(X)$ and $B_A(X)-D_x^2 C(X)$ after the crossing.
The gcd is $X-x$ because the values separate the roots.

For irreducible $G$ with group $S_N$ a still simpler test suffices.
It is enough that $B_A$ and $C$ reduced modulo $G$ are not proportional.
Indeed the root field has no intermediate fields other than its
endpoints by maximality of a letter stabilizer. A nonconstant element
therefore generates it. For arbitrary $P$-weights the preceding basis
test works without any group assumption.

### Three full polynomials with their drawings [exact]

[The script](scripts/WALL_reciprocal_sections.py) produces
[the data file](scripts/WALL_reciprocal_sections_out.json). All
examples use $c=1$. The exponential sequences are indexed from zero.

| $N$ | $b$ | $a$ | Successive knots in $x$ |
|---|---|---|---|
| 12 | $0,1,100$ | $24,60,120$ | $1/100,1,400,408^2$ |
| 32 | $6^{4i}$ for $0\le i<4$ | $6^{4+i}$ for $0\le i<4$ | the four $b_i$ in order, then $(2\sum a_i)^2$ |
| 80 | $6^{4i}$ for $0\le i<5$ | $6^{5+i}$ for $0\le i<5$ | the five $b_i$ in order, then $(2\sum a_i)^2$ |

The last two rows are (7) after scaling the variable and the equation.
For each row take $A$ equal to the first knot. All roots lie
strictly to its right. The JSON lists the full coefficients, the
partial derivatives in (5), the guard radius, and a separate
instruction for each root. The coefficients are in descending
powers. Here is how to use a drawing instruction.

1. With the given zero-based interval index $j$, take the two knots
   $x_j,x_{j+1}$ and use the arc from $t=\sqrt{x_j-A}$ to
   $t=\sqrt{x_{j+1}-A}$. All endpoints and initial window bounds
   use only the listed rational data and square roots.
2. Draw the lower circle arc $RN$ from §1. For each sign in order,
   scale vertically by $1/q_i$, offset by
   $\epsilon_i a_i/q_i^2$, and scale back by $q_i$. The listed
   radius exceeds $\sum_i a_i\max(1,q_i^{-3})$, so all partial
   arcs are regular. This sharper bound follows by comparing
   $(1+t^2)^{3/2}/(t^2+q_i^2)^{3/2}$ with its endpoint limits.
3. Offset by $R$ to remove the guard. Intersect with $y=-1$ and
   read its unique abscissa $D_x$. Use (8) to recover $x$ and (5)
   for the squares. For example the all-negative signs in the
   first example give the unique solution in $(400,408^2)$ of
   $24/\sqrt x+60/\sqrt{x+1}+120/\sqrt{x+100}=1$.

The script verified all strict dominance inequalities by integer
square-root bounds. It counted 12, 32 and 80 signed crossings respectively,
verified squarefreeness, and checked the following squarefree modular
factor degrees.

| Degree | Transitive | Doubly transitive | A power gives one swap |
|---|---|---|---|
| 12 | $7:(12)$ | $13:(1,11)$ | $29:(1,2,9)$ |
| 32 | $79:(32)$ | $23:(1,31)$ | $19:(1,2,29)$ |
| 80 | $1153:(80)$ | $53:(1,79)$ | $173:(1,2,77)$ |

In each case the first two Frobenius elements force 2-transitivity.
An odd power killing the odd cycles in the third leaves a transposition.
Its conjugates give every transposition, proving $S_N$. The script
checked $U^2=(X+b_i)V_i^2$ and $cU+\sum a_i V_i=0$ modulo the full
polynomial, with all denominators units. For each row the constant
and linear coefficients alone give a nonzero minor for (8). It also
verified the offset formulas, a double zero, a mixed real and imaginary
zero, and the norm recursion against a separate literal sign product.

### Explicit symmetric covers [proof-review, exact]

There is a stronger property of the same 32- and 80-root examples.
Keep all the coefficients fixed. Using indices $0\le i< k$ with
$k=4,5$ respectively, take
$$
 s_i=6^{2i},\quad a_i=6^{k+i},\qquad
 L_i=X+s_i V+s_i^2 Z,\quad L_k=Z,\qquad
 (c_0,\ldots,c_k)=(a_0,\ldots,a_{k-1},1).
$$
Use (6) and project by $[V:Z]$. This really is a morphism since
above the possible centre $[1:0:0]$ precisely $w_k$ vanishes and
(6) fails. The affine equation over $v=V/Z$ is the monic polynomial
(4) with $b_i=s_i^2+v s_i$. The degree-32 and degree-80 data sets are the
fibres with $v=0$. In particular we have the actual family equations,
without a generic choice of projection or weights.

| $m$ | degree in square coordinates | genus | gonality at least | projection degree | geometric and arithmetic groups |
|---|---|---|---|---|---|
| 5 | 16 | 25 | 8 | 32 | $S_{32}$ |
| 6 | 40 | 101 | 20 | 80 | $S_{80}$ |

[WALL_reciprocal_curves.py](scripts/WALL_reciprocal_curves.py) [exact]
checks the projective Jacobian criterion. Here are the complete rank
instructions. Work modulo $p$ in the table below. Express the intermediate
squares $w_i^2$ for $2\le i<k$ using
$$
 \lambda=(s_i-s_0)/(s_1-s_0),\qquad
 w_i^2=(1-\lambda)w_0^2+\lambda w_1^2+
                  (s_i-s_0)(s_i-s_1)w_k^2 .
$$
This gives $m-3$ quadrics. Take the Jacobian of those quadrics and
(6) in all $m$ homogeneous coordinates. In the quotient by the
quadrics use monomials with intermediate exponents at most one as
basis, valid by successive monic division in distinct variables.
Multiply the section equation and each maximal Jacobian minor by
every complementary basis monomial to reach degree $h$. Reduce
and row-rank the resulting matrix, omitting zero rows.

| $m$ | $p$ | $h$ | nonzero rows | columns | rank |
|---|---|---|---|---|---|
| 5 | 79 | 12 | 1275 | 313 | 313 |
| 6 | 1153 | 16 | 5376 | 1026 | 1026 |

Full column rank puts every form of degree $h$ in the singular
ideal. It excludes a projective singularity even over the algebraic
closure. The ranks also certify characteristic zero since the only
coefficient denominator in the quadrics is a unit at $p$.
The degree and genus in the first table now follow
from §3. In particular $2g-2=5\cdot40$ for the 80-sheet cover.

For the groups, specialization at $v=0$ has full group by the
Frobenius table. The cover is unramified there, so its arithmetic
group over $\mathbb Q(v)$ contains and hence equals $S_N$. The
geometric group is normal. To prove that it is the whole group
it suffices to show that the polynomial discriminant is not a
square over $\overline{\mathbb Q}(v)$. Indeed a normal subgroup
of $S_N$ containing an odd permutation is all of $S_N$ for $N\ge5$.

If the discriminant were a geometric square, it would be a rational
constant times a square in $\mathbb Q[v]$, by unique factorization.
Its nonzero rational values would all have the same square class.
At $v=0$ the indicated irreducibility prime gives one even-length
cycle, hence nonsquare discriminant modulo that odd prime. At
$v=2$ modulo 79 the degree-32 polynomial has squarefree degrees
$(1,3,4,24)$, and at $v=3$ modulo 1153 the degree-80 polynomial
has squarefree degrees $(4,10,29,37)$. Both permutations are even,
giving square discriminant. This proves the group claim using
only the sign of Frobenius acting on the Vandermonde product.

Both maps therefore qualify directly for the symmetric test of
§4. For instance the degree-80 example gives a fixed smooth genus-101
curve over $\mathbb Q$ with dense $P$-points and infinitely many
linearly disjoint totally real $S_{80}$ splitting fields inside $P$.
At a parameter where some factors coincide or a point goes to
the boundary, Theorem 3 still gives every real point of the **curve**.


## 6. Recovering a presentation from the polynomial

**Relevance gate.** The forward drawing starts with the shifts and
weights. For every $k\ge5$ test whether a general monic polynomial
of shape (4) with $c=1$ determines the unordered pairs $(b_i,a_i^2)$
by rational operations. This would let us start with the polynomial
alone. The target includes every sufficiently general rational input
in the image whose shifts are real and obtainable and whose squared
weights are positive. The test is to recover individual shifts from
the tangent space of the coefficient image, using its multiplication
in the root algebra. A rank failure in the five-shift example would
leave the induction below without its base.

Put $z_i=w_i^{-3}$ in the root algebra. The two rank tests are
independence of $X^e z_i$ for $0\le e\le3$, and exactly one linear
dependence among
$$
   1,\quad (X+b_i)^{-r}\ (1\le r\le3),\quad
   X^e z_i z_j \quad (i<j,\ 0\le e\le3).
$$
The expected relation is $1=(\sum_i a_i(X+b_i)z_i)^2$.
Test these two assertions modulo an irreducibility prime, then add
one weight tending to zero for the induction. The two lifts of each
old root should separate the old columns from the new mixed products.
At any fixed $k$ these are tests on the entire root algebra.

### 6.1 A polynomial-only construction [proof-review]

Fix $k\ge5$ and put $N=k2^{k-1}$. Normalize $c=1$. Formula (4)
depends only on the unordered pairs $(b_i,A_i)$ with $A_i=a_i^2$.
It makes sense over complex parameters as a polynomial in those
parameters, with no choice of square roots. Let $Y_k$ be the Zariski
closure of its image in the space of monic polynomials of degree $N$.

**Theorem 4.** On a nonempty Zariski open subset of $Y_k$ defined
over $\mathbb Q$, a monic input $f$ determines by rational operations
$$
    B(T)=\prod_i(T+b_i),\qquad
    H(T)\quad\text{of degree below }k,\qquad H(-b_i)=A_i.
                                                               \tag{9}
$$
If $f$ has coefficients in $P$ and $N$ distinct real roots, then
**$B$ has $k$ distinct real roots**. Given those roots, all roots
of $f$ are drawable. In particular for $5\le k\le8$ no extra
hypothesis on the parameters is needed. The degrees are
$80,192,448,1024$. For general $k$ the remaining polynomial has
degree $k$. This is a reduction for a class of dimension $2k$ in
degree $N$, not a claim about general degree-$N$ input.

Here is one implementable meaning of rational recovery. For the fixed
$k$, form the coefficient equations of (4) in indeterminate ordered
parameters, adjoin (9) and eliminate the parameters. On the open set
where the inverse below is regular, the resulting graph gives unique
$B,H$. Equivalently compute the rational functions over the generic
point once by elimination. The proof also gives linear algebra using
the tangent space, which can be computed from the Jacobian of
generators of the implicit ideal of $Y_k$. These elimination steps
are finite and may be very large. Always verify the forward identity
by recomputing (4) before using a proposed presentation.

**The two ranks.** Work over algebraically closed constants in
characteristic zero. Take general parameters, so all roots are
simple and avoid the poles. Use the algebra $E=\mathbb C[X]/(G)$,
with $w_i$ specified by (5). The two lists just above §6.1 have
ranks $4k$ and $3k+4\binom{k}{2}$, respectively.

At $k=5$, use precisely the 80-root input of §5.
[WALL_reciprocal_inverse.py](scripts/WALL_reciprocal_inverse.py)
[exact] checks ranks 20 and 55 in 20 and 56 columns modulo 1153.
All inversions are of units there. Thus the lower bounds hold in
characteristic zero and hence generically. The displayed relation
gives the upper bound.

For the induction keep such an old input and add a new shift $b$,
with weight tending to zero. Over each of the $N$ old roots the
signed equation has two simple local continuations, one per sign of
the new square root, provided $X+b\ne0$ there. This follows from
the implicit function theorem in each sign chart. Evaluate the new
columns on those $2N$ points and take the limit. The two values
for each old root separate even and odd parts under the new sign.
This is a test by a submatrix. No control on the other roots in the
limit is needed.

* In the first list the old columns are unchanged in the even part.
  The four odd columns are $1,X,X^2,X^3$ times a unit on the $N$
  points, hence independent.
* In the second list the odd columns are the old first list times
  that same unit. The even part adds $(X+b)^{-1},(X+b)^{-2},(X+b)^{-3}$
  to the old second list. These are independent modulo its span for
  general $b$. Indeed the vector $v(b)=((x+b)^{-1})_{G(x)=0}$
  spans the full space as $b$ varies, by its distinct simple poles.
  The quotient has dimension $N-3k-4\binom{k}{2}\ge3$. Take three
  linearly independent coordinate functions of the projected vector.
  Their Wronskian is nonzero in characteristic zero. For rational
  functions this follows by constant row reduction to distinct
  orders at an ordinary point and taking the leading Vandermonde
  determinant. Thus $v,v',v''$ have independent images for general
  $b$, as required.

A nonzero limiting minor persists under perturbation. Intersect
this open condition with the generic simple-root condition of §2.
The known relation persists, which completes the induction.

**Recovering the shifts.** Identify a coefficient variation with
the corresponding polynomial of degree $<N$ in $E$. Let $U=\partial_cG$
at $c=1$. It is a unit. Differentiating the signed factor at each
root, including the shift derivatives, gives
$$
 \partial_{a_i}G=U(X+b_i)z_i,\qquad
 \partial_{b_i}G=-\tfrac12 a_i U z_i
 \quad\text{in } E.
$$
The clearing factor contributes zero when differentiated at a root.
The first rank implies that the differential has rank $2k$. Thus
$\dim Y_k=2k$ and at a general smooth image point its tangent space is
$$
   T_f=U\langle z_i,Xz_i\rangle,\qquad
   D=\{v\in T_f:Xv\in T_f\}=U\langle z_i\rangle .
$$
The last equality uses independence also of the $X^2 z_i$ columns.
In particular $D$ can be found without knowing a presentation.

In any basis of $D$ compute the kernel
$$
  \mathcal K=\ker\big(\operatorname{Sym}^2 D\otimes
        \mathbb C[T]_{\le3}\longrightarrow E\big),
  \qquad (d_i d_j)\otimes p\longmapsto d_i d_j p(X).
$$
Here the source uses formal symmetric products. In the hidden basis
$d_i=U z_i$ the diagonal columns, after removing $U^2$, span
$1,(X+b_i)^{-r}$ for $1\le r\le3$. The mixed columns are exactly
the remaining ones of the second list. The second rank therefore
makes the kernel $k$-dimensional. A basis consists of the $k-1$
differences of
$$
                  (T+b_i)^3 d_i^2
$$
from the first of them, and
$$
           \left(\sum_i a_i(T+b_i)d_i\right)^2-(T+b_1)^3d_1^2 .
$$
This last relation has a nonzero mixed term.

Regard each kernel vector at $T=t$ as a symmetric matrix on $D^*$.
The matrices have a common null vector exactly at $t=-b_i$.
At such a value the corresponding row and column vanish in all of
them, and the differences alone force the common kernel to be the
$i$th dual coordinate line. Elsewhere those differences already
have zero common kernel. The assertion is invariant under basis
change. Stack the matrices and take the monic squarefree part of
the gcd of their maximal minors. This recovers $B$.

**Recovering the squared weights.** Over the splitting field of
$B$, dualize the recovered lines. This gives $d_i=r_i U z_i$ for
unknown nonzero scalars $r_i$. Put $C_i=(X+b_i)^3d_i^2=r_i^2 U^2$
and $e_i=(X+b_i)d_i$. In $E$ express $C_1$ as a linear combination
of $e_i e_j$ for $i\le j$. The products are independent by the
second rank. Indeed the one relation in that list uses the constant,
which is absent from these products after removing $U^2$.
The coefficient of $e_i^2$ is $r_1^2 A_i/r_i^2$ by squaring the
signed equation. Multiply it by the known scalar $C_i/C_1$ to get
$A_i$. The result ignores all choices of scales. Interpolation now
gives $H$.

These operations prove uniqueness of the unordered parameters at a
general image point. They also prove rational descent. Over the
function field of $Y_k$, $B$ lies in the base and automorphisms
permuting its roots preserve the recovered pairs. Hence $H$ lies
in the base as well. Restrict to the open set where these rational
formulas and the verified forward identity hold and the shifts,
weights and polynomial satisfy the indicated nondegeneracies.

**Scope of the computation.** The inverse script [exact] also
performs the tangent-space reconstruction modulo 1153. It gives the
routine only $G$ and the reduced row echelon basis of the differential
image. It tests the common kernel at all scalars of this prime field
and recovers the five pairs
$(1,550),(143,199),(199,785),(785,588),(848,246)$ modulo 1153.
The script supplies the tangent by differentiation of the example.
It does not compute the implicit ideal of $Y_5$ or test smoothness
of the coefficient image there. The two rank tests suffice for the
induction independently of that smoothness.

### 6.2 Why the shifts must be real [proof-review]

We prove a real statement independent of tangent spaces. Suppose
$k\ge5$, the $k$ distinct pairs $(b_i,A_i)$ are stable as a set
under complex conjugation, the $b_i$ are distinct, the $A_i$ nonzero,
and (4) with $c=1$, $a_i^2=A_i$ has $N$ distinct real roots.
We claim every $b_i$ is real.

Suppose there are $r\ge1$ nonreal conjugate pairs of shifts and
$p=k-2r$ real shifts. At a real root the unique tuple
$$
      \xi_i^2=A_i/(x+b_i),\qquad 1+\sum_i\xi_i=0
$$
must be fixed by conjugation combined with permutation of the
indices. Thus each real shift requires $A_i/(x+b_i)>0$. The common
domain $I$ of these inequalities is one interval, possibly unbounded.
The two terms of each complex pair are conjugates. Choose analytic
branches along $I$. There are only $2^{p+r}$ real sums to consider,
one independent sign for each real term and each conjugate pair.
We bound the number of distinct zeros of each sum on $I$.

**Wronskians.** Order the functions by taking the complex pairs first,
then the real shifts and finally the constant. For a complex pair
use any real basis of the real and imaginary parts of
$(x+b)^{-1/2}$. For a real shift use $|x+b|^{-1/2}$. Denote the
successive functions by $f_i$, their prefix Wronskians by $W_j$,
and put
$$
         D_j F=W(f_1,\ldots,f_j,F)/W_j,\qquad D_0 F=F.
$$
Here $W_0=1$ and rows of a Wronskian are orders of differentiation
starting at zero. For any list of distinct complex radicands the
Wronskian of the inverse square roots is a nonzero constant times
$$
       \prod_i (x+b_i)^{-1/2}
       \prod_{i<l}\big((x+b_l)^{-1}-(x+b_i)^{-1}\big).
$$
Indeed row $e$ has a common nonzero falling factorial and the
remaining determinant is Vandermonde. A final constant column also
works by using node zero and prefactor one. Real basis changes on
complete pairs multiply by nonzero constants. In particular $W_j$
never vanishes after any whole pair, or thereafter among real terms
and the constant. This also proves that all the functions are
independent. All functions used for counting are algebraic, so
nonidentically zero branches have finitely many zeros on $I$.

Fix one signed sum $F$, including the constant $1$. Just before
the next pair let $j=0,2,\ldots,2r-2$. Write $u=D_j F$ and
$v=D_j f_{j+1}, w=D_j f_{j+2}$. None of the $D_jF$ used here
vanishes identically, since $F$ has a constant term and $D_j$
is a monic operator whose solution space is the first $j$ functions.
Choose the first direction in this pair so $v$ has at most $j$
zeros and none in common with $u$. In fact the complex version of
$v$ is a nonzero complex constant times
$$
       (x+b)^{-j-1/2}\prod_{\ell\le j}(x+b_\ell)^{-1}.
$$
The product over the preceding full pairs is positive. The argument
of $x+b$ varies strictly monotonically over an interval of length
at most $\pi$. The varying phase therefore sweeps at most
$(j+1/2)\pi$. An open set of rotated real parts has at most $j$
zeros, and finitely many forbidden directions avoid all zeros of
$u$. Take any complementary second direction. The choice within the
pair has no effect on $D_{j+2}$.

Let $Z$ count distinct zeros on $I$, and $m=Z(v)$. We have
$W(v,w)=W_{j+2}/W_j\ne0$ and
$$
  g=\frac{W(v,u)}{W(v,w)},\qquad
  g'=\frac{v}{W(v,w)}D_{j+2}F.
$$
For the first identity, replace the last two derivative rows of
the full Wronskian by $D_j$ and its derivative. For the formula
for $g'$, its numerator after multiplication by $W(v,w)$ is
$v$ times the monic second-order operator annihilating $v,w$
applied to $u$. Composed with $D_j$ this is the monic operator
annihilating the first $j+2$ functions. These formulas are valid
also at the zeros of $v$ by continuity.

On each of at most $m+1$ intervals left by the zeros of $v$,
apply Rolle to $u/v$. Its derivative is $g\,W(v,w)/v^2$.
Then apply Rolle to $g$ on all of $I$. This gives
$$
  Z(D_jF)\le Z(g)+m+1\le Z(D_{j+2}F)+2m+2
          \le Z(D_{j+2}F)+2j+2 .
$$
After all complex pairs, each remaining real shift costs at most
one zero by the same division and Rolle argument with nonvanishing
$D_j f_{j+1}$. The final $D_k F=D_k 1$ has no zero by the
Wronskian with the constant column. Hence
$$
       Z(F)\le p+2r^2=k+2r(r-1).                              \tag{10}
$$

**Counting the sheets.** To give $N$ real roots the average would
have to be $N/2^{p+r}=k2^{r-1}$. For $r\ge3$, (10) is strictly less
since $k\ge2r$ and $r<2^{r-1}$. For $r=2$ it is also strictly less
since $k>4$. For $r=1$ the upper bound equals the required average.
But each of $D_2 1$ and the $D_2$ images of the real terms is
nowhere zero on $I$, by the same determinant formula. Choose the
real signs to align all of them. Either sign of the complex pair
then gives $Z(D_2 F)=0$, so $Z(F)\le2<k$. This strict loss rules
out equality and proves the claim.

For a real input in the open set of §6.1, (9) supplies exactly the
conjugation stability used above. Once the roots of $B$ are obtained
we know $b_i,A_i$. If $A_i<0$, replace the corresponding radicand
by $-(x+b_i)$ and use weight $\sqrt{|A_i|}$. For $A_i>0$ use
$x+b_i$ and the same positive weight. All the desired roots lie
in the common positive interval and Theorem 1 draws them. For
$k\le8$ the degree-eight rule in
[the toolkit inventory](ledger/FRONTS/engines-and-ppt-primitives.md)
supplies all the roots of $B$. This completes Theorem 4.

### 6.3 Inputs with genuinely conjugate shifts [proof-review]

The open set in Theorem 4 contains totally real rational inputs
where the shifts themselves have full group $S_k$ and the input
has full group $S_N$, with linearly disjoint splitting fields.
Thus even this part of the construction can start with an
irreducible equation for the shifts.

Use the coefficients of monic $B$ and of $H$ in (9) as independent
parameters. They are birational coordinates on the unordered pairs
by interpolation. Adjoining the ordered roots of $B$ gives the
rational field in $b_i,A_i$ with group $S_k$. Even over this field
the input polynomial has geometric group $S_N$. Indeed this holds
after further adjoining the independent square roots $a_i$ of $A_i$
by the hyperplane argument of §2, applied over the algebraic closure
of the field of the shifts. Normalizing $c=1$ just uses an affine
chart on the hyperplane space. Thus the joint group is
$S_k\times S_N$ geometrically and arithmetically.

The open inequalities of §4 give a real open set of ordered
parameters where both polynomials have only simple real roots.
Passing to $B,H$ is locally invertible there, by simplicity of
the shifts and interpolation. Intersect with the nonempty Zariski
open of §6.1 and apply Hilbert irreducibility with approximation
as in §2. This gives the asserted rational inputs and allows
linear disjointness from any previously prescribed number field.
For $5\le k\le8$ these two entire splitting fields lie in $P$.
For larger $k$ the same conclusion about the input follows whenever
the degree-$k$ shifts are accessible, including by iterating the
test when applicable.

### 6.4 Polynomial-only test with conjugate shifts

**Relevance gate.** Check the degree reduction of §6.1 end to end
on an explicit subfamily where one can invert by a coefficient
identity. The input to the inverse should be just the monic
polynomial. Test also a uniform way to form (4) over the base
without knowing even one shift. A failure of the forward identity,
the degree reduction or transitivity of the shift action would
leave this practical test incomplete. The full implicit elimination
of §6.1 is separate.

**Test result [proof-review, exact].** The
[polynomial-only example](scripts/WALL_reciprocal_input.json)
has 81 rational coefficients and no other data. The routine
[WALL_reciprocal_input.py](scripts/WALL_reciprocal_input.py)
recovers a quintic with group $S_5$, reconstructs every coefficient
over $\mathbb Q$ and certifies 80 real crossings. This polynomial
differs from the split degree-80 test in §5. Here no individual
shift is rational.

**Computing the polynomial in the base field.** Write
$m_0=2^{k-1}$ and take the algebra $K=F[T]/B(T)$ over any
characteristic-zero coefficient field. In $K[X]$ compute
$$
 R=H(T)\,\frac{B(X)-B(T)}{X-T},
$$
using polynomial division before reduction. Its evaluations are
$R_i=A_i B(X)/(X+b_i)$. In (4) pair each sign vector with its
negative. This gives the product of $B(X)-q_\epsilon$ over the
$m_0$ pairs, where $q_\epsilon=(\sum_i\epsilon_i\sqrt{R_i})^2$.
The power sums can be computed without the radicals. As a formal
series set $C(u)=\sum_{j\ge0}u^j/(2j)!$. Then
$$
   \sum_{\epsilon\bmod\pm1}q_\epsilon^j
     =m_0(2j)!\,[u^j]\exp\!\left(
       \sum_{l=1}^{m_0}[s^l]\log C(s)\,\operatorname{Tr}_{K/F}(R^l)u^l
                         \right),\qquad 1\le j\le m_0 .
$$
Indeed averaging exponentials over the signs leaves the product
of $C(R_i u)$. Newton identities recover the elementary symmetric
functions of the $q_\epsilon$, hence the polynomial. In particular
the coefficient of degree $N-1$ is
$$
        m_0\big([T^{k-1}]B-\operatorname{Tr}_{K/F} H\big).
$$

**One-parameter inverse.** Fix $k\ge3$, a monic $B_0$ of degree
$k$ and $H$ of degree $k-1$. Use $B=B_0+\delta T$. The only
power trace through exponent $k-1$ that changes is the last,
by $-(k-1)\delta$ from Newton identities. Thus
$$
 \delta=\frac{[X^{N-1}]f/m_0-[T^{k-1}]B_0+
                    \operatorname{Tr}_{F[T]/B_0} H}
                  {(k-1)[T^{k-1}]H}.
$$
This is a recognition algorithm using a fixed family rule. Verify
the full polynomial by the preceding norm calculation. It needs
neither a tangent space nor the implicit equations of $Y_k$.
It works even without a smoothness assertion about that image.

**Exact control.** Use $k=5$, $b_i^0=6^{4i}$ for $0\le i<5$,
$B_0=\prod(T+b_i^0)$ and the degree-four interpolant
$H(-b_i^0)=6^{2(5+i)}$. These fix the rule. The input file yields
$\delta=10571857=1153\cdot53\cdot173$ and
$$
\begin{split}
 B(T)={}&T^5+2823288370705T^4+6145687913766592300560T^3\\
        &+10322395750968988693497384960T^2\\
        &+13377816928449015145589050003537T\\
        &+13367494538843734067838845976576 .
\end{split}
$$
The squarefree factor degrees of $B$ are $(5)$ at 7, $(1,4)$
at 5 and $(2,3)$ at 67. The input has the three degree-80
partitions in §5. Thus the respective groups are $S_5$ and $S_{80}$.
At 1153 the quintic splits into five distinct linear factors while
the other polynomial is irreducible, so their discriminant classes
differ. Since the only possible nontrivial common quotient is of
order two, their splitting fields are linearly disjoint.

For each $b=b_i^0$ take the interval centred at $-b$ of radius
$2|\delta b/B_0'(-b)|$. The script checks opposite endpoint signs,
radii below one, and positivity of $H$ by bounding each Taylor
term on that interval. It then checks the strict inequalities of
§5 at the same six knots as the split example, with rational
square-root bounds for the perturbed terms. Thus the same 80
sign vectors with their interval indices work. Use the actual
shifts $b_i$ obtained by negating the isolated quintic roots and
the positive weights $\sqrt{H(-b_i)}$. Recompute the guard with
these values or rational upper bounds and use §1 with the constant
as one term. The simpler one-crossing coefficients in the split
JSON are specific to the original polynomial.

Run the following in the scripts directory with Python 3.10 or
later, SymPy and python-flint. With an input path the last command
reads the file directly. Running that script with no argument
also regenerates the input and compares the two norm algorithms
at $\delta=0$.

~~~text
python WALL_reciprocal_sections.py
python WALL_reciprocal_curves.py
python WALL_reciprocal_inverse.py
python WALL_reciprocal_input.py WALL_reciprocal_input.json
~~~

## 7. What this builds

The construction takes a freely prescribed list of rational shifts
and produces primitive real algebraic numbers with all those square
identities in their own fields. It solves the reciprocal equations
for arbitrary available inputs, including the unbounded-gonality
curve class in §3. The objective reached on the wall map is the
(MS-C) real-point conclusion for this class and the symmetric
specialization test for the projections in §4. The explicit fields
in §5 are over $\mathbb Q$. The drawing uses the full $P$ toolkit.

Theorem 4 also recovers the presentation from the polynomial on
an open part of this family. The inverse thereby reduces a totally
real input there to a much smaller totally real equation. At $k=5$
the test in §6.4 uses an irreducible quintic even though the full
degree-80 splitting field is disjoint from its splitting field.

For an **arbitrary given** polynomial there is still no method
here to supply such a presentation. In particular (7) supplies
$k$ squares in degree
$k2^{k-1}$, below the count that would force a relation by dimension
alone in Ampleness. The extra relation comes from the reciprocal
section itself. Real closedness remains open.
