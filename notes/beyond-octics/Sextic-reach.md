# What the sixth degree buys

2026-12-25 UTC · Codex · separate beyond-octics track and full-toolkit wall check

**Outcome [proof-review].** Every real root of a polynomial of degree
eleven over $P$ with at least two nonreal conjugate pairs belongs to $P$.
This includes the seven-real-root case. Every smooth plane curve of
degree eleven over $P$ or $P_{\rm Alg}$ has points over that field dense
in its real locus. The all-signature degree bound established here stays
at **ten**, including over $\mathbb Q$. Real closedness remains open.
See also the [genus-two integral](../generalization/SEXTIC-ABEL.md).

## 0. Tests and scope

The degree test is a construction for **every** field of degree eleven over $P$
with two nonreal pairs. Try the line-first conic of
[Nonic-five-twisted-cubic](../algebraic/Nonic-five-twisted-cubic.md) §1.
Two extra slots might replace the old 12-point fibre by a curve on a
split quadric cone. Failure of the real Jacobians, of the pencil test,
or of transversality to the final quartic would lose this proof.
Success must give an actual $X^{11}=$ sextic, not just a trace reduction.
Check the larger signatures separately by the sextic graph and cubic
Bézier. The discriminating test there is the degree of the surviving odd part.

The wall test concerns the smooth-curve formulation (MS-C) in
[Front 4](../algebraic/ledger/FRONTS/trinomial-and-PRC.md) §1. Can the new
degree reach give density on a class of curves **without** requiring a
special fibre in advance? A proof would settle that restricted assertion
in every genus to which it applies. An example with no qualifying fibre
would defeat the proposed choice of section. A fixed degree bound alone
does not decide real closedness. No benchmark search is used.

The analytic test is to extract named integrals and their inverses using
only actual graphs, arcs and endpoint readouts. In particular the coefficients
in a factorization over the complex numbers need not belong to $P(i)$.
Any construction needing them as data must justify that step.

## 1. Degree eleven [proof-review]

[Defs, poly_graph](../../Pptc/Defs.lean#L239) now takes arbitrary
`PConstructible` coefficients up to degree six (commit `0c0cf1d`).
The hypothesis (R5) of [D9–D10](D9-D10-quintic-graphs.md) is therefore
satisfied. Use its paper theorem in the reducible case. The
[degree-eight theorem](../../Pptc/Algebraic/AllOctics.lean) [Lean] alone
suffices for all auxiliary equations in the irreducible case.

**Theorem 1.** Let $F\subset\mathbb R$ contain all real roots of
nonzero polynomials of degree at most eight over $F$. For every finite
étale $F$-algebra $K$ of degree $n\ge10$ with exactly two complex pairs
there is a nonzero $w\in K$ with
$$
 p_1(w)=p_2(w)=p_3(w)=p_4(w)=0,\qquad p_j(w)=T(w^j),\quad
 T=\operatorname{Tr}_{K/F}.
$$
At $n=11$, $F=P$, this precludes a **field** of that signature inside
$\mathbb R$. For three or more pairs and at least one real slot use
[Removing four coefficients with real octics, sections 1–4](../imports/codex-2026-12/workspaces/2026-12-12_can/outputs/real-octics.md)
[proof-review]. That argument needs a third negative direction of the
trace form to complete the isotropic plane. Here the plane instead has
its **cubic proportional to its quadratic times a linear form**.

### 1.1. The endpoint and the construction

Throughout, a real solution transverse in $k$ variables to $k$
polynomials over $F$ of product degree at most eight is over $F$.
It is an isolated geometric point, so its conjugates are counted in
the isolated-point Bézout bound, and its coordinates are real. At a
smooth underdetermined solution use a transverse affine slice with
coefficients approximated in $F$. The implicit function theorem
preserves a nearby real solution. This gives approximation by **exact**
solutions. We use the density of $K$ in its real scalar extension via an
$F$-basis. Split coordinates are used only for real existence.

In this construction $M$ denotes a line $\langle y,z\rangle$ (vector
dimension two), locally following the notation of the line-first paper.
Take $T(M)=T(M^3)=0$, where powers of subspaces mean spans of products.
Require $\dim M^2=3$ as verified below.
Seek $x$ with
$$
 T(xM^2)=0,\quad T(x^2M)=0,\quad C(x)=T(x^3)-T(x)^3/n^2=0. \tag{1}
$$
Write $\tau=T(x)/n$, $u=x-\tau$. On the plane $w=tu+m$, $m\in M$,
expanding $T((tx+m)^3)=n(t\tau)^3$ gives
$$
 T(w)=0,\qquad p_3(w)=-3t\tau p_2(w).
$$
Thus a transverse real intersection of $p_2=p_4=0$ on this plane
costs at most eight. This is the line-first form from §0. Its decisive
change here is the dimension of
$$
 V=\{x:T(xM^2)=0\}/M,\qquad \dim V=n-5.
$$
The two quadrics $Q_y=T(yx^2), Q_z=T(zx^2)$ descend to $V$.
Evaluate $C$ on any linear section. On their common zero set its
value is independent of the lift by expansion. For $n=9$ the residual
system has three equations in projective dimension three, of product
degree twelve. At $n\ge10$ we can slice to projective dimension **four**.

For the application, suppose a real root has degree eleven over $P$
and take its field $K$. Newton's identities give
$$
 \chi_w(X)=X^{11}-e_5X^6+e_6X^5-e_7X^4+e_8X^3-e_9X^2+e_{10}X-e_{11}.
$$
Here $e_j$ are elementary symmetric functions of the slots of $w$.
The exact possible degrees are $11,6,5,4,3,2,1,0$. In the field case
$w\ne0$ implies $e_{11}\ne0$, and $w\notin P$ by trace zero. Primality
then gives degree eleven. Cross `power_law` with the negative of the
tail drawn by `poly_graph`, reflecting the power curve in both axes
for negative roots. A rational box isolates the real crossing, hence
`inter_x` gives $w\in P$, a contradiction. If the input of degree
eleven was reducible all factors already have degree at most ten.
Consequently the root result applies over $\mathbb Q$ too, with
output in $P_{\rm Alg}$. At $n=12$ the same four consecutive traces
leave a **septic** tail.

### 1.2. A real flag with the correct split [interval]

Use the certified real zero of the first system in
[Nonic-five-cubic §4](../algebraic/Nonic-five-cubic.md) on
$\mathbb R^5\times\mathbb C^2$. It gives $x,y,z,t$ satisfying (1) at $n=9$,
$T(x)=9$, $T(M)=T(M^3)=0$ and $w=z+t(x-1)$ with $p_2=p_4=0$.
[sextic_reach.py](scripts/sextic_reach.py) reruns the contraction
using integer interval endpoints at scale $10^{-36}$. At the **same**
zero it certifies the following additional open conditions. The first
three minors use the first columns of the real coordinate lists.

| Test | Enclosure rounded outwards |
|---|---|
| $1,y^2,yz,z^2$ | $(0.00275,0.00276)$ |
| $y^2,yz,z^2,xy,xz,x^2-1$ | $(-0.00229,-0.00228)$ |
| $x-1,y,z$ | $(0.8139,0.8140)$ |
| $p_2,p_4$ in directions $x-1,y$ at $w$, omitting row factors $2,4$ | $(3.0934,3.0935)$ |
| $T(z^4/(y-z))$ | $(0.5277,0.5279)$ |

The unit $v=y-z$ has three positive and two negative real entries.
On the old four-dimensional $V$, $Q_v$ has signature $(2,2)$.
Indeed $T(vab)$ has signature $(5,4)$ on the product algebra.
Passing to $M^\perp/M$ removes two hyperbolic planes. The last
condition $T(xz^2)=0$ removes the positive vector $z^2/v$ by the last
test, leaving $(2,2)$. Here $z^2/v\in M^\perp$ by $T(M^3)=0$.

### 1.3. Making a simple split member [proof-review]

Append $n-9$ real slots with $x=1$, $y=z=0$. All equations persist,
including $C=0$ since $\tau=1$. Require all the new coordinates of
the variable $x$ to be equal. At this initial flag that gives a slice
of $V$ of vector dimension five, formed from the old quotient and
one common extra coordinate. The flaw in simply using this slice
is that the quadrics have a common vertex.

To remove it, give **one** new slot $y=z=\epsilon$ and keep all
other new $y,z$ zero. Correct the old $y,z$ by $O(\epsilon)$ so that
$T(M)=T(M^3)=0$. This is possible by the first minor in §1.2.
Specifically, $T(y)=T(y^3)=0$ has derivative rows $1,y^2$ up to
scalars under the nondegenerate trace pairing. With $y$ fixed the
four equations for $z$ have rows $1,y^2,yz,z^2$. The same ranks
also permit approximation over $F$, first by a cubic, then by a
quadric and cubic after two linear equations.

For precision about quotients, use two old-coordinate linear
conditions complementary to $M$ to choose representatives of $x$.
Choose their common kernel to contain the initial $x$ and complement
$M$ on the old algebra. Impose those conditions and the equal-extra-slot
constraint **on the representatives** throughout. By the second minor,
the six equations (1) have independent gradients in the old coordinates
at the initial point. These gradients annihilate $M$ there, so they
remain independent on the complement. The implicit function theorem
continues a solution of (1) on the slice, and the projective intersection
of its two quadrics and cubic stays a smooth real curve locally. The
last-plane intersection persists by the fourth test.

Use $Q_{y-\lambda z}$ on the five-dimensional slice. In a moving
basis with four vectors having extra coordinate zero and one having
extra coordinate one, its matrix near $\lambda=1$ has blocks
$$
 \begin{pmatrix}
 D & O(\epsilon^2)\\
 O(\epsilon^2) & \epsilon(1-\lambda)+O(\epsilon^4)
 \end{pmatrix}.
$$
Indeed, the three linear constraints $T(xM^2)=0$ cost only
$O(\epsilon^2)$ in the old coordinates for the last vector. The
complementary conditions are homogeneous there. Choose the four other
vectors by continuing an old basis. All choices can be real analytic
in $\epsilon$ by linear elimination and the implicit function theorem.
At $(\epsilon,\lambda)=(0,1)$ the block $D$ is split and nonsingular
by §1.2. Dividing the determinant by $\epsilon$ gives at $\epsilon=0$
the function $(1-\lambda)\det D(0,\lambda)$. Its simple root at one
persists for small positive $\epsilon$. The full quadric there has
rank four and inertia $(2,2,1)$ counting the kernel last.

Now fix such an $\epsilon$. All needed conditions are open, including
the simple determinant root, the two transversality conditions and
the dimensions. Approximate the line over $F$ as above, and the
linear slice and section by $F$-linear data in a basis of $K$.
In particular **no split-coordinate functional needs to be over $F$**.
The three linear conditions defining $V$ have constant rank locally.
The nearby real solution of (1) is at this point only a real solution.

### 1.4. Obtaining the solution over $F$ [proof-review]

The determinant root is now over $F$ by degree five. The split cone
has both rulings over $F$ by diagonalization and positive square roots.
Its vertex misses the other quadric because the derivative of the
determinant at the root is a nonzero scalar times that quadric on
the kernel vector. Projection from the vertex is therefore finite
on the common zero set of the two quadrics. On the smooth real arc
cut out further by the cubic, at least one ruling parameter varies.
Near an unramified point of that arc choose the parameter in $F$.
The corresponding ruling plane cuts the other quadric and cubic in
a locally transverse real intersection of degree at most six. Thus
we can take $x$ over $F$ as close to the continued solution as needed.
This is the split-cone argument of
[real-octics §3.3](../imports/codex-2026-12/workspaces/2026-12-12_can/outputs/real-octics.md).
Finally apply the degree-eight intersection in §1.1. The coefficient
of $z$ stays one in this chart, so $w$ is nonzero by independence.
This proves Theorem 1.

## 2. A uniform consequence for the wall [proof-review]

**Theorem 2.** For $F=P$ or $P_{\rm Alg}$, every smooth plane curve of
degree eleven over $F$ has $F$-points dense in its real locus. More
generally the same density holds in the smooth real locus of any
geometrically integral projective hypersurface of positive dimension
and degree at most eleven over $F$, assuming in degree eleven that the
singular locus has codimension at least two in the hypersurface.

Here is the ingredient that avoids prescribing a signature on the
input. Asking to avoid **all** real points is a different question
even in even degree, as in
[On a property of real plane curves of even degree](https://personal.math.ubc.ca/~reichst/real-plane-curves.pdf).

**Lemma.** Every smooth real projective plane curve of degree $d\ge5$
has a transverse real line section containing at least two nonreal
conjugate pairs.

*Proof.* Suppose not. Even a special real line cannot contain two
distinct conjugate pairs, since nearby generic lines preserve the
nonreal intersections in disjoint neighborhoods. Nor can it be
tangent at two distinct real points. In local real coordinates at a
contact of order $m\ge2$, displace the line by a small amount on a
side producing a nonreal pair. Indeed, rescaling the parameter by
$\delta^{1/m}$ gives a limiting equation $cT^m=k\ne0$. For $m=2$
choose $k/c<0$ and for $m>2$ either sign works. The two displacements
can be chosen independently to first order since linear forms on the
line separate the two points. Again perturb to transversality.

Let $b$ be the number of real components and $g=(d-1)(d-2)/2$.
The quotient surface $S=C(\mathbb C)/\text{conjugation}$ has $b$
boundary circles and Euler characteristic $1-g$ (double along the
boundary in the Euler characteristic count). Its interior embeds in
the real dual plane by sending a nonreal pair to its joining line.
The map is continuous and injective by assumption, hence an embedding
by invariance of domain. Remove a thin boundary collar. This compact
core has the same Euler characteristic and embeds in $\mathbb{RP}^2$.
The complementary compact surface has Euler characteristic $g$ by
additivity along circles, with at most $b$ components, each of Euler
characteristic at most one. Thus $b\ge g$. With empty boundary an
embedding would have to fill the projective plane, already impossible.

At most one real component is one-sided, because two nonzero
mod-two homology classes of curves in $\mathbb{RP}^2$ have nonzero
intersection. The other $k\ge g-1$ components are ovals. Each is
met an even number of times by a transverse line. These are also the
usual [real plane curve conventions](https://www.math.stonybrook.edu/~oleg/VersoTeX/Show/EarlyTopRealAlg/es.html).

For ovals $A,B$ draw an arrow $A\to B$ if a tangent of $A$ meets $B$.
Then **every** tangent of $A$ meets $B$, since the tangent family
is connected and there is no common tangent. At least one arrow
occurs for each pair. Indeed the set of lines meeting $A$ is path
connected, being the image of the pencil bundle over $A$. Join a
tangent of $A$ missing $B$, if there is one, to a line through a
point of each oval in this set. At first contact with $B$ the line
is tangent to $B$ and meets $A$.

Each tangent spends at least two intersections on its own oval and
two on every other oval it meets. Hence
$$
 \binom{k}{2}\le k\lfloor(d-2)/2\rfloor,\qquad
 g-1\le k\le1+2\lfloor(d-2)/2\rfloor.
$$
This is impossible for $d\ge5$. For $d=11$ the inequalities read
$44\le k\le9$. This proves the lemma.

*Proof of Theorem 2 for smooth plane curves.* Choose a nearby line
over $F$ in the open set from the lemma, avoiding infinity in the
chosen parameter on the line. Odd degree gives a real point and §1
puts it in $F$. For $F=P_{\rm Alg}$ this uses algebraicity over
$\mathbb Q$ of the resulting coordinates. Project from this point.
The residual degree is ten, hence every real point in an unramified
$F$-fibre is in $F$ by [D9–D10](D9-D10-quintic-graphs.md). Approximate
on each real arc away from the finite ramification set. This reaches
all components. It includes smooth plane curves of genus 45.

**Scope of the hypersurface extension.** For degrees at most ten,
take nearby transverse lines. For degree eleven the same plane-section
argument applies **when the hypersurface has singular locus of
codimension at least two in the hypersurface**. General plane sections
then avoid the singularities and are smooth by transversality. Through
a smooth real point of the hypersurface start with a real plane
transverse there. Nearby planes retain real intersections nearby by
the implicit function theorem, and the good planes over $F$ are dense
in this open set. Use the plane result on one of them. In particular
this includes all smooth hypersurfaces. No assertion about a singular
plane curve of degree eleven follows from this argument.

This decides (MS-C) for this class. It gives no deduction of real
closedness from bounded-degree sections. In particular §1 gives
no root of an arbitrary totally real degree-eleven field, and the
[totally real symmetric criterion](../algebraic/Wall-Sym.md) still
requires unbounded degrees. The conclusions use $P$ and its algebraic
part only. The four-trace lemma itself holds over $M_8$, but the graph
crossing is not a rule for $M_8$ or $M$.

## 3. Why the same two drawings stop here [proof-review, exact]

For degree eleven with nine or eleven real roots, $X^{11}=$ sextic is
unavailable as a direct degree-preserving reduction. The seventh
derivative of the difference is a positive multiple of $X^4$. Its
sixth derivative is strictly increasing, so there are at most seven
distinct real roots by Rolle. A nonconstant element in a field of
prime degree eleven is primitive, so its distinct real embeddings
cannot coalesce.

For the other drawing, put $G=X^{12-n}\chi_w(X)$ for $n=11,12$.
The existing odd-trace construction $p_1=p_3=p_5=0$ gives exactly
$$
 G=E(X^2)-e_7X^5-e_9X^3-e_{11}X,\quad
 E(U)=U^6+e_2U^5+e_4U^4+e_6U^3+e_8U^2+e_{10}U+e_{12}
$$
with $e_{12}=0$ when $n=11$. Newton gives $e_7=p_7/7$.
[The script](scripts/sextic_reach.py) prints the exact formal supports,
including after $p_7$ is killed. Then and only then for this prescribed
parametrization the partner $(t^2,e_9t^3+e_{11}t)$ is cubic. A $P$-line
in $V(p_1,p_3,p_5)$ would suffice since $p_7$ is odd on it. A line
is not necessary. The real issue is producing any nonzero $P$-point
of $V(p_1,p_3,p_5,p_7)$ in the field. Nothing here rules out a different
crossing or a tower.

At the real template of §1.2 the two appended zero slots give actual
nonzero degrees $11,6,5,4,3,2$ [interval]. These zeros are features
of the template only. At a field solution the constant term must be
nonzero. No factor of the template is used to lower the endpoint degree.
