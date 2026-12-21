# Two nearby poles remove the degree descent

2026-12-21 · Codex (GPT-6) · Front 4 · Full $P$ · [proof-review]

**Theorem 1.** Let $F\subseteq P$, let $s$ be real algebraic of degree
$n\ge5$ over $F$, and put $K=F[s]$. Suppose that in this presented
field we have
$$
 Q_j=(T-p_j)^2+q_j^2,\qquad \rho_j^2=Q_j(s),\qquad
 p_j,q_j^2\in F,\quad q_j>0,\quad \rho_j\in K
 \qquad(1\le j\le n-3)
$$
with the $Q_j$ distinct. Then **$s\in P$**. After the supplied data,
field operations and rational choices suffice to specify two drawings
up to **one real quadratic** and the elementary normalizations in the
drawing. No induction hypothesis on smaller degrees, parity condition,
or polynomial content test is required.

This strengthens [Moving Line §§1–2](Wall-Offset-Moving-Line.md).
At $n=[P(s):P]$ it lowers the unconditional threshold of
[Certificate, Theorem P(a)](Wall-Offset-Certificate.md) from $n-2$
to $n-3$. Section 4 gives consequences for arbitrary inputs.
It remains open how to supply enough simultaneous squares.

## 0. Mechanism and relevance gate

The uniform test is acquisition from $n-3$ square forms **for every**
presented field and every real embedding as above. In the older
line construction a degree-$(n-1)$ direction equation might have no
real root, or its real roots might themselves be unavailable. Try
crossing two offset curves whose cubic bases have slightly different
poles. They share all the ellipse columns, so one changes a linear
map by rank at most two. To force a real eigenvalue we need actual
variation of a determinant ratio and rank one to first order.
A constant ratio for all directions, a nonreal residual spectrum
for every pair of poles, or coincident arcs at the proposed crossing
would defeat the argument. Success is an actual drawing, even if
both individual direction equations are inaccessible.

A separate test of [Double Offsets §8](Wall-Double-Offsets.md)
asks whether a single offset normalization can cover a witness curve
of the supplied polynomial. A positive answer would give a new
source of the simultaneous squares by sampling. A negative answer
must treat maps of unbounded degree and distinguish the tangent
maps of the allowed bases from arbitrary rational maps. We will
compare the permutation of four-element subsets of the branch
points with the fields of definition of torsion on the source.
This test concerns whole curves and cannot rule out our isolated
crossings or an arithmetic choice of coefficients.

## 1. Two coordinate matrices [proof-review]

Write $W=K/F$ for the quotient **vector space**, $N=n-1$ for its
dimension and $m=n-3=N-2$. Use a power basis, dropping the constant
coordinate in $W$. For a support function $h$ write
$$
                 Z(h)=(h',Th'-h).
$$
At $s$ use $h_j(s)=\rho_j,\ h'_j(s)=(s-p_j)/\rho_j$.
These are the germs of the corresponding signed square roots at
the chosen real embedding. For a finite free pole $z$ use the list
$$
     h_1,\ldots,h_m,\quad g_z=(T-z)^{-1},\quad
                   k_z=(T-z)^{-2}=\partial_z g_z .
$$
The columns of $X_z,Y_z:F^N\to W$ are the two coordinates of $Z$
at $s$, reduced modulo constants. These matrices require no real
evaluation of $s$. Dropping the constants allows a translation
in the plane, to be restored after finding the coefficients.

If $X_z$ is identically singular, take a rational pole and a
nonzero kernel vector. The corresponding first coordinate is
constant **at the chosen algebra element**, giving a vertical
line intersection by §3. So assume it is generically invertible.
For $c$ a free direction put
$$
   D(c,z)=\det(Y_z-cX_z),\qquad
   B_z=(Y_z-cX_z)X_z^{-1}.
$$
Here $B_z$ acts on $W$ and depends on $c$. The coefficient of
$c^N$ in $D$ is $(-1)^N\det X_z$.

**Lemma 2.** $D(c,z)/\det X_z$ is nonconstant in $z$.

**Proof.** Otherwise $D(c,z)=A(c)\det X_z$ for a nonzero polynomial
$A\in F[c]$ of degree $N$. In split coordinates with slots $t_i$
the determinant is, up to a nonzero fixed scalar, the determinant
with the constant column restored and the other columns evaluated
in all $n$ slots. Only the last two columns depend on $z$. They are
$$
 v_i=-2/(t_i-z)+(c-z)/(t_i-z)^2,\qquad w_i=\partial_z v_i.
$$
Thus $D$ tends to zero at infinity and has at least one pole,
necessarily at some $t_i$. At this slot put $e=z-t_i$ and
$\delta=c-t_i$. Expanding in row $i$ gives, up to a common sign,
$$
 D=v_i\partial_z M-w_i M+H,\qquad
 v_i=\delta/e^2+1/e,\qquad w_i=-2\delta/e^3-1/e^2 .
$$
Here $M$ is the minor on the other rows using $v$ as last
column, with $M,H$ regular in $e$. Write $M=\sum M_r(c)e^r$.
The three possible polar coefficients, in order, are
$$
       2\delta M_0,\quad M_0+3\delta M_1,\quad
                       2M_1+4\delta M_2 .                  \tag{1}
$$
The **first nonzero** one is divisible by $c-t_i$, including
when the apparent pole order drops once or twice. In the proposed
product that coefficient is a nonzero scalar times $A(c)$.
This forces $A(t_i)=0$, impossible since
$[F(t_i):F]=n>N$. $\square$

## 2. A real quadratic for the placement [proof-review]

Choose rational $c,w$ such that $X_w,B_w$ are invertible and
$\partial_z\det B_z|_{z=w}\ne0$. Lemma 2 and characteristic zero
give a nonempty open set, so exact enumeration suffices. In fact
$N$ distinct rational directions suffice to find one with variation,
since the derivative has degree at most $N-1$ in $c$.
For another pole $z$ form the endomorphism of $W$
$$
                A_z=(B_z-B_w)B_w^{-1}.
$$
It has rank at most two. Indeed $B_z-B_w$ kills the $m$
independent first columns of $X_w$, which do not move. Moreover
$$
    B'_w=(Y'_w-cX'_w-B_w X'_w)X_w^{-1}
$$
has rank at most **one**. The first $m$ differentiated columns are
zero, and differentiating the next column gives the last one,
which cancels in the parentheses. Consequently
$$
 A_{w+h}=hR+O(h^2),\qquad \operatorname{rank}R\le1,\qquad
 \operatorname{tr}R=
 \left.\frac{\partial_z\det B_z}{\det B_z}\right|_{z=w}\ne0 .
$$
The trace identity follows by expanding $\det(I+A_{w+h})$.
The **entire** characteristic polynomial is
$$
 T^{N-2}\big(T^2-aT+b\big),\quad
 a=\operatorname{tr}A_z,\qquad
 b=\tfrac12(a^2-\operatorname{tr}(A_z^2)).                 \tag{2}
$$
All higher principal minors vanish. Since the two-row minors
of $R$ vanish, $b=O(h^3)$ whereas $a=h\operatorname{tr}R+O(h^2)$.
Thus $a^2-4b>0$ for sufficiently small nonzero real $h$.
Try $h=1,1/2,1/4,\ldots$ until both matrices at $z=w+h$
are defined and invertible, $a\ne0$ and the discriminant is positive.
This terminates by the displayed estimates.

Take a nonzero root $\lambda$ of the quadratic in (2).
It cannot be $-1$ because $I+A_z=B_z B_w^{-1}$ is invertible.
Take a nonzero eigenvector $y$ over $F'=F(\lambda)$ and put
$$
       u=B_w^{-1}y,\qquad d=X_z^{-1}u,\qquad e=X_w^{-1}u .
$$
All vector spaces here can be extended by scalars to $F'$.
By construction,
$$
 X_z d=X_w e,\qquad (Y_z-cX_z)d=(1+\lambda)(Y_w-cX_w)e .
$$
Restoring constants, let $Z_z(d)$ denote the actual pair of
functions for the first list with coefficients $d$, and similarly
for $Z_w(e)$. In $K\otimes_F F'$ we have
$$
 Z_z(d)(s)=b_0+L Z_w(e)(s),\qquad b_0\in(F')^2,\qquad
 L(X,Y)=(X,(1+\lambda)Y-\lambda c X).                     \tag{3}
$$
Compute $b_0$ as the two discarded constant coefficients.
The tensor identity holds at the chosen real embedding, even
if the tensor product is not a field. Crucially $L$ changes
the slope $s$ to $s+\lambda(s-c)\ne s$.

## 3. Why these crossings are legal and isolated [proof-review]

Use [Ampleness, Lemma 1](Wall-Offset-Ampleness.md) and the pole
base of [Moving Line §1](Wall-Offset-Moving-Line.md). For clarity,
the last two support terms $A g_z+B k_z$, in parameter
$r=1/(T-z)$, have coordinates
$$
             X=-Ar^2-2Br^3,\qquad Y=zX-2Ar-3Br^2 .
$$
This is a cubic Bézier on the selected interval, with endpoints
of the parameter in $F'$ for rational slope endpoints. When
nonzero, its derivative in $T$ can vanish at $s$ only if
$2A(s-z)+6B=0$, impossible since $[F':F]\le2<n$. Reverse the
tracing or the offset signs as needed. Each signed square root
adds the ellipse displacement
$$
 \frac{1}{\rho_j(T)}(T-p_j,\ p_jT-p_j^2-q_j^2)
$$
with its own coefficient, by applying an inverse linear map,
offsetting and undoing the map. Choose signs at the intended
embedding by real algebraic comparisons, or use all signs with
isolating intervals. Add a large circle guard $R_0 N(T)$ with
$N(T)=(T,-1)/\sqrt{1+T^2}$ before the ellipse steps, starting
with that arc if the cubic is absent. Its first derivative in
the first coordinate is positive. A sufficiently large integer
$R_0$ makes every guarded partial arc regular and injective on
a sufficiently small closed rational slope interval around $s$.
Subtract the guard by one last offset. These are offsets of
whole regular input arcs. Apply the translation and invertible
linear map of (3) after drawing the second curve.

For any nonzero coefficient vector the arc is nonconstant.
Indeed $Z'(h)=h''(1,T)$, and an affine-linear support identity
would force all radical coefficients to vanish by flipping a
single sign at its disjoint pair of branch points over
$\mathbb C(T)$. The principal parts at the pole then force
both remaining coefficients to vanish. In particular the first
coordinate is nonconstant, as needed in the vertical case.
At $s$ the first nonzero Taylor term of a displacement is a
nonzero multiple of $(1,s)$, even if $h''(s)=0$, by integrating
the derivative. The second arc after placement has a different
limiting line by (3). Disjoint small cones around the two
unoriented lines give an isolated intersection on sufficiently
short intervals. No assertion of nonzero final velocity is needed.

Read the crossing point $D$ on the first curve. Intersect its
guarded predecessor with the circle of centre $D$ and radius
$R_0$. If the distance were identically $R_0$ nearby,
differentiation and regularity would give displacement $R_0 N(T)$
with the sign fixed at $s$. The unguarded arc would be constant,
a contradiction. Shrink the original interval if needed. The
resulting point minus $D$ gives $R_0 N(s)$, hence $s$ by taking
minus the ratio of its coordinates. Rational windows can be
selected by algebraic sign and isolation tests on the finite
input, without inserting $s$ as a drawing constant.

This proves Theorem 1. The endpoint in the two-curve case is the isolated intersection
(3) and guard readout. The only eigenvalue equation used has the
degrees in (2), within the positive square-root rule. The other
operations are cubic Bézier, ellipse, affine change, restriction,
offset and isolated intersection in [Defs](../../Pptc/Defs.lean)
and [Basic](../../Pptc/Basic.lean), as checked in the
[engine inventory](ledger/FRONTS/engines-and-ppt-primitives.md).
No rule for adding arbitrary curves is used.

## 4. From an arbitrary input to the new threshold [proof-review]

* **First form and the remaining task.** Given the presentation
  $F[x]$ of degree $n$, take $u=x+r$ and
  $s=(u-u^{-1})/2$. Test invertibility of $u$ and the power
  basis of $s$ in the algebra. By
  [Moving Line §3](Wall-Offset-Moving-Line.md), at most
  $n+2\binom n2$ integers fail. This gives $s^2+1=((u+u^{-1})/2)^2$.
  The theorem needs **$n-4$ further distinct forms** at this
  same slope and no smaller-degree oracle. Recover $x$ in the
  retained power basis. This is a sufficient task for every input.
  There is no assertion that the other forms always exist.
* **Positive definite orbit.** In
  [Certificate, Theorem P(b)](Wall-Offset-Certificate.md) one
  form with at least **$D-3$** conjugates suffices, retaining
  its totally real field and total positive definiteness
  hypotheses. Indeed, over the Galois field $\tilde E$ there,
  evaluate each conjugate witness at the chosen real root $s$.
  Divide out its scalar by a square root in $\tilde E$. Each
  resulting square root is real by positivity and belongs to
  $(\tilde E\cap\mathbb R)(s)$ since $\tilde E$ contains $i$
  and is stable under conjugation. Apply Theorem 1 in the
  actual degree $n\le D$, or the degree-eight rule when $n\le8$.
* **Linear shifts.** Suppose $F\subseteq P$ is closed under
  positive square roots, $n=[F(s):F]$ and $s\notin P$. At most
  **$3n-10$** points of $\mathbb P^1(F(i))$, including infinity,
  can have $s-z$ square in $F(s)(i)$, with value $1$ at infinity.
  A finite nonreal shift gives the positive definite quadratic
  $(T-z)(T-\bar z)$ and its square root by multiplying by the
  conjugate. There are at most $2(n-4)$ such shifts. If there
  are $n-1$ real projective shifts, choose the two bounding the
  arc containing $s$ and send these to zero and infinity by
  a real fractional linear $m$ over $F$, with $m(s)>0$.
  Then $r=\sqrt{m(s)}\in F(s)$ and $F(r)=F(s)$. The other
  $n-3$ give $r^2-m(z)$ square in $F(s)$ with $m(z)<0$.
  Indeed the expressions are positive scalar-adjusted ratios
  of the original linear factors at $s$, hence squares over
  $F(s)(i)$ and therefore in $F(s)$, as in
  [Ampleness, Theorem B](Wall-Offset-Ampleness.md).
  This would draw $r$ by Theorem 1. Thus there are at most
  $n-2$ real shifts including infinity, proving the bound.

In particular [Ampleness, Theorem A](Wall-Offset-Ampleness.md)
now needs just **$3D-10$ finite conjugates** of a solvable shift
for a rational polynomial of degree $D$ instead of $3D-7$.
For an entirely real orbit the number is **$D-2$** and for an
entirely nonreal orbit it is **$2D-7$** as a sufficient count
(a full nonreal orbit has even size). Apply the preceding
argument with $F=L$, since $L(i)=\mathbb Q^{\rm solv}$ contains
all conjugates of the data and all their scalar square roots.
These counts concern the trivial class. Nothing here improves
the bound for arbitrary nontrivial norm classes.

## 5. Reproducible placements [exact]

[WALL_nearby_poles.py](scripts/WALL_nearby_poles.py) implements
the construction over rational presentations. The function
`placement` returns the two weight vectors in list order,
the placement and translation, or the vertical intersection.
The script uses no approximation to the chosen root. It verifies
the local expansion (1), all supplied squares, the derivative,
the rank and full characteristic polynomial, the quadratic
eigenvector, and both coordinates of (3) modulo the input
polynomial. Run with Python 3 and SymPy, assertions enabled.

For reproducible nonsplit data take $v=a u^3+b u^2+d u+1$,
$$
 g(u)=\frac{v^2-(u^2-1)^2-4k u^2}{u},\quad
 s=(u-u^{-1})/2,\quad
 \rho_1=(u+u^{-1})/2,\quad \rho_2=v/(2u).
$$
The script changes to the $s$ power basis and passes only
the polynomial and the two witnessed forms to the placement routine.
The two checks $(a,b,d,k)=(1,1,2,4),(1,0,-6,2)$ have group
$S_5$ and respectively one and five real roots. In both checks
$(w,z,c)=(0,1,0)$ and the rank is two.

The first input is
$$
 128T^5+256T^4+464T^3+512T^2+336T+135 .
$$
Both individual direction quartics have **zero real roots**,
with invertible vertical projections. Yet the characteristic
polynomial in (2) is
$$
 T^4+\frac{283040351774224}{482198608869705}T^3
      -\frac{345077829258592}{7232979133045575}T^2 .
$$
The second input is
$96T^5+120T^4-196T^3-259T^2+16T+56$.
Its two direction tests each have four real roots.
The same placement works with all five embeddings and their
specified signs, using separate windows. A third check
$(1,-4,-1,9)$ at $w=c=0$ has **negative** discriminant
at $z=1,1/2$ and positive discriminant at $z=1/4$.
The checks concern proof steps in already available degrees.
They give no new degree closure, execution of actual strokes,
or independent audit of the general proof.

## 6. Higher covers of the two square curves [proof-review]

Here is the other outcome of the gate in §0. The scope of the
base curve matters. We do not allow a completely arbitrary
rational tangent map in this assertion.

**Theorem 3.** Let $f\in\mathbb Q[T]$ be separable totally real
of degree $D\ge5$. Consider either the projective linear-shift
curve $C_f$ or the normalization of the affine square curve
$v(T)^2=V-T\bmod f$ of [Double Offsets §§5–6](Wall-Double-Offsets.md).
Suppose the normalization of an algebraic offset arc maps
nonconstantly to this target over the available constants.
Allow arbitrarily many real affine changes and signed offsets
on a rationally parametrized base with tangent slope $t(u)$
of either of these types, up to fractional linear change:

1. $\deg t\le5$,
2. a monomial $a u^r$ with $r$ a nonzero integer.

Then **every root of $f$ belongs to $P$**, regardless of the
degree of the map onto the target. The same implication holds
for sign twists preserving the branch action. Conversely, for
the two untwisted targets, if the roots are available there
is already a birational drawing.

The listed types include the rational algebraic bases in
[Defs](../../Pptc/Defs.lean) used for offsets. A degree-six
polynomial graph has slope of degree at most five, a cubic
Bézier at most two, a conic rationally parametrized by lines
through a point at most two, and a rational power curve has
monomial slope. For a bilinear image of a circle, write the
coordinates as $A/(1+u^2)^2,B/(1+u^2)^2$ with numerators of
degree at most four. The derivative numerators after clearing
the common cube are $(1+u^2)A'-4uA$ and its analogue for $B$,
of degree at most four. This includes the straight-guide pieces
in [Bilinear](../../Pptc/Warp/Bilinear.lean). A constant tangent
gives a line. The theorem makes no assertion for arbitrary
warps, arbitrary rational base curves, or transcendental arcs.

### 6.1. Galois action seen on curves

Work over $k=P(i)$, or $P_{\rm all}(i)$ if transcendental
drawing constants are used, with all maps and parametrizations
defined over $k$. This field contains every complex radical of
each of its elements. Use polar coordinates, positive radicals,
angle division and sine and cosine, as in
[Sweeps §1](Wall-Offset-Sweeps.md) and
[Basic](../../Pptc/Basic.lean). In the algebraic case the real
and imaginary parts of the output are algebraic. Thus every
finite Galois group over $k$ is perfect. Indeed a nontrivial
abelian quotient would give a cyclic extension of prime degree,
impossible by diagonalizing a generator on that extension
using the roots of unity in $k$.

For a smooth projective curve $T$ write
$V(T)=T_2(\operatorname{Jac} T)\otimes_{\mathbb Z_2}\mathbb Q_2$,
the rational 2-adic Tate module. We use the rank and reduction
description in [Milne, Abelian Varieties, I §7](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=40).
For a nonconstant map $T\to Y$, pullback injects $V(Y)$ into
$V(T)$ since pushforward after pullback on divisor classes
is multiplication by the degree. Tensoring with $\mathbb Q_2$
is important here, since the degree may be even.

For a geometric elementary abelian 2-cover of a line, decompose
$V$ into character spaces by the sign involutions. The trivial
space vanishes. Each other space is the pullback from the
corresponding double cover. Indeed for a subgroup $H$, pullback
after pushforward from the quotient is $\sum_{h\in H}h$ on
divisor classes, including at points with stabilizers. Division
by $|H|$ projects to the invariants. Apply this to the whole
group and to each character kernel.

On the target the branch set $\mathcal B$ consists of the $D$
roots for $C_f$ and also infinity for the affine version.
Inertia signs have just the one product relation, by the
independence of ratios of distinct linear factors for $C_f$
and of the factors themselves in the affine case.
Characters correspond to even subsets of $\mathcal B$.
Each four-subset gives a double cover branched at four points,
hence genus one and a nonzero character space of dimension two.
These **distinct subspaces** are permuted as the subsets are,
even when some elliptic quotients are isogenous. The action on
four-subsets is faithful for $|\mathcal B|\ge5$, since the
intersection of those containing a given letter is just that
letter. Consequently the Galois image on $V$ of the target
has the permutation group of the roots as a finite quotient.
This argument also applies to twists by signs, which do not
change conjugation on the geometric deck group.

### 6.2. What the source can supply

By [Double Offsets, equation (10)](Wall-Double-Offsets.md)
the offset normalization is dominated over $k$ by a smooth
model $T$ of
$$
              k(u)(\sqrt{q_j(t(u))}:j),
$$
where the $q_j$ are positive definite quadratic polynomials.
One may take a field of germs on the selected arc. A product
that becomes square over algebraically closed constants was
already square over $k(u)$ by factoring on the rational line
and taking a square root of the constant. Thus the extension
has the same degree geometrically and all sign automorphisms
are defined over $k$. No identification of the image field
with the parameter field is needed.

Let $H/k$ be the joint splitting field of the inverse images
under $t$ of the roots of the $q_j$. These roots are already
in $k$. Poles of $t$ have even order in each radicand, so all
branch points on the parameter line are defined over $H$.
For a monomial slope $H=k$. Otherwise $H$ is a compositum
of splitting fields of polynomials of degree at most five.

Over $H$, every character double cover of $T$ has rational
2-torsion on its Jacobian. This follows from the description
by even subsets of the branch points modulo complements in
[Zarhin §4](https://arxiv.org/pdf/math/9909052#page=4),
moving a branch point to infinity. A constant quadratic twist
does not affect 2-torsion. The action on each integral Tate
module therefore lands in the kernel of reduction modulo two,
a pro-2 group by the successive congruence subgroups. The
character decomposition shows that the image over $H$ on
$V(T)$ is pro-2 as well. In particular, if there is a map
as in Theorem 3, the image over $H$ on the target root set
is a **2-group** by §6.1 and the injection. The finite action
on the character subspaces is continuous, since the subspace
stabilizers are closed of finite index.

### 6.3. The quintic exception and reality

Let $G$ be the splitting group of $f$ over $k$ and $U$ its
normal 2-subgroup given by restriction of the absolute Galois
group of $H$. Then $G/U$ is a quotient of $\operatorname{Gal}(H/k)$.
Each individual splitting group defining $H$ is trivial or
$A_5$. Indeed it is a perfect subgroup of $S_5$, hence lies
in $A_5$, whose proper subgroups are solvable. For the latter
fact, an intransitive subgroup embeds in a product of symmetric
groups of degrees at most four. A proper transitive subgroup
has order $5,10,15,20$ or $30$, the last impossible by simplicity,
and the other orders have a normal Sylow 5-subgroup.
The compositum group is a product of copies of $A_5$. Adjoin
the fields one at a time. Each nontrivial field is already
contained or has trivial intersection with the preceding
compositum by simplicity, giving a direct product in the latter
case.

If $G\ne1$, perfectness rules out $G=U$. So $G$ would have an
$A_5$ quotient, by taking a simple quotient of $G/U$.
But the splitting field of the totally real $f$ over the real
constants $P$ (respectively $P_{\rm all}$) is real and has
the same group $G$, since adjoining $i$ is disjoint. Such a
quotient would give a real degree-five extension by the subgroup
$A_4$, contradicting the degree-five rule
[Lean] in [Basic, root_Pconstructible_le_five_coeffs](../../Pptc/Basic.lean#L1109).
Thus $G=1$. In either version the real algebraic roots then
lie in $P$. This handles the sextic graph without assuming
that $P(i)$ solves arbitrary complex quintics.

Conversely, with all the roots present, take
$s^2=V-\max\alpha_j$ on the affine curve. The other radicals
have squares $s^2+b_j$ for distinct positive $b_j$.
On $C_f$ divide the coordinates by the one at
$\alpha_1=\min\alpha_j$. With $z=-1/(V-\alpha_1)$ the remaining
squares are $1+(\alpha_j-\alpha_1)z$. Scale by the positive
leading coefficients and use the smallest shift as the
origin. In both cases [Double Offsets (1)](Wall-Double-Offsets.md)
gives a birational offset model, with the slope recovered from
the tangent and the individual radicals separated by signs.
$\square$

The argument does **not** assume the alternating group survives
preparation. It also does not treat a further arbitrary cover
of the offset source, two curves intersected at isolated points,
or a general nonlinear curve of positive forms on the surface
$S_f$. In particular it has no negative implication for real
closedness.

## 7. Trying one fewer square [proof-review]

Keep only $n-4=N-3$ witnessed forms. We can still make two
drawings with different poles. Now $X_z$ has just $N-1$ columns
in $W$. The inverse in §1 is unavailable. Here is a way to do
the comparison without an inverse, and the exact remaining test.
It uses only available constants and two three-dimensional
vector spaces, regardless of $n$.

Choose two independent real linear coordinate functionals over
$F$ on the plane, and work in these coordinates throughout.
For the two coordinate matrices write
$$
 X_z=[X_*\,|\,C_z],\qquad Y_z=[Y_*\,|\,D_z],
$$
where the stars are the shared ellipse columns. Suppose these
two shared blocks are injective. In fact a kernel in either
already draws $s$ by the corresponding line. In the respective
quotients $W/\operatorname{im} X_*$ and $W/\operatorname{im}Y_*$
of dimension three, denote the remaining blocks by
$\bar C_z,\bar D_z$. If either drops rank we again have a line
construction. Take distinct available poles $z,w$ for which
the two projective lines of $\bar C_z,\bar C_w$ are different.
Find the unique common point and choose nonzero two-vectors
$a,b$ by linear algebra so that
$$
           \bar C_z a=\bar C_w b\ne0.
$$
**Sufficient test.** If the two nonzero three-vectors
$\bar D_z a,\bar D_w b$ are proportional with ratio
$\mu\ne1$, then $s\in P$ using only linear algebra for the
placement. The same test works over any available real field
extension for which $s$ has not already become available, using
scalar extension of the original matrices.

Indeed there exist unique $l,r$ satisfying
$$
 X_* l=C_w b-C_z a,\qquad
 Y_* r=\mu D_w b-D_z a .
$$
Solve $d-e=l,\ d-\mu e=r$ for the two vectors of ellipse
weights. The drawings with weights $(d,a),(e,b)$ agree up to
translation after scaling the second ordinate by $\mu$.
Both are nonconstant by their nonzero cubic data. The two
eigenlines of this scaling have available directions, so neither
can be the missing tangent. Section 3 acquires $s$. If both
sets of projective lines are distinct, the test amounts to
checking that the intersection in the second plane pulls back
to the same two projective parameters as the intersection in
the first plane, followed by the scalar check.

Agreement in the first quotient alone leaves
two proportionality equations in the second. The nearby-pole
trace calculation only guarantees a real eigenvalue for **square**
coordinate matrices. It gives no simultaneous vanishing of
these two equations. A construction may vary the two coordinate
directions as well as the two poles. This is an optional route
to reducing the number of witnesses again. The main arithmetic
task is still to supply simultaneous forms at the generator of
an arbitrary input. In particular one can use individual points
of $S_f$ without parametrizing $C_f$, or try a source with
varying coefficients as in
[Reciprocal Extensions §5](Wall-Reciprocal-Extensions.md).
