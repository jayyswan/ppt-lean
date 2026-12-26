# Recovering a hidden offset tower and its square witnesses

2026-12-25 UTC · Codex · Beyond octics, full $P$

**What applies to an arbitrary polynomial [proof-review].** For
each irreducible input of degree $n\ge11$ with a real root, §7
constructs a finite system with a simple real solution. Its
$k=\lceil(n-1)/3\rceil$ positive definite forms give both the
square witnesses and an equation a single offset tower can draw.
The centre problem has degree $k$. Section 8 iterates this to
degree ten. Over number fields the auxiliary coefficient field
can keep the entire original Galois group unchanged. **Constructing
that field in $P$ is open.** For the restricted coefficient families
in §§1–6 the inverse instead recovers the parameters over the input
coefficients. Section 5.2 is an exact polynomial-to-witness replay.

## 0. Uniform question and failure tests

Start with **just a polynomial**, with no roots, graph, slopes, witnesses,
or tower parameters. Can one recover a quintic change of generator
and the individual square certificates used by a hidden sequence of
affine offsets? The uniform target is the vertical line section of
a polynomial graph of any degree from two to six with **arbitrary**
depth $k\ge5$ and independently positioned positive definite forms.
We allow a degree-$k$ equation to separate unordered data. Require
actual root acquisition when those data are real and available.
A successful inverse would give a class of towers where one can
supply the required squares and a relation from coefficients. Failure
of either rank below defeats this inverse. A nonreal hidden list or
a coalescing sign fibre needs a separate test before using any drawing.
This is a sufficient mechanism in unbounded degree. The test does
not presuppose that an arbitrary input has such a presentation.

**Plan before computation.** Write $q$ for the monic slope of degree
$m$ with zero constant, $r_i=q-p_i$, $D_i=r_i^2+b_i$. At the signed
root use $z_i=D_i^{-3/2}$. The norm of
$x-c+\sum a_i r_iD_i z_i$ has degree $(mk+1)2^k$ after clearing.
The tangent space of the coefficient image should recover the span
of the $z_i$ up to a common unit by multiplication by $x^{5m-1}$.
A quadratic kernel with multipliers through degree $6m$ should give
the $D_i^3$ up to simultaneous diagonalization. Test independence
of $1,x^jz_i$ through $8m-1$, and of $1,x$, the proper fractions
with denominators $D_i^3$ and all mixed $x^jz_i z_l$ through $6m$.
Use exact arithmetic at the induction base. If the ranks hold,
adjoin a new offset of small weight and test the degeneration at
each new pole. Failure to force the new directions there would
leave only a bounded calculation. Time box one hour of compute.

## 1. Result [proof-review]

Take $1\le m\le5$, now **$k\ge4$**, and put
$$
 q=X^m+\sum_{j=1}^{m-1}q_j X^j,\quad
 r_i=q-p_i,\quad Q_i(S)=(S-p_i)^2+b_i,\quad D_i=Q_i(q).
$$
For the real drawing require $b_i>0$, $a_i\ne0$, and distinct forms.
Write $A_i=a_i^2$. The input family consists of the monic polynomials
$$
 f=\left(\prod_iD_i\right)^{2^{k-1}}
 \prod_{\epsilon\in\{\pm1\}^k}
 \left(X-c+\sum_i\epsilon_i a_i\,r_i/\sqrt{D_i}\right).
 \tag{1}
$$
Each exponent of a radical in the product is even after cancellation
and at most $2^k$, so the displayed clearing suffices. At infinity
each signed factor has leading term $X$. Thus $\deg f=N=(mk+1)2^k$.

**Theorem 1.** On a nonempty Zariski open of the coefficient image
of (1), the input $f$ determines by rational operations
$$
 q,\quad c,\quad B(S)=\prod_i(S-p_i),\quad
 b(S), A(S)\quad(\deg<k),\qquad b(p_i)=b_i,\quad A(p_i)=A_i .
 \tag{2}
$$
The image has dimension $3k+m$. With the $p_i$ available, the
individual square witnesses up to scalar are obtained in the
quotient algebra **before drawing the root**. For inputs over $P$
with the recovered $p_i$ real and available and $b_i,A_i>0$, every
real root is in $P$. For $4\le k\le10$ all real centres are
automatically available by [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean)
[Lean]. For algebraic inputs the output is in $P_{\rm Alg}$.
For $k>10$ the remaining equation can be a general totally real
polynomial of degree $k$. Always verify (1) after reconstruction.
That identity with admissible real parameters suffices even off
the open set.

The sextic uses $3k+5$ parameters in degree $(5k+1)2^k$. Only
$k$ squares occur, because here we also recover a relation.
See §5 for a sharp test in the slope coordinate and for the failure
of the two-cubic placement on the same witnesses. For comparison,
[Reciprocal Sections §6](../algebraic/Wall-Reciprocal-Sections.md)
recovers linear shifts from a different norm. Here even the
polynomial argument of the quadratics is unknown.

### 1.1. Getting the witnesses and reading the root

Let $x=X\bmod f$. Assume $f$ squarefree and prime to $\prod D_i$.
At each geometric root exactly one sign choice vanishes and that
factor has simple zero. For $U=-\partial_c f\bmod f$ this gives
a unit. Differentiating with respect to the **independent**
parameters of (1), not the inverse functions in (2), gives
$$
 e_i=\frac{2A_i\,\partial_{A_i}f}{U}
       =a_i r_i/\sqrt{D_i},\qquad
 \eta_i=\frac{D_i e_i}{r_i},\qquad
 \eta_i^2=A_i D_i,\qquad x-c+\sum e_i=0.                     \tag{3}
$$
Use the indicated signed branch. We can assume all $r_i$ are
units by avoiding finitely many $c$. Alternatively a zero of $r_i$
has degree at most $m$. These formulas use only differentiation
of a known polynomial in parameters and quotient arithmetic. If
$q(x)$ separates the slots, all witnesses can also be written in
the $q(x)$ basis by linear algebra. This holds generically by §5.

Use the primitive graph $y=E(X)$ with $E'=q$, integrating
coefficients by division. Its degree is $m+1\le6$. The $i$th
displacement has coordinates
$$
 \frac{a_i}{\sqrt{Q_i(S)}}(S-p_i,\ p_i(S-p_i)-b_i),\qquad S=q(X).
$$
Take either sign. It is the signed affine offset of
[Ampleness §1](../algebraic/Wall-Offset-Ampleness.md), applying
the inverse of the matrix with rows $(1,0),(p_i,\sqrt{b_i})$,
offsetting, then undoing the change. Its derivative is
$a_i b_i q'(X)(1,q(X))/D_i^{3/2}$. Work near the desired real
solution. If $q'=0$ there, degree at most four suffices. Otherwise
add a circle normal with coefficient $R$ of sign chosen so
$R q'>0$ there and magnitude large enough to make the derivatives
of the first coordinates of all guarded partial sums positive.
A small rational interval works simultaneously.
Crop the initial graph by that interval and a large rational
height bound. Each offset acts on a whole regular injective arc.
Undo the guard by a final signed offset. Intersect with the
vertical line of abscissa $c$. A root of the nonzero (1) is isolated,
so the crossing can be isolated on a short enough interval.

Intersect the preceding guarded arc with the circle of radius
$|R|$ about the crossing. Constancy of this distance on an interval
would, by differentiation, make the displacement normal and of
fixed sign, hence the last arc constant there. Its first coordinate
cannot be constant $c$ by (1). The isolated circle intersection
thus gives $S$ by the negative ratio of displacement coordinates.
Solve $q(X)=S$ by degree at most five and retain the desired root.
These are precisely the operations of [Defs](../../Pptc/Defs.lean)
and the [toolkit inventory](../algebraic/ledger/FRONTS/engines-and-ppt-primitives.md).
A sign or interval is a finite choice, not an unknown real drawing
constant. No rule for summing arbitrary curves is used.

## 2. Two ranks in the root algebra [proof-review, exact]

Use algebraically closed constants in characteristic zero for the
generic calculation. All spans are over the constants. Work in
$\mathbb C[X]/f$, equivalently the slots of the simple roots.
Put $z_i=1/(\sqrt{D_i})^3$ with the sign in (3). The following
two lists are generically independent.
$$
 \begin{array}{ll}
 \mathcal L:&1,\quad x^j z_i\quad (0\le j<8m),\\
 \mathcal M:&1,x,\quad x^j/D_i^3\quad(0\le j<6m),\quad
             x^j z_i z_l\quad(i<l,\ 0\le j\le6m).
 \end{array}                                                    \tag{4}
$$

**Base [exact].** [sextic_offset_inverse.py](scripts/sextic_offset_inverse.py)
works at 1000003 and 1000033. Use $q_j=j+1$, $c=13$ and the
first $k$ entries of the three lists
$$
 p=(2,3,5,7,11),\quad b=(7,5,4,6,3),\quad a=(3,-2,5,8,-7).
$$
The script multiplies the norm by taking one conjugate pair at a
time. Leaving each radical last gives its inverse as a ratio in
the quotient. It checks the squares, signed equation, degrees,
coprimality, squarefreeness and full ranks. The ranks are the
same at both primes. One nonzero minor over a good prime suffices
for each characteristic-zero lower bound. No irreducibility
inference is used.

| $m$ | $k=4$, ranks $(\mathcal L,\mathcal M)$ | $k=5$, ranks $(\mathcal L,\mathcal M)$ |
|---:|---:|---:|
| 1 | 33, 68 | 41, 102 |
| 2 | 65, 128 | 81, 192 |
| 3 | 97, 188 | 121, 282 |
| 4 | 129, 248 | 161, 372 |
| 5 | 161, 308 | 201, 462 |

**Induction from $k\ge5$.** Give a new form $D=(q-p)^2+b$
a small weight $h$. Choose its $2m$ roots $\xi$ simple, away
from old poles, zeros of $r_i$, old norm roots and $c$. The
old signed function
$$
 H=x-c+\sum_i a_i r_i D_i z_i
$$
is then nonzero at each $\xi$ for every old sign. Each old root
gives two continuations, one for either sign of $\sqrt D$. Near
each $\xi$ and for each old sign vector there is one further point,
with $w=\sqrt D$ satisfying
$$
 wH+h(q-p)=0,\qquad w/h\longrightarrow -(q(\xi)-p)/H(\xi).
$$
This follows by the implicit function theorem in the local coordinate
$w$. The projections near a given $\xi$ separate for general data
because the $H(\xi)^2$ are distinct. Indeed the old coefficients
$a_i,c$ can be chosen generically, so neither a sum nor a difference
of distinct values vanishes. The two continuations of an old point
split to first order for $q-p\ne0$ there. These
$2N+2m\,2^k$ roots exhaust the new degree.

For $\mathcal L$ divide a new numerator of degree $<8m$ by powers
of $D$. The new columns split into
$$
 w\,P_{<4m},\qquad h\,w^{-1}P_{<2m},\qquad h^3 w^{-3}P_{<2m}
$$
where $P_{<d}$ denotes arbitrary polynomials of degree $<d$.
These rescalings preserve rank for $h\ne0$. On the old continuations
only the first new block survives, odd in the new sign.
It is independent there by the number of old roots. The old columns
are independent in the even part. At each new pole the remaining
blocks give multiples of $H,H^3$ on the old sign cube, independent
by the coefficient of a triple of signs. Thus both small numerators
vanish at all $2m$ poles, so are zero.

For $\mathcal M$ decompose a new mixed column in the same way, now
with the extra factor $z_i$ and first block $wP_{\le2m}$.
The odd part at the old points is independent by $\mathcal L$.
The new diagonal columns are $h^{2j}w^{-2j}P_{<2m}$ for
$1\le j\le3$. All remaining columns vanish in the limit on the old
points. At a new pole a limiting relation, after division by $H$
and absorbing nonzero constants, has the form
$$
 A H^5+B H^3+C H+H^2 U_1+V_1=0,\qquad
 H=L+\sum_i d_i\epsilon_i,
$$
where $L=\xi-c\ne0$, all $d_i\ne0$ and $U_1,V_1$ are
homogeneous linear forms in the old signs. A character on five
indices gives $A=0$. The triple characters give
$\sum_{i\in I}([\,\epsilon_i\,]U_1/d_i+B)=0$ for every triple
$I$, so $U_1=-B(H-L)$. What remains is $B L H^2+C H+V_1$.
Pair characters force $B=0$, then the constant gives $C=0$ and
$V_1=0$. Vanishing at the $2m$ poles kills each numerator.
Both limiting matrices have full column rank, proving (4) at
every depth by nonvanishing of minors.

## 3. Extracting the quintic change from coefficients [proof-review]

Let $T$ be the tangent space of the coefficient image closure at a
general $f$, viewing variations of the lower coefficients as elements
of the root algebra. The closure depends only on $m,k$. It can be
defined once by elimination of all parameters in the polynomial map
(1). Use the kernel of the Jacobian of generators of this ideal.
This is a finite prescription, with no efficiency claim. An
alternative is to eliminate directly for the graph of (2), once
uniqueness has been proved.

Write $Z=\sum_i a_i b_i z_i$. Differentiation of the vanishing
factor as in (3) gives the differential image
$$
 U\langle 1,\ z_i,\ r_i z_i,\ r_iD_i z_i,\ x^j Z\ (1\le j<m)\rangle .
 \tag{5}
$$
The two shape derivatives of $r_i/\sqrt{D_i}$ are $-b_i z_i$
and $-r_i z_i/2$. In each $z_i$ block the highest degrees
$3m,m$ and the lower monomials $1,\ldots,x^{m-1}$ separate the
coefficients by $\mathcal L$. Thus (5) has dimension $3k+m$,
the dimension of the parameter space. It equals $T$ at a general
smooth image point. For $d\ge0$ write $P_{\le d}T$ for the span
of $x^j T$ through $j=d$.

**The key filter.** Compute
$$
 W=\{v\in T:x^{5m-1}v\in P_{\le 2m-1}T\}.
 \qquad\text{Then}\qquad W=U\langle z_i\rangle .             \tag{6}
$$
In fact $P_{\le 2m-1}T/U$ (division by the unit) equals
$\langle1,P_{\le5m-1} z_i\rangle$. In each block, polynomial
multiples through $2m-1$ of $1,r_i,r_i D_i$ span all degrees
$0,\ldots,5m-1$ by triangular elimination. Reduce any plain
polynomial $P(x)$ of degree at most $2m-1$ using
$$
 P(x)=P(c)-\frac{P(x)-P(c)}{x-c}\sum_i a_i r_i D_i z_i .
 \tag{7}
$$
This proves the equality and the easy inclusion of (6).

For the converse write $v/U=\alpha+\sum_i L_i(x)z_i$ as in (5).
After multiplying by $x^{5m-1}$, use (7) on the plain term.
All block degrees are at most $8m-1$, so $\mathcal L$ makes
the comparison literal. The degree $8m-1$ in each block first
kills its $r_iD_i$ coefficient. The plain term contributes
$-\alpha a_i$ in degree $8m-2$, while the remaining terms have
degree at most $6m-1$. Thus $\alpha=0$. Each remaining $L_i$
must be constant, as required.

**Simultaneous diagonalization.** Compute the kernel of multiplication
$$
 \operatorname{Sym}^2 W\otimes P_{\le 6m}\longrightarrow
                      \mathbb C[X]/f .
$$
In the hidden basis $d_i^0=U z_i$ it consists exactly of
$$
               \sum_i t_i D_i(X)^3 (d_i^0)^2,\qquad \sum_i t_i=0 .
 \tag{8}
$$
Indeed, remove $U^2$, divide the diagonal multipliers by $D_i^3$,
and use $\mathcal M$ to kill all proper fractions and all mixed
terms. Only constants summing to zero remain.

In any computed basis of $W$ regard one general kernel vector as a
symmetric matrix polynomial $M(X)$. Its leading matrix $M_{6m}$
is invertible since all $t_i$ can be nonzero. The operator
$M_{5m}M_{6m}^{-1}$ has eigenlines spanned by the hidden basis
vectors. In fact the eigenvalues are
$$
 [X^{5m}]D_i^3=[X^{5m}]q^6-6p_i .
$$
These are distinct generically. The construction works under any
basis change since the matrices transform by congruence. Read
each monic $D_i^3$ by normalizing the diagonal entries in that
eigenbasis, and take its monic cube root by triangular subtraction.
For two distinct centres, $D_i-D_j$ is affine linear in $q$.
Subtract its constant and divide by its leading coefficient to
obtain $q$. Read $p_i=[X^m](q^2-D_i)/2$ and $b_i=D_i(0)-p_i^2$.

## 4. Recovering the line and the weights [proof-review]

Take any representatives $d_i=\lambda_i U z_i$ of the computed
lines. Put $C_i=D_i^3 d_i^2$, $V_i=r_iD_i d_i$. The $C_i$ are
nonzero constant multiples of $C_1$ with ratios
$\lambda_i^2/\lambda_1^2$. There is exactly one relation, up to
scale, among
$$
             C_1,\ xC_1,\ x^2 C_1,\ V_iV_j\quad(i\le j).
$$
For existence square the signed equation, obtaining
$$
 (x-c)^2 C_1-\left(\sum_i a_i\lambda_1 V_i/\lambda_i\right)^2=0 .
$$
For uniqueness omit $x^2 C_1$ and divide by $U^2$. The mixed
products occur in separate blocks of $\mathcal M$, and the diagonal
entries reduce up to scale to $r_i^2/D_i=1-b_i/D_i$, with
independent proper fractions. Now normalize the coefficient of
$x^2 C_1$ to one. Read $-2c$ at $xC_1$. Multiply the negative
coefficient of $V_i^2$ by $C_i/C_1$ to get $A_i$.

Every step over a splitting field is invariant under relabelling
and the choice of representatives. In particular all generic
preimages give the same unordered data. A proper exceptional set
in parameter space cannot dominate the image by the dimension
calculation. Galois descent over the function field of the image
now gives the rational functions (2), including interpolation of
$b,A$ in the distinct centres. This also explains why the
eigenvalue calculation does not cost a *second* degree-$k$
equation. Its characteristic polynomial has full possible support
$0,\ldots,k$ and differs from $B$ by an available affine substitution
once $q$ is recovered. One may instead eliminate for the rational
functions (2) first and use only $B$ to separate the list.

**Check [exact].** The [script](scripts/sextic_offset_inverse.py)
hands the decoder just $m,k,f$ and a row-reduced basis of (5).
It recovers (2) in all five graph degrees at $k=4$ modulo 1000003
and in the sextic case at both depths and primes. For the degree-832
input the output is $q=X^5+5X^4+4X^3+3X^2+2X$, $c=13$, and
$(p_i,b_i,A_i)=(2,7,9),(3,5,4),(5,4,25),(7,6,64),(11,3,49)$.
The modular replay supplies the tangent by differentiation, **not**
by implicitization. It checks the decoder and the rank bases,
not a fast algorithm for computing the implicit ideal from scratch.

## 5. What the extra square relation does [proof-review]

**Theorem 2 (slope version).** Suppose instead that we are given
a degree-$N$ polynomial for the slope $s$ and the $k$ forms $Q_i$.
Take a lift of the slots by $w_i^2=Q_i(s)$ in its quotient algebra.
If the input is irreducible over the working field these square roots
are unique up to separate global signs. One can test for a relation
$$
        S=q\left(c-\sum_i a_i(S-p_i)/w_i\right)             \tag{9}
$$
at the lifted slots by a linear kernel and small real-root operations.
It suffices to take a polynomial of degree $m\le5$ on the right.
With monic $q$ as above, the test recovers the drawing. It uses no
tangent space or coefficient image. For reducible inputs the test
is for the chosen lifts. In all cases a verified relation with real
available data suffices by §1.1, even with fewer than $N$ slots if
the coefficients of a relation can be supplied.

**Why the test is sharp.** On the smooth projective model of
$w_i^2=Q_i(S)$ use $I$ for the reduced fibre at infinity, $E_i$
for the reduced divisor over the two roots of $Q_i$, and $E=\sum E_i$.
Assume all branch points distinct. Each of $I,E_i$ has degree $2^k$,
since infinity is unramified and there are two simple branch
values per form. The cover has degree $2^k$ by the disjoint branch
pairs. The left side minus the right side of (9) has precisely
the poles $I+mE$ when all $a_i$ are nonzero. Each summand
$(S-p_i)/w_i$ is bounded at infinity and has simple poles on $E_i$
with nonzero numerator there. The pole degree is exactly $N$.

For general parameters in (1), $S=q(x)$ takes $N$ distinct values.
Indeed if $x\ne x'$ give the same $S$ off the poles, they use
different sign choices. At fixed $S$, the two vanishing equations
in $c,a_i$ are independent because both have the same constant
column and different radical columns, or have incompatible constant
terms. The choices of $x,x'$ and signs are finite at fixed $S$.
Allowing $S$ to vary still gives a proper exceptional locus.
The same argument excludes two lifts at one $x$ generically away
from the finitely many zeros of the $r_i$. Thus (9) has exactly
the required zeros on the square cover.

Any two nonzero functions in $L(I+mE)$ vanishing at those lifts
are proportional, since each uses up the entire divisor degree.
In particular **no nonzero relation of smaller pole degree can
vanish on these lifts**. This gives three concrete comparisons.

* A polynomial of degree $<m$ applied to a linear combination
  of the same reciprocal terms, even with arbitrary linear
  numerators and translation, cannot give $S$ there.
* For $m\ge2$ the entire space $L(mE)$ is injective on the lifts.
  Even a polynomial in ellipse displacement coordinates of degree
  at most $m$ cannot give a nonzero vanishing function without
  allowing the added pole at infinity.
* In [Nearby Poles §§1–3](../algebraic/Wall-Nearby-Poles.md)
  each cubic base contributes at most a triple pole in $S$ and
  the ellipse terms use only $E$. Two bases with arbitrary poles
  therefore cost at most $(k+6)2^k$. For $m=5,k\ge2$ this is
  strictly less than $N$. Each coordinate of a proposed coincidence
  at these lifts would have to be an identity, which cannot
  supply the isolated crossing of that proof. This includes
  independent affine placements and sign choices fixed over the
  slots. It says nothing about changing the generator, finding
  other forms, splitting the orbit first or drawing other curves.

These comparisons apply to **all slots together**, or to one slot
when its orbit over the data field is still full and the lifts
are defined in the root field. They are not restrictions on a
single arbitrary real drawing after adjoining the answer.

**An explicit coefficient test.** Let $u_i=(S-p_i)/w_i$. Form
the linear evaluation kernel of $S$ and all monomials in $u_i$
of total degree at most $m$. First reduce function identities by
$w_i^2=Q_i(S)$ and rational partial fractions, keeping one basis.
The functions lie in $L(I+mE)$. For $N$ distinct lifted slots off
the poles the reduced kernel has dimension at most one. If nonzero,
normalize the $S$ coefficient to $-1$ and move $S$ to the right.
That coefficient cannot vanish by the pole bound. For a successful
test the other terms give $R=q(c-\sum a_i u_i)$.

At a root $\sigma$ of $Q_i$ use $w_i$ as the local coordinate.
Then $S=\sigma+O(w_i^2)$, and the coefficient of $w_i^{-m}$ in
$R$ divided by $(\sigma-p_i)^m$ is $(-a_i)^m$. Thus the weights
cost at most degree five and finitely many signs. The calculation
uses $\sigma=p_i+\sqrt{-b_i}$ only for coefficient arithmetic in
a quadratic algebra. Reject inconsistent or zero leading data.
For each choice put $V=-\sum a_i u_i$. Recover $R$ as a polynomial
in $V$ by a linear solve on $1,V,\ldots,V^m$, which are independent
by pole order. Require leading coefficient one. For $m>1$ the
coefficient of $V^{m-1}$ divided by $m$ is $c$ plus $q_{m-1}/m$,
so **do not** use it to read $c$. Instead choose a real root $-c$
of the recovered polynomial in $V$ and set $q(X)=R(V=X-c)$.
This makes $q(0)=0$ and costs at most five. Verify (9) exactly.
At a real slot put $x=c+V$. Then $S=q(x)$ and (1) holds with
the given real signs. The vertical crossing acquires $x$, hence
$S$. This proves the test.

### 5.1. Why a large Galois group is compatible with this inverse

Over algebraically closed characteristic-zero constants fix general
$q,p_i,b_i$. The family (1) has geometric group $S_N$ over the
weight and line parameters. Here are details to distinguish the
inverse from decomposing the input as a polynomial composition.

On the cover of the $X$-line given by $v_i^2=D_i(X)$ consider the
linear system with coordinates $1,X,r_i/v_i$. It is birational
onto its image because these functions recover every $v_i$.
They are linearly independent by individual sign changes, and a
general hyperplane gives (1) after normalizing the coefficient of
$X$. The incidence of ordered distinct pairs of smooth points
with a hyperplane through them is a projective bundle over the
open pair space, hence irreducible. Removing bad sections and
the exceptional points leaves the ordered pair cover of a general
section, proving double transitivity.

For clarity, a general tangent hyperplane has just one tangency of
order two. On an ordinary local lift $v(t)$ the vectors $v,v',v''$
are independent generically, since otherwise the tangent line
would be constant in characteristic zero. Hyperplanes $\ell$
annihilating $v,v'$ but not $v''$ give a dense open of the
tangent incidence. Differentiating the first two conditions shows
that its projection has hypersurface image with tangent equation
$\dot\ell(v)=0$ at a general image point. This equation recovers
the point, so a second general tangency is impossible. Contacts
of higher order or at exceptional points can be avoided, since
the former have smaller incidence dimension and the dual
hypersurface is not a hyperplane through a fixed point by the
same tangent equation. A local transverse loop about a simple
tangency exchanges two points only. Double transitivity and this
transposition give $S_N$. The root coordinates retain the action
by generic separation. This is a generic group statement, not a
claim about the particular modular rank examples.

**Scope.** This supplies individual squares and a relation on
a coefficient family of dimension $3k+m$. Its codimension in
degree $N$ is $N-3k-m$. This coefficient inverse alone does not
supply the relation for a general presented field. Section 7
uses an auxiliary field for that purpose. Neither argument lowers
the uniform $n-3$ sufficient count for arbitrary forms in Nearby
Poles. Neither gives the exceptional shift of
[PLAN-wall §0.3](../algebraic/PLAN-wall.md). No conclusion for
$M$, $M_8$ or real closedness follows.

### 5.2. A replay from the slope polynomial [exact]

[sextic_slope_certificate.py](scripts/sextic_slope_certificate.py)
takes the norm of (9) for a test, clears denominators and discards
the construction data. The decoder receives only the resulting
irreducible degree-44 polynomial $g(S)$, with $g(0)g(1)<0$, and
$Q_1=(S-1)^2+2,\ Q_2=(S+2)^2+3$. This tests §5, which does
not require the $k\ge4$ of Theorem 1. For each form it factors
$\operatorname{Res}_S(g(S),Y^2-Q_i(S))$ over $\mathbb Q$.
Each has two degree-44 factors. A factor $A(Y^2)+YB(Y^2)$ gives
$w_i=-A(Q_i)/B(Q_i)$ modulo $g$, checked by squaring.
With those signs the 21 monomials through degree five are
independent, and adjoining $S$ gives precisely one relation.
The recovered parameters are
$$
 q=X^5+2X^3-X^2+3X,\qquad c=2,\qquad
 V=\pm3u_1\pm2u_2 .
$$
The signs compensate the factor choices. The script verifies
$q(c+V)=S$ in the whole quotient over $\mathbb Q$. Thus it
recovers the real-root drawing with neither a tangent space nor
any square witness supplied. The example tests the proof chain.
It does not show an arbitrary degree-44 equation has this form.

## 6. A single factor suffices [proof-review, exact]

**Uniform target.** Does the same coefficient recovery work from
an arbitrary monic degree-$n$ factor of a general (1), even with
$n$ only linear in $k$? Success would give presentations in
consecutive degrees, including incomplete sign fibres, and an input
test on arbitrary monic polynomials. A loss of rank on an
$n$-subset, or a partner indistinguishable in the truncated
algebra, would invalidate this extension. Use the symmetric action
of §5.1 to transport nonzero minors. In place of the large quadratic
kernel try to recover the centres from the degree-$2m$ coefficients
of $r_iD_i$. Check the smaller ranks at depths two and three,
the restricted differential and reconstruction on a proper
factor. This tests a proof about every degree, not an example as
a degree closure. Time box one hour.

**Theorem 3.** Let $2\le m\le5$, $k\ge2$, $N=(mk+1)2^k$.
Every monic degree-$n$ factor $g$ of a general (1) determines
the entire unordered presentation (2) by rational operations if
$$
                    (3m+2)k+1\le n\le N.                   \tag{10}
$$
The factor image has dimension $3k+m$. The real test and drawing
in Theorem 1 apply unchanged, checking divisibility instead of
equality. The assertion is generic on the factor image. It makes
no assumption that factors of that degree exist over any
particular ground field.

**Restriction of rows.** Over the ordered parameter field
(including $a_i$) the full symmetric group of §5.1 permutes the
$N$ rows of the root algebra, including the $z_i$ by (3).
Any independent list of $h$ equivariant columns therefore remains
independent on **every** $h$-subset. A nonzero minor on one
subset gives them all by conjugacy. These are finitely many
open conditions. At depths two and three the shorter list
$1,x^j z_i$ for $0\le j\le4m$ is independent by the exact
checks below. At higher depths this follows from (4).
Write $H_i=r_iD_i$. In particular the list
$$
  1,\qquad P_{\le2m} z_i,\qquad H_i P_{\le m}z_i              \tag{11}
$$
is independent by triangularity, even after restriction to the
$n$ rows in (10). The same holds for $1,P_{\le3m}z_i$.

To compute the tangent of a factor, replace $U$ in (5) by
$$
 U_g=\frac{g'(x)}{1+q'(x)\sum_i a_i b_i z_i}\pmod g .
$$
Indeed differentiating the root of the signed equation and then
$g(x)=0$ gives precisely that common factor. It is a unit on
the simple locus. Taking a factor is locally a choice of rows
because all roots are simple. Thus (5) with this substitution
has full rank $3k+m$ by (11) and gives the tangent $T_g$ of the
factor image at a general point. That image is irreducible by
the same transitive action on subsets. To define its implicit
ideal for fixed $m,k,n$, eliminate from the remainder equations
$g\mid f$ on the open locus of simple (1), then take the closure.
As in §3 one may instead eliminate directly for (2).

**Shorter filter.** Form $J=P_{\le m-1}T_g$. Dividing by $U_g$,
(5) and (7) give exactly
$$
 J/U_g=\langle 1,\ P_{<2m}z_i,\ H_iP_{<m}z_i\rangle .
$$
Then
$$
 \{v\in T_g:x^jv\in J,\ m\le j\le 2m-1\}=U_g\langle z_i\rangle .
$$
To see this write $v/U_g=\alpha+\sum(L_i+\beta_i H_i)z_i$
with $\deg L_i\le m$. At $j=m$, (7) contributes only allowed
terms. The two outside coefficients in (11) kill $\beta_i$ and
the degree-$m$ terms of $L_i$. At $j=m+1$ the coefficient of
$x^mH_i$ from (7) kills $\alpha$ and the degree-$2m$ coefficient
kills the degree-$(m-1)$ terms of $L_i$. Continue one step at
a time, always within (11), until only constants remain. The
converse is immediate.

**Read the centres first.** In a computed basis of the resulting
space $W$ express $T_g\cap P_{\le3m}W$ by vector polynomials
through degree $3m$. Expression is unique by the second restricted
list. The top coefficient maps onto $W$ by (5). The coefficients
in degrees strictly above $m$ depend only on that top coefficient.
Thus for every $j>m$ we have a linear operator from the top
coefficient to coefficient $j$. In the hidden basis these operators
are diagonal with entries $[X^j]H_i$. Since
$$
 H_i=q^3-3p_i q^2+(3p_i^2+b_i)q-p_i^3-b_i p_i ,
$$
the operators above degree $2m$ are scalars and recover the
monic $q$ with constant zero by triangular cube extraction.
The degree-$2m$ operator has eigenvalues $[X^{2m}]q^3-3p_i$.
This recovers the centres and vectors $d_i=\mu_i U_g z_i$
up to scale.

For a pair $i\ne l$ seek the dependence between the eight columns
$d_j^2 r_j^{2t}$, $j=i,l$, $0\le t\le3$. Dividing by $U_g^2$
and clearing the two denominators gives a polynomial in $q$
of degree at most twelve. Since the slopes are distinct and
$n\ge17$, this polynomial vanishes identically. Coprimality
forces both multipliers proportional to $(r_j^2+b_j)^3$.
Hence the relation is unique and the ratio of the top two
coefficients (next divided by leading) gives $3b_j$.

**Recover the witnesses linearly.** Solve for $c,\lambda_i,\nu_i$
in the root algebra by
$$
 (x-c)g'+\sum_i\left(\lambda_i(H_i-x q'b_i)
                         +\nu_i q'b_i\right)d_i=0 .         \tag{12}
$$
The solution is $\lambda_i=a_i/\mu_i,\ \nu_i=c\lambda_i$ by
the signed equation. For uniqueness divide a homogeneous
difference by $U_g$. The constant column forces the difference
in $c$ to vanish. The top degree $3m$ in each block then kills
the differences in $\lambda_i$, and $q'b_i\ne0$ forces the
rest. This uses only the restricted $1,P_{\le3m}z_i$ list.
Now $U_g=g'-\sum_i\lambda_i q'b_i d_i$. Squaring
$\lambda_i d_i/U_g$ and multiplying by $D_i^3$ recovers $A_i$.
The same descent as §4 proves the theorem.

**Replay [exact].** [sextic_factor_inverse.py](scripts/sextic_factor_inverse.py)
checks the shorter rank bases for $m=2,3,4,5$ and $k=2,3$ at
both primes of §2. The ranks are $19,27,35,43$ for $k=2$ and
$28,40,52,64$ for $k=3$. At 1000003 it also builds proper
factors at equality in (10) and recovers all parameters from
their unlabelled tangents, checking (12) and the signed relation.

| $k$ | selected modular degrees | $n$ retained | full $N$ |
|---:|---|---:|---:|
| 2 | 34, 1 | 35 | 44 |
| 3 | 45, 3, 2, 2 | 52 | 128 |
| 5 | 41, 39, 3, 3 | 86 | 832 |

These are divisibility and rank checks in finite fields. They
supply the tangent by differentiating the fixture. They do not
assert that a rational polynomial has the same factorization.

## 7. Arbitrary inputs and the remaining field [proof-review]

The factor argument has a second use, at the **opposite** end of
the dimension count. Here the presentation is generally finite
to find, with no claim that its inverse is rational. The result
applies to every input field. It separates existence of the
individual square certificates and their relation from the cost
of acquiring their parameters.

**Uniform test.** For a prescribed input field try to move its
generator until it occurs in one of these towers with an isolated
set of parameters. Require all real signatures, a fixed quintic
slope, positive definite forms and recovery of the extra coefficients
over the field of the forms. Over number fields require that the
auxiliary field can be chosen linearly disjoint from the target's
splitting field. Failure of the projection rank, a wrong real
signature, a second sign assignment, or a disconnected ordered
incidence would lose one of these conclusions. This test uses the
same rank bases as §§2 and 6. The field of the forms is **not**
assumed constructible.

**Theorem 4.** Let $F\subseteq\mathbb R$, $K=F[\alpha]$ a
separable field of degree $n\ge11$ with a real embedding, specified
by the minimal polynomial. Set
$$
 k=\lceil(n-1)/3\rceil,\qquad
 q(X)=X^5+5X^4+4X^3+3X^2+2X .
$$
There is a polynomial change $x=h(\alpha)$ over $F$, with $x$
and $s=q(x)$ both generating $K$, and a real finite extension
$E/F$ generated by the **unordered** list of $k$ positive definite
quadratics $(S-p_i)^2+b_i$. More precisely $E$ is generated by
the coefficients of $B$ and $b$ in (2). We can require the following.

1. The list occurs at an isolated nonsingular solution of an
   explicit system over $F$ with $3k+1$ scalar unknowns (§7.1).
   The line $c$ and the interpolation polynomial $A$ of squared
   weights belong to $E$. The centres are distinct and all the
   squared weights are positive.
2. For each centre there is a **projective square witness** over
   $E(p_i)$, with multiplier $A_i=A(p_i)$, and the witnesses
   satisfy the extra relation simultaneously:
   $$
    \eta_i^2=A_i Q_i(s),\qquad
    x-c+\sum_i (s-p_i)\eta_i/Q_i(s)=0.                       \tag{13}
   $$
   Here $\eta_i$ is in $K\otimes_F E(p_i)$ and the equality of
   the sum is taken after adjoining all centres. In particular
   these are polynomial identities in a presented algebra.
3. If $F$ is a number field, for **any** prescribed finite extension
   $M/F$ containing the input splitting field we can make the real
   field of the ordered centres, shapes and signed weights linearly
   disjoint from $M$ over $F$. In particular the input stays
   irreducible. Over $E$ the centres form one orbit with group $S_k$,
   and the full ordered extension has group
   $(\mathbb Z/2)^k\rtimes S_k$.

For $F\subseteq P$, if the coefficients generating $E$ and the
centres are available, §1.1 acquires **every real input root**.
For $n\le31$ the centres follow automatically from $E\subseteq P$
by [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean) [Lean].
In a least-degree counterexample over $P$, any available $E$
would equal $P$ and the smaller equation for the centres would
again suffice. The simpler finite system below is valid without
any such induction assumption.

### 7.1. The square system and its rank

Use (1) with the fixed $q$ above and ordered variables
$c,(p_i,b_i,a_i)_{i=1}^k$. Call the resulting polynomial $f_\theta$.
Let $\delta=3k+1-n\in\{0,1,2\}$. For an input generator $x$ with
characteristic polynomial $g$ impose
$$
    f_\theta\bmod g=0,\qquad
    \sum_i p_i^j=\gamma_j\quad (1\le j\le\delta).              \tag{14}
$$
The first condition consists of $n$ coefficient equations, with
no radicals or input slots to evaluate. Choose general rational
$\gamma_j$ in the real region below. Work off collisions of roots,
centres and branch points, off zero weights and the exceptional
denominators in (3). The slope polynomial has **no free coefficients**.

Over algebraically closed constants the ordered parameter base
after the last $\delta$ equations is irreducible of dimension $n$.
For $\delta=2$ this is a hyperplane and a nonzero level of the
sum of squares on its translation space, of rank $k-1\ge3$.
The other cases are affine. On this base the generic group is
still $S_N$ by §5.1 since the weights and $c$ are free and the
chosen shapes have disjoint simple branch fibres. The full
differential to all $N$ roots has rank $n$. Before the symmetric
constraints it has rank $3k+1$ by (5), retaining just the
$c,a_i,p_i,b_i$ variations. The rank checks of §2 remain valid
with **this fixed $q$**: the two base tests used exactly this $q$,
and the induction only varies old parameters in a nonempty open
and adds one new shape and weight. Restriction to the smooth
constraint base preserves injectivity at a general point, for
general levels. Rational levels suffice since the two power
sums are submersive at distinct real centres.

Consequently some $n$ rows are independent. By the full symmetric
group **every** $n$ rows are generically independent, simultaneously.
The incidence of a parameter and $n$ ordered distinct roots is
geometrically irreducible since the group is transitive on such
tuples. Its projection to those $n$ slot values is dominant,
generically finite and étale on a dense open, by the row rank.
Passing to the coefficients of their monic polynomial is locally
invertible by the Vandermonde determinant. Equivalently at fixed
slots the remainder equations of (14) have independent parameter
derivatives. Evaluation on distinct slots is invertible and each
derivative row differs from the corresponding root variation only
by a nonzero factor $-f_\theta'(x_j)$.

### 7.2. All signatures and changes over the input field

Take distinct real centres, $b_i>0$, $c$ away from the exceptional
values, and nonzero weights tending to zero. Near $c$ each sign
equation has one simple real solution by the implicit function
theorem. The $2^k$ solutions separate to first order for generic
ratios of weights. Every other root stays near a zero of a $D_i$,
all nonreal, by the specialization
$$
                 f_0=(X-c)^{2^k}\prod_iD_i^{2^{k-1}} .
$$
There are $2^k\ge3k+1\ge n$ real roots and $5k2^k\ge n$ nonreal
ones. The first inequality starts at $k=4$ and persists by doubling.
Choose general real parameters here, retaining all open conditions
used in the proof. This is possible also with the rational levels
in (14), by choosing the levels near those of a good point, using
the submersion. The real open set meets the generic locus since
a smooth real open chart of this irreducible base is Zariski dense.
Pick an $n$-subset stable under conjugation with exactly the input
signature. The local inverse at these slots is real on the real
coefficient locus by uniqueness.

In $K\otimes_F\mathbb R$ put these values in the corresponding real
and complex factors. They are legitimate real coordinates in an
$F$-basis after extending scalars. Approximate the coefficients
in the power basis of $\alpha$ by elements of $F$ (rationals
suffice). Distinct slots, distinct slopes, and the local inverse
with real positive shape and weight data persist. Thus $x$ and
$s$ generate, and (14) has an isolated simple real solution over
a finite extension of $F$. Indeed a geometrically isolated point
of polynomial equations over $F$ has finite residue degree. This
proves existence without any assumption that one can draw that
field. For number fields one can search over basis coefficients
and rational levels and check isolated solutions by finite algebra
and real isolation. The real slots above are an existence proof,
not constants needed for the search.

### 7.3. The shapes determine the relation

We show that the ordered $p_i,b_i$ force $c,A_i$ generically, even
though fewer than (10) slots are given. Work over an algebraic
closure. For each of the full $N$ roots write
$u_i=r_i/\sqrt{D_i}$ with its signed lift in (3). The columns
$1,u_1,\ldots,u_k$ are independent on any $k+1$ rows by the
rank assertion and symmetry. Suppose there were another
presentation of the chosen $n$ slots with **the same ordered
shapes**. For some signs $\sigma_{ji}$ it would give
$$
                 x_j=c'-\sum_i a'_i\sigma_{ji}u_{ji}.
$$
There are only finitely many sign patterns. A pattern that works
generically works on **every** ordered selection of $n$ rows by
the group action (solvability is a matrix rank condition).
Here are details to avoid assuming the changed columns independent.

For any $k+1$ fixed positions and their prescribed signs, one
can choose distinct rows making the new coefficient matrix
invertible. Choose them successively. At each position the
available rows before sign changes span the full space since
at least $k+1$ remain, and the prescribed column signs act by
an invertible diagonal matrix. Now fix those rows. They determine
$c',a'_i$. Vary the row in any one remaining position over every
unused index. The unchanged columns on those indices have full
rank. Comparing with the original relation forces $c'=c$ and
$a'_i\sigma_{ji}=a_i$ for that position. Thus all signs outside
the chosen positions are columnwise constant. To compare any
two positions leave them both outside some $k+1$ positions,
possible since $n\ge k+3$. The claimed pattern must therefore
be constant down every column, and $A'_i=A_i$. The failures
for nonconstant patterns are excluded on a common nonempty open
by the determinantal tests above. This open can be imposed in §7.2.

Every automorphism fixing the unordered shapes now respects the
line and the assignment of squared weights. This proves descent
of $c,A$ to $E$. Formula (3) reduced modulo $g$ gives (13),
with $\eta_i$ defined over $E(p_i)$ because the partial derivative
with respect to the marked $A_i$ is symmetric in the other
parameters. Dividing by $a_i$ gives honest square roots when the
signed weights are available.

### 7.4. Disjoint specialization over number fields

Allow the coefficients of the change $h$ to vary freely over
$F$ in affine $n$-space. Over an algebraic closure, evaluating
$h$ on the ordered conjugates of $\alpha$ is an invertible linear
change of coordinates. Consequently the incidence (14) over
this affine space, on the open with distinct slots, is exactly
the geometrically irreducible ordered-root incidence of §7.1
after scalar extension. Restrict further so it is finite étale.
Its degree is at least $2^k k!$ since all permutations and
independent weight signs act freely.

Apply [Hilbert irreducibility with approximation, Serre §§3.3–3.5](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=43)
to the cover with $M$ adjoined as constants, viewed over $F$.
Geometric irreducibility keeps the source integral over $M$.
Equivalently specialize a primitive element for the compositum
over the rational function field of the coefficient space,
retaining its full degree. Outside the exceptional thin set we
can stay in the real open box of §7.2. Thus the specialized fibre
is a field even after tensoring with $M$. Take its embedding
specified by the real branch. Its ordered parameter field $J$
is linearly disjoint from $M$.

The permutations and sign changes are automorphisms of this
field over $E$. Conversely $J$ is obtained from $E$ by ordering
the $k$ centres and taking the $k$ square roots of $A_i$, by §7.3.
The order bound is attained, proving the group assertion. In
particular the $k$ forms are conjugates of a single projective
witness with its marked centre. This proves Theorem 4.

**What remains.** The result supplies a finite field extension
generated by the coefficients of $B,b$ for every input, with a
real branch on which $b_i,A_i>0$. Disjointness concerns $J$ itself. It does
**not** assert disjointness of its normal closure, or that $E$
has small degree, is solvable, or is contained in $P$. Compare
[Entry Steps, Example 2.3](../algebraic/Wall-Entry-Steps.md).
The unresolved step is acquisition of $E$ for a suitable change
of generator, followed by the degree-$k$ centre equation when
necessary. The extra relation in (13) is essential. No universal
reduction of the count for *arbitrary* supplied forms is claimed.

**Check [exact].** The projection test in
[sextic_factor_inverse.py](scripts/sextic_factor_inverse.py)
uses the $k=4$ data of §2 modulo 10009. For the 11-slot factor
and its products with one and both linear factors, respectively,
the Jacobian of the remainder equations completed by two, one
and zero power sums has rank 13 in all cases. The determinants
are $9800,8658,1244$ in the script's order. The columns are
computed by differentiating the vanishing signed factor and
multiplying by its complementary unit. The proof of real existence
and the disjointness assertion do not follow from this test.

## 8. Iterating the centre problem [proof-review]

**Corollary 5.** For every irreducible real number field input as
in Theorem 4, one real finite extension $D/F$, linearly disjoint
from any preassigned finite $M/F$ containing the splitting field,
suffices as *extra constants* for a sequence of sextic offset
constructions ending with every real root. The number of levels
is the number of iterations of $n\mapsto\lceil(n-1)/3\rceil$
to reach degree at most ten. The degree of $D$ is not bounded
by this recursion.

Indeed take $E$ from Theorem 4. Its centre polynomial $B$ over
$E$ is irreducible and totally real. If $k>10$, apply the same
theorem with ground field $E$ to $B$, requiring disjointness
from the compositum of $ME$ with the splitting field of $B$.
Continue upwards in the **coefficient fields only**, without
adjoining any centre as yet. At each stage $E'$ over $E$,
$[ME':E']=[ME:E]=[M:F]$ by linear disjointness. Thus the last
coefficient field $D$ preserves the original group, even when
$M$ was chosen much larger than the original splitting field.

Now allow the elements of $D$ as constants. Solve the last
centre polynomial by the through-ten construction. In reverse
order use (13) and §1.1 to recover every real root at the
preceding level. Invert each change by expressing $\alpha$ in
the power basis of $x$ by linear algebra. The final readings
are actual crossings. The centre polynomials can have every
degree $0,\ldots,k$ in their support. No high-degree
polynomial step is assumed in this reverse sequence.

This is a statement about the required constants. Linear
disjointness leaves open what groups occur in the normal closure
of $D$ and how to acquire $D$ without using the target. In
particular the corollary does not give an unconditional drawing
over the original constants. The separation between the two
claims matters even for totally real inputs.
