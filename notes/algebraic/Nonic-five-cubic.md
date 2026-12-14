# Five real roots in degree nine and the 27 lines on a cubic surface

11 December 2026 · Research note with a computer-assisted proof · Lean formalization remains open

## Result

Write $P_{\rm all}$ for the field defined by [Defs.lean](../../Pptc/Defs.lean) and $P=P_{\rm all}\cap\overline{\mathbb Q}$ for the field in the Claude archive. The following implication works with **either** field as $F$.

**Theorem.** If an irreducible nonic over $F$ has exactly five real roots, then there is a finite Galois extension $E/F$ inside $\mathbb R$ with

$$
\operatorname{Gal}(E/F)\simeq \operatorname{PSp}_4(3),\qquad [E:F]=25920.
$$

One can take $E$ to be the field of the 27 lines of a smooth cubic surface over $F$ with every line real. The action is transitive. In particular, the existence of a counterexample in this signature forces a totally real degree-27 extension with this particular normal closure.

**What remains open.** This gives a single sufficient Galois exclusion for the five-real-root case. It does not prove that exclusion or settle the full algebraic question. The group is different from the 21 groups of minimal permutation degree 9 through 20 in archive S82.2–4. That earlier route has a lower degree bound and also covers other signatures. Taking the earlier reduction as given, a failure in signature five would force both obstructions. The result does not advance the degree bound over $\mathbb Q$, where the nonreal case was already settled.

The proof uses only two closure properties of $F$.

* Every real root of a nonzero polynomial of degree at most eight over $F$ belongs to $F$. See [Octic/Main.lean](../../Pptc/Octic/Main.lean), `root_Pconstructible_deg8_coeffs`.
* Every real root of $T^9=B(T)$ with $\deg B\le4$ over $F$ belongs to $F$. Draw the quartic by [Octic/Engine.lean](../../Pptc/Octic/Engine.lean), `quarticGraph_general_PConstructibleCurve`, or a polynomial of degree at most three by a cubic Bézier on a bounded interval. Cross with `power_law 1 9`, reflecting both coordinates for the negative branch. A rational window isolates a single crossing since $T^9-B(T)$ is nonzero. If the coefficients are algebraic the roots are algebraic too.

The second step uses the same geometry as the octic engine with exponent nine. No nonic closure theorem over $F$ is assumed.

## 1. The trace construction

Let $K=F[\alpha]\subset\mathbb R$ be the field of one of the real roots. Use $T$ for the trace to $F$ and $p_j(v)=T(v^j)$. Extension of scalars identifies $K\otimes_F\mathbb R$ with $A=\mathbb R^5\times\mathbb C^2$. The trace on a complex component is twice the real part. An $F$-basis of $K$ is a real basis after extension, so $K$ is dense in $A$.

A nonzero $w\in K$ with $p_1=\cdots=p_4=0$ contradicts irreducibility. Indeed Newton's identities give characteristic polynomial $T_{\rm var}^9+\text{quartic}$ for multiplication by $w$. The real embedding gives $w\in F$ by the second closure property, and then $0=T(w)=9w$. This avoids a primitivity assumption.

The line obstruction of S45.1 comes from trying to reach $p_4=0$ on a line in $V_3=\{p_1=p_2=p_3=0\}$. Instead we construct a plane on which $p_3$ is a multiple of $p_2$. The real conic it cuts out will meet $p_4=0$ transversely.

Choose $x=1+u$ satisfying

$$
p_1(u)=p_2(u)=p_3(u)=0,\qquad T(1/x)=9. \tag{1}
$$

In particular $T(x)=T(x^2)=T(x^3)=9$. Define
$$
W_x=\{v:T(v)=T(x^2v)=0\},\qquad B_x(v,v')=T(xvv'),\qquad r=1/x-x.
$$

For the real data below, $x$ is a unit with exactly two negative real components and $x^2$ is nonscalar. The form $B_x$ on $A$ has signature $(5,4)$ since each complex factor contributes $(1,1)$. The orthogonal complement of $W_x$ is spanned by $x,1/x$ with Gram matrix all of whose entries are 9. Thus $W_x$ has radical $\langle r\rangle$, and $W_x/\langle r\rangle$ has signature $(3,3)$. Equivalently, remove the positive direction $x$ and then a hyperbolic plane through the null direction $r$.

Take any maximal totally isotropic subspace $L\subset W_x$, of vector dimension four. In its projectivization consider the cubic surface

$$
S_{x,L}=\{[v]\in\mathbb P(L):T(v^3)=0\}. \tag{2}
$$

Suppose a line on this surface is represented by the two-dimensional vector space $M=\langle y,z\rangle$. For $v\in M$ and scalar $s$, expansion gives
$$
T((sx+v)^3)=9s^3.
$$
Put $w=su+v$. Then $T(w)=0$ and $sx+v=s+w$, hence
$$
p_3(w)=-3s\,p_2(w). \tag{3}
$$

Consequently the plane $\mathbb P(\langle u,y,z\rangle)$ cuts out a conic $p_2=0$ in $V_3$. Call the line **good** if the three vectors are independent, the conic is smooth and $p_4$ has a transverse real zero on it. If the data including the line are over $F$, this conic has an $F$-point by diagonalization and positive square roots. Parametrizing it over $F$ turns $p_4$ into a nonzero binary octic with a real zero. The first closure property now gives the impossible $w$ above.

## 2. Constructing everything except the line over the ground field

The certificate in §4 supplies a real pair $(x_*,L_*)$ as above and a good real line. Every surface in a sufficiently small real neighborhood has a good line and 27 real lines. Here is why the pair itself can be chosen over $F$ for **every** $K$ of this signature.

1. Approximate $u_*=x_*-1$ in $V_3$ by $F$-points $v$. The certified independence of $1,u_*,u_*^2$ is the Jacobian rank condition by nondegeneracy of the trace pairing. In the trace-zero hyperplane take an affine two-plane through $u_*$ transverse to $p_2=p_3=0$, and approximate its origin and directions by trace-zero elements of $K$. The real intersection persists and is isolated by the implicit function theorem. Its coordinates have degree at most six over $F$ by Bézout, since all conjugates are isolated intersections as well. If the curves have a common component, divide out the common factor, which cannot vanish at the transverse intersection. Thus the nearby solution is over $F$.
2. Correct the scale by a **quintic**. Set $N(t)=\operatorname{Norm}(1+tv)$. Newton's identities give $N(t)=1+O(t^4)$ and
   $$
   T((1+tv)^{-1})-9=-t N'(t)/N(t).
   $$
   Therefore $N'(t)/t^3$ is a polynomial of degree at most five. At $v=u_*$ the root $t=1$ is simple because $T(u_*/x_*^2)\ne0$. For $v$ close enough there is a real root near 1 with $N(t)\ne0$, necessarily in $F$. Now take $x=1+tv$. This step is why we impose $p_2(u)=0$ in (1). An arbitrary affine line on the cubic would leave an equation of degree nine.
3. Approximate $L_*$ by maximal isotropic $F$-spaces for this $x$. In a continuous local basis of $W_x/\langle r\rangle$ obtained by linear elimination, diagonalize the form to $\operatorname{diag}(I_3,-I_3)$ using signed Gram–Schmidt. One may start from fixed rational combinations close to a diagonalizing basis at $x_*$ so that the pivots stay nonzero. These operations are over $F$ for $x\in K$. Each maximal null space in the quotient is the graph of an orthogonal $3\times3$ matrix. Orthogonal matrices over $F$ are dense in both components by ordinary Gram–Schmidt on approximating matrices. Lift the graph by taking its inverse image in $W_x$.

This proves the existence of an open family of admissible choices. The line is the only step for which density over $F$ has not been established.

## 3. Why the remaining group is unique

Let $E$ be generated over $F$ by the normalized Plücker coordinates of all 27 lines of one such smooth surface. It is Galois since the set is finite, separable and Galois invariant. All its generators are real. Its group $G$ acts faithfully on the incidence graph and thus lies in $W(E_6)=U_4(2).2$. See [Brouwer's Schläfli graph notes](https://aeb.win.tue.nl/drg/graphs/Schlaefli.html) for the incidence data and automorphism group.

No subgroup of $G$ can have index 2 through 8, by the first closure property and the primitive element theorem applied to its fixed field. In particular $G$ lies in $U_4(2)=\operatorname{PSp}_4(3)$. The [ATLAS maximal subgroup list](https://brauer.maths.qmul.ac.uk/Atlas/clas/S43/) leaves only the trivial group or the whole group.

* A nontrivial subgroup of $S_6$ has a nontrivial orbit of size at most six.
* In $2^4:A_5$, apply the same argument to the projection onto $A_5$ unless the subgroup is a 2-group.
* The three remaining maximal subgroups are solvable with prime divisors only 2 and 3. Any nontrivial subgroup has a quotient of prime order 2 or 3.

If $G=1$, the good line is defined over $F$, contradicting §1. Thus $G=\operatorname{PSp}_4(3)$. Its action is transitive since it is normal of index two in a transitive group of odd degree 27. The 27 lines therefore give degree-27 fields with the claimed normal closure.

**Practical consequence.** In this neighborhood, finding *any* $F$-line on *one* surface suffices. A fixed line rules out the transitive option. Equivalently, a proper factor of a separable degree-27 polynomial distinguishing the 27 lines suffices.

## 4. What the certificate proves

Run `python notes/algebraic/scripts/nonic_five_cubic.py` from the repository root. The [verifier](scripts/nonic_five_cubic.py) uses only the Python standard library. Its assertions use integer interval endpoints with outward rounding at $10^{-36}$. Decimal output is informational.

The variables are $(x,y,z,t,d)$ in $A^3\times\mathbb R\times A$, in the coordinate order five reals followed by two real/imaginary pairs. Set $u=x-1$, $w=z+tu$, $r=1/x-x$. The 22 equations are

* $T(x)=T(x^2)=T(x^3)=T(1/x)=9$,
* $T(a)=T(x^2a)=0$ for $a=y,z,d$,
* $B_x(a,b)=0$ for the six unordered pairs with repetition from $y,z,d$,
* $T(y^3)=T(y^2z)=T(yz^2)=T(z^3)=0$,
* $p_2(w)=p_4(w)=0$.

The center was found by least squares on $x,y,z,t$ with a Euclidean normalization on $y,z$, followed by trying both isotropic completions $d$ and refining by Newton iteration. Only the center and the exact checks enter the proof.

The program freezes 15 of 37 coordinates at the displayed rationals. On the other 22 it uses a closed box of radius $10^{-11}$ about the center $c$. For the equation vector $f$ and a constant matrix $B$ inverse to the midpoint Jacobian at $c$, it verifies
$$
\|Bf(c)\|_\infty < 4\cdot10^{-28},\qquad
\sup_{\rm box}\|I-BDf\|_\infty < 8\cdot10^{-9}.
$$
Thus $v\mapsto v-Bf(v)$ maps the box into itself and is a contraction. The exact inverse is enclosed by interval entries. The checks below hold throughout the box wherever the equations are used at the resulting zero.

The code verifies the ranks and nonvanishing in §2, the independence of $y,z,r,d$ spanning $L$, and the nondegeneracy of $p_2$ on $\langle u,y,z\rangle$. It checks the Jacobian of $p_2,p_4$ at $w$ in the two directions $u,y$, omitting the nonzero row factors 2 and 4. This proves the line is good. It also checks the nine coordinates of $w$ are distinct over $\mathbb C$.

### Smoothness and the real lines

For $a=r,d$ the two normal derivatives along the line are, up to a scalar, the binary quadratics $T(a(sy+bz)^2)$. Their resultant lies between $-0.00831$ and $-0.00830$. Thus there is no singular point on the line, even over $\mathbb C$. The four cubics obtained by multiplying the two quadratics by $s,b$ span all binary cubics, so the line persists under small real perturbations by the implicit function theorem. The transverse real zero persists too.

For $l=r+kd$, set
$$
a=T(y^2l),\quad b=T(yzl),\quad c=T(z^2l),\quad
e=T(yl^2),\quad f=T(zl^2),\quad g=T(l^3).
$$
In the plane spanned by $y,z,l$, remove the given line from the cubic. The residual conic has matrix
$$
H(k)=\begin{pmatrix} a&b&e/2\\ b&c&f/2\\ e/2&f/2&g/3\end{pmatrix}.
$$
The polynomial $12\det H$ has degree at most five. The verifier proves a sign change in each of
$$
(-405,-403),\quad(-26.5,-26.3),\quad(-12.1,-12),\quad
(-0.97,-0.96),\quad(1.44,1.45).
$$
All five roots are simple, with no root at infinity in the homogeneous quintic. Throughout each interval $ac-b^2<0$, so each singular conic is a pair of distinct real lines.

A singularity of the surface off the original line would give a singular point of a residual conic where the derivative in the pencil direction also vanishes. At a rank-two conic the adjugate is a nonzero multiple of the kernel vector times its transpose, so this would make the determinant root multiple. Thus the cubic surface is smooth.

The five pairs give the ten lines meeting the original line. Every remaining line is skew to it and meets exactly one member of each pair, by intersecting the corresponding plane. This choice determines the line uniquely. Indeed, two distinct lines making the same choices could not meet, since two meeting lines have just one common neighbor in the incidence graph. If skew, they and the original line would be three skew lines with five common transversals. The three lie on a smooth quadric and every transversal lies on it by degree two. This gives at least eight lines in a degree-six intersection, impossible for a smooth cubic. Thus complex conjugation fixes the other sixteen lines too. All these strict tests persist in an open neighborhood.

## 5. A smaller target for the next construction

For fixed $x$ as above let $Y\in W_x$ represent a real point of $B_x(Y,Y)=T(Y^3)=0$, independent of $r$. A way to make a **singular** section instead of choosing a generic $L$ is to impose
$$
T(Y^2/x)=T(Y^4/x)=0. \tag{4}
$$
Indeed $A_Y=Y^2/x$ then lies in $W_x$, since $T(xY^2)=0$. It is null and orthogonal to $Y$. Extend $\langle r,Y,A_Y\rangle$ to a maximal null space $L$. Now $T(Y^2v)=B_x(A_Y,v)=0$ for all $v\in L$, so $[Y]$ is a singular point of (2). Conversely singularity at $[Y]$ forces (4). Testing the derivative on $r$ gives the first equation, and then $A_Y$ belongs to $L$ because $L$ is its own orthogonal complement **inside** $W_x$.

Lines through this point are cut out in $\mathbb P(L/\langle Y\rangle)$ by a quadratic and a cubic, $T(Yv^2)=T(v^3)=0$, using a linear complement for the representatives. A transverse real solution costs at most six. This replaces the 27-line problem by a specific $(2,2,3,4)$ intersection in $\mathbb P(W_x)=\mathbb P^6$ for $Y$, followed by a real feasibility check. Construction of such a $Y$ over $F$ with a good residual line is open.

### Exact connection to the degree-12 obstruction

Here is another derivation of (4) in the spirit of S46–47. Fix $x$ and $Y$ as above. A plane obtained by adjoining $v$ to $u,Y$ as in (3) requires a direction in the vector space

$
D_Y=\{v\in W_x:B_x(Y,v)=T(Y^2 v)=0\}/\langle Y\rangle.
$

The remaining equations are $B_x(v,v)=T(Yv^2)=T(v^3)=0$ on a linear complement to $Y$. Changing the representative preserves the common zero set by expansion. In the expected dimension $\dim D_Y=4$, this gives two quadrics and a cubic in projective three-space, of product degree 12.

The first quadric has rank two **exactly when** (4) holds, assuming the expected dimension. To see this, first impose only $B_x(Y,v)=0$ and divide by $Y$. This leaves a five-dimensional space of rank four with radical $r$ and split four-dimensional quotient. If the additional hyperplane $T(Y^2v)=0$ misses the radical direction the restriction has rank four. Containing that direction means precisely $T(Y^2/x)=0$ because $T(xY^2)=0$. Now the normal in the split quotient is represented by $A_Y=Y^2/x$ and is nonzero by the dimension hypothesis. Its norm is $T(Y^4/x)$. Thus rank drops to two precisely when this norm is zero. In that case the rank-two form is split by hyperbolic reduction, and its two planes give the two degree-six problems. This criterion concerns the indicated member of the pencil. It makes no claim about other members.

### The real test for the singular alternative

A second independent box in the verifier certifies a good line through a singular point. It imposes the same equations on $x,y,z,t$ as in §4, drops $d$ and its five equations, and imposes (4) on $Y=y$. The 19 active coordinates among 28 have radius $10^{-11}$. The displacement is below $5\cdot10^{-14}$ and the Lipschitz bound below $5\cdot10^{-8}$.

For fixed $x$ the six gradients in $y$ of
$
T(y),\ T(x^2y),\ T(xy^2),\ T(y^3),\ T(y^2/x),\ T(y^4/x)
$
are independent at this solution. This includes independence of the four linear conditions defining the numerator of $D_y$. In particular the projective surface for $y$ is smooth here. The real solution persists as $x$ varies locally subject to (1). The four vectors $y,z,r,A_y$ are independent and span a maximal null space by the equations. In the chart $v=z+\lambda r+\mu A_y$ the Jacobian of the two direction equations, divided row-wise by 2 and 3, has determinant
$
\det\begin{pmatrix}
T(yzr)&T(yzA_y)\\
T(z^2r)&T(z^2A_y)
\end{pmatrix}
\in(-0.187,-0.186).
$
This gives a transverse real sextic step. The verifier checks the same good-line condition as in §4.

Hence §2 supplies $x$ over $F$ arbitrarily close to the second example. For any such $x$, an $F$-point $Y$ sufficiently near the indicated branch of this smooth real surface suffices. Indeed the two maximal null completions are over $F$ by split quadratic reduction, and the one near the certificate has a transverse real line direction, necessarily over $F$ by the degree-six bound. Equation (3) then finishes by the octic. This identifies the missing arithmetic step precisely. Smooth real points alone do not justify $F$-density on this surface.
