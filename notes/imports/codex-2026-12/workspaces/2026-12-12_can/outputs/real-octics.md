# Removing four coefficients with real octics

A positive reduction for the degree-eight variant of [MathOverflow 518307](https://mathoverflow.net/questions/518307). This note does not resolve real closedness.

Let \(F\subset\mathbb R\) be a field containing every real root of every polynomial of degree at most eight over \(F\). Permission to take roots of arbitrary octics suffices by multiplying lower-degree polynomials by powers of \(X\). In particular this applies to \(M_8\), the field obtained from \(L\) by iterating both the original trinomial operations and arbitrary real octic roots. All coefficients may depend on earlier answers.

**Theorem.** Let \(E\) be a finite étale \(F\)-algebra of degree \(n\ge9\). Suppose \(E\otimes_F\mathbb R\cong\mathbb R^r\times\mathbb C^s\) with \(r\ge1\) and \(s\ge3\). There exists a generator \(z\) of \(E\) with
\[
               \operatorname{Tr}(z^j)=0\qquad(1\le j\le4).
\]
In fact such generators over \(F\) are dense on a nonempty real open part of the trace locus. One can avoid any specified proper algebraic subvariety of that locus.

For a separable polynomial with at least one real root and at least three nonreal pairs, apply the theorem to \(E=F[X]/(f)\). The change of generator is invertible over \(F\). Newton's identities give a polynomial
\[
                    X^n+c_5 X^{n-5}+\cdots+c_{n-1}X+c_n .
\]
In degree nine this is \(X^9+aX^4+bX^3+cX^2+dX+e\). Both possible signatures in degree nine with at least three pairs are covered. This supplies a fourth vanished coefficient in the real reduction discussed in the question. The argument needs no high-degree trinomial operations.

**Key idea.** [Hilbert's degree-nine construction](https://www.math.lmu.de/~hensel/papers/hilbert2.pdf#page=5) uses a line on a cubic surface. We find a line on the common trace quadric and cubic first, using a pencil whose determinant has degree five and an intersection of degree at most six. Then we choose an isotropic plane through the line. On this plane the cubic has a residual conic. Intersecting that conic with the quartic costs at most eight. The main real issue is arranging a transverse real intersection of the residual conic and the quartic. Sections 1 and 2 construct one explicitly. For background on the general method see [Wolfson, *Tschirnhaus transformations after Hilbert*](https://par.nsf.gov/servlets/purl/10284223#page=1).

## 1. A real line and its deformation

Use the trace pairing \(\langle x,y\rangle=\operatorname{Tr}(xy)\), the power sums \(p_i(x)=\operatorname{Tr}(x^i)\), and \(V=1^\perp\). Multiplication of vectors always means multiplication in the étale algebra. Over the complex numbers it is coordinatewise multiplication. The pairing on \(V_\mathbb R\) has signature \((r+s-1,s)\), with both indices at least three.

Write \(X\) for \(p_2=p_3=0\) in \(\mathbb P(V)\). A projective line on \(X\) is the span of two independent vectors \(P,Y\) in \(V\) satisfying
\[
 p_2(P)=\langle P,Y\rangle=p_2(Y)=
 p_3(P)=\langle P^2,Y\rangle=\langle P,Y^2\rangle=p_3(Y)=0. \tag{1}
\]
We first work over \(\mathbb R\) and will subsequently approximate the data over \(F\).

Use two conjugate pairs as the first block. On them put the entries \(1+i,1-i,-1+i,-1-i\) of \(P\), and set all its other entries to zero. On a disjoint block of size five use the roots of
\[
                          T^5-T-b
\]
as entries of \(Y\), with zeros outside. For \(s\ge4\) take \(b=1\), giving one real root and two pairs. For \(s=3\) there are at least three real slots, so take \(b=1/4\), giving three real roots and one pair. These counts follow by evaluating at the two critical points \(\pm5^{-1/4}\). The roots in each block are distinct and nonzero.

Equation (1) holds by disjoint support and Newton's identities. Moreover
\[
 p_4(P)=-16,\quad p_5(P)=0,\qquad p_4(Y)=4,\quad p_5(Y)=5b.
\]
Thus \(R=P+\sqrt2\,Y\) has \(p_4(R)=0\), \(p_5(R)\ne0\) and \(\operatorname{Tr}(R^3 P)=-16\). It is a simple zero of the quartic on this line.

We need the additional open condition
\[
                  1,\ P,\ Y,\ P^2,\ PY,\ Y^2
                       \ \text{are independent}. \tag{2}
\]
It fails at the initial pair since \(PY=0\). Here are details ensuring we can impose it.

The other five vectors are independent, by restricting to the four and five distinct entries of the two blocks. The differentials of the seven equations (1) on \(V\times V\) are independent at the initial pair. Indeed after removing nonzero factors their two components, taken modulo \(1\), are
\[
 (P,0),\ (Y,P),\ (0,Y),\ (P^2,0),\ (0,P^2),\ (Y^2,0),\ (0,Y^2).
\]
On the five-entry block choose a real vector \(D\) orthogonal to \(1,Y,Y^2\) and outside the span of \(1,Y\), and extend it by zero. This is possible since that orthogonal space has dimension two and intersects the indicated span just in the multiples of \(Y\). Here \(1\) on the block denotes its own constant vector. The variation \((D,0)\) is tangent to (1). The derivative \(DY\) of the mixed product is outside the span of the other five vectors. Otherwise restriction to the first block kills the coefficients of \(1,P,P^2\), and division by \(Y\) on the second block gives \(D\in\langle1,Y\rangle\).

The implicit function theorem integrates this variation to a real arc of solutions. Taking the exterior product of the six vectors in (2), its derivative is nonzero. Thus a nearby pair satisfies (2), with \(p_4(P)\ne0\). Continue the simple quartic root on the line. We retain a vector \(R\) on the line with
\[
           p_4(R)=0,\qquad p_5(R)\ne0,\qquad
           A=\operatorname{Tr}(R^3P)\ne0. \tag{3}
\]
From now on the letters denote such deformed data. We can use either \((P,Y)\) or \((R,P)\) as a basis of the line. Condition (2) is unchanged by an invertible basis change.

## 2. The real octic intersection

Write \(U=\langle R,P\rangle\) for the vector plane of the line. Put \(Z=R^2\). Then \(Z\in V\), \(Z\perp U\) by (1), and \(p_2(Z)=p_4(R)=0\). It is outside \(U\) by (2). Hence the projective plane of \(U+\langle Z\rangle\) lies on the trace quadric.

In its affine coordinates \(x=R+uP+vZ\) the trace cubic is divisible by \(3v\). The residual conic is
\[
 G(u,v)=\operatorname{Tr}((R+uP)^2 Z)
       +v\operatorname{Tr}((R+uP)Z^2)+v^2 p_3(Z)/3 .
\]
At \((0,0)\) both \(G\) and \(p_4(x)\) vanish. Their Jacobian is
\[
  \begin{pmatrix}2A&p_5(R)\\4A&4p_5(R)\end{pmatrix},
 \qquad \det=4A\,p_5(R)\ne0. \tag{4}
\]
The point is on the original line. This causes no problem. It is a transverse intersection of the **residual** conic with the quartic. Under small perturbations of the flag consisting of a line on \(X\) and an isotropic plane containing it, this intersection continues to a real point. The residual equation always makes sense by division by the linear equation of the line, using local bases. If the residual point stays on the line it still solves all four trace equations.

We can prescribe \(R\) in a real neighborhood in the four-trace locus. Indeed for a given such \(R\), the five remaining equations on \(P\) for a common line have gradients proportional, modulo \(1\), to
\[
                      R,\ R^2,\ P,\ RP,\ P^2 .
\]
These are independent by (2), so \(P\) continues by the implicit function theorem. Keep \(Y\) a fixed linear combination of \(R,P\) giving back our chosen \(Y\) at the starting point. Conditions (2) and (3) persist.

The four-trace locus is smooth and geometrically integral. Over the algebraic closure the first four power-sum gradients are independent at every projective solution. Dependence would allow at most three distinct coordinate values, while the power sums of orders one through the number of distinct nonzero values give an invertible Vandermonde system on their positive multiplicities. The locus is a positive-dimensional smooth projective complete intersection, hence connected and geometrically integral. It contains a list of all \(n\)-th roots of unity, so equality of two coordinates defines a proper closed condition. Every nonempty smooth real open piece is Zariski dense. In particular we may arrange that the entries of \(R\) are all distinct, including when there were extra zeros in the initial construction. We can avoid any further prescribed proper closed set in the same way.

It remains to approximate the flag by flags over \(F\). In particular, no assumption that \(R\) is already in \(F\) is used.

**Exact checks.** The [SymPy script](check_octics.py) checks the undeformed starting data and tangent calculation in the two nine-dimensional product algebras. The determinants in (4) before deformation are \(-1280\sqrt2\) and \(-320\sqrt2\) respectively. The nonvanishing persists by continuity. The script does not verify the geometric arguments.

## 3. Approximating the line over the field

We repeatedly use two facts. A nonsingular indefinite quadric over \(F\) has \(F\)-points dense on its real locus. Diagonalize and rescale by square roots in \(F\), then use projection from an isotropic point. Also, an isolated real solution of a projective system over \(F\) with Bézout bound at most eight is defined over \(F\). Its residue degree is at most eight by counting its distinct conjugates among the isolated geometric solutions. Each affine coordinate in a rational chart is then a real number of degree at most eight over \(F\). These facts require only the operations in the theorem.

### 3.1. Choose the first point

Points over \(F\) on \(X\) approximate \(P\). First choose a real isotropic line of the quadric through \(P\) on which the cubic has a simple zero there. The allowable directions are null vectors in \(P^\perp/\langle P\rangle\) inside \(V\). This quotient is indefinite and its null vectors span it. The functional given by \(P^2\) on it is nonzero by (2), so some such direction has nonzero cubic derivative.

Approximate this quadric line by quadric lines over \(F\). Explicitly, first approximate its initial point on the quadric, then choose a nearby null direction in the corresponding quotient. The real null directions continue locally as the point moves because these quotient quadrics are smooth. Over an \(F\)-point the quotient has an \(F\)-basis, so the quadric density argument applies. Restrict the cubic to the new line and take the nearby simple real root. This uses at most a cubic. A representative vector may also be approximated, by rescaling.

We may impose any nonempty Zariski open condition on the first point. The smoothness and geometric integrality argument of Section 2 applies to \(X\) using just the first three power sums, and the construction just given works throughout a real neighborhood of \(P\).

### 3.2. A regular pencil of quadrics for the second point

For a first point \(P\) near the one chosen, put
\[
 W_P=\langle 1,P,P^2\rangle^\perp/\langle P\rangle .
\]
It has dimension \(n-4\). The remaining conditions on a direction \(y\) of a line through \(P\) are
\[
       q(y)=\operatorname{Tr}(y^2)=0,\qquad
       b_P(y)=\operatorname{Tr}(P y^2)=0,\qquad
       c(y)=\operatorname{Tr}(y^3)=0. \tag{5}
\]
The first two forms descend to the quotient. Evaluate the last in any linear section. Changing a lift by a multiple of \(P\) does not affect its value on the common zero locus of the two quadrics. At our initial direction represented by \(Y\), the three differentials are independent by (2), since they correspond to \(Y,PY,Y^2\) modulo \(1,P,P^2\). Thus this real solution continues when \(P\) is moved slightly on \(X\).

We verify that for general \(P\) the pencil on \(W_P\) has simple determinant roots. This lets us work with a rank-four split member after slicing. The form \(q\) is nonsingular on this quotient since \(p_4(P)\ne0\). Indeed the restricted trace pairing on \(\langle 1,P,P^2\rangle\) has diagonal \(n,0,p_4(P)\) and zero off-diagonal entries.

Over the algebraic closure write \(f(T)=\prod_i(T-P_i)\) with the \(P_i\) distinct. For \(\lambda\) outside the entries, the pencil \(b_P-\lambda q\) is singular if
\[
                         n f(\lambda)-\lambda f'(\lambda)=0. \tag{6}
\]
To see this put \(S=\sum_i(P_i-\lambda)^{-1}\). At a root of (6), \(n+\lambda S=0\). The vector
\[
                    y_i=(P_i-\lambda)^{-1}-S/n
\]
is orthogonal to \(1,P,P^2\) by direct summation. It is nonzero modulo \(P\) since a reciprocal function cannot agree with a linear function on \(n\) distinct entries. Moreover \((P-\lambda)y\in\langle1,P\rangle\), giving the required radical vector.

The polynomial in (6) generically has \(n-4\) distinct roots away from the entries. For example take \(f=T^n+T^{n-4}+a\) with generic \(a\ne0\). The first three sums vanish, the fourth is nonzero, and (6) is \(4\lambda^{n-4}+na=0\). The asserted open condition follows, since the determinant has degree \(n-4\). Choose the approximating \(P\) over \(F\) in this open set.

When \(n>9\) take a five-dimensional \(F\)-subspace of \(W_P\) on which (5) retains a nearby smooth real solution with independent differentials and the restricted pencil still has simple determinant roots. Here are details of simultaneous choice. First take a real five-space containing the continued solution and three directions witnessing independence. The solution persists for nearby subspaces. The regular pencil condition is Zariski open and nonempty on the Grassmannian, since over the algebraic closure a nonsingular form and a second form with simple generalized eigenvalues admit a common orthogonal eigenbasis, and any five eigenvectors suffice. Rational matrix charts give the required density over \(F\). For \(n=9\) use \(W_P\) itself.

### 3.3. The quintic and sextic steps

We now have a regular pencil of symmetric five-by-five matrices. On half a unit circle in the pencil a nonsingular matrix goes to its negative. The positive index must cross between two and three. Each crossing is simple, so at such a crossing there is a rank-four member with two positive and two negative squares. Its parameter belongs to \(F\) because the determinant has degree five. The rank-four member is a split quadric cone over \(F\).

Its vertex misses the intersection of the two quadrics. Indeed the derivative of the determinant is proportional to evaluation of the other form at the kernel vector, and is nonzero. Projection from the vertex to the split quadric surface therefore has finite fibers on the intersection, since a line through the vertex cannot lie in the other quadric. At least one of the two rulings gives a nonconstant map to \(\mathbb P^1\) on the local curve (5) through the smooth real solution. Otherwise its image on the surface would be a point.

Choose nearby unramified points of that real arc and vary the ruling parameter over \(F\). Each fiber lies on a plane of the cone. Inside the plane the other quadric and the cubic have an isolated real intersection on the chosen branch, of residue degree at most \(2\cdot3=6\). This gives an \(F\)-direction arbitrarily close to the original one. Lift it, adjusting the multiple of \(P\) and the scale over \(F\) if necessary. Equations (1) hold exactly. This proves the required approximation of the common line.

## 4. Completing the flag and recovering the generator

For a nearby line \(U'\) over \(F\), use the trace quadric on \((U')^\perp/U'\) inside \(V\). Its signature is \((r+s-3,s-2)\), with both indices positive. The original \(Z\) gives a nonzero smooth null direction for the original quotient. As in Section 3.1 it continues nearby and can be approximated there by an \(F\)-direction. Lift it to obtain an isotropic projective plane over \(F\) through the new line. This completes the approximation of the flag.

On that plane divide the trace cubic by the linear equation of the line. Both the residual conic and the trace quartic are defined over \(F\). By (4) they have an isolated real intersection near \(R\), now of residue degree at most \(2\cdot4=8\). It is defined over \(F\). Its coordinates in the embedding basis remain distinct, which says precisely that the chosen element generates \(E\). Choosing a nonzero representative over \(F\) gives the required \(z\). Repeating the argument for each \(R\) in the neighborhood of Section 2 proves the density assertion.

The degrees appearing in order are at most two for choosing real null directions, three for the first cubic, five for the pencil, six for the second point, two for the plane, and eight for the last intersection. Approximation is only used to select open conditions. Each resulting trace equation holds exactly.

## 5. Effect on the original question

Every quintic from the earlier work is solved directly over \(M_8\), as are the rational quintic example and the quintic controlling the exceptional genus-five net. More directly, a genus-five canonical curve has degree eight, so a transverse hyperplane section near any smooth real point gives the desired approximation immediately.

The field \(M_8\) has no nontrivial real extension of degree at most eight inside \(\mathbb R\). Hence if an irreducible degree-nine polynomial over \(M_8\) has one or three real roots, the theorem would replace it by an irreducible polynomial of the displayed five-parameter form. To solve these cases by a direct nonic trinomial one must still remove the coefficients of \(X^4,X^3,X^2\). The proof does not remove them. A totally real irreducible nonic has positive definite trace form, so even \(p_2=0\) is impossible for a nonzero element of that algebra.

The first new totally real symmetric target is therefore degree nine. In the earlier sign-selection strategy one passes from that field to a degree-eighteen extension with two real embeddings and eight nonreal pairs. The theorem applies there, giving four vanishing power sums with real octics. Reaching the degree-eighteen trinomial would need vanishing through power sixteen. This is the gap for that strategy.

A separate distinction matters for interpreting the result. This proof works over a field closed under the low-degree operations alone. Such operations alone cannot solve the original problem, by the bounded-degree obstruction in the question. The theorem advances the real coefficient reduction. A full solution still needs an argument using the unbounded trinomial operations or a counterexample.
