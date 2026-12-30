# Six traces for totally real targets using real quartics

This strengthens [the six-trace argument](six-traces.md) in the totally real case. The previous argument used an auxiliary sextic. The new step pairs off two of those six intersections over \(F(i)\) in a larger ambient space before solving the remaining quartic.

**Theorem.** Suppose \(F\subset\mathbb R\) is closed under real roots of equations of degrees at most four. Let \(K=F(y)\subset\mathbb R\) be totally real of degree \(d\ge9\) over \(F\), and distinguish the given embedding. Then there exist \(A,W\in K\) with \(W\) positive there and negative in every other embedding, for which
\[
 P(X)=N_{K/F}((X-A)^2-W)
        =X^{2d}+\sum_{j=0}^{2d-7}a_jX^j
\]
is irreducible, with two real roots. The given \(y\) is the value of the same polynomial over \(F\) at either real root of \(P\).

In particular this applies to the original field \(M\) of [MathOverflow 518307](https://mathoverflow.net/questions/518307), without adding the octic operation. It does not yet give a trinomial. For a totally real nonic the tail still starts at \(X^{11}\).

## 1. A real approximation lemma

Let \(Q,H,C\) be forms over \(F\) in eight variables, respectively of degrees \(2,2,3\), with the following properties.

* \(Q\) has signature \((7,1)\).
* The pencil of \(Q,H\) has determinant with eight simple roots and contains a real nonsingular member of signature \((4,4)\).
* \(R\) is a common real projective zero where the three differentials are independent.

Then \(F\)-points of \(Q=H=C=0\) approximate \(R\) arbitrarily closely.

We prove this in three parts. Write \(B=F(i)\). This field contains every root of every polynomial of degree at most four over it. Indeed square roots follow by the real and imaginary part formulas. For cube roots use a real cube root of the modulus and solve the triple-angle cubic for a cosine, choosing the sign of the sine to match the given complex number. The cubic and quartic formulas now apply.

### 1.1. Complex points over \(B\) are dense

We claim that \(B\)-points of \(S=\{Q=H=C=0\}\subset\mathbb P^7\) are dense in its complex points in the ordinary topology. The claim concerns the underlying point set, including potentially singular or multiple components.

Work in the smooth complex six-dimensional quadric \(Q=0\). Every component of \(S\) has dimension at least four. It suffices to approximate a general smooth point \(T\) of each **reduced** component, away from the others, since these points are dense in the component. Here is a detailed argument for choosing a projective three-space \(D\) on the quadric through \(T\) transverse to the component inside the quadric.

The tangent space to the quadric at \(T\) identifies, up to scale, with \(T^\perp/\langle T\rangle\) for the quadratic form \(Q\), a nonsingular space of dimension six. The tangent of the component has codimension at most two in this space. There is a maximal isotropic three-space mapping onto the quotient by that tangent. In codimension one take any null vector on which the defining linear form is nonzero, then extend it. In codimension two take independent defining forms \(a,b\). Choose a null vector \(v\) with \(a(v)\ne0\) whose polar form is outside \(\langle a,b\rangle\). This is possible since the irreducible null cone spans the whole space. The form \(a(v)b-b(v)a\) does not vanish identically on \(v^\perp\). Null vectors span \(v^\perp\), so choose a null \(w\) there on which it is nonzero. Extend the totally isotropic span of \(v,w\) to dimension three by the split quadratic space construction over \(\mathbb C\). Codimension zero requires no condition. Lifting gives the desired \(D\).

Projective three-spaces on \(Q\) defined over \(B\) approximate \(D\). One direct verification is to approximate a basis of its isotropic vector four-space by choosing the first isotropic vector on the quadric and then successively choosing isotropic vectors in orthogonal quotients. At each stage the nonsingular quotient over \(B\) splits by diagonalization and square roots. Its complex null directions can be approximated over \(B\) by rational projection, including in dimension two where both directions are defined over \(B\). The corresponding real or complex local choices of representatives vary continuously, by using a nonzero minor for each linear system. Transversality ensures that each sufficiently close new three-space still meets the reduced component near \(T\).

We may also require that \(H\) on this new three-space be nonsingular. Indeed, over \(\mathbb C\) simultaneously write \(Q=\sum X_j^2\), \(H=\sum \lambda_j X_j^2\), possible by the eight distinct eigenvalues. The maximal null spaces spanned by \(e_{2j-1}+i e_{2j}\) for \(1\le j\le4\), or with just one sign reversed, have nonsingular restriction of \(H\) and give examples in both families. The [two components of the maximal orthogonal Grassmannian](https://oda.oslomet.no/oda-xmlui/bitstream/handle/11250/3163666/Counting_Ortho_9Nov_2.pdf?isAllowed=y&sequence=4#page=8) are irreducible and the two examples are in opposite components because their vector intersection has dimension three. Thus nonsingular restriction is dense in each family. First perturb \(D\) to meet this open condition, then approximate over \(B\).

Inside the resulting three-space, \(H\) cuts out a smooth split quadric surface over \(B\). It remains to approximate the points cut on it by the cubic. In the two ruling coordinates the restriction is bihomogeneous of degree \((3,3)\). Through a point take a ruling line. If the cubic vanishes on the line, the parameter lies in \(B\) since its coordinates solve the simultaneous vanishing of the coefficients, each a binary cubic in the parameter, unless the entire quadric lies in the cubic, which is simpler. Otherwise a root of the restricted binary cubic persists nearby over \(\mathbb C\), including at multiple roots, and all roots on a \(B\)-line belong to \(B\). This proves the required complex approximation under the simple-pencil hypothesis.

### 1.2. A real plane with two real intersections and a nonreal pair

Take a split member \(J=H-\lambda Q\) of signature \((4,4)\), changing its overall sign if necessary. Let \(b_Q,b_J\) be the symmetric bilinear forms giving the quadrics. We construct a real projective plane in \(J=0\) through \(R\), on which \(Q\) cuts a smooth real conic meeting the cubic transversely at \(R\) and at just one more real point. The plane need not be defined over \(F\).

In the split six-space \(R^{\perp_J}/\langle R\rangle\) of signature \((3,3)\), the linear forms \(\ell=b_Q(R,-)\) and \(c=dC_R\) are independent by the assumed transversality. The hyperplane \(\ker\ell\) contains a totally \(J\)-isotropic two-plane \(U\) on which \(c\) does not vanish identically. Indeed its restriction of \(J\) has both positive and negative indices at least two, so the null vectors span that hyperplane. Choose a nonradical null vector on which \(c\) is nonzero and extend it to a null two-plane inside the hyperplane, avoiding its radical. This is possible by passing to the nonsingular quotient, whose Witt index is at least two. Thus \(U\) does not contain the \(J\)-dual vector \(l\) of \(\ell\), which is either outside the hyperplane or spans its radical.

Lift a basis \(u,v\) of \(U\) to \(R^{\perp_J}\). The restriction of \(Q\) to their span is positive definite since \(Q\) is positive definite on \(R^{\perp_Q}/\langle R\rangle\). Vary \(U\) among null two-planes so that on a moving basis \(u_t,v_t\) the covector \(\ell\) has expansion \(t\eta+O(t^2)\) with \(\eta\) any chosen covector independent of \(c|_U\). For clarity, in the six-dimensional quotient take \(a\in U^\perp\) with \(b_J(l,a)=1\), possible since \(l\notin U\). Choose \(b\) representing \(\eta\) on \(U\). The skew-adjoint map
\[
       D(x)=b_J(b,x)a-b_J(a,x)b
\]
has \(\ell(Dx)=\eta(x)\) on \(U\). Act by \(\exp(tD)\) and lift using a fixed linear section. The projective plane through \(R,u_t,v_t\) stays on \(J\).

In this plane write points as \(R+t(xu_t+yv_t)\). Divide the quadric equation by \(t^2\) and the cubic by \(t\). At \(t=0\) the limiting equations are
\[
             Q(xu+yv)+2\eta(x,y)=0,\qquad c(xu+yv)=0 .
\]
These are an ellipse and a line cutting it in two simple real points, one the origin. For every sufficiently small nonzero \(t\) they continue to two transverse real solutions. There are no further real solutions. There are no real points at infinity by positive definiteness, and the scaled real conics stay in a bounded region because the positive definite quadratic parts stay uniformly positive and the linear terms are bounded. Any further solutions would accumulate at one of the two simple limiting solutions, contradicting local uniqueness.

The conic is nonsingular for small nonzero \(t\), since its definite quadratic part and nonzero linear term give a positive-radius ellipse. The cubic cannot contain it by transversality. The other four intersections counted with multiplicities are nonreal. Choose one conjugate pair \(P,\overline P\).

### 1.3. Reconstructing a nearby plane over \(F\)

The line \(L=\langle P,\overline P\rangle\) lies on \(J\). Its restriction of \(Q\) is positive definite on the underlying real vector plane. Indeed the real and imaginary parts of a representative of \(P\) are independent, \(Q\)-orthogonal and of equal norm. A form of signature \((7,1)\) does not allow a negative definite or totally null two-plane.

Choose a nearby \(B\)-point \(P'\) of \(S\) by Section 1.1. Its conjugate is automatically in \(S\). The line \(L'\) through them is defined over \(F\). The real number
\[
 \lambda'=\frac{b_H(P',\overline{P'})}{b_Q(P',\overline{P'})}
\]
is in \(F\), since conjugation fixes the quotient and the denominator is nonzero. Both points lie on both quadrics. Therefore \(J'=H-\lambda' Q\) contains the whole line, and \(\lambda'\) is close to \(\lambda\). The form \(J'\) retains signature \((4,4)\).

Planes on \(J'\) through \(L'\) correspond to null directions of the nonsingular quotient \((L')^{\perp_{J'}}/L'\) of signature \((2,2)\) in vector-space notation. The original plane direction continues nearby by smoothness, and null directions over \(F\) approximate it by diagonalization and rational projection. We obtain a plane over \(F\) near the one in Section 1.2. Its smooth \(Q\)-conic still meets the cubic transversely near \(R\), by the implicit function theorem. The conic splits over \(F\) since it has real points and \(F\) contains positive square roots. In its parametrization the binary sextic has the known conjugate pair over \(B\). Remove their quadratic factor. The real intersection near \(R\) is now a real root of a polynomial of degree at most four over \(F\). Letting the approximations improve proves the lemma.

## 2. Applying the lemma to a totally real number field

We use equations (1) of [the six-trace note](six-traces.md). In the totally real case the real starting values assigned to the distinguished slot are \(A_1=0,W_1=1\). Those assigned to the other slots are \(A_j=\cos((j-1)\pi/d)\), \(W_j=-\sin^2((j-1)\pi/d)\) for \(2\le j\le d\). Thus the list of roots is exactly that of \(X^{2d}-1\). In particular the signs and distinctness hold. The five \(W\)-gradients for \(H_2,\ldots,H_6\) have rank five by the Chebyshev evaluation calculation in Section 2 of that note.

Fix a nearby trace-zero \(A\) and eliminate the two linear conditions \(H_2=H_3=0\). This time use a **seven-dimensional** affine slice of their solution space, the entire space if \(d=9\). Choose it so that \(H_4,H_5,H_6\) have independent gradients at a nearby common real zero. This is an open condition by the implicit function theorem. Their homogenizations give \(Q,H,C\) in eight variables, taking \(H_5/5\) for the second quadric. The quadratic part of \(H_4\) in \(W\) is \(\operatorname{Tr}(W^2)\), positive definite by total reality. The existence of the smooth real zero forces signature \((7,1)\) for its homogenization, by completing the square.

As in Section 3 of the six-trace note we can make these choices over \(F\) and impose simple pencil roots too, provided that condition is nonempty in split coordinates. For the certificate use
\[
       A=(-9,-6,-3,0,1,2,3,5,7,0,\ldots,0)
\]
and \(W_i=0\) for \(i>9\). Solve for the first two \(W\)-coordinates and take the next seven as variables. Then \(\det(H-tQ)=(-64/9) f(t)\), where
\[
\begin{split}
 f(t)={}&1831631t^8-2124726t^7-94399733t^6+180379728t^5\\
        &+846683793t^4-1801577646t^3-550294479t^2\\
        &+1414756692t+51744420.
\end{split}
\]
The leading coefficient is nonzero modulo seven and the discriminant is \(4\) modulo seven. The [exact checker](check_six_traces.py) verifies both assertions. The parameter-space argument only uses this example for nonvanishing, so zero slots outside the first nine cause no sign problem.

Follow a half-circle of the now regular real pencil from \(Q\) to \(-Q\). The positive index moves from seven to one by unit steps, hence attains four at a nonsingular member. No root of the pencil determinant needs to be adjoined.

Section 1 now gives an actual \(W\) over \(F\) on the slice, arbitrarily close to the specified real solution. More precisely, the coordinates in the fixed \(F\)-basis of \(K\) belong to \(F\), so \(W\in K\). Keep the required signs and all root values distinct. Negative values in the other embeddings make \(W\) a nonsquare in \(K\). In the field \(K(\sqrt W)\) the element \(z=A+\sqrt W\) has \(2d\) distinct embedding values and hence generates the field. Equations \(H_1=\cdots=H_6=0\) and Newton's identities give the six missing coefficients. Expressing \(y\) in the power basis of \(z\) proves the recovery assertion because both real embeddings of the quadratic extension restrict to the distinguished embedding. This proves the theorem.

## 3. A uniform version for every real target

There is a useful way to handle other signatures. Let \(K=F(y)\) have signature \(r+2s=d\), with one distinguished real embedding. Put
\[
  k=\max(0,9-r-s),\quad D=d+k,\quad T=K\times F^k .
\]
Use \(T=K\) when \(k=0\). Then \(y\) can be recovered by a polynomial over \(F\) from either real root of a separable polynomial
\[
               X^{2D}+\sum_{j=0}^{2D-7} b_j X^j\quad (b_j\in F)
\]
having exactly two real roots. For \(d\ge17\) one always has \(k=0\). If \(k>0\) there are \(k\) known quadratic factors without real roots. They must be retained to guarantee the six vanishing coefficients.

To prove this, apply the real starting construction of [Section 2 of the six-trace note](six-traces.md) to the \(D\) slots of \(T\). It only uses the signature of the real algebra. All extra real slots take conjugate pairs, hence negative \(W\). After the first two linear constraints the space of directions has codimension two in the underlying vector space of \(T\). On this latter space the quadratic form \(\operatorname{Tr}(W^2)\) has positive index \(r+s+k\ge9\). Consequently there is a seven-dimensional direction space with positive definite restriction after the two constraints. Such choices form a nonempty ordinary open subset of the Grassmannian. Those on which the remaining three differentials are independent form a nonempty Zariski open subset by the rank-five calculation. We can therefore impose both properties on a slice through the starting solution.

Now perturb the affine slice and \(A\) as in Section 2, retaining positivity, transverse real solvability and the signs. The pencil certificate applies unchanged, since the split algebra over the algebraic closure has \(D\) slots regardless of the descent data. The lemma supplies the desired point over \(F\). In \(T[S]/(S^2-W)\) the element \(z=A+S\) has \(2D\) distinct entries and generates the entire algebra. Express \((y,0,\ldots,0)\in T\) as a polynomial in \(z\). Only the two slots over the distinguished embedding of \(K\) give real values, so this polynomial recovers \(y\) at either one. When the \(K\)-part of \(W\) is a square the construction is still valid, though the norm polynomial need not be irreducible.

## 4. Boundaries of the result

The real approximation lemma also applies to each smooth real point of any system satisfying its hypotheses, independently of the trace interpretation. The proof does not assume that \(F\) is complete. Only the parameter choices and the control of real branches use topology. Every final equation holds exactly.

The argument in [the six-trace note](six-traces.md) avoids extra slots for every signature in degree at least nine if real sextic roots are allowed. For either method we need to get beyond the remaining coefficients to obtain an allowed trinomial. No solution of the unrestricted closure problem is claimed.
