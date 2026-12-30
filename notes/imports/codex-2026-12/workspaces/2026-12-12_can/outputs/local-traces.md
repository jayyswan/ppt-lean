# Prescribing the number field near a trinomial

Let \(F\subset\mathbb R\) be closed under real roots through degree **six**. In particular \(F\) can be the octic field \(M_8\) in the [question](https://mathoverflow.net/questions/518307). Fix a finite ?tale algebra \(E/F\) of dimension \(n\ge9\). Write its real signature as \((r,s)\), with \(r\) real embeddings and \(s\) pairs of complex embeddings. Use \([a]=\operatorname{Tr}_{E/F}(a)\), \(p_j(a)=[a^j]\) and the pairing \([ab]\), with the same notation after real scalar extension.

**Local theorem.** Let \(z\in E\otimes_F\mathbb R\) be any assignment of the distinct roots of
\[
                        X^n+aX+b,\qquad a\ne0,
\]
to the embedding slots, respecting conjugation. In a neighborhood of \(z\) on
\[
                       p_1=p_2=p_3=p_4=0
\]
the generators belonging to \(E\) are dense. The neighborhood in slot coordinates depends only on the real data. In particular the assertion holds **for every prescribed field or algebra of that signature**, even if none of its roots is known over \(F\).

Equivalently, near that trinomial every nonempty real open box of coefficients in
\[
          X^n+c_5X^{n-5}+c_6X^{n-6}+\cdots+c_{n-1}X+c_n
          \tag{1}
\]
contains an equation over \(F\) whose root algebra is isomorphic to \(E\), with the prescribed local labeling. All \(n-4\) displayed parameters can be varied independently within the neighborhood. This is simultaneous approximation. Only the first four vanished coefficients and the isomorphism of algebras are asserted exactly.

The same result holds at any distinct-entry list with \(p_1,\ldots,p_7=0\), with \(s\ge3,\ r\ge1\), provided \(p_8\ne0\) or \(n\ge10\). In particular this deals with arbitrary residual coefficients in degrees above nine subject to these hypotheses. At a simple nonic binomial one obtains approximation of the list itself by taking a limit from \(a\ne0\).

**Original-field improvement.** When \(s\ge7\) the four-trace result works over the original \(M\) without the extra octic operation. See Section 6. This covers the prescribed-target construction for every degree by padding with complex pairs.

The [earlier four-trace proof](real-octics.md) furnished a real open piece starting from two disjoint supports. The issue here is to reach a specified configuration that may be far from that piece. At the exact target, the obvious line \(\langle z,z^2\rangle\) lies on the common quadric and cubic, but the quartic has zero derivative along it. We construct a different line through the same \(z\).

## 1. The required real line

Work over \(\mathbb R\) until Section 4. We seek \(Y\) satisfying
\[
 [Y]=[zY]=[z^2Y]=[Y^2]=[zY^2]=[Y^3]=0,\qquad [z^3Y]=1. \tag{2}
\]
We also require the first six differentials in \(Y\) to be independent, or equivalently independence of
\[
                         1,z,z^2,Y,zY,Y^2. \tag{3}
\]
Then \(z,Y\) span a line on \(p_1=p_2=p_3=0\) with quartic derivative 4 at \(z\). The first six equations continue for nearby \(z'\) with its first four moments zero, by the implicit function theorem. The derivative stays nonzero.

Set \(W=1^\perp\), \(U=\langle z,z^2\rangle\) and \(R=U^\perp_W/U\). This is a nondegenerate real quadratic space of dimension \((n-1)-2-2=n-5\). Indeed \(W\) is nondegenerate and \(U\) is totally isotropic. In \(R\) the classes \(e=z^3,\ k=z^4\) are independent, \(e\) is null, \([ek]=0\) and \([k^2]=p_8\). Independence assertions about powers here follow from the distinct entries of \(z\). Choose a null \(d\) with \([ed]=1,\ [kd]=0\). First meet the two linear conditions and then add a multiple of \(e\) to make \(d\) null. Write \(B=\langle e,d\rangle^\perp_R\). It is nondegenerate and contains \(k\).

Choose a linear lifting of \(R\) back into \(U^\perp_W\) taking \(e,k\) to the indicated powers. All products below use these fixed lifts. For \(u\in B\) put
\[
 A=d+u-\tfrac12[u^2]e,\qquad
 t=-\tfrac12[zA^2],\qquad Y=A+t z^2 .
\]
We have \([A^2]=0,\ [z^3A]=1,\ [z^4 A]=[ku]\). The first five equations in (2) and its normalization are automatic, since \(p_5=0\). The remaining equation is
\[
       C(u)=[A^3]+3t[z^2A^2]+3t^2[ku]=0. \tag{4}
\]
Here \(p_6=0\). The first five differentials are independent. The first three are obvious, the fourth is independent since \(Y\) is nonzero modulo \(U\), and in direction \(z^2\) the first four vanish while the fifth gives 2. It therefore suffices to find a simple real zero along a one-dimensional variation of \(u\).

## 2. Three rescalings

Choose \(w,v\in B\) with \([kw]=1,\ [kv]=0,\ Q=[v^2]\ne0\). If \(p_8\ne0\), the complement of \(k\) in \(B\) is nondegenerate of dimension at least one. When \(p_8=0\), use \(n\ge10\). Now \(k^\perp_B/\langle k\rangle\) has dimension at least one and is nondegenerate. These observations give the choice of \(v\).

When \(p_8=p_9=0\) also require \(s_0=[z^5v]\ne0\). The class \(z^5\) exists in \(R\) since \(p_5=p_6=p_7=0\), and is orthogonal to \(e\) since \(p_8=0\). Its projection to \(B\) is not proportional to \(k\) by independence of the first six powers starting at zero. Thus this extra linear condition and the nonvanishing of \(Q\) hold simultaneously on a real Zariski open subset of \(k^\perp_B\).

Write \(J=[zv^2]\). Use a positive large variable \(x\) and a bounded variable \(y\). Substituting into (4) gives the following leading coefficients as polynomials in \(x\).

| Case | \(u\) | power | coefficient |
|---|---|---:|---|
| \(p_8\ne0\) | \(xv+yw\) | 6 | \(\big(-Q^3p_9+3Q^2p_8(Qy-J)\big)/8\) |
| \(p_8=0,\ p_9\ne0\) | \(x^3v+x^2yw\) | 18 | \(-Q^3p_9/8+3Q^2y^3/4\) |
| \(p_8=p_9=0\) | \(x^2v+xyw\) | 11 | \(3Q^2(y^3-2s_0y)/4\) |

For example, in the last row \(A\) starts with \(-Qx^4e/2\), \(t\) starts with \(Qyx^5/2\) and \([z^2A^2]\) starts with \(-Qs_0x^6\). The degree-12 term in \([A^3]\) vanishes and its other terms have degree at most ten. In the first row one needs both \(J\) and \(Qy\) in \(t\), as they have the same order. The [symbolic checker](check_local_traces.py) expands the three rows using formal trace moments.

Every leading polynomial has a simple real zero. In the last row choose \(y=0\). Divide by the indicated power of \(x\) and use the implicit function theorem at \(1/x=0\). For all sufficiently large \(x\) there is a real zero with nonzero \(y\)-derivative. This proves (2) and (3). In the trinomial case the only exceptional dimension in the choices was nine, where \(p_8=-8a\ne0\).

## 3. More than one choice of the fourth equation

Here is an extension using the same computation. Suppose \(p_8=0,\ n\ge10\), as happens at every trinomial under consideration in those dimensions. If \(p_9=0\) and \(n=10\), or in any higher dimension with \(p_9=0\), choose the third row and allow either sign of \(v\). Then \(s_0\) can be made positive, so there is also a branch with \(y\) tending to the nonzero simple root \(\sqrt{2s_0}\). In the second row the limiting real root is already nonzero.

The good directions \(Y\) from these branches, along with \(z\), span the whole tangent space \(T=\langle1,z,z^2\rangle^\perp\) to the first three equations. To see this, let \(\ell\) kill \(z\) and all these \(Y\). In both rows \(u=x^a v+x^b y w\) with \(a>b>0\) and \(y\) tending to a nonzero value. The term \(t z^2\) in \(Y\) has leading growth \(Qy x^{2a+b}z^2/2\), larger than \(x^{2a}\) in \(A\). Thus \(\ell(z^2)=0\), and the next leading term gives \(\ell(e)=0\). It follows that
\[
                   0=\ell(d)+x^a\ell(v)+x^b y\ell(w).
\]
First vary \(v\) over the indicated open set to see that \(\ell\) kills \(k^\perp_B\), then obtain \(\ell(w)=\ell(d)=0\). This proves the spanning assertion using the chosen lifts and \(U\).

Consequently, for **any homogeneous equation** \(H=0\) defined over \(F\) of degree at most eight, if \(H(z)=0\) and \(dH_z\) is nonzero on \(T\), the octic field can approximate \(z\) with
\[
                  p_1=p_2=p_3=H=0
\]
exactly. Choose a good line with nonzero derivative of \(H\) along it, using Euler's formula for the direction \(z\). The density also holds in a relative real neighborhood by continuation. This statement replaces the fourth equation. It does not impose a fifth one.

## 4. Descent of the line and the last intersection

Use Sections 3.1 through 3.3 of [the real line construction](real-octics.md). We recall the argument to specify which degree bounds matter. The line satisfies (3), unchanged under rebasing its two generators. Choose its first point \(P\) with \(p_4(P)\ne0\), possible because the quartic has a simple root at \(z\). Approximate \(P\) on the common quadric and cubic by using a quadric line through \(P\) transverse to the cubic, and then nearby lines over \(F\). The null directions in \(P^\perp_W/\langle P\rangle\) span this indefinite space and the functional \(P^2\) is nonzero there. This gives transversality. The signature assumption gives index at least three on both sides in \(W\).

For nearby \(P\) the possible second directions in \(\langle1,P,P^2\rangle^\perp/\langle P\rangle\) satisfy two quadrics and a cubic. Condition (3) gives independent differentials, so the direction continues. A general \(P\) gives a regular pencil of quadrics with simple determinant roots by the determinant computation in Section 3.2 of the earlier proof. Slice to five variables preserving transversality and regularity. A real signature change gives a rank-four member of signature \((2,2)\) off its vertex, found with a quintic. The vertex misses the common intersection of the quadrics by simplicity. On the split quadric cone either ruling can be taken over \(F\), and at least one ruling varies along the local real curve. Approximating its parameter on an unramified arc leaves a conic and a cubic in a plane. An isolated real intersection uses degree at most six. Thus the entire line is approximable over \(F\) using only degrees through six.

On that line take the nearby simple real zero of the quartic itself. This last step costs at most four. For Section 3 use the degree of \(H\) instead. This proves the assertions over \(F\), choosing vector representatives by scaling. The distinct entries persist, hence each resulting element generates \(E\). The change from entries to monic polynomial coefficients has nonsingular Vandermonde Jacobian at distinct entries. Newton's identities identify the first four moment conditions with the first four missing coefficients. This proves the box assertion.

## 5. A prescribed target and the gap to real closedness

Let \(y\) be a real algebraic number of degree \(d\ge5\) over \(\mathbb Q\). In \(K=\mathbb Q(y)\) choose \(\delta\) positive at the selected real embedding, negative at every other real embedding, and nonsquare, using weak approximation at one finite place too. Use \(E=K(\sqrt\delta)\otimes_{\mathbb Q}F\). Its dimension is \(2d\), with two real embeddings, both sending \(y\) to the same chosen value.

Apply the theorem at \(X^{2d}-X\). Every sufficiently nearby open box of the form (1), even one excluding all trinomials, contains an equation over \(F\) from which **either real root recovers the exact original \(y\)**. Indeed if \(G\) is the resulting equation, \(z'\) the constructed generator and \(\rho\) either real root, write \(D(X)=G(X)/(X-\rho)\) and \(Y_0=y\otimes1\). Then
\[
                        y=\frac{[Y_0D(z')]}{G'(\rho)}
\]
by evaluating on the embedding slots. All coordinates of the computation except \(\rho\) are over \(F\). The isomorphism with the specified algebra is what makes the recovery exact.

In particular, for the octic variant it would suffice to solve (1) over \(M_8\) on **any** nonempty open coefficient box inside this neighborhood in each even degree \(2d\), \(d\ge9\), even if the boxes shrink arbitrarily fast with the degree. They need not meet the trinomial locus. Conversely real closedness would give every such box. This criterion still has many free coefficients. Approximation by points over a noncomplete field does not give an exact point on the thinner trinomial locus. That remains the gap.

## 6. Removing the extra root operations for seven or more pairs

The line construction in Section 4 can be made with quadratics and cubics if \(s\ge7\). The final quartic is available over \(M\) by the usual real cubic resolvent and quadratics. To be explicit, after depressing a quartic to \(x^4+c x^2+d x+e\) with \(d\ne0\), take a positive solution \(u\) of \(u((c+u)^2-4e)=d^2\), which exists by the signs at zero and infinity. Factor as \((x^2+\sqrt u\,x+v)(x^2-\sqrt u\,x+w)\) with \(v+w=c+u,\ w-v=d/\sqrt u\). The case \(d=0\) is biquadratic.

**Two real quadrics.** Let \(q,b\) be real quadratic forms on an \(N\)-space such that every nontrivial linear combination has at least two positive and two negative squares. For any nonzero linear functional \(\ell\), there is a common zero off \(\ell=0\) with independent gradients.

First, \(b\) takes both signs on the null cone of \(q\). Otherwise, changing sign if necessary, \(b\ge0\) there. For \(q(u)>0>q(v)\), restrict to their indefinite two-plane. In coordinates with \(q=X^2-Y^2\), write \(b=A X^2+2BXY+C Y^2\). Then \(A+C\ge2|B|\), so \(b-(A-C)q/2\) is positive semidefinite on this plane. In particular \(b(v)/q(v)\le b(u)/q(u)\) for every such pair. A single real number between the supremum on \(q<0\) and the infimum on \(q>0\) gives a semidefinite combination globally, a contradiction.

Both signs occur on the smooth null cone with \(\ell>0\). Indeed smooth null vectors are dense in the cone, a hyperplane cannot contain a relatively open part of the smooth cone of a form of rank at least four, and one may change the sign of the vector. This part of the cone is connected. Normalize \(\ell=1\). If \(\ell\) is nonzero on the radical, solve for a radical coordinate and use connectedness of the punctured null cone of the nondegenerate part (both indices at least two). Otherwise discard the free radical coordinates and use the vector dual to \(\ell\). For a null dual the slice is a graph in hyperbolic coordinates. For a positive dual the slice is a negative level on its orthogonal complement, connected since the negative index is at least two. The negative dual case is symmetric.

The union of kernels of the pencil has dimension at most \(N-3\), since each kernel has dimension at most \(N-4\) and the parameter has dimension one. It is closed by compactness of the projective parameter. Removing it from the smooth null cone with \(\ell>0\) leaves a connected manifold. Indeed the removed set is semialgebraic of codimension at least two there, so one can perturb a connecting path to miss each stratum of a finite smooth stratification by transversality. Join points of opposite signs outside the removed set. At a zero of \(b\) on this path the two gradients are independent, as required.

**Approximation on two quadrics.** For forms over a real field closed under positive square roots, smooth common zeros can be approximated over that field whenever \(q\) has both indices at least two. Here smooth means the two gradients are independent. Through such a point \(u\) choose a line on \(q=0\) transverse to \(b=0\). Indeed the null directions in \(u^\perp_q/\langle u\rangle\) span the quotient by indefiniteness, and the functional \(b(u,-)\) is nonzero there. Choose a direction outside its radical, meaning outside the radical of the quotient quadratic form. Approximate \(u\) on the quadric by field points, using diagonalization and rational projection, leaving any radical coordinates free. The smooth null direction continues in the varying quotient and there too can be approximated over the field. Intersect the resulting line with \(b=0\) by a quadratic and take the nearby simple root.

**Apply these facts to the trace algebra.** Start with the transverse line from Section 1. As before take a general first point \(P\) on this line. Use \(Y\) for a complementary generator of the line, rebasing if needed. The six vectors in (3) with \(z\) replaced by \(P\) remain independent. Take \(P\) with distinct entries, possible since the line contains the original distinct-entry point. On the whole algebra consider
\[
                      q(v)=[v^2],\qquad b(v)=[P v^2].
\]
Every nontrivial combination has both indices at least \(s\), since on each complex pair it is \(2\operatorname{Re}((\alpha+\beta P_i)v_i^2)\) with nonzero coefficient and thus signature \((1,1)\). Restrict now to
\[
              D=\langle1,P,P^2,Y,PY\rangle^\perp .
\]
Each index decreases by at most five. On \(D\) the functional \([Y^2v]\) is nonzero by (3). The first fact supplies a common null \(v\in D\) with independent gradients there and \([Y^2v]\ne0\). Thus \(Y+t v\) stays on both quadrics, and the cubic \([(Y+t v)^3]\) has a simple zero at zero.

Approximate \(P\) over the field as in Section 4, using at most cubics. For this new \(P\) continue the common zero \(Y\) of \(q,b\) in \(\langle1,P,P^2\rangle^\perp\), using (3) for independence, and approximate it there over the field by the second fact. No cubic condition on this approximation of \(Y\) is needed yet. Continue \(v\) in the varying space \(D\), using the independent gradients just obtained, and approximate it by the second fact again. All linear spaces have constant dimension nearby. The line \(Y+t v\) with the new data still stays on the two quadrics. Take the nearby real cubic root in \(t\) to restore the missing cubic condition on \(Y\). Now the span of \(P\) and the corrected \(Y\) gives the desired nearby line over the field. This proves the improvement.

**Padding.** In Section 5 take any \(m\ge\max(d,8)\) and replace \(E\) by
\[
                 E\times F(i)^{\,m-d},
\]
omitting the extra factors for \(m=d\). Extend \(Y_0\) by zeros. Now \(n=2m\) and \(s=m-1\ge7\). The only real embeddings are still the original two, so the recovery formula is unchanged. Thus the open-box criterion of Section 5 holds for the original field \(M\) as well. It is enough to have such a box in an unbounded sequence of even degrees, using the matching neighborhood at \(X^{2m}-X\) in each degree.

