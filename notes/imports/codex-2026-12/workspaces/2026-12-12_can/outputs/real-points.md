# Real points from real trinomial operations

Research note on [MathOverflow 518307](https://mathoverflow.net/questions/518307). The full problem remains open in this note.

Let \(L=\mathbb R\cap\mathbb Q^{\rm solv}\) and let \(M\) be its closure in \(\mathbb R\) under field operations and all real roots of \(X^n+aX+b\). Here are positive results about the original field, without adding any polynomial operations.

**Theorem A.** Let \(C/M\) be a smooth projective geometrically integral curve of genus \(2,3,4\) or \(5\). Then \(C(M)\) is dense in \(C(\mathbb R)\) in the real topology, with one possible exception in genus five. The exception has the following explicit form in the projective space of a totally real quintic field \(K/M\).
\[
                 x^2\in u\langle 1,\theta\rangle_M,\qquad
 K=M(\theta),\quad u\in K^\times .
\]
Here \(x\) is a nonzero element of \(K\) up to \(M^\times\). This is a system of three quadrics. The exception is a remaining question, not a counterexample. For a canonical net already given over \(L\) whose determinant is geometrically integral, the construction uses at most one real Bring radical over \(L\) and then equations of degrees at most four.

**Theorem B.** For \(k\ge1\), let \(P_k\) be the following assertion.

> Suppose a geometrically integral affine curve over \(\mathbb Q\) is cut out scheme-theoretically by \(k\) equations of degree at most two in \(k+1\) variables. For \(k\ge3\) suppose the linear span of the homogenized quadrics contains a nonzero singular quadric over \(\mathbb Q\). Then the \(M\)-points are dense in the smooth real locus.

Then
\[
 M=\mathbb R\cap\overline{\mathbb Q}\quad\Longleftrightarrow\quad
 P_k\text{ holds for all }k.
\]
The assertions \(P_1,P_2,P_3\) hold unconditionally, even with coefficients and the singular member defined over \(M\). In particular this solves the first three cases of an equivalent problem in which one equation is the graph \(z=q(x,y)\) of any quadratic polynomial for \(k\ge3\). Its homogenization omits at least one coordinate and is singular. The projective closure may have singularities and the equations may have extra components at infinity.

For three equations the extra hypothesis can be dropped unless the curve is birational to the explicit exception in Theorem A. Section 5 gives positive cases with arbitrarily many equations, unbounded gonality and symmetric monodromy. Section 6 explains where the approach stops. The earlier three-real-root quintic argument is included for completeness.

## 1. From real quintics to points on plane curves

Write \(F=M\). It is Euclidean, meaning that positive elements are squares. It contains all real roots of cubics by translation. Put \(B=F(i)\). Every element of \(B\) has a square root in \(B\) by the ordinary real and imaginary part formula. Every element has a cube root there too. For a number of modulus one solve \(4u^3-3u=\operatorname{Re} z\) with \(|u|\le1\) and choose the sign of \(\sqrt{1-u^2}\) to get the desired imaginary part after cubing. Handle the modulus separately. Thus \(B\) contains the roots of every cubic and quartic over it, and the real roots of quartics over \(F\) belong to \(F\). In fact \(B\) has no nontrivial finite Galois extension with solvable group of order divisible only by 2 and 3, since such a group would have a quotient of order 2 or 3.

We use the following elementary observation throughout. A nonconstant morphism of smooth curves over \(F\) of degree at most four to the projective line gives density on the real locus of its source. Away from the finitely many ramification points, vary the parameter in a small real interval and choose a value in \(F\). The point on the selected real branch has residue degree at most four and so is \(F\)-rational. This argument also works with a target curve whose \(F\)-points are dense on its real locus. A nonconstant linear system with fixed points gives a morphism after removing the fixed part and taking a pencil.

### Quintic lemma

Every real root of a quintic over \(F\) with some nonreal root belongs to \(F\). Only the irreducible case needs work. For a real root \(y\), put \(K=F(y)\). Work in the four-dimensional trace-zero space with forms
\[
 Q(z)=\operatorname{Tr}_{K/F}(z^2),\qquad
 T(z)=\operatorname{Tr}_{K/F}(z^3).
\]
We want a nonzero common zero. For one real embedding the signature of \(Q\) is \((2,2)\), so a projective line on \(Q=0\) over \(F\) suffices by the binary cubic on it.

For three real embeddings the signature is \((3,1)\). Over \(B\) take a line on the split quadric and find a point \(P\) on it with \(T=0\). If it is real we are done. Otherwise the line joining \(P\) and its conjugate is defined over \(F\) and cannot lie on the quadric. Planes through this line cut conics on the quadric and two of the six intersection points with the cubic are already known.

Here are details ensuring a residual real point. In the five embedding coordinates the first three power sums vanish at \((1,-1,0,i,-i)\), with independent differentials. Thus the intersection has a smooth real arc. The intersection is a smooth geometrically integral curve. Indeed a dependence of the differentials would leave at most two distinct coordinate values, impossible for a nonzero vector with first and second power sums zero. The cubic does not vanish identically on the quadric, as the vector \((1,\zeta_3,\zeta_3^2,0,0)\) shows, and a projective complete intersection curve is connected. Projection to the pencil is nonconstant since the curve is not planar. Choose an \(F\)-plane meeting the arc transversely and giving a smooth conic. The line through the conjugate pair is positive definite for \(Q\), so its orthogonal complement has signature \((1,1)\) and only two planes in the pencil can give singular conics. The smooth real conic is parametrizable over \(F\) by diagonalizing its form. On it the residual divisor has degree four, hence our real point is defined over \(F\).

The resulting nonzero \(z\) generates \(K\) by primality and trace zero. Newton's identities give its polynomial \(X^5+aX+b\). A real trinomial step therefore gives \(z\), and expresses \(y\) by field operations. This proves the lemma. It uses only low-degree operations before that last quintic.

### Plane quintics

Let \(D\) be a geometrically integral plane quintic over \(F\) with a smooth real point. There exists a real line meeting \(D\) transversely with at least one nonreal pair. Indeed take the line through any nonreal complex point of \(D\) and its conjugate. A small real perturbation keeps an intersection near each of these two points and can be made transverse everywhere. Choose such a line over \(F\). Its residual odd number of real intersections is positive, so the quintic lemma gives a smooth \(F\)-point. Projection from this point has degree at most four on the normalization.

Consequently \(F\)-points are dense on **all** smooth real arcs of \(D\), including components missed by the first line. For a plane curve of degree at most four over \(F\), use sections by nearby transverse lines directly. This works even when the curve is reducible. At degree five, geometric integrality or a separate argument is essential.

## 2. Proof of Theorem A

We use the classical [canonical descriptions in genera four and five](https://www.math.stonybrook.edu/~robert.lazarsfeld/LSGAV.Prelim.Draft.pdf#page=171), also discussed in [Vakil's algebraic geometry notes](https://math.stanford.edu/~vakil/216blog/FOAGjun2711publicimperfect.pdf#page=445). It suffices to consider a nonempty real locus.

Hyperelliptic curves of genus at least two have a unique degree-two pencil. It descends to a map to a conic over \(F\), which splits because it has a real point and \(F\) is Euclidean. The same argument works for a trigonal curve of genus five. Indeed two distinct degree-three pencils would map it birationally onto a \((3,3)\) curve on a product of lines, of arithmetic genus four. The alternative of a degree-three map onto the image would make the pencils identical. In both descent arguments the unique pencil is invariant as a linear system, so its target descends as a form of the projective line. A nonhyperelliptic genus-three curve is a plane quartic.

For genus four the canonical curve is the intersection of a quadric and a cubic in \(\mathbb P^3\). Over \(B\) the quadric contains a line, giving a \(B\)-point \(P\) on the curve by the cubic. Subtracting \(P+\overline P\) from the canonical system gives a system over \(F\) of degree four and dimension at least one by Riemann–Roch. The argument works with the doubled point if \(P\) is real. The density observation proves the result.

### The net of quadrics

The remaining canonical genus-five curve is a smooth complete intersection of three quadrics in \(\mathbb P^4\). Their span is defined over \(F\). Represent the quadrics by symmetric matrices and consider
\[
 A(\lambda)=\lambda_0 A_0+\lambda_1 A_1+\lambda_2 A_2,\qquad
 \Delta:\det A(\lambda)=0
\]
in the parameter plane. The following details control singular cases over the algebraic closure.

* Rank at most two is impossible. The vertex would have dimension at least two and meet the other two quadrics, contradicting smoothness of the base curve.
* At rank four the derivative of the determinant in a direction \(H\) is a nonzero scalar times \(v^t H v\), with \(v\) spanning the kernel. Some direction has nonzero derivative, since otherwise the vertex is a singular point of the base curve.
* At rank three the two complementary quadrics restrict to binary quadratics on the kernel with no common projective zero, again by smoothness. The determinant of their pencil has two distinct zeros. To see this, the two quadratics define a degree-two map of the projective line. Its two ramification points have different images and correspond to the singular members. By taking the Schur complement of the invertible three-by-three block, the initial term of \(\det A\) in two local parameters is exactly this binary determinant times a nonzero constant. Thus these points are ordinary nodes.

In particular the determinant is nonzero as a polynomial and its curve is reduced with only finitely many singularities.

There exists a real smooth point of \(\Delta\) with rank four and signature \((2,2)\) on the quotient by the kernel. Take a real projective line avoiding the nodes and transverse to \(\Delta\). Traverse half the circle of unit vectors in the underlying two-dimensional vector space, from a nonsingular \(A\) to \(-A\). The number of positive eigenvalues changes from \(j\) to \(5-j\) in steps of one, so some crossing passes between two and three. The desired signature persists on a neighborhood in the smooth locus.

If \(\Delta\) is reducible over \(F\), each factor has degree at most four, so the crossing can be approximated over \(F\). If it is geometrically integral use Section 1. If it is irreducible over \(F\) but geometrically reducible, primality of five forces five distinct conjugate lines. At least one line is fixed by complex conjugation since there is a smooth real point. A generic \(F\)-line gives an irreducible quintic section in this case, with one point on each line, by transitivity. If some of the lines are nonreal, the quintic lemma gives an \(F\)-point in that section, a contradiction. Thus the only outstanding possibility is five transitively conjugate real lines. Such a configuration contains **no** \(F\)-point, since one would lie on all five lines and the only singularities are nodes.

In every other case take the resulting rank-four split member over \(F\). The vertex misses \(C\). Projection from the vertex to the split quadric surface followed by one of its rulings gives a map to the projective line. Each fiber is cut on a plane of the cone by the other two quadrics, of length four by Bézout. No plane can contain a curve in this intersection because \(C\) is integral and nondegenerate. This proves density. In particular the existence of **any** singular member defined over \(F\), of any signature, excludes the outstanding case.

### What the five lines mean

Here is a direct verification of the claimed exceptional form. On any one of the five lines each entry of \(\operatorname{adj}(A)\) is a binary quartic vanishing at the four distinct intersections with the other lines. All entries are therefore multiples of the same quartic. The rank-four members of that line have a common kernel vector up to scale. The five resulting directions are independent. In fact a general pencil \(B_0-tB_1\) with \(B_1\) invertible has these five directions as eigenlines of \(B_1^{-1}B_0\) with distinct eigenvalues. For any two different directions the matrix pairing vanishes on each of the two corresponding lines in the parameter plane, hence vanishes identically by linearity. The entire net is diagonal in these coordinates.

The field of definition \(K\) of one line is totally real of degree five over \(F\). Choose a kernel vector over \(K\) and its five conjugates as the basis above. Equivalently the original \(F\)-space is identified with \(K\) by \(x\mapsto\operatorname{Tr}_{K/F}(xv)\), taking the trace coordinatewise. The diagonal equations become three independent linear conditions on \(x^2\in K\). The common two-dimensional subspace has a basis \(u,u\theta\) with \(\theta\notin F\), so \(F(\theta)=K\). This proves Theorem A. The diagonal curves are often called [Humbert curves](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/23885CE33950EFB14ABC6A5C3AAE03AE/S0017089523000174a.pdf/geometric_aspects_on_humbertedge_curves_of_type_5_kummer_surfaces_and_hyperelliptic_curves_of_genus_2.pdf).

## 3. Three affine quadrics, including the boundary at infinity

Work over \(F\). Let \(X\) be the affine curve in Theorem B and \(C\) the smooth projective normalization of its projective closure \(Y\). It is enough to approximate on \(C\), since the map is an isomorphism above the smooth affine locus. Assume this locus has real points. Write \(r\) for the dimension of the projective span of \(Y\) and \(d\) for its degree.

Inside its span, \(d\le 2^{r-1}\) by affine Bézout. Indeed one can choose \(r-1\) general linear combinations of the equations cutting properly on the affine part, at each step avoiding all components of dimension greater than one. Any components at infinity can only reduce the affine degree bound. For \(r\le3\) projection gives a map of degree at most four. This includes \(P_1,P_2\).

Suppose \(r=4\), so \(d\le8\). The [Castelnuovo genus bound](https://publications.ias.edu/sites/default/files/residues.pdf#page=27) gives
\[
 g(C)\le 3\binom m2+m\epsilon,\quad d-1=3m+\epsilon,\quad 0\le\epsilon<3.
\]
This is at most five, with five possible only at degree eight. At \(g=5,d=8\) the hyperplane divisor \(H\) has at least five sections. Riemann–Roch gives a section of \(K_C-H\) of degree zero, so \(H\) is canonical and the five coordinate sections give the full canonical system. In the nonhyperelliptic, nontrigonal case of Section 2 the three defining quadrics span its net, by independence and dimension. The hypothesized singular member excludes the exceptional configuration. This proves the claim in genera two through five.

Genus zero follows by the conic argument. We give the genus-one details because a real point alone is not a justification for choosing an origin over \(F\).

* If \(d=5\), take a hyperplane through a nonreal conjugate pair of smooth complex points of \(Y\). A small perturbation to a general hyperplane over \(F\) preserves a nonreal pair and gives a reduced section in the smooth locus. The quintic lemma gives a real \(F\)-point. Its double gives a degree-two pencil on \(C\).
* If \(d=6\) or \(8\), there is a \(B\)-point \(P\) on \(C\) with \(dP\sim H\). Indeed over the algebraic closure these points form a nonempty torsor under \(J[d]\) for the Jacobian elliptic curve \(J\), by surjectivity of multiplication by \(d\). Their Galois action is contained in the affine group with translations \((\mathbb Z/d)^2\) and linear part \(\mathrm{GL}_2(\mathbb Z/d)\). The linear group is solvable with prime divisors only 2 and 3, by reduction modulo 2 and 3, the prime-power congruence kernels being prime-power groups. Here \(\mathrm{GL}_2(\mathbb F_2)\simeq S_3\) and \(\mathrm{PGL}_2(\mathbb F_3)\simeq S_4\). Section 1 therefore gives the assertion. Use the degree-two divisor \(P+\overline P\) over \(F\).
* Suppose \(d=7\). Two general homogenized quadrics meet properly in a surface of degree four. There is no common factor of the whole system, since the affine base is a curve and its span is full, and each equation has a nonzero quadratic part. If the third quadric contained a surface component, that component would be at infinity, leaving degree at most \(2(4-1)=6\) for the curve. Thus all three meet properly in a projective complete intersection of degree eight. The residual component is a line \(\ell\) over \(F\), necessarily at infinity. The projective complete intersection is connected, so \(Y\) meets this line. Pull the system of hyperplanes through \(\ell\) back to \(C\). Its fixed part \(D\) over \(F\) has positive degree less than seven, since the system has independent sections by nondegeneracy. As \(\gcd(7,\deg D)=1\), an integral linear combination of \(H,D\) gives a degree-one divisor over \(F\). Riemann–Roch makes it effective up to linear equivalence. We again have a degree-two pencil.

These are all the remaining degrees. This proves the three unconditional instances of Theorem B. In particular it is not necessary to assume the affine equations homogenize to a smooth complete intersection.

## 4. A direct quadratic system for the target

The forward direction of Theorem B follows from real closed field transfer applied to small rational boxes containing smooth points. For the converse we give the system explicitly. It is a projective version of the sign selection and ordered-root idea from the earlier work.

Fix \(y\in\mathbb R\cap\overline{\mathbb Q}\) of degree \(d\ge5\). Choose \(\delta\in\mathbb Q(y)\) positive at the chosen embedding and negative at all other real embeddings. Impose valuation one at a finite place as well, by weak approximation. Then \(E=\mathbb Q(y)(\sqrt\delta)\) has degree \(n=2d\), with two real embeddings, both sending \(y\) to the chosen value.

Write \(p_j(z)=\operatorname{Tr}_{E/\mathbb Q}(z^j)\). Take the projective curve
\[
             p_1(z)=p_2(z)=\cdots=p_{n-2}(z)=0
             \quad\text{in }\mathbb P(E).
\]
Over the algebraic closure the embedding coordinates of \(z\) are a list of \(n\) numbers. By Newton's identities the list, including multiplicities, is precisely the root list of some \(X^n+aX+b\). Such a nonzero list has at least \(n-1\) distinct entries. Indeed a common root of the polynomial and its derivative must also satisfy \((n-1)aX+nb=0\), and when \(ab\ne0\) it cannot be triply repeated. The binomial cases follow directly.

Consequently the Jacobian of the power sums, a scaled Vandermonde matrix, has rank \(n-2\) everywhere on the projective zero locus. It is nonempty by taking the roots of \(X^n-X\). It is a smooth complete intersection curve, hence connected over the algebraic closure by projective connectedness and therefore geometrically integral. It has a real point with distinct coordinates. Assign the two real roots to the two real embeddings and the other roots in conjugate pairs.

Take the affine chart \(\operatorname{Tr}(\sqrt\delta\,z)=1\). At least one of the two assignments obtained by swapping the real roots has nonzero trace against \(\sqrt\delta\), so rescaling gives a real point in this chart. Put \(h=(n-2)/2\). In the trace-zero subspace introduce \(z_1=z,z_2,\ldots,z_h\), with the chart condition already imposed on \(z_1\). Use the following equations, using all \(n\) coordinates for each equality in \(E\).
\[
 \begin{aligned}
 z_j &= z_1 z_{j-1} &&(2\le j\le h),\\
 \operatorname{Tr}(z_h z_j)&=0 &&(1\le j\le h).
 \end{aligned}
\]
By substitution this system is isomorphic to the chart, also scheme-theoretically. The trace-zero coordinates enforce the first \(h\) power sums and the second row enforces the rest. There are \(h(n-1)-1\) variables and \(n(h-1)+h\) quadratic equations, one fewer. Each equation from the first multiplication omits the later variables, giving the required singular homogenized member.

**One point anywhere on the projective curve suffices.** Take a nonzero representative \(z\) over \(M\) and write \(P(X)=X^n+aX+b\) for its characteristic polynomial. It has at least two real entries counted with multiplicity, from the two real embeddings of \(E\). It has at most two since its derivative has a single real zero and a nonzero repeated root can only be double. The case \(a=0\) follows directly. Thus the real entries come exactly from those two embeddings, including when they coincide.

Choose any real root \(\rho\) of \(P\) in \(M\) by the allowed operation. Let \(m\) be its multiplicity and put \(H(X)=P(X)/(X-\rho)^m\). Write \(Y\) for the element \(y\) of \(E\) inside \(E\otimes M\). There is an explicit recovery formula
\[
 \boxed{\displaystyle
 y=\frac{\operatorname{Tr}_{E\otimes M/M}(Y H(z))}
              {m H(\rho)} .}
\]
Indeed \(H\) kills every other entry, and all \(m\) embeddings selected by \(\rho\) send \(Y\) to the prescribed \(y\). This works without discarding the discriminant locus. It proves Theorem B, even if one replaces density in the conjecture for all \(k\) by mere existence whenever there is a smooth real point. Degrees below five are already covered.

If one insists on the graph condition \(v=q(x,y)\) in the formulation, simply add \(v=x^2\) for a free coordinate \(x\), which does not change the affine curve. For this more restrictive version, \(P_3\) follows from the same argument in Section 3.

### An exact test for the quintic from the previous thread

Take
\[
 f(Y)=Y^5-215Y^4-6880Y^3+52890Y^2+105780Y-52890
\]
and \(y\) its largest root. It is Eisenstein at 5. Sign changes in \((-40,-30),(-3,-2),(0,1),(5,10),(215,260)\) account for all five roots. Take \(\delta=y-100\). The signs already imply that it is a nonsquare. Use the rational algebra
\[
 E=\mathbb Q[Y,S]/(f(Y),S^2-Y+100).
\]
A rational basis consists of \(Y^a S^b\), \(0\le a<5,\ 0\le b<2\). Use ordinary multiplication modulo the displayed relations and the trace of multiplication. The chart above becomes **34 quadrics in 35 variables**. Equivalently take four trace-zero elements \(z,w,v,r\) with \(\operatorname{Tr}(Sz)=1\) and impose
\[
 w=z^2,\quad v=zw,\quad r=zv,\qquad
 \operatorname{Tr}(rz)=\operatorname{Tr}(rw)=
 \operatorname{Tr}(rv)=\operatorname{Tr}(r^2)=0 .
\]

**For this system even one \(M\)-point is equivalent to all five roots lying in \(M\).** No density assumption or exclusion of the discriminant is needed.

The recovery formula gives the largest root. The remaining factor has degree four and all its roots are real, so the other four roots also lie in \(M\).

Conversely if all five roots lie in \(M\), the algebra over \(M\) is \(M^2\times M(i)^4\). The assignment of the roots of \(X^{10}-X\) used above works over these fields because the ninth roots of unity lie in \(L(i)\). This gives the required \(M\)-point. The [accompanying script](trace_quadrics.py) constructs the [34 equations](quadrics.json) exactly and checks this construction over the reals numerically. It does not find an \(M\)-point.

Run `python trace_quadrics.py --json quadrics.json --check` with mpmath installed. Generation without the check needs only Python 3.10 or later. The sparse data use triples \([i,j,c]\) for \(cX_i X_j\), with \(X_0=1\). Use an arbitrary-precision integer parser. The check takes the five real roots as input via bisection, constructs the ten embedding values and interpolates the four vectors. At 140 digits the largest scaled residual was below \(10^{-140}\). This is a consistency check on the equations. It presupposes numerical access to the very roots being sought.

## 5. Solved families of unbounded complexity

Here the higher trinomial operations themselves enter. Start with a smooth affine curve \(U/F\) having the density property, for example a nonexceptional curve from Section 2 on an affine open. Adjoin successively coordinates satisfying
\[
             x_j^{n_j}+a_j x_j+b_j=0,
\]
where the coefficients are regular functions of the earlier coordinates. Assume the resulting curve is geometrically integral and the equations are generically separable. On any smooth real arc avoid ramification and lift nearby \(F\)-points of the base along the chosen real branches. At every step the lifted value belongs to \(F\). This proves density on the new curve. Graph equations as in Section 4 put it in the quadratic format.

For an explicit family with a quantitative check, take integers \(n\ge5,\ r\ge2\), and
\[
      x_j^n-x_j=t+4j \qquad (1\le j\le r).
\]
The smooth projective model has geometric gonality at least \(n^{r-1}/2\), yet the real points constructed over \(M\) are dense. To verify the lower bound, the finite branch sets of the \(r\) maps are disjoint, since the critical values of \(X^n-X\) have modulus less than one. Loops around each set generate \(S_n\) on its own factor and act trivially on all other factors. Thus the product has full geometric monodromy \(G=S_n^r\) and is geometrically integral. The ordered Galois cover has degree \(|G|\) over the line and degree \(((n-1)!)^r\) over our curve. The affine product is smooth by disjointness of the finite branch sets, and large positive \(t\) gives real points.

Pull a nonconstant function of degree \(e\) on our curve up to the ordered cover. If invariant under \(G\), it has \(e\ge n^r\). Otherwise some transposition in a single factor moves it. That transposition fixes
\[
 (n-1)\frac{2(n-2)!(n!)^{r-1}}{2}=(n-1)!(n!)^{r-1}
\]
points above the \(n-1\) simple finite branch values of its factor, by counting cosets of inertia with that stabilizer. At these points the function coincides with its translate. Pulling back the diagonal of \(\mathbb P^1\times\mathbb P^1\) bounds the count by \(2e((n-1)!)^r\), as claimed.

Thus unbounded gonality by itself is compatible with the desired real-point construction. This family uses independent real choices of a single root in each fiber.

## 6. What is missing

The curve of Section 4 instead requires an **entire ordering** of roots, with its coordinates transformed by the embeddings of the prescribed field \(E\). Choosing one real branch in each of several independent equations does not supply this ordering. The graph variables in Section 4 only translate the problem into quadrics. They do not reduce the number of equations to three.

For the genus-five exception there is a concrete smaller question. Given a totally real quintic \(K/F\) with \(F=M\), write \(K=F(\theta)\). In an interval where \(u(s-\theta)\) has the same nonzero sign in every embedding, can one find \(s\in F\) for which
\[
                 u(s-\theta)\in F^\times K^{\times 2} \, ?
\]
This is the square-class condition obtained by taking the coefficient of \(\theta\) nonzero in Section 2. Even an affirmative answer for every interval would require further work for density in each prescribed branch of the square roots. A negative instance, with a nonempty real interval, would prove \(M\) is not real closed. That implication is conditional on exhibiting such a field and instance. No such example is established here.

The genus-five result and the first three quadratic cases provide actual points. They do not establish access to a totally real rational \(S_5\)-quintic or settle the unrestricted tower.

