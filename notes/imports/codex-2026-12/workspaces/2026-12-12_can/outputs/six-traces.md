# Six vanishing traces by varying the quadratic extension

A positive step for the real-octic variant of [MathOverflow 518307](https://mathoverflow.net/questions/518307). This result uses the auxiliary quadratic extension from the sign-selection argument, but chooses it **during** the calculation. It does not require that a predetermined extension have the asserted generator.

## Statement

Let \(F\subset\mathbb R\) contain every real root of each polynomial of degree at most eight over \(F\). Let \(K=F(y)\subset\mathbb R\) be a degree-\(d\) field, \(d\ge9\), with its given real embedding distinguished. Other embeddings may be real or nonreal.

**Theorem.** There exist \(A,W\in K\) such that \(W\) is positive in the distinguished embedding and negative in every other real embedding. In
\[
                  E=K[S]/(S^2-W),\qquad z=A+S ,
\]
the element \(z\) generates the étale \(F\)-algebra \(E\) and satisfies
\[
                \operatorname{Tr}_{E/F}(z^j)=0\quad(1\le j\le6).
\]
If \(K\) has at least two real embeddings, \(E\) is a field. The polynomial
\[
                 P(X)=N_{K/F}\big((X-A)^2-W\big)
\]
has degree \(2d\), precisely two real roots, no repeated roots, and
\[
                  P(X)=X^{2d}+\sum_{i=0}^{2d-7}a_iX^i.
\]
There is \(B\in F[X]\) such that \(B(\rho)=y\) for **either** real root \(\rho\) of \(P\).

For a totally real nonic, this gives the concrete degree-eighteen form \(X^{18}+a_{11}X^{11}+\cdots+a_1X+a_0\). The previous [four-trace construction](real-octics.md) for a fixed algebra gave a tail starting at degree thirteen. This theorem does not claim a five- or six-trace transformation inside the original nonic field.

## 1. The equations have lower degree in the new variable

For \(A,W\in K\) set
\[
 H_j(A,W)=\operatorname{Tr}_{K/F}
       \left(\sum_{k=0}^{\lfloor j/2\rfloor}
               \binom{j}{2k} A^{j-2k} W^k\right).
\]
This is half the \(j\)-th power sum of the \(2d\) values \(A_i\pm\sqrt{W_i}\) in embedding coordinates. Fix a trace-zero \(A\). The remaining equations through \(H_6\) are
\[
\begin{array}{rl}
0=&\operatorname{Tr}(A^2+W),\\
0=&\operatorname{Tr}(A^3+3AW),\\
0=&\operatorname{Tr}(A^4+6A^2W+W^2),\\
0=&\operatorname{Tr}(A^5+10A^3W+5AW^2),\\
0=&\operatorname{Tr}(A^6+15A^4W+15A^2W^2+W^3).
\end{array} \tag{1}
\]
Thus in \(W\) we have two affine linear equations, two quadrics and a cubic. A direct Bézout count after slicing would give twelve. Section 4 replaces that step by a real quintic followed by a real equation of degree at most six.

Here and below "real data" for the algebra means data in \(K\otimes_F\mathbb R\), with conjugate coordinates in the nonreal embeddings. Approximation by elements of \(K\) uses an \(F\)-basis and density of \(F\) in \(\mathbb R\).

## 2. A transverse real solution with the right signs

Start with the roots of \(X^{2d}-1\). A pair \(u,v\) gives coordinates
\[
                     A_i=(u+v)/2,\qquad W_i=(u-v)^2/4 .
\]
Assign \(1,-1\) to the distinguished embedding. Assign conjugate pairs to all other real embeddings. For each pair of nonreal embeddings use two pairs of conjugate roots, giving two upper-half-plane roots to one embedding and their conjugates to the other. This has the required signs, uses every root once and solves all the power-sum equations through \(2d-1\).

We choose the assignment so the five gradients of (1) **in the \(W\) variables alone** are independent. Indeed the derivative contribution from one pair to \(H_j\) is
\[
       \frac j2\frac{u^{j-1}-v^{j-1}}{u-v}
         =\frac j2 h_{j-2}(u,v),\qquad
         h_k(u,v)=\sum_{l=0}^k u^{k-l}v^l .
\]
After removing nonzero row factors we need rank five for the columns \((h_0,\ldots,h_4)\). The calculation can be made after complexification, where all the embedding coordinates are independent.

Write \(r+2s=d\) for the signature of \(K\).

* For \(r\ge6\), use any five nondistinguished real embeddings. Here \(u=e^{i\theta},v=e^{-i\theta}\) and \(h_k=U_k(\cos\theta)\), with \(U_k\) the Chebyshev polynomial of the second kind of degree \(k\). The five distinct cosines give an invertible evaluation matrix.
* For \(s\ge3\), assign adjacent pairs of upper-half-plane roots to three complex embeddings, using the indices \((1,2),(3,4),(5,6)\) in \(e^{ij\pi/d}\). Include the three conjugate pairs of entries. Each column has the form \((c_k e^{ik\phi})_{k=0}^4\) with \(\phi\) the midpoint angle and \(c_k=\sin((k+1)\pi/(2d))/\sin(\pi/(2d))\ne0\). The six midpoint angles are distinct modulo \(2\pi\). Any five columns give a rescaled Vandermonde matrix.
* The remaining possibility is \(d=9,r=5,s=2\). The eight available upper-half-plane roots give eight possible conjugate-pair columns spanning a five-space by the first calculation. The distinguished column is nonzero. Choose four of the eight to extend it to a basis, and use the remaining four upper-half-plane roots for the two complex embeddings and their conjugates in the lower half-plane.

This proves rank five in all cases. By the real implicit function theorem nearby trace-zero choices of \(A\) still admit a nearby solution of (1) with these ranks, the same signs and distinct root values. These choices range over a real open set. We do not need the particular root-of-unity values to belong to \(K\).

## 3. Arranging a regular pencil on a four-dimensional slice

For nonscalar trace-zero \(A\), the first two affine constraints have independent linear parts by nondegeneracy of the trace pairing. Their common solution space has dimension \(d-2\). Inside it choose an affine four-space on which the three remaining equations have a transverse real solution. Initially choose it through the solution from Section 2, including three directions witnessing independence. The existence of a nearby transverse solution is open under perturbations of both \(A\) and the affine slice, with the two linear constraints respected.

We want to impose the additional open condition that the two restricted quadrics, homogenized on this slice in \(\mathbb P^4\), have pencil determinant with five simple roots. It is enough to check this once over the algebraic closure. To justify this, the parameter space of trace-zero nonzero \(A\) is an open part of a vector space. On each chart with a fixed invertible two-column minor of the two linear constraints, solve for those two coordinates. The remaining coordinates freely specify the origin of a slice, and four independent direction vectors in the free variables specify its frame. The charts are products with open subsets of affine space and overlap over a common dense open set. Thus the full parameter space is geometrically integral and \(F\)-parameters are dense in each real chart. A nonempty Zariski open condition is dense in any of the nonempty ordinary real open subsets used above.

Here is a regular-pencil check in split coordinates. Use
\[
              A=(-4,-3,-2,-1,0,1,2,3,4,0,\ldots,0)
\]
and put \(W_i=0\) for \(i\ge7\) with slots numbered from one. Use \(W_3,W_4,W_5,W_6\) as the four variables and eliminate \(W_1,W_2\) by the first two rows of (1). Homogenize with the constant coordinate first and write \(Q,H\) for the symmetric matrices of \(H_4,H_5/5\), respectively. The [exact calculation](check_six_traces.py) gives
\[
 \det(H-\lambda Q)=-36(3485\lambda^5+15900\lambda^4+
 457\lambda^3-60984\lambda^2-49218\lambda+1260).
\]
The polynomial in parentheses reduces modulo seven to
\(-\lambda(\lambda^4-3\lambda^3-2\lambda^2+1)\), of degree five and coprime to its derivative. Extra zero slots do not change the calculation. This proves the open condition is nonempty in every required degree.

It follows that we can choose \(A\in K\) and an affine slice over \(F\), with both the regular pencil and a transverse nearby real solution satisfying the open requirements. The computational example is only a certificate that the pencil condition is nonempty. The solution with the required real signs comes from Section 2.

## 4. Getting an actual field point on the slice

We recall the real pencil argument to make the proof self-contained. Follow a half-circle of matrices in the pencil, starting at a nonsingular matrix and ending at its negative. The number of positive eigenvalues goes from \(j\) to \(5-j\) in steps of one, because all determinant roots are simple. At a crossing between two and three there is a rank-four member with signature \((2,2)\) modulo the kernel. Its parameter is a real root of a degree-five equation over \(F\), so lies in \(F\). It splits over \(F\) by diagonalization and positive square roots.

The corresponding projective cone has a vertex outside the intersection of the two quadrics. Indeed the simple derivative of its determinant is proportional to the value of the other quadratic form at the kernel vector. Projection from the vertex to the split quadric surface is finite on their intersection, since no line through the vertex lies on both quadrics.

Near the transverse real solution the two quadrics and the cubic cut a smooth real arc. At least one ruling of the split surface gives a nonconstant map on this arc to the projective line. Otherwise the projection would contract the arc. Choose a nearby point at which the derivative of that map is nonzero and approximate its parameter over \(F\). Each such fiber lies on a plane of the cone defined over \(F\). The other quadric and the cubic on this plane have an isolated transverse real intersection nearby. Its residue degree is at most six by Bézout, so the real coordinates belong to \(F\). Work sufficiently near the starting solution to remain in the affine chart, with the prescribed signs and distinct root values.

This is the desired \(W\in K\). After choosing slice parameters the only auxiliary root extractions needed are a quintic, square roots and a degree-at-most-six equation. In particular the theorem works already with closure under real roots through degree six.

## 5. Recovery and the scope of the reduction

The nonzero embedding values of \(W\) make \(E\) étale. If there is another real embedding its negative sign makes \(W\) a nonsquare, as claimed. The \(2d\) distinct values of \(z\) mean that \(1,z,\ldots,z^{2d-1}\) form an \(F\)-basis by the Vandermonde determinant. Express \(y=B(z)\) in this basis by linear algebra. Exactly two values are real. A nonreal embedding cannot contribute a real value since its conjugate would repeat that value. Both real embeddings restrict to the specified embedding of \(K\), so either real root recovers the same \(y\). Newton's identities finish the coefficient claim.

The same approximation works near **any** choice of distinct pairs with the specified signs solving the first six traces, provided their \(W\)-Jacobian has rank five. In particular for the totally real nonic the construction gives points over \(F\) arbitrarily close to the data of a fully ordered solution of all sixteen trace conditions. Exact vanishing of traces seven through sixteen remains open. The field need not be closed in the ordinary topology.

For the real-octic problem this reduces every missing real number of degree \(d\) over \(M_8\) to a polynomial of degree \(2d\) with just two real roots and six leading coefficients removed. These polynomials still have many more terms than an allowed trinomial. An argument reaching their real roots using the allowed unbounded trinomials would give a positive answer. No such argument is assumed here.
