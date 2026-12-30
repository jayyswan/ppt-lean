# One independent auxiliary field, then one trinomial

This note addresses the [original real-root closure question](https://mathoverflow.net/questions/518307). Write \(M\) for the field in the question. In the second application only, \(P\) includes the PowerPoint operations. These reductions are unconditional mathematical arguments for review. **The auxiliary root is still needed.** I do not know how to obtain it in general.

## 1. A sufficient family for the original problem

For \(m\ge5\) set
\[
                 D_m=\frac{2(2m-2)!}{2^m}.
\]

**Theorem.** Let \(\alpha\) be real algebraic of degree \(d\). Take \(m\ge d\) such that the number of real conjugates of \(\alpha\), plus \(m-d\), is at least three. Assume \(m\ge5\). For every finite Galois extension \(B/\mathbb Q\) there exists a rational irreducible polynomial \(H\) of degree \(D_m\) with the following properties.

* It has precisely two real roots. Its Galois group is \(S_{D_m}\), and its splitting field is linearly disjoint from \(B\).
* For **either** real root \(t\), the trinomial
  \[
                        Z^{2m}-tZ+t
  \]
  is separable with exactly two real roots. For **either** of those roots \(\rho\) we have \(\alpha\in\mathbb Q(\rho)\). There is a single rational recovery formula valid for all four choices.

One may include the normal closure of the target in \(B\) and then include arbitrarily many previous auxiliary splitting fields. The first step really can be independent of the target. For \(m=d\) and a totally real target the two examples of degrees are \(D_5=2520\) and \(D_9=81729648000\).

**Consequence.** Let \(F\subset\mathbb R_{\rm alg}\) be a field containing \(\mathbb Q\) and closed under the real trinomial operations. Then \(F=\mathbb R_{\rm alg}\) if and only if the following holds for an unbounded set of \(m\). For each such \(m\) one may exclude a finite Galois extension \(B_m\). Every rational polynomial of degree \(D_m\) with full symmetric group, exactly two real roots and splitting field linearly disjoint from \(B_m\) has **at least one** root in \(F\).

Indeed use the theorem with \(m\ge d+2\) in that set. This applies to \(M\), the octic version and the algebraic part of the full toolkit. One may also test just an arbitrary nonempty real open patch of monic polynomials of this signature for each \(m\). To see this last point, replace the generator of the auxiliary number field by an element approximating the roots in that patch in the real and complex embeddings. A rational basis is dense after real scalar extension, and distinct images ensure generation. Inverting the generator change gives one of the two original values of \(t\).

The value of the reduction is that it works even though high symmetric groups acting in their natural degree cannot contain the target field in a proper subfield of their root field. It is the **last** trinomial that introduces the target. The reduction supplies no reason to think that an arbitrary polynomial of this signature and group is directly solvable.

## 2. Proof via a quadratic linear system on the pair curve

Put \(n=2m,\ A=\mathbb Q[\alpha]\times\mathbb Q^{m-d}\), omitting the extra factors if \(m=d\). Use the identity embedding of \(\mathbb Q[\alpha]\) as the distinguished real label. Over an algebraic closure label \(m\) pairs of variables \(x_{i+},x_{i-}\) by the embeddings of \(A\). Consider the ordered curve \(X_n\) in \(\mathbb P^{n-1}\) given by the first \(n-2\) elementary symmetric functions being zero. Its coordinates form the ordered roots of \(Z^n+aZ+b\), up to common scaling.

For clarity, this is a smooth, geometrically integral complete intersection of degree \((n-2)!\). The possible root lists have at most one double entry and no higher multiplicity, by the trinomial and its derivative. The zero polynomial list is excluded by projectivization. The first \(n-2\) power sums cut out the same scheme in characteristic zero, and their Jacobian has full rank by Vandermonde. The curve is nonempty and connected by projective complete intersection connectedness, hence integral by smoothness.

Divide by the group of the \(2^m\) independent pair swaps and use the twist given by the permutation action on labels of \(A\). This is the labelled-pair construction in [the earlier note](decisive-curves.md). Here is the important choice of projective coordinates on its image. Use
\[
 a_i=(x_{i+}+x_{i-})/2,\qquad d_i=((x_{i+}-x_{i-})/2)^2,\qquad
                  [\, (a_i a_j)_{i\le j}:(d_i)_i\,].
\]
These coordinates have no common zero on \(X_n\). They define a rational model over \(\mathbb Q\) by writing \(a\otimes a\) and \(d\) in rational bases of \(\operatorname{Sym}^2 A\) and \(A\). Equivalently the coordinates descend by permuting the labels. Work in the linear span of the image. Where some \(a_k\ne0\) we can set \(a_k=1\) and recover every \(a_i/a_k\) and \(d_i/a_k^2\). Thus the generic fiber on the ordered curve has exactly \(2^m\) points. The image curve \(C\) is geometrically integral and has degree \(2\deg(X_n)/2^m=D_m\). The open set with a nonzero center vector and distinct roots is smooth, since these are coordinates for the quotient by the free pair swaps.

### The real section

There is no real point of \(C\) with all \(a_i=0\). Otherwise the \(d_i\), after common scaling, are a list of distinct roots of \(Y^m+b\) with at least three real entries, which is impossible. Here \(b\ne0\), since all centers zero make the original trinomial even and the all-zero list is excluded.

Choose a positive definite real quadratic form on the real vector space \(A\otimes\mathbb R\). Its value \(q(a)\) is linear in the product coordinates. It is nonzero on the whole real curve. Indeed a real projective rank-one product tensor with nonzero center vector can be scaled to \(a\otimes a\) with \(a\) real in the twisted real vector space, and then the corresponding \(d\) is real too. In particular \(q(a)=1\) gives a compact real affine model. The coordinate \(d_*\) of the distinguished label on that model has a positive value somewhere. Take a simple real trinomial with two real roots, group those together at this label, use conjugate pairs at all other real labels, and for each pair of complex labels use two conjugate blocks. This grouping exists by the parity of the remaining number of slots.

On \(d_*>0\) both real roots are in the designated pair. The derivative of an even-degree trinomial has just one real zero, so it has no other real roots there. A multiple root would be the unique common root of the polynomial and its derivative, hence real, which is impossible with two distinct real roots. Thus this region is smooth.

There is an open set of real hyperplanes cutting \(C\) at exactly two real points, both in this region. Here are details that matter for the sign. Start with the height \(d_*\), and perturb the affine linear functional very slightly. By compactness all maxima remain in a compact subset of the positive region. We can choose the height to have a unique nondegenerate maximum. Indeed for a smooth embedded arc with position \(v(s)\), the critical-point equation for a height \(\ell\) is \(\ell v'(s)=0\). Its incidence is smooth since \(v'(s)\ne0\), and Sard's theorem for projection to the heights gives nondegenerate critical points generically. Near the top there are then only finitely many critical points. A tie between two critical values can be broken by varying the height, since the derivative of the difference is evaluation on the difference of two distinct positions. Now cut at a level just below the unique maximum. There are precisely two transverse real intersections, and the assertion persists under small perturbations.

### Monodromy and specialization

For a general hyperplane the \(D_m\) geometric intersection points have full symmetric monodromy by the characteristic-zero sectional monodromy theorem, as stated in [Kadets, *Sectional monodromy groups of projective curves*](https://arxiv.org/abs/1809.07293). The theorem is used on the integral image in its linear span. The geometric group is already the largest possible, so the arithmetic group is the same and the generic splitting field is regular over \(\mathbb Q\).

On the open chart \(ab\ne0\) of trinomial coefficients there is a nonconstant rational function
\[
                          t=a^n/b^{n-1}.
\]
To avoid confusion, \(a\) here is the linear coefficient of the trinomial, not the vector of pair centers. The function is invariant under root scaling and finite-to-one generically, since it determines the original trinomial up to scaling and there are only finitely many groupings. The general hyperplane avoids the exceptional points and separates the values of \(t\). Indeed distinct points of the same \(t\)-fiber vary in dimension one and containing both imposes two linear conditions on a hyperplane. Consequently one may take \(H\) to be the polynomial of these \(t\)-values, with the same monodromy.

Use Hilbert irreducibility with real approximation in the hyperplane parameter space, as in [Serre, *Topics in Galois Theory*, Chapter 3, especially §3.5](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=41). Apply it to the compositum with the constant extension \(B\). Regularity gives the direct product generically and full-group specialization preserves it. A rational hyperplane in the open region above can therefore be chosen with splitting group \(S_{D_m}\) disjoint from \(B\). Exactly the two real intersection points give real \(t\)-values, because the values are separated. Rationality of the hyperplane is compatible with the earlier use of real coefficients to find an open set.

### The last operation

The selected point and its \(t\)-value generate the same number field. Normalize the root parameter by multiplying the roots by \(-a/b\). The polynomial becomes \(G(Z)=Z^n-tZ+t\). Its normalized pair data, hence the quadratic factors \(g_i\), are rational over \(\mathbb Q(t)\) in the algebra \(A\otimes\mathbb Q(t)\). This follows directly from the scaling-invariant formulas for the normalized centers and squared differences, or from the affine chart using any nonzero rational linear coordinate of the center vector. The real sign is unchanged.

For an explicit recovery let \(U=(A\otimes\mathbb Q(t))[Z]/(g)\) with \(g\) the elementwise monic quadratic and \(u\) the residue class of \(Z\). Write \(\alpha_A=(\alpha,0,\ldots,0)\) in \(A\). For a real root \(\rho\) form \(Q(Z)=G(Z)/(Z-\rho)\). Then
\[
 \alpha=\operatorname{Tr}_{U\otimes_{\mathbb Q(t)}\mathbb Q(\rho)/\mathbb Q(\rho)}
                \left(\alpha_A\, Q(u)/G'(\rho)\right).
\]
Over the algebraic closure the factor after \(\alpha_A\) is 1 at the slot \(\rho\) and zero elsewhere. The label there is the chosen embedding. All matrix entries for the trace come from rational arithmetic and the two known values, and \(t=\rho^n/(\rho-1)\). Thus the formula uses only \(\rho\) and rational coefficients. The same rational functions on the finite section serve at both real points.

## 3. For a totally real nonic the full toolkit reduces the auxiliary degree to 20

**Theorem.** Let \(K=\mathbb Q[\alpha]\) be any totally real nonic and \(B/\mathbb Q\) any finite Galois extension. There exists an irreducible rational polynomial \(R\) of degree 20 with exactly two real roots and splitting group \(S_{20}\), linearly disjoint in splitting field from \(B\), such that **either** real root is sufficient to construct every conjugate of \(\alpha\) with field operations, cubic equations and a cubic Bézier crossed with a cubic graph for each requested root.

Here we use the \(D_K\) criterion in the repository's imported *RealAlgebraicsProject* notes. The new part is the independent auxiliary-field construction with a specified signature, including exact examples and an explicit calculation for the test field.

Choose three trace-zero elements \(a,b,c\in K\) and put \(z=a+xb+yc\). For \(p_j=\operatorname{Tr}(z^j)\), form
\[
 Q=6p_4-p_2^2,\qquad G=18p_5-5p_2p_3,\qquad R(x)=\operatorname{Res}_y(G,Q).
\]
The scalar normalization of \(R\) is immaterial. A simple root of the resultant, for a generic choice, gives \(y\) rationally from the linear subresultant. Concretely if that subresultant is \(L(x)y+J(x)\), use \(y=-J(x)/L(x)\). The conditions that the degree is 20, the polynomial is squarefree, and \(L\) is a unit modulo \(R\) are open. The leading coefficients in \(y\) are nonzero constants in the examples below. These properties ensure there are no intersections at infinity in the elimination.

At a solution, write the characteristic polynomial of \(z\) as \(T^9+AT^7+IT^6+BT^5+JT^4+\cdots\), reusing \(J\) only for this coefficient. Newton's identities give
\[
 B-A^2/3=-Q/24,\qquad J-2AI/3=-G/90.
\]
Consequently it is \(U(T)^3+V(T)\), with \(U=T^3+AT/3+I/3\) and \(\deg V\le3\). Cross the cubic Bézier \((U(T),-V(T))\) with \(Y=X^3\), choosing a short rational parameter interval isolating the intended root. Recover \(T\) by a cubic and undo the generator change. These are legitimate operations with coefficients in the field generated by the real auxiliary root. If \(K\) has no proper nontrivial subfield, disjointness from the normal closure of \(K\) ensures that a nonzero trace-zero element in the extended algebra still generates it. More generally one can require that the nine values of \(z\) be distinct at every intersection, as justified below. A nonic with a cubic subfield is already covered by two cubics.

### Verifying the generic group and the real signature

Over the algebraic closure the parameter space is just the space of nine linear forms with row sum zero in each of three columns. The corresponding split rational example has rows
\[
 \begin{pmatrix}
1&-4&3\\4&-3&4\\-2&0&-1\\-1&-3&0\\3&2&-4\\-4&0&1\\
3&-4&-4\\2&-1&-4\\-6&13&5
\end{pmatrix}.
\]
The checker finds degree 20 and two real roots. Modulo \(59,13,139\) the squarefree factor types are \(20\), \(1+19\), and \(1+2+3+3+11\). These imply transitivity, double transitivity and a transposition respectively. Thus the split generic arithmetic group is \(S_{20}\) by specialization. The second split example in the checker has eight real roots. The discriminant therefore has both signs on real open sets, so it is not a constant times a rational-function square. In particular it cannot be a square after algebraic closure of the constants. For instance factor in the rational polynomial ring, where having all exponents even over the algebraic closure would force even exponents over the rationals as well. The geometric group is a normal subgroup of \(S_{20}\) containing an odd permutation, so it is \(S_{20}\).

For completeness, the first split example already forces distinct values \(z_i\) at all intersections. If two coincided at one, that fixed rational linear relation would hold on the entire transitive 20-point section. On a line a quartic and quintic cannot have twenty distinct common points unless the line is a common component. This is excluded by the finite resultant and constant nonzero leading coefficients. No two rows agree identically. The condition persists on a Zariski open set.

For the prescribed field \(K\) the geometric parameter space is identified with the split one by a linear change of coordinates, so its geometric group is still \(S_{20}\). All embeddings are real, so the two-real-root open set persists as well. Apply the same Hilbert specialization argument as before with the compositum of \(B\) and the normal closure of \(K\). This proves the theorem.

### Actual auxiliary equation for the repository test

The nonic called \(q_3\) in the repository is
\[
 T^9-4T^8-148T^7+461T^6+6268T^5-13296T^4-81715T^3+
 88440T^2+151202T+1.
\]
The [standalone exact script](check_auxiliary20.py) specifies three integer vectors in its power basis and replaces each resulting element \(v\) by \(9v-\operatorname{Tr}(v)\). The vectors were found by approximating the first split matrix in the nine embeddings. It computes the resultant using exact multiplication matrices, verifies the linear subresultant and proves the two real roots lie in \((1/2,1)\) and \((3,4)\). The squarefree types modulo 19, 7 and 17 are \(20\), \(1+19\) and \(2+7+11\). The splitting group is \(S_{20}\). Its only quadratic subfield is imaginary because there are nine complex pairs. The target splitting field is totally real, so their intersection is trivial by the normal subgroups of \(S_{20}\). This also proves disjointness for this specific specialization independently of Hilbert irreducibility.

The [degree-20 polynomial](q3-auxiliary20.txt) is given by 21 integer coefficients in descending order. Run `python check_auxiliary20.py --emit` with SymPy to regenerate it after the verification messages. This is an explicit reduction of \(q_3\), **not a construction of either auxiliary root**.

## 4. Scope

The two independent-field results are sufficient conditions. For a negative answer they would propagate any missing target to infinitely many independent missing symmetric fields. For a positive answer one needs access to at least one of the auxiliary specializations for each target. Generic monodromy, real openness, and disjointness alone do not provide this. The proof in Section 2 uses only field operations and a real trinomial after the auxiliary step. Section 3 uses the larger toolkit.

## 5. A proper field over which one trinomial layer gives everything

The independent choices above can be made **simultaneously**. There is a single field \(F\subset\mathbb R_{\rm alg}\) such that
\[
 \begin{aligned}
 F\cap\mathbb Q^{\rm tr}&=\mathbb Q,\\
 (L F)_{\le k}\cap\mathbb Q^{\rm tr}&=L_{\le k}\cap\mathbb Q^{\rm tr}
                       \quad\text{for every fixed } k\ge 2,\\
 \mathbb R_{\rm alg}
  &=\bigcup_{\substack{m\ge5,\ t\in F\\ \rho\in\mathbb R,\ \rho^{2m}-t\rho+t=0}}
       \mathbb Q(\rho).
 \end{aligned}
\]
Here \(\mathbb Q^{\rm tr}\) is the field of totally real numbers, \(L=\mathbb Q^{\rm solv}\cap\mathbb R\), and the subscript \(\le k\) permits arbitrarily many successive real root steps in degrees at most \(k\). The very same \(F\) works for all \(k\). The last union can even be restricted to the specific two auxiliary roots for each target and the corresponding two real trinomial roots.

In particular adding all these auxiliary roots to the solvable starting field does **nothing to the totally real part** even after closing under real octics. But over this enlarged field every real algebraic number can be obtained using just one additional trinomial and field arithmetic. The trinomial exponents are unbounded.

**Construction.** Enumerate the real algebraic targets with each occurring infinitely often. At each step use Section 1 with \(B\) containing the preceding auxiliary splitting fields and the normal closure of the current target. Write \(E_j\) for the new auxiliary splitting field and \(n_j\) for its degree of permutation action, so \(\operatorname{Gal}(E_j/\mathbb Q)=S_{n_j}\). Let \(F\) be generated by both real roots at every step. The union assertion follows from the recovery formula. Finite composita of the \(E_j\) have direct product Galois groups.

**Totally real part of \(F\).** In a finite product of the symmetric groups, complex conjugation \(\sigma\) acts nontrivially in every factor. The normal subgroup generated by \(\sigma\) contains every \(A_{n_j}\). Indeed commutation with an element supported just on that factor produces a nontrivial even element there, since the center is trivial. Its normal closure contains the alternating group by simplicity. An element with all conjugates real is fixed by this entire normal subgroup. An element in the compositum of the fields generated by the two real roots is also fixed by \(\prod_j S_{n_j-2}\), the pointwise stabilizers of the two marked letters. These stabilizers surject onto all the sign factors independently. The two subgroups together generate the product, so an element satisfying both conditions is rational.

**After bounded real steps.** Say a finite group has a chain of bound \(k\) if it admits a subgroup chain down to 1 with each index at most \(k\), without requiring normality. This property passes to subgroups by intersecting a chain, to quotients by taking images and to extensions by lifting and concatenating. It holds for \(S_k\) by stabilizing letters successively.

Take a totally real \(\gamma\in (LF)_{\le k}\). Its finite construction uses only finitely many auxiliary fields and finitely many members of \(L\). Enlarge the base to the normal compositum \(N\) of those \(E_j\) and a finite solvable Galois field \(S\) containing the members of \(L\) used. Let \(T/\mathbb Q\) be a finite Galois field containing \(N\) and the tower, constructed by adjoining at each stage all roots of all conjugates of the next step polynomial. Then \(\operatorname{Gal}(T/N)\) has a chain of bound \(k\), since each layer embeds in a product of subgroups of \(S_k\).

Let \(D\subset T\) be the normal closure of \(\gamma\) over \(\mathbb Q\). It is totally real. Write \(J\) for the image of \(\operatorname{Gal}(T/N)\) in \(\operatorname{Gal}(D/\mathbb Q)\). Then \(J\) has a chain of bound \(k\), and \(D^J=D\cap N\) is solvable over \(\mathbb Q\). To verify the latter claim, in \(\operatorname{Gal}(N/\mathbb Q)\) project onto \(\prod_j S_{n_j}\). The kernel is solvable, being a subgroup of \(\operatorname{Gal}(S/\mathbb Q)\). The normal closure of complex conjugation projects onto a subgroup containing every alternating factor by the commutator argument. Consequently the quotient by that normal closure is solvable, and it acts on the totally real Galois field \(D\cap N\).

Thus \(D^J\subset L\). The chain in \(J\) gives a tower of fields from \(D^J\) to \(D\) of degrees at most \(k\). All intermediate fields are real, so the real root steps suffice. This proves the nontrivial inclusion. The other inclusion follows from \(L\subset LF\).

**Properness at the degrees in the question.** For \(k=4\) the bounded steps preserve solvability. For \(k=8\) a totally real \(S_9\) root such as the displayed \(q_3\) cannot belong to \(L_{\le8}\). A solvable quotient of \(S_9\) has kernel containing \(A_9\), which has no proper subgroup of index at most eight. Indeed a proper subgroup of such index would give a faithful action of the simple group \(A_9\) on at most eight letters, impossible by order. The chain argument therefore excludes the root even from \((LF)_{\le8}\).

**What this does and does not transfer.** For the particular \(F\) just built, \(M=\mathbb R_{\rm alg}\) is equivalent to \(F\subset M\), and the same equivalence holds with real octics. This does not establish either containment. For every fixed target there are infinitely many linearly disjoint extensions over which a single trinomial introduces it, even though the auxiliary fields taken together contribute no totally real irrational.


