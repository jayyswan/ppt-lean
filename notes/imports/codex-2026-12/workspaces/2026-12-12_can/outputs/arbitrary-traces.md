# Any fixed number of vanished coefficients by real trinomial operations

**Correction on relevance.** The construction below works, but the conclusion already holds for all sufficiently large dimensions over the real solvable numbers \(L\). The following change, proposed in the supplied review, removes the need for high-degree trinomials. It changes the numerical bounds. Thus the fixed-\(k\) theorem does not by itself distinguish \(M\) from \(L\).

First approximate the original point by \(P\) solving all equations except the selected one. Stop if it solves that one too. For a new direction \(y\), impose vanishing of all moments in Section 3 with \(j\ge1\) except \((h,d)\). This second child has one fewer equation of maximal degree, including when there are ties. Its reference weights are a subset of (5), and the same submersion in \(y\) allows the one remaining moment to take either sign with a fixed sufficiently small nonzero absolute value, uniformly in nearby \(P\). Then approximate \(y\) by the new recursion preserving the zeros and keeping the absolute value bounded away from zero. Choose its sign opposite to \([c_hP^d]\) when \(d\) is even. The final equation is \([c_hP^d]+t^d[c_hy^d]=0\), with a real radical solution tending to zero as \(P\) approaches the original point. The proof of the dimension rule uses the maximum over this modified finite tree. This argument proves the qualitative assertion over \(L\), without claiming the original finite examples have the same bounds.

This is a positive construction for the [original question](https://mathoverflow.net/questions/518307). It uses the unbounded operation in the middle of the construction, with coefficients obtained in previous steps.

**Theorem.** Let \(F\subset\mathbb R\) be closed under real roots of \(X^j+aX+b\) for all \(j\ge2\). Given any \(k\ge2\), there is an effective bound \(N_0(k)\) with the following property. Put \(n=N+1\), \(N\ge N_0(k)\). Let \(E/F\) be **any** finite étale algebra of dimension \(n\) with the real signature of \(X^n-X\). Assign the roots of \(X^n-X\) to the embedding slots in any conjugation-compatible order. In a real neighborhood of that list on
\[
                 [x]=[x^2]=\cdots=[x^k]=0,\qquad [u]=\operatorname{Tr}_{E/F}(u),
                 \tag{1}
\]
the generators in \(E\) are dense. The neighborhood in slot coordinates is independent of the prescribed algebra. The construction requires only exponents through \(k\), together with field arithmetic. Arbitrary real octics, when available, shorten the recursion.

Thus every sufficiently small open coefficient box near \(X^n-X\) in the space
\[
                    X^n+c_{k+1} X^{n-k-1}+\cdots+c_n \tag{2}
\]
contains an equation over \(F\) with exactly the prescribed root algebra. In particular, we can prescribe the algebra that encodes a given real algebraic target as in Section 5 below. The theorem allows any **fixed** \(k\). Its dimension requirement is the obstacle to setting \(k=n-2\).

## 1. The recursion

Write a system in one variable \(x\) of the algebra \(E\), with scalar equations
\[
                   [c_i x^{d_i}]=0,\qquad d_i\ge1,\quad c_i\in E.
\]
Suppose a real solution is given and we want to approximate it over \(F\). The available real configurations will be proved in Sections 2–4. For a list of linear equations just use linear algebra. Otherwise select one index \(h\) of maximal degree \(d\ge2\). The goal is to solve the selected equation last along \(x+t y\). There are two recursive calls:

1. Find a direction \(y\) satisfying \([c_i y^{d_i}]=0\) for \(i\ne h\).
2. With \(y\) now fixed, find a new starting point \(x\) satisfying
\[
 \begin{aligned}
 [c_i y^j x^{d_i-j}]&=0 &&(i\ne h,\quad 0\le j<d_i),\\
 [c_h y^j x^{d-j}]&=0 &&(2\le j<d).
 \end{aligned} \tag{3}
\]

The first row makes the whole line solve all unselected equations. The second row leaves precisely
\[
          [c_h y^d]\,t^d+d[c_h x^{d-1}y]\,t+[c_hx^d]=0. \tag{4}
\]
We will arrange a nonzero leading coefficient and a simple real root close to zero. Division by the leading coefficient makes (4) a permitted trinomial.

If arbitrary real roots through degree \(b\) are available, omit the second row when \(d\le b\) and use the full degree-\(d\) equation on the line. We may take \(b=3\) for the original field (depress the cubic), or \(b=8\) in the octic variant. One may also take \(b=4\) for the original field by the quartic formula in [Section 6 here](local-traces.md). With \(k=2,3\) use the direct quadratic and cubic formulas only.

Both calls strictly decrease the count vector of equations ordered lexicographically from the largest degree down to degree two. In particular a degree occurring many times causes no circularity. This gives a finite tree by induction on the count vector.

## 2. An explicit dimension rule

At any node put \(B=\sum_i(d_i+1)\), including the linear equations. Let \(B_*\) be its maximum over the tree starting with \(1,2,\ldots,k\), with any rule for selecting among equations of equal maximal degree. A sufficient lower bound for \(N\) is
\[
             N_0(k)=1+k\binom{B_*+1}{2}.
\]
Finiteness of the tree is all that is needed. A smaller bound can be used whenever the individual residue choices below can be made. The bound can be large, even in modest degrees.

Identify the real algebra with its embedding coordinates. The base list \(z\) has one zero and all \(N\)-th roots of unity. Say that a vector has exponent \(a\bmod N\) when on the nonzero slots it takes the values \(\zeta^a\) and on the zero slot it is zero. Exponents multiply by addition in this notation. We also allow the constant vector \(1\), of exponent zero but value one at the zero slot. All these vectors respect conjugation.

At a node the reference point \(x_0\) has exponent \(r\) and vanishes at the zero slot. Each reference coefficient \(c_{i,0}\) is one of the allowed vectors, of exponent \(\gamma_i\). The invariant is that the residues
\[
                     a_i=\gamma_i+d_i r
\]
are nonzero and mutually distinct. Initially \(x_0=z,\ c_{i,0}=1,\ a_i=i\). At every reference point the equations vanish by summing powers of roots of unity. Their gradients in \(x\) are independent since \(c_{i,0}x_0^{d_i-1}\) have distinct exponents \(a_i-r\) on the \(N\) slots. This uses the invertible Fourier matrix on those slots and the nondegenerate trace pairing. It applies over \(\mathbb R\) by complexification.

Choose a residue \(s\) so that the entire list
\[
             a_i+j s\quad(0\le j\le d_i,\ \text{all }i) \tag{5}
\]
has no repetition or zero. Compare the list with itself and with an extra constant zero. Equal slopes never conflict by the invariant. Two different slopes give at most \(k\) forbidden choices modulo \(N\), by the elementary linear congruence bound. The stated dimension rule suffices even when \(N\) is composite.

Use \(y_0\) of exponent \(r+s\). The first recursive call has reference \(y_0\) and residues \(a_i+d_i s\), \(i\ne h\). The second has reference \(x_0\) with coefficients \(c_{i,0}y_0^j\) and residues \(a_i+j s\) for the respective rows of (3). For \(j=0\) the coefficient is unchanged. Thus the invariant propagates to both children. Each child can choose its own next shift independently.

**Checking sizes.** One can compute \(B_*\) along the path always taking the second child. Indeed that child's multiset of degrees contains the first child's. For two nested degree multisets, continuing along second children from the larger one first removes any excess degrees above the smaller maximum, preserving containment. When the maxima agree, removing one copy of the maximum from both and making the replacements in (3) preserves containment again. Thus every path is dominated by stages of the all-second path, including for the weight \(B\).

The [finite checker](check_arbitrary_traces.py) computes these weights and also visits both children at **every** node for two examples with \(k=5\). It chooses the first valid positive shift in (5), breaking ties for selection by largest residue. With \(b=4,N=4095\) it checks 8,663 nodes, including a genuine degree-five trinomial step. With \(b=8,N=511\) it checks 503 nodes. These give sufficient example dimensions 4096 and 512, respectively. They are not minima. The script checks only the combinatorics of the reference choices. The real and field arguments follow below.

## 3. How to obtain a simple trinomial root

At the reference vectors every mixed moment in (5) vanishes, including the two that must be nonzero in (4). This is why a direct substitution of roots of unity would fail. The solution is to perturb the direction before either recursive descent.

Fix the coefficients and the current point temporarily. Consider the map of **one variable \(y\)** into the full list of moments
\[
                   [c_i x^{d_i-j}y^j]\qquad (1\le j\le d_i).
\]
At the reference tuple all these entries are zero. Their gradients in \(y\) are given by the vectors \(j c_{i,0}x_0^{d_i-j}y_0^{j-1}\), whose residues are those in (5) minus \(r+s\). They are linearly independent. Thus by the real implicit function theorem, for every sufficiently nearby coefficient tuple and nearby \(x\), we can choose \(y\) close to \(y_0\) giving any sufficiently small prescribed list. Set every entry to zero except those indexed by \((h,1),(h,d)\), which we set to small nonzero real numbers. This works also for \(d=2\).

Now suppose \(x\) actually solves the parent equations. The moments with \(j=0\) vanish already. The direction just found solves the first child, the current point solves the second, and (4) has a simple root at zero. In the bounded-degree shortcut the same choices give a simple root at zero even though some mixed moments will no longer be held fixed after perturbation.

## 4. Descent and control of neighborhoods

The precise induction claim is local and uniform in coefficients. At every node there are neighborhoods of its reference coefficient tuple and point such that for any \(E\)-valued coefficients in those neighborhoods, any real solution in the point neighborhood can be approximated arbitrarily closely by \(E\)-valued solutions for those **same coefficients**. The neighborhoods can be taken in the fixed real slot model, independently of \(E\). For the linear case the real solution space is the real span of a basis over \(F\), giving the assertion since \(F\) contains the rationals.

Assume both children have such neighborhoods. By continuity, take the perturbation and all parent neighborhoods in Section 3 small enough to land inside both children's neighborhoods. Also require that the second child's differentials in \(x\) remain independent. This holds at reference by (5) and is open. No lower bound on the size of the two nonzero moments is required. Once chosen, their nonvanishing is open too.

For fixed \(E\)-valued parent coefficients and a real parent solution \(x\), choose \(y\) by Section 3. Apply the first child to approximate \(y\) by \(y'\in E\), satisfying its equations exactly. With this change in the coefficients of the second child, its real solution near \(x\) continues by the independent differentials. The second child now has all coefficients in \(E\), so we can approximate that continued point by \(x'\in E\) satisfying (3) exactly. All perturbations after the choice of \(y\) can be made arbitrarily small.

The selected equation on \(x'+t y'\) has a real simple root arbitrarily close to zero by continuity from Section 3. All its coefficients belong to \(F\). Use the permitted root operation to take this root in \(F\). The resulting element belongs to \(E\), solves every parent equation and is arbitrarily close to \(x\). This proves the induction. In particular, reference powers of roots of unity and intermediate real witnesses were used only for existence and transversality. They were never assumed accessible as elements of the prescribed algebra.

At the top, the entries remain distinct, so the resulting element generates \(E\). The Vandermonde Jacobian of the change to monic polynomial coefficients is nonsingular. Newton's identities give precisely (2). This proves the theorem.

## 5. What can be prescribed

For any real algebraic \(y\) of degree \(d\), let \(K=\mathbb Q(y)\). Choose \(\delta\in K\) positive at the selected embedding, negative at the other real embeddings and nonsquare, by weak approximation including a finite place of valuation one. Take any even \(n\ge 2d\) meeting the dimension rule and use
\[
 E=(K(\sqrt\delta)\otimes_{\mathbb Q}F)\times F(i)^{(n-2d)/2},
\]
omitting the extra factors when unnecessary. This has exactly the real signature of \(X^n-X\). Both real embeddings send \(y\) in the first factor to the selected value.

In every sufficiently nearby box of (2) we get an equation \(G\) for which **either real root yields the exact target**. With generator \(u\) and \(Y\) equal to \(y\) in the first factor and zero elsewhere, the formula is
\[
              y=\frac{[Y D(u)]}{G'(\rho)},\qquad D(X)=G(X)/(X-\rho),
\]
where \(\rho\) is either real root. Indeed \(D\) kills every other slot. This is a construction in the specified algebra, so the coordinates of \(Y\) and \(u\) are over \(F\) even before the embedding value is known.

For \(F=M\) we have thus arranged an arbitrarily long initial run of zero coefficients, simultaneously with the prescribed target and arbitrarily accurate control of all other coefficients near the base trinomial. The cost is the large degree. The current construction supplies no way to take the last real root of (2) in general. In particular choosing \(k=n-2\) violates the dimension rule, and a limiting argument in \(\mathbb R\) would not prove membership in \(M\).
