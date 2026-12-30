# Seven coefficients via two planes of trace equations

Research argument for the real-octic variant of [MathOverflow 518307](https://mathoverflow.net/questions/518307). The result advances the construction in [Six vanishing traces](six-traces.md). It does not prove real closedness.

## 1. Result

Let \(F\subset\mathbb R\) contain every real root of every polynomial over \(F\) of degree at most seven. In particular one can use the field \(M_8\) from the question, with arbitrary real octic operations at each step. Let \(K=F(y)\subset\mathbb R\) be totally real of degree **\(d\ge14\)** over \(F\). Designate the embedding giving the chosen \(y\).

There are \(A,W\in K\), with \(W\) positive at the designated embedding and negative everywhere else, such that
\[
 P(X)=N_{K/F}((X-A)^2-W)
      =X^{2d}+\sum_{j=0}^{2d-8} a_j X^j
\]
is irreducible with precisely two real roots. There is a polynomial \(B\in F[X]\) such that **both** real roots \(\rho\) satisfy \(B(\rho)=y\). In degree \(d\ge17\), closure under real roots through degree six suffices.

Sections 2–7 treat degrees at least 15 and give a version for arbitrary signatures using extra slots. Section 8 treats degree 14 by choosing the first line differently. The result does not prove the analogous reduction in degree 18 for a totally real nonic.

**Method.** Fixing the centers \(A\) reduces the last four traces to two quadrics and two cubics in \(W\). We put one quadric and one cubic on a common plane and solve the remaining pair there. To construct the first plane, we find a line and then a plane of possible directions extending it. This second plane is the new step. For 15 slots it is constructed from a seven-dimensional pencil. For 17 slots it can be built one vector at a time. The real configurations and all needed ranks are certified by an exact contraction argument in Section 6.

## 2. The equations

Write \([b]=\sum_i b_i\) in split coordinates, with products taken componentwise. Thus brackets give the field trace. Write \(\mathbf1\) for the constant vector. Define
\[
 H_m(a,w)=\left[\sum_{k=0}^{\lfloor m/2\rfloor}
                 \binom{m}{2k} a^{m-2k}w^k\right].
\]
This is half the \(m\)-th power sum of the paired values \(a_i\pm\sqrt{w_i}\).

We first work over the reals in \(K\otimes_F\mathbb R=\mathbb R^d\). Choose \(a,w\) solving \(H_1=\cdots=H_7=0\), with the required signs and all paired entries distinct. The construction of the needed choice, with additional vectors, is certified below. For fixed \(a\) with \([a]=0\), homogenize the affine space of \(W\)'s satisfying \(H_2=H_3=0\). Its underlying vector space is
\[
   V=\{(W,h):[W]+h[a^2]=0,\quad [aW]+h[a^3]/3=0\}.
\]
The dimension is \(d-1\). Use \(R=(w,1)\) as origin in the affine chart, so that an arbitrary vector in \(V\) is \(hR+(x,0)\) with \([x]=[ax]=0\). An unadorned direction such as \(p\) denotes \((p,0)\).

Let \(J,C\) denote the homogenizations of \(H_5/5,H_7/7\) respectively, and also their symmetric bilinear and trilinear polarizations, normalized so \(C(X,X,X)=C(X)\). Put
\[
 j=aw+a^3,\quad f=3aw+5a^3,\quad c=3aw^2+10a^3w+3a^5,
 \qquad q=w+3a^2,\quad g=w^2+10a^2w+5a^4 .
\]
For directions \(x,z,t\) the identities used below are
\[
\begin{array}{ll}
 J(x,z)=[axz],& J(R,x)=[jx],\\
 C(x,z,t)=[axzt],&3C(R,x,z)=[fxz],\qquad 3C(R,R,x)=[cx],\\
 dH_4(x)=2[qx],&dH_6(x)=3[gx].
\end{array} \tag{1}
\]
They follow by expansion. The even derivatives are evaluated at \(w\). The centered coordinates are for analyzing the real configuration. The actual construction over \(F\) works in the uncentered \((W,h)\) coordinates and does not require \(w\) to be known over \(F\).

## 3. What the real certificate supplies

Besides \(a,w\), take four independent directions \(p,y_0,v,u\) with zero brackets against \(\mathbf1,a\). We use \(y_0\) for a vector unrelated to the target number \(y\). Write \(U=\langle p,y_0\rangle\). The conditions are as follows.

1. The projective plane of \(\langle p,y_0,R\rangle\) lies on \(J=C=0\). Thus \(H_4,H_6\) are the two equations left to solve on that plane. Their Jacobian along \(p,y_0\) at \(R\) is nonsingular.
2. Define a subspace \(D_0\subset V\) by the five linear conditions on \(T\)
\[
 J(p,T)=J(y_0,T)=C(p,p,T)=C(p,y_0,T)=C(y_0,y_0,T)=0 .
\]
It contains \(U\). Set \(D=D_0/U\). On \(D\) the forms \(J(T)\) and \(C(p,T,T)\) descend as quadrics. Both vanish identically on the vector three-space spanned in \(D\) by \(v,u,R\).
3. On this projective plane the two remaining equations for a direction extending the line are \(C(y_0,T,T)=C(T)=0\). At \(T=R\) their Jacobian in directions \(v,u\) is nonsingular. The cubic descends on the locus where both polar quadrics \(C(p,T,T)\) and \(C(y_0,T,T)\) vanish. Equivalently use any linear lift and first impose both polar equations.
4. The following list of row vectors, through its ninth entry for 15 slots and through its thirteenth for 17 slots, has full row rank.
\[
 \mathcal L=(\mathbf1,a,ap,ay_0,ap^2,apy_0,ay_0^2,
                  av,apv,au,apu,j,fp). \tag{2}
\]
In particular the five conditions defining \(D_0\) are independent on \(V\) and \(\dim D=d-8\).
5. At 15 slots the pencil on \(D\) generated by \(J(T)\) and \(3C(p,T,T)\) has simple determinant roots with \(J\) nonsingular.

The two Jacobian conditions in items 1 and 3 amount to nonvanishing of
\[
 \det\begin{pmatrix}{[qp]}&{[qy_0]}\\{[gp]}&{[gy_0]}\end{pmatrix},
 \qquad
 \det\begin{pmatrix}{[fy_0v]}&{[fy_0u]}\\{[cv]}&{[cu]}\end{pmatrix}. \tag{3}
\]
Here each bracket is a scalar trace. The first determinant makes \(p,y_0\) independent. On \(U\) both rows of the second determinant vanish by item 1. The second determinant therefore gives independence of \(v,u\) modulo \(U\).

## 4. Constructing the planes over the field

We use a basic approximation rule. When a system of equations has independent differentials in the variables to be chosen, the nearby real solution persists under perturbation of the earlier data. If the product of the degrees of the nonlinear equations is at most the permitted degree, choose a complementary affine slice over \(F\) transverse near the solution. This is possible by approximating a real transverse slice. The resulting real point is isolated over the algebraic closure by transversality. Its degree is at most that product by Bézout, counting isolated solutions even if other components exist. Its real coordinates therefore belong to \(F\). Linear equations may first be eliminated. The rule also applies in projective charts. The use of the implicit function theorem throughout concerns ordinary real data and open conditions, not closure of \(F\) under limits.

### 4.1. Choosing the line

Approximate \(a\) in \([a]=0\) over \(F\). Each direction at infinity in \(V\) is cut out by the two bracket conditions. Choose \(p\) satisfying \(J(p)=C(p)=0\) by the rule with degree six. The differentials are independent by (2), specifically the rows \(\mathbf1,a,ap,ap^2\). We keep the same letters for nearby choices.

For fixed \(p\), solve first for \(y_0\) with
\[
 J(p,y_0)=C(p,p,y_0)=J(y_0)=C(p,y_0,y_0)=0 .
\]
There are two linear and two quadratic equations besides the two bracket conditions. The gradients are independent by the first six rows of (2) in a different order. We also need \(C(y_0)=0\), whose gradient gives the seventh row. The full real solution persists for nearby \(a,p\). To approximate the solution over \(F\) without a degree-twelve step, we use a line on the two quadrics.

At the real solution \(v\) also satisfies the displayed conditions in place of \(y_0\), as well as \(J(y_0,v)=C(p,y_0,v)=0\). Thus the two quadrics contain the line through \(y_0,v\). Initially \(C(y_0,y_0,v)=0\). Vary \(v\) at infinity, keeping all those conditions except this last one, to make \(C(y_0,y_0,v)\ne0\). This is possible because the gradients including this last one are the first nine rows of (2), up to row order and nonzero factors. This variation is only used for choosing the line. We return to the original \(v\) when extending it in Section 4.2.

Approximate the initial point of this auxiliary line over \(F\) on the two quadrics by the degree-four rule, then approximate the varied second direction with the two additional linear polar conditions by the same rule. Their span stays on the two quadrics. The restriction of the cubic \(C\) to this line has a nearby simple real root because its derivative at the unperturbed first point in the varied direction was nonzero. Take that cubic root as the final \(y_0\). We now have an \(F\)-line on \(J=C=0\) near the prescribed one.

### 4.2. Extending the line to a plane

For 17 slots use the following successive choices. First choose \(v\) at infinity in \(D_0\) on the two quadrics \(J(T),C(p,T,T)\). The seven linear conditions including the two bracket conditions and the two quadratic gradients give the first nine rows of (2). Next choose \(u\) in the same way, imposing also \(J(v,u)=C(p,v,u)=0\). These are two more linear conditions, giving eleven independent rows including the quadratic gradients. Finally choose a vector near \(R\) in the chart \(h=1\) in the same way, imposing the two polar conditions with both \(v\) and \(u\). The thirteen rows are precisely (2). These steps use degree at most four each and yield the desired nearby plane in \(D\) on the two quadrics.

For 15 slots use the seven-dimensional pencil lemma in Section 5. The quotient \(D\) varies continuously in rational matrix charts because the defining linear conditions have full rank. By the lemma the original real plane on the two quadrics continues to a nearby plane over \(F\) when \(a,p,y_0\) are approximated.

In either case choose a nearby linear lift to \(D_0\) over \(F\). On the plane impose \(C(y_0,T,T)=C(T)=0\). The second determinant of (3) now gives a transverse intersection of degrees two and three. The degree-six rule produces the required direction \(T\) over \(F\) near \(R\). All conditions on \(T\) together mean that the entire projective plane of \(\langle p,y_0,T\rangle\) lies on \(J=C=0\), by polarization.

### 4.3. Completing the seven equations

On this last plane impose the even equations \(H_4=H_6=0\) in the affine chart. These again have degrees two and three. The first determinant of (3) gives a transverse solution near \(R\), over \(F\) by the degree-six rule. The corresponding \(A,W\) meet all seven equations exactly. The signs and distinctness persist.

The element \(z=A+\sqrt W\) in \(K(\sqrt W)\) has \(2d\) distinct embedding values. This quadratic extension is a field since \(W\) is negative at some embeddings. It follows that \(z\) generates it, and \(y\) is a polynomial in \(z\) over \(F\). Both real embeddings restrict to the given embedding of \(K\). Finally Newton's identities give the coefficient statement.

## 5. A real pencil lemma in dimension seven

Let \(F\) be as in Section 1, and put \(B=F(i)\). Every element of \(B\) has a square root in \(B\) by the real and imaginary part formulas. The same holds for cube roots by solving the real triple-angle cubic and using the modulus. Thus \(B\) contains all roots of polynomials through degree four over \(B\).

**Splitting observation.** Every separable polynomial of degree seven over \(F\) splits over \(B\). All its real roots belong to \(F\). After removing them, at most six entries remain, and only the case of six nonreal roots needs explanation.

Let \(G\le S_6\) be their Galois group. Complex conjugation acts as three disjoint transpositions. Use the [outer automorphism of \(S_6\)](https://math.stanford.edu/~vakil/files/sixjan2308.pdf#page=1), which interchanges transpositions and products of three disjoint transpositions. In the new faithful six-letter action conjugation fixes four letters. For any such fixed letter its stabilizer in \(G\) has fixed field inside \(\mathbb R\), of degree at most six over \(F\). The primitive element theorem and real root closure force that field to be \(F\). Hence \(G\) fixes all four letters and has order at most two. As the splitting field is nonreal it must be \(F(i)\), since positive elements of \(F\) are squares. This proves the observation. It makes no assertion about general sextics with coefficients in \(B\).

**Pencil lemma.** On a seven-dimensional vector space let \(Q,H\) be real symmetric forms with \(Q\) nonsingular and \(\det(H-tQ)\) separable. Each real vector three-space on which both forms vanish persists under small real perturbations. If the new forms are defined over \(F\), the continued space is defined over \(F\).

To prove this, diagonalize over \(\mathbb C\) via \(T=Q^{-1}H\). Its seven eigenvalues \(\lambda_i\) are distinct, and eigenvectors are mutually orthogonal for \(Q\) with nonzero diagonal weights \(q_i\). Suppose \(L\) is a common null three-space. Then \(L+TL\subseteq L^{\perp_Q}\) of dimension four, so \(L_1=\{z\in L:Tz\in L\}\) has dimension at least two. The map \(L_1\to L/L_1\) induced by \(T\) has nonzero kernel. Choose \(0\ne z\) there. Then \(z,Tz,T^2z\in L\). Hence
\[
                 \sum_i q_i z_i^2\lambda_i^m=0,\qquad 0\le m\le5 .
\]
The six-by-seven Vandermonde matrix has kernel spanned by \((1/f'(\lambda_i))_i\) for \(f(t)=\prod_i(t-\lambda_i)\), by Lagrange interpolation. Thus up to scale
\[
 z_i^2=\frac{1}{q_i f'(\lambda_i)},\qquad
            L=\langle z,Tz,T^2z\rangle .
\]
Indeed every entry is nonzero, so those three vectors are independent. Conversely every sign choice works by the same equations. The spaces are distinct modulo simultaneous sign reversal, because the vector line with its first two iterates in \(L\) is unique. To see uniqueness write such a vector as \(h(T)z\), \(\deg h\le2\). From \(T^2 h(T)z\in L\) and independence of the first five iterates one gets \(h\) constant.

These 64 distinct choices continue locally by simple roots and nonzero square roots. Conjugation must preserve a continued real space, since there is just one choice near it. For coefficients over \(F\) all eigenvalues and eigenvectors can be taken over \(B\) by the splitting observation. The square roots likewise belong to \(B\). A conjugation-invariant space defined over \(B\) descends to \(F\), for example by reduced row echelon form. This proves the lemma.

## 6. Exact existence certificates

Run [check_seven.py](check_seven.py) without optimization alongside [the 15-slot seed](seven-15.json) and [the 17-slot seed](seven-seed.json). Python 3.10 or later suffices. The small decimal coordinates are rational inputs, not assumed exact solutions. This section details the inequalities turning them into real existence proofs.

Each row of the seed is a tuple \((a_i,w_i,p_i,(y_0)_i,v_i,u_i)\). The 49 scalar equations checked by the function named `equations` are sums of coordinate contributions. Besides \(H_1,\ldots,H_7\) they are the vanishing brackets of the following expressions.
\[
\begin{array}{c|l}
 \text{range}&\text{expressions}\\ \hline
 x=p,y_0 & x,\ ax,\ jx,\ cx\\
 b=p^2,py_0,y_0^2 & ab,\ fb\\
 & ap^3,\ ap^2 y_0,\ ap y_0^2,\ ay_0^3\\
 x=v,u & x,\ ax,\ jx,\ fpx,\ apx,\ ay_0x,\ ap^2x,\ apy_0x,\ ay_0^2x\\
 b=v^2,vu,u^2 & ab,\ apb
\end{array}
\]
By (1) these are exactly the containment conditions of Section 3. In particular the independent real equations are imposed on the flags jointly, before doing any approximation over \(F\).

### 6.1. Real solution and rank

Freeze all variables except the 49 scalar entries specified by the zero-based column list in the seed. For the resulting square polynomial map \(G\) with seed \(x_0\), write \(D_0'=G'(x_0)\). The checker computes the Jacobian exactly by differentiating the Lagrange interpolant at nodes \(0,\ldots,7\) separately in each coordinate. No degree exceeds seven. All inverse-norm tests use an approximate inverse \(B'\) merely as a proposed rational matrix, then verify
\[
 \|I-B'M\|_\infty<1/2,\qquad
             \|M^{-1}\|_\infty\le 2\|B'\|_\infty
\]
with exact fractions. Matrix norms are maximum absolute row sums.

The checks give the following upper bounds, rounded upwards. The last three columns are bounds for the inverses of the selected row-rank minor in (2) and the two matrices of (3), in the order used by the checker.

| Slots | Residual norm below | Radius \(\epsilon\) | Jacobian inverse | Rank minor inverse | Second inverse | First inverse |
|---|---|---|---|---|---|---|
| 15 | \(10^{-72}\) | \(10^{-60}\) | 635 | 572 | 12 | 2 |
| 17 | \(10^{-40}\) | \(10^{-24}\) | 414 | 508 | 33 | 2 |

All scalar entries stay below two in absolute value on the closed box of radius \(\epsilon\). For the Jacobian and the rank matrices the change in row-sum norm is bounded by \(10^{10}\epsilon\). For instance each row polynomial of \(G\) has sum of absolute coefficients at most \(17\cdot64\) and degree at most seven. The sum of absolute second derivatives is bounded by \(17\cdot64\cdot7\cdot6\cdot2^5\). The first derivative bound for the rank tests is smaller than \(10^{10}\) even using 17 entries per matrix row and the same coefficient bound per entry.

Consequently \(x\mapsto x-(D_0')^{-1}G(x)\) has Lipschitz constant below \(1/2\) on the box and moves its center by less than \(\epsilon/2\). It has a fixed point there by contraction. All the indicated minors remain nonsingular by the same norm estimate. The checker also verifies the signs with margin \(10^{-3}\) and separation of the centers \(a_i\) by more than \(10^{-6}\). In particular the nonreal pairs are distinct and the real pair consists of two different roots. This proves items 1–4 of Section 3.

### 6.2. Pencil test for 15 slots

The checker uses coordinates \(x+hR\) in the centered notation of Section 2. Cutting by the first seven rows of (2) on \(x\) gives \(D_0\). Append the two ordinary dot-product rows \(p,y_0\) to select a complement of \(U\), and give all nine rows a zero coefficient on \(h\). Call the resulting matrix \(L\). It has rank nine because the first seven annihilate \(U\) and the last two are independent on \(U\).

On this complement the two forms \(J\) and \(3C(p,-,-)\) are represented by restrictions of
\[
 Q=\begin{pmatrix}\operatorname{diag}(a)&j\\j^t&0\end{pmatrix},
 \qquad
 H=\begin{pmatrix}3\operatorname{diag}(ap)&fp\\(fp)^t&0\end{pmatrix}.
\]
The lower-right entries vanish at the exact solution by \(H_5=0\) and \([cp]=0\). The bordered determinant
\[
                  d(t)=\det\begin{pmatrix}H-tQ&L^t\\ L&0\end{pmatrix}
\]
is a nonzero constant multiple of the determinant on \(\ker L\). This follows by using a basis adapted to the kernel and expanding in the last nine rows and columns. Its degree is at most seven.

Here are explicit error bounds for the integer calculation. At the eight nodes \(0,\ldots,7\) truncate the seed matrix entries toward zero to 48 decimal places. The row-sum error compared to the matrix at the certified solution is at most \(25\cdot10^{-48}+10^{10}10^{-60}<10^{-46}\), using (1) and the same elementary derivative bound. Each truncated matrix has inverse norm below \(10^8\) by the checker. Its determinant therefore changes by a relative amount at most \((1+10^{-38})^{25}-1<10^{-35}\), by bounding each eigenvalue of the relative perturbation. The program computes the eight truncated determinants exactly by integer elimination with one common scale and divides by their largest absolute value. Use the same normalization for the true polynomial.

The absolute errors of the normalized samples are below \(10^{-35}\). The inverse Vandermonde norm is certified below \(10^4\), giving coefficient errors below \(10^{-31}\). The interpolant has leading coefficient of magnitude above \(10^{-20}\). Its 13-by-13 Sylvester matrix with its derivative has inverse norm below \(10^{18}\). The true Sylvester matrix changes by less than \(10^{-28}\) in row-sum norm and remains nonsingular. Thus the true degree is seven and the roots are simple. This proves item 5.

## 7. Enlarging the degree and limitations

For degrees above a seed size, append zero slots to all six vectors, then perturb the added slots to give small negative \(w_i\)'s with distinct new real centers. The original 49 independent scalar variables compensate by the implicit function theorem, since the equations are sums over slots and the chosen minor is invertible. Require the new centers distinct from the old ones as well. All required open conditions persist.

For 16 slots, restrict \(D\) to a seven-dimensional vector space through the span of \(v,u,R\), near the original seven-space with zero extra coordinates. Such a space continues by completing these three vectors to a basis locally. Its regular pencil persists. Upon approximation over \(F\) use a nearby \(F\)-subspace, with no requirement that the new subspace contain the old real flag. The pencil lemma supplies the new plane. For all \(d\ge17\) use the 17-slot construction directly.

More generally one may take an étale algebra \(K\times F^k\) with at least 15 real slots and any number of pairs of complex slots. Start with 15 real slots. The additional conjugate coordinates can be small conjugate pairs of centers with conjugate squared half-differences, chosen so their root values are nonreal and all distinct. For example one may use distinct small purely imaginary centers in opposite pairs and small positive squared half-differences in these slots. The same real implicit function argument applies. For degrees above 15 use a seven-dimensional slice of \(D\) continuing the original one as for 16 slots. The algebraic construction still works in an \(F\)-basis since traces, products and all the linear constraints are defined over \(F\). Only the designated real slot contributes real roots. Express \((y,0,\ldots,0)\) in the power basis of the resulting generator to recover \(y\). In this version the polynomial may be reducible and its degree is \(2([K:F]+k)\).

The result does not require any unbounded-degree trinomial operation. Thus the earlier bounded-degree obstruction still prevents concluding real closedness from these steps alone. In the totally real case of degree 15, the new polynomial has degree 30 and tail starting at degree 22. The next trace after the seven solved here is quartic in the variable \(W\).

## 8. Degree 14 by a line with dependent polar conditions

The extension argument of Section 4.2 needs seven coordinates in the quotient \(D\). With 14 slots the generic construction leaves only six. We can save a coordinate by using a line at infinity parametrized by an element and its centered square. The center \(a\) must satisfy an additional cubic, chosen before constructing the line.

### 8.1. A persistent dependence

Take \(p\) with \([p]=0\), \([p^2]=14\) and set \(y_0=p^2-\mathbf1\). Require
\[
           [ap^k]=0\quad(0\le k\le6),\qquad
           [a^3(p^2+\mathbf1)]=0. \tag{4}
\]
The seven linear conditions say that any polynomial of degree at most six in \(p\) is orthogonal to \(a\). Thus \(p,y_0\) are directions in \(V\) and their entire line lies on \(J=C=0\), by (1).

The identity that saves the coordinate is best seen before translating to the real origin \(R\). For \(T=(W,h)\in V\) one has
\[
\begin{aligned}
 3C(p,p,T)-3J(y_0,T)
 &= [3aWp^2+5h a^3p^2]-3[(aW+h a^3)(p^2-\mathbf1)]\\
 &= 3[aW]+h[2a^3p^2+3a^3]\\
 &=2h[a^3(p^2+\mathbf1)]=0 .
\end{aligned}
\]
Here \(3[aW]=-h[a^3]\) by definition of \(V\). The relation holds in the full homogenized space \(V\), including finite points. Merely making the leading terms proportional at infinity would not suffice.

At the certified configuration \(R\in D_0\), the six independent linear rows cutting out \(D_0\) on the centered direction \(x\) are
\[
                     \mathbf1,\ a,\ ap,\ ap^2,\ ap^3,\ ap^4 . \tag{5}
\]
Indeed substitution of \(y_0=p^2-\mathbf1\) gives that span, and independence follows from the bordered determinant check below. Thus the dimension of \(D_0\) is \(15-6=9\), and the quotient by \(U=\langle p,y_0\rangle\) has dimension seven.

### 8.2. Approximating the special line

First approximate \(p\) over \(F\) on its hyperplane and sphere. The gradients are independent since \(p\) has mean zero and nonzero squared norm. This costs at most a quadratic. Then approximate \(a\) over \(F\) using (4), which costs at most a cubic. The eight independent rows for that step are
\[
         \mathbf1,\ p,\ p^2,\ p^3,\ p^4,\ p^5,\ p^6,\
                       a^2(p^2+\mathbf1). \tag{6}
\]
The factor three in the cubic gradient is immaterial. Independence at the seed solution is certified below. Real solutions therefore persist after perturbing \(p\), and the approximation rule of Section 4 applies. The line and the linear dependence above are now defined exactly over \(F\).

By independence in (5) and the exact dependence, the quotient forms in Section 4.2 continue in a seven-dimensional space. The pencil lemma supplies a nearby plane. Both transverse conic-cubic steps are unchanged, and we obtain an irreducible polynomial of degree 28 with tail starting at \(X^{20}\). Both real roots recover the designated value.

### 8.3. Certificate for the special line

Use [the 14-slot data](seven-14.json) with the same [checker](check_seven.py). A row is \((a_i,w_i,p_i,v_i,u_i)\) and \(y_0=p^2-\mathbf1\) is substituted. The 44 equations in the function named equations14 are as follows.

* First impose \(H_1,\ldots,H_7\), then \([p]=[y_0]=0\) and \([ap^k]=0\) for \(1\le k\le6\).
* Set the brackets of \(jp,jy_0,cp,cy_0,fp^2,fpy_0,fy_0^2\) to zero. These give the remaining polar equations for the plane \(\langle p,y_0,R\rangle\). In particular the identity in Section 8.1 at \(R\) gives the cubic of (4).
* For \(x=v,u\) set the brackets of \(x,ax,apx,ap^2x,ap^3x,ap^4x,jx,fpx\) to zero. For \(b=v^2,vu,u^2\) set \([ab]=[apb]=0\). These put \(\langle v,u,R\rangle\) on the two required quadrics modulo \(U\).

All row polynomials still have degree at most seven. The contraction calculation of Section 6.1 now has radius \(10^{-70}\), residual below \(10^{-82}\), and inverse norm upper bounds \(2182,21,52,2\) for the Jacobian, (6), and the second and first matrices of (3), respectively. The coordinates stay below four in absolute value. One may use \(10^{13}\) for the Lipschitz bounds of the matrices. Indeed the scalar polynomials in the inputs, including the substitutions \(y_0=p^2-\mathbf1\), have degree at most seven and coefficient absolute sum below \(14\cdot256\) per entry. Even \(44\cdot14\cdot256\cdot7^2\cdot4^6<10^{13}\) bounds the row sums required for the first and second derivative estimates.

For Section 6.2 use the six rows (5) extended by zero in the \(h\) coordinate and the two rows cutting out the complement by dot products with \(p,y_0\). The bordered matrix has size 23. Its entries at the eight interpolation nodes are truncated to 55 places. The row-sum error is below \(23\cdot10^{-55}+10^{13}\cdot10^{-70}<10^{-53}\). The inverse norm bounds at these nodes are below \(10^{12}\), so the relative determinant errors are below \((1+10^{-41})^{23}-1<10^{-35}\). In particular the bordered matrices are invertible at the exact real solution at these nodes. This also proves independence in (5). The same interpolation and Sylvester bounds as in Section 6.2 prove the pencil condition. The real sign and separation tests are the same as for 15 slots.
