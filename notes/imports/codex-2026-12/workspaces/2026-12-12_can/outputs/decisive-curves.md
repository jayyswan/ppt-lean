# Where a totally real target can first enter a real trinomial tower

This note addresses the [real-root closure question](https://mathoverflow.net/questions/518307). It gives a corrected version of the proposed decisive-step argument and rules out two proposed ways to parameterize that step. It leaves the arithmetic point problem open.

## 1. Two different first steps

Take \(m=5\) for the original \(M\), or \(m=9\) for \(M_8\). Let \(f\in\mathbb Q[Y]\) be totally real with group \(S_m\), let \(E\) be its splitting field and fix a root \(y\). Start at \(L=\mathbb R\cap\mathbb Q^{\rm solv}\). Real roots through degree \(m-1\) are available in each case, counting a real quartic as its cubic resolvent and quadratics in the original case. Write \(M_*\) for the relevant field.

The group of \(EL/L\) is \(A_m\). Indeed \(L\) contains the square root of the positive discriminant and \(E\cap\mathbb Q^{\rm solv}\) is precisely the discriminant field, since \(A_m\) is perfect. When a tower reaches one root, it can reach the rest by the remaining degree-\((m-1)\) equation.

At an intermediate field \(F\) the group \(H=\operatorname{Gal}(EF/F)\) embeds in \(A_m\). For a new field \(T=F(\tau)\), put \(J=\operatorname{Gal}(ET/T)\le H\) by restriction. Then \(D=T\cap EF=(EF)^J\), and
\[
                  q=[D:F]=[H:J],\qquad [T:F]=q r,\quad r=[T:D].
\]
This is ordinary finite Galois correspondence over \(F\), which need not be a number field. Every \(F\)-embedding of \(D\) is real. The polynomial of \(\tau\) over \(F\) is the norm of its minimal polynomial over \(D\). Its roots split into \(q\) blocks of size \(r\) indexed by the embeddings of \(D\).

**First change of group.** Take the first step with \(J\ne A_m\). Here \(H=A_m\). We have \(q\ge m\), since a proper subgroup of index \(q<m\) would embed the simple group \(A_m\) in \(S_q\), impossible by order. The normal closure of \(D/F\) is \(EF\) by simplicity. Thus the splitting field of the step polynomial contains \(EF\), and \(A_m\) is a quotient of its group. An operation of degree at most \(m-1\) cannot do this. The step is a real root of \(X^n+aX+b\). The cases \(ab=0\) have solvable splitting group and are excluded. A repeated root is rational over the base and is the only multiple root. For a repeated-root trinomial any remaining real root is either absent (even degree) or is the unique other real root (odd degree). The latter cannot yield \(q\ge5\) totally real blocks, since odd block size gives at least \(q\) real roots and even block size gives an even count. Thus the decisive polynomial is separable.

An odd \(r\) would give at least \(q\) real roots. An even \(r\) gives an even number, positive since \(\tau\) is real. The bound of three real roots follows from the derivative. Consequently \(r\) is even, **exactly one block has two real roots**, and all other blocks have none. In particular \(n\ge qr\ge2m\). The specialized group cannot be \(S_n\) or \(A_n\) by their normal subgroups. This is the step where the full simple quotient is guaranteed. It can reveal an intermediate resolvent without giving a target root.

**First acquisition of a root.** At the first step containing any conjugate \(y'\), the previous group \(H\) has no fixed letter, but it need not be the original group by the argument above. Now \(F(y')\subset T\). Use \(D_0=F(y')\) instead of \(D\) for the norm, \(q_0=[D_0:F]\) and \(r_0=[T:D_0]\). Here \(q_0\) is the orbit length. If \(q_0<m\), there was already a factor of \(f\) of degree below \(m\), so a bounded step could have been used. In fact at the first **failure of transitivity** all orbits become smaller than \(m\) and all roots can be recovered by bounded steps. If \(q_0=m\), the preceding parity argument gives even \(r_0\ge2\). The splitting field of this step contains \(EF\) by faithfulness of the transitive action on the roots, but this only guarantees the quotient \(H\).

For example \(A_5\) has a transitive dihedral subgroup of order ten. Acquiring its degree-six fixed field lowers the group without producing a quintic root. This is a subgroup possibility, not an assertion that a trinomial tower realizing it exists. One cannot use the minimality of the first root step alone to infer \(H=A_m\).

## 2. Block and padding tables through exponent 30

These classify the numerical block shapes and subgroup possibilities at first contact, not the existence of arithmetic specializations. For each row and each displayed \(r\), the nominal exponents are \(qr\le n\le30\). The padding has degree \(n-qr\), has no real roots for even \(n\), and has one for odd \(n\). Its nonreal factors need not split over \(F(i)\).

| \(m\) | \(q\) | \(J\) up to conjugacy | orbits on target letters | \(r\) |
|---:|---:|---|---|---|
|5|5|\(A_4\)|1, 4|2, 4, 6|
|5|6|dihedral of order 10|5|2, 4|
|5|10|\(S_3\)|2, 3|2|
|5|12|\(C_5\)|5|2|
|5|15|\(C_2^2\)|1, 4|2|
|9|9|\(A_8\)|1, 8|2|

For five letters an intransitive subgroup lies in a point stabilizer or a two-set stabilizer. Their orders are 12 and 6. Inside \(A_4\) the only proper subgroup of order at least four is the Klein four group, and inside \(S_3\) there is none. A transitive subgroup contains a Sylow five group. If it has all six such subgroups it is the full \(A_5\) (its order would be divisible by 30 and there is no index two). Otherwise it lies in the normalizer of order ten. For nine letters a transitive imprimitive subgroup has index at least \(9!/(3!^3 3!)=280\). A proper primitive subgroup has index at least \(5!/2=60\) in \(A_9\) by [Bochert's bound](https://www.renyi.hu/~maroti/primitive.pdf#page=1). Intransitivity without a singleton costs at least \(\binom92=36\). A proper subgroup of a point stabilizer has index at least 8 inside it. This proves the table since \(q\le15\).

For a literal first-root step following earlier changes, the analogous numerical rule is as follows. Partition \(m\) into the orbits of \(H\) with no singleton. The possible partitions at the level of orbit sizes are \(5,\ 3+2\) or
\[
            9,\ 7+2,\ 6+3,\ 5+4,\ 5+2+2,\ 4+3+2,\ 3+3+3,\ 3+2+2+2 .
\]
Each partition occurs for some subgroup of the alternating group by taking the even part of the product of the symmetric groups. Pick the orbit \(q_0\) of the newly acquired letter. For a trinomial step take \(1\le r_0\le\lfloor30/q_0\rfloor\). If even, use one two-real-root block as before. If odd, \(q_0\) must be 2 or 3 and every block has one real root. For \(q_0=2\) the padding has zero or one real root according to the parity of \(n\). For \(q_0=3\) the exponent is odd and the padding has none. A repeated-root trinomial cannot have two distinct non-base real roots, so it adds no such case. For a bounded step of degree at most \(m-1\), the trinomial signature restriction does not apply. The orbit must have size at most \(m-1\) and can be acquired directly. These rules are numerical envelopes. Other roots may enter simultaneously and subgroup compatibility still matters.

At the minimal exponent \(2m\) in the first-contact table the **one** irreducible polynomial over \(F\) is a norm of a quadratic over the root field. Usually it does **not** factor into \(m\) quadratics over that one field. The conjugate quadratics are defined over the corresponding conjugate fields, and coexist over the normal closure.

## 3. Exact point criterion

For the literal first-root event use the orbit field \(K=F(y')\), the actual degree \(q_0\), and a monic degree-\(r_0\) polynomial \(g\) over \(K\). Ask for
\[
            X^n+aX+b=h(X)\,N_{K/F} g(X)                     \tag{1}
\]
with monic padding \(h\), separability of the left side, and a real root of the norm factor. This is a curve after common scaling, since over the algebraic closure a point just chooses disjoint labelled blocks in the roots with an unordered complement. For \(G=N_{K/F}g,\ \rho\) any real root of \(G\), put \(Q=G/(X-\rho)\). Regard \(Y=y'\) as a field element of \(K\). Use the étale algebra \(B=K[X]/g\) with generator \(u=X\bmod g\). The recovery formula is
\[
          \boxed{\displaystyle\frac{\operatorname{Tr}_{B/F}(Y Q(u))}{G'(\rho)}}.
\]
Only the slot of \(\rho\) survives. It returns the corresponding conjugate of \(y\), which suffices to recover all roots. Irreducibility of \(g\) is unnecessary for this implication.

Consequently \(y\in M_*\) if and only if there is an earlier allowed field \(F\subset M_*\) containing no target root with such a sign-admissible point for an orbit field, allowing also direct acquisition of a factor of degree below \(m\). There is another equivalent version **using the first failure of transitivity**. Follow the tower to first intransitivity. At the preceding transitive group \(H\), the next step gives \(D=T\cap EF\) whose corresponding subgroup \(J\) is intransitive. A norm point labelled by \(H/J\) and having a real root recovers a conjugate of a primitive generator of \(D\) by the same formula. Then all target factors have degree below \(m\). If that step is bounded, its fixed field is acquired directly. The converse for an arbitrary first-contact row with \(J\) still transitive gives only the resolvent, not the target.

For a fixed full \(m\)-letter labelling one can also use \(F[Y]/f\), even after it splits. Over \(M_*\), if the target is missing, **no separable point with a real root in the labelled norm** can exist, by the same projector. Conversely if the target is present, the labelling algebra splits and one can pair the roots of \(X^{2m}-1\) by putting the two real ones together and pairing complex conjugates. This last point is on the projective scaling model. A claim about every real or \(M_*\)-point, disregarding the sign, is unwarranted. In particular a real point with no real trinomial root supplies no projector.

## 4. An explicit curve

Use
\[
        f(Y)=Y^5-7Y^3-2Y^2+8Y-1,\qquad K=\mathbb Q[Y]/f.
\]
The [PARI/GP script](quintic.gp) run in version 2.17.3 gave irreducibility 1, Sturm count 5, polynomial and field discriminants both \(24217=61\cdot397\), and group \([120,-1,1,\text{“S5”}]\). In ascending order the real roots are approximately \(-1.85294,-1.76009,0.13128,0.90716,2.57459\).

Let \(T\) be the matrix of multiplication by \(Y\) in \(1,Y,\ldots,Y^4\), with subdiagonal ones and last column \((1,-8,2,7,0)^t\). Write \(U=\sum_{i=0}^4 u_iT^i,\ V=\sum_{i=0}^4v_iT^i\). In weighted projective space with five weights 1 and five weights 2 impose the eight explicit equations
\[
       [X^j]\det(X^2 I+UX+V)=0,\qquad 2\le j\le9. \tag{2}
\]
Take the smooth projective normalization of the closure of the separable locus. This is the labelled-pair twist \(C_K\). Over the algebraic closure it is \(X_{10}/(S_2)^5\), where \(X_n\) is the ordered-root curve, equivalently the Galois closure of \(t=Z^n/(Z-1)\). Indeed distinct roots give exactly the five unordered pairs assigned to the five embeddings. The unlabelled curve further divides by \(S_5\).

The pair-sum resolvent by itself is insufficient. Generically its 45 roots distinguish pairs, but five selected pairs must be disjoint. For instance a five-cycle on five of the ten vertices gives five different pairs covering only half the vertices. A criterion using pair sums must also test the product of the reconstructed quadratic factors. Generic distinctness follows from full symmetric monodromy by permuting one unused letter in a proposed equality.

For the normalized polynomial \(Z^n-tZ+t\) with \(n=2m\) put \(T_n=n^n/(n-1)^{n-1}\). Away from the branch values the exact real-root condition is \(t<0\) or \(t>T_n\), by the unique critical point. It can be imposed over either Euclidean field by adjoining an auxiliary coordinate \(v\) with \(v^2=t(t-T_n)\) and excluding zero. The normalized parameter does not cover the projective binomial fibers.

## 5. Genera and real components

Write \(D=(2m)!/2^m\). The branch permutations on the roots have types \((2m),(2m-1)(1),(2)(1)^{2m-2}\) at \(0,\infty,T_n\). Their group is symmetric by double transitivity and the transposition. On the labelled matchings their cycle counts are
\[
          \frac{D+m!}{2m},\qquad \frac D{2m-1},\qquad
          \frac12\left(D+\frac D{2m-1}\right).
\]
In the first count only the half turn among nonidentity powers can fix each labelled pair, with \(m!\) labellings of the antipodal matching. No nonidentity power in the second case can pair the singleton. A transposition fixes exactly the matchings containing its pair. Riemann–Hurwitz gives \(g=1+(D-\sum c_i)/2\).

For unlabelled matchings use degree \(D/m!\). For the first count a rotation of order \(l\) has \(a=2m/l\) cycles. Its invariant matching count obeys
\[
       B_l(a)=\mathbf1_{2\mid l}B_l(a-1)+(a-1)lB_l(a-2),\qquad B_l(0)=1,
\]
with the second term omitted at \(a=1\). A cycle is paired internally by its half turn or matched equivariantly to another cycle. Average over rotations. The other two cycle formulas remain valid with the smaller degree.

| \(m\) | labelled degree | labelled genus | unlabelled degree | unlabelled genus | labelled real circles |
|---:|---:|---:|---:|---:|---:|
|5|113400|13225|945|106|12|
|9|12504636144000|2227132897921|34459425|6136613|20160|

**Real gluing.** The twist is split over \(\mathbb R\) because all target embeddings are real. At ordinary real parameters a fixed labelled matching consists of the conjugate pairs and, when present, the pair of real roots. There are \(m!\) sheets in each of the three intervals. At the simple branch the colliding pair is matched to itself, so the real sheets continue without ramifying. At infinity the local ramification index \(2m-1\) is odd and the real sheets continue uniquely. At zero the two real normalizations are \(X^{2m}-1\) and \(X^{2m}+1\). Each gives a fold, with the two labellings related by negating the roots. Indeed before quotienting by sign, with the constant term fixed to \(1\) or \(-1\), the linear coefficient is a local coordinate. There is no fixed labelled real matching under negation for \(m=5,9\). The all-antipodal matching would require each antipodal pair individually stable under conjugation, impossible here. These account for all real points, since every point of a smooth real curve mapping finitely to the line is approached by ordinary real fibers.

Index the negative-side normalization by 0 for the real pair, and \(1,\ldots,m-1\) in increasing upper-half-plane argument. Negation induces \(i\mapsto-i\) mod \(m\). Going through infinity reverses the nonreal list, since the large roots approach the \((2m-1)\)-st roots of \(t\) and the bounded root tends to 1. At the positive collision the real pair becomes the pair of smallest upper argument. The order cannot change within an interval, since two different roots on the same nonreal ray would make their ratio positive real, and substitution in \(Z^n=t(Z-1)\) would make both roots real. Thus the positive-side ordering is \(0,m-1,\ldots,1\). The second fold induces \(i\mapsto1-i\). The two involutions generate the dihedral group of order \(2m\), freely permuting labellings. This gives \(m!/(2m)\) real components. Each meets the sign region, with every choice of the real label. In a fixed sign interval and for a fixed real label there are \((m-1)!\) open sheets in total.

The [standard-library checker](check_decisive.py) verifies the orbit and genus arithmetic. The automorphism group **over the parameter line** is \(N_{S_{2m}}((S_2)^m)/(S_2)^m=S_m\) geometrically. Over the ground field take the centralizer of the label Galois action in \(S_m\), trivial for \(A_m\) or \(S_m\). This calculation does not determine the full abstract geometric automorphism group.

## 6. No rational or elliptic parameter family, including padding

Here is a uniform obstruction to the proposed specialization mechanism. Let \(q\ge5,\ r\ge2,\ n\ge qr\). Even the **unlabelled** curve of a partition of \(qr\) trinomial roots into \(q\) blocks of size \(r\), with the other roots ignored, has geometric gonality at least
\[
                \left\lceil\frac{(n-2)!}{2(r!)^q q!(n-qr)!}\right\rceil\ \ge 6. \tag{3}
\]
For the labelled curve drop \(q!\) from the denominator. This gives 630 for the quintic and 20,432,412,000 for the nonic at the minimal exponent.

Indeed the unlabelled curve is \(X_n/B\) for \(B=(S_r\wr S_q)\times S_{n-qr}\). Pull a degree-\(e\) function back to \(X_n\). If it is symmetric its degree \(e|B|\) is at least \(n!\). Otherwise some transposition changes the function. Above the simple branch value that transposition fixes \((n-2)!\) points by counting cosets of the inertia group in its centralizer. At each such point the function and its translate agree. Pulling back the diagonal in \(\mathbb P^1\times\mathbb P^1\) gives \((n-2)!\le2e|B|\). This is the fixed-point argument from the earlier decisive-parameter work, now applied before adjoining the labels. The bound before rounding increases with \(n\) for fixed \(q,r\). At \(n=qr\), increasing \(r\) multiplies it by \(\prod_{i=0}^{q-1}(qr-1+i)/(r+1)^q>1\). Increasing \(q\) multiplies it by \(\binom{qr+r-2}{r}/(q+1)>1\). Its minimum is \(8!/(2\cdot2^5\cdot5!)=21/4\).

If a family over a geometrically integral curve has this invariant block system over the function field and nonconstant normalized \(t\), it gives a nonconstant map to \(X_n/B\). A curve of genus zero or one cannot do that by Riemann–Hurwitz, since gonality at least six implies genus greater than one. Arbitrary common rescaling of a constant configuration gives no moving normalized parameter. Thus this excludes the proposed rational and elliptic families **even when the block field is allowed to vary**. It does not exclude isolated points or families over higher-genus bases.

More generally a source curve dominating a curve \(C\) has gonality at least that of \(C\). Push the fibers of a pencil forward as divisors to \(C\). These are linearly equivalent by the norm of rational functions and they vary, since a fixed finite support cannot contain the image of the whole source. Two different divisors give the desired pencil, after removing common points. Consequently a tower of covers of the line of product degree below 630 cannot dominate the labelled degree-ten curve. This particular bound concerns a product of degrees, not a bound on each individual degree.

## 7. A different obstruction to maps from other ordered trinomial curves

Let \(K\) be the example of Section 4 and let \(F'\) be an algebraic coefficient field whose **normal closure over \(\mathbb Q\)** does not contain \(E\). This includes \(L\). It is a stronger assumption than merely \(y\notin F'\). For the ordered-root curve \(X_N\) of another trinomial, or any of its ordinary permutation quotients, a nonconstant map defined over \(F'\) to \(C_K\) requires
\[
                         24217\mid N(N-1). \tag{4}
\]
The same holds for a map to a curve dominating \(C_K\) if both maps are defined over \(F'\). In particular **every \(N<794\) is excluded**. The two mixed residue classes have representatives 794 and 23424 modulo 24217. The other two classes are 0 and 1.

Here are the details. Work first over \(\mathbb Q\) with the untwisted labelled curve \(C_0=X_{10}/(S_2)^5\). For an odd prime \(p\nmid N(N-1)\), \(X_N\) has good reduction at \(p\). Use the projective equations in the elementary symmetric functions \(e_1=\cdots=e_{N-2}=0\), not power sums in small characteristic. Over the residue field each nonzero root list has at most one double root and no other repetitions. Indeed a repeated root of \(X^N+aX+b\) satisfies \((N-1)aX+Nb=0\), and the second derivative excludes higher multiplicity there. The binomial cases are immediate. The entries of row \(j\) of the Jacobian are evaluations at the coordinates of a polynomial of degree \(j-1\) with leading coefficient \((-1)^{j-1}\), by deleting one variable from \(e_{j-1}\). The Vandermonde rank proves relative smoothness by the Jacobian criterion. This model is the ordered curve since a generic normalized fiber has all \(N!\) orderings. For \(N<5\) the genus already excludes a map.

Fix \(p\in\{61,397\}\) with \(p\nmid N(N-1)\). Both \(X_N\) and \(X_{10}\) have good reduction there. By [proper smooth base change, in the unramified cohomology formulation](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/9296E569F340B0BA56C0293FF6F5CCB3/S0010437X17007400a.pdf#page=6), all inertia groups above \(p\) act trivially on their first étale cohomology with \(\mathbb Q_\ell\) coefficients for \(\ell\ne p\). The same holds for \(C_0\) by injection under pullback, since trace after pullback is multiplication by the degree. Write \(I\) for the closed normal subgroup generated by all the inertia groups above \(p\), and \(U\) for its fixed field.

Precompose any proposed map with the quotient map from \(X_N\) if needed, and untwist the target over \(EF'\). The resulting nonconstant map \(\phi:X_N\to C_0\) induces an injective pullback on \(H^1\). For \(\sigma\in I\cap G_{F'}\) its conjugate \(\sigma\phi\) has the same cohomological pullback. But by descent it is also \(\phi\) followed by the permutation of labels induced by \(\sigma\), up to the choice of inverse in the labelling convention. That permutation must act trivially on \(H^1(C_0)\). The label action is faithful, also on \(H^1\). Indeed a nonidentity finite-order automorphism acting trivially would have a quotient of the same genus by taking invariants on differentials in characteristic zero, contradicting Riemann–Hurwitz since the genus exceeds one. Comparison with complex cohomology gives the same conclusion for étale \(H^1\).

Hence \(I\cap G_{F'}\) fixes \(E\), or \(E\subset UF'\). This is impossible. The Galois extension \(U\) is unramified at \(p\) whereas \(E\) ramifies there by the field discriminant. The normal closure of \(F'\) misses \(E\) by hypothesis. A compositum of two Galois fields neither containing an \(S_m\)-extension \(E\), \(m\ge5\), cannot contain it. Otherwise the two commuting restriction kernels would have nontrivial commuting normal images in \(S_m\), and each image would contain the nonabelian \(A_m\). This proves (4).

The same proof works in degree 18 for a totally real \(S_9\) example and any ramified odd prime \(p\nmid18\cdot17\), imposing \(p\mid N(N-1)\). The obstruction is to a **map over the coefficient field**. A single point needs no map and no such good-reduction condition. It also does not apply without further work to a source carrying its own nontrivial arithmetic twist or to a general base-changed tower with bad reduction at the relevant primes.

**No fixed finite menu of sources.** In either degree, fix finitely many smooth projective source curves over \(\mathbb Q\), even allowing high-genus towers. There is a totally real \(S_m\) target whose labelled quadratic curve none of them dominates over any \(F'\) satisfying the normal-closure hypothesis for that target. Choose an odd prime \(p\nmid 2m(2m-1)\) of good reduction for every source, possible by spreading out. Make a monic degree-\(m\) rational polynomial Eisenstein at \(p\), with distinct real roots, and impose squarefree factor patterns \((m-1,1)\) and \((2,1^{m-2})\) at two other sufficiently large primes. These open conditions coexist by weak approximation on the coefficients. Irreducibility gives transitivity, the first pattern gives double transitivity and the second gives a transposition, hence \(S_m\). The splitting field ramifies at \(p\). The proof with \(I\) above applies to each source. This still allows a source chosen in response to the target's ramification.

## 8. Which map searches remain plausible?

1. **A higher-genus tower of pullbacks with variable coefficients.** This remains the broadest route. It must have enough gonality for the labelled curve. A good-reduction model at either test prime would give the same obstruction when the normal-closure hypothesis holds. A proposed map also needs an accessible real arc mapping into the two-real-root region.
2. **A single different ordered-root curve or quotient.** First impose (4). Next test whether its first cohomology can contain that of the twist, for example by comparing Frobenius polynomials at common good primes over a specified field of definition. A cohomological inclusion alone would not give a map. Nor would such a map alone guarantee accessible real points on the source.
3. **Rational or elliptic families of trinomials with the block structure.** Excluded by (3), with or without padding. No parametricity theorem can supply such a family with moving normalized parameter.

Neither the first-contact table nor the map obstructions establish absence of individual arithmetic points over the permitted union of coefficient fields. They do not decide the [original question](https://mathoverflow.net/questions/518307).
