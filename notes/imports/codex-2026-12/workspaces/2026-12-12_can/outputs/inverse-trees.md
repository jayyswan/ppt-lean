# Two explicit inverse trees and their exact construction costs

Here \(L=\mathbb R\cap\mathbb Q^{\rm solv}\), and \(M\) is the real trinomial field in the [MathOverflow question](https://mathoverflow.net/questions/518307). Write \(P\) for the field allowing all the repository's constructions. Iteration is denoted by a superscript in parentheses.

## 1. Results

Take the fixed polynomials and fixed starting numbers
\[
\begin{aligned}
 g(X)&=X^9-64X,& t_g&=2/67,\\
 f(X)&=16X^9-576X^7+6264X^5-20496X^3+16641X,
 &t_f&=1036/229.
\end{aligned}
\]

**Theorem.** At every depth \(m\ge1\) the following hold.

* \(g^{(m)}(X)-t_g\) is irreducible of degree \(9^m\) and has \(3^m\) real roots, all in \(M\) itself. The Galois group fixing the preceding level contains a direct product of \(9^{m-1}\) independent copies of \(A_9\) on the bottom sets of nine children.
* \(f^{(m)}(X)-t_f\) is irreducible of degree \(9^m\). **All** its roots are real and in \(P\). Its splitting group is the full depth-\(m\) iterated wreath product of \(A_9\) in its nine-letter action. The same holds after adjoining the normal closures of arbitrary real octic towers over \(L\).
* Start with \(L\), allow arbitrary field arithmetic, and count one operation for adjoining **one real root** of any polynomial of degree 9 through 80 over the current field. Allow any number of real root steps through degree eight for free. For either polynomial, obtaining any one real root at depth \(m\) costs **exactly \(m\)**. Getting every real root costs exactly
\[
             (3^m-1)/2\quad\text{for }g,\qquad
             (9^m-1)/8\quad\text{for }f.
\]
Even the lower bounds allow complex choices in the algebraic tower. The upper bounds for \(g\) use only real degree-nine trinomials as the counted steps. For \(f\), the counted algebraic step has a legal implementation by a single curve crossing in the full toolkit.

This gives strict successive stages of the real-trinomial-plus-octic construction with a fixed maximum exponent from 9 through 80. In particular, even allowing all polynomials of degrees through 80 in place of the trinomials, no uniform number of steps above degree eight suffices for all elements of \(M\). The number of steps here is sequential, with one new number per step.

There is also a bound for unrestricted exponents. If a tower of real trinomials of exponents \(n_j\) and free real octics recovers a specified set of leaves of the totally real \(f\) tree, then
\[
       \sum_j\max\{0,\lfloor\log_9(n_j/2)\rfloor\}\ \ge\ N ,
\]
where \(N\) is the number of distinct internal vertices on the paths from the starting number to the specified leaves. In particular \(N=m\) for one leaf. So the field obtained with all exponents through 17 and octics misses every leaf of this explicit totally real tower, although all leaves belong to \(P\).

The upper bounds on \(g\) are unconditional positive constructions in the original field. The \(f\) construction uses the larger toolkit. No lower bound here limits an arbitrary PowerPoint construction. These results do not decide whether the \(f\) roots are in the unrestricted field \(M\) or \(M_8\).

## 2. Actual root constructions and irreducibility

On the four inputs \(-3,-1,1,3\), the values of \(g\) are \(-19491,63,-63,19491\). Its derivative has just two real zeros. Each \(y\in[-3,3]\) has exactly three real preimages, all in the same interval. Real leaves have real ancestors. Thus \(g^{(m)}(X)=t_g\) has exactly \(3^m\) real solutions obtained by successive real trinomials.

For \(f\), use the ten inputs
\[
             -5,-4,-3,-3/2,-1,1,3/2,3,4,5 .
\]
The values alternate in sign starting negative and all have magnitude greater than 5. Thus every \(y\in[-5,5]\) has nine distinct real preimages there. Write \(f(X)=X Q(X^2)\). For nonzero \(y\), intersect the fixed rational quartic graph \(v=Q(u)\) with the power curve
\[
                  v=\pm y\,u^{-1/2}\qquad(u>0).
\]
Choose the sign of the desired preimage \(X\) and take \(X=\pm\sqrt u\). No preimage in this tree is zero, since \(f(0)=0\). Each wanted crossing is isolated by a rational rectangle because the possible \(u\) form a finite set. These are the graph, power law, scaling, restriction and intersection rules in the repository, using its odd-polynomial construction.

For either map \(F\), let \(\ell\) be the denominator prime of \(t_F\), namely 67 or 229. At a chosen extension of the normalized \(\ell\)-adic valuation, \(v(t_F)=-1\). The polynomial is integral there with unit leading coefficient. Every preimage of a point of negative valuation has one ninth of its valuation. Hence a level-\(m\) point has valuation \(-1/9^m\), forcing degree at least \(9^m\) by the ramification index. This proves irreducibility at every level. In particular the stabilizer of any vertex in the Galois group acts transitively on its children.

## 3. A local test that works at every level

The idea is to work at primes where the starting value reduces to a **fixed point** of the map. The same factorization then tests each successive level, including over the field of one chosen vertex.

In each ordinary row below, \(a\) is the residue of \(t_F\), \(F(a)=a\) modulo \(p\), and the last column is the squarefree factorization type of \(F(X)-a\). In a sibling row the residue \(b\ne a\) satisfies \(F(b)=a\), and the displayed type is for \(F(X)-b\).

| Map | Prime | Residue | Degrees |
|---|---:|---:|---|
| \(g\) | 29 | \(-3\) | \(1,1,2,5\) |
| \(g\) | 29 | sibling \(-5\) | \(1,2,6\) |
| \(f\) | 11 | \(-1\) | \(1,1,7\) |
| \(f\) | 191 | \(-23\) | \(1,3,5\) |
| \(f\) | 7 | \(0\) | \(1,1,1,3,3\) |
| \(f\) | 7 | sibling \(3\) | \(9\) |

Indeed start in \(\mathbb Q_p\) at \(t_F\). Repeatedly lift the simple root \(a\) of the inverse equation by Hensel's lemma. This gives a vertex at every level in \(\mathbb Q_p\), reducing to \(a\). At any step we can instead lift \(b\) to obtain its sibling. An element lifting local Frobenius fixes both chosen vertices and has the displayed permutations on their children, by separability of those reductions. This argument needs no good reduction of the full iterate. Transitivity on each level lets us transfer individual tests to any chosen vertex by conjugation.

For \(g\), type \(1,1,2,5\) gives a transposition and a five-cycle by taking powers. A transitive group of degree nine containing a five-cycle is primitive because the only possible nontrivial block system has three blocks of three and its stabilizer has order prime to five. A primitive group containing a transposition is symmetric, by the connected components of the graph of its conjugate transpositions.

For \(f\) the analogous test uses a seven-cycle for primitivity and a three-cycle from type \(1,3,5\). A primitive group containing a three-cycle contains \(A_9\), by the argument in [the benchmark certificate](a9.md). Every local action fixing a parent is even by the polynomial identity
\[
 \operatorname{disc}_X(f(X)-Y)=
 \big[16^4\,3^9\big((Y^2+256\cdot1749154)^2-80000^2 Y^2\big)\big]^2.
\]
In fact all actions between different sets of children can be labelled even. At each parent order the roots so their Vandermonde product equals the indicated rational square root divided by \(16^8\), using the same sign convention throughout. Galois respects this choice of orientation.

Here is how the polynomial arose. In the odd nonic \(X P(X^2)\), group the eight critical points into pairs with common value and their negatives. A useful derivative up to scale is
\[
 \big((X^2+L+kd)^2-(1+d)X^2\big)
 \big((X^2+L-kd)^2-(1-d)X^2\big).
\]
Requiring an integral of it to take equal values on each pair of roots of the constituent quadratics gives two equations linear in \(d^2\) after separating their sum and their difference divided by \(d\). On one branch \(L=-(52k^3-102k^2+57k-10)/(8k^3-6k^2-30k+13)\). The limit at infinity has \(L=-13/2,\ d\to0,\ (kd)^2\to63/2\). Multiplying the resulting derivative by 144 and integrating with zero constant gives \(f\). The discriminant identity and all needed properties of \(f\) are checked directly, independently of this discovery method.

## 4. Independence of the simultaneous inverse equations

Let \(G_j\) be the Galois group through level \(j\) and \(N_j\) the kernel of restriction to \(G_{j-1}\). We show inductively
\[
                    N_j\supseteq A_9^{\,9^{j-1}}.                \tag{4}
\]
For \(f\) equality follows by the orientation just given. The local calculation proves the base case.

First, in \(G_j\) the stabilizer of a vertex at level \(j\) has no quotient \(A_9\) or \(S_9\), provided (4) holds through that level. Induct on \(j\), starting with the trivial group. The stabilizer maps onto the stabilizer of the parent in \(G_{j-1}\) because the kernel is transitive on children. In the kernel of this map there is a normal product of an \(A_8\) at the parent and \(A_9\)'s at every other vertex of level \(j-1\), with abelian quotient given by signs. Under a surjection from the stabilizer to \(A_9\) or \(S_9\), this normal product either dies or maps onto \(A_9\). In the second case exactly one simple factor must supply the image. That factor cannot be \(A_8\). None of the other vertices is fixed by the parent stabilizer. Indeed any such vertex can be moved to a sibling while fixing the parent, using (4) at level \(j-1\). Thus no single \(A_9\) factor can be selected. The image of the kernel is now an abelian normal subgroup, necessarily trivial. This contradicts induction.

Apply the stabilizer result at \(j=m-1\). For any parent \(v\) there, the projection of \(N_m\) onto its children is normal in the local \(A_9\) or \(S_9\) of Section 3. If trivial, that local group would be a quotient of the stabilizer at level \(m-1\), impossible. Thus the projection contains \(A_9\).

Consequently the commutator subgroup of \(N_m\) is a subdirect product of the bottom \(A_9\)'s. It is a product of diagonal groups on an invariant partition of the parents. This follows by induction on the number of factors. Project away the last factor. The kernel in that factor is either the full simple group, giving a direct product, or trivial, giving the graph of a surjection from the preceding product onto a simple group. Such a surjection comes from a single factor.

If any parents are coupled in this partition, two siblings must be coupled. For two nonsiblings in one part, hold the first fixed and move the second to a sibling by (4) at level \(m-1\). Then **all** sibling pairs are coupled by level transitivity and local double transitivity. But at the prime in the sibling rows of the table one element fixes a sibling pair and acts on their children by permutations of different orders, 10 and 6 for \(g\), or 3 and 9 for \(f\). This is impossible on two coupled factors. Conjugation would induce isomorphic automorphisms on the two simple groups, and the order of conjugation by a permutation on \(A_9\) equals the order of the permutation because its centralizer on the nine letters is trivial. This proves (4).

For \(f\), the full group is therefore the iterated alternating wreath product. It is perfect by induction and has only \(A_9\) composition factors. It has trivial intersection in splitting field with the normal closures of solvable and octic towers. Those towers have no \(A_9\) section since their successive normal kernels embed in products of solvable groups or copies of \(S_8\). The finite argument suffices also for an infinite union.

## 5. Counting steps, allowing unrelated intermediate fields

Fix the finite tree through level \(m\), with splitting field \(E\). At an intermediate field \(K\) consider \(H=\operatorname{Gal}(EK/K)\) by restriction to the tree. Before any root steps every internal vertex has the full alternating action available independently of the actions already recorded above it, in the following precise sense.

Order the internal vertices by increasing depth, breaking ties arbitrarily. Starting from \(H\), at each vertex record the permutation group on its children of the subgroup fixing all previously inspected children pointwise. Then pass to the kernel of that action. Call a vertex active when its recorded group contains \(A_9\). Initially all are active over \(\mathbb Q\) by (4), since the independent alternating directions at one level lift fixing all earlier levels. They remain active over \(L\). For any finite solvable normal extension the new tree group is normal with solvable quotient. Intersecting each successive kernel with it leaves a normal subgroup with solvable quotient at each recorded factor, retaining \(A_9\). Pass to the union by finiteness.

After adjoining one root of degree at most \(d\) over \(K\), the new tree group \(J\le H\) has index at most \(d\). The index is the product of the indices of the recorded groups by telescoping the two chains of kernels. At a vertex that loses activity this index is at least nine. Indeed \(A_9\) has no proper subgroup of index less than nine by simplicity and order. Hence at most \(\lfloor\log_9 d\rfloor\) vertices lose activity, and none can regain it. Any obtained leaf forces every ancestor to be inactive since the whole group fixes the path. Counting these distinct ancestors gives the lower bounds of Section 1.

For the upper bounds follow one path, or process all real parents. After obtaining one child of a real parent, divide out its linear factor and obtain the remaining real children by free octics. The counts follow.

Finally for \(f\) the index \(q=[H:J]\) equals the degree of the intersection of the new simple extension \(K(\tau)\) with \(EK\) over \(K\). That intersection has all \(q\) embeddings real, since \(E\) is totally real. Each embedding contributes an odd number of real embeddings of \(K(\tau)\) if the remaining degree is odd. For a trinomial step there are at most three real embeddings in total by Rolle's theorem. Whenever activity is lost, \(q\ge9\), so the remaining degree is even and the exponent is at least \(2q\). This proves the stated unrestricted-exponent inequality.

## Verification

Run [check_inverse_trees.py](check_inverse_trees.py) with SymPy. It verifies the discriminant as a polynomial identity, the prime and valuation inputs, the real brackets, the fixed-point and sibling congruences and every factorization in the table. It also counts the roots of the first two iterates directly. The all-depth assertion uses the induction above.


## 6. Attaching independent inverse trees to a prescribed number field

The construction is not tied to rational starting values. This section solves a family of extension problems over **any prescribed totally real number field** \(K\). Write \(D\) for its normal closure, \(\Omega\) for its embeddings, \(G=\operatorname{Gal}(D/\mathbb Q)\). One may fix a further finite Galois extension \(B/\mathbb Q\) containing \(D\) in advance.

**Theorem.** There are rational numbers \(a\ne0,b\) and a primitive element \(u\) of \(K\) such that, with \(F=af+b\), the following hold simultaneously for every positive integer \(m\).

1. All roots of \(\prod_{\sigma\in\Omega}(F^{(m)}(X)-\sigma u)\) are real. This is an irreducible rational polynomial of degree \([K:\mathbb Q]9^m\).
2. Its splitting group is \(W_m^\Omega\rtimes G\), where \(W_m\) is the full \(m\)-stage alternating wreath product and \(G\) permutes the copies by its given action on \(\Omega\). The splitting field intersects \(B\) in exactly \(D\).
3. Starting with a particular embedding of \(K\) available in \(P\), every descendant of that embedding is accessible in \(P\). If \(D\subset P\), the whole splitting field is in \(P\).

For \(F=ag+b\) with a separately chosen \(a,b,u\), the rational polynomial is again irreducible. There are \([K:\mathbb Q]3^m\) real roots. Starting with one embedding in \(M\), all of its real descendants are in \(M\) by the actual real-trinomial rule. Over \(B\) the kernel fixing all the preceding levels of all the trees contains the product of \([K:\mathbb Q]9^{m-1}\) independent alternating groups. The exact costs from Section 1 hold starting with the whole field \(B\) in the algebraic lower bound, and with the chosen real copy of \(K\) for the upper bound on its own descendants. For the upper bound involving real choices, only the real copy is used.

In particular, starting with \(K=\mathbb Q\) and successively avoiding any previously constructed finite normal extensions gives pairwise independent totally real alternating extensions in \(P\). Even their full infinite towers can be made independent by choosing the first-level fields disjoint, as proved below. The theorem constructs new extensions above \(K\). It does not assume a way of obtaining \(K\) from the rationals.

### Selecting the local tests

Write \(h=f\) or \(g\) and \(J=A_9\) or \(S_9\), respectively. The generic polynomial \(h(X)-T\) has arithmetic group \(J\) by the specialization at \(t_h\) and the upper bounds proved above. It has the same geometric group. Indeed over algebraically closed constants it is still irreducible since the map has degree nine. The geometric group is transitive and normal, which suffices for \(A_9\). For \(g\), the eight critical points are simple with distinct critical values (at a critical point \(z\) the value is \(-512z/9\)), giving transpositions.

Choose two rational values \(y,z\) so the splitting fields of \(h(X)-y\) and \(h(X)-z\) have joint group \(J^2\) over \(B\). This is the usual [Hilbert irreducibility theorem](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=41), applied twice. Regularity gives the direct product with the fixed finite normal extension before each specialization. By [Chebotarev](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf#page=3), the following congruences are possible at arbitrarily large primes splitting completely in \(B\).

For each test row without a sibling in Section 3, take a distinct prime at which \(h(X)-y\) has the desired type. Take a residue root \(c\) there and prescribe \(a=1,\ b=c-y\) modulo that prime. Then \(F=ah+b\) fixes \(c\) and the factorization at \(c\) is the required one. For the test with a sibling, take a prime at which the types of \(h(X)-y\) and \(h(X)-z\) are the two types in the table, in order. Take two distinct roots \(c,d\) of the first and prescribe
\[
             a=(d-c)/(z-y),\qquad b=c-ay
\]
in the residue field, avoiding denominators and primes dividing \(z-y\). Thus \(F(c)=F(d)=c\) there, and \(F(X)-d\) has the required sibling type. All permutations requested really lie in \(J\), since the \(f\) rows are even.

Take \(a,b\) rational satisfying the prescriptions and close enough to \(1,0\) over the reals to retain the strict brackets of Section 2. At a further large prime \(\ell\) splitting completely in \(B\), take \(F\) integral with unit leading coefficient and separable derivative in reduction, avoiding the finite set of bad primes.

Choose \(u\in K\) by weak approximation. At all real embeddings put it in the interior of the corresponding bracket interval. At every place of \(K\) above each test prime require residue \(c\). At one place above \(\ell\) require valuation \(-1\), and at the others prescribe integral residues avoiding the critical values of the reduced \(F\). At a fixed prime of \(B\) above \(\ell\), exactly one conjugate \(\sigma u\) now has valuation \(-1\). This also proves primitivity, since two embeddings with the same image of \(u\) would, after translating by \(G\), contradict that uniqueness.

### Verifying the forest

For each tree separately over \(B\), all of Sections 2–4 apply verbatim to the chosen local tests, taking a prime above \(\ell\) appropriate to the chosen conjugate. In the \(f\) case the affine output change preserves the discriminant square since it multiplies the discriminant of \(f-(Y-b)/a\) by \(a^{16}\). Irreducibility of the rational product follows by transitivity of \(G\) on the starting conjugates. At level one, the tree splitting fields over \(B\) are pairwise distinct. The root of valuation \(-1/9\) forces ramification for one of them at a place where all others have separable integral reduction with unit leading coefficient, hence are unramified.

For clarity, let \(U\) be the group of a single tree through any finite depth over \(B\). Any nonsolvable quotient of \(U\) has the first-level group \(J\) as a quotient, induced by the original projection. Indeed a normal subgroup that acts nontrivially at the first level moves a vertex at every positive depth. Its commutator with a permutation supported on just one moved parent at the bottom, followed by a second commutator at that parent, gives a nontrivial element of the corresponding alternating factor. Normality gives all bottom alternating factors. The quotient of that bottom kernel by these factors is abelian. Apply induction to the projected normal subgroup on the preceding levels. At the first level every nontrivial normal subgroup of \(J\) has solvable quotient. This proves the assertion. In particular the only quotient isomorphic to \(J\) has the first-level kernel.

The intersection of two distinct tree splitting fields over \(B\) must therefore be solvable. Otherwise their common quotient would give the same first-level extension inside both, contrary to the ramification test. For \(f\) there is no nontrivial solvable quotient at all.

Here is why the pairwise assertion suffices even for many trees. In the joint group, the subgroup fixing tree \(j\) projects on tree \(i\ne j\) onto a subgroup containing the perfect residual of \(U_i\), the stable term of its derived series. Take successive commutators of these fixing subgroups over all \(j\ne i\). The result fixes every tree other than \(i\), and its projection still contains the perfect residual since that group is perfect. With a single tree nothing needs proving. Each perfect residual contains the independent bottom alternating groups, which are themselves perfect. For \(f\) the entire \(U_i\) is perfect. Thus we have the stated independent action.

For \(f\), let \(E\) be the splitting field over \(\mathbb Q\). It contains \(D\) by applying \(F^{(m)}\) to the roots. The oriented labelling gives an embedding into \(W_m^\Omega\rtimes G\), including for permutations exchanging trees. Independence over \(B\) gives \([EB:B]=|W_m|^{|\Omega|}\), so equality holds over \(D\) too, with \(E\cap B=D\). The claimed whole group follows by order. The sign and degree arguments at each vertex apply over \(B\) to the \(g\) construction as well.

All assertions about the infinite sequence are simultaneous. The choices at the finitely many initial primes do not depend on depth. For infinitely many totally real towers over \(\mathbb Q\), select the successive first-level fields avoiding the previous first levels. The intersection and commutator argument applies to any finite number of these trees at any finite depth.
