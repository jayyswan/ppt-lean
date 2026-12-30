# Ramification and the parameter of a real trinomial step

Research note for [MathOverflow 518307](https://mathoverflow.net/questions/518307) · 12 December 2026

Let $L=\mathbb R\cap\mathbb Q^{\mathrm{solv}}$. In a finite tower starting at $L$, allow field operations and real roots of $x^n+ax+b$ with coefficients in the field reached so far. For a step with $ab\ne0$ write

$$
x=(-b/a)z,\qquad z^n-tz+t=0,\qquad
t=b/(-b/a)^n,\qquad K=\mathbb Q(t),\quad D=[K:\mathbb Q].
$$

The degree $D$ measures only the normalized parameter. The scale $-b/a$ and all earlier steps may involve unrelated fields.

## 1. Results

**A bound for unrestricted degrees.** Let $E$ be the splitting field of a totally real irreducible rational $S_m$-polynomial, $m\ge5$. Write $e_p$ for the ramification index of $E$ at $p$. If a tower reaches any root, then one step with $ab\ne0$ satisfies

$$
\boxed{\quad
\prod_p p^{1-1/e_p}
\ \le\ |\operatorname{disc}K|^{1/D}\exp(2h(t))
\ \le\ D\exp(2D h(t)).
\quad}
$$

Here $h$ is absolute logarithmic Weil height and $\operatorname{disc}K$ is the field discriminant. There is no bound on $n$, $D$ or tower length. Auxiliary real equations of degrees below $m$ are allowed. Section 4 gives a stronger divisibility statement prime by prime. For the example below, the left side is greater than $2{,}933{,}226$.

Let $E$ be the splitting field of

$$
f(X)=X^5-35X^3+2X^2+97X+23.
$$

**Theorem A.** This is a totally real irreducible $S_5$-quintic. If a real tower reaches any root, it has a step of degree $n\ge10$ with $ab\ne0$ whose selected real factor over $K$ has splitting field containing $E$. At this step either $D$ is even or $n\ge32$. More precisely, if $D$ is odd, both of the following hold at that same step.

* Let $N$ be the even member of $\{n-1,n\}$ and $p=55441$. Either $p\mid n(n-1)$ or the multiplicative order of $p$ modulo $N$ is even.
* Let $P(X)=A_DX^D+\cdots+A_0$ be the primitive integral minimal polynomial of $t$. Then
  $$
  8\,603\,819\,876\,837=131\cdot199\cdot5953\cdot55441\ \mid\ A_0 A_D.
  $$

Thus trinomials through degree nine can be used freely. Trinomials of degrees 10 through 31 with odd-degree parameters still cannot reach a root. Real roots of equations of degree at most four can also be allowed at every stage. The second condition has **no bound on $n$**. The first also rules out, for instance, all even $n=55441^{2j+1}-1$ with $j\ge0$ when $D$ is odd. There is no assertion that degree 32 works.

**Theorem B.** Put $\Lambda(s)=\operatorname{lcm}(1,\ldots,s)$. For each $m\ge5$ and each finite cap $B\ge2$ there is a totally real irreducible $S_m$-polynomial over $\mathbb Q$ such that any tower reaching one root has a single step with $ab\ne0$ and $n\ge\max(10,m)$ satisfying either $n>B$ or both

$$
\Lambda(\lfloor m/2\rfloor)\mid D,\qquad
\Lambda(m)\mid D\,n(n-1).
$$

Auxiliary real equations of any degrees below $m$ are allowed. In particular this applies with the degree-eight supplement for $m\ge9$. The target may depend on $B$. For $m=5$ the first divisibility says $2\mid D$. Section 7 shows that this parity conclusion holds for a density-one family for each fixed cap.

Neither theorem excludes the arbitrary parameters available in $L$. These are necessary conditions for the unrestricted problem.

## 2. Selecting one step even when the coefficients depend on earlier roots

Here and below $E$ denotes the splitting field of a totally real irreducible rational polynomial of degree $m\ge5$ with group $S_m$. The following argument recalls the single-factor reduction and specifies why a real irreducible factor matters.

If a Galois extension with group $A_m$ or $S_m$ is contained in a finite compositum of Galois extensions of the same field, it is contained in one factor. For two factors, the two restriction kernels in the compositum commute since they are normal with trivial intersection. Their images in the target cannot both be nontrivial, since every nontrivial normal subgroup contains $A_m$. Induction proves the assertion.

Take the finitely many elements of $L$ needed in the construction, their joint solvable normal closure, and the square root of the target discriminant. Starting there, take successive normal closures over $\mathbb Q$ after the chosen roots. The last normal field $F$ before $E$ first appears satisfies $\operatorname{Gal}(EF/F)=A_m$. Indeed $E\cap F$ is normal and contains the discriminant field, and a final normal field containing one root contains $E$.

The step at which $E$ appears cannot be a binomial or a degenerate trinomial since its splitting group would be solvable. A step of degree below $m$ is impossible by the compositum observation applied to its conjugate splitting fields over $F$, since $(m-1)!<m!/2$. For a genuine trinomial let $J$ be the splitting field over $K$ of the **minimal polynomial of the real normalized root** $z$. As $K\subseteq F$, the next normal closure is contained in the compositum of $FJ$ and its rational conjugates. One contains $E$, so $FJ$ itself does by conjugation. Apply the observation again over $K$ to $EK\subseteq FJ$. Its group contains $A_m$, and $E$ is absent from $F$. Thus

$$
E\subseteq J,\qquad H=\operatorname{Gal}(J/K)\twoheadrightarrow
Q=\operatorname{Gal}(EK/K)\in\{A_m,S_m\}.
$$

Here $H$ acts faithfully and transitively on the $r$ distinct roots of that minimal polynomial. Complex conjugation $c$ lies in the kernel because $E$ is totally real. It fixes at least one and at most three letters by reality of the selected root and Rolle's theorem. As $r!\ge m!/2$, we have $r\ge m$, so $c\ne1$.

**Transpositions die in the quotient.** If $H$ contains a transposition, form the graph of all its conjugate edges. The generated normal subgroup is the product of the full symmetric groups on the connected components, by generation along paths. The components are transitively permuted. If the image of the product were nontrivial, it would contain $A_m$. Each component factor would have nontrivial image by conjugacy, and those images would be commuting normal subgroups of $A_m$ or $S_m$. Thus there could be only one component. Then $H=S_r$, whose only nonsolvable quotient is itself for $r\ge5$. This contradicts the nontrivial kernel containing $c$. The proof applies to any transposition in $H$.

**Why the selected degree is at least ten.** Suppose $5\le r\le9$. An imprimitive transitive group in this range is solvable, since both its block size and number of blocks are at most four. So $H$ is primitive. Choose a minimal nontrivial normal subgroup $U$ of $H$ contained in the kernel. It is transitive, as its orbits form a block system.

If $U$ is abelian it is regular and elementary abelian. The point stabilizer maps onto $Q$ by transitivity of $U$, and embeds in $\operatorname{Aut}(U)$ since it acts faithfully on the points $Ux$. In prime degree this is cyclic, and in degrees 8 and 9 the possible general linear groups have orders 168 and 48, neither divisible by five.

Otherwise $U$ is a direct product of isomorphic nonabelian simple groups. Each factor acts nontrivially, with orbits of equal size by normality in the transitive group $U$. Their size is at least five since smaller symmetric groups are solvable. Thus each factor is transitive. Its centralizer in the permutation group acts freely, as any commuting permutation fixing one point fixes all points. Consequently a second simple factor cannot fit in the centralizer, which has order at most $r$. So $U$ is simple. Its centralizer in $H$ is normal, hence trivial or transitive. In the transitive case $U$ itself would act freely, impossible by its order. Thus $H/U$ embeds in the solvable group $\operatorname{Out}(U)$ by [Schreier's theorem](https://publications.rwth-aachen.de/record/853660/files/853660.pdf#page=50), contradicting its quotient $Q$.

This small-degree argument is needed only to leave steps through degree nine unrestricted. The local tests themselves use just the transposition argument.

## 3. What the selected step can do locally

Fix a rational prime $p$, a place $w\mid p$ of $K$, and compatible embeddings into an algebraic closure of $\mathbb Q_p$. Write $k=K_w$, let $E_p$ denote the corresponding completion of $E$, and use the additive valuation $v$ on $k$. The field $E_pk$ lies in the splitting field of the selected factor over $k$.

**Unit case.** If $v(t)=0$, the extension $E_pk/k$ is unramified, even at $p=2$. In fact the reduction of $Z^n-tZ+t$ has at most one multiple root and its multiplicity is at most two. A common zero of the polynomial and its derivative must satisfy $(n-1)Z=n$, by eliminating $Z^n$. If $p$ divides $n$ or $n-1$ there is no common zero, since zero is not a root. Otherwise $p$ is odd, and the second derivative is nonzero there. All roots are integral. Inertia preserves their residues and can at most exchange two roots. On the selected factor this gives the identity or a transposition, both trivial in $Q$ by Section 2.

**Nonunit case.** Set $s=n$ if $v(t)>0$ and $s=n-1$ if $v(t)<0$. When $p\nmid s$ the full local splitting field lies in

$$
k(\mu_s,\gamma),\qquad
\gamma^s=-t\ \text{if }v(t)>0,\qquad
\gamma^s=t\ \text{if }v(t)<0 .
$$

For positive valuation substitute $Z=\gamma Y$ to obtain $Y^n+\gamma Y-1=0$. All roots lift from the distinct $n$th roots of unity. For negative valuation the equation becomes $Y^n-Y+1/\gamma=0$, with distinct reductions zero and the $(n-1)$st roots of unity. Both claims follow from Hensel's lemma. Adjoining $\mu_s$ is unramified and the extension after that is cyclic of degree dividing $s$, by the action on $\gamma$. In particular inertia has order dividing $s$ on $E_pk/k$.

These local arguments use only the usual [unramified extension and inertia facts](https://www.math.columbia.edu/~chaoli/docs/ClassFieldTheory.html). They apply to the same selected parameter at every prime.

## 4. Consequences without a bound on the degree of the trinomial

Let $e_p$ be the ramification index of $E_p/\mathbb Q_p$. If $t$ is a unit at $w$, multiplicativity of ramification indices in $E_pk$ gives

$$
e_p\mid e(w/p).
$$

If $p\nmid A_0 A_D$, both $t$ and $1/t$ are integral at every place over $p$, by their polynomial equations. Summing local degrees yields

$$
\prod_{p:\ e_p\nmid D}p\ \mid\ A_0 A_D.
$$

For example, a parameter that is an algebraic unit forces every $e_p$ to divide $D$. More precisely $EK/K$ must then be unramified at all finite places. If $p\nmid n(n-1)$, the nonunit computation and the unit case together give $e_p\mid e(w/p)n(n-1)$ for each $w$, hence $e_p\mid Dn(n-1)$.

### A height bound that also applies when $D$ is even

Let $P$ be the primitive integral minimal polynomial from Section 1 and put $\Delta_K=|\operatorname{disc}K|$. We claim

$$
\boxed{\qquad \prod_{p}p^{D-\lfloor D/e_p\rfloor}\ \mid\ \Delta_K A_0 A_D.\qquad}
$$

Fix $p$. For $w\mid p$ write $e_w,f_w$ for the ramification index and residue degree, and normalize $\operatorname{ord}_w$ to have integer values with $\operatorname{ord}_w(p)=e_w$. We have

$$
v_p(\Delta_K)\ge \sum_{w\mid p}(e_w-1)f_w,\qquad
v_p(A_0 A_D)=\sum_{w\mid p} f_w|\operatorname{ord}_w(t)|.
$$

The first bound follows by reducing the integral trace pairing modulo $p$. Its radical contains every nilpotent of $\mathcal O_K/p\mathcal O_K$, since multiplication by a nilpotent has trace zero. The quotient by the nilradical has dimension $\sum f_w$. Thus the trace matrix has corank at least $D-\sum f_w$, giving the bound on its determinant.

For the second identity, the maximum $p$-adic coefficient norm of $P$ is one by primitivity. This norm is multiplicative by scaling to integral polynomials with nonzero reductions. Factoring $P$ over $\overline{\mathbb Q}_p$ therefore gives $v_p(A_D)$ as the sum of the negative parts $\max(0,-v_p(t_i))$ over the conjugates $t_i$, with $v_p(p)=1$. Applying this to the reciprocal polynomial gives the positive parts for $A_0$. Each $w$ contributes $e_w f_w$ conjugates of valuation $\operatorname{ord}_w(t)/e_w$.

Adding the two estimates gives at least $D-\sum_{w:\,\operatorname{ord}_w(t)=0} f_w$ at this prime. For every summand left over, $e_p\mid e_w$ by the unit case. The sum is at most $\lfloor D/e_p\rfloor$. This proves the divisibility.

To pass to heights let $M(P)=|A_D|\prod_i\max(1,|t_i|)=\exp(Dh(t))$, now using complex conjugates. Both $|A_0|$ and $|A_D|$ are bounded by $M(P)$. Also

$$
\Delta_K\le |\operatorname{disc}P|\le D^D M(P)^{2D-2}.
$$

For the first inequality use the integral lattice with basis $1$ and
$A_D t^j+A_{D-1}t^{j-1}+\cdots+A_{D-j+1}t$ for $1\le j<D$. These elements are integral at all finite places. Where $t$ has negative valuation, use $P(t)=0$ to rewrite each as a sum of nonpositive powers with integral coefficients. The determinant relative to the power basis is $A_D^{D-1}$, so its lattice discriminant is $\operatorname{disc}P$. The second inequality is [Mahler's bound](https://ems.press/content/book-chapter-files/27425?nt=1#page=2), obtained by bounding each row of the Vandermonde determinant by $\sqrt D\max(1,|t_i|)^{D-1}$ in Euclidean norm. Taking $D$th roots now proves the bound in Section 1.

**Finiteness with unbounded degrees.** Fix $m$. Impose either of the following restrictions on the normalized parameters of steps with $n\ge\max(10,m)$ and $ab\ne0$.

1. The heights $h(t)$ and the root discriminants $\Delta_K^{1/D}$ are bounded.
2. There is a fixed finite set of rational primes $S$ such that each $K$ is unramified outside $S$ and $t$ is a unit at all places outside $S$.

Under either restriction, only finitely many distinct totally real $S_m$ splitting fields can be reached by obtaining a root. There is no bound on $n$, $D$ or tower length. Indeed, in case 1 each ramified target prime $p$ contributes at least $\sqrt p$ to the bounded product in Section 1. In case 2 the divisibility above puts every such prime in $S$. Apply [Hermite–Minkowski finiteness for fixed degree and ramification set](https://janschuetz.perso.math.cnrs.fr/lehre/ANT.pdf#page=125) to the degree-$m!$ fields $E$.

### A cyclicity test

Suppose $E_p/\mathbb Q_p$ has group $C_2\times C_2$ and ramification index two. Suppose $D$ is odd and $p\nmid n(n-1)$. Choose $w$ of odd local degree, which exists since the local degrees sum to $D$. The extension $E_pk/k$ still has group $C_2\times C_2$ by coprimality, and is ramified since $e(w/p)$ is odd. Hence $t$ is a nonunit and the integer $s$ in Section 3 is even, so $s=N$.

If the order of $p$ modulo $N$ were odd, $k(\mu_N)/k$ would have odd degree, since over $\mathbb Q_p$ the unramified degree needed for these roots of unity is that order. The group $C_2\times C_2$ would persist over this field, but would be a quotient of a cyclic group by Section 3. This contradiction proves the test.

## 5. Verification of the quintic

At $-6,-5,-1,0,2,6$ the successive values of $f$ are

$$
-703,\quad 838,\quad -38,\quad 23,\quad -23,\quad 893.
$$

Modulo 13, $X^{169}-X$ has remainder $5X^3+6X^2+5X$ modulo $f$, relatively prime to $f$. This excludes factors of degrees one and two and proves irreducibility. The resultant with the derivative gives the squarefree discriminant

$$
\operatorname{disc}(f)=8\,603\,819\,876\,837=131\cdot199\cdot5953\cdot55441.
$$

Each displayed prime has inertia generated by a transposition. One way to see this is to note that a discriminant of valuation one gives a resultant matrix of corank exactly one modulo the prime, so the gcd with the derivative has degree one. As the primes exceed five there is a single double root and all other roots are simple. Inertia can only exchange the two roots in that residue class and must do so, since the square root of the discriminant generates a ramified extension. A transitive group of prime degree is primitive, so the graph of conjugates of this transposition is connected. The group is $S_5$.

At $p=55441$ the factorization is

$$
f(X)\equiv(X-56)^2(X-40452)(X^2+40564X+17024)\pmod p.
$$

The quadratic is irreducible, as its discriminant raised to $(p-1)/2$ is $-1$ modulo $p$. By Hensel factorization the splitting field is the compositum of an unramified quadratic from this factor and a ramified quadratic from the double root. Its group is $C_2\times C_2$. Now every even $N$ from 2 to 30 divides $55441^3-1$. Thus for $2\le n\le31$ the order in Section 4 is odd, which excludes odd $D$. The four inertia indices also give the stated divisibility of $A_0 A_D$.

The companion [Python checker](check_quintic.py) verifies the arithmetic with integer operations and no external packages.

## 6. Forcing many divisors on the same parameter

To prove Theorem B, for each maximal prime power $q=\ell^a\le\lfloor m/2\rfloor$ (one per prime $\ell$) choose a distinct prime $p>\max(B,m)$ with

$$
p\equiv1\pmod{\operatorname{lcm}(\Lambda(B),q)}.
$$

This uses [Dirichlet's theorem](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf). Prescribe a local degree-$m$ polynomial with splitting group $C_q\times C_q$ and ramification index $q$. Take the product of $X^q-p$, a monic lift of an irreducible degree-$q$ polynomial over $\mathbb F_p$, and $m-2q$ distinct linear factors. The first extension is totally ramified cyclic because $\mu_q\subset\mathbb Q_p$, and the second is unramified cyclic. They are disjoint.

At separate primes $p>\max(B,m)$ prescribe inertia of order $q$ for each maximal prime power $q\le m$, using $p\equiv1\bmod q$, $X^q-p$ and distinct linear factors to fill the degree.

All these conditions are simultaneously realizable. At three further large primes prescribe separable reduction types $(m)$, $(m-1,1)$ and $(2,1,\ldots,1)$, and over the reals prescribe $m$ distinct real roots. Weak approximation on the coefficients suffices. A sufficiently close perturbation of each separable local polynomial has one root near each old root in its splitting field, by Hensel's lemma. The matching is Galois equivariant, so the local permutation groups and inertia actions are preserved. The three reduction types force transitivity, double transitivity and then the full symmetric group by conjugating the transposition.

Now suppose the step from Section 2 has $n\le B$. At a prime from the first list, for every $w$ the group of $E_pk/k$ is cyclic. For a unit this follows from unramifiedness. For a nonunit it follows from Section 3 since $\mu_s\subseteq\mathbb Q_p$. A cyclic subgroup of $C_q\times C_q$ has index divisible by $q$. This index is $[E_p\cap k:\mathbb Q_p]$, which divides $[k:\mathbb Q_p]$. Summing over $w$ gives $q\mid D$.

At the second list of primes, Section 4 gives $q\mid Dn(n-1)$. All these conditions apply simultaneously to one step, proving Theorem B. The same construction can also accommodate finitely many additional local prescriptions at other primes.

## 7. How often the parity obstruction occurs

Fix $m\ge5$ and $B\ge2$. Order monic integral polynomials $X^m+\sum_{j=0}^{m-1}a_jX^j$ by the boxes $|a_j|\le H^{m-j}$. Among totally real $S_m$-polynomials in these boxes, the fraction for which every successful tower has a step of degree at least ten with **even $D$ or $n>B$** tends to one as $H\to\infty$.

Indeed, at a prime $p>\max(B,m)$ congruent to one modulo $\Lambda(B)$, require a double linear root, one irreducible quadratic and $m-4$ further distinct simple linear roots modulo $p$. Of the lifts modulo $p^2$, require that evaluation at an integer lift of the double root be nonzero modulo $p^2$. The fraction of monic polynomials modulo $p^2$ satisfying this is

$$
\delta_p=
\frac{p\binom{p-1}{m-4}(p^2-p)}{2p^m}
\left(1-\frac1p\right)
\sim \frac{1}{2(m-4)!\,p}.
$$

The evaluation condition has the stated fraction by varying the constant term. The lifted quadratic at the double root becomes Eisenstein after translation, and the irreducible quadratic gives an unramified quadratic. Hence Section 4 applies. Existence of even one such prime suffices for every $n\le B$.

For any finite list of these primes, the fraction avoiding all the events tends to $\prod_p(1-\delta_p)$ by the Chinese remainder theorem and equidistribution of the coefficient boxes modulo a fixed modulus. This product can be made arbitrarily small since [the reciprocal primes in this progression have divergent sum](https://kskedlaya.org/ant/chapter-5.html). No uniform estimate as the modulus grows is needed.

Finally the totally real $S_m$ subset has positive lower density. The scaled variables $a_j/H^{m-j}$ can be restricted to a fixed open box inside $(-1,1)^m$ giving distinct real roots, by starting with a monic polynomial whose roots are distinct and very close to zero and rescaling $X=HY$. Impose the three fixed reduction types from Section 6 in this smaller box. These congruences retain a positive proportion. Conditioning on this subset of interest therefore preserves the zero density of the exceptions.

**A density-one consequence with no cap.** Fix any integer $R\ge1$. For a proportion tending to one of these targets, every successful tower has a step of degree at least ten where either $D$ is even or $A_0 A_D$ has at least $R$ distinct prime divisors. The primes may vary with the parameter. In fact the degree-cap and prime-divisor conclusions hold at the same step.

To see this, take $R$ disjoint finite lists of the test primes, each with avoidance probability less than $\varepsilon/R$ in the limit. This is possible by divergence after any finite set is removed. By the union bound, with limiting lower probability at least $1-\varepsilon$ there is a hit in each list. Let $\varepsilon$ tend to zero and condition as above. All the hit primes have $e_p=2$, so if $D$ is odd Section 4 forces every one of them into $A_0 A_D$, irrespective of $n$. Even one hit excludes $n\le B$ for odd $D$.

The order of quantifiers is essential. The cap and $R$ are fixed first. The assertion does not give one polynomial for which all degrees are excluded with odd-degree parameters. Even a parity obstruction at every degree would still allow the even-degree parameters already available in $L$.
