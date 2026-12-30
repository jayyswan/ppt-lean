# One round of trinomials versus two

Let $T$ be the field generated over $\mathbb Q$ by all complex roots of all nonzero rational trinomials $AX^n+BX^r+C$. A round permits the field operations and adjoining any number of roots, with all coefficients taken from the field at the start of that round.

> **An explicit separation.** Let $\alpha$ be the unique real root of $X^{27}+2X^9-1$ and take the real cube root $\beta=(1+\alpha)^{1/3}$. Then $\beta$ has degree 81 and does not belong to $T$. In particular it takes exactly two rounds to obtain $\beta$.

Equivalently, the irreducible polynomial below has no root in $T$. This gives a negative answer to [MathOverflow 214693](https://mathoverflow.net/questions/214693).

$$ (X^3-1)^{27}+2(X^3-1)^9-1. $$

The proof uses an identity for wild inertia at three. On all rational trinomial roots simultaneously, cubes of elements of a certain subgroup commute. On the conjugates of $\beta$ they do not. Pages 2–4 prove the local estimate. Pages 5–6 give the explicit computation.

## A separate consequence for the real tower

In [MathOverflow 518307](https://mathoverflow.net/questions/518307), the starting field $L$ consists of real algebraic numbers with solvable normal closure. For a step $x^n+ax+b=0$ with $ab\ne0$, write $t=b/(-b/a)^n$. Then $z=x/(-b/a)$ satisfies $z^n=t(z-1)$.

> **Parameter theorem.** For each $m\ge18$ there is a totally real irreducible rational polynomial of degree $m$ with group $S_m$ such that reaching even one root forces a single trinomial step of degree at least $m$ whose parameter field $K=\mathbb Q(t)$ satisfies the following conditions simultaneously. For every odd prime $p$ with $2p^2\le m$, put $B=\lfloor m/p^2\rfloor$. Then $p^{B-1}$ divides every ramification index of $K$ above $p$, and hence divides its degree.

This remains true with complex roots, arbitrary tower length and all polynomial steps of degrees below $m$ allowed. Pages 7–9 also give a restriction on the normal closure of $K$. Neither result settles the unrestricted real question. The explicit number $\beta$ already lies in $L$ by solvability of cubics, radicals and their conjugates.

# From three monomials to small roots

Let $p$ be odd and let $K$ be a finite extension of $\mathbb Q_p$. Normalize the valuation by $v(p)=1$ and extend it to an algebraic closure. Absolute wild inertia is a pro-$p$ group acting trivially on the residue field. We bound its action on the distinct roots of a trinomial over $K$.

> **Local claim.** In the coprime case, wild inertia elements fixing the binomial roots specified on page 3 act with order dividing $p$. On restricting wild inertia to elements fixing all roots of unity, its image therefore has a normal subgroup of exponent dividing $p$ with cyclic quotient.

## 1. Reduce the exponents

Binomials have metabelian splitting group. After adjoining the requisite roots of unity, one radical suffices and the remaining Galois group is abelian. Thus we may assume all three coefficients are nonzero and $0<r<n$. Divide by the leading coefficient to obtain $x^n+ax^r+b=0$.

First suppose $\gcd(n,r)=1$. Set $z=-ax^r/b$. Then

$$ z^n=t(z-1)^r,\qquad t=(-a/b)^n b^r. $$

The two equations have the same splitting field. Indeed, $x^r=-bz/a$ and $x^n=b(z-1)$ are compatible for every such $z$ and recover $x$ by Bezout's identity. If the exponents have gcd $g>1$, first solve the coprime equation in $x^g$ and then take radicals.

## 2. Separate the valuation cases

For $v(t)=0$ both $z$ and $z-1$ are units. In the reduction, multiple roots must be zeros of $(n-r)z-n$ by the logarithmic derivative. This linear polynomial is not identically zero since $n,r$ are coprime. If a multiple root exists, it has multiplicity two since the logarithmic derivative has a simple zero there and $p$ is odd. Thus each residue class contains at most two distinct roots, so wild inertia acts trivially.

Otherwise every root lies in one of the following cases, by taking valuations. The indicated change of variable gives $y^N=c(1-y)^u$ with $v(y)>0$.

| Condition | $y$ | $N$ | $c$ | $u$ |
| --- | --- | --- | --- | --- |
| $v(z)>0$ | $z$ | $n$ | $(-1)^r t$ | $r$ |
| $v(z-1)>0$ | $1-z$ | $r$ | $(-1)^r/t$ | $n$ |
| $v(z)<0$ | $1/z$ | $n-r$ | $1/t$ | $-r$ |

In each row $\gcd(N,u)=1$ and $s=v(y)=v(c)/N>0$. The rows are Galois invariant, so we may treat them separately.

# Discs centered at binomial roots

Fix a row of the table. Put $a=v_p(N)$, now using $a$ only for this integer. For $h>0$ define

$$ \psi(h)=\min_{0\le i\le a}\{a-i+p^i h\},\qquad h_i=1/(p^{i-1}(p-1))\quad(i\ge1). $$

For $v(w)=h$ we have $v((1+w)^N-1)\ge\psi(h)$, with equality except possibly at $h_1,\ldots,h_a$. Indeed, the coefficient of $w^j$ has valuation at least $a-v_p(j)$ by the binomial identity with factor $N/j$, and at least zero. At $j=p^i$ for $0\le i\le a$ the bound is exact since the factors $(N-d)/d$ for $1\le d<p^i$ are units.

Every other exponent $j$ contributes a term of strictly higher valuation than the term with exponent $p^i$ for $i$ the smaller of $v_p(j)$ and $a$. The lines for adjacent indices $i-1,i$ in the minimum meet at $h_i$, and these values strictly decrease as $i$ increases. Thus away from the indicated breakpoints the minimum is attained at a unique exponent.

## 3. Choose the radius

Take $\rho>0$ just below the unique solution of $\psi(h)=s$. Choose it off the breakpoints, with none strictly between it and the solution. Write $k$ for the unique minimizing index at $\rho$. For $k\ge2$ we will use

$$ \rho>h_{k+1}\ \ (k<a),\qquad s\le\psi(h_k)=a-k+1+1/(p-1). $$

For each $\beta^N=c$ take the closed disc $v(y/\beta-1)\ge\rho$. Each such disc contains exactly $p^k$ roots counted with multiplicity of our equation and also of $y^N=c$.

**Proof of the count.** Choose $D$ of valuation $\rho$, taking $\rho$ rational. Substitute $y=\beta(1+DX)$ and divide by $c$. In $(1+DX)^N-1$ the unique coefficient of smallest valuation has degree $p^k$ and valuation $\psi(\rho)<s$. Replacing the constant $1$ being subtracted by $(1-y)^u$ changes coefficients only in valuations at least $s$. For negative $u$, clear the denominator first, obtaining $(1+DX)^N(1-y)^{-u}-1$ with the same estimate.

After scaling to minimum valuation zero, the reduction has degree $p^k$. This counts integral roots with multiplicity, as seen by factoring into linear factors and scaling each to minimum valuation zero. A nonintegral root contributes a constant on reduction. Distinct discs are disjoint, so there are $N/p^k$ discs. They cover all small roots since scaling $y=\beta X$ in the original equation gives reduction $X^N-1$ after clearing denominators, hence exactly $N$ integral roots in this coordinate.

# Why the exponent drops to p

Fix a wild inertia element $\sigma$ preserving each disc. On a stable set with just one distance between distinct points it acts by translation on residue labels. Indeed, take a difference $\delta$ of minimum valuation and label $y$ by the residue of $(y-y_0)/\delta$ for a reference root $y_0$. For every nonzero algebraic $\delta$, the residue of $\sigma(\delta)/\delta$ is one, since this is a finite character of a pro-$p$ group into the multiplicative residue group. Thus the labels translate. For $k=0,1$ the order divides $p$ directly by the disc size.

## 4. The only case with two distances

Suppose $k\ge2$. For two distinct roots in the disc put $h=v(y'/y-1)$. Dividing their equations gives $v((y'/y)^N-1)=s+h$, since $p$ does not divide $u$. Thus $\psi(h)-h\le s$ with equality off the breakpoints. This function increases strictly up to $h_1$ and is then constant. At $h_{k-1}$ its value is $\psi(h_k)+1-h_{k-1}>s$ by the choice of radius. Hence $h<h_{k-1}$.

Only the breakpoint $d=h_k$ and at most one ordinary solution are possible. If both occur the ordinary solution $b$ exceeds $d$ by monotonicity. On this interval the slope of $\psi(h)-h$ is $p^{k-1}-1$, so

$$ 0<b-d=(s-\psi(d)+d)/(p^{k-1}-1)\le d/(p^{k-1}-1)<d. $$

## 5. Cancellation cannot create an intermediate distance

Write $q=\sigma(y)/y$ and put $R(x)=((1-yx)/(1-y))^u$. For $v(x-1)\ge d$, working modulo errors of valuation strictly greater than $s+b$ gives $R(x)\equiv 1-uy(x-1)/(1-y)$. Since $2d>b$, this formula makes $R$ multiplicative to that precision. It is valid for negative $u$ too, by the integral binomial series.

Both $q$ and $\sigma^2(y)/y$ satisfy $x^N=R(x)$. Consequently $e=\sigma(q)/q=(\sigma^2(y)/y)/q^2$ satisfies $e^N\equiv R(e)$ to that precision. Wild inertia gives $v(e-1)>d$ by applying the residue character observation to $q-1$ if $q\ne1$. If this valuation were $h<b$, then $v(e^N-1)=\psi(h)<s+h=v(R(e)-1)$, a contradiction.

Hence $\sigma(e)\equiv e$ modulo valuation $>b$, so $\sigma^j(q)\equiv qe^j$ at this precision. Multiplying the $p$ conjugate ratios gives

$$ \sigma^p(y)/y\equiv q^p e^{p(p-1)/2}\equiv1, $$

since $p$ is odd and $\min(pd,1+d)>b$. No distinct root is that close. This proves the exponent assertion.

# From wild inertia to two cubic characters

## 6. Two subgroups with different roles

Let $P$ be absolute wild inertia over $\mathbb Q_p$, and $V$ its subgroup fixing all roots of unity. For a finite extension $K$ of $\mathbb Q_p$, the group $V\cap G_K$ is inside wild inertia over $K$, where $G_K$ is its absolute Galois group. On the binomial centers in a row of page 2 it acts by a cyclic group, multiplying by $N$-th roots of unity. Only one row can contribute, since $n,r,n-r$ are pairwise coprime and the image is a $p$-group. The kernel fixes all discs, so page 4 proves the local claim.

Let $R$ now denote the subgroup of $V$ fixing every radical of every nonzero element of $\mathbb Q_p$. If $\sigma,\tau\in R$, then $\sigma^p,\tau^p$ commute on all trinomial roots over $\mathbb Q_p$. Indeed, on each root $x$ they fix $x^g$ for the common exponent divisor $g$ by the coprime claim. They multiply $x$ by roots of unity which both fix. Binomials are immediate.

## 7. Detecting a radical over an unramified field

Let $D/\mathbb Q_p$ be finite unramified. For $a\in D^*$ write $\lambda_a$ for the character of $V$ defined by $\sigma(a^{1/p})/a^{1/p}$, identifying the $p$-th roots of unity with the additive group of $\mathbb F_p$.

**Injectivity.** If $a$ is not a $p$-th power in $D$, a $p$-th root has degree $p$ there. Indeed a smaller degree would give a $p$-th power for a coprime power of $a$ by taking norms. Wild inertia therefore acts nontrivially on the radical over $D(\mu_p)$, since $D(\mu_p)/D$ is totally tamely ramified and the splitting group over $D$ is the full affine group of degree $p$ with nontrivial commutator the translations. More explicitly, inertia maps onto the multipliers and is normal, so contains all translations by conjugation. Its wild subgroup maps onto them.

If $V$ acted trivially, this translation action of $P$ would factor through the cyclotomic character, on which $G_D$ acts by trivial conjugation. But conjugation by a nonidentity multiplier acts nontrivially. This proves injectivity modulo $p$-th powers.

## 8. Removing the rational radicals

Choose a Frobenius lift $F$ acting trivially on all $p$-power roots of unity, possible by total ramification of the cyclotomic extensions. Then $[F,V]\subseteq R$. Indeed both act by translations on $p$-power radicals of rational local elements, and wild inertia already fixes their prime-to-$p$ radicals by tameness. Thus if $\lambda_a$ vanishes on $R$, conjugating by $F$ shows $\lambda_{F(a)}=\lambda_a$ on $V$, so $F(a)/a$ is a $p$-th power in $D$.

# The degree-81 example

## 9. A calculation modulo nine

Take $p=3$, let $\theta=\alpha^9$ and $D=\mathbb Q_3(\theta)$. The polynomial $X^3+2X-1$ has no root modulo three, so $D$ is unramified cubic. For a unit $a$ set $l(a)=(a^{26}-1)/3$ reduced in the residue field. This additive character of the multiplicative unit group kills cubes and commutes with Frobenius. By page 5, if $\lambda_a$ vanishes on $R$ then $l(a)$ belongs to $\mathbb F_3$.

Reducing powers via $\theta^3=1-2\theta$ gives the following congruences modulo nine.

$$ \theta^{26}\equiv1+6\theta,\qquad (1+\theta)^{26}\equiv7+6\theta+3\theta^2. $$

Thus $l(\theta)$ and $l(1+\theta)$ are independent modulo constants. The two cubic characters on $R$ are independent, by applying the criterion to products of powers.

## 10. The permutation group on the 27 roots over D

Let $\zeta$ be a primitive ninth root of unity. Over the nine values $\zeta^i\alpha$ take the three cube roots of $1+\zeta^i\alpha$. Since $R$ fixes roots of unity, its image lies in $W=C_3^9\rtimes C_9$, with the last factor rotating the nine blocks. Its shift modulo three is $\lambda_\theta$, identifying $\zeta^3$ with one. The sum of the nine internal shifts is $\lambda_{1+\theta}$, since the product of one chosen cube root from each block cubes to $1+\theta$.

These two coordinates generate all homomorphisms from $W$ to $C_3$, as all base coordinates are conjugate. The image is therefore $W$ itself. Otherwise it lies in a maximal subgroup of the finite 3-group, which is normal of index three, contradicting independence.

If $s$ is the shift and $a$ a rotation of order three in one block, $s^3$ and $(as)^3$ do not commute. Indeed $(as)^3$ is a rotation in three consecutive blocks followed by $s^3$, and shifting that support by three changes it. This contradicts the identity on page 5 if all the roots lie in $T$.

**Degree and conclusion.** The 27 roots form one orbit over $D$. The three conjugate sets are disjoint since each root recovers $\theta=(\beta^3-1)^9$. The local degree is therefore 81, proving irreducibility also over the rationals. Fixing an embedding of the algebraic numbers into an algebraic closure of $\mathbb Q_3$ lets the local group act on $T$. As $T$ is normal, even one root in $T$ would put all the roots there. Finally $X^3+2X-1$ is strictly increasing with one positive real root, so the real choices on page 1 are unique.

# Finding the decisive trinomial

Let $E$ be the splitting field of an irreducible degree-$m$ polynomial with group $S_m$ over $\mathbb Q$, for $m\ge5$. Suppose a finite tower over $L$ acquires one root of the defining irreducible degree-$m$ polynomial. Allow arbitrary polynomial steps of degree less than $m$ in addition to the trinomial steps. We prove the following without any assumption on how the parameters were formed.

> **Single-factor lemma.** Some step with $n\ge m$ and $ab\ne0$ has the following property. Over $K=\mathbb Q(t)$, the splitting field of the minimal polynomial of its chosen normalized root $z$ contains $E$. Moreover the normal closure of $K$ over $\mathbb Q$ does not contain $E$.

## 11. A compositum observation

If a Galois extension with group $A_m$ or $S_m$ lies inside a finite compositum of Galois extensions of the same base, it lies in one factor. For two factors, the kernels of restriction to them commute because they are normal with trivial intersection. Their images in the target group cannot both be nontrivial, since every nontrivial normal subgroup contains the nonabelian simple group $A_m$. Apply induction for more factors.

## 12. Stop at the first normal closure containing the target

Only finitely many elements of $L$ are needed in the construction and the expression for the final root. Start with their finite solvable normal closure, adding the square root of the target discriminant. At each stage take the normal closure over $\mathbb Q$ of the field constructed so far, retaining the initial normal field. Let $F$ be the last such normal closure before $E$ first occurs. It exists since the final normal closure contains $E$. We have $\operatorname{Gal}(EF/F)=A_m$ by simplicity and the discriminant choice.

The next normal closure is contained in the compositum over $F$ of the splitting fields of the step equation and its rational conjugates. By Section 11 one contains $E$. Conjugating back preserves both $F$ and $E$, so the original splitting field over $F$ contains $E$. A degree below $m$ is impossible by the group order $m!/2>(m-1)!$, and a binomial is impossible by solvability.

For this trinomial $K\subseteq F$. Let $J$ be the splitting field over $K$ of the minimal polynomial of $z$. In the preceding argument one may use $FJ$ and its conjugates, since $FJ$ is Galois over $F$ and contains the chosen root after rescaling. Hence $E\subseteq FJ$. Apply Section 11 over $K$ to $EK$, whose group contains $A_m$. Since $E$ is absent from $F$, it lies in $J$. The normal closure of $K$ is contained in $F$, proving the lemma.

# Many independent local radicals

Fix $m\ge18$. For each odd prime $p$ with $2p^2\le m$ let $B=\lfloor m/p^2\rfloor$. We construct a single totally real $S_m$ target with a prescribed action at each of these primes.

## 13. A local polynomial of degree m

Let $D/\mathbb Q_p$ be unramified of degree $B$. Choose an integral element $c$ whose residue generates a [normal basis](https://www.maths.tcd.ie/pub/Maths/Courseware/FiniteFields/GF.pdf#page=83) over $\mathbb F_p$. Write $c_i$ for its $B$ Frobenius conjugates and put $u_i=1+pc_i$. Take the polynomial

$$ \prod_{i=1}^B (X^{p^2}-u_i) $$

and append $m-Bp^2$ distinct linear factors over $\mathbb Q_p$, avoiding the existing roots. The product is defined over $\mathbb Q_p$ and separable.

The $u_i$ are independent modulo $p$-th powers in $D$. Indeed, a product with exponents $a_i$ is congruent to $1+p\sum a_i c_i$ modulo $p^2$. If it is a $p$-th power, the element being powered reduces to one, so its $p$-th power is one modulo $p^2$. The basis property forces every $a_i$ to vanish modulo $p$.

By Section 7 the characters $\lambda_{u_i}$ on $V$ are independent. The image of $V$ on the roots is therefore the full group $A=(C_{p^2})^B$ of independent translations. Indeed it lies in this group, as $V$ fixes $D$ and all roots of unity. Reduction modulo $p$ gives the independent characters. Surjectivity modulo $p$ implies surjectivity on $A$, since lifts of a basis have unit determinant modulo $p^2$.

## 14. Realizing all these actions at once

Weak approximation gives a monic rational polynomial close to each of these local polynomials, and close over the reals to a polynomial with $m$ distinct real roots. At three more primes larger than $m$ prescribe squarefree reductions with factor degrees $(m)$, $(m-1,1)$ and $(2,1,\ldots,1)$. Irreducible polynomials of the required degrees exist over finite fields.

Sufficiently close local approximations preserve the Galois action. In the original local splitting field, Hensel's lemma gives a unique nearby root in each of a family of disjoint balls of equal small radius, so the matching is equivariant. Over the reals the roots stay distinct and real. The additional primes give transitivity, a cycle fixing just one letter and a transposition by Frobenius. Thus the group is doubly transitive and contains every transposition. It is $S_m$.

# What the parameter field must contain

## 15. A bound at every completion

Take the field $K$ of the single step on page 7 for the target on page 8. Choose any place $w$ of $K$ above $p$ and an embedding giving that place. Put $U=G_{K_w}$ inside the absolute local group over $\mathbb Q_p$. Let $H$ be the image of $V\cap U$ in $A$. The local target is contained, after base change, in the splitting field of $z^n-tz+t$ over $K_w$.

By the local claim, $H$ has a normal subgroup of exponent dividing $p$ with cyclic quotient. As $H$ is abelian, multiplication by $p$ factors through that quotient. Hence $pH$ is cyclic and has order at most $p$. The image of $H$ in $A/pA$ therefore has dimension at most one, since multiplication by $p$ identifies $A/pA$ with $pA$.

Writing $I$ for absolute inertia and using normality of $V$ in $I$ gives

$$ p^{B-1}\mid [A:H]\mid[V:V\cap U]\mid[I:I\cap U]=e(w/p). $$

The first index comparison follows by taking images. The last equality is the [local inertia index formula](https://www.math.columbia.edu/~chaoli/docs/ClassFieldTheory.html), or follows by taking a finite Galois closure and dividing its two inertia orders. Summing local degrees proves the assertion for $[K:\mathbb Q]$. The same $K$ works at every indicated prime.

## 16. Frobenius on the normal closure

Let $N$ be the normal closure of $K$ and take a completion above $w$. The kernel of the action of $V$ on that completion has image in $A/pA$ contained in the line or zero space just found. Its image $J$ is stable under local conjugation. Thus $(A/pA)/J$ is a quotient of the image of $V$ on the completion. Frobenius fixing the $p$-power roots of unity acts by cyclic shift on the original $B$ coordinates, by the construction on page 8.

For $B\ge3$ this shift still has order $B$ on the quotient. Indeed the difference between a nonidentity shift and any scalar has rank at least $B-\gcd(B,i)\ge2$ for shift by $i$. Consequently $B$ divides the order of the normal closure group and even the residue degree of the completion of $N$, since inertia acts by scalars on this quotient.

**Consequence.** Taking $m=9q$ for arbitrary primes $q\ge5$ excludes parameter families whose normal closure groups have orders supported on any fixed finite set of primes, even with unbounded degrees and derived lengths. For $q=5$ it also excludes supersolvable normal closures. A normal series with cyclic prime factors would induce a full invariant flag on this elementary abelian section. A triangular matrix over $\mathbb F_3$ cannot have order five.

# Every successive round enlarges the field

Put $T_0=\mathbb Q$ and form $T_{j+1}$ by adjoining all roots of all trinomials over $T_j$. Every inclusion is strict. This holds with complex or only real roots allowed, and even with the restriction $r=1$.

## 17. Four derived steps per round after fixing roots of unity

Use $p=3$ and the group $V$ of page 5. For one coprime trinomial the subgroup of $V$ fixing its coefficients acts on the binomial centers through a cyclic group. The kernel acts inside the discs with derived length at most two. Indeed the labels at the smallest valuation of differences translate as on page 4. Each equal-label class has at most one distance left, so the next kernel acts by translations too. For $k\le1$ a 3-subgroup on at most three letters is cyclic.

Thus the coprime action has derived length at most three. Taking radicals for a common exponent divisor adds at most one because $V$ fixes all roots of unity. Write $V^{(i)}$ for the iterated commutator groups starting at $V$. By induction $V^{(4j)}$ fixes $T_j$ pointwise. Indeed the coefficients in each next equation generate a finite extension of $\mathbb Q_3$ fixed by this subgroup, so four more commutators suffice for all the equations simultaneously.

## 18. Why a plateau is impossible

Let $C$ be the closure of the union inside an algebraic closure of $\mathbb Q_3$. It contains $\mathbb Q_3$ and the cube roots of unity, even in the real version. Indeed, approximate $-3$ 3-adically by positive rationals and take square roots, choosing signs to converge to a square root of $-3$. Also $C$ contains all cube roots of its elements. Approximate the radicand by elements of the union and take their real cube roots in the real version. For a nonzero limit, Hensel's lemma places these roots arbitrarily near the three simple limiting roots. A subsequence approaches one of them, and multiplication by cube roots of unity gives the others.

Choose $d>4j+2$ a power of three. Let $D$ be unramified of degree $d$ over $\mathbb Q_3$. It has no primitive cube root of unity. By [Shafarevich's theorem, Benois 2.3.3](https://www.math.u-bordeaux.fr/~dbenoua/Documents/p-adic-Hodge-final.pdf#page=23) its maximal pro-3 Galois group is free of rank $d+1$. It therefore realizes $W_d$, where $W_1=C_3$ and $W_i=W_{i-1}^3\rtimes C_3$. The rotation and generators in one block suffice. The derived length is $d$, since the commutator projects onto one full block and the quotient by the base is cyclic.

This extension lies in $C$. Both stages split into cyclic cubic steps, which become radical steps after adjoining cube roots of unity by Kummer theory. The image of $V$ over $D$ has derived length at least $d-2$, since the unramified quotient and cyclotomic image are abelian and tame inertia has trivial 3-group image. Thus $V^{(4j)}$ cannot fix $C$. Equality at two consecutive stages would give $T_j$ equal to the union, contradicting Section 17 by continuity. Over $L$ the starting field already contains real solvable numbers of unbounded complexity.
