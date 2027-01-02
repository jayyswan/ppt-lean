# A global size test for paired crossings

2027-01-02 UTC · Codex (GPT-6) · Front 5 · Full $P$

## 1. Does a large cyclotomic field suffice with small settings?

For split-at-2 inputs, allowing arbitrarily large residue
fields removes a local obstruction in [Paired Auxiliaries
§§3,6–7](Wall-Paired-Auxiliaries.md). Try cyclotomic
settings of arbitrary conductor and a dense identification
of the two lifts. Can they stay arithmetically small?
If yes, this would leave open settings built from a bounded
number of small constants and arbitrary roots of unity
without costly arithmetic. If no, quantify the cost in
absolute logarithmic Weil height. The test is insensitive
to how the root is recovered.

**Result [proof-review].** Let $K/\mathbb Q$ have degree
$n\ge9$, group $S_n$ or $A_n$ on the input, and split
completely at 2. Let $P$ in the following display denote
a polynomial, unrelated to the field of constructible
numbers. For a two-sine equation write
$$
 P(Z)=AZ^{2p}+CZ^{p+q}+EZ^p+DZ^{p-q}+B,\qquad p>q>0,
$$
with coefficients in a cyclotomic field of **any**
conductor. Use the projective height $h(P)$ of its
coefficient list. If a nonzero root $z$ of $P$ supplies
a first entry of degree $m<\binom n2$ as in §4, then
$m=dn$ and
$$
                 h(P)+\tfrac12\log 5
                       \ \ge\ \frac{n\log 2}{3\cdot 2^{d+1}}.       \tag{1}
$$
At $m\le2n$ the right side is at least $n\log 2/24$.
The bound also holds for a genuine paired extension
of relative degree two over the input and settings,
regardless of the number of unused roots. In particular
bounded or sublinear height at bounded $d$ fails.
Large height is allowed in the toolkit.

For a batch of independent equations of degree at most
$2n$, one of them must pay this cost even to get the
input into the joint normal closure. More generally, for
height bounded by a constant, some equation must have
degree at least $n(\log_2 n-O(1))$. These are global
requirements on a class allowing unbounded input
generator degree. They do not assert a height gap for
all solvable preparations.

**Checks planned.** Test the loss in the product formula,
the power of two used to separate conjugates, and the
torsion twist that removes one conductor level. Budget
one hour together with [Disjoint Entry](Wall-Disjoint-Entry.md).
A failure would invalidate the degree-independent height
claim or the descent. These calculations will not test
any individual field for constructibility.

## 2. A height gap with extra split constants [proof-review]

The method is inspired by the cyclotomic congruences
of [Amoroso and Dvornicich](https://www.sciencedirect.com/science/article/pii/S0022314X99924514).
Here the ground field may also contain an arbitrarily
large normal field totally split at 2, and the element
need only have bounded degree over that compositum.
We give the argument since the needed uniformity and the
behavior of the two lifts are important.

Let $N/\mathbb Q$ be finite Galois and split completely
at 2. For odd $u$ put
$$
          L_j=N(\mu_u,\mu_{2^j}),\qquad j\ge2.
$$
For a nonzero algebraic number $w$ of degree $e$ over
$L_j$ which is not a root of unity,
$$
           h(w)\ge c_e=\frac{\log 2}{3e\,2^{e+1}}.          \tag{2}
$$
Heights use natural logarithms. Field degrees of $N$ and
of the cyclotomic field are absent from this expression.

### 2.1. Two simultaneous congruences

At each dyadic place the completion of $N(\mu_u)$ is
unramified over $\mathbb Q_2$, and the extension by the
$2^j$th roots of unity has full totally ramified degree
$2^{j-1}$, by the Eisenstein polynomial of $\zeta_{2^j}-1$.
At $j=2$ take $\sigma$ fixing $N,i$ and acting by squaring
on $\mu_u$. This exists simultaneously at all dyadic
places. Indeed the Frobenius on $N(\mu_u)$ at any such
place restricts to the identity on $N$ and squaring on
$\mu_u$, determining the same global automorphism. Its
lift fixing $i$ preserves each place. At $j>2$ let $\sigma$
generate $\operatorname{Gal}(L_j/L_{j-1})$, sending
$\zeta_{2^j}$ to $-\zeta_{2^j}$. With $v(2)=1$, for every
local integer $a$ we have
$$
 \begin{array}{c|c|c}
 &s & v(\sigma(a)-a^s)\\ \hline
 j=2 &2 &\ge1/2\\
 j>2 &1 &\ge1 .
 \end{array}                                                \tag{3}
$$
The first row follows by reduction in ramification index
two. For the second, the local integer ring is generated
by $\zeta_{2^j}$ over the unramified ring by Eisenstein.
Changing the sign of the generator changes integral
polynomials by multiples of 2.

### 2.2. The other lift can vary with the place

Write $w_1,\ldots,w_e$ for the conjugates over $L_j$ and
$w'_1,\ldots,w'_e$ for the roots after applying $\sigma$
to their polynomial. For homogeneous coordinates normalized
to minimum valuation zero write $\lambda_v(x,y)$ for the
valuation of their determinant. It is nonnegative and
does not depend on the unit scaling. For every place
over 2 in a common splitting field,
$$
                 \sum_{a=1}^e \lambda_v(w^s,w'_a)\ge 1/2 .  \tag{4}
$$
To see it, take the homogeneous minimal polynomial of
$w$ and divide by a coefficient of minimum valuation
at the restricted place. Apply (3) to this normalized
form. Its transform at the $s$th powers of normalized
coordinates of $w$ agrees to valuation $1/2$ with the
$s$th power of its original value, zero. For $s=2$
the cross terms have a factor 2. Factor the transformed
form into normalized linear factors. The remaining scalar
is a unit by multiplicativity of the Gauss norm. This
gives (4) even for roots with negative valuation.

Squaring both arguments changes a distance $b$ to at
least $b+\min(1,b)$ by difference of squares. Thus a sum
of distances of size $B$ increases by at least $\min(1,B)$.
After $r=e+1$ squarings, the sum in (4) is at least $r$
at **every** dyadic place. No consistent choice of nearest
conjugate was made.

If $(w^s)^{2^r}$ differs from every $(w'_a)^{2^r}$,
the product formula gives
$$
             r\log 2\le e\{\log 2+(s+1)2^r h(w)\}.
$$
Indeed for two distinct algebraic numbers $x,y$ the
weighted sum of the dyadic determinant valuations times
$\log 2$ is at most $h(x)+h(y)+\log 2$. Use the product
formula on $x-y$, bounding the other finite terms by the
two sup norms and the infinite ones by twice their product.
The weights are the local degrees divided by the global
degree, summing to one above 2. All $w'_a$ have height
$h(w)$. Rearrangement proves (2).

## 3. Exact coincidences and descent [proof-review]

Use induction on $(e,j)$ in lexicographic order. At
$j=2$ coincidence is impossible because $h(w^2)=2h(w)$
and conjugacy preserves height, while $h(w)>0$ by
Kronecker. For the higher layers we handle two possibilities.

If some distinct conjugates over $L_j$ differ by a root
of unity, partition all conjugates by this equivalence.
The classes have equal size $b>1$. The product in the
class of $w$ is a root of unity times $w^b$, has height
$b h(w)$ and degree at most $e/b$ over $L_j$. Induction
gives (2) since $c_{e/b}/b\ge c_e$.

Otherwise the only case left by §2.2 is a lift $\tau$
of $\sigma$ with
$$
                   \tau(w)=\xi w,\qquad \xi^{2^r}=1.
$$
One can choose the lift taking $w$ to any specified root
of the transformed polynomial. As $\tau^2$ fixes $L_j$,
$\tau^2(w)$ is a conjugate differing by a root of unity,
so must equal $w$. Therefore $\tau(\xi)\xi=1$. On the
$2$-power roots of unity $\tau$ acts by an exponent
congruent to $1+2^{j-1}$ modulo $2^j$, hence to 1 modulo
4 since $j\ge3$. The exponent plus one has valuation
exactly one. Consequently $\xi=\pm1$.

Take $\omega=1$ in the positive case and a primitive
$2^j$th root of unity in the negative case. Now
$\tau(\omega w)=\omega w$. Thus $L_j(\omega w)$ has
degree two over $L_{j-1}(\omega w)$, because the lift
acts nontrivially on $L_j$ while fixing the latter field.
It follows that $\omega w$ has degree $e$ over $L_{j-1}$
and unchanged height. Induction proves (2).

## 4. Application to the prescribed target [proof-review]

Take $N$ to be the normal closure of $K$. It is split
at 2 since all conjugates of a generator are in
$\mathbb Q_2$. Take a finite cyclotomic field $B$ containing
the coefficients, $i$ and the discriminant square root of
the input (by Kronecker–Weber), so $NB/B$ has group $A_n$.
A first entry here means that the normal closure of $B(z)$
over $\mathbb Q$ contains $N$. Put $m=[B(z):B]$.

If $m<\binom n2$, [Disjoint Entry §5](Wall-Disjoint-Entry.md)
gives $m=dn$ and $[NB(z):NB]=d$ by the kernel orbit
size. Torsion $z$ cannot cause entry, as its normal
closure with $B$ would be abelian. Write $NB=L_j$,
enlarging by $i$ at the outset as above. Therefore
$h(z)\ge c_d$. Alternatively, if the original real
settings are in a real abelian field and the real
half-angle has relative degree two over the extended
input, pass to $B$ including those settings. The circle
coordinate and half-angle are mutually rational over
$B$, so $B(z)$ contains the input and $m$ is $n$ or
$2n$ even if the full equation has many unused roots.

Finally
$$
                   m h(z)\le h(P)+\tfrac12\log 5 .
$$
Indeed sum the heights of all the polynomial's roots
with multiplicity. At finite places use Gauss norm
multiplicativity, and at infinite places Jensen's formula
followed by the quadratic mean bound for the Mahler
measure on the circle. The leading coefficient cancels
by the product formula. The coefficient Euclidean norm
is at most $\sqrt5$ times its sup norm. All $m$ conjugates
over $B$ occur and have height $h(z)$. This proves (1).

For independent equations over a common cyclotomic base
take every chosen root separately. By [Disjoint Entry
§2](Wall-Disjoint-Entry.md), if the joint normal closure
contains $N$, an individual normal closure contains $N$.
If the corresponding $m\ge\binom n2$ it already exceeds
$n(\log_2 n-O(1))$ asymptotically. Otherwise (1) applies.
The same argument works with $s$ nonzero terms in place
of five, replacing $\log 5$ by $\log s$.

This leaves arbitrary height, nonabelian solvable settings
and successive dependent crossings outside the batch
conclusion. It does not give a bound in terms of visible
amplitudes at a single real embedding.
