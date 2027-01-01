# Count before searching: should the offset numbers exist?

2027-01-01 UTC · Claude Code (Opus 5.5) · Front 4 · full $P$ · tags as marked.
Direction 1 of the directions note ([PR #34](https://github.com/jayyswan/ppt-lean/pull/34),
`notes/algebraic/Directions-Unconventional-2026-12-31.md` §1). Companion: direction 2,
[PR #35](https://github.com/jayyswan/ppt-lean/pull/35) (`Wall-Helper-After-Field.md`).

## 0. Target, mechanism, gate

**Missing construction.** For a totally real $S_n$ input $K$ ($n\ge5$ odd) the current
[INDEX](ledger/INDEX.md) assignment needs one $a\in K\setminus\mathbb Q$ and a helper $g$
(monic, totally real, even degree $m\ge n-1$, 2-group splitting field $J$) with
$v(g(a))$ even at every finite place of $K$ outside a finite set $R$, plus poles at the
split tests $T$ ([Scalar Norms §1](Wall-Scalar-Norms.md) [proof-review]). Then the $m$ shifts
are drawable and Nearby Poles Theorem 1 [proof-audited] reads the prescribed root. Success
acquires the root of **that** $K$; the wall needs this for every $K$ in unbounded degrees.

**Mechanism tested.** A Lang-type expected count, with every free choice summed: the
generator $a$, the helper $g$ *and its degree $m$*, the rational multiplier $\delta$
([Common Shifts](Wall-Common-Shifts.md)), the exceptional set $R$, denominators, and the base
field. If the sum diverges for every $K$, a counting/sieve existence proof is the natural
attack. If it converges to $0$ as $D_K\to\infty$, the node is heuristically empty.

**Relevance gate (AGENTS §5.1, rule 2(a)).** Uniform statement: *(Node) for every totally
real $S_n$ field $K$ of large degree an admissible pair $(a,g)$ exists.* Review 2026-12-31
reduced the shift routes to this node ("one sporadic point per field") without testing
whether such points should exist. Pre-registered outcomes (directions note §1): divergent ⇒
switch to a counting proof; convergent and $\to0$ ⇒ record the node as heuristically empty
for almost all $K$ and redesign. Time box one hour of compute (used: about 25 minutes).

**Result in one line.** Convergent and $\to0$. Choosing the helper after the field, in any
degree, does **not** rescue the count: the helper family grows like $Z^{3m/2}$ while the
square condition costs $Z^{mn/2}$. The expected number of admissible pairs for $K$ is at most
about $2^{\rho(K)}D_K^{-\kappa_n}$ with $\kappa_n\approx(n-3)/4$ for typical $K$ (§4). Calibration
on degree 5 and 7 fields matches the model (§7). What survives is points on **special
curves**, reformulated in §8. No counting proof is possible on this node.

## 1. The condition and its free choices

Write $\rho(K)=\dim_{\mathbb F_2}{\rm Cl}(K)[2]$ and $a_1,\dots,a_n$ for the real conjugates.
For the count use the **generous** condition
$$
  g(a)\in \mathbb Q^\times\cdot\mathcal O_{K,R}^\times\cdot K^{\times2},              \tag{1}
$$
which contains Scalar Norms (1), Common Shifts (free $\delta$), and the variant with free
classes at $T$. Dropping the poles at $T$ and the descent of the normalized classes only
enlarges the set, so every upper bound below applies to the real certificate. Free choices:

- $a\in K\setminus\mathbb Q$, integral or not;
- $g$ any helper as above, any even $m\ge n-1$, also non-monic or with projective shifts
  (these reduce to monic integral $g$ by a Möbius move $(a,g)\mapsto(M^{-1}a,\,g\circ M)$,
  which only re-counts pairs);
- $R$ finite, including any set of solitary primes (PR #35 Lemma 1: they cost no tests);
- a base field $F\subset P_{\rm Alg}$ (§5).

## 2. The model and its self-check [heuristic]

**Model (M).** For $x\in K^\times$ whose numerator ideal has norm $N$ (after removing $R$),
$$
 \Pr\big[x\in\mathbb Q^\times\mathcal O_{K,R}^\times K^{\times2}\big]\ \approx\ c_{n,R}\,2^{\rho(K)}\,N^{-1/2}.
$$
Reason: ideals of the shape $(\delta)\mathfrak a^2$ with norm $\le N$ number
$\sum_\delta c(N/|\delta|^n)^{1/2}\asymp N^{1/2}$ against $\asymp N$ ideals; a principal
$(\delta)\mathfrak a^2$ needs $[\mathfrak a]\in{\rm Cl}[2]$; units are free in (1). When
$g$ has rational roots the factors $a-j$ are coprime outside $R$, and the constant becomes
$2^{-m}$; a nontrivial $J$ gives at most logarithmic gains (norm forms). Constants do not
affect the exponents below.

**Self-check against known geometry.** For one helper of degree $m$, elements of $K$ of
height $\le X$ number $\asymp X^{2n}$ (Schanuel) and $N\approx X^{mn}$, so the count up to
height $X$ grows like $\int X^{2n-1-mn/2}dX$:

| $m$ | curve $y^2=g(x)$ | exponent $2n-mn/2$ | model says | truth |
| --- | --- | --- | --- | --- |
| 2 | conic | $n>0$ | many points | rational curve: yes |
| 4 | genus one | $0$ (log) | points grow like a power of $\log X$ | Mordell–Weil: yes |
| $\ge6$ | genus $\ge2$ | $<0$ | finitely many, dominated by small $a$ | Faltings: yes |

So (M) reproduces the three regimes. In genus $\ge2$ the count is dominated by the
**smallest** elements of $K$, which is where §7 calibrates it.

## 3. One fixed helper

**Lemma A (small elements) [exact, elementary].** Let $\lambda(K)=\min\{\max_i|a_i|:\ a\in\mathcal
O_K\setminus\mathbb Z\}$, computed up to translation by $\mathbb Z$. Then
$\lambda(K)\ge\tfrac12 D_K^{1/(n(n-1))}$.

*Proof.* $a$ generates $K$ (no intermediate fields for $S_n$), so
$D_K\le{\rm disc}(f_a)=\prod_{i<j}(a_i-a_j)^2\le(2\max|a_i|)^{n(n-1)}$. $\square$

For a typical field the lattice $\mathcal O_K$ is balanced and $\lambda\asymp D_K^{1/(2n-2)}$
(Minkowski; lattice shapes equidistribute, proved for $n\le5$ by Bhargava–Harron and expected
in general). The bound of Lemma A is attained only by fields with an unusually small generator.

**Proposition 1 [heuristic].** For a fixed helper with roots $O(1)$ the expected number of
admissible $a$ is $\asymp 2^{\rho}\lambda^{1-mn/2}$.

*Reason.* Elements at scale $B\ge\lambda$ number about $B\cdot\prod_{i\ge2}(B/\lambda_i)$, and
$|g(a_i)|\approx B^m$. Non-integral $a$ with denominator $\mathfrak d$ pay
$N\mathfrak d^{m}$ and gain $N\mathfrak d$, so they add a convergent factor
$\sum_{\mathfrak d}N\mathfrak d^{1-m/2}$. The sum is dominated by $a=b+k$ with $b$ of size
$\lambda$ and $k\in\mathbb Z$, giving $\sum_k(\lambda+|k|)^{-mn/2}\asymp\lambda^{1-mn/2}$. $\square$

## 4. The helper chosen after the field

**Lemma B (how many helpers) [proof sketch].** The number of monic totally real $g\in\mathbb
Z[x]$ of degree $m$ with 2-group splitting field and all roots in $[-Z,Z]$ is
$\ll Z^{3m/2+o(1)}$.

*Sketch.* An irreducible such $g$ of degree $m\ge2$ has a quadratic subfield $F'$ in
$\mathbb Q(z_1)$ (the point stabilizer of a 2-group lies in an index-2 subgroup), so
$g=N_{F'/\mathbb Q}(g_1)$ with $g_1$ of degree $m/2$ over $F'$, again of this type. Over a field
of degree $d$ a monic quadratic with roots $\le Z$ has $\asymp Z^{3d}$ choices ($Z^d$ for
the trace, $Z^{2d}$ for the norm), and each halving step doubles $d$. The discriminant
penalties $D_{F'}^{-k/4}$ make the sum over $F'$ converge up to logarithms for $k\ge4$.
Products of smaller helpers give lower exponents. $\square$ Rational roots give only $Z^m$;
arbitrary totally real polynomials give $Z^{m(m+1)/2}$. So the 2-group condition is what
keeps the family small, as PR #35 §3.1 finds geometrically.

**Proposition 2 [heuristic].** Summing over all helpers, all even $m\ge n-1$, all $\delta$,
$R$ and denominators,
$$
 E(K)\ \asymp\ 2^{\rho(K)}\,\lambda(K)^{\,1-m(n-3)/2}\Big|_{m=n-1}
        =2^{\rho(K)}\,\lambda(K)^{-((n-1)(n-3)/2-1)} .                           \tag{2}
$$
*Reason.* At scale $B$: about $B^n/\sqrt{D_K}$ elements, $B^{3m/2}$ helpers with roots
$\le B$, and $N\approx B^{mn}$. Helpers with larger roots only raise $N$. The exponent
$n+3m/2-mn/2$ is negative for $n\ge7$, $m\ge4$, so the smallest scale $B\approx\lambda$
dominates, where the count of $a$ is $\asymp\lambda$. The exponent decreases with $m$, so the
sum over $m$ is dominated by $m=n-1$. $\delta$ and $R$ contribute bounded factors in (M);
solitary discriminant primes cost a factor $(\log)^{1/n-1}$ (PR #35 §1). $\square$

With $\lambda\asymp D^{1/(2n-2)}$ (typical) or $\lambda\ge\frac12D^{1/(n(n-1))}$ (every field):
$$
 E(K)\ll 2^{\rho}D_K^{-\kappa_n}\ \text{(typical)},\qquad
 E(K)\ll 2^{\rho}D_K^{-\theta_n}\ \text{(all }K),\qquad
 \kappa_n=\tfrac{n-3}4-\tfrac1{2(n-1)},\ \ \theta_n=\tfrac{n-3}{2n}-\tfrac1{n(n-1)} .
$$

| $n$ | 7 | 9 | 11 | 21 |
| --- | --- | --- | --- | --- |
| $\kappa_n$ | 0.917 | 1.44 | 1.95 | 4.47 |
| $\theta_n$ | 0.262 | 0.319 | 0.355 | 0.426 |

For $n=5$, $m=4$ the large-scale exponent is $+1$ and the sum diverges: the genus-one case,
where Elliptic Shifts finds points, as it should. Degree five is already in $P$ [Lean].

**Comparison.** The directions note guessed $c\approx m/8$ for one helper; (2) gives
$(mn/2-1)/(2n-2)\approx m/4$, and summing over helpers lowers it to $\kappa_n$, still growing
linearly in $n$. PR #33 §5.3 reached "no points for typical $K$ and one $\delta$" by a
Chabauty dimension count; (2) extends this to all $\delta$, helpers, degrees and $R$, with
explicit exponents.

## 5. Base fields inside $P_{\rm Alg}$ [heuristic]

Nearby Poles and [Infinite Bases](Wall-Infinite-Bases.md) allow the certificate over any
number field $F\subset P_{\rm Alg}$: $a\in KF\setminus F$, $g$ over $F$. If $F\cap\widetilde K=\mathbb Q$,
$a$ generates $KF/F$ and ${\rm disc}(KF/F)$ is divisible by the prime-to-$D_F$ part of $D_K$, so
the argument of Lemma A still gives $\max_w|a_w|\gg D_K^{1/(n(n-1))}$ when $D_F$ is coprime to
$D_K$. If $F$ absorbs the ramification of $K$ instead (Abhyankar), then $F$ is ramified at every
prime of $D_K$ and ${\rm rd}(F)\ge\prod_{p\mid D_K}p^{1/2}$ for tame primes. Either way every exponent
in §4 is multiplied by $[F:\mathbb Q]$: a single field $F$ gives
$E_F(K)\lesssim(A\,{\rm rd}^{-\kappa})^{n[F:\mathbb Q]}$ with $\kappa>0$ for $m\ge6$. Summing over
all solvable $F$ of degree $d$ converges if their number with ${\rm rd}\le r$ is $\le r^{(1+\epsilon)d}$,
which is Malle's conjecture for solvable groups. So bounded-degree bases do not flip the
verdict. An **infinite** base (all of $L$, say) is outside any count. That is the question of
points over $\mathbb Q^{\rm solv}$ (PAC/Taylor), already triaged in
[Triage-Fi-PAC](Triage-Fi-PAC.md) and conditional there.

## 6. Over all fields of one degree [heuristic; uses Malle–Bhargava counts]

- **Typical fields.** $\#\{K:D_K\le X\}\sim c_nX$ (Malle–Bhargava) and $2^{\rho}$ bounded on
  average (Cohen–Lenstra–Martinet) give $\sum_K E(K)<\infty$ iff $\kappa_n>1$, i.e. $n\ge9$.
  So for $n\ge9$ only **finitely many** typical fields of degree $n$ are expected to carry an
  admissible pair. For $n=7$ infinitely many are expected, but a proportion $\asymp X^{-0.917}$
  of those with $D_K\le X$.
- **Fields with small generators.** Polynomials with roots in $[-B,B]$ number $B^{n(n+1)/2}$,
  and each contributes $\asymp B^{3m/2-mn/2}$. The sum diverges like $B^{(5n-3)/2}$. So
  infinitely many such fields do carry pairs, but they are a vanishing proportion
  ($B^{(5n-3)/2}$ against $B^{n(n-1)}$ fields with $D_K\le B^{n(n-1)}$).

So the "special" fields where the certificate works form an infinite but density-zero set.
The wall needs every field. This is the precise sense in which the node is empty.

## 7. Calibration [numerical; rule 2(a), script named]

[COUNT_calibration.py](scripts/COUNT_calibration.py) ([output](scripts/COUNT_calibration.out))
takes totally real $S_n$ fields with small discriminant, the helper $g=\prod_{j=0}^{n-2}(x-j)$
of Scalar Norms, $R$ the primes up to $n-2$, and all integral $a$ with coordinates in $[-C,C]$
in the reduced integral basis ($a\notin\mathbb Q$). It counts $a$ with every $(a-j)$ a square
ideal outside $R$, which is equivalent to Scalar Norms (1) here. It compares with the model
sum $\sum_a\prod_jp(N'_j)$, $p(1)=1$, $p(N)=\tfrac12N^{-1/2}$, with $N'_j$ the $R$-free part of
$|N(a-j)|$. This is the model with no free constant.

| $n$ | $D_K$ | box | elements | predicted | found |
| --- | --- | --- | --- | --- | --- |
| 5 | 24 217 | $C=3$ | 16 800 | 18.3 | 8 |
| 5 | 144 209 | 3 | 16 800 | 27.1 | 21 |
| 5 | 274 129 | 3 | 16 800 | 2.6 | 0 |
| 5 | 419 969 | 3 | 16 800 | 8.0 | 12 |
| 7 | $1.31\cdot10^{8}$ | 3 | 823 536 | 1.45 | 0 |
| 7 | $1.31\cdot10^{8}$ | 4 | 4 782 960 | 1.79 | 0 |
| 7 | $1.48\cdot10^{9}$ | 3 | 823 536 | 0.003 | 0 |
| 7 | $1.80\cdot10^{9}$ | 3 | 823 536 | 0.07 | 0 |
| 7 | $3.52\cdot10^{9}$ | 3 | 823 536 | 0.07 | 0 |

The genus-one control ($n=5$) gives 56 predicted and 41 found over four fields, with
no free constant. So the model is right to within a factor of two per field and about 25%
in total, slightly high. For $n=7$ the model predicts almost nothing and nothing is found.
On the smallest field the predicted sum converges as the box grows (0.78, 1.45, 1.79 for
$C=2,3,4$), as §2 says it should in genus $\ge2$. Zero hits against about 1.3 after the
25% correction has Poisson probability about 0.27. The kill condition (hits at a rate that
does not decay with $D_K$) did not occur. This checks the model only at the smallest
heights, where the verdict is decided. It is evidence about the heuristic, not about any field.

## 8. What survives: points on special curves

A count governs points *off* special subvarieties. Points on a positive-dimensional
subvariety with dense rational points are not rare, so they are the only way the node
can hold for every $K$. Write $H=H_g:y^2=g(x)$ (genus $m/2-1\ge2$) and
$W_{K,g}=(R_{K/\mathbb Q}H)/\iota_{\rm diag}$, whose rational points are the admissible $a$ with
any $\delta$ (Review 2026-12-31 §2).

**Lemma C [proof-review].** $R_{K/\mathbb Q}H$ contains no rational curve, no curve of genus one,
and no translate of a positive-dimensional abelian variety defined over $\mathbb Q$.

*Proof.* By the universal property of Weil restriction a $\mathbb Q$-morphism $V\to R_{K/\mathbb Q}H$
is a $K$-morphism $V_K\to H$. If $V$ is $\mathbb P^1$, a genus-one curve or an abelian variety, every
morphism to a curve of genus $\ge2$ is constant (Riemann–Hurwitz, and abelian varieties do not
dominate curves of genus $\ge2$). So the $\mathbb Q$-morphism is constant. $\square$

So special curves must use the quotient by $\iota$, i.e. the free multiplier $\delta$.

**Reformulation (SC) [proof-review].** $W_{K,g}$ contains a curve $\Gamma$ of genus $\le1$ over $\mathbb Q$
with infinitely many rational points off the rational diagonal iff there are a curve $C/\mathbb Q$ of
genus $\le1$ with $C(\mathbb Q)$ infinite and $\varphi\in K(C)\setminus\mathbb Q(C)$ with
$$
  g\circ\varphi\ \in\ \mathbb Q(C)^\times\cdot K(C)^{\times2}.                               \tag{3}
$$
*Proof.* Given $\Gamma$, its preimage $\Gamma'$ in $R_{K/\mathbb Q}H$ is a double cover with involution
$\iota$, and $x\circ$(first factor) gives $\varphi\in K(\Gamma')^{\iota}=K(\Gamma)$. The square root
$y$ of $g(\varphi)$ lives on $\Gamma'$. Since $\Gamma'$ is defined over $\mathbb Q$, $\Gamma'=\Gamma(\sqrt D)$ with
$D\in\mathbb Q(\Gamma)$, which gives (3) with $C=\Gamma$. Conversely (3) defines the double cover and the
map, and each $c\in C(\mathbb Q)$ off finitely many points gives $a=\varphi(c)\in K$ with
$g(a)\in D(c)K^{\times2}$. $a\notin\mathbb Q$ for all but finitely many $c$, since $\varphi\notin\mathbb Q(C)$. $\square$

**Constraint for $C=\mathbb P^1$ [proof-review].** Let $d=\deg\varphi$ and $O$ the set of points where
$g\circ\varphi$ has odd order (poles have order divisible by $m$, so $O\subset\varphi^{-1}(Z)$, with $Z$ the roots of $g$).
Then (3) forces $O$ to be the odd part of ${\rm div}\,D$, hence Galois-stable, and the same for every conjugate $\varphi^\sigma$.
Riemann–Hurwitz over the $m$ points of $Z$ gives $\sum_z(d-o_z)\le4d-4$, so
$|O|\ge(m-4)d+4$. Thus $\varphi$ and its $n$ conjugates share a preimage set of size
$\ge(m-4)d+4$ inside $Z$. This is the shape that rational-function rigidity results on shared
preimages (Pakovich) address. Direction 3 (non-covering curves) works on exactly this node.
We did not decide (SC) here. Direction 3 ([PR #36](https://github.com/jayyswan/ppt-lean/pull/36),
`Wall-Special-Curves.md`) has the same bound for any genus (its Lemma 2.1, $|B|\ge(m-4)d+4-4\,{\rm genus}$)
and sharpens it (its Theorem E): for $m\ge8$ and genus $\le1$ the shared branch points generate the
Galois closure of $K$, so a fixed curve over $\mathbb Q$ serves only finitely many $K$. Caveat recorded
there: for $g=C_m$ there are non-diagonal rational curves on $H_m^{2m}/\iota$ (the Chebyshev exception to
Pakovich). They lie in no $W_{K,g}$, so any exclusion of (SC) has to use the $S_n$ structure.

## 9. Decision

- **Pre-registered outcome:** convergent and $\to0$. The node is heuristically empty for every
  field of large discriminant, and for all but a density-zero set of fields in each degree,
  *even with the helper, its degree, $\delta$, $R$ and a bounded-degree base chosen after $K$*.
  A counting or sieve existence proof is therefore not available. The two exceptions are
  genus one and special structure.
- **Wall impact:** none. No node is settled and the wall did not move. This is a route
  decision backed by a tested heuristic.
- **Design rule for redesigns [heuristic].** A certificate that asks for $m$ independent
  square conditions on shifted values of one generator, with helpers counted as in Lemma B,
  passes the count only if $n+3m/2-mn/2\ge0$, i.e. $m\le 2n/(n-3)$. For $n\ge7$ that means
  at most two shifts. The Nearby Poles chain needs $n-2$. So every shift route in the Review
  2026-12-31 table is count-negative unless its points come from a special subvariety.
- **What became easier:** where to look. Constructive work on this node should target
  special curves, i.e. (SC), or genus-one structure, not sporadic points.
- **What still blocks:** (SC) for every $K$, or a certificate with fewer square conditions.
- **Direction 2 (PR #35):** its remaining freedom is the degree $m$. Proposition 2 sums over
  $m$, and the sum converges, dominated by $m=n-1$. So direction 2 is closed by this count for
  sporadic points and survives only through (SC).
