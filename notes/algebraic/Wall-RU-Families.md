# Do rational or genus-one families of square certificates exist at $r_0\le2$? The elliptic-surface mechanism fails, and covering families need helper curves of genus at least two

2026-12-23 · Claude Code (subagent: RU families) · Front 4 · [proof-review]

**Short answer.** The lead is not settled. The mechanism I named fails for every helper degree $k\ge2$. That mechanism takes rows from Mordell–Weil sections of the Legendre surface pulled back along the helper. A section gives a row only if its $u$-coordinate descends from the helper curve to the base. The descended sections are the points of a non-isotrivial curve of genus $1+2^k(k-1)\ge5$, so the Mordell–Weil rank contributes nothing (Proposition 5). What is decided, all [proof-review]:

1. **Lemma 1.** At $r_0\ge2$, an honest family over a curve of genus $\le1$ whose column curve is isotrivial is constant.
2. **Lemma 2.** Fixed-generator families fail for every $n\ge5$ and every helper degree $k_t<2^{n-3}/\gamma$ ($\gamma$ = gonality of the base). This supersedes Helper Gonality Cor. A3, which needs $n\ge28$ and $k_t<B(\lfloor n/4\rfloor-2)/\gamma$.
3. **Theorem H.** Take a covering family of curves of geometric genus $\le1$ on $X^{\rm ho}_{2,k}$ or $X^{\rm pr}_{2,k}$, with $k-1$ in the ranges of Joint Families Theorems U and E. Then its helper curves have geometric genus $\ge2$. At $r_0=1$ the same holds for the curves of ordered helper pairs, with $k-2$ in those ranges. Both statements cover the open step ($k=n-4$, resp. $n-3$) for every $n\ge9$.

So (RU) is reduced to helper curves of genus $\ge2$ and gonality $\le k$ (resp. $\le k(k-1)$) on the $r_0=3$ varieties. A covering-gonality bound there would settle it (§5). No root is acquired, and the status of the wall is unchanged.

---

## 0. Relevance gate

**Uniform statement.** Lead (RU) (`notes/algebraic/ledger/IDEAS.md`; `notes/algebraic/PLAN-wall.md` §4, Arena B ledger candidates) asks the following. For $r_0\in\{1,2\}$ and the open-step parameters, is $X^{\rm ho}_{r_0,k}$ (or $X^{\rm pr}_{r_0,k}$) uniruled, or covered by curves of genus one? At $r_0=3$, Joint Families Theorems U and E say no. Their proofs use that the base $X_{n,3}$ is not uniruled. That fails for $r_0\le2$: $X_{n,1}\cong\mathbb P^{n-1}$ and $X_{n,2}$ is rational (`notes/algebraic/Wall-Joint-Families.md` §7).

**Mechanism, named before computing: elliptic-surface sections.** At $r_0=2$ a row is a section of the Legendre surface $\mathcal E$ pulled back along the helper $t:B'\to\mathbb P^1$ (§3). By Shioda–Tate, the Mordell–Weil rank of such pull-backs can grow linearly in $\deg t$. One would choose $n$ sections and get a family over the base $\Gamma$ with $n$ rows. The second tool is the dictionary of Lemma 3. It carries a curve at $r_0\le2$ to its helper curve at $r_0=3$, where the tools of Joint Families apply.

**Outcomes.**
- (i) The sections descend in a positive-dimensional way. That would give a rational or elliptic family at $r_0=2$, the first family at the open step. One would then check the count of forms, reality and positivity, whether the helper field lies in $P_{\rm Alg}$ by induction, and the overlap with Helper Gonality Theorem A.
- (ii) Descent fails. Then the mechanism is dead, and I record the scope of the no-go and a smaller break point.

**Pre-registered failure.**
- (F1) Descent. A section gives a row only if its $u$-coordinate lies in $\mathbb C(\Gamma)$, not merely in $\mathbb C(B')$. If the descended sections are finite for every nonconstant family, the mechanism gives nothing.
- (F2) The helper curves of a covering family have genus $\ge2$, where the $r_0=3$ tools do not reach.

**Result.** Both failures occurred. (F1) is Proposition 5. (F2) is what remains after Theorem H. Outcome (ii) holds.

**Time box.** One script, run once (§6).

## 1. Setting

The notation follows `notes/algebraic/Wall-Joint-Variety.md` and `notes/algebraic/Wall-Joint-Families.md` §1.1.

- **The varieties.** $X_{n,m}$ is given by $w_{ij}^2=Y_i+z_j$, with $n$ rows, $m$ columns, distinct $Y_i$ and distinct $z_j$, modulo a common shift and scale. Then $X^{\rm ho}_{r_0,k}=X_{n,r_0+k}/S_k$, where $S_k$ permutes the $k$ helper columns, and $X^{\rm pr}_{r_0,k}=X_{n,r_0+k}/(N_h\rtimes S_k)$, where the helper columns are taken up to sign. Normalize column 1 to $z=0$ (so $Y_i=s_i^2$) and, if $r_0\ge2$, column 2 to $z=1$.
- **Curves attached to a fixed set of rows $Y$.** $C_Y=\{w_i^2=Y_i+z\}\subset\mathbb P^n$ is a complete intersection of $n-1$ diagonal quadrics, of genus $1+2^{n-2}(n-3)$. $D_Y\subset\mathbb P^{n-1}$ is its quotient by the column sign: $n-2$ quadrics, genus $1+2^{n-3}(n-4)$. Both are smooth iff the $Y_i$ are distinct. Up to sign, the maximal minors of the quadric coefficient matrices are the differences $Y_i-Y_j$ and constants.
- **Gonality.** Lazarsfeld [La, Ex. 4.12] gives $\operatorname{gon}C_Y\ge2^{n-2}$ and $\operatorname{gon}D_Y\ge2^{n-3}$. The repo already uses this bound (`notes/algebraic/Audit-Reciprocal-Lift-4.md` §3).
- **Column curve.** For columns $c_1,\dots,c_m$, $\Gamma_c=\{w_j^2=Y+c_j\}$ is a $(\mathbb Z/2)^m$-cover of $\mathbb P^1_Y$ branched over the points $-c_j$ and $\infty$. Its genus is $1+2^{m-2}(m-3)$.

**Families.** A family is a nonconstant map $\Gamma\to X^{\rm ho}_{r_0,k}$ (or $X^{\rm pr}_{r_0,k}$) from a smooth projective curve $\Gamma$ of genus $\le1$. Its **helper curve** $B'$ is the normalization of the curve obtained by distinguishing one helper column. On $B'$ the distinguished helper value is a function $t\in\mathbb C(B')$. When the helpers form one orbit, $B'$ is irreducible and $B'\to\Gamma$ has degree $k$. The image of $B'$ in $\Gamma\times\mathbb P^1_t$ has bidegree $(k,e)$ with $e=\deg t$. Its arithmetic genus is $(k-1)(e-1)$ for $\Gamma=\mathbb P^1$ and $1+e(k-1)$ for $\Gamma$ elliptic [exact: script item 2].

**What a family must deliver to the wall.** Nearby Poles Theorem 1 needs $n-3$ distinct positive definite forms (`notes/algebraic/Wall-Nearby-Poles.md`). The column $z=0$ gives none, the column $z=1$ gives $T^2+1$, and each helper conjugate gives one (`notes/algebraic/Wall-Elliptic-Shifts.md` Theorem 1). Hence:
- $k\ge n-2-r_0$, i.e. $k=n-3$ at $r_0=1$ and $k=n-4$ at $r_0=2$; the total is $m=n-2$ in both cases.

Over a field $K$ one needs, in addition:
- the family defined over $K(\lambda)$ on the $K$-twist, so that the rows are the $n$ conjugates of one section;
- a specialization at which the helper field $J$ is totally real of degree $k<n$, so that $J\subset P_{\rm Alg}$ by induction on degree;
- $t$ totally positive at that specialization;
- distinct forms.

Geometrically, the requirement is $n$ distinct sections.

**Lemma 3 (dictionary) [proof-review].** Let $0\le a\le k$.
- (i) Distinguishing $a$ ordered helper columns gives a finite surjective map $\varphi_a:X_{n,r_0+k}/S_{k-a}\to X_{n,r_0+k}/S_k$ of degree $k!/(k-a)!$. Its source is $X^{\rm ho}_{r_0+a,k-a}$: the distinguished columns become rational columns.
- (ii) The same holds for the projective versions. There the source is $X_{n,r_0+k}/(N\rtimes S_{k-a})$, and the $a$ distinguished columns are rational columns taken up to sign.
- (iii) If a family of curves $\{R\}$ covers the target, the components of some one type of the curves $\varphi_a^{-1}(R)$ cover the source.
- (iv) For $a=1$, $\varphi_1^{-1}(R)$ is the helper curve. For $a=2$, it is the curve of ordered pairs of distinct helper conjugates. For $a=3-r_0$ the source is an $r_0=3$ variety. There the Iitaka function $\lambda$ of Joint Families Lemma 1, restricted to $\varphi^{-1}(R)$, is the helper value $t$ (columns normalized to $0,1,t$).

*Proof.* $\varphi_a$ is the quotient map by the inclusion $S_{k-a}\subset S_k$, so it is finite of degree equal to the index. For (iii): every point $x$ of the source lies on $\varphi_a^{-1}(R)$ for a curve $R$ through $\varphi_a(x)$. The components fall into finitely many algebraic families, so one of them dominates. (iv) holds because $\lambda$ is the cross-ratio of the three rational columns with $\infty$ (Joint Families Lemma 1). $\square$

Lemma 3 is an equivalence of problems, not a result (`notes/algebraic/PLAN-wall.md` §0.1). The results are Lemmas 1–2, Proposition 5 and Theorem H.

## 2. Two scoped lemmas

**Lemma 1 (an isotrivial column curve forces a constant family) [proof-review].** Let $r_0\ge2$, $m=r_0+k\ge4$, and let $\Gamma$ have genus $\le1$. Suppose the column curve of a family $\Gamma\to X^{\rm ho}_{r_0,k}$ is isotrivial. Then all helper values are constant, and the family is constant.

*Proof.*
1. **The configuration is constant.** Pass to a finite cover $\widetilde\Gamma\to\Gamma$ on which the columns are ordered and the curve is trivialized. Because $g(\Gamma_c)\ge5$, its automorphism group is finite. So the subgroup $(\mathbb Z/2)^m$ is constant, and so is the quotient map to $\mathbb P^1_Y$. Hence the labelled configuration $(-c_1,\dots,-c_m,\infty)$ is a constant point of $M_{0,m+1}$. (The unordered configuration is constant, and $M_{0,m+1}\to M_{0,m+1}/S_{m+1}$ has finite fibres.)
2. **The columns are constant.** So $c_j=\alpha c_j^0+\beta$ with $\alpha,\beta\in\mathbb C(\widetilde\Gamma)$. The normalization $c_1=0$, $c_2=1$ forces $\alpha=1$ and $\beta=0$, so every $c_j$ is constant.
3. **The rows are constant.** Distinct constant helper values order the helper columns globally, so every $w_{ij}$ lies in $\mathbb C(\Gamma)$. Each row is then a map $\Gamma\to\Gamma_0$ to a fixed curve of genus $\ge5$, so it is constant. $\square$

Lemma 1 sharpens the isotriviality remark in `notes/algebraic/Wall-Odd-Towers-General.md` §5 ("$t_j(\lambda)=\alpha(\lambda)\tau_j$") at $r_0\ge2$. At $r_0=1$ only the scaling survives, and Lemma 1 is not claimed there; nor is it claimed for $X^{\rm pr}$.

**Lemma 2 (fixed generators) [proof-review].** Let $n\ge5$, and let $Y\in\mathbb C^n$ have distinct entries (fixed rows). Let $\Gamma$ be any curve of gonality $\gamma$, and let $t$ be a nonconstant helper of degree $k_t\ge1$ over $\mathbb C(\Gamma)$, with helper curve $\Gamma_t$.
- (Projective (T2).) If $Y_i+t\in c\cdot\mathbb C(\Gamma_t)^{\times2}$ for all $i$, with one common $c$, then $2^{n-3}\le k_t\gamma$.
- (Honest.) If $c=1$, then $2^{n-2}\le k_t\gamma$.

*Proof.*
1. Set $w_i^2=(Y_i+t)/c$. Then $[w_1:\dots:w_n]$ defines a map $\Gamma_t\to D_Y$.
2. The map is nonconstant, because $t=(Y_1w_2^2-Y_2w_1^2)/(w_1^2-w_2^2)$ is a function on $D_Y$.
3. $D_Y$ is smooth, so $\operatorname{gon}D_Y\ge2^{n-3}$ [La].
4. Gonality does not increase under dominant maps [Po, Prop. A.1(vii)], and $\operatorname{gon}\Gamma_t\le k_t\gamma$.

In the honest case, use $C_Y$ instead of $D_Y$. $\square$

**Comparison with Helper Gonality.** `notes/algebraic/Wall-Helper-Gonality.md` Cor. A3 reaches the same conclusion only for $n\ge28$ and $k_t<B(\lfloor n/4\rfloor-2)/\gamma$, with $B(m)=m(m+1)+2$. For example, at $n=28$ the bound is $32$, against $2^{25}$ from Lemma 2 [exact: script item 4]. At the open step ($k_t\in\{n-4,n-3\}$, $\gamma\le2$), fixed-generator families are excluded for every $n\ge9$. This is a labelled repair, strengthening Cor. A3; nothing in Helper Gonality is wrong. The "rigid split" example of HG Remark 3.1 ($Y_i=\lambda\alpha_i$, $t=-c\lambda$) is a constant point of $X$ modulo scale, so it is consistent with Lemma 2.

## 3. The named mechanism: Legendre sections

**Proposition 5 (rows at $r_0=2$ are descended Legendre sections) [proof-review; identities exact].** Let $r_0=2$, with columns normalized to $0,1$. Let $t\in\mathbb C(B')$ be a helper of degree $k$ over $\mathbb C(\Gamma)$, forming one orbit.

- (a) **Rows are descended sections.** An element $Y\in\mathbb C(\Gamma)$ is an honest row iff $Y=s^2$ with $s=(u-u^{-1})/2$, $u\in\mathbb C(\Gamma)$, and
  $$u^4+(4t-2)u^2+1\in\mathbb C(B')^{\times2}.$$
  Here $u$ is determined by $Y$ up to the Klein group $u\mapsto\pm u^{\pm1}$. Equivalently, a row is a section of $\mathcal E_{B'}=\mathcal E\times_{\mathbb P^1_t}B'$ whose $u$-coordinate lies in $\mathbb C(\Gamma)$. Here $\mathcal E: w^2=u^4+(4t-2)u^2+1$ is a model of the Legendre surface, with fibres $I_2,I_2,I_2^*$. The conditions at the other helper conjugates then hold automatically.
- (b) **$k=1$.** There is no descent condition. The rows are the points of a genus-one curve over $\mathbb C(\Gamma)$, so infinitely many rows exist when the rank is positive. But $k=1$ is the case $r_0=3$, $k=0$: two forms.
- (c) **$k\ge2$.** For a nonconstant honest family, the rows are among the $\mathbb C(\Gamma)$-points of the descended column curve $\Gamma_c$ (columns $0,1,t_1,\dots,t_k$). This curve has genus $1+2^k(k-1)\ge5$ and is non-isotrivial. So each family has only finitely many possible rows, however large the Mordell–Weil rank of $\mathcal E_{B'}$ is.

*Proof.*
- (a) $Y=s^2$ (column 0) and $Y+1=r^2$ (column 1) give $(r-s)(r+s)=1$. Put $u=r+s$; then $s=(u-u^{-1})/2$ and $r=(u+u^{-1})/2$. Next, $4u^2(s^2+t)=u^4+(4t-2)u^2+1$ [exact: script item 1]. The Klein group fixes $s^2$. For the conjugates: in the Galois closure $L$ of $\mathbb C(B')/\mathbb C(\Gamma)$, each $\sigma$ fixes $s$ and sends $t$ to $t_j$, so $s^2+t_j=\sigma(w)^2$. The quartic is a genus-one curve over $\mathbb C(t)$ with the rational points $u=0$, $w=\pm1$. Its Jacobian is $y^2=x(x-4t)(x-4t+4)$, which is a Legendre curve.
- (b) For $k=1$ we have $B'=\Gamma$.
- (c) The conjugates $w_{ij}$ of a row are compatible under $\operatorname{Gal}(L/\mathbb C(\Gamma))$, so the row is a $\mathbb C(\Gamma)$-point of the form of $\Gamma_c$ over $\mathbb C(\Gamma)$. Suppose $\Gamma_c$ were isotrivial. Step 1 of Lemma 1, with $0,1,\infty$ labelled, would force every $t_j\in\mathbb C$, contradicting an irreducible orbit of degree $k\ge2$. Finiteness then follows from Manin–Grauert [Ma, Gr]. $\square$

**What this shows about the mechanism.** The Mordell–Weil rank of $\mathcal E_{B'}$ was the reason for proposing the mechanism, and it is irrelevant: a section is a row only if it descends, and the descended sections are finite. This is failure (F1). Three further remarks [proof-review]:
- Base change of the base ($\lambda=\mu^d$) gives a family over $\mathbb P^1_\mu$, which is a special case and adds nothing.
- Pencils of plane cubics give sections only for genus-one column curves, i.e. $m\le3$.
- For $r_0=1$, $k=2$ ($m=3$), the rows form a coset of a finite-index subgroup of an elliptic Mordell–Weil group, so infinitely many rows exist. But $m=3$ gives at most two forms.

## 4. Theorem H: helper curves of genus $\le1$ are excluded

**Lemma 4 (bases with projective rational columns) [proof-review; bookkeeping exact].** Let $n\ge5$ and let $N\in\{\langle c_3\rangle,\langle c_2,c_3\rangle\}$ be a group of sign changes of whole columns. Then $\kappa(X_{n,3}/N)=1$, and its Iitaka fibration is induced by $\lambda$.

*Proof.*
1. **Free action on the open part.** A column sign change fixes a point only if a whole column of $w$ vanishes, which forces all $Y_i$ to be equal. The same holds after composing with the global sign, which is trivial modulo scale; then the complementary columns vanish. Both loci are boundary. So $N$ acts freely on the open part.
2. **Branching changes are harmless.** On the wonderful model of Joint Variety, the branching of an exceptional divisor $E_{A\times B}$ changes only if $1_{A\times B}$ lies in the span of the all-ones vector and the column vectors of $N$. That forces $A=[n]$ and $B\in\{S,\ [3]\setminus S\}$ with $S$ a set of columns of $N$. All such flats have $(a-2)(b-2)\le0$, so no requirement becomes positive [exact: script item 3, $5\le n\le40$].
3. **Lower bound.** Hence the certificate of Joint Families Lemma 1 still applies: $D=\tfrac{n-4}{6}\sum_{j<l}(z_j-z_l)$ with $t=1$, together with the $\lambda$-monomials, gives $\kappa\ge1$.
4. **Upper bound.** $\kappa\le1$ because $X_{n,3}\to X_{n,3}/N$ is finite and $\kappa(X_{n,3})=1$.

Isolated fixed points carry the Reid–Tai caveat of Joint Variety B$^{\rm proj}$. $\square$

**Theorem H [proof-review].** Let $n\ge5$. Write $k'=k-1$ at $r_0=2$ and $k'=k-2$ at $r_0=1$. Take a covering family on $X^{\rm ho}_{r_0,k}$ and its curves $\varphi_{3-r_0}^{-1}(R)$: the helper curves at $r_0=2$, the ordered-pair curves at $r_0=1$.
- (a) If $k'\le g(C_Y)$ and the family consists of rational curves, then every component of these curves has geometric genus $\ge1$.
- (b) If $1\le k'\le\min\big(g(C_Y)-1,\ 2^{n-1}-n-1\big)$ and the family consists of curves of geometric genus $\le1$, then every component has geometric genus $\ge2$.
- (c) The same holds for $X^{\rm pr}_{r_0,k}$, with $D_Y$ in place of $C_Y$ and the range $\min(g(D_Y)-1,\ 2^{n-2}-n)$ in (b).
- (d) At the open step, $k'=n-5$ lies in all these ranges for every $n\ge9$ [exact: script item 5].

*Proof.*
1. By Lemma 3 with $a=3-r_0$, components of one type of the curves $\varphi_a^{-1}(R)$ form a covering family on an $r_0=3$ variety with $k'$ helpers.
2. Genus $0$ would make that variety uniruled, contradicting Theorem U.
3. Genus $\le1$ contradicts Theorem E.
4. For the projective versions, some rational columns are taken up to sign. Theorem U uses only two facts: the base is not uniruled (Lemma 4 gives $\kappa\ge0$), and the fibres $\operatorname{Sym}^{k'}D_Y$ are not uniruled for $k'\le g(D_Y)$. Theorem E uses $\kappa=1$ with Iitaka fibration $\lambda$ and abelian-type fibres $E'^n_\lambda/\pm$ (Lemma 4), together with its steps E1–E5. Those steps take place in fibres over a general point, where $N$ acts freely. $\square$

**Consequences.**
- *Genus-one bases.* If $\Gamma$ is elliptic and $B'\to\Gamma$ is étale, then $g(B')=1$. So covering genus-one families at $r_0=2$ need ramified helper maps.
- *Rational bases.* A helper curve of genus $\ge2$ that is a $k$-fold cover of $\mathbb P^1$ has at least $2k+2$ branch points.
- *Rational helper curves.* The natural first version of the mechanism of §3 uses a rational helper curve. Theorem H excludes it for covering families.
- *Overlap with Helper Gonality Theorem A.* Theorem A covers all helper curves, but only for $n\ge28$ and interpolation weight below $b_{\min}$. Weight $\ge b_{\min}$ and $9\le n\le27$ are uncovered (`notes/algebraic/PLAN-wall.md` §0.3). Theorem H has no restriction on $n\ge9$ or on weight, but needs helper curves of genus $\le1$ and a covering family. The two results are complementary.

## 5. Exact break point

After Theorem H, the remaining case of (RU) at the open step is a covering family of rational (or genus-one) curves whose helper curves (resp. pair curves) have genus $\ge2$. These curves have gonality $\le k$ (resp. $\le k(k-1)$), doubled for an elliptic base. At $r_0=2$ honest they also dominate $\mathbb P^1_\lambda$: if $t$ were constant, Lemma 1 would make the family constant. A sufficient statement is:

> **(BP)** $\operatorname{cov.gon}$ of the $r_0=3$ variety with $k'=n-5$ helpers (projective) is $>k$ for $r_0=2$ ($k=n-4$), and $>k(k-1)$ for $r_0=1$ ($k=n-3$). Use $2k$, resp. $2k(k-1)$, for elliptic bases.

**Why (BP) is strictly smaller.**
- (RU) asks about curves on varieties with a rational base, where no tool applies. (BP) is a numerical statement on $r_0=3$ varieties. There the base has $\kappa=1$ with abelian Iitaka fibres, and Joint Families' trace and Mordell–Lang machinery is available.
- Theorem H already settles the genus-$\le1$ part of (BP).
- Curves lying in the fibres of the projection to $X_{n,3}$ are excluded by Lemma 2 applied to their helper curves. This holds at $r_0=2$ for every $n\ge9$, since $(n-5)(n-4)<2^{n-3}$. At $r_0=1$ it holds only from $n=12$ on: there one needs $(n-5)(n-3)(n-4)<2^{n-3}$, which fails at $9\le n\le11$.
- So (BP) is open only for horizontal curves.

**What a proof of (BP) would settle.** It would settle (RU) negatively at the open step. Together with Joint Families U and E, this is a uniform statement: at the open step there is no rational or genus-one family of solutions for any $r_0$. It closes the family sub-route of Arena B, which was proposed as a route (PLAN-wall §4), so it meets the session rule of `notes/algebraic/Wall-Review-2026-12-22.md`.

**Heuristic test (rule 2(a)).** Naive even-contact dimension counts are not evidence for families. Take fixed generators, helper curves of bidegree $(k,2)$ and $\Gamma=\mathbb P^1$. The even-contact conditions give expected dimension $(3k-1)+n-(n+1)=3k-2>0$, and the even-contact locus is nonempty: $B'$ is a double cover of $\mathbb P^1_t$ branched over the $-Y_i$. Yet $Y_i+t$ is never a square on $B'$ when $k\ge2$. Its half-divisor class is a difference of two Weierstrass points, which is a nonzero 2-torsion class; Lemma 2 says the same. [proof-review]

## 6. Checks

- `notes/algebraic/scripts/WALL_ru_families.py` (SymPy and integers, under 1 s, run once), output `notes/algebraic/scripts/WALL_ru_families.out`, all items pass [exact]:
  1. the quartic identity $4u^2(s^2+t)=u^4+(4t-2)u^2+1$, and $r^2=s^2+1$ for $r=(u+u^{-1})/2$;
  2. the arithmetic genera $(k-1)(e-1)$ and $1+e(k-1)$;
  3. the flat bookkeeping of Lemma 4 for $X_{n,3}$, $X_{n,3}/\langle c_3\rangle$ and $X_{n,3}/\langle c_2,c_3\rangle$, $5\le n\le40$;
  4. the Lemma 2 threshold against HG Cor. A3, $9\le n\le60$;
  5. the open-step value $k'=n-5$ in the ranges of Theorems U and E, honest and projective, $9\le n\le60$.
- Not computed: Proposition 5(c) and Theorem H are paper proofs. No census or search was run.

## 7. What this changes on the wall map

- **Lead (RU)** (IDEAS; PLAN-wall §4, "families with $r_0\le2$") is not settled. Decided:
  - the elliptic-surface mechanism is dead for $k\ge2$ (Proposition 5);
  - covering families need a moving generator (Lemma 2), a non-isotrivial column curve (Lemma 1), helper or pair curves of genus $\ge2$ (Theorem H), and ramified helper maps over elliptic bases.

  The new break point is (BP), on $r_0=3$ varieties.
- **Repair.** Helper Gonality Cor. A3 is superseded by Lemma 2, which starts at $n\ge5$ with an exponential range.
- **Scope.**
  - Only covering families are treated. Non-covering families and sporadic points are untouched, e.g. the density families of `notes/algebraic/Wall-Governing-Field.md` §4.1.
  - All statements are geometric, over $\overline{\mathbb Q}$. They bear on square certificates for $P_{\rm Alg}$ (Arena B); $M$ and $M_8$ are untouched.
- **Wall.** The status is unchanged, and no root is acquired.

## References

- [La] R. Lazarsfeld, *Lectures on linear series*, in Complex Algebraic Geometry (Park City 1993), IAS/Park City Math. Ser. 3, AMS 1997, Exercise 4.12.
- [Po] B. Poonen, *Gonality of modular curves in characteristic p*, Math. Res. Lett. 14 (2007), Appendix, Prop. A.1.
- [Ma] Yu. I. Manin, *Rational points of algebraic curves over function fields*, Izv. Akad. Nauk SSSR Ser. Mat. 27 (1963).
- [Gr] H. Grauert, *Mordells Vermutung über rationale Punkte auf algebraischen Kurven und Funktionenkörper*, Publ. Math. IHÉS 25 (1965).
- T. Shioda, *On the Mordell–Weil lattices*, Comment. Math. Univ. St. Paul. 39 (1990); K. Oguiso, T. Shioda, *The Mordell–Weil lattice of a rational elliptic surface*, Comment. Math. Univ. St. Paul. 40 (1991).
- J. Kollár, *Rational Curves on Algebraic Varieties*, Springer 1996.
- F. Bastianelli, P. De Poi, L. Ein, R. Lazarsfeld, B. Ullery, *Measures of irrationality for hypersurfaces of large degree*, Compositio Math. 153 (2017) (covering gonality).
- Repo: `notes/algebraic/Wall-Joint-Families.md` (Lemma 1, Theorems U and E, §7), `notes/algebraic/Wall-Joint-Variety.md` (B, B$^{\rm proj}$), `notes/algebraic/Wall-Helper-Gonality.md` (Theorem A, Cor. A3, Remark 3.1), `notes/algebraic/Wall-Odd-Towers-General.md` §5, `notes/algebraic/Wall-Elliptic-Shifts.md`, `notes/algebraic/Wall-Nearby-Poles.md`, `notes/algebraic/Wall-Governing-Field.md` §4, `notes/algebraic/Audit-Reciprocal-Lift-4.md` §3.
