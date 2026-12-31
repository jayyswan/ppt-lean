# (BP) of RU Families: horizontal helper curves of gonality below $n/2$ are excluded

2026-12-31 · Claude Code (Opus 5.5) · Front 4 (Arena B family node) · [proof-review] unless marked

**Short answer.**
1. **Theorem K [proof-review].** Let $n\ge6$ and $a=\lfloor(n-4)/2\rfloor$. Take a covering family of curves on $X_{n,3}$ (or on
   $X_{n,3}/\langle c_3\rangle$) whose members are horizontal for the cross-ratio $\lambda$. If, on the general member $C$, some point of a
   general gonal fibre has a $\lambda$-value shared by no other point of that fibre, then $\operatorname{gon}C\ge a+2$, about $n/2$. This
   holds in particular when the gonal map and $\lambda|_C$ together embed $C$ birationally.
2. **Corollary BP$_{1/2}$.** At $r_0=2$ (helper degree $k=n-4$), covering families of rational curves on $X^{\rm ho}_{2,k}$ or
   $X^{\rm pr}_{2,k}$ are excluded when the helper curves have gonality $\le a+1$ and satisfy the condition in 1. So (BP) at $r_0=2$ is now
   open only for helper curves of gonality between about $n/2$ and $n-4$, or with every gonal fibre paired up in $\lambda$.
3. **Relation to MOG$_3$.** The horizontal case of (BP) follows from centered (MOG$_3$; $F$) with $F(n)>2k(k-1)$, by Moving Gonality
   §4.2 (one constant form). So the two routes are not independent. (BP) is the covering-family special case, and the covering
   hypothesis is exactly what Theorem K uses. That is why a gonality bound is provable here and not for single curves.
4. At $r_0=1$ (needs gonality $>k(k-1)$) and at gonality $\ge n/2$ the method stops. The canonical system of $X_{n,3}$ is pulled
   back from the $\lambda$-line with degree $(n-4)/2$, and the open-step variety $X^{\rm pr}_{3,n-5}$ has no known canonical forms
   (Joint Variety §4 LP).

The wall is unchanged and no root is acquired.

---

## 0. Relevance gate

**Uniform statement.** (BP) of [RU Families](Wall-RU-Families.md) §5: the covering gonality of the $r_0=3$ variety with $k'=n-5$
helpers exceeds $k$ ($r_0=2$), resp. $k(k-1)$ ($r_0=1$), on horizontal curves. A proof settles lead (RU) negatively at the open
step. Together with Joint Families U and E, no rational or genus-one family of solutions would then exist at the open step for any $r_0$.

**Prior work read.** RU Families (Lemmas 1–4, Theorem H, (BP)); Joint Variety §§1–6 (canonical class (1.1), discrepancies (2.1),
Theorem C's LP failure at $k=n-5$); Joint Families Lemma 1 ($\kappa(X_{n,3})=1$, Iitaka fibration $\lambda$, $|mK|\supseteq\lambda^*|\mathcal O(m(n-4)/2)|$);
Helper E0 (BP ≠ (T-E$_0$)); BDELU covering-gonality method as used in [Engine S Conductor](Wall-Engine-S-Conductor.md) §6.
Prior work has no bound on horizontal covering gonality.

**Mechanism (named before writing).** Bastianelli's Cayley–Bacharach theorem for gonal fibres of covering families, applied to the
part of $|K|$ pulled back from the base of the Iitaka fibration. Points with distinct $\lambda$-values are separated by sections of
$\mathcal O(a)$ on $\mathbb P^1_\lambda$.

**Falsifiable test.** The argument fails if $|K_{\widetilde X_{n,3}}|$ does not contain $\lambda^*|\mathcal O(a)|$ times a form that is nonzero
at a general point. It also fails if the gonal fibres of horizontal curves can always be paired in $\lambda$. The first is checked in §1.
The second is a genuine exception and is kept in the statement.

## 1. The canonical forms of $X_{n,3}$

**Lemma 1 (sections) [proof-review; from Joint Families Lemma 1].** Let $n\ge6$ be even, $a=(n-4)/2$, and $\widetilde X$ a resolution of
$X_{n,3}$ through the wonderful model of Joint Variety §2. There is a holomorphic top form $\omega_0$ on $\widetilde X$, nonzero on a dense open
set $U$, such that $\omega_0\cdot\lambda^*H^0(\mathbb P^1,\mathcal O(a))\subseteq H^0(\widetilde X,K_{\widetilde X})$. The same holds on a resolution of
$X_{n,3}/\langle c_3\rangle$ (third column up to sign).

*Proof.* By Joint Variety (2.1) a polynomial $P$ of $w$-degree $d=n-4$ gives a section of $K_{\widetilde X}$ iff
${\rm ord}_{\widetilde E_F}P\ge e_F$ for every flat with $e_F>0$, using canonical singularities (Reid–Tai) to extend. For three columns the
only such flats have $b=3$, $4\le a_F\le n-1$, with $e_F=a_F-3\le n-4$. Every monomial $(z_1-z_2)^\alpha(z_2-z_3)^\beta$ with
$\alpha+\beta=a$ has degree $n-4$ and order $\ge2a=n-4$ along those flats (Joint Families Lemma 1). These monomials are
$\lambda^*$ of a basis of $H^0(\mathcal O(a))$ times $\omega_0:=\omega\cdot(z_2-z_3)^a$, where $\omega$ is the residue form. The form $\omega_0$ vanishes only on
$\{z_2=z_3\}$ and exceptional divisors.

For $\langle c_3\rangle$: the sign change of column 3 acts on the ambient volume form by $(-1)^n$ and fixes the quadrics. So for $n$ even
$\omega$ is invariant, and the monomials are invariant. Lemma 4 of RU Families shows that the branching changes create no new positive
requirement, with the Reid–Tai caveat for isolated fixed points recorded there. $\square$

**Remark (sharpness).** At the flat $A=[n]\setminus\{i_0\}$, $B=[3]$ the requirement is the full degree $n-4$. So every section lies in
$I_F^{\,n-4}$ for each $i_0$ (up to the relations of $X$), which forces it to be a polynomial in column differences. This suggests that
$h^0(K)=a+1$ exactly. Not needed below.

## 2. Theorem K

**Cayley–Bacharach input** (Bastianelli; BDELU, Compositio 2017, Thm 1.10, used in the repo for Engine S). Let $Y$ be smooth projective, covered
by a family of curves of gonality $c$. For a general point $x$, a general member $C\ni x$ with a gonal map $f$, and the fibre
$F=f^{-1}f(x)=\{x_1,\dots,x_c\}$, the points of $F$ satisfy the Cayley–Bacharach condition with respect to $|K_Y|$: every canonical
section vanishing at all but one of them vanishes at the last one. Moreover, all $x_i$ lie in any prescribed dense open set. The incidence
of ordered fibre points is irreducible, because the monodromy of $f$ is transitive, so each $x_i$ is a general point.

**Theorem K.** Let $n\ge6$, $a=\lfloor(n-4)/2\rfloor$, and let $\{C\}$ be a covering family of curves on $X_{n,3}$ or $X_{n,3}/\langle c_3\rangle$ with
$\lambda|_C$ nonconstant. Suppose a general gonal fibre $F$ of a general $C$ contains a point $x_1$ whose value $\lambda(x_1)$ differs from
$\lambda(x_j)$ for all $x_j\in F$, $j\ne1$. Then $\operatorname{gon}C\ge a+2$.

*Proof.* Take $n$ even. (For odd $n$, apply the even case to the image family on $X_{n-1,3}$, obtained by forgetting one row.
This map preserves $\lambda$ and contracts only vertical curves, so the images are $\lambda$-horizontal, cover, and have no larger gonality.
For odd $n$ the theorem is therefore stated with the fibre condition imposed on the image curves.)

Let $c=\operatorname{gon}C$, and let $b_1=\lambda(x_1),b_2,\dots,b_r$ be the distinct $\lambda$-values on $F$. Then $r\le c$, and $b_1$ is taken only at $x_1$. All
$x_i$ lie in $U$ (Lemma 1). Suppose $c\le a+1$. Then $r-1\le a$, so there is $s\in H^0(\mathcal O(a))$ with $s(b_j)=0$ for $j\ge2$ and $s(b_1)\ne0$.
The canonical section $\omega_0\lambda^*s$ vanishes at $x_2,\dots,x_c$ but not at $x_1$, against Cayley–Bacharach. So $c\ge a+2$. $\square$

**The excluded case.** If every $\lambda$-value on a general gonal fibre is taken at least twice, then Cayley–Bacharach holds automatically
for the sections $\omega_0\lambda^*s$, and Theorem K says nothing. In that case $(f,\lambda|_C):C\to\mathbb P^1\times\mathbb P^1$ has degree $\ge2$ onto its
image, and both $f$ and $\lambda|_C$ factor through the image curve. Example: curves invariant under an involution of $X_{n,3}$ over
$\mathbb P^1_\lambda$ (a translation by $E'_\lambda[2]$ in one row, say) with an invariant gonal map.

## 3. Corollary BP$_{1/2}$ for (BP) at $r_0=2$

Let $n\ge9$, $k=n-4$, and let $\{R\}$ be a covering family of rational curves on $X^{\rm ho}_{2,k}$ or $X^{\rm pr}_{2,k}$. Let $B'_R$ be the helper curves.
By RU Families Lemma 3 they cover the $r_0=3$ variety $X_{n,3+(n-5)}/S_{n-5}$, resp. its projective version, and
$\operatorname{gon}B'\le k$. On $B'$ the cross-ratio of the columns $0,1,t$ is $\lambda=t$. It is nonconstant: honest case by RU Families Lemma 1; projective
case because a constant $t$ makes the helper column rational, against the irreducible orbit of degree $k\ge2$.

Project to $X_{n,3}$ (projective: $X_{n,3}/\langle c_3\rangle$) by keeping the columns $0,1,t$. The images form a covering family of
$\lambda$-horizontal curves, of gonality $\le\operatorname{gon}B'$. By Theorem K:

> **(BP$_{1/2}$)** If the helper curves have gonality $\le a+1=\lfloor n/2\rfloor$ and satisfy the fibre condition of Theorem K after
> projection, the family does not exist.

With the genus-one exclusion of Theorem H, (BP) at $r_0=2$ remains open only for helper curves of genus $\ge2$ and gonality in
$[\lfloor n/2\rfloor+1,\,n-4]$, or with paired gonal fibres. For elliptic bases, $\operatorname{gon}B'\le2k$, and the same window applies with the
upper end $2(n-4)$.

**Is this a smaller break (AGENTS §5.7–8)?** (BP) asked for gonality $>n-4$ on all horizontal helper curves. Now gonality $\le n/2$ is
excluded uniformly in $n$, under a stated genericity condition. A proof on the remaining window would settle (BP) at $r_0=2$, hence lead
(RU) at $r_0=2$, which is a node of the wall map. This is not the exceptional set of a one-step no-go.

**$r_0=1$.** (BP) needs gonality $>k(k-1)$ on ordered-pair curves. Theorem K gives about $n/2$, far below. Open.

## 4. Why the bound stops at $n/2$, and the relation to MOG$_3$

- **Budget.** $K_{X_{n,3}}$ has $w$-degree $n-4$, and the flats next to the vertex force every section to be a polynomial in column
  differences (Remark in §1). So the canonical system is $\lambda^*|\mathcal O((n-4)/2)|$ plus a fixed part, and Cayley–Bacharach cannot
  separate more than $a+1$ points. More would need canonical forms on the helper variety $X^{\rm pr}_{3,n-5}$ itself. There the polynomial
  certificates already fail to give bigness (Joint Variety §4: LP optimum $<1$ for $9\le n\le20$). The relative-theta divisor of Joint
  Variety §6 is the missing object in both places.
- **Vertical curves are cheap.** $X_{n,4}\to X_{n-1,4}$ has Humbert-curve fibres of gonality 4, so $\operatorname{cov.gon}X_{n,4}\le4$. Every useful
  statement must be relative to the column moduli, as (BP) and Theorem K are.
- **Merge with MOG$_3$.** On the curve of ordered helper pairs, of gonality $\le k(k-1)$, the forms $X^2+1$ (honest), $X^2+t$ (honest at
  $r_0=2$) and $X^2+t'$ (projective, honest after a quadratic base change) are honest at the $n$ slots $\sqrt{Y_i}$. The ratio $t/t'$ is
  nonconstant, so they are not Möbius-constant (Moving Gonality §4.2, constant-form case). Hence (MOG$_3$; $F$) with $F(n)>2k(k-1)$ implies
  horizontal (BP) at $r_0=2$. The converse fails: (BP) only concerns covering families, and Theorem K uses that hypothesis essentially (the
  fibre points are general). Single curves through special configurations, the (MOG$_3$) and (T-E$_0$) cases, are untouched.

## 5. What this changes

- **New [proof-review]:** Theorem K (horizontal covering gonality of $X_{n,3}$ is $\ge\lfloor n/2\rfloor$ under the fibre condition) and Corollary
  BP$_{1/2}$. (BP) at $r_0=2$ is reduced to the window $(n/2,\,n-4]$ plus paired gonal fibres.
- **Recorded:** (BP) horizontal ⇐ centered (MOG$_3$) with $F(n)>2k(k-1)$; the routes merge on single curves, and (BP) is the covering part.
- **Not settled:** (BP) at $r_0=1$; the window; the paired case; the wall.
- **Next.** To push past $n/2$, find canonical (not pluricanonical) forms on $X^{\rm pr}_{3,n-5}$ or on $X_{n,4}/N_h$ that separate points in
  distinct fibres over the column moduli $M_{0,5}$ (Humbert picture of [Humbert Arrays](Wall-Humbert-Arrays.md) §1: fibre forms
  come from the five elliptic quotients, and the base twist is $\sum_p n_pC_p$ on the del Pezzo $\overline M_{0,5}$). Through the pair
  curve this route needs gonality $>k(k-1)$, so it only helps if the base twist has degree of order $n^2$. A degree count first:
  $w$-degree $2n-6$ on $X_{n,4}$ suggests it does not, which would close this extension.

## 7. Continuation (same day): the fibre condition, and what closing the window needs

**7.1 The fibre condition is a birationality condition [proof-review].** For a curve $C$ with a degree-$c$ map $f$ and $\lambda|_C$ of
degree $e$, let $\delta$ be the degree of $(f,\lambda|_C):C\to\mathbb P^1\times\mathbb P^1$ onto its image. Then the hypothesis of Theorem K
holds iff $\delta=1$.
- If $\delta=1$, a general point $x$ is the only point with its value of $(f,\lambda)$. So no other point of its $f$-fibre has its $\lambda$-value.
- If $\delta\ge2$, every point shares its $(f,\lambda)$-value.

Since both $f$ and $\lambda|_C$ factor through the image, $\delta\mid c$ and $\delta\mid e$. **So the condition holds automatically when
$\gcd(c,e)=1$**, for instance when the gonality is prime and does not divide $\deg\lambda|_C$. Theorem K is restated: horizontal covering
families with $(f,\lambda|_C)$ birational onto its image have $\operatorname{gon}\ge\lfloor(n-4)/2\rfloor+2$.

In the paired case ($\delta\ge2$), every canonical form of $X_{n,3}$ is constant along $\lambda$-fibres (the fibres are abelian varieties
modulo $\pm$, and $K$ is trivial on them). So Cayley–Bacharach holds automatically, and no argument through $|K_{X_{n,3}}|$ can treat
this case. I tried passing to a quotient $X_{n,3}/\langle g\rangle$ by a fibrewise involution that preserves the curve. It fails: a single
coordinate sign $w_{ij}\mapsto-w_{ij}$ makes the residue form anti-invariant. The cheapest anti-invariant correction $w_{ij}\cdot M$, with $M$ a
monomial in column differences, misses the flat $A=[n]\setminus\{i\}$, $B=[3]$ by one order. Relaxing one entry makes the quotient
uniruled (row $i$ then lies on a conic), so this was expected.

**7.2 The window is a factor-two budget gap [proof-review].** Cayley–Bacharach is not limited to gonal maps. The trace argument works for
any covering family of maps $C\to\mathbb P^1$ of fixed degree. At $r_0=2$ the helper curve carries the degree-$k$ map $\rho:B'\to\Gamma$, whose
fibres are the $k$ helper conjugates with pairwise distinct $\lambda=t_j$. For $\rho$ the fibre condition holds, but Theorem K only says
$k\ge a+2$, which is true. To exclude every helper curve of gonality $\le k=n-4$ by this method, one needs canonical forms of the shape
$\eta\cdot\lambda^*H^0(\mathcal O(a'))$ with $a'\ge n-5$ on a variety through which the helper curves pass horizontally. $X_{n,3}$ gives only
$a=(n-4)/2$, and that is sharp up to the Remark of §1. Every flat next to the vertex forces a canonical section to be a polynomial in
column differences.

**7.3 A simpler sufficient target for $r_0=2$, rational families (recorded, not new as a method).** If a resolution of
$X^{\rm ho}_{2,n-4}$ (resp. $X^{\rm pr}_{2,n-4}$) has one nonzero canonical form, it is not uniruled. Then (RU) at $r_0=2$ for rational
families holds outright, with no gonality window and no fibre condition. This is the canonical-form question of Joint Variety §4 at
$r_0=2$, where no table exists yet. The $r_0=3$ projective LP already fails to reach $t=1$ in the window (Joint Variety §4: optimum
$0.97$ at $n=9$), so polynomial certificates are not expected to give it. Like the relative-theta divisor of Joint Variety §6, it needs
non-polynomial forms.

**Status after the continuation.** The genericity condition is now explicit ($\delta=1$, automatic for $\gcd(c,e)=1$), and the paired
case is shown out of reach of canonical forms of $X_{n,3}$. The window $(n/2,n-4]$ is a budget gap of exactly a factor two in the
$\lambda$-degree of canonical forms. Neither is closed. Both close by the same missing object: canonical forms on the helper variety beyond
polynomials in $w$. That object also decides Joint Variety's Theorem C at $k=n-5$. This is the convergence point of (BP), (RU) and Theorem C.

## 6. Checks

Paper proofs only. Lemma 1 rests on the exact certificate `check_lemma1` of Joint Families. The sign computation for $\langle c_3\rangle$ is
in §1. No computation was run in this session. The Cayley–Bacharach theorem is cited (BDELU Thm 1.10), not re-proved.

## References

- F. Bastianelli, P. De Poi, L. Ein, R. Lazarsfeld, B. Ullery, *Measures of irrationality for hypersurfaces of large degree*, Compositio Math. 153 (2017), Thm 1.10.
- F. Bastianelli, *On symmetric products of curves*, Trans. AMS 364 (2012) (Cayley–Bacharach for gonal fibres).
- Repo: [RU Families](Wall-RU-Families.md), [Joint Variety](Wall-Joint-Variety.md), [Joint Families](Wall-Joint-Families.md), [Moving Gonality](Wall-Moving-Gonality.md), [Humbert Arrays](Wall-Humbert-Arrays.md).
