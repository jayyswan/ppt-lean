# Wall-Chebyshev-Moment: the Chebyshev moment surface — exact singularities, canonical sections, a one-step exclusion that sees totally real targets

2026-12-22 · Claude Code · R5 line, after [Tschirnhaus Stable](Wall-Tschirnhaus-Stable.md) (TS) and [Tschirnhaus Adjoint](Wall-Tschirnhaus-Adjoint.md) ·
full $P$-toolkit, engines: Chebyshev trinomial (`T7`, B = D = 0 slice of Engine S) and Engine S $(p,1)$.
Results are `[proof-review]` unless tagged otherwise.
Script: `scripts/WALL_chebyshev_moment.py` (output `scripts/WALL_chebyshev_moment_out.txt`), `[exact]` except Part 6 `[numerical]`.

**Result in one paragraph.** The R5 one-step exclusions (Loop3, TS, Adjoint) are about the engines $x^D=q(x)$ with
$\deg q\le m$. By Rolle, such a polynomial has at most $m+2$ distinct real roots, so **these exclusions never touch a totally real
target** (§6). Totally real $S_d$ targets are exactly the targets of Wall-Sym. The engine that reaches them in every degree is the
Chebyshev/Engine S family. By S43.1′ `[proof-audited]`, the goal is equivalent to $P$-points on the Chebyshev moment surfaces
$M_{n,K}$. This note transfers the TS machinery to $M_n$:
1. **Lemma Q.** Let $f=T_n+ax+c$. Then $\gcd(f,f')$ divides the quadratic $q=n^2(1-(ax+c)^2)-a^2(1-x^2)$. This comes from the
   Chebyshev identity $n^2(1-T_n^2)=(1-x^2)T_n'^2$. So $f$ has deficiency $\le2$, except at the two points $(a,c)=(0,\pm1)$.
2. **Prop. S.** The closure $\bar M_n\subset\mathbb P^n$ is a normal, irreducible complete-intersection surface. It is smooth except over
   $(0,\pm1)$. There every singular point is a cone over a smooth Humbert curve of genus $1+2^{r-3}(r-4)$, with discrepancy $3-r$, where
   $r\in\{\lfloor n/2\rfloor,\lceil n/2\rceil-1\}$. This explains, and settles, the open audit gap S118.4 for $M_{n,K}$.
3. **Theorem K.** $\operatorname{cov.gon}(\bar M_n)\ge\gamma_n:=m_n-(n-1)\lceil(\lfloor n/2\rfloor-3)/2\rceil+2\sim n^2/4$, where
   $K=\mathcal O(m_n)$ and $m_n=(n-2)(n-1)/2-n-1$. The cheap adjoint section is a power of the coefficient $a$, which vanishes at
   both bad points.
4. **Amendment to TS (Lemma 4′).** On a fixed $A_D$-curve, the genus-0 alternative needs a pencil of degree $\ge1+\sqrt{D!/168}$.
   So the (GP$_0''$) clauses of TS Theorem Q(b) and Theorem C ($\delta=c_3+1$) are **vacuous**. Q(b) becomes a full exclusion.
5. **Theorem Ch** (Chebyshev analogue of TS Theorem Q). For $n\ge9$ and each degree bound $d$, outside finitely many targets, no
   curve on the twisted moment surface over an $\mathfrak S_n$-field carries a pencil of degree $<\gamma_n$ over that field. **Any
   signature, in particular totally real.** No (GP$_0''$) and no surface exception remain.
6. **Prop. N (Engine S).** The natural model of the Engine S $(p,1)$ Tschirnhaus 3-fold is **not normal** for $p\ge4$. It is singular
   along a divisor $\Sigma_0$ (a cluster of $p-1$ roots at $z=0$, i.e. $t=i$), where $(p-2)!$ smooth branches meet. The
   S94.4/S118.4 picture (isolated $\mu_p$-doubled points) is incomplete. The transfer of Theorem K to Engine S stops at the
   conductor of this branch germ: **break point (ES-c)**.

---

## 0. Relevance gate (AGENTS §5)

- **(i) Uniform statement.**
  - For all $n\ge9$: can a one-step construction through the Chebyshev engine give a target of degree $n$ with group
    $\supseteq A_n$? The step's base is an $\mathfrak S_n$-field, and the Tschirnhaus point lies on a curve in $M_{n,f}$ with a pencil of
    bounded degree. Targets of every signature count.
  - This is the TS question for the engine whose $P$-points are **equivalent to the goal** (S43.1′). TS's own engines cannot reach
    totally real targets (§6).
  - Secondary: the canonical-class row of S94.4 for $M_{n,K}$ and Engine S, open since audit S118.4.
- **(ii) Outcomes.**
  - *Positive:* a covering-gonality bound $>n$ for $\bar M_n$ that survives its singularities. Then the TS exclusion extends to an
    engine that does hit totally real targets. The node "R5 one-step, totally real" moves from *no result* (every R5 exclusion so
    far is vacuous there) to *excluded below pencil degree $\gamma_n$*.
  - *Negative:* the singularities kill the bound. Then the gap S118.4 is real, and it names the singularities a $P$-construction
    through the Chebyshev engine would exploit.
- **Mechanism named in advance.** TS Lemma 1 bounded the repeated roots by a polynomial identity ($XF'-DF$). The Chebyshev ODE
  should give the analogous identity, and so the exact singular locus. Adjoint sections then come from functions of the
  parameters $(a,c)$ vanishing at the bad parameter points.
- **Pre-registered failure point.** The singular locus could be positive-dimensional, or its points could be non-isolated in
  $(a,c)$. Then no fixed low-degree function would vanish there to the required order.
  - **It did not fail for $M_n$.** The locus lies over two points.
  - **It did fail for Engine S.** The singular locus contains a divisor (Prop. N).

## 1. Setting

- $T_n$ is the Chebyshev polynomial and $f_{a,c}=T_n+ax+c$. Write $\phi_{a,c}=2^{1-n}f_{a,c}$ for the monic normalization.
- $M_n=\{y\in\mathbb A^n:\ \prod_i(x-y_i)=\phi_{a,c}(x)\text{ for some }(a,c)\}$ is the surface of labelled root vectors. Equivalently,
  $e_k(y)=t_k$ for $1\le k\le n-2$, where $t_k$ are the fixed coefficients of $2^{1-n}T_n$ (so $t_k=0$ for odd $k$).
- $\pi:M_n\to\mathbb A^2_{a,c}$ is the quotient by $S_n$. It is finite and flat of degree $n!$, with $a,c$ affine-linear in
  $e_{n-1}(y),e_n(y)$.
- $\bar M_n\subset\mathbb P^n$ (coordinates $y_0,y_1,\dots,y_n$) is cut out by the homogenized equations
  $F_k=e_k(y)-t_ky_0^k$, $1\le k\le n-2$. $S_n$ permutes $y_1,\dots,y_n$.
  - At infinity, $\bar M_n\cap\{y_0=0\}=\{e_1=\dots=e_{n-2}=0\}=X_n$ is the trinomial curve of `Wall-Loop` §1.
- $M_{n,f}$ is the twist by the $S_n$-torsor of a degree-$n$ target $f$, as in TS (1.1).
  - Its affine points over $E$ are Tschirnhaus points $y=\sum c_i\alpha^i$ ($c_i\in E$) whose characteristic polynomial is a
    Chebyshev trinomial.
  - Its points at infinity are the trinomial Tschirnhaus points (curve $T_f$).
- S43.1′ (`[proof-audited]`, CLAIMS): the goal holds iff every $M_{n,K}$ ($K$ primitive of odd degree $n\ge9$ over $P$) has a
  $P$-point with a real conjugate in $[-1,1]$.

## 2. Lemma Q and the singularities

> **Lemma Q** `[proof-review]`, elementary; identity `[exact]` for $n\le30$ (script Part 1); locus `[exact]` for $5\le n\le12$
> (Part 2, Gröbner bases of the principal subresultant coefficients). Let $n\ge2$ and $L=ax+c$. Then
> $$q(x):=n^2(1-L^2)-a^2(1-x^2)\ \in\ (f,f')\,\mathbb C[a,c][x].$$
> Hence $\gcd(f,f')\mid q$. Write $\operatorname{def}(f)=\deg\gcd(f,f')=n-\#\{\text{distinct roots}\}$. Then:
> - $a\ne0$: $\operatorname{def}(f)\le2$;
> - $a=0$, $c\ne\pm1$: $\operatorname{def}(f)=0$;
> - $(a,c)=(0,\pm1)$: $\operatorname{def}(f)=r_\pm$, all multiple roots are double, and $(r_+,r_-)=(\lfloor n/2\rfloor,\lceil n/2\rceil-1)$.
>   For $f=T_n+c$ these double roots are the critical points $\xi$ of $T_n$ with $T_n(\xi)=-c$.

*Proof.*
- Put $x=\cos\theta$. Then $(1-x^2)T_n'^2=n^2\sin^2n\theta=n^2(1-T_n^2)$.
- Substitute $T_n=f-L$ and $T_n'=f'-a$:
  $$q=n^2(f^2-2fL)+(1-x^2)(f'^2-2af').$$
- $q$ has coefficients $-a^2(n^2-1)$, $-2n^2ac$, $n^2(1-c^2)-a^2$. So $q\equiv0$ iff $a=0$ and $c^2=1$. Otherwise $\deg q\le2$, and
  $\deg q=0$ when $a=0$.
- At $a=0$, $c=\pm1$, the roots of $\gcd(T_n+c,T_n')$ are the critical points of $T_n$ with value $-c$. These are $\cos(j\pi/n)$ with
  $(-1)^j=-c$. They are double, because $T_n''$ and $T_n'$ have no common root (the roots of $T_n'$ are simple). Count $j$. $\square$

> **Prop. S** (singularities of $\bar M_n$) `[proof-review]`; local model `[exact]` for $7\le n\le12$ (Part 3).
> - (a) $\bar M_n$ is a normal, irreducible complete intersection of degrees $1,2,\dots,n-2$ in $\mathbb P^n$, with $K=\mathcal O(m_n)$.
> - (b) It is smooth at infinity, and smooth at every affine point over $(a,c)\ne(0,\pm1)$. Over $(0,\pm1)$ it is smooth iff $r_\pm\le2$.
> - (c) Let $x\in\pi^{-1}(0,c_0)$ with $r=r_\pm\ge3$. Then $(\bar M_n,x)$ is analytically
>   $\{z\in\mathbb C^r:\ z_i^2=\delta_i(z_1^2,z_2^2),\ 3\le i\le r\}$, with $\delta_i=\alpha_iu+\beta_iv+O(2)$ and the $r$ points
>   $(1:0),(0:1),(\alpha_i:\beta_i)$ of $\mathbb P^1$ pairwise distinct.
> - (d) One blow-up of $x$ resolves it. The exceptional curve is the Humbert curve $H_r$, the smooth complete intersection of $r-2$
>   diagonal quadrics in $\mathbb P^{r-1}$: degree $2^{r-2}$, $K_{H_r}=\mathcal O(r-4)$, genus $1+2^{r-3}(r-4)$. Its discrepancy is $3-r$.
>   So $x$ is an $A_1$ point for $r=3$, simple elliptic for $r=4$, and not log canonical for $r\ge5$.

*Proof.*
- **(b), affine part.**
  - By Newton, $(e_1,\dots,e_{n-2})$ and $(p_1,\dots,p_{n-2})$ differ by a polynomial automorphism of $\mathbb A^{n-2}$. So the Jacobian rank is
    $\operatorname{rank}(j\,y_i^{j-1})_{j\le n-2}=\min(n-2,\#\text{distinct }y_i)$ (TS Lemma 1).
  - By Lemma Q, $\#\text{distinct}\ge n-2$ off $(0,\pm1)$. Over $(0,\pm1)$ it is $n-r_\pm$.
- **(b), at infinity.**
  - $\partial F_k/\partial y_0=-kt_ky_0^{k-1}$ vanishes at $y_0=0$ for $k\ge2$, and $t_1=0$.
  - The remaining block is the Jacobian of $e_1,\dots,e_{n-2}$ at a point of $X_n$. A nonzero trinomial has at most one double
    root (TS Lemma 1 with $m=1$), so the rank is $n-2$.
- **(a).**
  - The homogenized scheme meets $\{y_0=0\}$ in the curve $X_n$, so no component lies at infinity. It is the closure of $M_n$, a
    complete intersection, hence Cohen–Macaulay and connected.
  - By (b)–(c) the singular set is finite, so $R_1+S_2$ holds: the scheme is normal. Normal and connected implies integral.
    (This does not use the unchecked S81.2.)
  - Adjunction gives $K=\mathcal O(\sum_{k\le n-2}k-n-1)=\mathcal O(m_n)$.
- **(c).**
  - Near $\phi_0=\phi_{0,c_0}$ with double roots $\xi_1,\dots,\xi_r$, Hensel splits $\phi=\prod_iQ_i\cdot h$. Here $Q_i$ is a monic quadratic
    near $(x-\xi_i)^2$, and $h$ has simple roots.
  - The labelled-root map is locally the product of the maps $(y_{i1},y_{i2})\mapsto Q_i$, which are double covers branched on
    $\operatorname{disc}Q_i=(y_{i1}-y_{i2})^2$, times a local isomorphism. So, with $z_i=y_{i1}-y_{i2}$ and $c'=c-c_0$,
    $$M_n\cong\{(a,c',z):\ z_i^2=\delta_i(a,c')\},\qquad\delta_i(a,c')=\lambda_i(\xi_ia+c')+O(2),\ \lambda_i\ne0 .$$
  - The linear term holds because the perturbation $ax+c'$ shifts $Q_i$ by $(a\xi_i+c')/h_0(\xi_i)$ to first order.
  - The $\xi_i$ are distinct, so the linear forms $\xi_ia+c'$ are pairwise independent. Taking $u=\delta_1$, $v=\delta_2$ as coordinates gives (c).
  - `[exact]` check: the lowest homogeneous part of $\operatorname{disc}_x(f_{a,c_0+c'})$ is $\prod_i(\xi_ia+c')$, of degree $r$, squarefree
    (Part 3).
- **(d).**
  - The initial forms $z_i^2-\alpha_iz_1^2-\beta_iz_2^2$ form a regular sequence, and they cut out the cone over $H_r$. $H_r$ is smooth
    iff the $r$ points of $\mathbb P^1$ are distinct: it is the $(\mathbb Z/2)^{r-1}$-cover of $\mathbb P^1$ branched at them.
  - So the blow-up is smooth along $E\cong H_r$, with $E|_E=\mathcal O_{H_r}(-1)$.
  - Adjunction: $K_{H_r}=(a_E+1)E|_E$, so $-(a_E+1)=r-4$ and $a_E=3-r$. $\square$

**Remark S.1.**
- (d) is exactly the "discrepancy $3-d$" of S118.4. Lemma Q shows these are **all** the singularities: there are no others at $a\ne0$
  and none at infinity.
- The bad points are where the trinomial is $T_n\pm1$, i.e. $\cos n\theta=\mp1$. These are the doubled roots of the $\mu_n$-type
  degeneration in the $w=e^{i\theta}$ picture: $2w^n(T_n\pm1)=(w^n\pm1)^2$. That is the Chebyshev shadow of the $\mu_p$-doubled points
  of Engine S.

## 3. Theorem K: canonical sections and covering gonality

> **Theorem K** `[proof-review]`, on BDELU Thm 1.10 (cited, as in TS). Let $n\ge7$, $r_n=\lfloor n/2\rfloor$,
> $k_n=\max(0,\lceil(r_n-3)/2\rceil)$, and $p_n=m_n-(n-1)k_n$. Then
> $$\operatorname{cov.gon}(\bar M_n)\ \ge\ \gamma_n:=p_n+2 .$$
> `[exact]` (Part 4): $\gamma_n>n$ for all $n\ge9$, and $\gamma_n\sim n^2/4$.

| $n$ | 9 | 10 | 11 | 12 | 13 | 15 | 20 | 30 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $m_n$ ($K=\mathcal O(m_n)$) | 18 | 25 | 33 | 42 | 52 | 75 | 150 | 375 |
| $r_n$ (worst bad point) | 4 | 5 | 5 | 6 | 6 | 7 | 10 | 15 |
| $\gamma_n$ (Theorem K) | 12 | 18 | 25 | 22 | 30 | 49 | 76 | 203 |
| S94.4's unproven $m_n+2$ | 20 | 27 | 35 | 44 | 54 | 77 | 152 | 377 |

*Proof.*
- Let $\mu:\tilde M\to\bar M_n$ blow up the singular points. By Prop. S(d),
  $$H^0(K_{\tilde M})=\{s\in H^0(\mathcal O_{\bar M_n}(m_n)):\ \operatorname{ord}_{E_x}(s)\ge r_x-3\text{ for every singular }x\}.$$
  ($\bar M_n$ is a complete intersection, so $\omega$ is invertible and the order is the order of a local function.)
- **The cheap section.** Let $A\in H^0(\mathcal O_{\mathbb P^n}(n-1))$ be the form with $A|_{\bar M_n}=a\cdot y_0^{n-1}$. It is affine-linear in $e_{n-1}(y)$
  and $y_0^{n-1}$, since the $x$-coefficient of $\phi_{a,c}$ is $2^{1-n}(t+a)$.
  - $a$ vanishes at **both** bad parameter points.
  - In the local model, $a$ is a linear form in $(u,v)=(z_1^2,z_2^2)$ up to a unit. So $\operatorname{ord}_E(A)=2$.
  - Hence $\operatorname{ord}_E(A^{k_n})=2k_n\ge r_x-3$ at every singular point.
- **$(\mathrm{BVA})_{p_n}$.**
  - For every $H\in H^0(\mathcal O_{\mathbb P^n}(p_n))$, $A^{k_n}H\in H^0(K_{\tilde M})$.
  - Let $U$ be the smooth locus of $\bar M_n$ minus $\{A=0\}$. It is nonempty, since $a\not\equiv0$ on $M_n$.
  - On $U$, $A^{k_n}$ is a unit, and degree-$p_n$ forms separate every subscheme of length $\le p_n+1$. So $K_{\tilde M}$ satisfies
    $(\mathrm{BVA})_{p_n}$ on $U$.
  - BDELU Thm 1.10 (open-set version, TS Lemma 2 / Adjoint Theorem D) gives $\operatorname{cov.gon}(\tilde M)\ge p_n+2$.
  - Covering gonality is a birational invariant. $\square$

**Remark K.1 (what this settles).** The $M_{n,K}$ row of S94.4 (canonical-class census, gap S118.4) is now proved with $\gamma_n$
in place of the unproven $m_n+2$. The consequence S94.4 wanted still holds: $\gamma_n>n$ for all $n\ge9$. The Engine S row is **not** settled. See §7.

**Remark K.2 (sharpness of the section).** The only symmetric functions of degree $<n-1$ are constant on $M_n$. So among
pullbacks from $(a,c)$, the power of $a$ is the cheapest section with the right vanishing. Non-symmetric forms vanishing on whole
$S_n$-orbits to order $r-3$ cost more: the Vandermonde has order exactly $r$ there and degree $n(n-1)/2>m_n$. The bound is not
claimed optimal.

## 4. Amendment to TS: Lemma 4′

> **Lemma 4′** `[proof-review]`, a strengthening of TS Lemma 4(a). In the setting of TS Lemma 4 ($C'$ a curve with faithful
> $A_D$-action, $D\ge7$), part (a) holds for every pencil degree
> $$\delta\ <\ 1+\sqrt{1+D!/168}.$$

*Proof.*
- TS's proof of Lemma 4 splits on the genus of the maximal free subfield $E^*$.
- Genus $\ge1$ gives $N_f\subseteq\hat\kappa_{C'}\mathbb Q^{[D]}$ with no hypothesis on $\delta$.
- Genus $0$ gives $\deg t\ge[F':E^*]=n$. By Hurwitz and Castelnuovo–Severi, as in TS, $(n-1)^2\ge g(Y)\ge1+D!/168$ ($g(Y)\ge2$, since $A_D$
  acts faithfully). So genus 0 is impossible once $\delta<1+\sqrt{1+D!/168}$.
- TS only used $\delta<D$, which is much weaker. $\square$

**Consequences** (`[exact]` inequality, Part 4: $c_m+1<1+\sqrt{D!/168}$ at the thresholds and beyond, for $m=2,\dots,8$):
- **TS Theorem Q(b) is a full exclusion.** For $D\ge8$, $\mathcal C_{2,d,c_2+1}=\varnothing$ outside a finite set $E_{D,d}$. The (GP$_0''$)
  alternative cannot occur ($c_2+1=8,13,19$ against $\ge17,48,149$ at $D=8,9,10$).
- **TS Theorem C**, $\delta=c_3+1$ version, ends in (c$'$) alone, now (c$''$) by the Adjoint note. There is no (GP$_0''$) clause.
- (GP$_0''$) survives only where the pencil degree is unbounded: Loop3's trinomial curve, for $1+\sqrt{g(Y)}\le n<N_{g(Y)}$.

## 5. Theorem Ch: the one-step exclusion for the Chebyshev engine

**Construction class $\mathcal C^{\rm Ch}_{n,d,\delta}$** (as TS §1, with $V$ replaced by $\bar M_n$). An integral curve $C\subset\bar M_{n,f}$ of
degree $\le d$ in $\mathbb P^n$, defined over a field $k''\subseteq\mathbb Q^{[n]}$, with a pencil $t:C\dashrightarrow\mathbb P^1$ over $k''$ of degree $\le\delta$
whose arithmetic monodromy lies in $\mathfrak S_n$. Affine points of $C$ in Hilbert-generic fibres of $t$ give Chebyshev trinomials
over $\mathbb Q^{[n]}$, and then $\alpha$ comes from one Chebyshev step.

> **Theorem Ch** `[proof-review]`. Let $n\ge9$ and $d\ge1$. There is a finite set $E_{n,d}$ of degree-$n$ fields with the following
> property. Let $\alpha$ be any target of degree $n$ with group $\supseteq A_n$ and $\mathbb Q(\alpha)\notin E_{n,d}$, **of any signature,
> in particular totally real**. Then
> $$\mathcal C^{\rm Ch}_{n,d,\gamma_n-1}=\varnothing .$$
> So no curve of degree $\le d$ on the twisted Chebyshev moment surface, defined over an $\mathfrak S_n$-field, carries a pencil of
> degree $<\gamma_n\ (\sim n^2/4)$ with $\mathfrak S_n$-monodromy over that field.

*Proof.* As for TS Theorem Q, with $\mathcal P=\mathcal P_{\gamma_n-1}$ on $\mathcal H=\mathrm{Hilb}^{\rm int}_{\le d}(\bar M_n)$.
- **Theorem SR applies.** Its proof uses only the Hilbert scheme of a projective $S_n$-variety with $S_n$ permuting coordinates, and
  the twist rule (1.1) (TS Remark SR.2). Smoothness is not used. Here $S_n$ permutes $y_1,\dots,y_n$ and fixes $y_0$.
- **(S1)** would give an $A_n$-stable subvariety of dimension $\ge2$, i.e. $\bar M_n$ itself, covered by curves of gonality
  $\le\gamma_n-1$. This contradicts Theorem K.
- **(S0)** $C'$ is $A_n$-stable.
  - Lemma 3 of TS holds verbatim (the only candidate sweep is $\bar M_n$). So $C'$ is one of finitely many curves $C'_i$.
  - **Faithfulness:** if $g\ne1$ in $A_n$ fixed $C'$ pointwise, then $C'\subset\{y_i=y_{g(i)}\}$ for some $i$. By $A_n$-stability and
    2-transitivity, $C'$ would lie in the small diagonal. But the small diagonal meets $\bar M_n$ in no point: affinely, $e_1=0$ forces $y=0$
    and then $e_2=0\ne t_2$; at infinity $(0:1:\dots:1)\notin X_n$.
- **Lemma 4′** applies with $D=n$: $\gamma_n-1<1+\sqrt{n!/168}$ (Part 4, all $n\ge9$). It gives $N_f\subseteq\hat\kappa_{C'_i}\mathbb Q^{[n]}$, which adds
  finitely many targets (TS Theorem SR, last line). $\square$

**Remarks.**
- The curve at infinity, $T_f$, is $S_n$-stable. It has gonality $\ge(n-2)!/2>\gamma_n$ (Lazarsfeld, `Wall-Loop` §1), so it carries no
  pencil in the class. Nothing needs to be excluded by hand.
- Compared with TS: there is no surface exception, because $\bar M_n$ is a surface, unlike the cubic case. After Lemma 4′, no (GP$_0''$)
  remains either. The pencil range $<\gamma_n\sim n^2/4$ is about half of TS's $c_2+2\sim D^2/2$. That is the price of the bad points.

## 6. Why this is the first R5 exclusion that touches totally real targets

> **Remark R** `[proof-review]`, elementary (Rolle). Let $F=X^D-q(X)$ with $\deg q\le m$. Then $F$ has at most $m+2$ distinct real
> roots. *Proof:* $F^{(m+1)}=\frac{D!}{(D-m-1)!}X^{D-m-1}$ has one distinct root, and each derivative loses at most one distinct real root.
> - Let $\alpha$ be totally real of degree $D$ over a real base $E$ with $[E(\alpha):E]=D$. Then all conjugates of a Tschirnhaus
>   coordinate $\beta=\sum c_i\alpha^i$ ($c_i\in E$) are real.
> - So $V_{k_m,f}(E)\cap U=\varnothing$ once $D>m+2$. Already $e_1=e_2=0$ forces $\sum\beta_j^2=0$.
> - The exclusions of TS Theorems Q, C and of the Adjoint note are therefore **automatically true** for totally real targets at a
>   step of full degree $D$. They have content only for targets with $\le m+2$ real conjugates, or at intermediate non-totally-real
>   steps of a tower.

- The R5 notes state their results "for any signature". That is correct. But the signature hypothesis is idle for a reason: these
  engines cannot produce totally real targets at all in one full-degree step. **Wall-Sym needs exactly those targets.**
- **The Chebyshev surface has the opposite behaviour.** For $|a|+|c|<1$, $T_n+ax+c$ has $n$ roots in $(-1,1)$, since $T_n$ alternates $\pm1$
  at $n+1$ points (Sturm samples `[exact]`, Part 5). So $\bar M_{n,f}(\mathbb R)$ is Zariski dense for totally real $f$, and Theorem Ch is a
  genuine restriction there.
- By S43.1′, $P$-points on $M_{n,K}$ with a conjugate in $[-1,1]$ are the goal. Theorem Ch says that over $\mathfrak S_n$-bases they cannot
  come in one step from bounded-degree curves with pencils of degree $<\gamma_n$, outside finitely many targets.

## 7. Engine S $(p,1)$: the attempt and its break point

Engine S $A\cos p\theta+B\sin p\theta+C\cos\theta+D\sin\theta+E$. With $z=e^{i\theta}$ it is the self-inversive slice of the pentanomials
$F=z^{2p}+b_1z^{p+1}+b_2z^p+b_3z^{p-1}+b_4$. The reading $t=\tan(\theta/2)$ is a coordinatewise Möbius map of $z$. That is birational on
labelled root spaces, so covering gonality can be computed on the $z$-model
$$W_p=\{e_k(z)=0:\ k\in[1,2p-1]\setminus\{p-1,p,p+1\}\}\subset\mathbb P^{2p-1},$$
a complete-intersection 3-fold with $K=\mathcal O(2p^2-6p)$ wherever adjunction applies.

**Transversality criterion** (exact; replaces TS Lemma 1's rank argument, because the index set is not an initial segment).
- Let $y$ be a root vector of $F$ with $r$ distinct roots and $g=F/\operatorname{rad}F$ (degree $\delta=2p-r$).
- The differential of $y\mapsto F$ has image $I_y=g\cdot\mathbb C[z]_{<r}$ and kernel of dimension $\delta$.
- So $\dim T_y\hat W_p=\delta+\dim\big(I_y\cap\langle1,z^{p-1},z^p,z^{p+1}\rangle\big)$, and $\hat W_p$ is smooth at $y$ iff this equals 4. Equivalently, the
  $\delta$ conditions "$g\mid G$" are independent on the 4-dimensional span.

> **Prop. N** `[proof-review]`; rank `[numerical]` for $p=4,\dots,7$ (Part 6). For $p\ge4$, $W_p$ is singular along the surface
> $\Sigma_0=\{p-1\text{ coordinates}=0\}$ (that is, $b_4=0$, $F=z^{p-1}(z^{p+1}+b_1z^2+b_2z+b_3)$). This is a divisor on the 3-fold, so $W_p$
> is **not normal**. Near a general point of $\Sigma_0$, $W_p$ has $(p-2)!$ smooth analytic branches.

*Proof.*
- **Singular.** At $y\in\Sigma_0$ general, $g=z^{p-2}$, $r=p+2$, and $I_y\cap\langle1,z^{p-1},z^p,z^{p+1}\rangle=\langle z^{p-1},z^p,z^{p+1}\rangle$. So
  $\dim T_y\hat W_p=(p-2)+3=p+1>4$ for $p\ge4$.
- **Divisor.** $\Sigma_0$ has dimension 2 (parameters $(b_1:b_2:b_3)$ up to weighted scaling), against $\dim W_p=3$. A Cohen–Macaulay
  variety that is singular in codimension 1 is not normal ($R_1$ fails).
- **Branches.** Near $b_4=0$ with $b_3\ne0$, the small roots satisfy $z^{p-1}=-b_4/b_3\,(1+O(z))$. So they are $\varepsilon\zeta^j(1+\dots)$, with
  $\zeta=e^{2\pi i/(p-1)}$ and $\varepsilon^{p-1}\approx-b_4/b_3$.
- A labelled point chooses a bijection between the $p-1$ zero-coordinates and $\mu_{p-1}$, modulo $\varepsilon\mapsto\zeta\varepsilon$. That gives
  $(p-1)!/(p-1)=(p-2)!$ branches, each smooth and parametrized by $(\varepsilon,b_1,b_2,b_3)$. $\square$

**Consequence for the ledger.** S94.4 and S118.4 describe Engine S's bad locus as isolated "$\mu_p$-doubled points" of discrepancy
$5-p$. Our local model at $F=(z^p-\lambda)^2$ agrees. It is the cone over a complete intersection of $p-3$ quadrics in $\mathbb P^{p-1}$,
with $K=\mathcal O(p-6)$, so $a=5-p$. The intersection is smooth because any three of the $p$ branch forms are independent. The forms
are $b\mapsto(\lambda\xi,\lambda,\lambda/\xi,1)\cdot b$, all vanishing on the Euler direction, and three of them form a Vandermonde in $\xi$. But in the natural model the canonical sheaf of the normalization also loses the
conductor along $\Sigma_0$. There are further special points too: $F=z^{p+1}(z^{p-1}+b_1)$, deficiency $p$. $\Sigma_0$ lies over $t=\pm i$
and misses every real Tschirnhaus point. It still costs canonical sections.

**The transfer, and where it stops.** Two candidate cheap sections:
- $b_4=\pm e_{2p}(z)$ (degree $2p$) vanishes to order $p-1$ on every branch along $\Sigma_0$.
- $b_1,b_3$ (degrees $p-1$, $p+1$) vanish at the $\mu_p$-doubled points with $\operatorname{ord}_E=2$, against the required $p-5$.

If the conductor of the $(p-2)!$-branch germ has order $c_p$ on each branch, then $b_4^{\lceil c_p/(p-1)\rceil}b_1^{\lceil(p-5)/2\rceil}$ times all forms
of the remaining degree gives $(\mathrm{BVA})$. That would give $\operatorname{cov.gon}(W_p^\nu)\ge2p^2-6p-2p\lceil c_p/(p-1)\rceil-(p-1)\lceil(p-5)/2\rceil-(\text{special points})+2$.
- Separating $(p-2)!$ lines needs forms of degree $\gtrsim p^2/e^2$. If $c_p$ is that large, the bound is $\approx(2-2/e^2-1/2)p^2\approx1.2p^2\gg2p=n$
  (heuristic).
- **Break point (ES-c):** compute the conductor of the branch germ of Prop. N. It is the $(p-2)!$ lines
  $\mathbb C\cdot(\zeta^{\sigma(1)},\dots,\zeta^{\sigma(p-1)})$, crossed with the smooth $(b_1,b_2,b_3)$-directions. Also classify the remaining
  singular points of $W_p$ (deficiency $\ge5$, or dependent conditions in the transversality criterion).
- Nothing about Engine S is claimed beyond Prop. N.

## 8. What this does and does not do

**Decided (not a reformulation, PLAN §0.1).** Each item is unconditional, modulo `[proof-review]`, and weaker than the wall:
- Lemma Q and Prop. S: the singularities of $\bar M_n$, all $n$;
- Theorem K: S118.4's $M_{n,K}$ gap closed, with $\gamma_n\ge n$ for all $n\ge9$;
- Lemma 4′: TS Q(b) and C lose their (GP$_0''$) clauses;
- Theorem Ch;
- Remark R;
- Prop. N.

The break point on the Engine S side, (ES-c), is new and local: the conductor of an explicit germ.

**Scope.** Exactly TS's:
- one step, over $\mathfrak S_n$-field bases ($k''\subseteq\mathbb Q^{[n]}$), base field $\mathbb Q$;
- Hilbert-generic fibres;
- curves of bounded degree $d$, with $E_{n,d}$ finite for each $d$ but not uniform in $d$;
- pencil degree $<\gamma_n$.

Not covered:
- towers;
- points of $M_{n,f}$ reached other than through such a pencil;
- bases with $A_n$ sections, which $P$ has: offsets, Engine S itself;
- pencils of degree $\ge\gamma_n$ on non-stable curves (the TS pre-registered failure: general $S_n$-pencils).

S43.1′ makes $M_{n,K}$ the *right* variety. Theorem Ch is a one-step statement on it, not a closure.

**Wall-map effect (PLAN §3).**
- R5 one-step exclusions gain their first non-vacuous totally-real instance.
- The canonical-class census S94.4 is repaired for $M_{n,K}$ and diagnosed for Engine S.
- TS (GP$_0''$) is removed from the bounded-degree theorems.

## 9. Next

1. **(ES-c):** the conductor of the $(p-2)!$-branch germ, and the full singular locus of $W_p$ via the transversality criterion. Then
   Theorem K and Theorem Ch for Engine S $(p,1)$. That is the engine with four $P$-dials, and the only one in the table reaching
   totally real $S_n$ in every degree.
2. **Two-step on $M_n$.** $\bar M_n\to\mathbb A^2_{a,c}$ is an $S_n$-quotient onto a **plane**. A Chebyshev step after a Chebyshev step is a
   point of a fibre product of two moment surfaces over a base curve. Does Theorem SR + Theorem K control the fibre product (its
   canonical class is computable from Prop. S)? This is the first tower question on which the R5 machinery has a chance, because
   the parameter space is rational and the singularities are known.
3. Ledger: S94.4's other row (Engine S) stays open, now with Prop. N recorded. The S118.4 "$S87.2$-type correction" is done for
   $M_{n,K}$ by Theorem K.
