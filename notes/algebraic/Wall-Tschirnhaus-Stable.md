# Wall-Tschirnhaus-Stable: non-stable curves on the Tschirnhaus surface and 3-fold reduce to stable ones

2026-12-22 · Claude Code · R5 line (Loop) · full $P$-toolkit, engines $x^D=$ quadratic and $x^D=$ cubic.
Results are `[proof-review]` unless tagged otherwise. Cited theorems are listed in §7.
Script: `scripts/WALL_tschirnhaus_stable.py` (output `scripts/WALL_tschirnhaus_stable_out.txt`), `[exact]`.

**Result in one paragraph.** [Wall-Loop3 §6](Wall-Loop3.md) named the place where a $P$-engine escapes every Loop-type no-go:
a point of the Tschirnhaus variety $V_f$ of $x^D=$ quadratic or $x^D=$ cubic, reached through a curve $C\subset V_f$ that is defined
over an $\mathfrak S_D$-field but is **not $A_D$-stable**. It recorded break point (c): "nothing is known about low-gonality curves
of positive genus on $V_{D-4}$." This note closes that escape for pencils of degree $<D$, and reduces it for pencils of degree
up to about $D^2/2$, in both engines (ranges below), apart from one class of surfaces in the cubic case. It uses three ingredients:
1. **Lemma 1:** $V_{D-m-1}$ is a **smooth** complete intersection for every $m<D$. Loop3 left this unchecked.
2. **Theorem SR (stable reduction):** by a Galois argument, a curve over an $\mathfrak S_D$-field with a closed $S_D$-invariant
   property either serves finitely many targets, or is $A_D$-stable, or moves in an $A_D$-stable family that covers an $A_D$-stable
   subvariety of dimension $\ge2$.
3. **Covering gonality:** by Bastianelli–De Poi–Ein–Lazarsfeld–Ullery, $\operatorname{cov.gon}(V_{D-m-1})\ge c_m+2\approx D^2/2$.
   This rules out the covering case.

The stable case goes to the Loop machinery, which needs a **fixed** curve. Its rigidity comes from the same covering argument.

---

## 0. Relevance gate (AGENTS §5)

- **(i) Uniform statement.** Loop3 §6, break (c): for all $D$ past a threshold, and all targets $\alpha$ of degree $D$ with group
  $\supseteq A_D$, can a one-step construction through the engine $x^D=q(x)$ ($\deg q=m\in\{2,3\}$) obtain its Tschirnhaus point
  in a fibre of a pencil on a curve $C\subset V_f$ defined over an $\mathfrak S_D$-field?
- **(ii) Outcomes.**
  - If curves of low gonality on $V$ can be shown to be stable or rigid, the Loop no-go extends to the engine. Break (c) shrinks
    to whatever is not covered.
  - If not, the failing step names the curves a $P$-construction would use.
- **Pre-registered failure point:** the non-stable curves themselves. Loop3 §6 says Fact 0 and Lemma O "do not constrain pencils
  on $C$", because $\bar{\mathbb Q}(C)$ is not a subfield of $\bar{\mathbb Q}(V)$.
  - **It did not fail.** The right object is not the function field of $C$ but **the point $[C]$ of the Hilbert scheme**. Fact 0
    constrains its Galois orbit (§3).

## 1. Setting and notation

- $k=\mathbb Q$, unless stated otherwise.
- $D\ge7$, and $f\in\mathbb Q[x]$ separable of degree $D$, with splitting field $N_f$ and group $\supseteq A_D$.
- $\xi:\mathrm{Gal}(\bar{\mathbb Q}/\mathbb Q)\to S_D$ is the root permutation. $\mathfrak S_D$ and $\mathbb Q^{[D]}$ are as in Loop3 §2.
- For $0\le m<D$ put $k_m=D-m-1$ and
  $$V=V_{k_m}=\{e_1=\dots=e_{k_m}=0\}\subset\mathbb P^{D-1}.$$
  Its points are the ordered root vectors of $X^D+q(X)$ with $\deg q\le m$. $S_D$ acts by permuting coordinates, over $\mathbb Q$.
- $V_f$ is the twist of $V$ by $f$ (the Tschirnhaus variety; Loop3 §6). A closed subvariety $C\subset V_f$ is defined over $k''$ iff
  its geometric model $C'\subset V_{\bar{\mathbb Q}}$ satisfies
  $$\sigma(C')=\xi(\sigma)^{-1}C'\qquad(\sigma\in\mathrm{Gal}(\bar{\mathbb Q}/k'')).\tag{1.1}$$
  Here $\sigma$ acts on coefficients and $\xi(\sigma)$ on coordinates. This is the transport of `Wall-Loop2` §0 to subvarieties.
- $U\subset V$ is the open set with pairwise distinct coordinates. A Tschirnhaus point of a separable target lies in $U$, so every
  curve below meets $U$.
- **Construction class $\mathcal C_{m,d,\delta}$.** An integral curve $C\subset V_f$ of degree $\le d$ in $\mathbb P^{D-1}$, defined over a field
  $k''\subseteq\mathbb Q^{[D]}$, together with a pencil $t:C\dashrightarrow\mathbb P^1$ over $k''$ of degree $\le\delta$ whose arithmetic
  monodromy lies in $\mathfrak S_D$.
  - Points of $V_f$ in Hilbert-generic fibres of $t$ over $k''$ lie in $\mathbb Q^{[D]}$. The engine then produces $\alpha$.
  - For $\delta<D$ the monodromy condition is automatic ($S_\delta\in\mathfrak S_D$).

## 2. Smoothness, canonical class, Picard group, covering gonality

> **Lemma 1** (smoothness) `[proof-review]`, elementary; independently checked `[exact]` for
> $(D,m)\in\{(5,2),(6,2),(6,3),(7,3)\}$ by Gröbner bases (`scripts/WALL_tschirnhaus_stable.py` Part 2). For every $0\le m<D$,
> $V_{k_m}$ is a smooth, irreducible complete intersection of dimension $m$ in $\mathbb P^{D-1}$. The equations $e_1,\dots,e_{k_m}$
> generate its (radical) ideal.

*Proof.*
- Let $0\ne x\in\mathbb A^D$ with $e_1(x)=\dots=e_{k_m}(x)=0$, and put $F(X)=\prod_i(X-x_i)=X^D+q(X)$ with $\deg q\le m$. Since $x\ne0$, $q\ne0$.
- **Few repeated roots.** $XF'-DF=Xq'-Dq=-G$, where
  $$G(X)=\sum_{j\le m}(D-j)q_jX^j\ne0.$$
  So $\gcd(F,F')$ divides $G$. Hence $D-\#\{\text{distinct }x_i\}=\deg\gcd(F,F')\le m$, and $x$ has at least $D-m=k_m+1$ distinct
  coordinates.
- **Full rank.** In characteristic 0, $(e_1,\dots,e_{k})=(p_1,\dots,p_{k})$ by Newton's identities, with the power sums $p_j=\sum x_i^j$.
  The Jacobian of $(p_1,\dots,p_k)$ at $x$ is $(j\,x_i^{j-1})_{j\le k,\ i\le D}$. Its rank is $\min(k,\#\text{distinct }x_i)$ (Vandermonde),
  which is $k=k_m$.
- So the affine cone is smooth of codimension $k_m$ away from $0$. $V$ is smooth of dimension $m$ and the scheme is reduced. It is
  connected (a complete intersection of positive dimension), hence irreducible. $\square$

**Corollary 1.1** `[proof-review]`, standard consequences.
- (a) $K_V=\mathcal O_V(c_m)$ with $c_m=k_m(k_m+1)/2-D$ (adjunction). This confirms Loop3 §6, which assumed smoothness.
- (b) For $m\ge3$: $\mathrm{Pic}(V)=\mathbb Z\cdot\mathcal O_V(1)$ (Grothendieck–Lefschetz for smooth complete intersections of dimension
  $\ge3$). Every effective divisor is a section of some $\mathcal O_V(e)$.
- (c) $\mathcal O_V(c)$ satisfies $(\mathrm{BVA})_c$: a finite subscheme of length $\le c+1$ imposes independent conditions on degree-$c$
  forms. By BDELU Theorem 1.10, every family of curves covering $V$ has general member of geometric gonality
  $$\operatorname{cov.gon}(V_{k_m})\ \ge\ c_m+2.$$

`[exact]` (script Part 1). $c_m+2\ge D$ holds exactly from $D=8$ for $m=2$, from $D=10$ for $m=3$, and from $D=11,13,14,15,17$ for $m=4,\dots,8$.
Once it holds, it holds for all larger $D$. Sample values of $c_m+2$:

| $D$ | 8 | 9 | 10 | 12 | 15 | 20 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $m=2$ (surface) | 9 | 14 | 20 | 35 | 65 | 135 |
| $m=3$ (3-fold) | 4 | 8 | 13 | 26 | 53 | 118 |

> **Lemma 2** ($A_D$-stable surfaces in the 3-fold) `[proof-review]`. Let $m=3$ and let $S\subset V=V_{D-4}$ be an irreducible
> $A_D$-stable surface. Then:
> - $S=\operatorname{div}(s)$ with $s\in H^0(V,\mathcal O(e))^{A_D}$ and $e\ge D-3$;
> - $s$ is the restriction of a polynomial in $e_{D-3},e_{D-2},e_{D-1},e_D$ and the Vandermonde $\Delta$;
> - $\omega_S=\mathcal O_S(c_3+e)$.
>
> If $S$ is normal with at most canonical singularities (rational double points), then
> $$\operatorname{cov.gon}(S)\ge c_3+e+2\ge c_3+D-1,$$
> which is $\ge D+1$ for $D\ge8$.

*Proof.*
- By Cor. 1.1(b), $S=\operatorname{div}(s)$ with $s\in H^0(\mathcal O_V(e))$, unique up to a scalar. So $g^*s=\chi(g)s$ for a character
  $\chi$ of $A_D$, which is trivial because $A_D$ is perfect.
- $V$ is projectively normal (a complete intersection), so $H^0(\mathcal O_V(e))=(\mathbb Q[x]/I_V)_e$. In characteristic 0, invariants
  pass to the quotient (Reynolds operator). So $s$ lifts to an element of $\mathbb Q[x]^{A_D}_e=\big(\mathbb Q[e_1,\dots,e_D]\oplus\Delta\,\mathbb Q[e_1,\dots,e_D]\big)_e$.
- Modulo $I_V=(e_1,\dots,e_{D-4})$, only monomials in $e_{D-3},\dots,e_D,\Delta$ survive. Each has degree $\ge D-3$. So $e\ge D-3$, or else $s|_V=0$.
- Adjunction on the Cartier divisor $S$ of the smooth $V$ gives $\omega_S$.
- *Canonical case.* For a minimal resolution $\pi:\tilde S\to S$, $K_{\tilde S}=\pi^*\mathcal O(c_3+e)$ (crepant). Away from the
  exceptional locus, $\pi^*\mathcal O(c_3+e)$ separates subschemes of length $c_3+e+1$. So $K_{\tilde S}$ satisfies $(\mathrm{BVA})_{c_3+e}$
  with $Z=$ the exceptional locus. Apply BDELU Thm 1.10 to $\tilde S$; covering gonality is a birational invariant. This is
  the argument BDELU use for Cor. 1.11 with canonical singularities. $\square$

Example: $S=V\cap\{e_{D-3}=0\}=V_{D-3}$ (the surface of $x^D=$ quadratic) is $A_D$-stable with $e=D-3$. It is smooth by Lemma 1,
and Lemma 2 returns $c_2+2$, consistent with Cor. 1.1(c).

## 3. Theorem SR: stable reduction for curves over $\mathfrak S_D$-fields

Fix $m,d$. Let $\mathcal H=\mathrm{Hilb}^{\rm int}_{\le d}(V)$ be the (finite-type) open part of the Hilbert scheme of $V$ parametrising integral
curves of degree $\le d$. It is defined over $\mathbb Q$, and $S_D$ acts on it. Let $\mathcal P\subseteq\mathcal H$ be a closed, $S_D$-stable
subscheme defined over $\mathbb Q$ (a *closed property*). The one used below is
$$\mathcal P_\delta=\{[C]:\ \text{the normalisation of }C\text{ has gonality}\le\delta\}.$$
It is closed in $\mathcal H$: in a family of integral curves over a DVR, a $g^1_\delta$ on the generic normalisation specialises to an
admissible cover. The component of its source that maps birationally onto the special curve maps finitely to $\mathbb P^1$ with
degree $\le\delta$ (Harris–Mumford; cited, standard).

> **Theorem SR** `[proof-review]`. There is a number field $\kappa=\kappa(m,d,\mathcal P)$ with the following property. Let $C\subset V_f$ be
> an integral curve with $[C']\in\mathcal P$, defined over a field $k''\subseteq\mathbb Q^{[D]}$. If $N_f\not\subseteq\tilde\kappa\,\mathbb Q^{[D]}$, then there is an
> irreducible $A_D$-stable closed subvariety $\mathcal H^*\subseteq\mathcal P$ with $[C']\in\mathcal H^*$, and:
> - (S0) $\dim\mathcal H^*=0$: then $C'$ is $A_D$-stable;
> - (S1) $\dim\mathcal H^*\ge1$: then the curves of $\mathcal H^*$ sweep out an irreducible $A_D$-stable subvariety $S^*\subseteq V$ with
>   $\dim S^*\ge2$, covered by curves of $\mathcal P$.
>
> The excluded set $\{N_f\subseteq\tilde\kappa\,\mathbb Q^{[D]}\}$ is finite over $\mathbb Q$ (Loop3 §3.3).

*Proof.*
- **Galois input.** Let $L$ be any number field, and let $L'$ be the Galois closure of $L\,\tilde k''(\sqrt{\operatorname{disc}f})$. Then
  $\xi(\mathrm{Gal}(\bar{\mathbb Q}/L'))$ is a normal subgroup of $\mathrm{Gal}(N_f/\mathbb Q)$ contained in $A_D$, so it is $1$ or $A_D$. It is $1$ iff
  $N_f\subseteq L'\subseteq\tilde L\,\mathbb Q^{[D]}$. This is Fact 0$_\mathfrak S$ with a number field adjoined.
- **Step 0.** Let $Z_0=\mathcal P$, and let $\kappa_0$ be a Galois number field over which every irreducible component of $Z_0$ is defined.
  Take $\sigma\in\mathrm{Gal}(\bar{\mathbb Q}/\kappa_0')$, with $\kappa_0'$ as above.
  - $\sigma$ fixes each component, and maps the set $\mathcal H_0(C')$ of components through $[C']$ to $\mathcal H_0(\sigma C')$.
  - By (1.1), $\sigma C'=\xi(\sigma)^{-1}C'$, and $\xi(\sigma)\in A_D$.
  - $Z_0$ is $S_D$-stable, so $g\in S_D$ maps components through $[x]$ to components through $[gx]$.
  - Hence $\mathcal H_0(C')=\xi(\sigma)^{-1}\mathcal H_0(C')$. If $N_f\not\subseteq\tilde\kappa_0\mathbb Q^{[D]}$, the $\xi(\sigma)$ fill $A_D$. So **$A_D$ permutes
    $\mathcal H_0(C')$**: every component through $[C']$ also contains $[gC']$ for all $g\in A_D$.
- **Step $i\to i+1$.**
  - Pick $H_{i+1}\in\mathcal H_i(C')$. If it is $A_D$-stable, stop with $\mathcal H^*=H_{i+1}$.
  - Otherwise put $Z_{i+1}=\bigcap_{g\in A_D}gH_{i+1}$. This is closed and $A_D$-stable, it contains $[C']$ by the last line of Step 0
    (applied at stage $i$), and $\dim Z_{i+1}<\dim H_{i+1}\le\dim Z_i$.
  - Repeat Step 0 with $Z_{i+1}$ and a field $\kappa_{i+1}$ defining its components. Only $\xi(\sigma)\in A_D$ is used, which preserves $Z_{i+1}$.
- **Termination and the field $\kappa$.**
  - The dimension drops at each step, so the process stops at an irreducible $A_D$-stable $\mathcal H^*\ni[C']$.
  - All choices run through finite sets of components, so there are finitely many possible chains. Let $\kappa$ be the compositum
    of all the $\kappa_i$ that occur.
- **(S0).** A point fixed by $A_D$ is an $A_D$-stable curve.
- **(S1).** The sweep of a positive-dimensional family of distinct curves has dimension $\ge2$. It is irreducible and $A_D$-stable
  because $\mathcal H^*$ is. $\square$

**Remark SR.1.**
- Rigid curves are the case $\mathcal P=\mathcal H$ with $[C']$ isolated in $\mathcal H$. Then $\mathcal H^*=\{[C']\}$.
- So a **rigid non-stable curve over an $\mathfrak S_D$-field serves only the finitely many targets with $N_f\subseteq\tilde\kappa\mathbb Q^{[D]}$**, whatever
  its gonality. This settles the "rigid curves" half of Loop3 §6 (c).

**Remark SR.2.** Theorem SR holds verbatim for any smooth projective $S_D$-variety $W\subset\mathbb P^N$ with $S_D$ acting through
coordinate permutations and the twist defined by (1.1). It also holds for any dimension of subvariety in place of curves. It is
the subvariety analogue of Lemma O$_\mathfrak S$ (which needs a subfield of $\bar{\mathbb Q}(V)$).

## 4. Stable curves: rigidity from the same covering bound

> **Lemma 3** `[proof-review]`, on Loop3's cited inputs. Let $\delta\ge1$, and suppose every irreducible $A_D$-stable subvariety
> $S^*\subseteq V$ with $\dim S^*\ge2$ has $\operatorname{cov.gon}(S^*)>\delta$. Then the $A_D$-stable curves in $\mathcal P_\delta$ form a finite set
> $\{C'_1,\dots,C'_r\}$ (depending on $m,d,\delta$), defined over a number field.

*Proof.* The $A_D$-fixed locus $\mathcal P_\delta^{A_D}$ is closed and defined over $\mathbb Q$. A positive-dimensional component would be a family
of $A_D$-stable curves of gonality $\le\delta$. Its sweep is $A_D$-stable, of dimension $\ge2$, and covered by such curves, a
contradiction. So $\mathcal P_\delta^{A_D}$ is finite. $\square$

> **Lemma 4** (Loop machinery on a fixed stable curve) `[proof-review]`. Let $C'$ be one of the $C'_i$, with $D\ge7$. Suppose
> $C'_f$ carries a pencil $t$ over $k''\subseteq\mathbb Q^{[D]}$ of degree $\delta$ with arithmetic monodromy in $\mathfrak S_D$.
> - (a) If $\delta<D$: then $N_f\subseteq\hat\kappa_{C'}\mathbb Q^{[D]}$ for a number field $\hat\kappa_{C'}$ attached to $C'$.
> - (b) In general: either $N_f\subseteq\hat\kappa_{C'}\mathbb Q^{[D]}$, or $t$ is built from a free primitive $\mathfrak S_D$-pencil $t^*$ of degree
>   $D\le n<N_{g(Y)}$ on a quotient $Y$ of $C'$ with faithful $A_D$-action. Then the Loop3 §5 break point (GP$_0''$) applies to
>   the finitely many pairs $(Y,n)$.

*Proof.*
- $A_D$ acts faithfully on $C'$: a nontrivial $g$ fixing $C'$ pointwise would force $C'\subset\{x_i=x_{g(i)}\}$, disjoint from $U$.
- Loop3 Theorem F$_\mathfrak S$ and its §4 use only: a fixed curve with faithful $A_D$-action, its twist by $f$, and a pencil over an
  $\mathfrak S_D$-field. They never use that the curve is $X_D$, except for the numerical genus bound in §4.2. Replace that bound by
  Hurwitz's: $g(Y)\ge1+|A_D|/84$, and with Castelnuovo–Severi ($g(Y)\le(n-1)^2$ for $F'=E^*\cdot g^*E^*$),
  $$n\ \ge\ 1+\sqrt{D!/168}\ \ge\ D\qquad(D\ge7)$$
  `[exact]`, script Part 3: $n\ge7,17,48,148$ for $D=7,8,9,10$.
- Consequently:
  - if the maximal free subfield $E^*$ has genus $\ge1$, then F$_\mathfrak S$(i)–(iii) give $N_f\subseteq\hat\kappa_{C'}\mathbb Q^{[D]}$;
  - if it has genus 0, then $\deg t\ge[F':E^*]=n\ge D$, which is impossible in (a);
  - in (b), Theorem N, Cor. B1$_\mathfrak S$ and Lemma Π apply verbatim (de Franchis for the quotients of the fixed curve $C'$).
  $\square$

## 5. The theorems for the two engines

> **Theorem Q** ($x^D=$ quadratic, $m=2$) `[proof-review]`. Let $D\ge8$ and $d\ge1$. There is a finite set $E_{D,d}$ of degree-$D$ fields
> such that for every target $\alpha$ (any signature) with group $\supseteq A_D$ and $\mathbb Q(\alpha)\notin E_{D,d}$:
> - (a) $\mathcal C_{2,d,D-1}=\varnothing$. **No** curve $C\subset V_{D-3,f}$ of degree $\le d$ over an $\mathfrak S_D$-field carries a pencil of degree $<D$ over that field.
> - (b) Every element of $\mathcal C_{2,d,c_2+1}$ (pencils with $\mathfrak S_D$-monodromy of degree $\le c_2+1=(D-3)(D-2)/2-D+1$) lies on one
>   of finitely many fixed $A_D$-stable curves, and its pencil is of the type in Lemma 4(b): break point (GP$_0''$).

*Proof.* Take $\mathcal P=\mathcal P_\delta$ with $\delta=D-1$ in (a) and $\delta=c_2+1$ in (b), and $C$ in the class.
- Theorem SR gives (S0) or (S1), outside finitely many targets.
- In (S1), $S^*$ is $A_D$-stable of dimension $\ge2$ in the surface $V$, so $S^*=V$. Then $\operatorname{cov.gon}(V)\le\delta\le c_2+1$,
  contradicting Cor. 1.1(c).
- So (S0) holds: $C'$ is $A_D$-stable. By Lemma 3 (whose hypothesis holds, since the only candidate $S^*$ is $V$), it is one of finitely
  many $C'_i$.
- Lemma 4(a) gives (a) after adding finitely many targets. Lemma 4(b) gives (b). $\square$

> **Theorem C** ($x^D=$ cubic, $m=3$) `[proof-review]`. Let $D\ge10$ and $d\ge1$. Outside a finite set $E_{D,d}$, every element of
> $\mathcal C_{3,d,\delta}$ with $\delta\le D-1$ lies on a curve $C'$ contained in an irreducible $A_D$-stable surface $S^*\subset V_{D-4}$ with:
> - $S^*\in|\mathcal O(e)|^{A_D}$, $e\ge D-3$ (cut out by an invariant in $e_{D-3},\dots,e_D,\Delta$);
> - $S^*$ **not** normal with canonical singularities;
> - $S^*$ covered by curves of gonality $\le D-1$.
>
> If no such surface exists, $\mathcal C_{3,d,D-1}=\varnothing$ outside $E_{D,d}$. The same holds with $\delta=c_3+1$, ending in (GP$_0''$) as in Theorem Q(b),
> with "$\le D-1$" replaced by "$\le c_3+1$" in the last condition.

*Proof.* As for Theorem Q.
- In (S1), $S^*=V$ is excluded by Cor. 1.1(c), since $c_3+2\ge13>D-1$ at $D=10$ and the inequality persists.
- An $A_D$-stable surface $S^*$ with canonical singularities is excluded by Lemma 2 ($c_3+D-1\ge D+1$).
- What remains is a non-canonical $A_D$-stable surface. For Lemma 3 apply the same dichotomy to the sweep of a positive-dimensional
  family of stable curves. $\square$

> **Amendment (2026-12-22, [Chebyshev Moment](Wall-Chebyshev-Moment.md) Lemma 4′).** In Lemma 4 the genus-0 alternative needs
> $\deg t\ge n\ge1+\sqrt{1+D!/168}>c_m+1$. So the (GP$_0''$) endings of Theorem Q(b) and of Theorem C ($\delta=c_3+1$) cannot occur: Q(b) is a full
> exclusion, and C ends in (c$'$) alone.

**New break point (c$'$), strictly smaller than Loop3 (c).** For $D\ge10$: an irreducible $A_D$-stable surface
$S^*=V_{D-4}\cap\{\Phi=0\}$ with $\Phi$ a weighted-homogeneous invariant in $(e_{D-3},e_{D-2},e_{D-1},e_D,\Delta)$, which is non-normal or has
non-canonical singularities, and is covered by curves of gonality $<D$. Loop3 (c) asked about *all* curves of positive genus on the
3-fold. (c$'$) asks about covering families on a single class of invariant surfaces. A natural attack is the adjoint-ideal version of
$(\mathrm{BVA})$: vanishing along $\operatorname{Sing}S^*$ costs $\mu\varepsilon$ in degree, giving $\operatorname{cov.gon}\ge c_3+e+2-\mu\varepsilon$. This needs a bound on the singularities.

**Small $D$.** Not covered:
- $m=2$, $D=7$: $c_2+2=5<7$;
- $m=3$, $D=8,9$: $c_3+2=4,8<D$.

These are single degrees and are **not** to be searched (drift rule).

**General $m$** (any engine $x^D=q$, $\deg q\le m$). Theorem SR and Lemma 1 hold. $V$ is excluded once $c_m+2\ge D$ (script table).
For $m\ge4$, $A_D$-stable subvarieties of codimension $\ge2$ in $V$ are not divisors, and Lemma 2 has no analogue yet.

## 6. What this does and does not do

**Not a reformulation (PLAN §0.1).** Each of the following is decided:
- Lemma 1 (smoothness; Loop3 had it unchecked);
- Lemma 2;
- Theorem SR, which overturns the Loop3 §6 claim that Fact 0 cannot reach non-stable curves;
- Theorems Q and C.

The break point (c$'$) is strictly smaller than Loop3 (c).

**Scope.**
- One step. The pencil has bounded degree: $<D$ for full exclusion, $\le c_m+1$ for reduction to (GP$_0''$).
- Curves of bounded degree $d$. The exceptional set $E_{D,d}$ is finite for each $d$; it is **not** claimed uniform in $d$. Over
  all $d$ it is countable. A target in $\bigcup_dE_{D,d}$ is one whose splitting field is contained in $\tilde\kappa\,\mathbb Q^{[D]}$, with
  $\kappa$ a field of definition of a family of low-gonality curves on $V$. Such sporadic constructions are not excluded.
- Hilbert-generic fibres only (as in Loop). Points of $V_f$ obtained other than through a curve with such a pencil are not covered:
  sporadic points, multi-step towers, and pencils of degree $>c_m+1$ on non-stable curves.
- The real-arc hypothesis is still unused.
- Theorems Q and C are statements about $P$-engines (scope column: $P$, engines $x^D=$ quadratic/cubic, one step). They do not
  decide the wall for $M$, $M_8$ or $P$.

**Cited, not re-proved.**
- BDELU, *Measures of irrationality for hypersurfaces of large degree*, Compositio Math. 153 (2017), arXiv:1511.01359:
  Definition 1.1 ($(\mathrm{BVA})_p$), Theorem 1.10 ($K_X$ satisfies $(\mathrm{BVA})_p\Rightarrow\operatorname{cov.gon}(X)\ge p+2$, $X$ smooth
  projective), and Cor. 1.11 (the canonical-singularity extension via a resolution). The statements were read from the arXiv
  HTML this session (short quotes); proofs not checked.
- Grothendieck–Lefschetz for Picard groups of smooth complete intersections of dimension $\ge3$.
- Harris–Mumford admissible covers (lower semicontinuity of geometric gonality).
- Everything Loop3 §7 cites (Neftin–Zieve Thm 1.1, Hurwitz's bound, Castelnuovo–Severi, de Franchis).

## 7. Next

1. **(c$'$):** decide whether a non-canonical $A_D$-stable surface in $V_{D-4}$ can be covered by curves of gonality $<D$. Write
   first: classify the singular locus of $V\cap\{\Phi=0\}$ for invariant $\Phi$ (it lies over the discriminant and the
   coordinate-collision strata of the $(a,b,c,e)$-space). Then try the adjoint $(\mathrm{BVA})$ bound.
2. **Pencils of degree $>c_m+1$ on non-stable curves.** Theorem SR still applies with $\mathcal P_\delta$ for every $\delta$. What fails is only
   $\operatorname{cov.gon}(V)>\delta$. One needs a covering invariant that controls $\mathfrak S_D$-monodromy, not degree. Pre-registered failure:
   general pencils of large degree, which have $S_n$-monodromy (Loop3 §3.4), so any such invariant must see the group.
3. **Transfer to the offset line (Remark SR.2).** The form varieties $\mathcal V^{(m)}=\{((x_j,y_{1j},\dots,y_{mj}))_j:\ y_{ij}^2=Q_i(x_j)\}$ are
   $S_n$-stable under the diagonal action, and honest forms at a moving generator are points of their $K$-twists. Theorem SR applies
   to curves on them. Whether a covering-gonality bound holds there is open.
