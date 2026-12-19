# Wall-Loop2 (R5, session 2): descent forces freeness; free curves of genus $\ge1$ serve finitely many targets

2026-12-19, Claude Code (Opus 5.5). This continues `Wall-Loop.md` (R5 session 1) at its break point (GP): solvable pencils on the
Tschirnhaus curve $T_f$ that are not Galois-stable. This session was written first. There are two exact checks:
- `scripts/WALL_loop2_module_type.g` (GAP, 3 s, output `.out`): the group step of Cor. E2;
- `scripts/WALL_loop2_numbers.py` (output `_out.txt`): the table in §5.

All theorems below are `[proof-review]` unless tagged otherwise.

**Relevance gate (AGENTS §5).**
- (i) *Uniform statement.* (GP$_D$) for all $D\ge6$ and all targets: a one-step silent turn by a pencil whose fibres are
  solvable over the base. A no-go for a class of pencils is a scoped negative for every degree at once. A structure theorem
  shrinks the class a proof has to look in.
- (ii) *Outcomes.* Each lemma below removes a class of pencils from (GP) for **all** $D\ge6$, or for all but a finite,
  explicitly described set of targets. The computation only checks one group-theoretic step (Cor. E2(b)) of a written proof.
- **Outcome.** Every pencil that (GP) needs, apart from finitely many targets over $\mathbb Q$, has a rigid shape (§5). The
  shape is a stable pullback segment of degree $\le\lfloor42\chi_D\rfloor$ followed by a **free primitive affine pencil of
  bounded degree**. The new break point (GP$_0'$) is a rigidity question about covers with a fixed source curve. It is
  strictly smaller than (GP).

---

## 0. Set-up, and two corrections to `Wall-Loop.md` §4

$D\ge6$; $k\subset\mathbb R$; $f\in k[x]$ of degree $D$ with $\mathrm{Gal}(N_f/k)\supseteq A_D$; $\xi:\mathrm{Gal}(\bar{\mathbb Q}/k)\to S_D$ is the
root permutation. $X_D=\{e_1=\dots=e_{D-2}=0\}\subset\mathbb P^{D-1}$ is defined over $\mathbb Q$, and $S_D$ acts on it over $\mathbb Q$. Over $N_f$,
$T_f\cong X_D$ (`Wall-Loop` §1). Transport the Galois action on $\bar{\mathbb Q}(T_f)$ to $\bar{\mathbb Q}(X_D)=\bar{\mathbb Q}\otimes\mathbb Q(X_D)$. It becomes
$$\tilde\sigma=\sigma_*\circ\xi_\sigma^*\qquad(\sigma\in\mathrm{Gal}(\bar{\mathbb Q}/k)),$$
where $\sigma_*$ acts on coefficients. $\sigma_*$ commutes with the $S_D$-action because that action is defined over $\mathbb Q$.

A subfield $E$ with $\bar{\mathbb Q}\subset E\subseteq\bar{\mathbb Q}(X_D)$ **descends to** $k'''$ if $\tilde\sigma(E)=E$ for all $\sigma\in\mathrm{Gal}(\bar{\mathbb Q}/k''')$. By
Galois descent of subfields, it is then $\bar{\mathbb Q}\otimes E_0$ with $E_0\subseteq k'''(T_f)$. Write $H_E=\{g\in S_D:\ g^*E=E\}$. For a pencil
class $E=\bar{\mathbb Q}(t)$, $H_E$ is the projective stabiliser of `Wall-Loop` §3.

**Fact 0.** If $k'''\subseteq k^{\rm solv}$ (not necessarily real), then $\xi(\mathrm{Gal}(\bar{\mathbb Q}/k'''))\supseteq A_D$.
- *Proof.* $N_fk\cap k'''$ is Galois over $k$ and solvable, so it lies in $k(\sqrt{\operatorname{disc}f})$. $\square$

**Correction 1 (arithmetic, not geometric, monodromy).** `Wall-Loop` (GP) asks for solvable *geometric* monodromy. Its use
needs real points whose residue fields are solvable over $k''$ in Hilbert-generic fibres over the number field $k''$. There the
decomposition group is the whole **arithmetic** monodromy group $A=\mathrm{Gal}(\Omega/k''(t))$, where $\Omega$ is the Galois closure of
$k''(T_f)/k''(t)$. So $A$ must be solvable.
- Geometric solvability does not imply this. $A/G\cong\mathrm{Gal}(k_\Omega/k'')$ with $k_\Omega=\Omega\cap\bar{\mathbb Q}$, and $A\le N_{S_n}(G)$. That
  normaliser can be nonsolvable, e.g. $G=C_p^k$ regular with normaliser $\mathrm{AGL}_k(p)$.
- Below, (GP) means: $\psi$ is defined over $k''\subseteq k^{rs}=\mathbb R\cap k^{\rm solv}$, and $A$ is solvable. The real-arc condition is
  unchanged; nothing below uses it.

**Correction 2 (notation).** `Wall-Loop` writes $k''\subset k\cdot L$. The base that is actually used is $k^{rs}$. Every argument
here needs only Fact 0, so it works for any $k'''\subseteq k^{\rm solv}$.

## 1. Lemma O: descending subfields are stable or free

> **Lemma O.** Let $E$ descend to some $k'''\subseteq k^{\rm solv}$. Then $H_E$ is normalised by $A_D$. Hence $H_E\cap A_D=1$ or $H_E\supseteq A_D$.

*Proof.*
- $\sigma_*$ commutes with $S_D$, so $H_{\sigma_*E}=H_E$. Also $H_{g^*E}=g^{-1}H_Eg$.
- Descent gives $E=\tilde\sigma(E)=\sigma_*(\xi_\sigma^*E)$. So $H_E=H_{\xi_\sigma^*E}=\xi_\sigma^{-1}H_E\xi_\sigma$ for all $\sigma\in\mathrm{Gal}(\bar{\mathbb Q}/k''')$.
- By Fact 0 these $\xi_\sigma$ cover $A_D$, so $H_E\cap A_D\trianglelefteq A_D$. Since $A_D$ is simple, the claim follows. $\square$

Call $E$ **stable** if $H_E\supseteq A_D$, and **free** if $H_E\cap A_D=1$.

**Cor. O1 (strengthens `Wall-Loop` Thm K.3; the $(\mathrm{GP}_6)$ test is void).**
- A descending pencil class that is not stable is free. Its $A_D$-orbit consists of $|A_D|=D!/2$ pairwise inequivalent pencils.
  `Wall-Loop` K.3 claimed only $\ge D$.
- The first test in `Wall-Loop` §4 searched for $H\le A_6$ with $\rho:H\to\mathrm{PGL}_2$ nontrivial and $1\ne H\ne A_6$. Lemma O
  leaves only $H\cap A_6=1$. So the test has no candidates, and it was correctly not run.

## 2. Lemma A: every intermediate curve descends

> **Lemma A.** Let $\psi:T_f\to\mathbb P^1$ be defined over $k''\subseteq k^{\rm solv}$ with solvable arithmetic monodromy $A$. Then every
> intermediate field $\bar{\mathbb Q}(t)\subseteq E\subseteq\bar{\mathbb Q}(X_D)$ descends to $k_\Omega\subseteq k^{\rm solv}$. So it is stable or free by Lemma O.

*Proof.*
- Put $G=\mathrm{Gal}(\Omega/k_\Omega(t))$, and let $G_1\le G$ be the stabiliser of $k_\Omega(T_f)$. Since $\Omega\bar{\mathbb Q}$ is the geometric Galois
  closure, the geometric intermediate fields are the $\bar{\mathbb Q}\otimes\Omega^J$ with $G_1\le J\le G$.
- Each $\Omega^J$ lies between $k_\Omega(t)$ and $k_\Omega(T_f)$, so the field descends to $k_\Omega$.
- Finally, $A/G\cong\mathrm{Gal}(k_\Omega/k'')$ is solvable. $\square$

## 3. Theorem F: free intermediate curves of genus $\ge1$ serve finitely many targets

Let $\psi$ be as in Lemma A. By `Wall-Loop` Thm K ($D\ge6$), $\bar{\mathbb Q}(t)$ is not stable, so it is free. Choose $E^*$ **maximal** among free
intermediate fields, and let $Z^*$ be its curve. By maximality and Lemma A, every intermediate field strictly above $E^*$ is
stable.

> **Theorem F.** There is a number field $\hat\kappa_D$, depending only on $D$, with this property. If $g(Z^*)\ge1$, then
> $N_f\subseteq\hat\kappa_D\,k^{\rm solv}$.
>
> For $k=\mathbb Q$ there are finitely many such fields $K=\mathbb Q(\alpha)$: finitely many up to conjugacy, and for $D=6$ up to the outer twin.
>
> So, apart from those finitely many targets, a (GP) pencil over $\mathbb Q$ has $Z^*\cong\mathbb P^1$. Its maximal free intermediate field is a
> pencil class $\bar{\mathbb Q}(t^*)$.

*Proof.*

*(i) Genus $\ge2$.* By de Franchis–Severi (Kani 1986 gives an explicit bound), $\bar{\mathbb Q}(X_D)$ has finitely many subfields of
genus $\ge2$. This set is $\mathrm{Gal}(\bar{\mathbb Q}/\mathbb Q)$-stable, so all its members are defined over one number field $\kappa_2$.

*(ii) Genus 1.* First, $E^*$ is contained in no strictly larger genus-1 subfield $F_1$:
- Such an $F_1$ contains $E^*\supseteq\bar{\mathbb Q}(t)$, so it is intermediate and lies strictly above $E^*$. So it is stable.
- $A_D$ acts trivially on a genus-1 curve, because $\mathrm{Aut}$ of a genus-1 curve is solvable. So $F_1\subseteq\bar{\mathbb Q}(X_D)^{A_D}$.
- Then $\mathrm{Gal}(\Omega\bar{\mathbb Q}/F_1)$, a subgroup of the solvable group $G$, maps onto $A_D$. Contradiction.

So $E^*$ comes from an *optimal* quotient $J(X_D)\twoheadrightarrow J/B$ ($B$ connected, of codimension 1). Abelian subvarieties are cut out by
idempotents of $\mathrm{End}^0$ (Poincaré). So they, and the subfield $E^*$, are defined over the field $\kappa_1$ of definition of
$\mathrm{End}(J(X_D)_{\bar{\mathbb Q}})$. The base point of the Abel–Jacobi map only translates, so it does not change the subfield.

*(iii) Descent.* Let $\hat\kappa_D$ be the Galois closure of $\kappa_1\kappa_2$, and take $\sigma\in\mathrm{Gal}(\bar{\mathbb Q}/\hat\kappa_Dk_\Omega)$.
- $\sigma_*E^*=E^*$ and $\tilde\sigma E^*=E^*$, so $\xi_\sigma\in H_{E^*}$. Since $E^*$ is free, $H_{E^*}\cap A_D=1$.
- So $\mathrm{Gal}(N_f\hat\kappa_Dk_\Omega/\hat\kappa_Dk_\Omega)$ has order $\le2$, and $N_f\subseteq\hat\kappa_D\,k^{\rm solv}$.

*(iv) Finiteness over $\mathbb Q$.*
- $\mathrm{Gal}(\hat\kappa_D\mathbb Q^{\rm solv}/\mathbb Q^{\rm solv})$ is finite, so it has finitely many subextensions.
- $N_f\mathbb Q^{\rm solv}$ determines $N_f$. Suppose $N_f\mathbb Q^{\rm solv}=N_{f'}\mathbb Q^{\rm solv}$, and choose a finite solvable Galois $E/\mathbb Q$ with $N_fE=N_{f'}E$. Then $\Gamma=\mathrm{Gal}(N_fE/\mathbb Q)\le S_D\times\mathrm{Gal}(E/\mathbb Q)$
  has perfect core $A_D\times1$, and $C_\Gamma(A_D\times1)=\Gamma\cap(1\times\mathrm{Gal}(E/\mathbb Q))=\mathrm{Gal}(N_fE/N_f)$, because $C_{S_D}(A_D)=1$. So
  $N_f$ is the fixed field of an intrinsic subgroup of $\mathrm{Gal}(N_fE/\mathbb Q)$. The same holds for $N_{f'}$, so $N_f=N_{f'}$.
- $N_f$ determines $K$ up to conjugacy. For $D=6$ it determines $K$ up to conjugacy and the outer twin. $\square$

**Remarks.**
- **F1 (decisive turn).** The same proof applies verbatim to $C_K$, the twist of $C_0=X_{2d}/(S_2)^d$ by the label torsor, with labels
  $A_d$, $d\ge6$, using Thm K for $C_0$ (`Wall-Loop` §3.3).
- **F2 (scope).** Theorem F is about one trinomial step, a pencil with Hilbert-generic fibres, and solvable arithmetic monodromy. It
  says nothing about sporadic points, about M-tame (nonsolvable) pencils, or about multi-step silent towers.
- **F3 (over a general base $k\subset M$).** The exceptional condition is "$N_fk^{\rm solv}$ is cut out inside $\hat\kappa_Dk^{\rm solv}$". That
  is, the $A_D$-part of $f$ is already defined over the fixed field $\hat\kappa_D$.

## 4. The stable segment above $E^*$: equivariant primitive solvable steps

> **Lemma E.** Let $Y_0$ carry a faithful $A_D$-action ($D\ge5$). Let $F_1\subset F_0=\bar{\mathbb Q}(Y_0)$ be $A_D$-stable, with $F_0/F_1$
> primitive of degree $p^k$ and solvable monodromy $G\le\mathrm{AGL}_k(p)$, socle $V$ and point stabiliser $G_0$. Then $A_D$ acts faithfully
> on $Y_1$, and exactly one of the following holds.
> - **(P) pullback.** $Y_0$ is the normalisation of $Y_0/A_D\times_{Y_1/A_D}Y_1$, and $Y_0/A_D\to Y_1/A_D$ has degree $p^k$.
> - **(Mod) module.** $A_D\cong S/G_0$ for some $S\le\mathrm{GL}_k(p)$ that contains $G_0$ as an irreducible solvable normal subgroup, $G_0\ne1$.

*Proof.*

*Faithfulness.* If $A_D$ acted trivially on $F_1$, then $\mathrm{Gal}(\Omega/F_1)$ (solvable) would map onto $\mathrm{Gal}(F_0/F_0^{A_D})=A_D$.

*The groups $\tilde\Gamma$ and $S$.*
- Let $\Omega$ be the Galois closure of $F_0/F_1$. Then $\Omega/F_1^{A_D}$ is Galois, since every $g\in A_D$ preserves $F_0$ and $F_1$.
  This gives $1\to G\to\tilde\Gamma\to A_D\to1$.
- Let $S=\mathrm{Gal}(\Omega/F_0^{A_D})$. Primitivity forces $F_0^{A_D}F_1=F_0$: otherwise $F_0^{A_D}\subseteq F_1$, which is impossible by degrees.
  So $S\cap G=G_0$, and $S/G_0\cong A_D$.

*The dichotomy.*
- $V$ is characteristic in $G$, so it is normal in $\tilde\Gamma$, and $S$ acts on $V$ by conjugation.
- Its kernel $K_S=C_S(V)$ meets $G_0$ trivially, since $G_0$ acts faithfully on $V$. So $K_S$ embeds as a normal subgroup of
  $S/G_0\cong A_D$.
- If $K_S\cong A_D$: then $S=G_0\times K_S$ and $K_S$ centralises $G=VG_0$. So $\tilde\Gamma=G\times K_S$ and $\Omega^S=F_0^{A_D}$. Hence
  $F_0=F_0^{A_D}\cdot F_1$ with $F_0^{A_D}\cap F_1=F_1^{A_D}$. This is (P).
- If $K_S=1$: then $S\hookrightarrow\mathrm{GL}_k(p)$. Here $G_0\ne1$ is irreducible: $k\ge2$, because for $k=1$ the group $\mathrm{GL}_1(p)$ is abelian. This is (Mod). $\square$

> **Cor. E2 (the stable segment).** In Theorem F's situation, take a chain of primitive steps
> $\bar{\mathbb Q}(X_D)=F_0\supsetneq\dots\supsetneq F_s=F'\supsetneq E^*$. All $F_i$ are stable, and $F'/E^*$ is primitive. Put $\chi_D=1-\tfrac2D-\tfrac2{D-1}=(2g(X_D)-2)/|A_D|$. Then:
> - (a) $[F_0:F']\le\lfloor42\chi_D\rfloor$. That is 11, 16, 19, 22, 24 for $D=6,\dots,10$, and always $<42$.
> - (b) No step is of type (Mod). So $X_D$ is the normalisation of $X_D/A_D\times_{Y/A_D}Y$, with $Y=Y_{F'}$, and all quotients are $\mathbb P^1$.
> - (c) Outside Theorem F's exceptional set, $E^*=\bar{\mathbb Q}(t^*)$, and $t^*:Y\to\mathbb P^1$ is a **free primitive** solvable pencil.
>   Replacing $\psi$ by $t^*$ keeps descent to $k_\Omega$ and solvable arithmetic monodromy.
> - (d) $F'=E^*\cdot g^*E^*$ for every $g\in A_D\setminus\{1\}$. So $(t^*,t^*\circ g):Y\to\mathbb P^1\times\mathbb P^1$ is birational onto a curve of bidegree $(n,n)$, with
>   $n=[F':E^*]=p^k$, and $n\ge1+\sqrt{g(Y)}$.

*Proof.*

(a) $X_D\to X_D/A_D$ has signature $(D,D,\tfrac{D-1}2)$ for $D$ odd and $(D-1,D-1,\tfrac D2)$ for $D$ even:
- of the branch cycles of $X_D\to\mathbb P^1_u$, the odd ones are the transposition and the even-length cycle;
- these give $\chi_D$, and the genus check is in `scripts/WALL_loop2_numbers.py`.

Riemann–Hurwitz for the equivariant map $X_D\to Y$ of degree $d$ gives $\chi_D\ge d\,\chi_Y$. Hurwitz's bound gives $\chi_Y\ge1/42$ for any faithful
$A_D$-curve.

(b) Every step degree is a prime power $p^k\le41$. A (Mod) step needs $k\ge2$ and an $A_D$-section of $\mathrm{GL}_k(p)$ of the stated form:
- $360\mid|\mathrm{GL}_k(p)|$ only for $(k,p)=(4,2),(5,2)$.
- $\mathrm{GL}_4(2)$: an exhaustive search over subgroups finds no configuration `[exact]`.
- $\mathrm{GL}_5(2)$: dimension 5 is prime and $5\nmid p-1$. So an irreducible solvable $G_0$ lies in $\Gamma\mathrm L_1(32)$, and its normaliser
  is solvable (order 155) `[exact]` + standard classification (Suprunenko). An imprimitive $G_0$ would be monomial with 1-dimensional blocks,
  hence a permutation group, which fixes $(1,\dots,1)$.
- All `scripts/WALL_loop2_module_type.g`.

A composite of pullbacks is a pullback.

(c) Theorem F; $\bar{\mathbb Q}(t^*)\supseteq\bar{\mathbb Q}(t)$, so its Galois data are sub-data of $\psi$'s.

(d) $g^*E^*\subseteq g^*F'=F'$, and $E^*\subseteq E^*g^*E^*\subseteq F'$. By primitivity this field is $E^*$ or $F'$. Freeness excludes $E^*$. The
arithmetic genus of a $(n,n)$ curve is $(n-1)^2$. $\square$

## 5. Degree bound, rigidity, and the new break point

> **Prop. B (affine pencils on a fixed curve have bounded degree, large $p$).** Let $Y\to\mathbb P^1$ have primitive monodromy
> $G\le\mathrm{AGL}_k(p)$, degree $n=p^k$, $g(Y)\ge2$ and $p\ge173$. Then $n\le168\,(g(Y)-1)$.

*Proof.*
- A nontrivial affine map fixes $\varnothing$ or a proper affine subspace, so $\mathrm{fix}\le n/p$. Burnside for $\langle x\rangle$ (order $o$) gives
  $$1-\tfrac1o\ \ge\ \mathrm{ind}(x)/n\ \ge\ (1-\tfrac1o)(1-\tfrac1p).$$
- Put $E=\sum_i(1-1/o_i)-2$. Riemann–Hurwitz gives $E\ge(2g-2)/n\ge E(1-\tfrac1p)-\tfrac2p$.
- If $E\le0$, the left inequality gives $g\le1$.
- If $E>0$, then $E\ge1/42$ (minimum at $(2,3,7)$). The right-hand side increases in $E$ and is $\ge1/84$ once $p\ge170$. $\square$

The case $p\le167$ with $k$ unbounded is **not** covered here. I expect the genus literature to settle it: Neubauer on affine
primitive genus-$g$ systems; Guralnick's survey *Monodromy groups of coverings of curves*. The expected statement is that bounded
genus $\ge2$ bounds the degree of affine primitive groups, and that the unbounded families (power, Chebyshev, Lattès) have genus
$\le1$. This was cited from memory and **not checked**. Nothing below is claimed to depend on it.

> **Cor. B1 (rigid pencils serve finitely many targets).** Fix $D\ge6$.
> - The curves $Y$ in Cor. E2 range over a finite set: they are subfields of genus $\ge2$ (de Franchis).
> - For each $Y$ and each degree $n$, the free primitive affine pencil classes of degree $n$ on $Y$ form a quasi-projective variety
>   $\Pi_n(Y)$. It is a union of components of the fibre over $[Y]$ of Hurwitz spaces with fixed monodromy, and monodromy is constant on
>   components.
> - If the pencils used for infinitely many targets over $\mathbb Q$ lie in **0-dimensional** components with $n\le N$, they form a finite
>   Galois-stable set. Theorem F (iii)–(iv) then applies verbatim and gives only finitely many targets.
> - So a one-step solvable-pencil silent turn that serves infinitely many degree-$D$ fields over $\mathbb Q$ needs one of two things:
>   - (α) a **positive-dimensional** family of free primitive affine pencils, of degree $\le168(g(Y)-1)$ when $p\ge173$, on one of finitely
>     many fixed curves $Y$;
>   - or (β) such pencils with $p\le167$ and unbounded $k$.

`scripts/WALL_loop2_numbers.py` `[exact]`. The $n\ge$ column uses the minimum of $g(Y)$; for $Y=X_D$ the bound is $1+\sqrt{g(X_D)}$,
together with gon $\ge(D-2)!/2$:

| $D$ | signature of $X_D/A_D$ | $\chi_D$ | $d_{\max}$ | $g(X_D)$ | $g(Y)\ge$ | $n\ge$ (from $g(Y)_{\min}$) |
| ---: | :---: | :---: | ---: | ---: | ---: | ---: |
| 6 | (5,5,3) | 4/15 | 11 | 49 | 6 | 4 |
| 7 | (7,7,3) | 8/21 | 16 | 481 | 31 | 7 |
| 8 | (7,7,4) | 13/28 | 19 | 4 681 | 248 | 17 |
| 10 | (9,9,5) | 26/45 | 24 | 524 161 | 21 841 | 149 |

> **New break point (GP$_0'$), strictly smaller than (GP).** Let $D\ge6$. Does some curve $Y$ carry a positive-dimensional algebraic
> family of **free primitive affine-monodromy pencils**? Here $Y$ is $X_D$ itself or a pullback-type equivariant quotient of degree
> $\le\lfloor42\chi_D\rfloor$, and the family's degree is bounded as in Prop. B. If so, does the twisted family have a $k^{\rm solv}$-point for a
> given $f$?
>
> The second question is a parametricity question for the fixed étale $A_D$-cover $\Pi\to\Pi/A_D$ (twisting lemma): the W3 shape, but now
> for a fixed cover of a moduli-type base. Branch (β) is kept open alongside it.

What was removed from (GP), each for all $D\ge6$ at once:
- non-free non-stable pencils (Lemma O);
- pencils whose maximal free intermediate curve has genus $\ge1$ (Theorem F, up to a finite exceptional set over $\mathbb Q$);
- stable segments of module type, and stable segments of degree $>42\chi_D$ (Cor. E2);
- rigid free pencils (Cor. B1).

**Scope note (not a result, per PLAN §0.1).** Over a generic base, (GP$_D$) with $k''\subseteq k^{\rm solv}$ would give $\mathrm{RD}(D)\le1$. So
(GP$_0'$) is arithmetic, as `Wall-Arith` predicts. Cor. B1 shows where the arithmetic has to enter: the positive-dimensional
family's twisted points. Rigid pencils cannot carry it.

## 6. What this does not do

- It proves no membership and does not change whether the wall is true.
- It is not a reformulation. Lemma O, Theorem F, Cor. E2 and Prop. B are decided, unconditional exclusions of named pencil classes.
  The remaining class (GP$_0'$) is a proper subclass of (GP), and its first half is a rigidity question about covers with a fixed source,
  which none of the earlier break points was.
- No search for pencils was run (drift stop: running over $Y=X_6$ and degrees $n$ is per-instance work).
- **Cited, not re-proved:**
  - de Franchis–Severi and Kani's bound;
  - Poincaré reducibility, and the field of definition of abelian subvarieties;
  - Hurwitz's bound;
  - the minimum $1/42$;
  - Suprunenko's classification of primitive solvable linear groups of prime degree;
  - Galois descent of subfields;
  - constancy of monodromy on Hurwitz components.
- The $p\le167$ statement is not checked (§5).

## 7. Next

1. **(GP$_0'$)(α), uniform rigidity attempt.** Let $Y$ be fixed with $g\ge2$, and let $\varphi_s:Y\to\mathbb P^1$ be a 1-parameter family of primitive covers
   with affine monodromy. Prop. B's inequality gives $E\le\big(\tfrac{2g-2}n+\tfrac2p\big)/(1-\tfrac1p)$, and $r\le2(E+2)$. So once $n$ is large compared
   with $g(Y)$ and $p$ is large, $E<\tfrac12$ and $r\le4$. A moving family then needs exactly $r=4$, because three branch points are rigid.
   - Attempt: show that the branch locus is constant modulo $\mathrm{PGL}_2$. Rigidity of covers with fixed branch points would then make the family
     constant, a contradiction.
   - The break would be a family whose moving cross-ratio is compensated by the source staying fixed: the infinitesimal deformation is a
     section of $\varphi_s^*T_{\mathbb P^1}$ vanishing on the ramification divisor.
   - Write first. The test is a known non-isotrivial example over $\mathbb C$, if one exists, to falsify the claim.
2. **Literature check for branch (β):** genus bounds for affine primitive groups with $p$ small. One reading session, no outreach.
3. If (α) is proved and (β) closes, then one-step solvable-pencil silent turns serve only finitely many targets over $\mathbb Q$ for every
   $D\ge6$. Record that scoped no-go, and move R5 to multi-step silent towers. Theorem F's descent argument applies to every free
   intermediate field of any tower step, so the first item there is the analogue of Lemma A for towers.
