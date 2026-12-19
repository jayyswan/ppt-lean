# Wall-Loop3 (R5, session 3): the loop over the full toolkit; the section class $\mathfrak S_D$; branch (β) closed

2026-12-19, Claude Code (Opus 5.5). This is R5 session 3, rescoped by `PLAN-wall.md` §0.2 to the full $P$-toolkit. It does
§0.2(b) completely, §0.2(a) for the silent turn, and §0.2(c) as an attempt with its break point. Write-first. Computation:
one exact table, `scripts/WALL_loop3_numbers.py` (output `scripts/WALL_loop3_numbers_out.txt`, under 1 s).
Literature read this session: Neftin–Zieve, arXiv 2403.17167, Theorem 1.1 (statement read verbatim from the arXiv HTML).
Cremona-group facts are cited from abstracts and standard surveys; they are marked as such.

**Relevance gate (AGENTS §5).**
- (i) *Uniform statement.* Wall-Loop and Wall-Loop2 exclude one-step silent turns by pencils on the Tschirnhaus curve, for
  all $D\ge6$, **but only when every auxiliary field is solvable over the base** (`PLAN-wall` §0.2: scope $M$ with
  solvable auxiliaries). The question here: for which class of auxiliary fields and pencils do these exclusions hold, for
  all $D$ at once, once every $P$-engine may build the auxiliaries? And where exactly does a richer engine escape them?
- (ii) *Outcomes.* If the exclusions extend to a group class that contains every auxiliary the $P$-toolkit can build without
  meeting $A_D$, the no-go is a $P$-statement and the remaining break point shrinks. If they do not, the failing step names
  the mechanism a $P$-construction would use.
- **Outcome.**
  - The right class is $\mathfrak S_D$: finite groups with **no section isomorphic to $A_D$** (§2). It contains every group a
    degree-$\le8$ engine produces when $D\ge9$, every $S_m$ with $m<D$, and every group of Lie type without an $A_D$
    subgroup. Lemma O, Lemma A, Theorem K's use and Theorem F hold **verbatim** for $\mathfrak S_D$ (§3, Theorem F$_\mathfrak S$).
  - The class is **sharp** for one-step pencil arguments: outside $\mathfrak S_D$ one step always suffices (§3.4).
  - Solvability was genuinely used in only one place, Prop. B (the affine degree bound). Neftin–Zieve's classification
    replaces it for all of $\mathfrak S_D$ and all $p$ at once (Theorem N, §4). **Branch (β) of (GP$_0'$) is closed**, and the
    remaining break point becomes (GP$_0''$) over $P$: positive-dimensional, $A_D$-stable, isotrivial Hurwitz families on
    finitely many fixed curves (§5). Lemma T gives a decided necessary condition for such families.
  - For the higher engines $x^D=$ quadratic / cubic, Theorem K extends through the Cremona groups (Theorem K$_\delta$). But the
    pencil method does not reach points on **non-$A_D$-stable curves** inside the Tschirnhaus surface or 3-fold (§6). That is
    exactly where a $P$-construction escapes every Loop-type no-go. The 3-fold is Fano for $D\le7$ and of general type for
    $D\ge8$ `[exact]` (adjunction).

---

## 1. Audit: where Wall-Loop and Wall-Loop2 used "solvable"

| Statement | What it actually needs | Survives for $\mathfrak S_D$? |
| --- | --- | --- |
| Fact 0 (`Wall-Loop2` §0) | a quotient of $S_D$ in the class lies in $C_2$ | yes |
| Thm K.1 as used in Thm F (`Wall-Loop` §3) | stable $\Rightarrow$ a subgroup of the monodromy maps onto $A_D$, which the class forbids | yes, **provided the class is section-closed** |
| Lemma O | Fact 0 | yes |
| Lemma A | class closed under quotients and extensions | yes |
| Thm F (i) genus $\ge2$ | de Franchis only | yes |
| Thm F (ii) genus 1 | no subgroup of the monodromy maps onto $A_D$ | yes |
| Thm F (iii)–(iv) | Fact 0; $C_{S_D}(A_D)=1$; no $A_D$ section in $\mathrm{Gal}(E/\mathbb Q)$ | yes (§3.3) |
| Lemma E, faithfulness | as Thm F (ii) | yes |
| Lemma E, (P)/(Mod) dichotomy; Cor. E2(b) | affine structure $G\le\mathrm{AGL}_k(p)$ | not needed downstream (§4.1) |
| Cor. E2 (a), (c), (d) | Riemann–Hurwitz, Hurwitz's bound, primitivity, freeness | yes |
| **Prop. B** | fixed-point ratio $\le1/p$ of affine groups | **no**: replaced by Theorem N |
| Cor. B1 | a degree bound + de Franchis | yes, with Theorem N's bound |

The surprise is the second row. "No composition factor $\cong A_D$" is **not** enough: it is not subgroup-closed ($A_5<A_6$),
and Theorem K produces a *subgroup* of the monodromy that maps onto $A_D$. The class has to be defined by sections.

## 2. The section class $\mathfrak S_D$

**Definition.** $\mathfrak S_D$ is the class of finite groups having no section (quotient of a subgroup) isomorphic to $A_D$. For a
field $k$, let $k^{[D]}$ be the compositum of all finite Galois extensions of $k$ whose group lies in $\mathfrak S_D$.

> **Lemma S** `[proof-review]`, elementary. Let $D\ge5$.
> 1. $\mathfrak S_D$ is closed under subgroups, quotients and extensions, hence under finite products and subdirect products. So
>    $k^{[D]}/k$ is Galois, and any tower of extensions with all step groups (of Galois closures) in $\mathfrak S_D$ stays in $k^{[D]}$.
> 2. A simple section $T$ of $G$ is a section of a composition factor of $G$.
> 3. Hence: every solvable group; every group whose nonabelian composition factors are $A_m$ with $m<D$; and every group with no
>    composition factor of order $\ge|A_D|$ lies in $\mathfrak S_D$. $S_m\in\mathfrak S_D\iff m<D$. A subgroup of $S_m$ with an $A_D$
>    section needs $m\ge D$ (orders: $m!\ge D!/2>(D-1)!$).
> 4. For $D\ge9$, every group of a degree-$\le8$ engine (composition factors among $A_5,\dots,A_8$, $\mathrm{PSL}_2(7)$, $\mathrm{PSL}_2(8)$
>    and cyclic groups) lies in $\mathfrak S_D$.

*Proof.* (1) Subgroups and quotients: clear. Extensions: let $N\trianglelefteq G$, and let $H/K\cong A_D$ be a section of $G$. Then
$(H\cap N)K/K\trianglelefteq H/K$, so it is $1$ or everything. If it is everything, $H/K\cong(H\cap N)/(K\cap N)$, a section of $N$.
If it is $1$, then $H\cap N\le K$ and $H/K$ is a quotient of $H/(H\cap N)\cong HN/N$, a section of $G/N$. (2) The same argument
by induction along a composition series. (3) follows from (2). (4) follows from (3). $\square$

**First-$A_D$-step lemma** `[proof-review]`, elementary. Let $\alpha$ be real algebraic, and suppose the group of its Galois
closure over $\mathbb Q$ has an $A_D$ section (for instance $[\mathbb Q(\alpha):\mathbb Q]=D$ with group $\supseteq A_D$). Take any tower
$\mathbb Q=E_0\subset\dots\subset E_s\ni\alpha$ with $E_{j+1}=E_j(\beta_j)$ and $g_j(\beta_j)=0$, $g_j\in E_j[x]$. This covers every $P$-construction,
whatever the engine. Let $\tilde E_j$ be the Galois closure of $E_j$ over $\mathbb Q$. Then there is a $j$ such that:
- $\mathrm{Gal}(\tilde E_j/\mathbb Q)\in\mathfrak S_D$;
- $\mathrm{Gal}(g_j/\tilde E_j)\notin\mathfrak S_D$;
- hence $\deg g_j\ge D$.

*Proof.* $\mathrm{Gal}(\tilde E_s/\mathbb Q)$ surjects onto the group of $\alpha$'s closure, so it is not in $\mathfrak S_D$. Take the first $j$ at which the
group leaves $\mathfrak S_D$. $\mathrm{Gal}(\tilde E_{j+1}/\tilde E_j)$ embeds in $\prod_\sigma\mathrm{Gal}(\sigma g_j/\tilde E_j)$, and all factors are
isomorphic. Then apply Lemma S(1) and (3). $\square$

So, for $D\ge10$: square roots, conics, degree-$\le8$ engines, Bézier$\times$Bézier (degree 9) and pure Chebyshev $T_p=c$
(dihedral) are **never** the first $A_D$-step. That step is an engine of degree $\ge D$ over an $\mathfrak S_D$-base: a trinomial,
a Chebyshev trinomial, Engine S, an offset-tower intersection, or $x^D=$ (low-degree polynomial). This is the uniform place where
every $P$-construction of a degree-$D$ $A_D$-number must spend its first $A_D$. The no-go theorems below are about it.
(The first $A_D$-step need not produce $\alpha$ itself. The Loop analysis covers the case where it does, via a Tschirnhaus point.)

## 3. Theorem F$_\mathfrak S$: Lemma O, Lemma A and Theorem F over $\mathfrak S_D$

Setting of `Wall-Loop2` §0, with $k^{\rm solv}$ replaced by $k^{[D]}$: $D\ge6$, $k\subset\mathbb R$, $f\in k[x]$ of degree $D$ with group
$\supseteq A_D$, and $\psi:T_f\to\mathbb P^1$ defined over $k''\subseteq k^{[D]}$ with arithmetic monodromy $A\in\mathfrak S_D$.

> **Theorem F$_\mathfrak S$** `[proof-review]`.
> - (O$_\mathfrak S$) A subfield $E\subseteq\bar{\mathbb Q}(X_D)$ that descends to some $k'''\subseteq k^{[D]}$ is stable ($H_E\supseteq A_D$) or free ($H_E\cap A_D=1$).
> - (A$_\mathfrak S$) Every intermediate field $\bar{\mathbb Q}(t)\subseteq E\subseteq\bar{\mathbb Q}(X_D)$ descends to $k_\Omega\subseteq k^{[D]}$.
> - (F$_\mathfrak S$) $\bar{\mathbb Q}(t)$ is free. Let $E^*$ be a maximal free intermediate field, with curve $Z^*$. If $g(Z^*)\ge1$, then
>   $N_f\subseteq\hat\kappa_D\,k^{[D]}$, with the same number field $\hat\kappa_D$ as in `Wall-Loop2` Thm F. Over $\mathbb Q$ this leaves finitely many
>   fields $\mathbb Q(\alpha)$.
> - The decisive-turn version (labels $A_d$ on $C_K$, $d\ge6$) holds verbatim (`Wall-Loop2` Remark F1).

### 3.1 Proof of (O$_\mathfrak S$) and (A$_\mathfrak S$)
- *Fact 0$_\mathfrak S$.* $N_fk\cap k^{[D]}$ is Galois over $k$. Its group is a quotient of $\mathrm{Gal}(N_fk/k)\in\{A_D,S_D\}$, and it lies in
  $\mathfrak S_D$, so it is $\le C_2$. Hence $\xi(\mathrm{Gal}(\bar{\mathbb Q}/k'''))\supseteq A_D$ for every $k'''\subseteq k^{[D]}$.
- (O$_\mathfrak S$): the proof of Lemma O, word for word, with Fact 0$_\mathfrak S$.
- (A$_\mathfrak S$): as in Lemma A. $\mathrm{Gal}(k_\Omega/k'')=A/G$ is in $\mathfrak S_D$, and $k''\subseteq k^{[D]}$, so $k_\Omega\subseteq k^{[D]}$ by Lemma S(1).

### 3.2 Proof of (F$_\mathfrak S$), first part
- *$\bar{\mathbb Q}(t)$ is not stable.* If it were, $\rho:A_D\to\mathrm{PGL}_2$ would be trivial ($D\ge6$), so $t$ would factor through
  $X_D\to X_D/A_D$. Then $\mathrm{Gal}(\Omega\bar{\mathbb Q}/\bar{\mathbb Q}(X_D/A_D))$, a subgroup of $G\le A$, surjects onto $A_D$. That is an $A_D$ section of
  $A$, which is a contradiction. So by (O$_\mathfrak S$), $\bar{\mathbb Q}(t)$ is free.
- (i) Genus $\ge2$: de Franchis, unchanged.
- (ii) Genus 1: a genus-1 field strictly above $E^*$ is stable, so $A_D$ acts trivially on it (its automorphism group is
  solvable). Then a subgroup of $G$ maps onto $A_D$, a contradiction. The rest (optimal quotients, Poincaré) is unchanged.
- (iii) unchanged: $\xi_\sigma\in H_{E^*}\cap A_D=1$ for $\sigma$ fixing $\hat\kappa_Dk_\Omega$, so $N_f\subseteq\hat\kappa_Dk^{[D]}$.

### 3.3 Proof of (F$_\mathfrak S$), finiteness over $\mathbb Q$
- $\mathrm{Gal}(\hat\kappa_D\mathbb Q^{[D]}/\mathbb Q^{[D]})$ is finite, so there are finitely many candidates for $N_f\mathbb Q^{[D]}$.
- *$N_f\mathbb Q^{[D]}$ determines $N_f$.* Suppose $N_f\mathbb Q^{[D]}=N_{f'}\mathbb Q^{[D]}$. Choose a finite Galois $E\subseteq\mathbb Q^{[D]}$ with
  $N_fE=N_{f'}E$, and put $\Gamma=\mathrm{Gal}(N_fE/\mathbb Q)\le S_D\times\mathrm{Gal}(E/\mathbb Q)$.
  - By Fact 0$_\mathfrak S$, $\Gamma\supseteq A_D\times1$.
  - $A_D\times1$ is the **unique** normal subgroup of $\Gamma$ isomorphic to $A_D$. Another one, $M$, would meet it trivially, hence
    centralise it. So $M\le C_\Gamma(A_D\times1)=\Gamma\cap(1\times\mathrm{Gal}(E/\mathbb Q))$, which would put an $A_D$ section into $\mathrm{Gal}(E/\mathbb Q)$.
  - $N_f$ is the fixed field of $C_\Gamma(A_D\times1)$. This is intrinsic, so the same holds for $N_{f'}$, and $N_f=N_{f'}$.
- $N_f$ determines $\mathbb Q(\alpha)$ up to conjugacy (and the outer twin at $D=6$). $\square$

### 3.4 The class is sharp
Outside $\mathfrak S_D$, one-step pencil arguments cannot obstruct anything. A general pencil of large degree $n$ in a complete
very ample linear system on $T_f$, defined over $k$, has simple branching and monodromy $S_n$ (standard; cited, not re-proved).
Its Hilbert-generic fibres are points of $T_f$ with group $S_n\notin\mathfrak S_D$. Whenever the pencil maps a real arc onto an
interval, they include real points.

So **every Loop-type obstruction is necessarily scoped to $\mathfrak S_D$**. A $P$-construction that does not live in the inductive
class has to pay for $A_D$ with a larger alternating group, or with a group of Lie type containing $A_D$. The wall's induction
($P\supseteq\mathbb R\cap\mathbb Q^{\mathcal A_D}\Rightarrow P\supseteq\mathbb R\cap\mathbb Q^{\mathcal A_{D+1}}$, where $\mathcal A_D$ means alternating
composition factors only, all of degree $<D$; $\mathcal A_D\subset\mathfrak S_D$ by Lemma S) sits inside the scope of Theorem F$_\mathfrak S$.

## 4. Theorem N: the degree bound without solvability (branch (β) closed)

### 4.1 Cor. E2 over $\mathfrak S_D$
Assume $g(Z^*)=0$, so $E^*=\bar{\mathbb Q}(t^*)$. Take a maximal chain $\bar{\mathbb Q}(X_D)=F_0\supsetneq\dots\supsetneq F_s=F'\supsetneq E^*$. Every $F_i$ is
stable by maximality of $E^*$ and (O$_\mathfrak S$).
- **Faithfulness** (Lemma E, first paragraph): if $A_D$ acted trivially on some $F_i$, a subgroup of $G$ would map onto $A_D$.
- **(a)** $[F_0:F']\le\lfloor42\chi_D\rfloor$: Riemann–Hurwitz plus Hurwitz's bound for the faithful $A_D$-curve $Y=Y_{F'}$. No monodromy
  input.
- **(c)** $t^*:Y\to\mathbb P^1$ is primitive of degree $n=[F':E^*]$. Its geometric monodromy is a section of $G$, so it lies in $\mathfrak S_D$.
- **(d)** $F'=E^*\cdot g^*E^*$ for $g\ne1$, so $n\ge1+\sqrt{g(Y)}$. Pure field theory.
- **(b) is not needed.** Its fibre-product half is automatic for any $A_D$-stable step $F_0\supset F_1$:
  $F_0=F_0^{A_D}F_1$ by primitivity, and $[F_0:F_1^{A_D}]=[F_0^{A_D}:F_1^{A_D}]\cdot|A_D|$ with $F_1/F_1^{A_D}$ Galois. So the two fields are
  linearly disjoint. The (Mod) exclusion only concerned the monodromy of $Y_0/A_D\to Y_1/A_D$, which nothing downstream uses.

### 4.2 The bound
`scripts/WALL_loop3_numbers.py` `[exact]`: $g(Y)\ge1+(g(X_D)-1)/\lfloor42\chi_D\rfloor$ forces $n\ge1+\sqrt{g(Y)}\ge D$ for $7\le D\le40$
(asserted). For $D\ge8$ it also follows on paper: $g(Y)-1\ge D!/431>(D-2)^2$. At $D=6$ the bound is only $n\ge4$.

| $D$ | 7 | 8 | 9 | 10 | 12 | 15 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $g(Y)\ge$ | 31 | 248 | 2 178 | 21 841 | 2 889 601 | $7.9\times10^9$ |
| $n\ge$ | 7 | 17 | 48 | 149 | 1 701 | 88 813 |

> **Theorem N** `[proof-review]`, on a cited theorem. Let $D\ge7$. In the situation of 4.1, $n<N_{g(Y)}$, where $N_g$ is the constant
> of Neftin–Zieve, arXiv 2403.17167, Theorem 1.1.

*Proof.* Theorem 1.1 there: for fixed $g$ there is $N_g$ such that every indecomposable cover $X\to\mathbb P^1$ with $g(X)=g$ and degree
$n\ge N_g$ has monodromy $A_n$ or $S_n$; or $A_\ell$, $S_\ell$ on 2-sets with $g(X)=0$; or product type $A_\ell^2<\mathrm{Mon}\le S_\ell^2\rtimes C_2$
with $g(X)\le1$; or affine $C_p^i\rtimes C_k$ ($i\le2$) with $g(X)=0$. Here $g(Y)\ge2$ ($Y$ carries a faithful $A_D$-action), so only $A_n$,
$S_n$ remain. With $n\ge D$ these contain $A_D$, which contradicts (c). $\square$

**Cor. B1$_\mathfrak S$** `[proof-review]`. For each $D\ge7$, the pairs $(Y,n)$ range over a finite set: finitely many $Y$ (de Franchis,
plus $X_D$ itself) and $n<N_{g(Y)}$. The free primitive $\mathfrak S_D$-pencils of degree $n$ on $Y$ form a quasi-projective variety
$\Pi_n(Y)$. The pencils lying in 0-dimensional components form a finite, Galois-stable set, and the proof of (F$_\mathfrak S$)(iii)–(iv)
gives finitely many targets.

**What this closes.**
- Branch (β) of (GP$_0'$) ($p\le167$, $k$ unbounded) is gone. Neftin–Zieve allows affine groups only in genus 0.
- Theorem N also does the job of Prop. B for all of $\mathfrak S_D$ at once, not only for affine groups: the groups of Lie type, the
  product types with small factors, and $A_m$, $S_m$ with $m<D$.
- The cost: $N_g$ is not explicit in the part of Neftin–Zieve that was read. Prop. B's explicit $168(g-1)$ survives for affine $G$
  with $p\ge173$.

## 5. The remaining break point (GP$_0''$), and Lemma T

By §§3–4, outside finitely many targets over $\mathbb Q$, every one-step silent turn over an $\mathfrak S_D$-base by a Hilbert-generic
pencil uses a free primitive pencil $t^*$ lying in a **positive-dimensional** component $\Pi_0$ of some $\Pi_n(Y)$, from a finite list
of pairs $(Y,n)$.

**Lemma Π** `[proof-review]`. Outside finitely many further targets over $\mathbb Q$:
- the finite set $S$ of components of $\Pi_n(Y)$ through $[t^*]$ is $A_D$-stable;
- the stabiliser of $\Pi_0$ acts on it **generically freely**;
- the branch-locus map $\beta:\Pi_0\to\mathcal M_{0,r}/S_r$ is constant on $A_D$-orbits and quasi-finite. So $\dim\Pi_0\le r-3$, and
  $\Pi_0/A_D$ lies, up to finite maps, in the fibre over $[Y]$ of the Hurwitz-to-$\mathcal M_g$ map $\Phi:\mathcal H(G,\mathbf C)\to\mathcal M_g$.

*Proof.*
- Let $\kappa_4$ be a number field over which every component of every $\Pi_n(Y)$ is defined. Take $\sigma\in\mathrm{Gal}(\bar{\mathbb Q}/\kappa_4k_\Omega)$.
  Descent of $E^*$ gives $\sigma_*([t^*]\circ\xi_\sigma)=[t^*]$. Since $\sigma_*$ fixes every component, $\xi_\sigma$ maps $S$ into itself.
- As in (F$_\mathfrak S$)(iii), these $\xi_\sigma$ cover $A_D$ unless $N_f\subseteq\kappa_4\hat\kappa_Dk^{[D]}$. That case gives finitely many targets (§3.3).
- Generic freeness: $[t^*]$ has trivial stabiliser (freeness). The non-free locus is closed, being a finite union of fixed loci.
- $\beta(t\circ g)=\beta(t)$ for $g\in\mathrm{Aut}(Y)$. Fixed branch data allow finitely many covers (Riemann existence), and $\mathrm{Aut}(Y)$ is
  finite. $\square$

> **(GP$_0''$), break point over $P$ (one-step, Hilbert-generic).** For $D\ge7$: is there a pair $(Y,n)$ from the finite list such
> that $\Pi_n(Y)$ has a positive-dimensional component $\Pi_0$? It would be $A_D$-stable with generically free action and consist of
> free primitive $\mathfrak S_D$-pencils, i.e. an **isotrivial** Hurwitz family through $Y$. If so, does its twist by $f$ have a real
> $k^{[D]}$-point?

Compared with (GP$_0'$): the base field and the monodromy class are enlarged from solvable to $\mathfrak S_D$ (all of $P$ below
$A_D$), branch (β) is removed, and the component is $A_D$-stable with generically free action.

**Lemma T (isotriviality criterion)** `[proof-review]`; the deformation-theoretic input is standard (cited, not re-proved).
Let $f:Y\to\mathbb P^1$ have branch set $B$, $|B|=r\ge4$, $g(Y)\ge2$.
- The codifferential of $\Phi$ at $f$, followed by Serre duality, is the trace $f_*:H^0(Y,2K_Y)\to Q(B):=H^0(\mathbb P^1,2K_{\mathbb P^1}(B))$, a space
  of dimension $r-3$. It is followed by the injective residue map.
- So the component of $\Phi^{-1}([Y])$ through $f$ has dimension $\le\operatorname{corank}f_*$.
- Let $B_{\rm full}\subseteq B$ be the branch values whose preimages are **all** ramified, i.e. whose branch cycle is fixed-point-free.
  For $q'\in Q(B_{\rm full})$, $f^*q'$ is holomorphic: locally $f^*(dw^2/w)=e^2z^{e-2}dz^2$ with $e\ge2$. And $f_*f^*q'=n\,q'$.
- Hence $\operatorname{corank}f_*\le r-|B_{\rm full}|$ when $|B_{\rm full}|\ge3$.

**Cor. T1.**
- If every branch cycle of $t^*$ is fixed-point-free, $t^*$ is rigid on $Y$, and Cor. B1$_\mathfrak S$ applies.
- In general, $\dim\Pi_0\le\#\{i:\ x_i\text{ has a fixed point}\}$ as soon as at least three branch cycles are fixed-point-free.
- Sanity check: Galois covers (regular action) are rigid. This matches quasi-finiteness of equisymmetric strata.

**What (GP$_0''$) needs, in one line:** a primitive $\mathfrak S_D$-group of bounded degree with branch cycles that have fixed points, whose
cover from the fixed $A_D$-curve $Y$ moves isotrivially, $\operatorname{corank}t^*_*\ge1$ at every point of an $A_D$-stable family.
- The real-arc condition has not been used anywhere in Loop, Loop2 or here. It is the one unused hypothesis.

## 6. Higher engines: Theorem K$_\delta$, and where $P$ escapes (§0.2(a), (c))

The engine $x^D=$ (degree-$m$ polynomial) needs a point on the twist $V_f$ of $V=\{e_1=\dots=e_{D-m-1}=0\}\subset\mathbb P^{D-1}$, which has
dimension $m$. Trinomials: $m=1$. $x^D=$ quadratic: $m=2$. $x^D=$ cubic: $m=3$. A point is reached in a Hilbert-generic fibre of a
generically finite $\psi:V_f\dashrightarrow B$ onto an $m$-fold, or on a curve inside $V_f$.

**Dimension-free parts** `[proof-review]`. Lemma O$_\mathfrak S$ and Lemma A$_\mathfrak S$ are statements about subfields of $\bar{\mathbb Q}(V)$ and hold
verbatim for any $m$.

> **Theorem K$_\delta$** `[proof-review]`, on cited classifications. Let $\psi:V\dashrightarrow B$ be dominant, generically finite and
> $A_D$-stable, with $\psi\circ g=\rho(g)\circ\psi$, and $B$ rational of dimension $\delta$. If $A_D\not\hookrightarrow\mathrm{Cr}_\delta(\mathbb C)$, then $\rho$ is
> trivial and the monodromy of $\psi$ has an $A_D$ section.
> - $\delta=2$ ($x^D=$ quadratic): the nonabelian simple subgroups of $\mathrm{Cr}_2$ are $A_5$, $A_6$, $\mathrm{PSL}_2(7)$ (Dolgachev–Iskovskikh). So
>   this holds for $D\ge7$.
> - $\delta=3$ ($x^D=$ cubic): Prokhorov's classification (arXiv 0908.0678) gives $A_5$, $A_6$, $A_7$, $\mathrm{PSL}_2(7)$, $\mathrm{SL}_2(8)$, $\mathrm{PSp}_4(3)$.
>   So this holds for $D\ge8$.
> - Any $\delta$: $\mathrm{Cr}_\delta$ is Jordan (Prokhorov–Shramov, using Birkar's BAB). So its finite simple subgroups have bounded order, and
>   this holds for $D>D_0(\delta)$. Every engine has $\le8$ dials, so one bound covers the whole toolkit.

*Proof.* As Thm K.1: $\rho(A_D)\subseteq\mathrm{Bir}(B)=\mathrm{Cr}_\delta$, and $A_D$ is simple, so $\rho$ is trivial. Then $\psi$ factors through $V/A_D$. $\square$

The cited lists were taken from the abstracts and the standard literature; they were not re-checked.

**Where the $P$-engines escape** `[proof-review]`. For $m\ge2$, a point of $V_f$ over an $\mathfrak S_D$-field can come from a curve
$C\subset V_f$ defined over $k''$ that is **not** $A_D$-stable, for instance a linear section. $\bar{\mathbb Q}(C)$ is not a subfield of $\bar{\mathbb Q}(V)$,
and Fact 0 and Lemma O do not constrain pencils on $C$.
- What survives on $C$ is Theorem N's mechanism. A primitive $\mathfrak S_D$-pencil on $C$ with $g(C)\ge2$ has degree $<\max(N_{g(C)},D)$.
- Its degree-$n$ fibres with $n<D$ need gon$(C)<D$.
- So the $P$-specific question is **low-gonality or rigid curves in the Tschirnhaus surface or 3-fold, defined over $\mathfrak S_D$-fields**.
  This is the precise answer to §0.2(a): it is the first place where a $P$-engine is not covered by any Loop-type no-go.

**§0.2(c), the linear-subspace attempt, and its break** (`scripts/WALL_loop3_numbers.py` table 2 `[exact]`; adjunction for the
complete intersection, smoothness not checked).
- $K_V=\mathcal O(c)$ with $c=k(k+1)/2-D$, $k=D-m-1$.
- The 3-fold ($m=3$) has $c<0$ (Fano) iff $D\le7$, and $c>0$ for $D\ge8$. The surface ($m=2$) is a K3 at $D=6$ and has $c>0$ for $D\ge7$.
- The expected dimension of the Fano scheme of lines on the 3-fold is $3,1,-2$ at $D=6,7,8$, and it decreases after that.
- So the Hilbert–Wiman / polar-cone route (lines or rational curves on $V$ over solvable extensions) is available in expected
  dimension only for $D\le7$.
- For $D\ge8$, $V$ is of positive canonical degree, hence not uniruled if smooth. Rational curves cannot pass through a general
  point, and the curves of §6 must have genus $\ge1$.
- **Break point (c):** nothing is known about low-gonality curves of positive genus on $V_{D-4}$ for $D\ge8$. In particular the actual
  Fano scheme of this special $V$ may exceed its expected dimension (unchecked). This is where the S93–S94.4 one-step closure
  (gonality census, partly unchecked per S118.4) would have to be redone, now as a question about **curves in $V$**, not about points.

## 7. What this does not do

- It proves no membership, and it does not change whether the wall is true for $M$, $M_8$ or $P$.
- It is not a reformulation:
  - Theorem F$_\mathfrak S$ is a decided exclusion for a strictly larger class of constructions than Theorem F. That class covers the
    whole $P$-toolkit below $A_D$, and §3.4 shows it is the largest possible.
  - Theorem N decides branch (β).
  - Lemma T / Cor. T1 is a decided rigidity criterion.
  - The break point (GP$_0''$) is (GP$_0'$) with (β) removed and the $A_D$-stability added, over a larger class.
- Scope: one step, Hilbert-generic fibres, the first $A_D$-step producing $\alpha$ directly. Not covered: sporadic points; multi-step
  silent towers; first $A_D$-steps that produce some other $A_D$-field; points on non-stable curves in $V_f$ for $m\ge2$ (§6).
- **Cited, not re-proved:**
  - Neftin–Zieve Thm 1.1 (statement read verbatim; proof not checked; $N_g$ not explicit in the part read);
  - general pencils have $S_n$ monodromy;
  - the Kodaira–Spencer/trace description of $d\Phi$;
  - Dolgachev–Iskovskikh, Prokhorov, Prokhorov–Shramov, Birkar;
  - plus everything `Wall-Loop2` §6 cites.

## 8. Next

1. **(GP$_0''$) rigidity, using Lemma T.**
   - For a free primitive $\mathfrak S_D$-pencil on a curve $Y$ with faithful $A_D$-action, show $t^*_*:H^0(Y,2K_Y)\to Q(B)$ is surjective.
   - Handle: $H^0(Y,2K_Y)$ is an $A_D$-module, and the translates $t^*\circ g$ have the same branch set $B$ and the same image
     $t^*_*\big(H^0(2K_Y)\big)$, since $(t^*\circ g)_*=t^*_*\circ g_*$.
   - Break to look for: a corank that survives averaging over $A_D$.
   - Write first. Test against Cor. T1's Galois sanity case.
2. **§6 break (c):** curves of gonality $<D$, or rigid curves, on $V_{D-4}$ ($D\ge8$) over $\mathfrak S_D$-fields. Write the attempt first:
   Lazarsfeld-type gonality bounds for curves on complete intersections of positive canonical degree. A uniform lower bound
   gon$(C)\ge D$ for every curve $C\subset V_{D-4}$ with $g(C)\ge2$ would extend the §4 no-go to the 3-fold engine.
3. Do not run pencil or curve searches on $X_7$ or $V_{4}$ ($D=8$). That is per-instance drift.
