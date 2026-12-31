# Canonical singularities of the helper quotient (Joint Variety Lemma 4.1)

2026-12-31 · Claude Code (Opus 5.5) · Front 4 (family node: Joint Variety Theorem C, Canonical Forms Corollary G) · [proof-review]

**Short answer.**
1. **Canonical Forms Corollary G never needed Lemma 4.1** (Theorem A). Corollary G uses only holomorphic top forms
   (bigness of $|K|$, not of $|mK|$). Invariant top forms descend to every resolution of a quotient with *rational*
   singularities, and all quotient singularities are rational. So Corollary G and its consequences (Theorem C at $k=n-5$
   and (RU) at $r_0=1,2$ for $9\le n\le11$) do not depend on the audit point. They still depend on the [proof-review]
   steps of Canonical Forms itself (Lemma P, Theorem R).
2. **Lemma 4.1 is true as stated, with a new proof** (Theorem B). For every $G\subseteq N_h\rtimes S_k$ the quotient
   $\widetilde X/G$ has canonical singularities. The original check was done only at general points of fixed loci. Over
   the exceptional locus, plain age counts on the local cover can drop to $3/4$. Two further inputs are needed and are
   proved here: (i) eigenvalues coming from the rows; (ii) $G$ acts by the same sign on every row of a column. Input (ii)
   excludes fixed points at the "twisted" exceptional points where the count would fail.
3. Verdict: **verified (and the Canonical Forms dependency is removed).** Both statements are paper proofs awaiting an
   independent audit. No computation was run.

The wall is unchanged. This settles an audit dependency of a family statement.

---

## 0. Relevance gate

**Uniform statement.** Joint Variety Lemma 4.1: $\widetilde X_{n,m}/G$ has canonical singularities for all $n,m$ and all
$G\subseteq N_h\rtimes S_k$. It is load-bearing for Joint Variety Theorem C (all listed $k$) and was flagged as the
load-bearing audit point of [Canonical Forms](Wall-Canonical-Forms.md) §5.

**Outcomes.** If it holds, Theorem C's LP certificates stand as written. If it fails, every pluricanonical certificate needs
a correction along the non-canonical centres. Separately, the question is whether Canonical Forms Corollary G needs it at all.

## 1. Local model

Notation as in [Joint Variety](Wall-Joint-Variety.md) §§1–2: $\beta:\widetilde B\to\mathbb P(V)$ is the De Concini–Procesi model
for the building set $\{L_{A,B}:a,b\ge1,(a,b)\ne(1,1)\}$, $\widetilde X$ is the normalisation of $\widetilde B$ in the
$K_0=(\mathbb Z/2)^{nm}/\langle\mathbf 1\rangle$ Kummer cover, and $G\subseteq N_h\rtimes S_k$ acts on $\widetilde X$ through
$\Gamma=K_0\rtimes S_k$. Every component of the snc divisor $\beta^{-1}(\text{arrangement})$ is branched.

**Lemma 1.1 (local uniformisation).** Let $y\in Y=\widetilde X/G$ be the image of $x\in\widetilde X$ over $\bar x\in\widetilde B$. Let
$D_1,\dots,D_r$ be the divisor components through $\bar x$ with local equations $x_1,\dots,x_r$. Let $U$ be the germ of the
$(\mathbb Z/2)^r$-cover $u_\alpha^2=x_\alpha$, and $\Delta=(\mathbb Z/2)^r$ its deck group. Then $(Y,y)\cong(U/\hat H,0)$, where $\hat H$ is the finite group
of all lifts to $U$ of elements of $G_x$. It contains $G_0=\hat H\cap\Delta$.

*Proof.* $\pi_1$ of the germ of $\widetilde B\setminus\bigcup D_\alpha$ is $\mathbb Z^r$, and $U^\circ$ corresponds to $2\mathbb Z^r$, a characteristic subgroup.
The germ of $\widetilde X^\circ$ at $x$ corresponds to a subgroup $\Lambda\supseteq2\mathbb Z^r$. An element of $G_x$ induces an automorphism of $\mathbb Z^r$ that
maps $\Lambda$ to itself and $2\mathbb Z^r$ to itself, because $S_k$ permutes the arrangement and the building set. So it lifts to $U^\circ$, and
the lift extends over the normal germ $U$. The lifts form an extension of $G_x$ by $\Lambda/2\mathbb Z^r$. $\square$

So $Y$ has **quotient singularities**. Linearise $\hat H$ at $0$ (Cartan). Its elements normalise $\Delta$, so they permute the
lines $L_\alpha$ (the $\Delta$-character lines, with $L_\alpha^{\otimes2}=N_\alpha$, the normal line of $D_\alpha$) and preserve the
complement $T'$ (the tangent directions of the stratum). If $g$ permutes the $L_\alpha$ in a cycle of length $\ell$ with scalar
product $e^{2\pi i\theta}$, then the image $\bar g$ permutes the $N_\alpha$ with product $e^{2\pi i\bar\theta}$, $\bar\theta=\{2\theta\}$. Hence
$$
{\rm age}_U(g)=\sum_{L\text{-cycles}}\Big(\theta_c+\frac{\ell_c-1}2\Big)+{\rm age}_{T'}(\bar g),\qquad \theta_c\in\Big\{\frac{\bar\theta_c}2,\ \frac{\bar\theta_c+1}2\Big\}. \tag{1.1}
$$

**Lemma 1.2 (criterion).** If every element of $\hat H$ that is neither the identity nor a reflection has ${\rm age}_U\ge1$, then
$(Y,y)$ is canonical.

*Proof.* Let $E$ be an exceptional divisor over $Y$, and let $E'$ be a divisor over $U$ above it with inertia group $I$, which is
cyclic, $I=\langle g\rangle$. The map $p:U/I\to Y$ is unramified at the generic point of the image $E''$ of $E'$. From
$K_{U/I}=p^*K_Y+R_p$ with $R_p\ge0$ not containing $E''$, we get $a(E;Y)\ge a(E'';U/I)$. The quotient $U/I$ is toric, with lattice
$N=\mathbb Z^r+\mathbb Z v_g$ in the eigenbasis of $g$. A lattice point off the rays has the form $v_{g^j}+m$ with $m\in\mathbb Z_{\ge0}^r$. If $g^j$ is not a
reflection, its log discrepancy is at least ${\rm age}(g^j)\ge1$. Otherwise $m$ has a coordinate $\ge1$ off the ray of $g^j$, and the
log discrepancy is $>1$. $\square$

The age bound in Lemma 1.2 is sufficient, not necessary. Example: at the flat $(\{i\},\{j_1,j_2\})$ in the antisymmetric
direction, $\Gamma$ contains an element with eigenvalues $(i,-1,1,\dots)$ on $U$, age $3/4$. Its square is a reflection, and $U/I$ is still
canonical. The proof below avoids such elements by using the structure of $G$.

## 2. Theorem A: top forms need no canonical singularities

**Theorem A [proof-review].** Let $Z\to Y=\widetilde X/G$ be any resolution. Then $H^0(Z,K_Z)$ is the space of $G$-invariant
top forms on $\widetilde X$ that are holomorphic outside codimension 2.

*Proof.* (1) By Lemma 1.1, $Y$ has quotient singularities. These are rational (Viehweg 1977; Boutot 1987). By Kempf's criterion
$\pi_*\omega_Z=\omega_Y=j_*\omega_{Y_{\rm reg}}$, so $H^0(Z,K_Z)=H^0(Y_{\rm reg},K)$. (2) An invariant form descends across the generic point of
a reflection divisor: with local action $x_1\mapsto\zeta x_1$ of order $e$, invariance gives $g\,dx_1=x_1^{e-1}h(x_1^e)\,dx_1=\tfrac1e h\,dy$, so it
is holomorphic. The converse is clear. Elsewhere in codimension 1 the quotient map is étale. Hartogs on the normal $Y$ finishes. $\square$

**Corollary A.** [Canonical Forms](Wall-Canonical-Forms.md) Corollary G holds without the Lemma 4.1 proviso. Its forms
$\omega\sum{\rm sgn}(\pi)w^{\pi S}$ are $G$-invariant and holomorphic in codimension 1 on $\widetilde X$ (Lemma P, Theorem R). By
Theorem A they are holomorphic on $Z$. Their map is generically finite on $X$ (§4 there, [exact mod p]), hence on $Z$. So $K_Z$ is big.
This covers Theorem C at $k=n-5$ and (RU) at $r_0=1,2$ for $9\le n\le11$. The same applies to every $h^0(K)$ count in Canonical
Forms §2.

Theorem A does not cover pluricanonical forms. Joint Variety Lemma 2.3 and the Theorem C LP certificates use $\mathbb Q$-divisors, so they
need Theorem B.

## 3. Theorem B: $\widetilde X/G$ is canonical

**Theorem B [proof-review].** For all $n,m\ge2$ and every subgroup $G\subseteq N_h\rtimes S_k$ (in particular $S_k$ and $N_h\rtimes S_k$), $\widetilde X/G$ has
canonical singularities.

Fix $g\in\hat H$ with image $\sigma\in S_k$. If $\sigma=1$, then $g\in\Delta$ is a sign vector of age $|{\rm supp}|/2$, a reflection iff the support is 1. So assume
$\sigma\ne1$. By Lemma 1.2 it suffices to show ${\rm age}_U(g)\ge1$ unless $g$ is a reflection, or that $g$ fixes no point.

**3.1 Spectra on the wonderful model.** A point $\bar x$ over $p\in\mathbb P(V)$ is given by a nested set of flats (for each flat $F$
of the nest a line $\ell_F$ in its relative normal space). Semisimplified, the tangent space is built level by level. At a level
$F=(A,B)$ with parent eigenvalue $\lambda_{\rm par}$ it contributes the normal line $\ell_F$ (eigenvalue $\lambda_F$) and
${\rm Hom}(\ell_F,W_F/\ell_F)$, where $W_F$ has the spectrum of $N_F$ divided by $\lambda_{\rm par}$. Deeper levels replace normal pieces of
this Hom by their own data in the same way. As a $\sigma$-module,
$$
N_F\cong(\mathbb C^A\oplus\mathbb C^B)/\mathbb C(\mathbf 1,-\mathbf 1),\qquad {\rm spec}\,N_F=\{1^{a-1}\}\cup{\rm spec}(\sigma|\mathbb C^B), \tag{3.1}
$$
since $\sigma$ fixes the rows. Call a level **twisted** if its eigenvalue relative to its parent is $\ne1$. Level 0 is the point $p$
itself, inside the deepest flat containing it.

**3.2 Untwisted points** (no twisted level). The spectrum of $\bar g$ on $T_{\bar x}\widetilde B$ is then ${\rm spec}(\sigma|V)\setminus\{1\}$. Every
$\sigma$-fixed divisor through $\bar x$ has normal eigenvalue 1, so $\theta\in\{0,\tfrac12\}$ on its line. In (1.1) an $L$-cycle of length $\ell$
contributes $\ge(\ell-1)/2$. If ${\rm age}_U(g)<1$, there is at most one $L$-cycle and it has length 2.
- *No $L$-cycle.* All nontrivial eigenvalues lie in $T'$, so ${\rm age}_{T'}=\sum_{\sigma\text{-cycles}}(L-1)/2\ge1$, unless $\sigma$ is a transposition.
  In that case the age is $\tfrac12+\tfrac12\#\{\theta=\tfrac12\}$, which is $<1$ only for a reflection.
- *One $L$-2-cycle with eigenvalues $\pm\sqrt{\bar c}$.* If they are $\{1,-1\}$ and $\theta=0$, then $T'$ carries
  ${\rm spec}(\sigma|V)\setminus\{1,1,-1\}$, of age $<\tfrac12$ only if $\sigma$ is a transposition and $T'$ is trivial; then $g$ is a reflection. If $\theta=\tfrac12$,
  the cycle alone gives 1. If they are $\{\lambda,-\lambda\}$ with $\lambda\ne\pm1$, both lie in ${\rm spec}(\sigma|V)$. Removing them from their
  $\sigma$-cycle(s) leaves age $\ge\tfrac12$ in $T'$. (A 3-cycle cannot contain both $\lambda$ and $-\lambda$, and a cycle of length $L\ge4$ keeps
  age $\ge\tfrac34$.) The total is $\ge1$.

**3.3 Twisted points.** Let $F=(A,B)$ be the **topmost** twisted level, so every ancestor is untwisted and (3.1) holds unchanged
at $F$. Let $\lambda=\lambda_F=e^{2\pi i\varphi}\ne1$. Normalise a vector $v$ of $\ell_F$ by the shift so that $v|_A=0$; this is possible since $\sigma$ fixes
the rows and $\lambda\ne1$. Then $v|_B$ is a $\lambda$-eigenvector of $\sigma$ on $\mathbb C^B$, supported on a union $S$ of $\sigma$-cycles. The flats through
$\ell_F$ inside $\mathbb P(N_F)$ are the $(A',B')$ with $A'\subseteq A$, $B'\subseteq B\setminus S$, and the hyperplanes $H_{ij}$ with $j\notin S$. The
$\mathbb C^S$-directions of ${\rm Hom}(\ell_F,N_F/\ell_F)$ lie in all of them, so they are **tangent** (part of $T'$, never halved). Their eigenvalues
are $\{\mu/\lambda:\mu\in{\rm spec}(\sigma|\mathbb C^S)\}$ minus one 1.
- *A cycle in $S$ of length $L\ge3$:* its directions give the nontrivial $L$-th roots, age $(L-1)/2\ge1$.
- *$S$ = $q\ge2$ two-cycles ($\lambda=-1$):* eigenvalues $\{-1\}^q\cup\{1\}^{q-1}$, age $q/2\ge1$.
- *$S=C=\{j_1,j_2\}$, one 2-cycle, $\lambda=-1$.* The symmetric direction on $C$ gives $-1$ (age $\tfrac12$), and $\theta_F\in\{\tfrac14,\tfrac34\}$.
  We need $\tfrac14$ more, or no fixed point.
  - **(Row signs.)** $g$ acts on $w_{ij}$ by $w_{ij}\mapsto c_jw_{i\sigma(j)}$ with the **same** sign $c_j$ for every row $i$. For a row $i$ let $M_i$
    be the product of the $U$-eigenvalues of $g$ over the levels whose flat contains $i$ and $C$. Comparing the leading terms of
    $w_{ij_1},w_{ij_2}$ at a fixed point gives $c_{j_1}c_{j_2}=\lambda_x^2M_i^2$, with $\lambda_x$ the projective scalar, the same for all rows. For
    $i\in A$, $M_i^2=\mu_F^2\cdot1=e^{4\pi i\theta_F}=-1$, since ancestors are untwisted and contribute $\pm1$. For $i\notin A$, the levels containing $i$ and $C$
    are strict ancestors, so $M_i^2=1$. (A row whose $C$-entries do not vanish at $x$ has $M_i=1$. If the two entries vanish along two
    strict transforms $\widetilde H_{ij_1},\widetilde H_{ij_2}$, which happens only for a minimal building set, $g$ swaps them: that $L$-2-cycle adds
    $\ge\tfrac12$ and we are done.) So **if $A\ne[n]$, $g$ fixes no point over $\bar x$.**
  - **$A=[n]$.** ${\rm Hom}(\ell_F,N_F/\ell_F)$ has $n-1$ more eigenvalues $-1$ from the row differences. If $B_0=B\setminus C=\varnothing$ they are tangent,
    and the total is $\ge\tfrac14+\tfrac12+\tfrac12$. Otherwise the deeper flat $G=([n],B_0)$ is in the nest, with $\ell_G$ of eigenvalue $\varepsilon$ in
    ${\rm Hom}(\ell_F,N_G)$, whose spectrum is $\{-1\}^{n-1}\cup\{-\nu:\nu\in{\rm spec}(\sigma|\mathbb C^{B_0})\}$. If $\varepsilon=-1$, then $\theta_G\ge\tfrac14$ and the total is $\ge1$. Otherwise
    $\varepsilon=-\nu$ with $\nu\ne1$ an eigenvalue of a $\sigma$-cycle $C'\subseteq B_0$ of length $L'\ge2$. The same normalisation at $G$ makes the
    $C'$-directions tangent with eigenvalues the nontrivial $L'$-th roots, age $\ge\tfrac12$. Total $\ge\tfrac54$.
- *Level 0 twisted* ($p$ itself an eigenline, $\lambda_p\ne1$). Normalise $v|_{\rm rows}=0$. If some column is outside $S$, the deepest flat
  is $([n],{\rm cols}\setminus S)$, and its tangent space at $p$ has spectrum $\big({\rm spec}(\sigma|\mathbb C^S)\cup\{1\}\big)/\lambda_p$ minus one 1. For $L\ge3$
  this already gives $\ge1$. For a single 2-cycle it gives $\{-1,-1\}$, age 1. If $S$ is all columns, $T_p\mathbb P(V)$ has at least $n-1$
  eigenvalues $\lambda_p^{-1}$ from the rows, plus the $S$-directions, again $\ge1$.

In every case ${\rm age}_U(g)\ge1$, $g$ is a reflection, or $g$ fixes no point. Lemma 1.2 gives Theorem B. $\square$

**Where the original argument was short.** Joint Variety §4 computed ages only at general points of fixed loci, where (1.1) has
no $L$-lines. Over exceptional divisors, half-integer lifts $\theta=\bar\theta/2$ appear, and the plain count can drop to $3/4$
(§1 example). The rows rescue it: either through the $n-1$ row-difference eigenvalues, or through the column-uniform signs of $G$,
which exclude the fixed points. A larger group with independent signs per entry would need the finer criterion of Lemma 1.2's proof.

## 4. Consequences

- Joint Variety Lemma 4.1 holds: Theorem C's LP certificates stand as written (still [proof-review] as a whole).
- Canonical Forms Corollary G no longer has a proviso (Theorem A). Theorem B gives a second route.
- **Earliest unaudited step now** for Corollary G: Canonical Forms Lemma P step 3 (order = min over characters) and the sign
  computation of Lemma P step 5. Then this note's §3.3 row-sign lemma.

## References

- M. Reid, *Young person's guide to canonical singularities*, Proc. Symp. Pure Math. 46 (1987) (Reid–Tai criterion).
- E. Viehweg, *Rational singularities of higher dimensional schemes*, Proc. AMS 63 (1977); J.-F. Boutot, *Singularités rationnelles et
  quotients par les groupes réductifs*, Invent. Math. 88 (1987) (quotient singularities are rational).
- G. Kempf et al., *Toroidal embeddings I*, LNM 339 (1973) (Kempf's criterion $\pi_*\omega_Z=\omega_Y$).
- C. De Concini, C. Procesi, *Wonderful models of subspace arrangements*, Selecta Math. 1 (1995).
- Repo: [Joint Variety](Wall-Joint-Variety.md) §§2,4; [Canonical Forms](Wall-Canonical-Forms.md) §§1,4,5.
