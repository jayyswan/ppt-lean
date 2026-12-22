# Wall-Engine-S-Conductor: the full singularity structure of Engine S, its conductor, and covering gonality $\gtrsim n^2/8$

2026-12-22 · Claude Code · R5 line, break point (ES-c) of [Chebyshev Moment](Wall-Chebyshev-Moment.md) §7, §9 item 1. Full
$P$-toolkit, engine Engine S $(p,1)$. New proofs are **[proof-review]**. Checks are in `scripts/WALL_engine_s_conductor.py`
(output `_out.txt`, about one minute): **[exact]** for the identities, the Hilbert functions (mod $\ell$) and the section
budget; **[numerical]** for the Jacobian ranks and the roots of the exact eliminants. No Lean. No missing root is acquired, and
the wall status is unchanged.

## 0. Relevance gate, summary

**Gate (AGENTS §5).**
- (i) *Uniform statement.* The TS/Chebyshev one-step question for Engine S $(p,1)$, for **all** $p$: can a curve of bounded degree
  on the twisted Engine S Tschirnhaus 3-fold, over an $\mathfrak S_n$-field, carry an $\mathfrak S_n$-pencil of low degree
  ($n=2p$)? Engine S is the four-dial engine, and it reaches totally real targets in every even degree. So unlike the TS engines
  (Chebyshev Moment Remark R), an exclusion for it is **not** vacuous on Wall-Sym targets.
- (ii) *Outcomes.*
  - If the conductor and all other singularities can be controlled, Theorem K (covering gonality) and Theorem Ch transfer to Engine S
    outside a surface exception. That would be a decided statement weaker than the wall (PLAN-wall §0.1).
  - If an uncontrollable singularity appears, it is the new break point.
- *Pre-registered failure (Chebyshev Moment §7):* a conductor so large that the cheap section $b_4^k$ uses up the canonical degree.
  This did not happen. The conductor is $\binom{p-2}2$ per branch, and the binding constraint comes from a different stratum (§4).

**Results.**
1. **Lemma D (deficiency bound).** For $b_4\ne0$, $\gcd(F,F')$ divides an explicit quartic $R$. The only exception is
   $F=(z^p+c)^2$, the $\mu_p$ point. So off $\Sigma_0$ the deficiency is $\le4$, except at that one point.
2. **Theorem 1 (singular locus).** $\operatorname{Sing}W_p=\Sigma_0\cup\{\text{deficiency}\ge4\}$, for every $p\ge4$. The proof is
   the transversality criterion plus the Euler element $2pF-zF'$, which always lies in the tangent conditions.
3. **Lemma C (conductor).** Along $\Sigma_0\setminus\Sigma_{00}$, $W_p$ is locally (ordinary $(p-2)!$-fold curve point)
   $\times$ (smooth). The tangent cone is the reduced complete intersection $\{e_1=\dots=e_{p-2}=0\}$. The conductor has order
   $c_p=\binom{p-2}2=(p-2)(p-3)/2$ on every branch, and $\delta=(p-2)!\,c_p/2$. This **settles (ES-c)**.
4. **Props 4.1–4.2 (the deeper strata of $\Sigma_0$).** Two strata remain: the curve $\Sigma_{00}$ ($p$ roots at $0$) and the point
   $P_*$ ($p+1$ roots at $0$). Each is resolved by one blow-up plus normalization. The discrepancies are $-p(p-3)/2$ and
   $-(p-3)(p+2)/2$.
5. **Prop. O.** Every deficiency-4 point other than $\mu_p$ is an **ordinary double point** (terminal), for every $p$. The key
   identity is that the residue relation of the conditions is the polynomial $q$, and $q(\xi)\xi^{p-1}=-2pb_4\ne0$ at every multiple
   root.
6. **Theorem K$_S$.** $\operatorname{cov.gon}(W_p)\ge q_p+2$, where $q_p=\tfrac12(p-5)(p+1)$ for odd $p$ and
   $q_p=\tfrac12(p-4)(p+1)$ for even $p$. This exceeds $n=2p$ for every $p\ge8$, and is $\sim n^2/8$. It settles the Engine S row
   of S94.4 (gap S118.4), with $q_p+2$ in place of the unproven canonical bound.
7. **Theorem Ch$_S$.** This is Theorem Ch for Engine S with $n=2p\ge16$ and pencil degree $\le q_p+1$, outside finitely many targets
   per curve degree, totally real targets included. It has one exception: curves inside an $A_n$-stable **surface** of $W_p$ that is
   covered by curves of gonality $\le q_p+1$. **New break point (ES-s)**, strictly smaller than (ES-c).

---

## 1. Setting (from Chebyshev Moment §7)

- $F=F_b=z^{2p}+b_1z^{p+1}+b_2z^p+b_3z^{p-1}+b_4$. $\hat L=\{F_b\}$ is a 4-dimensional affine space of monic polynomials. Its
  direction space is $W_4=\langle1,z^{p-1},z^p,z^{p+1}\rangle$.
- $\hat W_p=\{y\in\mathbb C^{2p}:\prod(z-y_i)\in\hat L\}$, the affine cone, cut out by $e_k(y)=0$ for
  $k\in[1,2p-1]\setminus\{p-1,p,p+1\}$. That is $2p-4$ equations.
- $W_p=\mathbb P(\hat W_p)\subset\mathbb P^{2p-1}$ is a complete-intersection 3-fold with $K=\mathcal O(2p^2-6p)$. $S_{2p}$ permutes
  the coordinates. The fibres of $\hat W_p\to\hat L$ are finite, so $\hat W_p$ is a complete intersection of dimension 4 everywhere.
- The reading $t=\tan(\theta/2)$ is a coordinatewise Möbius map, birational on labelled root spaces. So covering gonality can be
  computed on this model.
- **Transversality criterion** (CM §7): $\dim T_y\hat W_p=\delta+\dim(I_y\cap W_4)$. Here $\delta=\deg\gcd(F,F')$, $g=\gcd(F,F')$
  and $I_y=g\cdot\mathbb C[z]_{<2p-\delta}$. Equivalently, $y$ is smooth iff the conditions "$g\mid G$" have rank $\delta$ on $W_4$.
- Strata: $\Sigma_0=\{b_4=0\}$, where $F=z^{p-1}h$ with $h=z^{p+1}+b_1z^2+b_2z+b_3$ (CM Prop. N). Note $F'(0)=0$ always, since
  $1\notin\{p-1,p,p+1\}$. So $b_4=0$ forces $z^{p-1}\mid F$.
- Write $\Sigma_{00}=\{b_3=b_4=0\}$, where $F=z^p(z^p+b_1z+b_2)$, and $P_*=\{b_2=b_3=b_4=0\}$, where $F=z^{p+1}(z^{p-1}+b_1)$.
- The $\mu_p$ point is $F=(z^p-\lambda)^2$.

## 2. Lemma D and Theorem 1: the singular locus

Put
$$q=(p-1)b_1z^2+pb_2z+(p+1)b_3,\qquad r=(p+1)b_1z^2+pb_2z+(p-1)b_3,\qquad R=rq-4p^2b_4z^2 .$$

> **Lemma D** [proof-review; identities [exact], $p\le24$, Part 1].
> - (a) $E:=2pF-zF'=z^{p-1}q+2pb_4$, and $F'=z^{p-2}(2pz^{p+1}+r)$.
> - (b) $z^{2p-3}R=z^{p-2}\,r\,E-2pb_4F'$. Hence, if $b_4\ne0$, then $g=\gcd(F,F')$ divides $R$ (since $g$ is prime to $z$).
> - (c) $R\equiv0$ iff $b_1=b_3=0$ and $b_2^2=4b_4$, i.e. $F=(z^p+b_2/2)^2$.
> - Hence, for $b_4\ne0$: $\delta\le4$, unless $F$ is the $\mu_p$ point ($\delta=p$).

*Proof.*
- (a) and (b) are polynomial identities. For (b): $z^{p-1}R=r(E-2pb_4)-2pb_4(2pz^{p+1})$, and $2pz^{p+1}=z^{2-p}F'-r$.
- (c): the $z^4$ coefficient of $R$ is $(p^2-1)b_1^2$, so $b_1=0$. Then the constant term is $(p^2-1)b_3^2$, so $b_3=0$. What remains is
  $p^2b_2^2-4p^2b_4$. $\square$

> **Theorem 1** [proof-review; spot checks [numerical], Part 3]. For $p\ge4$,
> $$\operatorname{Sing}W_p=\Sigma_0\ \cup\ \{y:\ \delta(F_y)\ge4\}.$$
> Off $\Sigma_0$ the second set consists of the $\mu_p$ point ($\delta=p$) and points with $\delta=4$ exactly (Lemma D).

*Proof.*
- **Euler element.** $E=2pF-zF'\in W_4$ by (a), and $g\mid E$. Also $E\ne0$ unless $F=z^{2p}$, which is the cone vertex. ($E$ is $-d\Phi_y$
  of the Euler field.) So the conditions have a nonzero common zero in $W_4$, and their rank is $\le3$. Every point with
  $\delta\ge4$ is therefore singular.
- **$\delta\le3$, all multiple roots nonzero.** On the subspace $z^{p-1}\langle1,z,z^2\rangle\subset W_4$, the condition
  $g\mid z^{p-1}Q$ is $g\mid Q$, since $g$ is prime to $z$. For $\deg Q\le2$ and $\deg g=\delta\le3$ these $\delta$ conditions are
  independent. So $y$ is smooth.
- **A root at $0$.** This happens iff $b_4=0$, and then the multiplicity is $m_0\in\{p-1,p,p+1\}$. By the Chinese remainder
  theorem the conditions split by cluster. The condition $z^{m_0-1}\mid G$ on $W_4$ kills only $c_0$ when $m_0\le p$, and only
  $c_0,c_1$ when $m_0=p+1$. So its rank is $\le2<m_0-1$ for $p\ge4$ (the cases are $1<p-2$, $1<p-1$, $2<p$), while it contributes
  $m_0-1$ to $\delta$. Hence the total rank is $<\delta$, and every point of $\Sigma_0$ is singular. $\square$

## 3. Lemma C: the conductor along $\Sigma_0$

> **Prop. 3.1 (local product structure)** [proof-review]. Let $y^0\in\Sigma_0$ with $b_3\ne0$. Then near $y^0$, $\hat W_p$ is
> isomorphic to $X_{\rm tr}\times(\text{smooth 3-fold germ})$, where
> $$X_{\rm tr}=\{v\in\mathbb C^{p-1}:\ e_k(v)=\psi_k(e_{p-1}(v)),\ 1\le k\le p-2\},\qquad\psi_k(0)=0,$$
> and $v$ are the labelled small roots.

*Proof.*
- **Hensel splitting.** Write $F=A\cdot B$, with $A$ near $z^{p-1}$ and $B$ near $h_0$, where $B(0)\ne0$. The map $(A,B)\mapsto AB$ is a
  local isomorphism, and labelled big roots are local coordinates for $B$ away from the multiple roots of $h_0$.
- **The small factor.** Reducing $AB\in\hat L$ mod $z^{p-1}$ gives $A=z^{p-1}+a_0u(z)$, with $u\equiv b_4/(a_0B)\bmod z^{p-1}$ and
  $u(0)\ne0$. So $\hat L'=\{(A,B):AB\in\hat L\}$ is a smooth 4-dimensional germ with coordinates $(a_0,b')$.
- **The big factor.** At $a_0=0$, $B=h=z^{p+1}+b_1z^2+b_2z+b_3$, whose tangent image contains $\langle1,z,z^2\rangle$. The conditions
  from multiple roots of $h$ are at nonzero points, with $\delta(h)\le2$. (Proof: $(p+1)h-zh'=q$, so $\gcd(h,h')\mid q$.) They are
  independent on $\langle1,z,z^2\rangle$, so the big-root part is a smooth 4-fold $M_B$ on which $a_0$ is a submersion. Hence
  $M_B\cong\mathbb C_{a_0}\times N_3$.
- **Conclusion.** $\hat W_p\cong\{(v,n):E(v)=A(a_0,n)\}$. Here $E$ is the elementary-symmetric map, and $a_0=\pm e_{p-1}(v)$ is solved
  for. $\square$

> **Lemma C (conductor)** [proof-review; Hilbert functions [exact mod $\ell$], $p\le7$, Part 2]. Let
> $\Gamma_p=\{e_1=\dots=e_{p-2}=0\}\subset\mathbb P^{p-2}$.
> - (a) $\Gamma_p$ is the reduced set of the $N=(p-2)!$ points $[\zeta^{\sigma(1)}:\dots:\zeta^{\sigma(p-1)}]$, with
>   $\zeta=e^{2\pi i/(p-1)}$ and $\sigma$ taken modulo rotation.
> - (b) $X_{\rm tr}$ has tangent cone $\operatorname{Cone}(\Gamma_p)$ and $\operatorname{gr}_{\mathfrak m}\mathcal O_{X_{\rm tr}}=\mathbb C[v]/(e_1,\dots,e_{p-2})$. So $X_{\rm tr}$ is an
>   ordinary $N$-fold point: $N$ smooth branches with distinct tangents.
> - (c) $\delta(X_{\rm tr})=\sum_k(N-H_{\Gamma_p}(k))=N\,c_p/2$, and the conductor is $t^{c_p}$ on every branch, with
>   $$c_p=\sum_{i=1}^{p-2}(i-1)=\frac{(p-2)(p-3)}2 .$$

*Proof.*
- (a) The roots of $z^{p-1}-c$. The CI has degree $\prod_{i\le p-2}i=N$, which equals the number of points, so it is reduced.
- (b) Each $\psi_k(e_{p-1})$ has order $\ge p-1>k$, so the initial forms are $e_1,\dots,e_{p-2}$. These form a regular sequence (a
  complete intersection), so they are a standard basis.
- (c) Since $\operatorname{gr}$ is the reduced coordinate ring of $\Gamma_p$, evaluation at the tangent directions is injective in each degree.
  So $\mathfrak m^k=\mathcal O\cap t^k\bar{\mathcal O}$, and $\delta=\sum_k(N-H(k))$.
  - $X_{\rm tr}$ is a complete intersection, hence Gorenstein, so $\dim\bar{\mathcal O}/\mathfrak c=2\delta$.
  - $S_{p-1}$ permutes the branches transitively, so the conductor exponents are all equal: $c=2\delta/N$.
  - For a CI of degrees $d_i$, $H_\Gamma(k)=N$ exactly from the socle degree $\sum(d_i-1)=c_p$ on. The symmetric $h$-vector gives
    $2\delta=Nc_p$.
  - Part 2 confirms all of this for $p=4,\dots,7$ by ranks of evaluation matrices over $\mathbb F_\ell$: $c_p=1,3,6,10$ and $\delta=1,9,72,600$.
    $\square$

**Reading for the 3-fold.** Near $\Sigma_0\cap\{b_3\ne0\}$ the normalization $W_p^\nu$ is smooth. It is the disjoint union of the
$(p-2)!$ branches, each with coordinates $(\varepsilon,n)$. Moreover
$$K_{W_p^\nu}=\nu^*\mathcal O(2p^2-6p)-c_p\,\tilde\Sigma_0 .$$
The section $b_4=\pm e_{2p}(y)$ vanishes to order $p-1$ on each branch.

**Correction to CM §7.** That section estimated the conductor by "separating $(p-2)!$ lines" (forms of degree $\gtrsim p^2/e^2$) and
gave a heuristic bound $\approx1.2p^2$. The exact conductor is $\binom{p-2}2$. The binding constraint is not $\Sigma_0$ at all but
the point stratum $P_*$ (§4). The resulting bound is $\approx p^2/2$ (§6).

## 4. The strata $\Sigma_{00}$ and $P_*$

> **Prop. 4.1 ($\Sigma_{00}$)** [proof-review]. Near a point of $\Sigma_{00}$ with $b_2\ne0$, $W_p\cong X_{00}\times\mathbb C$, where
> $$X_{00}=\{v\in\mathbb C^p:\ e_k(v)=e_p(v)\lambda_k(e_1(v),e_p(v)),\ 2\le k\le p-1\}$$
> is a complete-intersection surface germ ($v$ are the $p$ small roots).
> - (a) Its tangent cone is $\operatorname{Cone}(C')$, where $C'=\{e_2=\dots=e_{p-1}=0\}\subset\mathbb P^{p-1}$ is the labelled curve of
>   $z^p+az^{p-1}+c$. $C'$ is integral, with $S_p$ trinomial monodromy. Its only singular points are the $p$ coordinate points $P_i$
>   ($p-1$ coordinates zero), and each of these is an ordinary $(p-2)!$-fold point.
> - (b) One blow-up of the origin followed by normalization is a **log resolution** of $X_{00}$. The divisors are $E_{00}$ (whose
>   normalization is $\tilde C'$) and the branches $\tilde\Sigma_0$.
> - (c) $a(E_{00})=-p(p-3)/2$. The form $f\cdot\Omega$ extends iff $\operatorname{ord}_{E_{00}}f\ge p(p-3)/2$ and
>   $\operatorname{ord}_{\tilde\Sigma_0}f\ge c_p$. $b_4$ has order $p$ along $E_{00}$.

*Proof.*
- **Setup.** As in Prop. 3.1, with $A$ near $z^p$. Reducing mod $z^{p-1}$ and reading the coefficient of $z^{p-1}$ gives
  $A=z^p+\alpha z^{p-1}+b_4W(z)$ with $W(0)\ne0$. At $b_4=0$, $A=z^{p-1}(z+\alpha)$, so $e_k(v)=0$ for $k\ge2$. This gives the form of
  the equations.
- **(a), tangent cone.** The orders are $\ge p>k$, so the initial forms $e_2,\dots,e_{p-1}$ form a regular sequence.
- **(a), smoothness of $C'$.** Apply the transversality criterion to $\langle1,z^{p-1}\rangle$. At $c\ne0$, the element
  $pF-zF'=az^{p-1}+pc$ and $F'=z^{p-2}(pz+(p-1)a)$ give $\deg g\le1$ with rank 1, so $C'$ is smooth there. At $c=0$ the Jacobian has
  rank 1, so $P_i$ is singular.
- **(a), the points $P_i$.** The local germ at $P_i$ has the same small-root structure as $X_{\rm tr}$.
- **(b).** The strict transform is cut out by the $\xi^{-k}f_k$, because the standard basis is the given equations. So $X_{00}$ is a CI
  in $\mathrm{Bl}_0\mathbb C^p$ whose exceptional divisor is the scheme $C'$. It is smooth where $C'$ is smooth.
  - In the chart $v_i=\xi$, $v_j=\xi\eta_j$ near $P_i$, the equations become
    $e_j(\eta)=-e_{j+1}(\eta)+\xi^{p-j-1}e_{p-1}(\eta)\lambda$ for $j=1,\dots,p-2$.
  - For each fixed $\xi$ the initial forms are $e_1(\eta),\dots,e_{p-2}(\eta)$. So the transform is a $\delta$-constant family over
    $\mathbb C_\xi$ of ordinary $(p-2)!$-fold points.
  - Its normalization is smooth (Teissier simultaneous normalization). $E_{00}=\{\xi=0\}$ is transverse to each branch.
- **(c).** In the chart, $dv=\xi^{p-1}d\xi\wedge d\eta$ and $f_k=\xi^k\tilde f_k$. So
  $\operatorname{ord}_{E_{00}}\Omega=(p-1)-\sum_{k=2}^{p-1}k=-p(p-3)/2$.
  - The initial form of $b_4$ is $e_p(v)$, of degree $p$, and $e_p\notin(e_2,\dots,e_{p-1})$. $\square$

Points of $\Sigma_{00}$ where $z^p+b_1z+b_2$ has a double root ($\delta\le1$ for trinomials) are a product of $X_{00}$ with a
transverse smooth double-cover germ. The conditions are the same.

> **Prop. 4.2 ($P_*$)** [proof-review]. Near $P_*$ (with $b_1=1$ by weighted scaling),
> $$W_p\cong Y_*=\{v\in\mathbb C^{p+1}:\ e_k(v)=e_{p+1}(v)\lambda_k(e_1,e_2,e_{p+1}),\ 3\le k\le p\},$$
> a 3-fold germ whose tangent cone is the cone over the surface $S''=\{e_3=\dots=e_p=0\}\subset\mathbb P^p$, the labelled roots of
> $z^{p+1}+az^p+bz^{p-1}+c$.
> - (a) $S''$ is singular exactly along the $\binom{p+1}2$ lines with $p-1$ zero coordinates (directions of $\Sigma_0$). These lines
>   meet at the $p+1$ points with $p$ zero coordinates (directions of $\Sigma_{00}$).
> - (b) Blowing up $P_*$, normalizing, and blowing up the strict transform of $\Sigma_{00}$ gives a log resolution near $P_*$. The
>   divisors are $E_*,E_{00},\tilde\Sigma_0$.
> - (c) $a(E_*)=(p+1)-1-\sum_{k=3}^pk=-(p-3)(p+2)/2$. $b_4$ has order $p+1$ along $E_*$.

*Proof sketch.*
- **(a).** The transversality criterion on $\langle1,z^{p-1},z^p\rangle$: at $c\ne0$, $(p+1)F-zF'$ and $F'/z^{p-2}$ give $\deg g\le2$ with full
  rank.
- **(b), in the charts of the blow-up.**
  - Over a point of a line, with $v_i=\xi$, $v_j=\xi\eta_j$ ($\eta_j\ne0$) and the rest small, the lowest terms are
    $\eta_je_{k-2}(\eta_s)$. So the germ is (ordinary $(p-2)!$-fold point) $\times\mathbb C^2$.
  - Over a point with $p$ zero coordinates, the equations are $e_j(\eta)=-e_{j+1}(\eta)+\xi^{p-j}e_p(\eta)\lambda$ for
    $2\le j\le p-1$. That is an $X_{00}$-type germ with parameter $\xi$, whose tangent cone is again $\operatorname{Cone}(C')$. Prop. 4.1(b)
    applies uniformly in $\xi$.
  - $E_*=\{\xi=0\}$ is transverse throughout.
- **(c).** As in Prop. 4.1(c). $\square$

The chart computations in (b) are the part of this note most in need of audit (IDEAS).

## 5. Prop. O: the remaining points are ordinary double points

> **Prop. O** [proof-review; patterns and identities [numerical] on exact eliminants for $p=4,5,6$, Part 4]. Let $y\in W_p$ with $b_4\ne0$,
> $\delta(F_y)=4$. Then $y$ is an ordinary double point of $W_p$: analytically $\{Q(v)=0\}\subset\mathbb C^4$ with $Q$ nondegenerate.
> In particular it is terminal, with discrepancy $1$, and imposes no condition on adjoint sections.

*Proof.*
- **Local model.** Let the clusters of multiple roots be $\xi$ (multiplicity $m_\xi$), so that $\sum(m_\xi-1)=4$.
  - Hensel plus symmetric functions inside each cluster give coordinates (centroid $\tau_\xi$, invariants
    $\alpha_{\xi,2},\dots,\alpha_{\xi,m_\xi}$, simple roots). In them, $\hat L$ pulls back to a smooth germ $Z$.
  - Projectively, $W_p$ is locally $\{v=(v^{(\xi)})\in\prod\mathbb C^{m_\xi-1}:\ h(\alpha(v))=0\}$, with trace-free cluster coordinates
    $v^{(\xi)}$.
  - Here $h$ defines the image hypersurface of $Z$ in the 4-dimensional $\alpha$-space. Its rank is 3, by the Euler element.
- **Quadratic part.** It is $\sum_\xi c_{\xi,2}\,e_2(v^{(\xi)})$. Each $e_2$ is nondegenerate on the trace-free $\mathbb C^{m_\xi-1}$. So
  $Q$ is nondegenerate iff every $c_{\xi,2}\ne0$.
- **The relation.** The linear relation of the conditions is a functional on $\mathbb C[z]/(g)$ that vanishes on $W_4$. Claim: it is
  $$\varphi_q(G)=\sum_\xi\operatorname{Res}_\xi\frac{Gq}{g}\,dz .$$
  - $Gq/g$ has no pole at $0$. By (a), $q=(E-2pb_4)/z^{p-1}$ with $g\mid E$. So
    $$q/g=(E/g)z^{1-p}-2pb_4z^{1-p}g^{-1}.$$
    The first term only has exponents $z^{-2},\dots,z^{-(p-1)}$. The second is $O(z^{-p-3})$.
  - So the coefficients of $z^{-p},z^{-p-1},z^{-p-2}$ vanish, and $z^{-1}$ never occurs. Hence $\operatorname{Res}_\infty(z^eGq/g)=0$ for
    $G\in W_4$.
  - $\varphi_q\ne0$, because $0<\deg q<\deg g$ when $b_4\ne0$. The cokernel is one-dimensional, so $\varphi_q$ is **the** relation.
- **Reading off the coefficients.** For each cluster, the $\alpha_{\xi,2}$-coordinate is the Taylor coefficient of order $m_\xi-2$ of
  $\delta F/(F/(z-\xi)^{m_\xi})$ at $\xi$. Reading $\varphi_q$ in these coordinates gives
  $c_{\xi,2}\propto q(\xi)\cdot(\text{unit})$.
- **Nonvanishing.** $E(\xi)=0$ at a multiple root, so $q(\xi)=-2pb_4/\xi^{p-1}\ne0$. $\square$

**Remarks.**
- ODPs are isolated, so the $\delta=4$ locus is finite for every $p$. No finiteness computation is needed.
- The exact eliminants give, up to the $\mu_{2p}$ scaling:
  - $p=4$: one point, $F=(z^2-\sqrt6z+1)(z^2+\tfrac{\sqrt6}3z+1)^3$, of pattern $(3,3)$;
  - $p=5$: patterns $(3,3)$ and $(2,2,2,2)$;
  - $p=6$: patterns $(3,3)$ and $(2,2,2,2)$;
  - $p=7$ (scratch run): the same two patterns.
- In all cases $q(\xi)\xi^{p-1}+2pb_4=0$ and the $q$-residue vanishes on $W_4$, to $10^{-45}$ or better (Part 4).

**The $\mu_p$ point** (CM §7, [proof-review] there). It is a cone over a smooth complete intersection of $p-3$ diagonal quadrics in
$\mathbb P^{p-1}$, with $a=5-p$. $b_1$ is a linear combination of the $w_i^2$, so $\operatorname{ord}_E b_1\ge2$.

## 6. Theorem K$_S$: covering gonality of Engine S

**Requirements** for $f\cdot\Omega$ ($f$ a form of degree $2p^2-6p$) to be a holomorphic 3-form on the log resolution assembled in
§§3–5. Away from these strata $W_p$ is smooth or has only ODPs.

| stratum | condition | order of the cheap section |
|---|---|---|
| $\Sigma_0$ (conductor, Lemma C) | $\operatorname{ord}\ge(p-2)(p-3)/2$ on each branch | $b_4$: $p-1$ |
| $\Sigma_{00}$ ($E_{00}$, Prop. 4.1) | $\operatorname{ord}\ge p(p-3)/2$ | $b_4$: $p$ |
| $P_*$ ($E_*$, Prop. 4.2) | $\operatorname{ord}\ge(p-3)(p+2)/2$ | $b_4$: $p+1$ |
| $\mu_p$ point | $\operatorname{ord}\ge p-5$ | $b_1$: $2$ |
| $\delta=4$ points (Prop. O) | none (terminal) | — |

So $s=b_4^{k_p}b_1^{j_p}$ works, with
$$k_p=\Big\lceil\frac{(p-3)(p+2)}{2(p+1)}\Big\rceil=\begin{cases}(p-1)/2&p\text{ odd}\\(p-2)/2&p\text{ even}\end{cases},\qquad
j_p=\max\Big(0,\Big\lceil\frac{p-5}2\Big\rceil\Big).$$
The $P_*$ row is the binding one.

> **Theorem K$_S$** [proof-review, on BDELU Thm 1.10 (open-set version as in TS Lemma 2 / CM Thm K); budget [exact], Part 5]. For
> $p\ge5$,
> $$\operatorname{cov.gon}(W_p)\ \ge\ q_p+2,\qquad q_p=2p^2-6p-2pk_p-(p-1)j_p=\begin{cases}\tfrac12(p-5)(p+1)&p\text{ odd},\\[2pt]
> \tfrac12(p-4)(p+1)&p\text{ even}.\end{cases}$$
> Hence $\operatorname{cov.gon}(W_p)>n=2p$ for all $p\ge8$, and $\operatorname{cov.gon}\gtrsim n^2/8$.

*Proof.*
- For every form $H$ of degree $q_p$, $sH\cdot\Omega$ is a holomorphic 3-form on the log resolution $\tilde W$, by the table. The
  requirements are checked divisor by divisor, and §§3–5 list every exceptional divisor of that resolution.
- On $U=W_p^{\rm sm}\setminus\{b_1b_4=0\}$, which is nonempty, $s$ is a unit. Forms of degree $q_p$ separate every subscheme of length
  $q_p+1$. So $K_{\tilde W}$ satisfies $(\mathrm{BVA})_{q_p}$ on $U$, and BDELU gives $\operatorname{cov.gon}\ge q_p+2$.
- Covering gonality is a birational invariant (Möbius model). $\square$

| $p$ | 8 | 9 | 10 | 11 | 12 | 15 | 20 | 30 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $n=2p$ | 16 | 18 | 20 | 22 | 24 | 30 | 40 | 60 |
| $K$-degree $2p^2-6p$ | 80 | 108 | 140 | 176 | 216 | 360 | 680 | 1620 |
| cov.gon $\ge$ | 20 | 22 | 35 | 38 | 54 | 82 | 170 | 405 |

**Effect on S94.4 / S118.4.** S94.4 claimed a canonical-class bound for Engine S ($p\ge6$), and S118.4 found the gap: discrepancy
$5-p$. Both understated the singularities. There is a non-normal divisor (CM Prop. N), the strata $\Sigma_{00}$ and $P_*$, and
ODPs. Theorem K$_S$ repairs the row with $q_p+2$. It is $>n$ from $p=8$; S94.4 had $p\ge6$.

## 7. Theorem Ch$_S$, and the new break point

**Construction class $\mathcal C^S_{p,d,\delta}$** (as CM §5, with $\bar M_n$ replaced by $W_p$). An integral curve $C\subset W_{p,f}$ of degree
$\le d$, defined over a field $k''\subseteq\mathbb Q^{[n]}$ ($n=2p$), with a pencil of degree $\le\delta$ over $k''$ whose arithmetic
monodromy lies in $\mathfrak S_n$.

> **Theorem Ch$_S$** [proof-review]. Let $p\ge8$ and $d\ge1$. There is a finite set $E_{p,d}$ of degree-$2p$ fields with this property:
> for every target $\alpha$ of degree $n=2p$ with group $\supseteq A_n$ and $\mathbb Q(\alpha)\notin E_{p,d}$, **of any signature,
> totally real included**, every curve of $\mathcal C^S_{p,d,q_p+1}$ lies on an $A_n$-stable surface $S\subset W_p$ that is covered by
> curves of gonality $\le q_p+1$.

*Proof.* As for CM Theorem Ch (TS Theorem Q template).
- **Theorem SR** needs only the Hilbert scheme of a projective $S_n$-variety with permuted coordinates, plus the twist rule.
- **(S1)** gives an $A_n$-stable subvariety of dimension $\ge2$ covered by curves of gonality $\le q_p+1$. It cannot be $W_p$, by
  Theorem K$_S$, so it is a surface: that is the exception.
- **(S0)** gives finitely many $A_n$-stable curves.
  - The action is faithful, since the small diagonal misses $W_p$: $(z-c)^{2p}\in\hat L$ forces $c=0$.
  - Lemma 4′ applies, since $q_p+1<1+\sqrt{1+n!/168}$. $\square$

**Non-vacuity.** For instance $\cos p\theta+\varepsilon(\dots)$ has $2p$ simple real zeros, so Engine S reaches totally real targets
in one full-degree step. Remark R of CM does not apply, and the theorem constrains Wall-Sym targets (degrees $2p\ge16$).

**Break point (ES-s)** (strictly smaller than (ES-c), PLAN-wall §0.1). Which $A_n$-stable surfaces in $W_p$ are covered by curves of
gonality $\le q_p+1$? This is the Engine S analogue of TS/Adjoint (c$''$).
- An $A_n$-stable surface is $W_p\cap\{\Phi=0\}$, with $\Phi$ either $S_n$-symmetric (a function of $b_1,\dots,b_4$, i.e. the preimage
  of a curve in $\mathbb P(p-1,p,p+1,2p)$) or chiral.
- The Adjoint note's Theorem D method (pullbacks $\pi^*\partial\bar\Phi$ in the adjoint ideal off the diagonal) is the natural tool.
  Here the base is a weighted $\mathbb P^3$, not a curve.

## 8. What is decided, and the scope

**Decided** (unconditional modulo [proof-review], weaker than the wall):
- Lemma D, Theorem 1 (singular locus), Prop. 3.1 and Lemma C (conductor $\binom{p-2}2$: **(ES-c) settled**);
- Props 4.1–4.2 (log resolution over $\Sigma_{00}$ and $P_*$), Prop. O (ODPs);
- Theorem K$_S$ (S118.4 Engine S row repaired), Theorem Ch$_S$ up to the surface exception.

**Scope.**
- Engine S $(p,1)$ only. One step, over $\mathfrak S_n$-bases, base field $\mathbb Q$.
- Hilbert-generic fibres. Curves of bounded degree ($E_{p,d}$ finite per $d$, not uniform in $d$).
- Pencil degree $\le q_p+1$. Even target degree $n=2p\ge16$.

**Not covered.**
- Towers. The $A_n$-stable surfaces (ES-s).
- Pencils of degree $>q_p+1$ on non-stable curves: the pre-registered TS failure, general $S_n$-pencils.
- Engine S $(p,q)$ with $q>1$.
- Bases with $A_n$ sections. Points reached other than through such pencils.

**Wall-map effect (PLAN-wall §3).**
- The R5 one-step exclusions now cover both totally-real-capable engines in the table, Chebyshev (odd $n\ge9$) and Engine S (even $n\ge16$),
  outside a surface exception for Engine S.
- The S94.4 canonical-class census is repaired in both rows.

## 9. Next

1. **(ES-s).** Classify $A_n$-stable surfaces in $W_p$ (symmetric: preimages of curves in $\mathbb P(p-1,p,p+1,2p)$; chiral) and
   bound their covering gonality by the Adjoint Theorem D method. Lemma D and Theorem 1 describe the discriminant geometry such a
   surface must meet.
2. Audit (IDEAS): the chart computations of Props 4.1(b) and 4.2(b), and the cluster-coordinate reading of $\varphi_q$ in Prop. O.
3. The two-step question on $\bar M_n$ (CM §9.2) stays open. It is the first tower question on which this machinery can act.
