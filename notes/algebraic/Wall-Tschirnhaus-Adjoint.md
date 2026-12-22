# Wall-Tschirnhaus-Adjoint: singular invariant surfaces in the Tschirnhaus 3-fold

2026-12-22 · Claude Code · R5 line, [Tschirnhaus Stable](Wall-Tschirnhaus-Stable.md) (TS) §7 Next 1, break point (c$'$) ·
full $P$-toolkit, engine $x^D=$ cubic. Results are `[proof-review]` unless tagged otherwise.
Script: `scripts/WALL_tschirnhaus_adjoint.py` (output `scripts/WALL_tschirnhaus_adjoint_out.txt`), `[exact]`.

**Result in one paragraph.** TS Theorem C excludes one-step constructions through $x^D=$ cubic for $D\ge10$. The only
exceptions are $A_D$-stable surfaces $S^*\subset V=V_{D-4}$ that are **not** normal with canonical singularities and are
covered by curves of gonality $<D$: break point (c$'$). This note shows that the singularities of $S^*$ at points with
pairwise distinct coordinates **never matter**. They may be non-normal or non-rational of any kind. Let $S^*$ be
$S_D$-stable, i.e. cut out by a symmetric invariant $\bar\Phi(e_{D-3},\dots,e_D)$, and suppose a local condition $(\star)$
holds at its points with a repeated coordinate. Then
$$\operatorname{cov.gon}(S^*)\ \ge\ c_3+D-1\qquad(c_3=(D-4)(D-3)/2-D),$$
which is $\ge D+1$ for $D\ge8$ and $>c_3+1$ always. The tools are:
- a short valuative proof that the Jacobian ideal lies in the adjoint ideal (Lemma A);
- the quotient map $V\to V/S_D=\mathbb P(D-3,D-2,D-1,D)$, whose coordinates have derivatives of **negative** weight;
- BDELU's $(\mathrm{BVA})$ criterion, as in TS.

The $A_D$-stable surfaces that are not $S_D$-stable ("chiral") map onto surfaces that are totally tangent to the
discriminant. So (c$'$) shrinks to a strictly smaller break point (c$''$): **invariant surfaces with special contact with
the discriminant hypersurface**. A first attempt with tangent vector fields of $V$ fails for a quantitative reason
(Remark 4.1, `[exact]` data). That explains why the quotient coordinates are the right tool.

---

## 0. Relevance gate (AGENTS §5)

- **(i) Uniform statement.** TS (c$'$): for all $D\ge10$, can an $A_D$-stable surface $S^*\subset V_{D-4}$ that is not
  normal-canonical be covered by curves of gonality $\le D-1$ (resp. $\le c_3+1$)? This is the one exception in TS
  Theorem C, a one-step exclusion theorem for the $P$-engine $x^D=$ cubic.
- **(ii) Outcomes.**
  - A covering-gonality bound $>D-1$ that is insensitive to the singularities would delete the exception, or shrink it to
    the singularities the bound cannot see.
  - A failure would name the singularity type a $P$-construction must use.
- **Mechanism, named in advance:** TS §5 proposed an adjoint-ideal version of $(\mathrm{BVA})$. Sections of $K$ of the
  resolution come from $\omega_V(S^*)\otimes\operatorname{adj}(S^*)$. A low-degree element of $\operatorname{adj}(S^*)$
  gives a bound.
- **Pre-registered failure point:** the degree of the available elements of $\operatorname{adj}(S^*)$ for a surface with
  unknown singularities.
  - It **did fail** for the first candidate, derivatives along tangent fields of $V$ (§4: degree $\approx D^2$).
  - It **did not fail** for derivatives in the quotient coordinates. Their only defect sits on the ramification divisor
    $\{\Delta=0\}$ (§2–3).

## 1. Setting

Notation is as in TS §1.
- $V=V_{D-4}=\{e_1=\dots=e_{D-4}=0\}\subset\mathbb P^{D-1}$ is a smooth complete intersection (TS Lemma 1) with
  $K_V=\mathcal O(c_3)$.
- $\hat V\subset\mathbb A^D$ is its affine cone.
- $\Lambda=\{e_1=\dots=e_{D-4}=0\}\cong\mathbb A^4$ has coordinates $e_{D-3},\dots,e_D$ of weights $D-3,\dots,D$.
- $\hat\pi:\hat V\to\Lambda$ is the restriction of the quotient map $\mathbb A^D\to\mathbb A^D/S_D$. It is finite and flat, and
  $\hat V/S_D=\Lambda$: invariants are exact in characteristic 0, and $\hat V$ is Cohen–Macaulay over a regular base.
- Projectively, $\pi:V\to\mathbf P:=\mathbb P(D-3,D-2,D-1,D)$.
- ${\rm Disc}\subset\Lambda$ is the discriminant of $X^D+q(X)$, and $\Delta$ is the Vandermonde. Then
  $\hat\pi^{-1}({\rm Disc})=\{\Delta=0\}$ is the set of points with a repeated coordinate.
- **Exact bookkeeping** (script Part 1). $K_{\mathbf P}=\mathcal O(-(4D-6))$, and the ramification divisor of $\pi$ has
  degree $c_3+(4D-6)=D(D-1)/2=\deg\Delta$, as it must.

**Classification of the surfaces in (c$'$).** Let $S^*$ be an irreducible $A_D$-stable surface. By TS Lemma 2,
$S^*=\operatorname{div}(\Phi|_V)$ with $\Phi\in\mathbb Q[e_{D-3},\dots,e_D]\oplus\Delta\,\mathbb Q[e_{D-3},\dots,e_D]$.
Let $\sigma$ be a transposition.
- *$S_D$-stable.* Then $\sigma^*\Phi=\pm\Phi$. The sign $-$ makes $\Phi=\Delta\Psi$, so $S^*\supseteq\operatorname{div}(\Delta|_V)$, which is
  reducible. That contradicts irreducibility. Hence **$\Phi=\bar\Phi(e_{D-3},\dots,e_D)$ is symmetric**, and $S^*=\pi^{-1}(\bar\Sigma)$
  with $\bar\Sigma=\{\bar\Phi=0\}$.
- *Chiral (not $S_D$-stable).* Write $\Phi=\Psi_0+\Delta\Psi_1$ with $\Psi_0\Psi_1\ne0$. Then $\pi^{-1}(\pi(S^*))=S^*\cup\sigma S^*$,
  and $\pi(S^*)=\{\Psi_0^2-{\rm disc}\cdot\Psi_1^2=0\}$. On this surface ${\rm disc}=(\Psi_0/\Psi_1)^2$ is a square. So
  **${\rm Disc}|_{\pi(S^*)}$ is divisible by 2**: $\pi(S^*)$ is totally tangent to the discriminant. Moreover
  $\deg\Phi\ge\deg\Delta=D(D-1)/2$.

## 2. The adjoint ideal contains the Jacobian ideal (Lemma A)

For a reduced divisor $S$ in a smooth variety $X$ and a log resolution $\mu:X'\to X$ with strict transform $S'$, the adjoint
ideal is $\operatorname{adj}(S)=\mu_*\mathcal O_{X'}(K_{X'/X}-\mu^*S+S')$. Its adjunction sequence
$0\to\omega_X\to\omega_X(S)\otimes\operatorname{adj}(S)\to\mu_*\omega_{S'}\to0$ (Lazarsfeld, *Positivity II*, §9.3.E; cited)
gives
$$H^0\big(X,\omega_X(S)\otimes\operatorname{adj}(S)\big)\longrightarrow H^0(S',\omega_{S'}).\tag{2.1}$$
Membership $g\in\operatorname{adj}(S)$ is the valuative condition $\operatorname{ord}_E(g)\ge\operatorname{ord}_E(f)-k_E$ for every
$\mu$-exceptional prime $E$, where $f$ is a local equation of $S$ and $k_E=\operatorname{ord}_E K_{X'/X}$. Divisors that are not
exceptional impose nothing.

> **Lemma A** `[proof-review]`; elementary. Let $f$ define a reduced divisor in a smooth $n$-fold $X$. Then $f$ and its
> partial derivatives lie in $\operatorname{adj}(\{f=0\})$. So does $\theta(f)$ for every regular vector field $\theta$ on $X$.

*Proof.*
- Take local coordinates $x$ on $X$, and at a general point of an exceptional $E$ coordinates $(z,w)$ on $X'$ with $E=\{z=0\}$.
  Write $J=\partial x/\partial(z,w)$. Then $\det J=z^{k_E}\cdot$unit.
- $\partial/\partial x_i=\sum_l(J^{-1})_{li}\,\partial/\partial y_l$, with $y=(z,w)$. The coefficient of $\partial_z$ is $\pm$ an
  $(n-1)$-minor of $(\partial x_m/\partial w)$, divided by $\det J$.
- $\mu(E)$ has dimension $\le n-2$, so these minors vanish on $E$ and are divisible by $z$. Hence
  $$\mu^*\partial_{x_i}\in z^{-k_E}\big\langle z\partial_z,\ \partial_{w_1},\dots,\partial_{w_{n-1}}\big\rangle .$$
- With $f=z^a\cdot$unit ($a=\operatorname{ord}_Ef$), each such field maps $f$ into $z^{a-k_E}\mathcal O$. So
  $\operatorname{ord}_E(\partial_if)\ge a-k_E$, which is the adjoint condition. $\square$

`[exact]`, script Part 3: the shape of the lift is checked on blow-up charts (a point in $\mathbb C^2$ and $\mathbb C^3$, a line in
$\mathbb C^3$, and two successive point blow-ups).

This sharpens the classical Lipman–Sathaye containment $\mathrm{Jac}\subseteq$ conductor. Adjoint ideals are compatible with
étale and smooth base change, because log resolutions pull back.

## 3. Theorem D

For $j\in\{D-3,\dots,D\}$ put
$$G_j:=\hat\pi^*\Big(\frac{\partial\bar\Phi}{\partial e_j}\Big),$$
a section of $\mathcal O_V(e-j)$ where $e=\deg\bar\Phi$. Call $j$ *admissible* if $\partial_j\bar\Phi\ne0$.
- At least one $j$ is admissible.
- For admissible $j$, $G_j|_{S^*}\not\equiv0$: its degree is less than $e$, so it is not a multiple of $\bar\Phi$, and
  membership in $(\bar\Phi)$ descends along the faithfully flat $\hat\pi$.

> **Theorem D** `[proof-review]`. Let $D\ge8$ and let $S^*=V\cap\{\bar\Phi=0\}$ be reduced and irreducible, with
> $\bar\Phi\in\mathbb C[e_{D-3},\dots,e_D]$ weighted homogeneous. Let $j$ be admissible. Assume:
>
> $(\star_j)$ $G_j\in\operatorname{adj}(S^*)_x$ at every point $x\in S^*$ with a repeated coordinate.
>
> Then $\operatorname{cov.gon}(S^*)\ge c_3+j+2\ge c_3+D-1$. No hypothesis is made at points with pairwise distinct
> coordinates.

*Proof.*
- **Off the diagonal.** Let $x\in S^*$ have distinct coordinates.
  - $S_D$ acts freely on such points of $\mathbb A^D$, so $\hat\pi$ is étale at every point of the cone over $x$.
  - $\hat\Sigma=\{\bar\Phi=0\}\subset\Lambda\cong\mathbb A^4$ is a reduced hypersurface in affine space. By Lemma A,
    $\partial_j\bar\Phi\in\operatorname{adj}(\hat\Sigma)$.
  - Étale pullback gives $G_j\in\operatorname{adj}(\hat S^*)$ at the cone over $x$. Away from the vertex, $\hat S^*\to S^*$ is a
    $\mathbb C^*$-bundle, a smooth morphism, so $G_j\in\operatorname{adj}(S^*)_x$.
  - No weighted-projective (orbifold) issue arises: stabilisers of $\mathbb C^*$ do not occur on the cone.
- **On the diagonal** use $(\star_j)$. So $G_j$ is a global section of $\operatorname{adj}(S^*)\otimes\mathcal O_V(e-j)$.
- **Sections of $K$.**
  - $\omega_V(S^*)=\mathcal O_V(c_3+e)$.
  - For every $H\in H^0(\mathbb P^{D-1},\mathcal O(c_3+j))$, the product $G_jH$ lies in $H^0(\omega_V(S^*)\otimes\operatorname{adj})$.
  - By (2.1) it restricts to a section of $K_{S'}$, for $S'$ the strict transform in a log resolution of $(V,S^*)$.
- **(BVA).**
  - Let $U\subset S'$ be the open set where $\mu$ is an isomorphism onto the smooth locus of $S^*$ and $G_j\ne0$. It is
    nonempty because $G_j|_{S^*}\not\equiv0$.
  - Forms of degree $p=c_3+j$ separate every subscheme of $\mathbb P^{D-1}$ of length $\le p+1$. Multiplying by the unit $G_j$ near
    the subscheme keeps this.
  - So $K_{S'}$ satisfies $(\mathrm{BVA})_p$ for subschemes supported in $U$. BDELU Thm 1.10, with the open-set version used in
    TS Lemma 2 (their Cor. 1.11 argument), gives $\operatorname{cov.gon}(S')\ge p+2$.
  - Covering gonality is a birational invariant. $\square$

**Checks.**
- *Consistency with known cases.* For the smooth surface $S^*=V_{D-3}=\{e_{D-3}=0\}$: $G_{D-3}=1$, and Theorem D gives
  $c_3+D-1$. This equals TS Cor. 1.1's $c_2+2$ identically in $D$, since $c_2+2-(c_3+D-1)=(D-3)-D+3=0$.
- In general $j\le e$, so Theorem D never exceeds TS Lemma 2's $c_3+e+2$. The point is that it needs no hypothesis off the
  diagonal.

### 3.1 When does $(\star)$ hold? (Proposition T)

> **Proposition T** `[proof-review]`. Let $x\in S^*$ have a repeated coordinate. Then $G_j\in\operatorname{adj}(S^*)_x$ for every $j$ in
> each of the following cases.
> - (T1) $S^*$ is smooth at $x$, or has a rational singularity there ($\operatorname{adj}(S^*)_x=\mathcal O$).
> - (T2) $x$ has exactly one coincidence $x_a=x_b$, and at $p=\hat\pi(x)$ the hypersurface $\hat\Sigma$ is analytically trivial
>   along the normal of ${\rm Disc}$. That is, in local coordinates $(u,y)$ of $\Lambda$ with ${\rm Disc}=\{u=0\}$,
>   $\partial_u\bar\Phi\in(\bar\Phi,\partial_{y_1}\bar\Phi,\partial_{y_2}\bar\Phi,\partial_{y_3}\bar\Phi)$. Example: $\bar\Phi=\varphi(y)\cdot$unit, so that $\hat\Sigma$ is locally a product with the $u$-line.
>
> In case (T2) with $\hat\Sigma$ smooth at $p$, $S^*$ is locally $\{s^2=g\}$ times a line. So $(\star)$ fails only if the contact curve
> $\{g=0\}$ has a non-simple singularity. For example, it fails if $\hat\Sigma$ is tangent to ${\rm Disc}$ along a curve, which makes $S^*$
> non-normal along a diagonal curve.

*Proof.*
- (T1) is clear.
- *Local model at one coincidence.* At a point with exactly one coincidence, $\mathbb A^D\to\mathbb A^D/S_D$ factors étale-locally
  through the reflection quotient by $\langle(ab)\rangle$, $(s,v)\mapsto(s^2,v)$ with $s=x_a-x_b$.
  - $\hat V$ is smooth at $x$ (TS Lemma 1). So the $D-4$ equations of $\Lambda$ have independent differentials in the $v$-directions.
  - Hence $\Lambda$ is transversal to ${\rm Disc}=\{u=0\}$, and locally $\hat\pi(s,y)=(s^2,y)$, $y\in\mathbb C^3$.
- *Reduction to $\partial_u\bar\Phi$.* Then $\hat S^*=\{\bar\Phi(s^2,y)=0\}$, and $\mathrm{Jac}(\hat S^*)\ni2s\,\partial_u\bar\Phi,\ \partial_{y_k}\bar\Phi$.
  - Writing $\partial_{e_j}=\alpha_j\partial_u+\sum_k\beta_{jk}\partial_{y_k}$ gives $G_j\equiv\alpha_j\,\partial_u\bar\Phi\pmod{\mathrm{Jac}}$.
  - Under (T2), $\partial_u\bar\Phi$ lies in the pulled-back $(\bar\Phi,\partial_y\bar\Phi)\subseteq\mathrm{Jac}(\hat S^*)\subseteq\operatorname{adj}$ (Lemma A).
- *The smooth tangent case.* If $\hat\Sigma$ is smooth and tangent to ${\rm Disc}$ at $p$, then $\partial_u\bar\Phi(p)\ne0$, and
  $\hat\Sigma=\{u=g(y)\}$ with $g(p)=0$, $dg(p)=0$. So $\hat S^*=\{s^2=g(y)\}$.
  - Up to the trivial cone direction, this is the double cover of a smooth surface branched along $\{g=0\}$.
  - It has rational singularities iff the branch curve has simple (ADE) singularities (standard).
  - Otherwise $G_j\equiv\alpha_j\cdot$unit modulo $\operatorname{adj}\subsetneq\mathcal O$. $\square$

Points with $\ge2$ coincidences (codimension 2 and 3 in $V$; by TS Lemma 1 at most 3 coincidences occur) meet $S^*$ in finitely
many points, unless $S^*$ contains such a stratum curve. They are not analysed here.

**Remark 3.2 (finite bad sets cost degree).** Suppose $(\star_j)$ fails only on a finite set $B\subset S^*$. Then
$\mathfrak m_b^{\mu_b}G_j\subseteq\operatorname{adj}_b$ for some $\mu_b$. Restricting $H$ to forms vanishing to order $\mu_b$ at $b$ gives
$\operatorname{cov.gon}\ge c_3+j+2-\sum_b\mu_b$. This uses products of linear forms through the points of $B$ that avoid the given
subscheme. No a-priori bound on $\sum\mu_b$ is known, so this is not used.

### 3.2 Example (illustration, not used)

Take general weighted forms $P$ and $Q$ of weights $3w$ and $2w$ and set $\bar\Phi=P^2-Q^3$. Then $\bar\Sigma$ is cuspidal, so
non-normal, along the curve $\{P=Q=0\}$, and $S^*$ is non-normal along its preimage. TS Lemma 2 does not apply.
- For general $P,Q$, that curve meets ${\rm Disc}$ only at smooth points of ${\rm Disc}$, and there $du,dP,dQ$ are independent.
- So (T2) holds at those points. $\bar\Sigma$ is otherwise smooth and meets ${\rm Disc}$ with at most ordinary tangencies (A$_1$ on $S^*$, case T1).
- Theorem D then gives $\operatorname{cov.gon}\ge c_3+D-1$.

The genericity statements here are not proved; the example only shows the scope.

## 4. Consequence for TS Theorem C, and the new break point

> **Corollary D1** `[proof-review]`. In TS Theorem C ($D\ge10$; also in its $\delta=c_3+1$ version), the surfaces $S^*$ in the
> exceptional clause can be restricted to the class (c$''$) below. Every irreducible $S_D$-stable surface satisfying $(\star_j)$ for
> one admissible $j$ is excluded, whatever its singularities at points with distinct coordinates.

*Proof.* $c_3+D-1>\max(D-1,\,c_3+1)$ for $D\ge8$ (script Part 1). Apply Theorem D in place of TS Lemma 2. $\square$

**New break point (c$''$), strictly smaller than (c$'$).** For $D\ge10$: an irreducible $A_D$-stable surface $S^*\subset V_{D-4}$, covered
by curves of gonality $\le D-1$ (resp. $\le c_3+1$), whose image $\pi(S^*)\subset\mathbb P(D-3,\dots,D)$ has **special contact with the
discriminant**. Either:
- (i) $S^*$ is chiral, so $\pi(S^*)$ is totally tangent to ${\rm Disc}$ and $\deg\Phi\ge D(D-1)/2$. Theorem D's argument fails
  here. Apply it to $S^*\cup\sigma S^*=\{\bar\Phi'=\Psi_0^2-{\rm disc}\,\Psi_1^2=0\}$. Along $S^*\cap\{x_a=x_b\}$ the two sheets cross in the double
  curve $\{s=\Psi_0=0\}$, and $G'_j\equiv-\alpha_j\Psi_1^2\cdot$unit modulo $(s,\Psi_0)$, which is the conductor. So $G'_j$ is not in
  the conductor; or
- (ii) $S^*$ is $S_D$-stable and, for every admissible $j$, $(\star_j)$ fails at some point with a repeated coordinate. By
  Prop. T, such a point lies on a stratum with $\ge2$ coincidences, or it is a non-rational singular point of $S^*$ over a point of
  ${\rm Disc}^{\rm reg}$ where $\hat\Sigma$ is not analytically trivial along the discriminant normal. Examples are a
  non-simple tangency, or tangency along a curve.

(c$'$) allowed any non-normal or non-canonical singularity anywhere. (c$''$) requires the bad singularities to sit on the
ramification divisor in a non-transversal way, or the surface to be chiral. In both cases the defect is a property of the
contact between a surface in a weighted $\mathbb P^3$ and one fixed hypersurface ${\rm Disc}$.

**Remark 4.1 (why not tangent fields of $V$)** `[exact]` data, heuristic conclusion. Lemma A with a vector field $\xi$ tangent to
$V$ of degree $a$ gives $\xi(\Phi)\in\operatorname{adj}$ everywhere, hence $\operatorname{cov.gon}\ge c_3-a+2$ for **every** surface not in
the base locus of such fields. This would need $a\le c_3+2-D$.
- **Invariant fields.** The $S_D$-invariant tangent fields are $\sum_ih(x_i)\partial_i$ with $h\in A=R[X]/(F)$ and
  $hF'\in R\langle1,X,X^2,X^3\rangle$. These are the parameter deformations $x_i\mapsto-r(x_i)/F'(x_i)$, $\deg r\le3$, that are
  polynomial. Script Part 2: besides Euler multiples, the first one has weight exactly $(D-3)(D-4)$ for $D=8,9$ (and $D=10$ with
  `--big`), i.e. $a=(D-3)(D-4)-1>c_3$.
- **All fields.** The lower bound $h^0(T_V(a))\ge D\,h_V(a+1)-h_V(a)-\sum_{k=1}^{D-4}h_V(a+k)$ becomes positive only at
  some $a_0>c_3$ for every $D$ computed ($8\le D\le20$, $30$, $50$, $100$; script Part 4). $a_0/D^2$ rises from $0.46$ at
  $D=20$ to $0.69$ at $D=100$, while $c_3\approx D^2/2$. It is a lower bound only, so the "all fields" conclusion is heuristic.
- **Lipman–Sathaye along the tower** (sketch: Jacobian ideals multiply in the finite flat tower $\hat S^*\to\hat\Sigma\to\mathbb A^3$).
  $\Lambda$-derivatives times the Jacobian of $\hat\pi$ (i.e. $\Delta\cdot G_j$) lie in the conductor everywhere. The net degree is $c_3-D(D-1)/2+j=j-(4D-6)<0$.
- So the defect of $G_j$ is exactly the ramification of $\pi$, and Theorem D isolates it.

## 5. What this does and does not do

**Not a reformulation (PLAN §0.1).**
- Lemma A and Theorem D are decided statements.
- Corollary D1 removes, from the exception of TS Theorem C, every $S_D$-stable surface whose bad singularities avoid the diagonal
  or meet it in product fashion. Example: non-normal surfaces cut by $P^2-Q^3$ for general $P,Q$.
- (c$''$) is strictly smaller than (c$'$), and it is stated as a contact condition with one fixed hypersurface.

**Scope.** As TS Theorem C:
- one step, Hilbert-generic fibres, curves of bounded degree;
- the exceptional set of targets is finite for each degree bound;
- the engine is $x^D=$ cubic, $D\ge10$.

Theorem D itself holds for $D\ge8$. It does not touch:
- pencils of degree $>c_3+1$ on non-stable curves;
- (GP$_0''$);
- sporadic points.

It decides nothing about the wall for $M$, $M_8$ or $P$.

**Cited, not re-proved.**
- BDELU, Compositio 153 (2017), arXiv:1511.01359: Def. 1.1, Thm 1.10, and the open-set use in Cor. 1.11. These are as already
  cited in TS.
- The adjoint ideal and its adjunction sequence: Lazarsfeld, *Positivity II*, §9.3.E. Statement from memory; the numbering is to
  be checked.
- Double covers of smooth surfaces branched along a curve have rational singularities iff the curve has simple singularities.
  Standard; Barth–Hulek–Peters–Van de Ven III.7.
- Compatibility of adjoint ideals with étale and smooth base change.

## 6. Next

1. **(c$''$)(i), chiral surfaces.** $\pi(S^*)$ is totally tangent to ${\rm Disc}$, and $e\ge D(D-1)/2$. Try TS Lemma 2's bound
   $c_3+e+2$ with an adjoint loss controlled by the double curve $S^*\cap\sigma S^*\subset\{\Delta=0\}$. Pre-registered failure: the
   conductor of $S^*\cup\sigma S^*$ along the diagonal (it does not contain $G_j'$; see (c$''$)(i) in §4).
2. **(c$''$)(ii).** Bound the number and type of non-simple contact points of a weighted surface with ${\rm Disc}$, and use Remark 3.2.
   Alternatively show that surfaces tangent to ${\rm Disc}$ along a curve are not covered by curves of gonality $<D$.
3. **Transfer.** The same quotient-coordinate argument applies to any $S_n$-stable variety whose quotient has global coordinates
   of negative weight. A candidate is the offset line's form varieties (TS §7 item 3).
