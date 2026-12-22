# Wall — helper curves must be very nodal: a Hodge-index bound at the Governing Field break point

Claude Code, 2026-12-22 (second session of the day). Front 4 (offset line), PLAN-wall §4 target: the break point of
[Governing Field](Wall-Governing-Field.md) §4.4 (GF). It asks whether some family over a curve $\Gamma$ of genus $\le1$
(moving square generator $Y$, helper parameter $u$) makes the 2-torsion classes $c_i$ (T1), or $c_i-c_1$ (T2), vanish on the
helper curve $\Gamma'$.

Status:
- Lemma 1, Proposition 2, Theorems H and H′ and Corollaries H1–H2 are `[proof-review]`.
- The local intersection numbers of Lemma 1, the genus formula of Proposition 2, node-freeness of explicit families, and
  failure of (T2) on them are checked `[exact]` (`scripts/WALL_helper_nodes.py`, python-flint 0.9, under a second).
- §5 is a heuristic count, labelled as such.

No missing root is acquired. The real closedness of $P$, $M_8$, $M$ stays open.

## 0. Relevance gate and pre-registered failure

**Uniform statement $U$ (GF §4.4).** For some smooth projective $\Gamma$ of genus $\le1$, some moving square generator
$Y\in\overline{\mathbb Q}(\Gamma)^n$ and some $u$ as in GF Prop. F, (T1) or (T2) holds at the generic point. By GF Theorem GF,
this is the only way a density, Chebotarev or governing-field method can prove (CV$_K$), and with it the wall for $P$ by
induction (Ampleness Ladder §1.3).

**Outcomes.**
- A construction would reopen the density route.
- A proof that no family works in any degree would close it. Only sporadic preparations would then remain.
- A decided theorem confining the families to a small, explicit stratum moves the break point to that stratum.

**Mechanism tested.** GF §4.4 suggested starting with the genus of $\Gamma'$. If $\Gamma'$ could be rational, the class would
vanish for free. Two tests:
- **(a) Hodge index on the double cover.** The vanishing of $c$ means $\Gamma'$ splits in the étale double cover of the surface
  that $c$ comes from. Splitting a curve of positive self-intersection forces its two lifts to meet. Lifts meet only over
  singular points of $\Gamma'$.
- **(b) A cup-product invariant** (Weil pairing of two classes on $\tilde\Gamma'$). Pre-registered failure: it vanishes
  already on constant-generator families, so it cannot obstruct anything they deform to.

**Result.**
- (a) works. It gives a decided lower bound on the number of nodes (Theorems H, H′), with an exact genus formula alongside
  (Proposition 2).
- (b) fails as pre-registered (Remark 4.3).
- The bound does not decide $U$. It confines solutions to a stratum of **negative expected dimension in every degree** (§5,
  heuristic). That stratum is the new break point (§6).

## 1. Setup

Notation is that of [Elliptic Shifts](Wall-Elliptic-Shifts.md) (ES) §3 and GF:
- $p=n\bmod2$, $r=k-\lceil n/2\rceil$, $h=\prod_{j\le r}(Z-j)$, $H=Z^ph^2$, $D=\prod_i(Z-Y_i)$;
- $G_a=E+aR_*+a^2/4$, and $a=2(hv-R_*)$ on $C_D: v^2=Z^pD(Z)$, of genus $g=(n+p)/2-1\ge4$.

**Families.** Let $\Gamma$ be a smooth projective curve over $\overline{\mathbb Q}$ of genus $\gamma$. Take
$s\in\overline{\mathbb Q}(\Gamma)^n$ with the $Y_i=s_i^2$ distinct, and $u\in\overline{\mathbb Q}(\Gamma)$ nonconstant.
- At a place $\mu$, let $f_\mu\ge0$ be the largest pole order of the $s_i$, and $M_\mu\ge0$ the pole order of $u$.
- Put $m=\sum_\mu M_\mu=\deg(u)_\infty$, $f=\sum_\mu f_\mu$ and $m_{\rm eff}=m-f$.

The hypotheses are:
- **(P1)** $M_\mu>f_\mu$ wherever $f_\mu>0$ (GF Prop. F at the poles of $Y$).
- **(P2)** $\Gamma'$ meets no fibre component along which some $\theta_i=(Y_i-Z)/(Y_1-Z)$ has odd order. Such components lie
  over singular points of fibres: non-simple collisions $Y_i=Y_j$, or $Y_i=0$ when $p=1$. So (P2) holds when $\Gamma'$
  avoids the singular points of fibres. That is automatic under GF Prop. F's choice of $u$ (a pole at every bad place) and
  is an open condition in general. A simple collision gives a smooth surface and an irreducible nodal fibre with
  $\operatorname{div}(Y_i-Z)=2W_i$ near the node, so it is harmless.
- **(G)** $\Gamma'$ is irreducible (the helper has group $S_k$). At the zeros of $u$, (H1) holds and $E$ has distinct roots.
  These are generic conditions.

**The surface.** $S$ is a smooth projective model of the family $\{C_{D_\lambda}\}_{\lambda\in\Gamma}$, with sections
$\infty_\pm$ (the two points at $Z=\infty$; $\deg Z^pD=2k-2r$ is even). It is built as follows.
- Away from the poles of $Y$, use the naive model.
- At a pole $\mu$ (local parameter $x$, $Y_i=y_i(x)/x^{2f_\mu}$), use the **rescaled chart** $Z=W/x^{2f_\mu}$,
  $v=x^{-f_\mu(n+p)}\tilde v$. There $D=x^{-2f_\mu n}\tilde D(W)$ with $\tilde D=\prod(W-y_i)$, and $R_*$, $E$ rescale by
  $x^{-2f_\mu k}$, $x^{-4f_\mu k}$. Hence
  $$a=x^{-2f_\mu k}\,\tilde a,\qquad \tilde a=2(\tilde h\tilde v-\tilde R_*)\ \text{ regular off }\tilde\infty_-.\tag{1.1}$$
- Then resolve the finitely many surface singularities at singular points of fibres.

The **helper curve** $\Gamma'\subset S$ is the closure of $\{a=u^{2k}\}$. It is a degree-$k$ multisection, and its normalisation
$\tilde\Gamma'$ is the curve of GF Prop. F.
- By (P1), near a pole of $Y$ the curve $\Gamma'$ lies in a neighbourhood of $\tilde\infty_-$, where $t\sim u^2T$ with
  $T$ near the distinct roots of $1+4(-T)^k$. The same holds at any place where $u$ has a pole.
- For (T2) the relevant functions are $\theta_i=(Y_i-Z)/(Y_1-Z)$. On a smooth fibre they have divisor $2W_i-2W_1$.
  Near $\infty_\pm$ they tend to $1$, also in rescaled charts. So the double cover $\pi_i:S_i\to S$ defined by
  $\sqrt{\theta_i}$ is branched only along fibre components through singular points of fibres. By (P2) it is **étale in a
  neighbourhood of $\Gamma'$**. By GF Prop. F, $c_i-c_1=0$ iff $\pi_i^{-1}(\Gamma')$ splits, and (T2) holds at the generic
  point iff this happens for every $i$.
- (T1) implies (T2). All statements below are about the difference classes, so they apply to (T2) and (T1) in both parities.

## 2. The pencil and its base points

**Lemma 1 [proof-review; local numbers exact].** Let $\varphi=a-u^{2k}$, a rational function on $S$.
1. $\operatorname{div}\varphi=\Gamma'-k\,\infty_--2k\sum_\mu M_\mu F_\mu$, where $F_\mu$ is the fibre. Also $\infty_-^2=-2f$.
   Hence
   $$\Gamma'\equiv k\,\infty_-+2km\,F,\qquad \Gamma'^2=4k^2m-2k^2f=2k^2(m+m_{\rm eff}),\qquad \Gamma'\cdot\infty_+=2km .\tag{2.1}$$
2. The base points of the pencil $\{\varphi=c\}$ are the points $q_\mu=\infty_-(\mu)$ over the poles of $u$ (rescaled when
   $f_\mu>0$). At $q_\mu$, with $e_\mu=M_\mu-f_\mu\ge1$, the curve $\Gamma'$ has $k$ smooth branches
   $w=\zeta_jx^{2e_\mu}(1+\dots)$ ($\zeta_j$ the distinct $k$-th roots of a unit), pairwise meeting with multiplicity
   $2e_\mu$. So $\delta(q_\mu)=k(k-1)e_\mu$.
3. Two members meet at $q_\mu$ with multiplicity $4k^2e_\mu+2k^2f_\mu$.

*Proof.*
- **Item 1.** Over a pole of $u$ where $Y$ is regular, $a$ is regular at the general point of the fibre and $u^{2k}$ has a pole
  of order $2kM_\mu$. Over a pole of $Y$, (1.1) gives
  $\varphi=x^{-2f_\mu k}(\tilde a-x^{-2ke_\mu}U^{2k})$ with $U=x^{M_\mu}u$ a unit, so the pole along $F_\mu$ again has order
  $2kM_\mu$. Along $\infty_-$ the pole order is $k$ (that of $a$). There are no other poles, and the zero divisor is $\Gamma'$.
- For $\infty_-^2$, intersect $\operatorname{div}(1/Z)=\infty_++\infty_-+2\sum f_\mu F_\mu-\operatorname{div}_0Z$ with
  $\infty_-$. The sections $\infty_\pm$ are disjoint, and $\operatorname{div}_0Z$ (the points over $Z=0$, or $W=0$ in rescaled
  charts) misses $\infty_-$. The intersection is $0$, so $\infty_-^2=-2f$. Then (2.1) follows, using $\infty_-\cdot F=1$ and
  $F^2=0$. For $\Gamma'\cdot\infty_+$: $a$ vanishes simply along $\infty_+$ by (H1), so $\Gamma'$ meets $\infty_+$ only over
  the zeros of $u$, with total contact $2km$.
- **Items 2 and 3.** Two members meet only where $\varphi$ is indeterminate, which is where both $a$ and $u$ are infinite.
  At $q_\mu$ take a fibre coordinate $w$ with $\tilde a=w^{-k}\alpha$, $\alpha$ a unit. The member $\{\varphi=c\}$ is
  $$F_c:=x^{2ke}\alpha-w^kU^{2k}-c\,w^kx^{2ke+2fk}=0\qquad(e=e_\mu,\ f=f_\mu).$$
  Its branches are $w=\zeta x^{2e}(\alpha/U^{2k})^{1/k}(1+O(x^{2ke+2fk}))$. Then
  $I(F_c,F_{c'})=I(F_c,w^kx^{2ke+2fk})=k\cdot2ke+(2ke+2fk)\cdot k$. $\square$

*Exact check:* $\operatorname{ord}_x\operatorname{Res}_w(F_c,F_{c'})=4k^2e+2k^2f$ for $k\in\{3,5\}$, $e,f\in\{1,2\}$, and $4k^2e$ for
$f=0$, $k\in\{3,4,5\}$. The global value (2.1) is the sum of item 3 over $\mu$: $\sum(4k^2e_\mu+2k^2f_\mu)=4k^2m-2k^2f$.

## 3. The genus of the helper curve

Write $\delta_{\rm nb}$ for the total $\delta$-invariant of the singular points of $\Gamma'\subset S$ **off the base points**.

**Proposition 2 [proof-review; exact on examples].** Under (P1), (G), and with the $h$-coincidences below transverse,
$$g(\tilde\Gamma')=1+k(\gamma-1)+km\,(n+p+k-3)\;-\;\delta_{\rm nb}.\tag{3.1}$$
The first three terms, $g_c$, depend only on $\gamma$ and $m$, not on $Y$. Fix the polar divisor of $u$ and bounds on the
poles of $s$; this gives an irreducible space of data by Riemann–Roch. In that space the node-free families
($\delta_{\rm nb}=0$, (P2), (G)) form a dense Zariski-open subset.

*Proof.* Let $\Delta(\lambda)=\operatorname{disc}_Z G_{u^{2k}}$. This is the discriminant of a binary form of degree $k$, so
roots at $Z=\infty$ are counted.
- **Poles of $\Delta$.** At a pole of $u$, the rescaled roots $T=t/u^2$ are distinct (Prop. F item 3). So
  $\Delta=a^{2k-2}\prod(t_a-t_b)^2$ has a pole of order exactly $2kM_\mu(2k-2)+2M_\mu k(k-1)=6k(k-1)M_\mu$. Elsewhere $\Delta$
  is regular. At zeros of $u$ the leading coefficient $a$ vanishes, one root goes to $Z=\infty$ along one smooth branch
  through $\infty_+$, and $\Delta(\lambda)\ne0$ by (G). So $\Delta$ has $6k(k-1)m$ zeros.
- **Plane model.** The map $\Gamma'\to\Gamma\times\mathbb P^1_Z$ is birational onto its image, since
  $v=(R_*+a/2)/h$. Two points of $\Gamma'$ with the same $(\lambda,Z)$ have $v'=-v$ and $a(Z,v)=a(Z,-v)$, so $hv=0$. If
  $v=0$, $G$ has a simple root at $Z=Y_i$ (its derivative there is $-D'H\ne0$). So $h(Z)=0$, i.e. $Z=j$, and both points lie
  on $\Gamma'$ iff $R(j):=R_*(j)+a/2=0$.
  - Each zero of $R(j)$ gives a node of the plane image, with $\delta$ equal to its order. These are the "$h$-coincidences".
  - The function $R(j)$ on $\Gamma$ has polar degree $2km$: $u^{2k}$ dominates, since $R_*(j)$ has poles of order
    $\le2kf_\mu<2kM_\mu$. So the $h$-coincidences have total $\delta$ equal to $2kmr$.
- **Count.** The local formula $\operatorname{ord}_\lambda\Delta=\sum(e_P-1)+2\delta_\lambda$, for the plane image, gives
  $$R(\tilde\Gamma'/\Gamma)=6k(k-1)m-4kmr-2\delta_{\rm nb}=2km(n+p+k-3)-2\delta_{\rm nb},$$
  using $3k-3-2r=n+p+k-3$. Riemann–Hurwitz gives (3.1).
- **Density.** The square factor $\prod_j(a+2R_*(j))^2$ divides $\Delta$. Node-freeness says $\Delta/\prod_j(\cdot)^2$ is
  squarefree of the expected degree, an open condition. It is nonempty: take constant $s$ (no poles of $Y$, which is
  allowed since only upper bounds on the poles of $s$ are fixed) and generic $u$ with the given polar divisor. Then $\Gamma'=X\times_{\mathbb P^1_u}\Gamma$, with $X$ the fixed-generator helper curve of GF Lemma 1. This
  curve is smooth off base points when the critical values of $u$ avoid the branch values of $X\to\mathbb P^1_u$. $\square$

*Exact check.* Six random families over $\mathbb P^1$ were tested, with $s_i$ polynomials of degree $f$ and $u$ of degree $m>f$:
$(n,k,f,m)=(9,5,1,2)$, $(9,5,2,3)$, $(10,5,1,2)$, $(10,5,1,3)$, $(12,7,1,2)$ $(r=1)$ and $(11,6,1,2)$. In each:
- $\deg\Delta=6k(k-1)m$;
- the simple part has degree $2km(n+p+k-3)$;
- the square part is exactly $\prod_j(a+2R_*(j))^2$, of degree $2\cdot2kmr$;
- $G$ is irreducible.

So these families are node-free, with genus $g_c$; for example $g_c=116$ at $(9,5,1,2)$ and at $(10,5,1,2)$. A bug check on the
way: a run with two equal $s_i$ produced a spurious square factor. The generator now forces distinct $s_i^2$.

## 4. The Hodge-index bound

### 4.1 One class

**Theorem H [proof-review].** Assume (P1), (P2) and (G). If one difference class $c_i-c_1$ vanishes on $\tilde\Gamma'$,
i.e. $\theta_i$ is a square at the generic point of the family, then
$$\delta_{\rm nb}\ \ge\ \tfrac12k^2m .$$

*Proof.*
- **Splitting.** Let $\pi:\tilde S\to S$ be the normalisation of $S$ in $\overline{\mathbb Q}(S)(\sqrt{\theta_i})$. It is étale
  near $\Gamma'$ (§1). If $c_i-c_1=0$, the double cover of $\tilde\Gamma'$ is trivial, so $\pi^*\Gamma'=D_1+D_2$ with
  $D_1\ne D_2$ swapped by the involution and $\pi_*D_1=\Gamma'$.
- **Hodge index.** Write $D=\Gamma'$. Then $D_1^2=D_2^2$ and $(D_1+D_2)^2=2D^2$, so $D_1^2=D^2-D_1D_2$. The class
  $x=D_1-D_2$ satisfies $x\cdot\pi^*A=0$ for $A$ ample, so $x^2\le0$. This is the Hodge index theorem on a resolution of
  $\tilde S$; the singularities of $\tilde S$ lie away from $\pi^{-1}(D)$. Since $x^2=2D^2-4D_1D_2$,
  $$D_1\cdot D_2\ \ge\ \tfrac12D^2=2k^2m-k^2f.\tag{4.1}$$
- **Where the lifts meet.** $D_1\cap D_2$ lies over singular points of $D$, because the cover is étale near $D$. At a point
  $q$ with branches $b$, a labelling of the branches by sheets $\sigma_b\in\mathbb Z/2$ is induced from the global splitting.
  The contribution of $\pi^{-1}(q)$ is $\sum_{\sigma_b\ne\sigma_{b'}}I(b,b')$ over ordered pairs.
  - At a non-base point this is $\le2\sum_{b<b'}I(b,b')\le2\delta_q$.
  - At a base point $q_\mu$ (Lemma 1.2) it is $2e_\mu\cdot2|A|(k-|A|)\le k^2e_\mu$, where $A$ is the set of branches on
    one sheet.
- **Total.** $D_1D_2\le2\delta_{\rm nb}+k^2\sum e_\mu=2\delta_{\rm nb}+k^2(m-f)$. With (4.1), $2\delta_{\rm nb}\ge k^2m$.
  $\square$

### 4.2 All classes at once

The classes $e_{i1}=[W_i-W_1]$, $i=2,\dots,n$, span $J(C_\lambda)[2]$, of rank $2g$. For $p=0$ there is one relation; for
$p=1$, $W_0$ is not among them. So the multi-quadratic cover $\pi_V:S_V\to S$ given by all the $\sqrt{\theta_i}$ has group
$V\cong(\mathbb Z/2)^{2g}$. It is étale near $\Gamma'$.

**Theorem H′ [proof-review].** Assume (P1), (P2) and (G). If (T2) holds at the generic point, i.e. all $c_i-c_1$ vanish
(in particular if (T1) holds), then
$$\delta_{\rm nb}\ \ge\ k^2m+k\,m_{\rm eff}-k^2(2m-f)\,2^{-2g}\ \ge\ (1-2^{1-2g})\,k^2m .$$
Consequently, by (3.1),
$$g(\tilde\Gamma')\ \le\ 1+k(\gamma-1)+km(n+p-3)+k^2m\,2^{1-2g}.$$
For $k=n-5$ this is about half of $g_c$.

*Proof.*
- **Fourier form of Hodge index.** Now $\pi_V^*D=\sum_{\sigma\in V}D_\sigma$. Put $I(\rho)=D_0\cdot D_\rho$; then
  $D_\sigma D_\tau=I(\sigma+\tau)$. For a nontrivial character $\psi$ of $V$, $x_\psi=\sum\psi(\sigma)D_\sigma$ is orthogonal
  to $\pi_V^*A$. So $0\ge x_\psi^2=|V|\hat I(\psi)$, where $\hat I(\psi)=\sum_\rho\psi(\rho)I(\rho)$. Also
  $\hat I(1)=D_0\cdot\pi_V^*D=D^2$. Fourier inversion gives $I(0)=|V|^{-1}\sum_\psi\hat I(\psi)\le D^2/|V|$, so
  $$\sum_{\rho\ne0}D_0\cdot D_\rho\ \ge\ (1-2^{-2g})\,D^2 .\tag{4.2}$$
- **Local count.** Label the branches at $q$ by $\sigma_b\in V$. Over $q$ the left side of (4.2) collects
  $\sum_{\sigma_b\ne\sigma_{b'}}I(b,b')$ over ordered pairs. This is $\le2\delta_q$ off the base points, and
  $\le k(k-1)\cdot2e_\mu$ at $q_\mu$.
- **Total.** $2\delta_{\rm nb}+2k(k-1)(m-f)\ge(1-2^{-2g})(4k^2m-2k^2f)$. Rearranging gives the bound. The genus bound is
  (3.1) with $km(n+p+k-3)-k^2m=km(n+p-3)$. $\square$

**Code form.** Suppose the singular points off the base points are $N$ nodes. Each node $q$ carries a sheet difference
$\rho_q\in V$. The proof of Theorem H applied to each nontrivial $\psi$ says that
$\#\{q:\psi(\rho_q)\ne1\}\ge\tfrac12k^2m$ for every $\psi$. So $\psi\mapsto(\psi(\rho_q))_q$ is a binary linear code of
length $N$, dimension $2g$ and minimum distance $\ge\lceil k^2m/2\rceil$. The Griesmer bound gives
$N\ge\sum_{i<2g}\lceil k^2m/2^{i+1}\rceil$, the same order as Theorem H′.

### 4.3 Corollaries and a failed invariant

**Corollary H1 (generic failure in every degree) [proof-review].** For any pole data $(\gamma,m,f)$ satisfying (P1), even a
single difference class cannot vanish on a family with $\delta_{\rm nb}<k^2m/2$. So (T2) and (T1) fail there, and (T2) and
(T1) fail whenever $\delta_{\rm nb}<(1-2^{1-2g})k^2m$. In particular every difference class, hence (T2) and (T1), fails on
the dense open set of node-free families (Prop. 2). Two special cases:
- Constant generator ($f=0$, $\Gamma=\mathbb P^1_u$, $m=1$): this reproves GF Lemma 1 for (T1) and (T2).
- The exact families of §3 are node-free, so (T2) fails on them. Independently, for each of them the script finds two
  $\mathbb F_q$-points of $\Gamma'$ ($q\le107$) where $(Y_2-Z)(Y_1-Z)$ has opposite quadratic characters. This is a
  consistency check, not used in the proof.

**Corollary H2 (density on higher-dimensional families) [proof-review].** Let $Z\subseteq\mathcal P_K$ be irreducible of
dimension $\ge2$, with helper variety $Z'\to Z$, and suppose (T2) holds at the generic point of $Z$. Suppose also that a
general curve $\Gamma\subset Z$ satisfies (P1), (P2) and (G), with $u|_\Gamma$ nonconstant. Then $\operatorname{Sing}(Z')$ contains a
divisor of $Z'$ besides the base divisor (the $k$-fold locus over $\infty_-$ and the polar divisor of $u$). So $Z'$ is
non-normal in codimension one away from the base locus.

*Proof.* (T2) at the generic point of $Z$ restricts to a general curve $\Gamma$, by specialisation of squares. By Bertini
(characteristic 0, base-point-free systems pulled back to $Z'$), $\Gamma'$ is smooth off $\operatorname{Sing}(Z')$. If
$\operatorname{Sing}(Z')$ minus the base locus had codimension $\ge2$, its image in $Z$ would too, and a general $\Gamma$
would miss it. Then $\delta_{\rm nb}=0$, contradicting Theorem H. $\square$

**Remark 4.3 (the cup-product invariant is void; pre-registered failure confirmed).** A second natural obstruction is the
Weil pairing $w_{ij}=\langle c_i\cup c_j,[\tilde\Gamma']\rangle\in\mathbb Z/2$. If $c_i$ vanishes then $w_{ij}=0$ for all $j$.
But on a constant-generator family it already vanishes:
- $\Gamma'=X\times_{\mathbb P^1_u}\Gamma$, and $c_i$ is pulled back from $C_D$ along $\tilde\Gamma'\to X\to C_D$;
- $X\to C_D$ is cyclic of degree $2k$, which is even, so the pullback of $e_i\cup e_j$ evaluates to $2k\cdot(\ldots)=0$.

So this invariant cannot separate families, and Theorem H uses intersection numbers rather than cup products.

## 5. Expected dimension of the vanishing locus (heuristic, not a theorem)

Take $\Gamma=\mathbb P^1$. The data are:
- $s\in K(\lambda)$ with common denominator of degree $f$, which is about $(n+1)f+n$ parameters over $\overline{\mathbb Q}$;
- $u$ with polar degree $m>f$, which is about $m+1$ more;
- minus $\dim{\rm PGL}_2$.

That is $N_{\rm par}\lesssim(n+2)m+n$. Theorem H′ asks for singularities of total $\delta\ge(1-2^{1-2g})k^2m$. In the versal
deformation of a plane curve singularity, the $\delta$-constant stratum has codimension $\delta$. So if the conditions were
independent, the vanishing locus would have expected dimension
$$\lesssim\ n-\big((1-2^{1-2g})k^2-n-2\big)m\ <\ 0\qquad(k\ge\lceil n/2\rceil,\ n\ge9,\ m\ge1).$$
For a single difference class (Theorem H), $k^2/2>n+2$ already holds at the open step ($k=n-5$ with $n\ge10$, and $k=5$
with $n=9$). Genus 1 adds one modulus. The
margin grows linearly in $m$.

What this does **not** show: a dimension count bounds the dimension of a *nonempty* locus from below. It never proves
emptiness. A solution would have to be a **non-transverse** point, where $\ge k^2m$ node conditions are dependent. In this
problem such excess has come only from structure, such as the 2-descent behind ES Theorem 1.

## 6. Break point

**Decided (unconditional, weaker than the wall):**
- Theorems H and H′: vanishing of the GF classes on a family needs singularities of the helper curve off the base points of
  total $\delta$ at least $\tfrac12k^2m$ (one difference class), and at least $(1-2^{1-2g})k^2m$ ((T2), hence (T1)). This holds over every base curve, in every
  degree.
- Proposition 2: the exact helper genus $g_c-\delta_{\rm nb}$ with $g_c=1+k(\gamma-1)+km(n+p+k-3)$. Node-free families are
  dense, and (T1) and (T2) fail on them (Cor. H1).
- Corollary H2: density methods on families of dimension $\ge2$ need a helper variety that is non-normal off its base locus.

**Break point (strictly smaller than GF §4.4).** Is there a family over a curve of genus $\le1$ satisfying (P1), (P2) whose helper
curve has singularities off the base points of total $\delta\ge(1-2^{1-2g})k^2m$? The resulting node code must have minimum
distance $\ge k^2m/2$ on every character, and the classes must actually die on $\tilde\Gamma'$.
- In the original question the family was arbitrary. Now it must lie in an explicit stratum of expected dimension
  $\le n-(k^2-n-2)m<0$.
- Any solution must be a non-transverse point of that stratum.
- A rational helper curve ($g(\tilde\Gamma')=0$), GF's suggested first test, is a sub-case: it needs $\delta_{\rm nb}=g_c$,
  more than twice the bound.

**Not decided:** existence of such a family; sporadic preparations; (T3) (two helper orbits, not treated here); anything
about $M$ or $M_8$.

**Recommendation (drift stop, PLAN §0).**
- Do not search for nodal families by computer. The expected dimension is negative, so a random or coefficient search has no
  reason to succeed. A search over larger degrees is the drift that §0 forbids.
- A session continuing on this line needs a **named structural mechanism that forces $\ge k^2m$ coincident helper points**.
  Two examples: an automorphism of $S_\Gamma$ preserving $\{a=u^{2k}\}$ with many fixed or exchanged pairs; or a
  factorisation of $a-u^{2k}$ on a cover. It should test that mechanism against Theorem H′ before computing.
- Without such a mechanism, the density route to (CV$_K$) should be considered **closed in practice**: GF Theorem GF together
  with Theorem H′ and §5. The offset line then depends on sporadic preparations, and the wall map's other nodes deserve the
  next session.
- *Amendment (2026-12-22, later).* "Closed in practice" is a heuristic judgement, not a proof. The project counts a route as dead
  only when that is proven, so the density route stays **open**. [Helper Gonality](Wall-Helper-Gonality.md) Theorem A decides
  one stratum (low interpolation weight). It does this by gonality rather than nodes, and moves the break point to high-weight or
  rigidly split families.

## References

- Hodge index theorem: R. Hartshorne, *Algebraic Geometry*, V.1.9; for normal surfaces via a resolution.
- $\delta$-constant stratum of codimension $\delta$: G.-M. Greuel, C. Lossen, E. Shustin, *Introduction to Singularities and
  Deformations*, II.2.
- Discriminant–conductor formula $\operatorname{ord}\Delta=\sum(e-1)+2\delta$ for plane curve germs: J.-P. Serre, *Groupes
  algébriques et corps de classes*, IV.
- Griesmer bound: F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*, 17.§5.
- In repo: [Governing Field](Wall-Governing-Field.md) Lemma 1, Prop. F, Lemma R, §4.4; [Elliptic Shifts](Wall-Elliptic-Shifts.md)
  §§3–4; [Ampleness Ladder](Wall-Ampleness-Ladder.md) §1.3; `scripts/WALL_helper_nodes.py`.
