# Helper families in the Elliptic Shifts shape: the fixed elliptic curve

2026-12-30 · Claude Code (Opus 5.5) · Front 4 (offset line), density route, [Helper Gonality](Wall-Helper-Gonality.md)
§0 statement $U$ and [Moving Gonality](Wall-Moving-Gonality.md) §4.2 case (R1). Status: §1 [proof-review]; §2 [proof-review]
(its bookkeeping point checked in a second pass); §3 is the attempt and its break point. No computation. No missing root is
acquired, and the wall stays open.

> **Audit (2026-12-30, [Helper E0 Audit](Wall-Helper-E0-Audit.md)).** Lemma E and the OG-Σ genus bound (2) are verified
> [proof-audited]. The novelty sentence of §0 and the "Consequence" paragraph of §2 are corrected there (audit §1.3, §2.3):
> do not cite the "verbatim" Theorem A claim below. Proposition T of the audit [proof-review] shows that in the arithmetic
> non-CM case every family is a translation family. See CLAIMS.md, row Wall-Helper-E0.

**Short answer.**
1. **Lemma E.** Suppose a family over a curve $\Gamma$ keeps the two Elliptic Shifts squares honestly, with constant shifts
   $A\ne B$ and witnesses over $\overline{\mathbb Q}(\Gamma)$. Then each slot is a morphism $\Gamma\to E_0$ to one fixed genus-one
   curve. So over a **rational** base, or a genus-one base not isogenous to $E_0$, the generator cannot move at all. This holds
   **for every interpolation weight**. Helper Gonality Corollary A1 excluded rational bases only for weight $b(Y)\le b_{\max}(n)$.
   Over a genus-one base isogenous to $E_0$ the slots have the normal form $y_i+\alpha_i(\gamma)$.
2. **Theorem OG-Σ.** Offset Gonality Theorem 1 holds with the slots on **any** smooth curve $\Sigma$ and the forms replaced
   by sections of a fixed line bundle of degree $b$, with the same bound $B(\lfloor n/2b\rfloor-2)$. Only the genus bound
   (OG (1)) used the projective line, and the genus of $\Sigma$ cancels from it.
3. **Break point.** The remaining families in the shape are translation families $Y_i=g(y_i+u(\gamma))$ and their mixtures.
   For these the line bundle class moves with $u$ (by $8u$ in ${\rm Pic}^0E_0$), and squares of functions cannot fix it.
   The genus bound still transfers (§3.2). The interpolation step does not, because the conjugate points over the
   stabiliser field lie in different fibres. This is moving-configuration OG restricted to translations of one fixed
   configuration on $E_0$, which is strictly smaller than (MOG$_3$).

---

## 0. Relevance gate

**Uniform statement.** $U$ of Helper Gonality §0, restricted to (R1) in the Elliptic Shifts shape. The question is whether some
family over a curve $\Gamma$ of genus $\le1$, with a moving generator $Y\in\overline{\mathbb Q}(\Gamma)^n$ satisfying Elliptic Shifts (1)
identically, admits a helper with (T2). By Governing Field Theorem GF this is the only way a density method reaches (CV$_K$)
along this route.

**Outcomes.**
- A decided exclusion of a class of bases, for all weights, moves the break point of $U$ to the complement. That is §1.
- A proof for the complement would close the density route in this shape. §§2–3 try this and stop at translation families.

**Prior work checked.** Joint Families §5 (E2)–(E3) already uses genus-one curves in $E'^{\,n}_\lambda$ with $Q_i=y_i+a_iP$, but
only for **covering** families of the joint variety. $U$ concerns single families. Neither Helper Gonality nor Moving
Gonality uses the fact that the two constant forms cut out a constant curve. Moving Gonality §4.3 treats the three forms
symmetrically.

## 1. Lemma E [proof-review]

Work over $\overline{\mathbb Q}$. Fix constants $A,B$ with $AB(A-B)\ne0$ and let
$$
E_0:\quad r_A^2=s^2+A,\qquad r_B^2=s^2+B .
$$
Its closure in $\mathbb P^3$ is a smooth complete intersection of two quadrics, so a curve of genus one.

**Setting.** $\Gamma$ is a smooth projective curve, and $Y_1,\dots,Y_n\in\overline{\mathbb Q}(\Gamma)$ are distinct with
$$
Y_i=s_i^2,\qquad Y_i+A=r_{A,i}^2,\qquad Y_i+B=r_{B,i}^2,\qquad s_i,r_{A,i},r_{B,i}\in\overline{\mathbb Q}(\Gamma). \tag{1}
$$
This is Elliptic Shifts (1) along the family, with witnesses defined over the base (in Elliptic Shifts they are polynomials in the
generator, so this holds whenever the generator's coefficients are functions on $\Gamma$).

**Lemma E.** Each $\varphi_i=(s_i,r_{A,i},r_{B,i})$ is a morphism $\Gamma\to E_0$, and $Y_i=s(\varphi_i)^2$.
- (a) If $\Gamma$ is rational, or of genus one and not isogenous to $E_0$, every $\varphi_i$ is constant, so $Y$ is constant.
- (b) If $\Gamma$ has genus one and is isogenous to $E_0$, then after choosing origins $\varphi_i=y_i+\alpha_i$ with $y_i\in E_0$ and
  $\alpha_i\in{\rm Hom}(\Gamma,E_0)$. If ${\rm End}\,E_0=\mathbb Z$, the $\alpha_i$ are integer multiples of one isogeny.

*Proof.* A rational map from a smooth curve to a projective curve extends to a morphism. A morphism from a rational
curve to a curve of genus one is constant by Riemann–Hurwitz. A nonconstant morphism between genus-one curves is a
translate of an isogeny. $\square$

**Scope.**
- (1) must hold with honest squares, or with constant scalars. With moving scalars $c_A,c_B\in\overline{\mathbb Q}(\Gamma)^\times$ the slots are
  points of a twist of $E_0$. These correspond to equivariant maps from the $(\mathbb Z/2)^2$-cover
  $\Gamma(\sqrt{c_A},\sqrt{c_B})$, which can have any genus. Elliptic Shifts (1) is honest.
- Witnesses needing a further cover $\widetilde\Gamma\to\Gamma$ put the maps on $\widetilde\Gamma$. Lemma E then applies to $\widetilde\Gamma$.
- Nothing is claimed for families that drop one of the two constant squares.

**Consequence for $U$ in this shape.** Over a rational base, any interpolation weight: excluded outright, since "moving
generator" fails. Over genus one: only bases isogenous to $E_0$, with slots in normal form (b). Corollary A1 then still covers
low weight there. The complement is the high-weight part of (b).

## 2. Theorem OG-Σ: Offset Gonality on any slot curve [proof-review, one point flagged]

Let $\Sigma$ be a smooth projective curve of genus $h$, $\mathcal L$ a line bundle of degree $b$ on $\Sigma$, $V\subseteq H^0(\Sigma,\mathcal L)$ a
base-point-free subspace, and $y_1,\dots,y_n\in\Sigma$ distinct with $n>b$, so that evaluation $V\to\bigoplus_i\mathcal L_{y_i}$ is injective.
Fix frames of $\mathcal L$ at the slots and put
$$
X^\Sigma_V=\{[w]\in\mathbb P^{n-1}:\ w_i^2=\sigma(y_i)\ \text{for some }\sigma\in V\},
$$
with $U$ the open set where $\sigma$ has $b$ distinct zeros. It is cut out by quadrics (the annihilator of the evaluation image,
applied to $(w_i^2)$).

**Theorem OG-Σ.** With $m=\lfloor n/2b\rfloor-2\ge1$, every integral curve in $X^\Sigma_V$ meeting $U$ has gonality at least
$B(m)=m(m+1)+2$.

*Proof.* OG §§2–3 (Lemmas 2–4, the stabiliser field and the Kneser inequality) use only that $X$ is cut out by quadrics,
together with the genus bound OG (1). It remains to prove
$$
g(C)-1\ \ge\ \frac{n-4b}{2b}\,d \tag{2}
$$
for the normalisation $C$ of such a curve, with $L$ the pullback of $\mathcal O(1)$ and $d=\deg L$. (Constant zeros of $\sigma$ are removed
first exactly as in OG, lowering $b$ to $c$ and the slot count by $h'\le b-c$. The resulting inequality is the same.)

The family $\sigma$ is a section of $L^2\boxtimes\mathcal L$ on $C\times\Sigma$, with coefficients that have no common zero. Let $Z$ be its zero
divisor and $\widetilde Z$ the normalisation. Then $\widetilde Z\to C$ has degree $b$, and $\widetilde Z\to\Sigma$ has degree $2d$.
- *Slot contacts.* Over each point of $C$, $w_i$ vanishes to order $e_i$ exactly where $Z$ meets $C\times\{y_i\}$ with total
  intersection multiplicity $2e_i$. Summing over points, $\sum e_i=nd$. At a contact, $2e_i-1$ is at most the ramification of
  $\widetilde Z\to\Sigma$ over $y_i$ along the branches there, plus (number of branches $-1$). The latter is $\le$ the local
  $\delta$-invariant of $Z$.
- *Riemann–Hurwitz, twice.* $2g(\widetilde Z)-2=2d(2h-2)+R_\Sigma=b(2g(C)-2)+R_C$.
- *Discriminant.* The branch divisor of the finite flat map $Z\to C$ has degree $R_C+2\delta(Z)$. It is the pullback of
  the discriminant hypersurface of $V$, of degree $2b+2h-2$, under the coefficient map of degree $2d$. Since $C$ meets
  $U$ it is not contained in the discriminant, so $R_C+2\delta=2d(2b+2h-2)$.

Hence
$$
nd\le\sum(2e_i-1)\le R_\Sigma+2\delta=b(2g-2)+R_C+2\delta-2d(2h-2)=b(2g-2)+4bd ,
$$
which is (2). The genus $h$ of $\Sigma$ cancels. For $\Sigma=\mathbb P^1$ this recovers OG (1) with $c=b$, $h'=0$. $\square$

**Flagged point, checked (second pass, same day).** At a point $p=(c,y_i)$ let $Z$ have $r$ branches $\beta$ with ramification
indices $\rho_\beta$ over $\Sigma$. Each branch meets $C\times\{y_i\}=\mathrm{pr}_\Sigma^{-1}(y_i)$ with multiplicity $\rho_\beta$, so $2e_i=\sum_\beta\rho_\beta$ and
$2e_i-1=\sum_\beta(\rho_\beta-1)+(r-1)$. Since $\delta_p\ge r(r-1)/2\ge(r-1)/2$, this is $\le\sum_\beta(\rho_\beta-1)+2\delta_p$. Distinct slots give
distinct points of $Z$, so summing is legitimate. $Z$ is reduced: a vertical component would need all coefficients to vanish at
one point of $C$, and a multiple horizontal one contradicts $C\cap U\neq\emptyset$. The branch divisor of $Z\to C$ is the pullback of
the universal one, which on $\mathbb P(V)$ is the reduced discriminant hypersurface (a general pencil has simple branch points), of
degree $2b+2h-2$ by Riemann–Hurwitz for that pencil. Its degree on $C$ is $R_C+2\delta$ (discriminant of $\mathcal O_Z$ against its
normalisation). So (2) holds as stated. It still awaits independent audit, like the rest of OG.

**Consequence.** Helper Gonality Theorem A holds verbatim with constant slots on any fixed curve $\Sigma$ and the interpolant
$\psi=\mathcal A/\mathcal B$ a ratio of sections of a **fixed** bundle. Step 3 (the Galois step) uses only coprimality of $\mathcal A,\mathcal B$ and $t\notin$ base.

## 3. Attempt on the isogenous case and the break point

### 3.1 Translation families do not have a fixed bundle

In case (b) take all $\alpha_i=\alpha$ (a *translation family*), put $u=\alpha(\gamma)\in E_0(\overline{\mathbb Q}(\Gamma))$ and $g=s^2$. Then $g$ has polar divisor
$D=2H_\infty$, of degree $8$, and
$$
Y_i+t=F_u(y_i),\qquad F_u=g\circ\tau_u+t\in L(\tau_u^*D).
$$
The class of $\tau_u^*D$ is $[D]-8(u)$ in ${\rm Pic}^8E_0$ (theorem of the square), so it moves with $\gamma$. Multiplying by squares of
functions, or by a common scalar, preserves honesty but not the class. So OG-Σ does not apply directly. Equivalently, after
translating back, the slots $y_i+u$ move and the bundle is fixed: a moving configuration, though of a very special kind.
On $\mathbb P^1$ the analogue (Möbius motion) has weight $\le2$. On $E_0$ translations are automorphisms, but they do not preserve the class.

### 3.2 What transfers: the genus bound

Let $C\to\bigcup_u X^{E_0}_{L(\tau_u^*D)}$ be the curve from a translation family and its helper. The zero divisor $Z_c$ of $F_{u(c)}$
moves in ${\rm Sym}^8E_0$, which is a $\mathbb P^7$-bundle over ${\rm Pic}^8$. The diagonal has class $2(8)x-2\theta$ (Macdonald, $g=1$). Here
$x\cdot C=2d$, and $\theta\cdot C\ge0$ is the degree of $C\to{\rm Pic}^8$, which is $64\deg u$ up to the degree of $C\to\Gamma$. The branch
divisor therefore has degree $4bd-2\,\theta\cdot C\le4bd$. The argument of §2 then gives
$g(C)-1\ge\frac{n-4b}{2b}d+\frac{\theta\cdot C}{b}$, which is **stronger** than (2). So the curves of witnesses of translation families
have at least the OG genus. [proof-review, same flagged point as §2]

### 3.3 Break point

OG §3 passes to the stabiliser field $H$ and uses the $[E:H]$ conjugate embeddings of the generic point. These are points of
**one** quadric-cut variety $X_b$, which Lemmas 3–4 need. For a translation family the conjugates over $H$ carry the conjugates of $u$.
Unless $u\in H$ they lie in different fibres $X_{L(\tau_{u'}^*D)}$, and their span meets no single variety cut out by quadrics in
the required way. So:

**(OG-τ).** Is OG Theorem 1 true for curves in the total space $\mathcal X=\bigcup_{u\in E_0}X^{E_0}_{L(\tau_u^*D)}$ that dominate the
translation parameter? Equivalently: for fixed slots on $E_0$ and sections of a **moving** degree-$b$ class, do all such curves
meeting the open set have gonality $\ge F(n)$ with $F(n)\to\infty$?

Answering yes, together with Corollary A1 for low weight and Lemma E, would close the density route in the Elliptic Shifts
shape for translation families. Mixed families (several distinct $\alpha_i$, in the non-CM case $a_i\alpha$ with distinct $a_i$) remain:
by Joint Families (E3) their rows collide on $\Gamma$, which is the pre-registered failure point of Helper Gonality §6.

Why (OG-τ) is a strictly smaller point than (MOG$_3$): the configuration moves only inside a single orbit of a
one-dimensional group acting on a fixed curve, the class moves along a fixed curve in ${\rm Pic}$, and the genus bound already
holds. (MOG$_3$) allows arbitrary motion of three forms.

**Next step.** Try (OG-τ) relatively over the translation parameter. Run OG §3 over the field $k(u)\subset k(C)$ in place of a
pencil field. Conjugates over a field containing $k(u)$ all lie over the same $u$, so Lemmas 3–4 apply in one fibre. The cost
is that the Kneser step then bounds $[k(C):k(u)]$, not the gonality. The comparison to make is whether $[k(C):k(u)]\ge B(m)$
contradicts $\operatorname{gon}C\le k_t\gamma$ once $\deg u$ is accounted for, using the extra term $\theta\cdot C/b$ from §3.2.

## References

- [Helper Gonality](Wall-Helper-Gonality.md) §0 ($U$), §2 (Theorem A), §3 (Corollary A1), §6.
- [Offset Gonality](Wall-Offset-Gonality.md) §1 (Theorem 1, genus bound (1)), §§2–3.
- [Moving Gonality](Wall-Moving-Gonality.md) §4.2 (R1), §4.3.
- [Elliptic Shifts](Wall-Elliptic-Shifts.md) Theorem 1, (1).
- [Joint Families](Wall-Joint-Families.md) §5 (E2)–(E3).
- I. G. Macdonald, *Symmetric products of an algebraic curve*, Topology 1 (1962) (class of the diagonal).

## 4. Addendum (same day): the translation case on a fixed surface

Session 2 on (OG-τ). Result: a reduction to a statement about one fixed surface, and a check that the obvious tools do not
decide it. No exclusion and no construction.

### 4.1 Reduction [proof-review]

Let $u=\alpha(\gamma)$ as in §3.1, $C=\Gamma_t$ the helper curve, and $f_i(u,t)=t+g(y_i+u)$ on $S=E_0\times\mathbb P^1_t$. These $n$
functions are **fixed**: they do not depend on the family. The map $(u,t):C\to S$ has image a curve $C''$, and every $f_i|_{C''}$ is a
square in $k(C)$. If $\Gamma=E_0$ and $\alpha={\rm id}$, then $k(C)=k(u,t)$, so $C=C''$ birationally and every $f_i|_{C''}$ is already a
square on $C''$. In general $C\to C''$ has degree at most $\deg\alpha$, and $\operatorname{gon}C''\le\operatorname{gon}C\le2k_t$.

**(T-E$_0$).** Let $k''$ be the degree of an irreducible curve $C''\subset E_0\times\mathbb P^1$ over $E_0$, with $t$ nonconstant on $C''$.
If $f_1,\dots,f_n$ all become squares in a cover of $C''$ of degree $\le e$, is then $\operatorname{gon}C''\ge F(n)/e$ with $F(n)\to\infty$ faster
than $2k''$?

The case $e=1$ is the translation family over $\Gamma=E_0$ itself. Writing $C''$ in class $k''f_1+\delta f_2$ (with $f_1=E_0\times{\rm pt}$,
$f_2={\rm pt}\times\mathbb P^1$), each branch curve $B_i=\{t=-g(y_i+u)\}$ has class $f_1+8f_2$, so $C''\cdot B_i=8k''+\delta$. Squareness
forces even contact with every $B_i$ and with $E_0\times\{\infty\}$.

### 4.2 Tools that do not decide it

- **Tangency count.** Curves in the class form a family of dimension about $(k''+1)\delta$, and even contact imposes about
  $n(8k''+\delta)/2+\delta/2$ conditions. With $k''=n-5$ the expected dimension is positive once $\delta\gtrsim8n$. **This count is
  uninformative.** The same count for fixed slots on $\mathbb P^1_u\times\mathbb P^1_t$ is also positive for large $\delta$. There OG Theorem 1
  (Helper Gonality Cor. A3) proves that no irreducible solutions exist with $k_t\le n-2$, $n\ge28$; the count is absorbed by
  degenerate loci (unions of horizontal lines $t=t_0$). So no existence heuristic for translation families follows.
- **Castelnuovo–Severi.** $C''$ carries maps of degrees $k''$ to $E_0$ and $\delta$ to $\mathbb P^1$, so $g(C'')\le k''+(k''-1)(\delta-1)$ unless they
  factor through a common map. The genus lower bound of §3.2 grows like $n d/16$. Comparing them excludes only helpers with $\delta$
  small relative to $n$, and needs a lower bound for $d$ in terms of $k''$ and $\delta$ that I have not proved. This would be
  exception-shaving (AGENTS §5.8) and is not pursued.
- **Lazarsfeld's bound** $\operatorname{gon}\ge2^{n-2}$ for the smooth complete intersection $w_i^2-w_1^2=c_i-c_1$ (already used in Joint
  Families) bounds the **fibres** of $\mathcal D\to\Gamma$, not horizontal multisections. Theorem N shows that horizontal curves can have
  low gonality when only one constant form is kept, so a fibre bound cannot suffice on its own.
- **Elementary abelian symmetry.** For $\Gamma=E_0$, $\alpha={\rm id}$ the curve $C''$ carries no involutions from the cover ($\rho=0$, since
  all $f_i$ are already squares on $C''$), so Castelnuovo–Severi bounds for curves with large $(\mathbb Z/2)^\rho$-actions do not apply.

### 4.3 Status

(T-E$_0$) is the break point. It is a statement about curves on one fixed surface, the $(\mathbb Z/2)^n$-cover of $E_0\times\mathbb P^1$
branched along $n$ translates of one elliptic curve $B_0$ and along $E_0\times\{\infty\}$. A proof would need an OG-type
interpolation argument for this surface, whose squared coordinates span all of $k^n$ (the translates $g\circ\tau_{y_i}$ have
disjoint poles and are linearly independent), unlike $X_b$. Per the drift stop (AGENTS §5.5) this line is paused here.

## 5. Second pass on (T-E$_0$) (same day): two more angles, both recorded as negative

**5.1 Multiquadratic pigeonhole [proof-review].** Let $C\to C''$ have degree $e$ and suppose every $f_i|_{C''}$ is a square in
$k(C)$. Then $k(C)\supseteq k(C'')(\sqrt{f_1},\dots,\sqrt{f_n})$, a multiquadratic extension of degree $2^\rho$ with $\rho$ the
rank of the classes $[f_i]$ in $k(C'')^\times/k(C'')^{\times2}$. So $\rho\le\log_2e$, and the slots fall into at most $e$ square classes.
Each class is projectively honest on $C''$ with a moving scalar. For $\Gamma=E_0$, $\alpha={\rm id}$ this is empty ($e=1$). It reduces
general $\alpha$ to large projectively honest subsets only when $e\ll n$. It does not bound gonality.

**5.2 Hodge index on the conjugate lifts (falsified in its crude form).** Over $C''$ the cover $\mathcal W\to E_0\times\mathbb P^1$
has $2^n$ lifts $\widetilde C_\varepsilon$, permuted by $(\mathbb Z/2)^n$. Their character combinations $D_S=\sum\chi_S(\varepsilon)\widetilde C_\varepsilon$
satisfy $D_S\cdot\pi^*A=0$, so $D_S^2\le0$ for $S\ne\emptyset$ by the Hodge index theorem against the nef and big class $\pi^*A$.
Counting lift intersections naively (Hamming-distance-one pairs meet over $C''\cap B_i$, antipodal pairs over $t=\infty$) gives
$\lambda_{\{i\}}=2k''\delta-8k''-2\delta\le0$, i.e. $\delta\le4k''/(k''-1)$. **This is false.** For $n=1$, any curve $C$ with maps
$u:C\to E_0$ of degree 2 and $w:C\to\mathbb P^1$, with $t=w^2-g(u)$, has $\delta$ unbounded. The error is local. The branch curves
$B_i$ are tangent to $E_0\times\{\infty\}$ over the poles of $g$, so $\mathcal W$ is singular there, and every helper curve passes
through those points. The corrected inequality must still hold at $n=1$, and the binding character $S=\{i\}$ does not involve $n$.
So this method cannot give an $n$-dependent bound without new input. Recorded so that it is not retried.

**Relation to RU Families (BP).** [RU Families](Wall-RU-Families.md) (BP) asks for the covering gonality of the $r_0=3$ varieties, i.e. for
covering families of horizontal curves. (T-E$_0$) asks about a single curve, so (BP) does not imply it, and Theorem H there does not apply.

**Status.** (T-E$_0$) stays the break point. The line is paused.
