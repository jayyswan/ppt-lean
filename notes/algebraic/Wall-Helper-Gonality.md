# Wall — gonality excludes low-weight families at the Governing Field break point

Claude Code, 2026-12-22 (third session of the day). Front 4 (offset line), PLAN-wall §4 target: the break point of
[Governing Field](Wall-Governing-Field.md) §4.4 (GF), as confined by [Helper Nodes](Wall-Helper-Nodes.md) (HN).

Status:
- Theorem A, Corollaries A1–A3 and Remarks 3.1–3.3 are `[proof-review]`. They rest on
  [Offset Gonality](Wall-Offset-Gonality.md) Theorem 1 and §4 (OG), themselves `[proof-review]` (CLAIMS "Offset Gonality 1–4").
- The thresholds of §4 and the simple-root count of Remark 3.2 are checked `[exact]`
  (`scripts/WALL_helper_gonality.py`, SymPy 1.14, about 2 s).

No missing root is acquired. The real closedness of $P$, $M_8$, $M$ stays open. **The density route is not proven dead**
(§6): this note removes one explicit stratum of families, not all of them.

## 0. Relevance gate and pre-registered failure

**Uniform statement $U$ (GF §4.4).** For some smooth projective curve $\Gamma$ of genus $\le1$, some moving generator
$Y\in\overline{\mathbb Q}(\Gamma)^n$ and some helper orbit $t$, (T1) or (T2) holds at the generic point. By GF Theorem GF,
this is the only way a density, Chebotarev or governing-field method can prove (CV$_K$), and with it the wall for $P$ by
induction (Ampleness Ladder §1.3). HN Theorems H/H′ already require many helper nodes; HN §5 counts their stratum as having
negative expected dimension, but that count is heuristic. So $U$ is **undecided**.

**Outcomes.**
- A family satisfying $U$ would reopen the density route.
- A proof that no family works would close it.
- A decided theorem removing an explicit class of families moves the break point to the complement.

**Mechanism tested.** A family that passes (T2) gives a curve of **projective square witnesses**. The curve is the helper
curve $\Gamma_t$ itself, and the witnesses are the values $Y_i+t$ up to one common scalar. If the generator moves by a
low-degree rational function of fixed slots, these witnesses are values of a binary form of low degree $b$ at the slots, so
$\Gamma_t$ maps to the variety $X_b$ of OG. OG Theorem 1 bounds the gonality of every curve in $X_b$ from below by $B(m)$,
$m=\lfloor n/(2b)\rfloor-2$. Gonality cannot rise along dominant maps (OG §4). Since $\operatorname{gon}\Gamma_t\le k_t\cdot\operatorname{gon}\Gamma$,
the family dies once $B(m)>k_t\operatorname{gon}\Gamma$.

**Pre-registered failure.** The mechanism fails if the map $\Gamma_t\to X_b$ can be constant while the helper orbit has
degree $k_t\ge2$. A family could then pass (T2) through a fixed binary form, with every helper root mapping into a fixed
finite set of slots, and the bound would say nothing. The test is Step 3 below. **It did not fail:** a constant map forces
$k_t=1$.

**Result.** Theorem A decides $U$ negatively on an explicit class, the families of **interpolation weight**
$b(Y)<b_{\min}(n,k,\gamma)$, for every helper orbit of degree $\ge2$ (not only the Elliptic Shifts pencil). Here
$b_{\min}\approx\tfrac12\sqrt{n/\gamma}$; the exact integers are in §4. The class contains every fixed, Möbius-moving,
translated and polynomially moving generator of bounded degree. The break point shrinks to families of weight $\ge b_{\min}$,
together with geometrically split helpers with a rigid fibre (§5).

## 1. Interpolation weight

Work over $\overline{\mathbb Q}$. Let $\Gamma$ be a smooth projective integral curve with gonality $\gamma=\operatorname{gon}\Gamma$:
$\gamma=1$ for $\mathbb P^1$ and $\gamma=2$ in genus one. Let $Y=(Y_1,\dots,Y_n)\in\overline{\mathbb Q}(\Gamma)^n$ have
distinct coordinates.

**Definition.** An *interpolation* of $Y$ is a pair $(\alpha,\psi)$ with
- distinct **constant** slots $\alpha_1,\dots,\alpha_n\in\mathbb P^1(\overline{\mathbb Q})$, and
- a rational function $\psi=A/B$, where $A,B$ are coprime binary forms of degree $a\ge1$ over $\overline{\mathbb Q}(\Gamma)$,
  with $Y_i=\psi(\alpha_i)$ for all $i$.

Write $B=B_1B_2^2$ with $B_1$ squarefree, defined over $\overline{\mathbb Q}(\Gamma)$ (characteristic $0$). The *weight* is
$b(\psi)=a+\deg B_1\in[a,2a]$. The **interpolation weight** $b(Y)$ is the least weight over all interpolations.

Examples:
- **Fixed generator.** Take $\alpha_i=Y_i$ and $\psi=X/Z$. Then $b(Y)\le2$.
- **Möbius motion** $Y_i=M_\lambda(y_i)$ with fixed $y_i$ and $M_\lambda\in{\rm PGL}_2(\overline{\mathbb Q}(\Gamma))$: $b(Y)\le2$.
- **Square of a substitution**, $Y=s^2$ with $s_i=\phi_\lambda(y_i)$ and $\deg\phi=a'$ (the independent version of GF §1):
  $\psi=\phi^2$, $B=B_\phi^2$, $B_1=1$, so $b(Y)\le2a'$. Translates $Y_i=(\lambda-e_i)^2$ have $b=2$.
- **Polynomial motion** of degree $a$ in a fixed generator: $B=Z^a$, so $b(Y)\le a+(a\bmod2)$.
- **Every $Y$:** Lagrange interpolation with $\psi$ a polynomial of degree $\le n-1$ gives $b(Y)\le n$.

So the weight measures how far the motion of the generator is from a low-degree substitution in fixed slots. Heuristic, not
used: rational interpolation of $n$ generic functions at constant slots needs $2a+2\gtrsim n$ coefficients, so a generic family
should have weight of order $n$.

**Reduction of (T1) to (T2).** (T1) for an orbit $t$ says $t^p(Y+t)\in F^{\times2}$. Then $Y+t=t^{-p}f^2$ is a projective square
with scalar $t^{-p}\in J^\times$. So it suffices to treat (T2).

## 2. Theorem A [proof-review]

Let $t$ be algebraic over $\overline{\mathbb Q}(\Gamma)$ of degree $k_t$. Let $\Gamma_t$ be the smooth projective curve with function field
$\overline{\mathbb Q}(\Gamma)(t)$: an irreducible component of the helper curve, or any other cover. Say that **(T2) holds for $t$** if
there are $c\in\overline{\mathbb Q}(\Gamma_t)^\times$ and $f_i\in\overline{\mathbb Q}(\Gamma_t)^\times$ with
$$
   Y_i+t=c\,f_i^2\qquad(i=1,\dots,n).                                    \tag{1}
$$
This is (T2) of GF §1 at the generic point of a family over $\Gamma$ for the orbit of $t$, read over $\overline{\mathbb Q}$; it is implied by
(T2) over $\mathbb Q(\Gamma)$.

**Theorem A.** Let $(\alpha,\psi)$ be an interpolation of $Y$ of weight $b$, put $m=\lfloor n/(2b)\rfloor-2$, and assume $m\ge1$.
If (T2) holds for an algebraic $t$ of degree $k_t\ge2$ over $\overline{\mathbb Q}(\Gamma)$, then
$$
     B(m)=m(m+1)+2\ \le\ \operatorname{gon}\Gamma_t\ \le\ k_t\,\gamma .
$$
Equivalently: if $B(\lfloor n/(2b(Y))\rfloor-2)>k_t\gamma$, then (T2), and so (T1), fails at the generic point for **every** helper
orbit of degree $2\le k_t$ in that range.

*Proof.* **Step 1 (a curve of witnesses).** Put $R=(A+tB)\,B_1$, a binary form of degree $a+\deg B_1=b$ over
$\overline{\mathbb Q}(\Gamma_t)$. At a slot,
$$
  Y_i+t=\frac{A(\alpha_i)+tB(\alpha_i)}{B(\alpha_i)}
       =\frac{R(\alpha_i)}{B_1(\alpha_i)^2B_2(\alpha_i)^2}.
$$
Here $B(\alpha_i)\neq0$, since $Y_i$ is a function and not $\infty$. By (1),
$R(\alpha_i)=c\,\big(f_iB_1(\alpha_i)B_2(\alpha_i)\big)^2$. Since $k_t\ge2$, $t\notin\overline{\mathbb Q}(\Gamma)$, so $Y_i+t\ne0$.

**Step 2 (remove repeated roots).** Over $\overline{\mathbb Q}(\Gamma_t)$ (characteristic $0$) write $R=R_1R_2^2$ with $R_1$ squarefree, of
degree $b_1\le b$. No slot is a root of $R_2$, because $R(\alpha_i)\ne0$. Put
$$
   w_i=\frac{f_i\,B_1(\alpha_i)B_2(\alpha_i)}{R_2(\alpha_i)},\qquad w_i^2=c^{-1}R_1(\alpha_i).
$$
The $w_i$ are nonzero, so $[w]\in\mathbb P^{n-1}(\overline{\mathbb Q}(\Gamma_t))$ is a point of $X_{b_1}$ (OG §1, slots $\alpha_i$, form
$c^{-1}R_1$). This point lies in $U_{b_1}$, because $R_1$ has $b_1$ distinct roots. Since $\Gamma_t$ is a smooth curve, the point
gives a morphism $\Gamma_t\to\overline{X_{b_1}}$ whose image meets $U_{b_1}$. Also $b_1\ge1$, because $A+tB$ has a root.

**Step 3 (the map is not constant).** Suppose the image is a point. Then $[R_1]$ is constant: $R_1$ is a scalar multiple of a form with
coefficients in $\overline{\mathbb Q}$, so its zero set $S\subset\mathbb P^1(\overline{\mathbb Q})$ is a fixed finite set. Since $A+tB$ and $B$ are coprime,
$$
   S=Z(A+tB)\ \sqcup\ Z(B_1)\qquad\text{(sets of roots).}
$$
Choose $\sigma\in{\rm Aut}(\overline{\overline{\mathbb Q}(\Gamma)}/\overline{\mathbb Q}(\Gamma))$ with $\sigma t=t'\ne t$; it exists since $k_t\ge2$. Then $\sigma$
fixes $A$, $B$, $B_1$ and the constant form, so $\sigma R_1$, the squarefree part of $(A+t'B)B_1$, has the same zero set $S$. Hence
$Z(A+tB)$ and $Z(A+t'B)$ are both equal to $S\setminus Z(B_1)$, a nonempty set. A common root $x$ would give
$(t-t')B(x)=0$, so $B(x)=0=A(x)$, contradicting coprimality. So the image is a curve.

**Step 4 (gonality).** By OG Theorem 1, the normalization of the image has gonality at least $B(m_1)$, with
$m_1=\lfloor n/(2b_1)\rfloor-2\ge m\ge1$. By OG §4 (monotonicity under nonconstant maps; also Poonen, Prop. A.1), this is at most
$\operatorname{gon}\Gamma_t$. Composing $\Gamma_t\to\Gamma$ (degree $k_t$) with a map $\Gamma\to\mathbb P^1$ of degree $\gamma$ gives
$\operatorname{gon}\Gamma_t\le k_t\gamma$. Finally, $B$ is increasing in $m$, so $B(m)\le B(m_1)$. $\square$

Step 3 is the pre-registered test. It uses only that $\psi$ and the slots are fixed by ${\rm Gal}$ over the base while $t$ is not.

## 3. Corollaries and remarks [proof-review]

**Corollary A1 (curves of genus $\le1$).** Take $k_t\le n-2$, which covers the Elliptic Shifts open step $k=n-5$ and every
version of the offset line. Then (T1) and (T2) fail at the generic point of every family over a curve $\Gamma$ of genus $\le1$
in the following cases (exact integers in §4):
- $\Gamma$ rational, $b(Y)\le2$ and $n\ge28$; in general $b(Y)\le b^{(1)}_{\max}(n)$, for instance $b\le4$ at $n=100$ and
  $b\le9$ at $n=400$.
- $\Gamma$ of genus one, $b(Y)\le2$ and $n\ge44$; for instance $b\le3$ at $n=100$ and $b\le6$ at $n=400$.

This holds for **any** helper orbit of degree $\ge2$ on any cover, not only components of the pencil $\{a-u^{2k}=c\}$.
Asymptotically the excluded range is $b\lesssim\tfrac12\sqrt{n/\gamma}$.

**Corollary A2 (rational families of any dimension).** Let $Z$ be a rational variety over $\overline{\mathbb Q}$ of dimension $r\ge2$, with a
moving generator $Y$ and an interpolation of weight $b$ over $\overline{\mathbb Q}(Z)$. Let $t$ be algebraic of degree $k_t\ge2$ over
$\overline{\mathbb Q}(Z)$ with (1) over $\overline{\mathbb Q}(Z)(t)$. Then $B(\lfloor n/(2b)\rfloor-2)\le k_t$.

*Proof.* Restrict to a general line $\ell\subset\mathbb A^r\subset Z$. By Bertini's irreducibility theorem (Jouanolou, Thm. 6.3(4)) applied
to the finite cover $Z_t\to Z$, whose image has dimension $\ge2$, the preimage of $\ell$ is irreducible, so $t|_\ell$ still has degree
$k_t$. For a general line, the following conditions are open and nonempty:
- the coordinates of $Y$ stay distinct and $A$, $B$ stay coprime of degree $a$;
- $B_1$ stays squarefree;
- the zeros and poles of $c$ and $f_i$ do not contain $\ell$.

So (1) restricts, and Theorem A applies over $\ell$ with $\gamma=1$. $\square$

For a unirational $Z$, the helper may split after pullback to a rational cover. Then Theorem A applies to each component of degree
$\ge2$, and the split components fall under Remark 3.1. Non-uniruled $Z$ with dense points (for example abelian varieties without
elliptic curves) are **not** covered.

**Corollary A3 (fixed generators, any helper).** For a fixed generator ($b=2$, any base) and $n\ge28$, (T2) fails at the generic
point for every helper orbit of degree $2\le k_t<B(\lfloor n/4\rfloor-2)/\gamma$ over any curve. For $\gamma=1$ and $n\ge28$ this range contains
all $k_t\le n$ (OG §1: $B(m)>n$ from $n=28$); for $\gamma=2$ use §4. This extends GF Lemma 1 (Elliptic Shifts pencil, $u$-line) to arbitrary helpers. It is OG §4 read along the helper curve.

**Remark 3.1 (split helpers, $k_t=1$).** If $t\in\overline{\mathbb Q}(\Gamma)$, Steps 1, 2 and 4 still apply with $\Gamma_t=\Gamma$. Since
$B(m)\ge4>\gamma$, the map to $X_{b_1}$ must be constant. So the roots of $(A+tB)B_1$ form a fixed set: the fibre
$\psi_\lambda^{-1}(-t_\lambda)$ and the odd poles of $\psi_\lambda$ do not move. This can happen, and (T2) then holds over
$\overline{\mathbb Q}$. Example: $Y_i=\lambda\alpha_i$, $t=-c\lambda$, $Y_i+t=\lambda(\alpha_i-c)$. Theorem A says nothing about this
**rigid split stratum**. For the Elliptic Shifts helper it means that the geometric helper curve has a component of degree one over
$\Gamma$, so specialisations have $J_z$ inside a fixed number field. Not decided here.

**Remark 3.2 (when $b_1=b$).** The repeated roots of $A+tB$ occur only for $t=-\psi(x)$ at a critical point $x$ of $\psi$. There are at
most $2a-2$ such values, the roots of ${\rm Res}_X(A'B-AB',A+TB)\in\overline{\mathbb Q}(\Gamma)[T]$. So $b_1=b$ whenever $k_t\ge2a-1$. The
proof does not need this; it only explains when Step 2 is vacuous. The resultant identity is checked `[exact]` in the script.

**Remark 3.3 (two orbits, (T3)).** For (T3), $(Y+t)(Y+v)$ gives the form $(A+tB)(A+vB)$ of degree $2a$ (the denominator $B^2$ is a
square), on a curve of degree up to $k_tk_v$ over $\Gamma$. The bound $B(\lfloor n/(4a)\rfloor-2)\approx n^2/(16a^2)$ does
not beat $k_tk_v\approx n^2$. So (T3) is **not** covered, except for pairs with $k_tk_v\gamma<B(m)$.

## 4. Exact thresholds

Output of `scripts/WALL_helper_gonality.py` (integer arithmetic, $n\le400$). $n_0$ is the least $n$ from which exclusion holds for
every $n\le400$:

| $b$ | $\gamma$ | $n_0$ ($k=n-5$) | $n_0$ ($k=n-2$) |
|---|---|---|---|
| 2 | 1 | 28 | 28 |
| 2 | 2 | 44 | 44 |
| 3 | 1 | 54 | 54 |
| 3 | 2 | 90 | 96 |
| 4 | 1 | 88 | 96 |
| 4 | 2 | 160 | 160 |
| 5 | 1 | 140 | 140 |
| 5 | 2 | 240 | 240 |
| 6 | 1 | 192 | 192 |
| 6 | 2 | 336 | 336 |
| 7 | 1 | 252 | 252 |
| 7, 8 | 2 | $>400$ | $>400$ |
| 8 | 1 | 320 | 320 |

Largest excluded weight at $k=n-2$ ($\gamma=1$, $\gamma=2$): $n=28$: $(2,1)$; $n=50$: $(2,2)$; $n=100$: $(4,3)$; $n=200$: $(6,4)$;
$n=400$: $(9,6)$; $n=1000$: $(14,10)$; $n=10^4$: $(49,34)$. The simple-root resultant identity of Remark 3.2 holds on 15 random
integer examples ($a=2,\dots,5$). All checks passed. For $9\le n\le27$ Theorem A excludes nothing, because $B(m)\le n-2$ or $m<1$
for every $b\ge2$.

## 5. Scope and new break point

**Excluded (decided, [proof-review]).** At the generic point of a family over a curve of gonality $\gamma$ (in particular genus
$\le1$), or over a rational variety, (T1) and (T2) fail for every helper orbit of degree $2\le k_t<B(\lfloor n/(2b(Y))\rfloor-2)/\gamma$.
This includes:
- fixed generators;
- Möbius, translation and bounded-degree substitution motions, in both independent versions ($Y=s^2$, $s=(w-w^{-1})/2$) and with any
  helper;
- the $r_0=3$ Mordell–Weil version **whenever** its $Y=x([2]U)$ happens to have low weight.

**Not excluded.**
- (i) Families with $b(Y)\ge b_{\min}(n,k,\gamma)$. This includes all families with $9\le n\le27$, and presumably the generic family of
  any degree (heuristic, §1).
- (ii) The rigid split stratum of Remark 3.1.
- (iii) (T3) (Remark 3.3).
- (iv) Non-uniruled parameter varieties of dimension $\ge2$.
- (v) Sporadic preparations outside any family with generic vanishing. GF Theorem GF says density methods cannot find these, but it
  does not say they do not exist.
- (vi) The fields $M$ and $M_8$. The argument concerns the $P$-route offset line.

**Break point (strictly smaller than GF §4.4 + HN).** A family over a curve of genus $\le1$ with a moving generator of interpolation
weight $b(Y)\ge b_{\min}$, which grows like $\tfrac12\sqrt{n/\gamma}$, or with a rigidly split helper, whose helper curve has the
$\ge(1-2^{1-2g})k^2m$ nodes of HN Theorem H′, and on which the classes $c_i-c_1$ vanish.

**Why it is smaller.** GF §4.4 allowed every moving generator. Low-weight generators, including the constructions natural to the
offset line (translates, substitutions of a fixed generator), are now decided negatively for $n\ge28$ ($\gamma=1$) and $n\ge44$
($\gamma=2$).

## 6. What is and is not proven about the density route

Per the project rule that a route is dead only when it is proven dead:
- **Proven:**
  - density methods need generic vanishing on a family (GF Theorem GF);
  - generic vanishing fails at fixed generators (GF Lemma 1; Corollary A3 for any helper, $n\ge28$);
  - the helper curve must carry $\ge(1-2^{1-2g})k^2m$ nodes (HN H′);
  - covering families at $r_0=3$ are excluded (Joint Families U, E);
  - low-weight families are excluded (Theorem A).
- **Not proven:** that no family of high weight, or no rigidly split family, has vanishing classes. The negative expected dimension of
  HN §5 is a heuristic count. **The density route to (CV$_K$) is open.** It is confined to the break point of §5.

**Next mechanism, if this line continues.** A uniform lower bound in the other direction would decide the stratum: (T2) forces
$\operatorname{gon}\Gamma_t\ge F(n)$ for every $Y$, with $F(n)>(n-2)\gamma$. One way is to replace OG's fixed slots by moving slots,
i.e. curves in the relative variety $\mathcal X_b\to M_{0,n}$ over a non-isotrivial configuration. OG Theorem 1 is proved for fixed slots
only, and its interpolation argument (OG §§2–3) uses the slots as constants. Whether it extends to a moving configuration is the
concrete open question. Pre-registered failure for that attempt: a family of configurations along which $X_b$ acquires low-gonality
curves (for instance through degenerations to collisions, which Lemma Col forces at some place).

## References

- [Offset Gonality](Wall-Offset-Gonality.md) Theorem 1, §4 (gonality of curves of binary-form evaluations; monotonicity), §5 Theorem 5 (a substitution
  moving over a parameter curve; Theorem A uses the same map with the helper curve as parameter curve, a target form moving with $t$, and adds
  the Galois Step 3).
- [Governing Field](Wall-Governing-Field.md) §§1, 3, 4 (tests, Theorem GF, Prop. F, Lemma Col, break point §4.4).
- [Helper Nodes](Wall-Helper-Nodes.md) Theorems H, H′; §5 heuristic.
- [Joint Families](Wall-Joint-Families.md) Theorems U, E.
- B. Poonen, *Gonality of modular curves in characteristic p*, Math. Res. Lett. 14 (2007), Prop. A.1 (gonality under dominant maps).
- J.-P. Jouanolou, *Théorèmes de Bertini et applications*, Birkhäuser 1983, Thm. 6.3 (irreducibility of general linear sections).
