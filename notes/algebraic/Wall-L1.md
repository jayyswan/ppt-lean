# Wall-L1 — Level-1 towers: specialisation (A0), shape-preserving degeneration, literature (A1), and the henselian form of $A_\mathbb C$ / $A_\mathbb R$

2026-12-18, Claude Code (Opus 5.5). Follows `PLAN-wall.md` §4 steps 1–4. **This note combines two parallel
sessions of the same day:**
- **Session H** (branch `claude/happy-hypatia-x5u0v9`) contributed §§0–2, Theorem A and Corollaries A.1–A.4, the
  henselian form (§4.1), the decomposition and radius node A5 (§5), and §8 items 1–3.
- **Session D** (branch `claude/dreamy-hawking-c2b32t`) contributed the dessin-chart proof of Lemma B with exact checks
  (§2.1), Theorem D (§3.1), Proposition S and the Tarski descent (§4.2), and §8 item 4.

The sessions did not see each other's work. Where they overlap (A0, A1) they agree. Session D's first draft concluded
that "Level 1 leaves the map as an existence route" and demoted A2/A3. **That verdict is withdrawn** (§6, reconciliation):
it overlooked towers anchored at a solved fibre and continued to $t_K$, which is node A5. Tags are per statement.

**Wall-map effect, in one paragraph.**
- **A0 is settled** `[proof-review]`. Specialisation has no exceptional set, so the "prescribed $t_K$"
  subtlety disappears (Theorem A, Corollary A.1).
- **New scoped negative** `[proof-review]`: a tower anchored at the target point itself has no leverage. "$\theta\in F$" is
  *equivalent* to "some family through $\theta$ has its $\theta$-germ at $t_K^{+}$ in $T_{t_K^+}(F(t))$" (Corollary A.3). So
  everything L1 can contribute lives in towers anchored elsewhere whose real branches *survive* up to
  $t_K$. That is the new node **A5, radius**.
- **A1:** no source found for $A_\mathbb C$, $A_\mathbb R$, or any "trinomials determine
  henselianity" statement.
- **A2 and A3 are recast exactly** `[proof-review]` as henselianity statements.
  - $A_\mathbb C$ $\iff$ every algebraic power series in $t$ lies in the trinomial closure of $\mathbb C(t)$.
  - $A_\mathbb R$ at a point ordering $\iff$ every real algebraic power series lies in $T_{0^+}(R(t))$.
  - More generally $T_{0^+}(F(t))\subseteq \mathrm{PS}_{\rm alg}(F)$ always, and equality is the node **H(F)**.
- The trinomial members of the classical Nagata-type henselianity test are automatically in the closure. So
  $A_\mathbb C$ and $A_\mathbb R$(point) each say "*trinomials determine henselianity*" for one specific field.
- **Theorem D (shape is preserved)** `[proof-review]`: any real tower whose interval reaches $\tau\in F$ specialises at
  $\tau$ to a constant tower over $k$ with the same step degrees in the same order, some possibly degraded to radicals.
  So Level 1 can be a way to *prove* that a tower exists (H + A5), but it never makes a construction cheaper in step
  degrees or depth.
- **Proposition S** `[proof-review]`: $A_\omega(L)\iff(M=\mathbb R_{\rm alg})\wedge\mathbf H(\mathbb R_{\rm alg})$. So
  "the closure of $L(t)$ is real closed" contains the wall. **H**$(M)$ does not, because it only asks for series with
  coefficients already in $M$. That is why **H**$(M)$ + A5 is a genuine route.

---

## 0. Notation

- $F\subset\mathbb R$ is a field closed under real roots of $x^n+ax+b$ for all $n\ge2$ and $a,b\in F$, with $a=0$
  allowed, so real radicals and real square roots are included. This covers $F=M$.
- For $M_8$, also allow real roots of every polynomial of degree $\le8$ over $F$. Everything below goes through
  verbatim, with "edge polynomials of degree $\le 8$" in Lemma B.
- $P$ is covered only through its sub-toolkit {trinomials, degree $\le8$}, whose closure is $M_8\subseteq P$.
  General toolkit facts are not treated (see §7).
- $k\subseteq F$ is a subfield. A **real tower over $k(t)$ on an open interval $I\subseteq\mathbb R$** is a sequence $y_1,\dots,y_m$ with:
  - each $y_j$ real-analytic and real-valued on $I$;
  - $y_j^{n_j}+a_jy_j+b_j\equiv0$ on $I$, where $a_j,b_j\in E_{j-1}:=k(t,y_1,\dots,y_{j-1})$;
  - here $E_{j-1}$ is a field of meromorphic functions on $I$; the $y_j$ are algebraic over $k(t)$, so this field is well defined.
- **Orderings of $k(t)$.** For $\omega$ an ordering of $k(t)$, $T_\omega(k(t))$ is the closure of $k(t)$ inside its real closure under
  $\omega$-real roots of trinomials. Three kinds of ordering matter:
  - (b) the point orderings $\tau^\pm$ with $\tau$ algebraic, which are non-archimedean;
  - (c) $\pm\infty$;
  - (a) evaluation at a real $t_0$ transcendental over $k$, which is archimedean.
- **Towers and $T_\omega$.** Every element of $T_\omega(k(t))$ is the last entry $y_m$ of a real tower on some interval $I$.
  - Kinds (b) and (c): $I=(\tau,\tau+\delta)$, $(\tau-\delta,\tau)$, or a neighbourhood of $\pm\infty$.
  - Kind (a): $I\ni t_0$. The reason is that branch points of algebraic functions over $k(t)$ are algebraic, so a tower at a
    transcendental $t_0$ is analytic around $t_0$.
  - Conversely, a real tower on $I$ gives germs in $T_\omega$ for every ordering $\omega$ "inside" $I$.
- $\mathrm{PS}_{\rm alg}(F)$ is the field of real Puiseux series $\sum_{i\ge i_0}c_i s^i$, $s=t^{1/e}$, with all $c_i\in F$ and algebraic over
  $F(t)$. It is an ordered field with $t$ positive and infinitesimal.

---

## 1. A1 — literature (2026-12-18)

Searches, run as web searches with "extended" depth where noted:
1. superpositions of algebraic functions of one variable / Bring radicals / closure of $\mathbb C(t)$;
2. trinomial covers dominating covers of $\mathbb P^1$;
3. Khovanskii's topological Galois theory and $k$-radicals;
4. "henselian iff every $X^n+X^{n-1}+a$ has a root";
5. trinomial criteria for henselianity (Kuhlmann, Prestel, Engler).

| Question | Verdict | Closest sources |
| --- | --- | --- |
| $A_\mathbb C$: trinomial closure of $\mathbb C(t)$ algebraically closed? | **no source found** | Khovanskii's one-variable topological Galois theory decides representability by radicals and by "$k$-radicals" (solutions of degree $\le k$ equations) through a monodromy-group criterion ([arXiv 1903.08632](https://arxiv.org/pdf/1903.08632), [arXiv 1904.07228](https://arxiv.org/pdf/1904.07228), Burda–Khovanskii [arXiv 1209.5137](https://ar5iv.labs.arxiv.org/html/1209.5137)). With unbounded trinomial degree there is no group obstruction: iterated wreath products of $S_n$ contain every finite group. So that theory says nothing about the *shape* restriction to trinomials. Roberts et al. on trinomial covers as rigid 3-point covers ([CCaENF](https://personal.morris.umn.edu/~roberts/dpr/Research_files/CCaENF.pdf)) do not discuss domination |
| $A_\mathbb R$ (real version) | **no source found** | consistent with `G1.md` (no real-RD source) |
| Henselianity decided by trinomials | **no source found** | Nagata-type criterion: $(K,v)$ is henselian iff every $X^n+X^{n-1}+a_{n-2}X^{n-2}+\dots+a_0$ with all $a_i\in\mathfrak m$ has a root (Engler–Prestel, *Valued Fields*, Thm 4.1.3, as cited in the [JSL 2023 paper](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/definability-of-henselian-valuations-by-conditions-on-the-value-group/F203C3D56BF6F91AF159DCDE2F225285); the bounded-degree version is attributed to Fehm–Jahnke there). de Felipe–Teissier ([notes](https://webusers.imj-prg.fr/~bernard.teissier/documents/Hensel.19.02.20.pdf)) give the local-ring form with "Nagata polynomials". Both need **all** coefficients $a_i$, not trinomials |

Session D, independently: same verdicts. Additional items checked:
- Abhyankar's "nice trinomial equations" (survey [arXiv 1408.0859](https://arxiv.org/pdf/1408.0859)). They realise
  particular groups in characteristic $p$; there is no closure statement.
- Farb–Wolfson, "Essential dimension relative to branched covers of degree at most $n$"
  ([arXiv 2510.22786](https://arxiv.org/html/2510.22786)). It concerns bounded accessory irrationalities over
  higher-dimensional bases, which is a different scope. Only the abstract was read; do not quote its theorem.

Hygiene:
- The theorem numbers (EP 4.1.3; EP 4.3.7 in §4) are as cited or recalled, `[unchecked]` against the book.
- None of the statements used below depends on them being exact.
  - The 4.1.3 criterion is used only in a remark.
  - Prop. H1 uses the standard fact that a henselian field with real closed residue field and divisible value group is real
    closed. Proof sketch: residue characteristic 0, so every finite extension satisfies $[L:K]=ef$. Then $e=1$ by
    divisibility, and $f\le2$ with $f=2$ only for the complex residue extension, which carries no ordering.

---

## 2. Lemma B — Puiseux coefficients of a real tower lie in $F$ `[proof-review]`

**Lemma B.** Let $y_1,\dots,y_m$ be a real tower over $k(t)$ on $I$, and let $\tau\in F$ be a point of $\overline I$ (finite). Then for each $j$
the one-sided Puiseux expansion of $y_j$ at $\tau$, taken from inside $I$, has **all** its coefficients in $F$. The expansion is
in $s=|t-\tau|^{1/e}$, and it exists because $y_j$ is algebraic over $k(t)$. In particular, if $y_j$ is bounded near $\tau$,
then $\lim_{t\to\tau,\,t\in I}y_j(t)\in F$.

*Proof.*
- *Reduction.* Reflect $t\mapsto 2\tau-t$ if needed. This is a $k(\tau)(t)$-automorphism and $k(\tau)\subseteq F$, so we may
  assume $I\supseteq(\tau,\tau+\delta)$ and use $t=\tau+s^e$.
- *Induction on $j$.* Suppose $y_1,\dots,y_{j-1}$ have Puiseux expansions with coefficients in $F$, with a common $e$.
  - Then every element of $E_{j-1}=k(t,y_1,\dots,y_{j-1})$ has such an expansion: sums and products stay over $F$. A nonzero
    element is a nonzero germ, so its series has a nonzero leading coefficient in $F$ and can be inverted over $F$.
  - In particular $a=a_j$ and $b=b_j$ lie in $F((s))$. It remains to show that a real Puiseux root $y$ of
    $\Phi=x^n+ax+b\in F((s))[x]$ has coefficients in $F$.
- *A repeated root lies in $E_{j-1}$ already.* If $y$ is a repeated root of $\Phi$ over $E_{j-1}$, then $\Phi'(y)=0$
  gives $y^{n-1}=-a/n$. Hence $y=-nb/((n-1)a)$ when $a\ne0$, and $y=0$ when $a=b=0$. So assume $y$ is a simple root.
- *Newton–Puiseux, first step.* The Newton polygon has the points $(0,v(b))$, $(1,v(a))$ and $(n,0)$. The leading
  coefficient $c\ne0$ of $y$ is a root of an edge polynomial, which is one of:
  - $a_0c+b_0$;
  - $c^{n-1}+a_0$;
  - $c^n+b_0$;
  - $c^n+a_0c+b_0$, when the three points are collinear.

  Here $a_0,b_0\in F$ are leading coefficients.
  - $c$ is real, because $c=\lim y/s^\gamma$ with $s>0$ and $y$ real.
  - Each of these is a trinomial (possibly with zero middle term) or a linear polynomial over $F$, so $c\in F$.
  - The multiplicity $\mu$ of $c$ is at most 2. Linear and binomial edge polynomials have simple nonzero roots. For the
    trinomial, a triple root would need $n(n-1)c^{n-2}=0$, i.e. $c=0$, but $c=0$ is not a root since $b_0\ne0$.
- *Substitution.* Put $y=s^\gamma(c+z)$ and $\Psi(z)=s^{-n\gamma}\Phi(s^\gamma(c+z))$. The factor $s^\gamma$ is positive for
  $s>0$, so the branch stays real. $\Psi$ has coefficients in $F((s^{1/e'}))$.
  - If $\mu=1$: Hensel's lemma in the complete field $F((s^{1/e'}))$ gives a unique root $z$ with $v(z)>0$. Its coefficients
    come out of a recursion that uses only field operations in $F$, and the real branch is that root.
  - If $\mu=2$: the part of the Newton polygon of $\Psi$ that carries the roots with $v(z)>0$ has horizontal width 2. So every
    later edge polynomial has degree $\le2$: linear, $\alpha+\beta c^2$, or a quadratic. Its real root, which exists because
    the branch is real, lies in $F$, since $F$ has real square roots of nonnegative elements.
  - Since $y$ is a simple root, the residual multiplicity drops to 1 after finitely many steps; this is the standard
    termination of Newton–Puiseux for separable polynomials. Hensel finishes.
- For $M_8$ steps: the edge polynomials have degree $\le8$ and the residual multiplicities are $\le8$, so the same argument
  works. $\square$

### 2.1 Second proof in the dessin chart, with the exact field of each step (Session D) `[proof-review]`, `[exact]`

For $F\subseteq\mathbb R\{\{t\}\}$ write $\operatorname{Coef}(F)$ for the field generated by all Puiseux coefficients of all
elements. Write a trinomial step through `PLAN-wall.md` §1.2: $\pm B_n(w)=u:=b^{n-1}/a^n$ with $\beta=b/(a(w-1))$, where
$B_n(w)=w(w-1)^{n-1}$ and $c_n=B_n(1/n)$.

**Lemma P.** Let $F_0=\operatorname{Coef}(F)$. Then:
- a real radical step adds $\gamma=g_0^{1/m}$, the root of the leading coefficient;
- a real trinomial step adds **one** real number $\gamma$, so that $\operatorname{Coef}(F(\beta))\subseteq F_0(\gamma)$, where:
  - generically ($\operatorname{val}u=0$, $u_0\notin\{0,c_n\}$), $\gamma$ is a real simple root of $\pm B_n(w)=u_0$, a trinomial
    equation of the **same degree** $n$ over $F_0$;
  - in the degenerate cases ($u\to0$, $u\to c_n$, $u\to\infty$), $\gamma$ is a real radical over $F_0$, or $1$.

*Proof.* Local inversion of $B_n\in\mathbb Q[w]$ at the real point $w_0$ over the constant term of $u$. The five cases are:
- generic: $w_0+\varphi(u-u_0)$, with Taylor coefficients in $\mathbb Q(w_0)$;
- branch $w\to0$: a $\mathbb Q$-series in $u$;
- branch $w\to1$: a $\mathbb Q$-series in $u^{1/(n-1)}$;
- $u\to c_n$: a $\mathbb Q$-series in $\sqrt{(u-c_n)/\kappa}$, $\kappa=B_n''(1/n)/2$;
- $u\to\infty$: $1/w$ is a $\mathbb Q$-series in $u^{-1/n}$.

Composing with $u\in F_0\{\{t\}\}$ stays in the field $F_0(\gamma)\{\{t\}\}$. $\square$

`scripts/WALL_L1_puiseux_check.py` computes the series exactly over $\mathbb Q(\gamma)$ for the generic case
($n=5$, $\mathbb Q(w_0)=\mathbb Q[W]/(B_5-\tfrac12)$, to order 7), the case $u\to c_4$ ($\gamma=\sqrt{8/9}$) and the branch
$w\to1$. After the first coefficient, each new coefficient solves a linear equation over the current field. Every real
branch matches the true root numerically.

---

## 3. Theorem A — specialisation without an exceptional set (A0) `[proof-review]`

**Theorem A.** Let $y_1,\dots,y_m$ be a real tower over $k(t)$ on $I$, with $k\subseteq F$. Then $y_m(\tau)\in F$ for every
$\tau\in F\cap\overline I$ at which $y_m$ stays bounded. In particular this holds for every $\tau\in F\cap I$: there is **no exceptional set**.
Coefficient poles, removable singularities, discriminant zeros of intermediate steps, and the endpoint where an
intermediate branch dies are all allowed.

*Proof.* Lemma B, constant term. $\square$

So the plan's Lemma A holds in its strongest form. Write $f\in k(t)[x]$ for the family and $y$ for a real root branch of $f$
that agrees with $y_m$ on $I$. Then $y(\tau)\in F$ for **all** $\tau\in F\cap\overline I$.

**Corollary A.1 (the prescribed parameter).** The subtlety in `PLAN-wall.md` A0 disappears. Two cases:
- $t_K\in\overline I$: then $y(t_K)\in F$ even if $t_K$ is a pole or removable point of the chosen expressions, or a
  discriminant zero of some step.
- $t_K\notin\overline I$: nothing follows.

So the only real condition is that the interval of validity reaches $t_K$.

**Corollary A.2 (constants).**
- Let $\omega$ be any ordering of $k(t)$, with $k\subseteq F$ and $k\supseteq\mathbb Q$, so $k$ is dense in $\mathbb R$. Then
  $T_\omega(k(t))\cap\overline{\mathbb Q}\subseteq T_{\mathbb R}(k)$, the real trinomial closure of $k$.
  - Proof: a constant $c$ is $y_m\equiv c$ on some $I$. Apply Theorem A at any $\tau\in k\cap I$ with $F=T_\mathbb R(k)$.
- For a point ordering $\tau^+$ with $\tau\in k$, more is true: $T_{\tau^+}(k(t))\subseteq\mathrm{PS}_{\rm alg}(T_\mathbb R(k))$
  in the variable $t-\tau$.

**Corollary A.3 (no leverage at the target point).** Let $\theta$ be a real root of $g\in F[x]$ and $t_K\in F$. Then
$$\theta\in F\iff\exists\, f\in F(t)[x]\text{ with } f(t_K,x)=g(x)\text{ and a real root germ } y\to\theta \text{ at }t_K^+ \text{ with } y\in T_{t_K^+}(F(t)).$$
- ($\Leftarrow$): Theorem A.
- ($\Rightarrow$): take the constant family $f=g$ and the constant germ $\theta\in F\subseteq T$.

So **an L1 tower anchored at the target point is exactly as hard as the target.**
- Any leverage from L1 must come from towers anchored at some *other* ordering: a point $\tau\ne t_K$, $\pm\infty$, or a
  transcendental $t_0$. Their real branches must continue to $t_K$.
- When the anchor $\tau$ is in $F$, Lemma B forces $y(\tau)\in F$ as well. So the anchor fibre must already be
  solved, and the whole content is the **continuation of the tower from $\tau$ to $t_K$**.

**Corollary A.4 (L1 is never selective).** A tower that works for $t_K$ works for every $F$-point of $\overline I$ at once. So
an L1 proof of one fibre proves an interval's worth of fibres. This is consistent with the wall, under which all fibres are
in $F$, but it is a strong constraint on what an L1 construction can look like.

### 3.1 Theorem D — shape-preserving degeneration (Session D) `[proof-review]`

**Theorem D.** Let $y_1,\dots,y_m$ be a real tower over $k(t)$ on $I$, where each step is a real trinomial root of degree $n_j$ or
a real radical, and let $\tau\in\overline I$ be finite with $\tau\in k$. Then there are real numbers $\gamma_1,\dots,\gamma_m$ such that:
- each $\gamma_j$ is a real root of a trinomial of degree $n_j$ over $k(\gamma_1,\dots,\gamma_{j-1})$ (explicitly $\pm B_{n_j}(w)=u^{(j)}_0$,
  the constant term of the $j$-th step parameter at $\tau$), or a real radical over it, or $1$;
- every Puiseux coefficient at $\tau$ (from inside $I$) of every element of $k(t,y_1,\dots,y_m)$ lies in
  $k(\gamma_1,\dots,\gamma_m)$.

So $y_m(\tau)$, when $y_m$ is bounded at $\tau$, is reached from $k$ by a **constant** tower of shape $\le(n_1,\dots,n_m)$.

*Proof.* Apply Lemma P at $\tau$, one step at a time: $\operatorname{Coef}_\tau(E_j)\subseteq\operatorname{Coef}_\tau(E_{j-1})(\gamma_j)$. This works at
any point of $\overline I$, because the continued tower is a tower at $\tau^\pm$. $\square$

`scripts/WALL_L1_puiseux_check.py` part B illustrates this `[numerical]` on the two-step tower $x^5-(3+t)x+(1+2t)$, then
$x^7+(\beta_1+t)x-(2+t\beta_1)$: $|y(t)-\gamma_2|\approx0.21\,t$, where $\gamma_2$ comes from the constant tower $x^5-3x+1$, then
$x^7+\gamma_1x-2$.

**Consequences.**
- **Cor. A.3, shape by shape.** For a real field $k$ and a shape $\sigma$: "$\theta$ is reached from $k$ by a constant tower of
  shape $\le\sigma$" $\iff$ "some family over $k(t)$ through $\theta$ has its branch reached at $t_K^\pm$ by a tower of shape
  $\le\sigma$".
- **This covers towers anchored anywhere.** If a tower anchored at $\tau\ne t_K$ survives to $t_K$ (the A5 situation),
  Theorem D at $t_K$ turns it into a constant tower for $\theta$ of the same shape.
- **What this means for A5.** A radius argument can show that a tower *exists*, using structure that the fibre at $t_K$
  lacks: germ completeness at a solved anchor, and real continuation. It can never produce a tower with fewer or
  smaller steps than some constant tower for $\theta$.
- **What would change this.** Lowering construction *cost* through families needs a measure that Theorem D does not
  preserve, e.g. the Galois group of $k(\gamma_1,\dots,\gamma_m)$ rather than the step degrees. No candidate is known.

---

## 4. The henselian form of $A_\mathbb C$ and $A_\mathbb R$ `[proof-review]`

### 4.1 Henselianity (Session H)

Let $K=R(t)$ with $R$ real closed ($R=\mathbb R_{\rm alg}$ is the case of interest), and let $K^h$ be its henselization at
$t=0$. Concretely, $K^h$ is the field of real algebraic power series in $t$, embedded in the real closure $R^*$ of
$(K,0^+)$ via the convex valuation.

**Proposition H1.** For $T=T_{0^+}(R(t))$, the following are equivalent:
- (i) $T$ is real closed, i.e. $A_\mathbb R$ holds at the point ordering $0^+$;
- (ii) $T$ is henselian for the restriction of the convex valuation;
- (iii) $K^h\subseteq T$: every real algebraic power series $\sum c_it^i$ ($c_i\in R$) lies in $T$.

*Proof.*
- (i)$\Rightarrow$(iii): $K^h\subseteq R^*=T$.
- (iii)$\Rightarrow$(ii): $T$ is algebraic over the henselian field $K^h$, so it is henselian for the unique extension.
- (ii)$\Rightarrow$(i):
  - The value group of $T$ is $\mathbb Q$: it contains $t^{1/e}$, the real root of $x^e-t$, and $T\subseteq R^*$.
  - The residue field is $R$, which is real closed.
  - A henselian field with real closed residue field and divisible value group is real closed (§1 hygiene note). $\square$

**Proposition H2 (complex).** Let $T_\mathbb C$ be the closure of $\mathbb C(t)$ under *all* roots of trinomials. Then:
$$A_\mathbb C \iff \mathbb C(t)^h\subseteq T_\mathbb C\iff T_\mathbb C \text{ is henselian at one (equivalently every) place over } t=0.$$
*Proof.*
- $T_\mathbb C$ is normal over $\mathbb C(t)$, so the places over $0$ are conjugate.
- If $T_\mathbb C$ contains the decomposition field $\mathbb C(t)^h$, it is henselian.
- A henselian field with residue field $\mathbb C$ and value group $\mathbb Q$ has no proper finite extensions: residue
  characteristic 0 gives $[L:T]=ef=1$. $\square$

**Proposition H3 (relative form, the right node for the wall).**
- Lemma B gives $T_{0^+}(F(t))\subseteq\mathrm{PS}_{\rm alg}(F)$, and $\mathrm{PS}_{\rm alg}(F)=F(t)^h(t^{1/e}:e\ge1)$.
  - Proof of the identity: the right side is henselian, with residue field $F$ and value group $\mathbb Q$. The left side is
    an algebraic immediate extension of it, and henselian fields of residue characteristic 0 have none.
- Hence
$$\textbf{H}(F):\quad T_{0^+}(F(t))=\mathrm{PS}_{\rm alg}(F)\iff F(t)^h\subseteq T_{0^+}(F(t)),$$
  i.e. every algebraic power series with coefficients in $F$ is reachable.
- **H**$(\mathbb R_{\rm alg})$ is $A_\mathbb R$ at a point. **H**$(F)$ is the *largest* statement L1 can make at a point
  ordering anchored in $F$.

**Remark (trinomials vs Nagata polynomials).**
- *The trinomial members are in the closure.* The family $X^n+X^{n-1}+a_0$, with $a_0\in\mathfrak m$, inverts under
  $X=1/Y$ to a trinomial $Y^n+Y/a_0+1/a_0$. Its root near $X=-1$ is real: it is the unique root in a real residue disc.
  So $T$ contains the roots of these members.
- *What H1–H3 say.* Each says that for the field in question, henselianity follows from the trinomial members of the
  Nagata family (EP 4.1.3).
- *The general principle and its scope.* Call it **(TH)**: "a valued field of residue characteristic 0, closed under all
  roots of all trinomials, is henselian". By F. K. Schmidt (a field henselian for two independent valuations is
  separably closed), (TH) implies the following:
  - The complex trinomial closure of $\mathbb Q(s)$ is henselian at $s=0$ and at $s=1$, hence algebraically closed.
  - The complex version of Corollary A.2 then gives $\overline{\mathbb Q}=$ the iterated complex trinomial closure of
    $\mathbb Q$.

  So (TH) in full generality is at least as strong as that open arithmetic statement (the complex analogue of MO 518307;
  compare MO 214693 in `CLAIMS.md`). The fields in H1–H3 are special: function fields with an infinitesimal. Only (TH)
  *for them* is needed.

### 4.2 Proposition S and descent (Session D) `[proof-review]`

Write $A_\omega(k)$ for "$T_{0^+}(k(t))$ is real closed". Since $\mathrm{PS}_{\rm alg}(\mathbb R_{\rm alg})$ is real closed,
$A_\omega(\mathbb R_{\rm alg})=\mathbf H(\mathbb R_{\rm alg})=A_\mathbb R$(point).

**Proposition S.** $A_\omega(L)\iff\big(M=\mathbb R_{\rm alg}\big)\wedge\mathbf H(\mathbb R_{\rm alg})$. The same holds with
$M_8$-towers.

*Proof.*
- ($\Rightarrow$) A constant $\theta\in\mathbb R_{\rm alg}$ lies in the real closure, hence in
  $T_{0^+}(L(t))\subseteq\mathrm{PS}_{\rm alg}(M)$ (Lemma B), so $\theta\in M$. Next,
  $T_{0^+}(L(t))\subseteq T_{0^+}(\mathbb R_{\rm alg}(t))\subseteq$ the real closure of $(\mathbb R_{\rm alg}(t),0^+)$, which is
  the real closure of $(L(t),0^+)$. The outer two are equal, so all three are.
- ($\Leftarrow$) Constant towers give $M\subseteq T_{0^+}(L(t))$. If $M=\mathbb R_{\rm alg}$, then
  $T_{0^+}(L(t))\supseteq T_{0^+}(\mathbb R_{\rm alg}(t))$, which is real closed by hypothesis. $\square$

**Reading.**
- $A_\omega(L)$ asks for every real algebraic germ, constants included, so it contains the wall.
- **H**$(M)$ asks only for series whose coefficients are already in $M$, so it does **not** contain the wall.
- So the route that remains is **H**$(F)$ + A5 at a solved anchor (§5), not "$T_{0^+}(L(t))$ is real closed".

**Descent (A4).**
- *From $\mathbb R$ to $\mathbb R_{\rm alg}$, for targets defined over $\mathbb R_{\rm alg}$: free.* Fix the shape. "There are
  constants such that the tower with the $j$-th real roots agrees with the target on some $(0,\varepsilon)$" is
  first-order with parameters in $\mathbb R_{\rm alg}$, so Tarski transfer applies. So $A_\omega(\mathbb R)$ implies
  $A_\omega(\mathbb R_{\rm alg})$. The converse is not claimed: a countable union of $\mathbb Q$-semialgebraic sets can cover
  $\mathbb R_{\rm alg}^r$ without covering $\mathbb R^r$.
- *From $\mathbb R_{\rm alg}$ to $L$: this is the wall* (Prop. S).
- *The "good case" (valid constants with interior):* applied to a constant target, Theorem D in the constant directions
  turns it back into a constant tower over $L$. So the good case is equivalent to $\theta\in M$ and gives no shortcut.

**What this changes on the map.**
- **A2 ($A_\mathbb C$)** becomes a *local* statement: every algebraic power series lies in the trinomial closure. It no
  longer needs a global domination statement for covers. The Belyi-compatible test in `PLAN-wall.md` A2 is finite in
  principle, by Mason–Stothers, but it is **not** a GAP-only computation. The maps $u$ with
  $u^{-1}\{0,1,\infty\}\subseteq$ cusps are holomorphic data that permutation combinatorics cannot enumerate: every
  topological candidate would need an explicit model. That test is therefore not run; the local form replaces it as the
  first test.
- **A3 ($A_\mathbb R$, degree 5)** becomes: is the Taylor branch at a split fibre of a totally real quintic pencil, say
  $y(t)$ with $g_0(y)+tg_1(y)=0$, $g_0=\prod_{i=1}^5(x-i)$, in $T_{0^+}(\mathbb R_{\rm alg}(t))$? The $r\in\{1,3\}$ quintic
  closures (`CLAIMS.md` Quintic-r3) use only Euclidean-field steps, so they should give the corresponding non-totally-real
  germs `[unchecked]`.

---

## 5. The decomposition of L1, and where it breaks

**What L1 must supply.** Fix $\theta$, a real root of $g$ over $k\subseteq F$. By Corollaries A.1 and A.3 an L1 proof that
$\theta\in F$ consists of three things:
1. a family $f\in k(t)[x]$ with $f(t_K,\cdot)=g$, and a real branch $y$ through $(t_K,\theta)$ that is analytic on an
   interval $J\ni t_K$;
2. an anchor ordering $\omega$ inside $J$, and a tower representing the germ of $y$ at $\omega$ — a germ statement: **H**
   at an $F$-point anchor, or "$T_\mathbb R(k(t_0))\ni y(t_0)$" at a transcendental anchor;
3. **radius:** that tower's interval of validity has $t_K$ in its closure.

The cleanest uniform node combining 2 and 3:

> **(Nash-T)** Every Nash function $y$ on an open interval $J$, algebraic over $k(t)$, is the last entry of a real tower over
> $k(t)$ valid on all of $J$.

- (Nash-T), for one family through each $\theta$, implies the wall (Theorem A).
- (Nash-T) is true for radicals of positive Nash functions and for real trinomial roots that never fold on $J$. Its first
  open case is a totally real quintic branch on an interval with no root collisions.

**Break point: germs do not give radius.** The obvious bootstrap fails, and here is exactly why.
- Assume **H**$(F)$ at every point of $F$, two-sided. Take a branch $y$ analytic on $[0,1]$ with $y(0)\in F$, and put
  $S=\{s\in F\cap[0,1]:y(s)\in F\}$.
- **H**$(F)$ at $s\in S$ (both sides) plus Theorem A shows that $S$ is relatively open in $F\cap[0,1]$.
- But $S$ need not be closed there:
  - a limit point $s^*\in F$ of $S$ is a parameter where **H** cannot be applied, since its residue $y(s^*)$ is the unknown;
  - a limit point $s^*\notin F$ gives no ordering anchored in $F$;
  - $F$ is totally disconnected, so "open" does not propagate.
- Nothing in **H** bounds the radius of a tower below in terms of the branch, for instance by the distance from $J$ to
  the complex singularities of $y$. That missing bound is the whole of L1's content beyond the wall.
- So **A5 (radius)** is the new node: *a lower bound for the validity radius of trinomial towers representing a given germ,
  in terms of the geometry of the branch*.
- Any such bound, together with **H**$(F)$, proves the wall for $F$. A proof that radii can be forced to shrink, i.e. a germ
  with towers but no long ones, would be a no-go theorem for L1 at that germ.

**Mechanics of radius.** A real tower step dies at $t^*$ exactly when its chosen real root of
$x^{n_j}+a_jx+b_j$ meets another root at a *fold*: two real roots merge and leave the real line. Transversal crossings,
coefficient poles and removable points are harmless, by Lemma B and analytic continuation.
- In the dessin chart of `PLAN-wall.md` §1.2, folds lie only over the finite critical value $c_n$ of $B_n(w)=w(w-1)^{n-1}$,
  which is attained at $w=1/n$. So a fold happens where $u=b^{n-1}/a^n$ crosses $c_n$ on a sheet that meets $w=1/n$.
- The other critical point, $w=1$ over $u=0$, is an artifact of the chart. There $b=0$ and $u$ vanishes to order $n-1$ in
  $b$; the roots $\beta$ of $x^n+ax+b$ are simple and analytic through $b=0$.

So radius is a **real-topological** condition on the auxiliary functions $u_j$. This is where real geometry (real
monodromy along $J$) enters, which is what `PLAN-wall.md` §2.2 hoped L1 would bring.

---

## 6. Status of the plan's nodes after this session

| Node | Before | After |
| --- | --- | --- |
| A0 specialisation | target | **settled** `[proof-review]`: Theorem A, no exceptional set (two independent proofs, §2 and §2.1, with exact checks); Cor. A.3 is the scoped negative "anchoring at the target is no easier than the target", sharpened shape by shape by Theorem D |
| Theorem D (new) | — | **proved** `[proof-review]`: towers reaching an $F$-point specialise to constant towers of the same shape, wherever they are anchored. Families never lower step degrees or depth |
| A1 literature | to do | **done**: no source for $A_\mathbb C$, $A_\mathbb R$, or a trinomial henselianity test (§1) |
| A2 $A_\mathbb C$ | Belyi-compatible GAP test | **recast** `[proof-review]`: $\iff$ $\mathbb C(t)^h\subseteq T_\mathbb C$ (H2). Open. The GAP test needs explicit models, so not run |
| A3 $A_\mathbb R$ | degree-5 family question | **recast** `[proof-review]`: at a point, $\iff$ real algebraic power series reachable (H1). First case: Taylor branches of a split-degenerating totally real quintic pencil. Open |
| H$(F)$ (new) | — | $T_{0^+}(F(t))\subseteq\mathrm{PS}_{\rm alg}(F)$ `[proof-review]`; equality open; **H**$(\mathbb R_{\rm alg})=A_\mathbb R$(point) |
| A4 descent | unchanged | **located** `[proof-review]` (§4.2): $\mathbb R\to\mathbb R_{\rm alg}$ is free by Tarski (fixed shape); $\mathbb R_{\rm alg}\to L$ is the wall (Prop. S); the good case is equivalent to $\theta\in M$ |
| A5 radius (new) | — | **open; the break point of L1** (§5) |

Known implications:
- **H**$(F)$ + A5 gives the wall for $F$.
- **H**$(\mathbb R_{\rm alg})$ + A5 would also need A4 (descent of the tower constants from $\mathbb R_{\rm alg}$ to $F$).
- Neither direction between the wall and **H**$(\mathbb R_{\rm alg})$ is known.
- $A_\omega(L)\iff$ wall $\wedge$ **H**$(\mathbb R_{\rm alg})$ (Prop. S).
- Any tower produced through A5 for $\theta$ has the shape of some constant tower for $\theta$ (Theorem D).

**Reconciliation (Session D's first draft withdrawn).** Session D's first draft read Theorem D as "Level 1 leaves the
wall map as an existence route", demoted A2/A3, and pointed the next session to B1. That overreached:
- Theorem D bounds the *cost* of what Level 1 can produce.
- It does not bound what Level 1 can *prove*: **H**$(M)$ + A5 does not contain the wall (§4.2), and remains a
  non-circular route.
- So A2/A3 keep the status set in this table, and A5 stays the top item. B1 is the alternative if A5 stalls.

## 7. Not checked / caveats

- EP theorem numbers (§1). The facts used are standard; their exact numbering is `[unchecked]`.
- Lemma B is stated for steps that are trinomial roots, or roots of degree $\le8$ polynomials. Toolkit facts of $P$ (offsets,
  Béziers, power curves, ...) are real points of 0-dimensional systems. Their Puiseux leading coefficients come from
  tangent-cone configurations that may need roots of high degree, so "Lemma B for $P$" is **open**. The safe statement for
  $P$ is through $M_8\subseteq P$.
- For kind-(a) anchors (transcendental $t_0$), a tower over $k(t)$ is the same thing as a real trinomial tower over the real
  field $k(t_0)$. So the germ statement there is the wall for the purely transcendental field $k(t_0)$, with radius again
  the extra content.
- Prop. H1 uses $R$ real closed. For $R=\mathbb R$ versus $\mathbb R_{\rm alg}$:
  - the direction $\mathbb R\Rightarrow\mathbb R_{\rm alg}$ (targets over $\mathbb R_{\rm alg}$) is proved by Tarski transfer
    (§4.2);
  - the converse is `[unchecked]` and may fail for the reason given there.
- Lemma P's checks in `scripts/WALL_L1_puiseux_check.py` cover three of its five cases. Cases $w\to0$ and $u\to\infty$ are
  by hand only.

## 8. Next (for the following session)

1. **A5 first:** try to prove a radius lemma. Example target: if the germ of $y$ at $0^+$ has a tower, and $y$ is analytic on
   $[0,\rho)$, does it have a tower valid on $(0,\rho')$ for some $\rho'$ depending only on the branch? A counterexample
   mechanism would be a germ where every tower must use a step whose $u_j$ crosses a fold value near $0$. The fold condition
   in §5 is the tool. The test is uniform: one germ settles the existence of a bound.
2. **H$(\mathbb R_{\rm alg})$ in degree 5:** the split quintic pencil of §4, written as a statement about real algebraic
   power series. Use the henselian form to look for an argument: an approximation lemma on a *rational* variety, where
   $K$-points are dense near $K^h$-points, would suffice. The Tschirnhaus/decisive varieties are not rational, which is
   where the earlier routes broke. So the question to settle first is whether any K-rational parameter variety maps
   onto the decisive data.
3. Do **not** run per-instance searches for towers of a fixed quintic. A single found tower is an instance, not a radius bound.
4. **If A5 stalls: B1** (`PLAN-wall.md` §3). Dissect Pop's proof that $\mathbb Q^{\rm tr}$ is PRC (Moret-Bailly plus
   Hilbert irreducibility), and state the arithmetic input $P$ would need in place of "totally real at $\infty$".
   Theorem D applies to either route: whatever is produced has the shape of a constant tower.

## Artifacts

- `scripts/WALL_L1_puiseux_check.py` (Session D): Lemma P cases generic, $u\to c_n$ and $w\to1$ `[exact]`; two-step
  degeneration `[numerical]`. Needs SymPy and mpmath; runs in under 2 minutes.
