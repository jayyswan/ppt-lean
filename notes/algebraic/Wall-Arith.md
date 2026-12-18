# Wall-Arith — a proof of the wall must use the arithmetic of the base (generic-point transfer)

2026-12-18, Claude Code (Opus 5.5). Follows `Wall-A5.md` §5 ("the L1 workstream is exhausted as an independent route")
and `PLAN-wall.md` §2 (the uniformity ladder and the meta-wall audit). Write-first session: paper proofs only. No
computation was run, because the statements below are about classes of proofs, and no instance can change their status.
Tags are per statement.

**Relevance gate (AGENTS §5).**
- (i) Uniform statement: *which classes of proofs of the wall are excluded?* `PLAN-wall.md` §2.1 records the RD meta-wall
  (S101.3, `C1.md` §5) as covering only constructions **uniform over the moduli** (L0). It says the RD meta-wall does
  **not** rule out pointwise (L2) proofs. Two cases are open: (a) the RD meta-wall reaches into L2; (b) it does not.
- (ii) Outcomes: (a) changes the §2.1 row and splits L2 into an excluded part and a surviving part; (b) confirms the row.
- **Outcome: (a).** Theorem 1 below transfers any pointwise statement at a *generic* real point of coefficient space into a
  local L0 construction. So every argument that would prove "the trinomial closure of $k$ is real closed" for purely
  transcendental bases $k=F_0(c^0)$ proves $\mathrm{RD}(n)\le1$ for all $n$. Conditionally on $\mathrm{RD}(n)>1$ for some
  $n$, such arguments are excluded. A proof of the wall must use a property of the base that fails for $F_0(c^0)$: number
  field arithmetic. The obstruction is conditional on the same input as S101.3, but it applies to a much larger class
  of proofs: non-constructive proofs, proofs by contradiction, PRC-type density arguments, and first-order arguments
  from the closure axioms.

---

## 0. Setup

Fix a closure class $\mathcal T$:
- $\mathcal T_M$: real roots of trinomials $x^n+ax+b$, and real roots of polynomials whose Galois group over the
  current field is solvable (the $L$-steps);
- $\mathcal T_{M_8}$: $\mathcal T_M$ plus real roots of polynomials of degree $\le8$;
- $\mathcal T_{P,\rm alg}$: $\mathcal T_{M_8}$ plus the algebraic engines of the toolkit with at most $m$ essential
  parameters (`C1.md` §5: trinomial 1, Chebyshev trinomial 2, five-term 3, Engine C families $\le13$). The transcendental
  primitives of $P$ ($\exp$, $\log$, trig, arc length) are **out of scope** throughout.

For a subfield $k\subseteq\mathbb R$, **not necessarily algebraic over $\mathbb Q$**, let $\mathcal T(k)\subseteq\mathbb R$ be
the smallest subfield containing $k$ and closed under the steps of $\mathcal T$. Then:
- $\mathcal T_M(\mathbb Q)=M$ and $\mathcal T_{M_8}(\mathbb Q)=M_8$. For $M$: $L\subseteq\mathcal T_M(\mathbb Q)$, by the
  $L$-steps.
- $\mathcal T(k)$ is algebraic over $k$. It is real closed iff $\mathcal T(k)=\mathbb R\cap\bar k$.

**The wall over $k$:** "$\mathcal T(k)$ is real closed". The wall of the project is the case $k=\mathbb Q$.

**Generic points.** A point $c^0\in\mathbb R^n$ is *generic* if its coordinates are algebraically independent over $\mathbb Q$.
Generic points are dense in $\mathbb R^n$. They avoid every proper subvariety defined over $\bar{\mathbb Q}$.
Let $f_c(x)=x^n+c_1x^{n-1}+\dots+c_n$ be the generic monic polynomial.

---

## 1. Theorem 1 (generic-point transfer) `[proof-review]`

**Theorem 1.** Let $F_0\subseteq\mathbb R_{\rm alg}$ be a subfield, $c^0\in\mathbb R^n$ generic, and $\theta$ a real root of
$f_{c^0}$ with $\theta\in\mathcal T(F_0(c^0))$. Then there are:
- an open neighbourhood $U\ni c^0$ in $\mathbb R^n$, and
- a real $\mathcal T$-tower over $F_0(c)$ (the field of rational functions) valid on $U$,

whose last entry is a Nash function $\Theta$ on $U$ with $f_c(\Theta(c))=0$ and $\Theta(c^0)=\theta$. That is, a uniform (L0)
construction for a root of the degree-$n$ polynomial on the open set $U$.

*Proof.* The base case is the evaluation map $\mathrm{ev}:F_0(c)\to F_0(c^0)$, $c\mapsto c^0$. It is a field isomorphism,
because $c^0$ is algebraically independent over $\mathbb Q$, hence over the algebraic field $F_0$.

Write the given tower as $E_0=F_0(c^0)\subset E_1\subset\dots\subset E_m\ni\theta$ with $E_j=E_{j-1}(z_j)$. Here $z_j$ is a
real root of a step polynomial $t_j\in E_{j-1}[x]$: a trinomial, a polynomial with solvable group over $E_{j-1}$, or one of
degree $\le8$. Induction hypothesis at level $j-1$:
- there are germs $Z_1,\dots,Z_{j-1}$ of real-analytic functions at $c^0$;
- each $Z_i$ is algebraic over $F_0(c)$;
- evaluation at $c^0$ restricts to a field isomorphism $\mathrm{ev}_{j-1}:\mathcal E_{j-1}:=F_0(c)(Z_1,\dots,Z_{j-1})\to E_{j-1}$
  with $Z_i\mapsto z_i$.

Inductive step:
- Let $\mu_j\in E_{j-1}[x]$ be the minimal polynomial of $z_j$, and $\tilde\mu_j=\mathrm{ev}_{j-1}^{-1}(\mu_j)\in\mathcal E_{j-1}[x]$.
- $\operatorname{disc}\tilde\mu_j\neq0$ in $\mathcal E_{j-1}$, and $\mathrm{ev}_{j-1}$ is injective. So the evaluated discriminant
  $\operatorname{disc}\mu_j$ is a nonzero number, and $z_j$ is a simple real root of $\mu_j$.
- The coefficients of $\tilde\mu_j$ are real-analytic germs that are real on real points. By the implicit function
  theorem there is a unique real-analytic germ $Z_j$ with $\tilde\mu_j(Z_j)=0$ and $Z_j(c^0)=z_j$.
- Evaluation maps $\mathcal E_j=\mathcal E_{j-1}[Z_j]\cong\mathcal E_{j-1}[x]/(\tilde\mu_j)$ isomorphically onto
  $E_{j-1}[x]/(\mu_j)\cong E_j$.

The step type is preserved:
- $\tilde t_j=\mathrm{ev}^{-1}(t_j)$ is again a trinomial, resp. of degree $\le8$, resp. a member of the same engine family,
  with coefficients in $\mathcal E_{j-1}$.
- Galois groups over $\mathcal E_{j-1}$ and over $E_{j-1}$ agree, because the field isomorphism extends to algebraic
  closures. So solvable steps stay solvable.

Finally, $\Theta:=$ the germ corresponding to $\theta$ satisfies $f_c(\Theta)=0$, since that holds after the isomorphic
evaluation. Choose $U$ inside the common domain of all germs, small enough that every chosen root stays simple and real. $\square$

**Remarks.**
- The only input is that a real root chosen at a generic point persists, real and simple, on a neighbourhood. In the
  language of `Wall-A5.md`, the ordering of $F_0(c^0)$ induced from $\mathbb R$ is **not isolated** in the space of
  orderings: every real step at it is real at all nearby orderings. For a number field each ordering is isolated, and
  nothing of this kind happens. This is the mechanism that the rest of the note exploits.
- Theorem 1 is the transcendence-degree-$n$ analogue of `Wall-L1.md` Theorem A (specialisation), run in the *opposite*
  direction. Theorem A goes from a function-field tower to a special point. Theorem 1 goes from a *generic* point to a
  function-field tower, and generic points carry no exceptional set.
- The converse holds too: a real $\mathcal T$-tower over $F_0(c)$ valid near a generic $c^0$ evaluates to a tower over
  $F_0(c^0)$. So, for generic $c^0$, "$\mathcal T(F_0(c^0))$ contains a real root of $f_{c^0}$" $\iff$ "an L0 construction
  exists on some open set containing $c^0$".

---

## 2. Corollary 2 (resolvent degree) `[proof-review]`

**Corollary 2.** Under the hypothesis of Theorem 1:
- for $\mathcal T_M$: $\mathrm{RD}(n)\le1$;
- for $\mathcal T_{M_8}$: $\mathrm{RD}(n)\le\max(1,\mathrm{RD}(8))\le4$;
- for $\mathcal T_{P,\rm alg}$: $\mathrm{RD}(n)\le\max(4,m)$.

*Proof.* The germs $Z_j$ generate a tower $\mathbb C(c)\subset\mathbb C(c)(Z_1)\subset\dots$ over $\mathbb C(c)$, inside the
field of meromorphic germs at $c^0$, and the last field contains a root $\Theta$ of the generic $f_c$. RD of a tower is
at most the maximum over its steps (Farb–Wolfson; this is the argument of `C1.md` §5). The steps contribute:
- **Trinomial step.** Adjoin $\lambda$ with $\lambda^{n-1}=a$ (a radical step, RD $\le1$). The step is then pulled back
  from $y^n+y+u$ with $u=b/\lambda^n$, a 1-parameter family, so RD $\le1$.
- **Solvable step.** It lies in a solvable Galois closure: roots of unity, then cyclic Kummer steps, each of RD $\le1$.
- **Degree-$\le8$ step.** RD $\le\mathrm{RD}(8)\le4$ (Hilbert; `G1.md` row "Hamilton 1836", `C1.md` §5).
- **Engine step.** RD $\le m$ (`C1.md` §5).

$\mathbb C(c)(\Theta)$ is the generic degree-$n$ root field, so $\mathrm{RD}(n)$ is bounded by the maximum. $\square$

---

## 3. Theorem 3 (the meta-wall reaches L2) `[proof-review]`, conditional where stated

**Theorem 3.** Let $n_0(\mathcal T)$ be the least $n$ with $\mathrm{RD}(n)>1$ (for $\mathcal T_M$), resp. $\mathrm{RD}(n)>4$ (for
$\mathcal T_{M_8}$), resp. $\mathrm{RD}(n)>\max(4,m)$ (for $\mathcal T_{P,\rm alg}$), if such $n$ exists.
1. *(unconditional)* If, for some $F_0\subseteq\mathbb R_{\rm alg}$, $\mathcal T(F_0(c^0))$ is real closed for one generic
   $c^0\in\mathbb R^n$ at which $f_{c^0}$ has a real root, then $n<n_0(\mathcal T)$. In particular, if the wall holds over
   $F_0(c^0)$ for generic points of every dimension, then $\mathrm{RD}(n)\le1$ for all $n$ (resp. $\le4$, $\le\max(4,m)$).
2. *(conditional on $n_0$ existing)* For every $F_0\subseteq\mathbb R_{\rm alg}$, **including $F_0=\mathbb R_{\rm alg}$**, and
   every generic $c^0\in\mathbb R^{n_0}$ at which $f_{c^0}$ has a real root, $\mathcal T(F_0(c^0))$ is **not** real closed.
   So, conditionally, there are countable archimedean fields containing $L$ (indeed containing $\mathbb R_{\rm alg}$) that
   are closed under every step of $\mathcal T$ and are not real closed.

*Proof.* (1) is Theorem 1 plus Corollary 2, applied to a real root of $f_{c^0}$, which lies in $\mathcal T(F_0(c^0))$ if
that field is real closed. (2) is the contrapositive of (1). $\square$

*On the condition.* $n_0(\mathcal T_M)$ exists iff $\mathrm{RD}(n)>1$ for some $n$. Hilbert's sextic conjecture $\mathrm{RD}(6)=2$
would give $n_0=6$. No $n$ with $\mathrm{RD}(n)>1$ is known (`C1.md` §5, `G1.md`), so part (2) is `[conditional]` on the
Hilbert/Segre expectation that $\mathrm{RD}(n)$ is unbounded. Part (1) is unconditional.

### 3.1 What this excludes

Call an argument **base-agnostic** if it would prove "$\mathcal T(k)$ is real closed" for every $k$ in a class that
contains some $F_0(c^0)$ with $c^0$ generic of dimension $\ge n_0$. By Theorem 3(1), a base-agnostic proof of the wall
proves $\mathrm{RD}(n)\le1$ (resp. $\le4$) for every $n$. That is at least as hard as a major advance on Hilbert's 13th
problem, and false under the RD conjecture. The following are base-agnostic, so **each is insufficient on its own**:
- arguments from the closure axioms alone, i.e. valid in every ordered field closed under $\mathcal T$, including all
  first-order arguments. Real algebraic geometry over real closed fields with Tarski transfer is first-order;
- arguments that use only that $k\subseteq\mathbb R$ is archimedean, countable, contains $L$, or is Hilbertian;
- Mordell-type finiteness (Faltings holds over finitely generated fields of characteristic 0, so it does not distinguish
  $\mathbb Q$ from $\mathbb Q(c^0)$; `[cited from memory]`);
- the whole Level-1 apparatus: `Wall-L1.md` Theorems A and D, `Wall-A5.md` Theorem C and C1. These hold over any $F$.
  This explains, after the fact, why L1 reduced to W3 (`Wall-A5.md` C2). The only base-specific input left there is
  "$W_\sigma(y)$ has an $F$-point", and Theorem 3 says that some input of that kind is unavoidable;
- a PRC-type density argument that does not use number-field arithmetic. Conditionally, $\mathcal T(F_0(c^0))$ is
  closed under $\mathcal T$ but not PRC, since a field closed under real trinomial roots is PRC iff it is real closed
  (S98.3; the proof there is stated for subfields of $\mathbb R_{\rm alg}$, and the extension to $\mathcal T(F_0(c^0))$
  is `[unchecked]`).

**Not excluded.** These are inputs that fail for $F_0(c^0)$:
- (a) **Finitely many orderings of each finitely generated subfield** (isolated real places), and weak approximation at
  them. This is exactly what Theorem 1 uses in reverse: at a non-isolated ordering, reality spreads to an open set.
- (b) **Belyi's theorem** (S104.1): curves over $\bar{\mathbb Q}$ are 3-point covers. This feeds the dessin form of the
  wall (`PLAN-wall.md` §1.2), so **that normal form survives**.
- (c) **Global-field existence theorems**: Rumely, Moret-Bailly, and Pop's "$\mathbb Q^{\rm tr}$ is PRC". These are stated
  for global fields. Whether any version holds for finitely generated fields of positive transcendence degree is
  `[unchecked]`; if one does, Theorem 3 says it cannot apply to the field closed under $\mathcal T$.
- Heights: Northcott-type finiteness has analogues over finitely generated fields (Moriwaki; `[cited from memory]`), so
  heights alone are probably not distinguishing.

### 3.2 The ladder, corrected (`PLAN-wall.md` §2.2)

- **L0** (uniform over moduli): excluded conditionally (S101.3).
- **L1** (uniform along one curve): RD says nothing, since the transcendence degree is 1. It reduces to W3 (`Wall-A5.md`).
- **L2** (pointwise) **splits**:
  - **L2-agnostic**, proofs that would also work over transcendental bases: equal to L0 locally by Theorem 1, so
    excluded conditionally;
  - **L2-arithmetic**, proofs that use (a), (b), (c) or another number-field-specific input: the only class left.
    Pop's theorem is the model case.

Multi-parameter variants of earlier nodes are affected as well. $A_\mathbb R$ or **H** at generic points of dimension
$\ge n_0$ (germ completeness of $\mathcal T$ at a transcendental point of $\mathbb R^{n}$) are false conditionally, by
Theorem 3(2). The one-variable nodes of `Wall-L1.md` ($A_\mathbb C$, $A_\mathbb R$, **H**$(F)$) are untouched.

### 3.3 Disproof side (`PLAN-wall.md` §3 C)

RD is the only known invariant that can obstruct membership in a closure under $\mathcal T$ over function fields. It
**vanishes identically on number fields**: over $\mathbb C$ a finite extension of number fields splits, so its RD is 0.
So RD cannot disprove the wall either. This adds RD to the list of invariants that S98 shows are void on fields
containing $L$. It is the first entry on that list that is non-void in positive transcendence degree.

---

## 4. Sanity checks against known cases `[proof-review]`

- **Chebyshev and quintics.** The Chebyshev closure is uniform for all quintics (`FRONT` §2.1, Codex S02), and
  $\mathrm{RD}(5)=1$. No conflict.
- **Real radicals.** For the real radical closure, the analogue of Theorem 3(2) holds **unconditionally** at $n=3$. At a
  generic point with three real roots, the root of the generic cubic is not a real radical over $\mathbb Q(c^0)$
  (casus irreducibilis; Isaacs-type argument, sketched in §5). Over $\mathbb C$, by contrast, the cubic is solvable. So
  real obstructions to uniform constructions can exist where complex RD says nothing. This motivates N1.
- **Prediction check.** Theorem 3 predicts that every base-agnostic attempt in the ledger ends at an arithmetic residue.
  This holds for Level 1 (`Wall-A5.md` C2), for the "uniform in $K$" B1/B3 programme (`C1.md` §5), and for decisive
  curves (Faltings finiteness over a fixed field, `decisive-parameters.md`). I found no ledger route that claimed
  base-agnostic progress past such a residue.

---

## 5. New node N1: a real casus irreducibilis for trinomials over function fields (attempt and break point)

**N1.** For some $n$, the real root of the generic polynomial at a generic point of its totally real region is **not** in
$\mathcal T_M(\mathbb R_{\rm alg}(c^0))$. The first case is $n=5$: totally real quintics, where complex RD is 1 and Bring–Jerrard
is blocked over $\mathbb R$ because $\operatorname{Tr}y^2>0$.
- *If N1 holds:* Theorem 3(2) becomes unconditional for $M$. Then **every proof of MO 518307 must be L2-arithmetic**. This
  is an unconditional no-go theorem for all base-agnostic methods.
- *If N1 fails at $n=5$:* there is a local L0 construction for totally real quintics with real algebraic constants
  (Theorem 1 converse, with Tarski for the constants). By Theorem A, every totally real quintic over $L$ with
  coefficients in the open set $U$ lies in $M$, **provided** the tower's constants descend to $M$. That is a single
  point on one fixed data variety (A4), not one point per field. This would be the first uniform positive result on M's
  first open case.

Either outcome changes the wall map. N1 is a statement about a whole class of proofs; it does not single out a degree
as a target.

**Attempt (the Isaacs argument transposed).** The model proof for radicals runs as follows.
- Let $N\subset\mathbb R$ be the splitting field of $f$ over $E$, which is real when $f$ is totally real. Take the first
  step $E\subset E(z)$ of the tower after which $f$ becomes reducible.
- Then $E':=E(z)\cap NE\neq E$, and $E'/E$ has a **real Galois closure**, because it lies in $NE\subset\mathbb R$.
- For a radical step of odd prime degree $p$, $E'=E(z)$. The Galois closure contains $z\zeta_p\notin\mathbb R$, a
  contradiction.

For a trinomial step the same reduction gives:

> **(N1-red)** $E\subsetneq E'\subseteq E(z)$, where $z$ is a real root of a trinomial over $E$ and $E'/E$ has real Galois
> closure.

Then a trinomial has at most 3 real roots, so:
- if $E'=E(z)$, then $[E(z):E]\le3$. That case is harmless, because cubics are trinomials;
- so the obstruction must come from a **proper** subfield $E'$ of a trinomial root field whose conjugates are all real.
  For a degree-$N$ trinomial with a degree-5 subfield $E'$, this is exactly the block decomposition
  $X^N+aX+b=h(X)\,N_{E'/E}(g(X))$ of `decisive-curves.md`, with the sign condition there.

So (N1-red) shows that **the real casus-irreducibilis argument stops exactly at the decisive curves**. The radical
argument works because a radical root field has *no* proper subfield with real Galois closure. A trinomial root field
can have one, namely when its parameters are a point on a decisive curve.

**Break point.** N1 needs an invariant of real fields that does not grow along real $\mathcal T_M$-steps and that is
nonzero for the generic totally real quintic over $\mathbb R_{\rm alg}(c)$. Over a function field the decisive curve is a
family of curves of genus $\ge13\,225$ and gonality $\ge630$ (`decisive-curves.md`, at one fibre). The tools that bound
points of such families, namely degree-of-point bounds from gonality and Mordell over function fields, apply only to
extensions of **bounded** degree or to a **fixed** field. A tower is unbounded in both respects. Concretely, N1 needs a
statement of this form:

> *(N1-key)* For a non-isotrivial family $\mathcal C\to B$ of decisive curves over a real base, no point of $\mathcal C$
> over any field in $\mathcal T_M(\mathbb R_{\rm alg}(B))$ is sign-admissible.

This is again W3, but over a function field with real closed constants. There, the geometric tools (monodromy, RD,
Hodge theory of the family) exist, whereas over number fields they are void. This is the precise sense in which N1 is
more tractable than the wall, and the reason it is worth a session. No proof of (N1-key) is attempted here.

---

## 6. Status changes

| Node | Before | After |
| --- | --- | --- |
| §2.1 row "S101.3 / RD" | scope: constructions uniform over moduli; "does not rule out pointwise constructions" | scope extended `[proof-review]`, conditional on RD unbounded: it rules out every **base-agnostic** proof, i.e. every proof that also applies to $F_0(c^0)$ with $c^0$ generic of dimension $\ge n_0$, including first-order proofs from the closure axioms (Thm 1, Thm 3) |
| Ladder L2 | one class, "needs new arithmetic input" (heuristic) | split into L2-agnostic (= L0 locally, excluded conditionally) and L2-arithmetic (must use (a) isolated orderings, (b) Belyi, (c) global-field existence, or another number-field input) |
| Wall over transcendental bases | not on the map | false conditionally for generic bases of dimension $\ge n_0$, even over $\mathbb R_{\rm alg}$ (Thm 3(2)) |
| Multi-variable $A_\mathbb R$ / **H** at generic points of dimension $\ge n_0$ | implicit | false conditionally; the one-variable nodes are unchanged |
| Disproof side | soft invariants void (S98) | RD added: it vanishes on number fields, so it cannot disprove |
| **N1** (new) | — | open; reduced to (N1-key), the decisive curves over real function fields. If N1 holds, "arithmetic is necessary" becomes unconditional for $M$ |

**Next.**
1. **N1-key**, attempted with function-field tools: the monodromy of the decisive-curve family over the quintic moduli,
   and whether some invariant (e.g. a real-monodromy or Hodge-theoretic one) is preserved along real $\mathcal T_M$
   steps. A uniform statement; it settles a node either way.
2. **L2-arithmetic inventory:** state the strongest known form of (c) (Moret-Bailly / Pop) in the shape that a
   closure under $\mathcal T$ could use, and check against Theorem 3 that it fails for $F_0(c^0)$. That failure is a
   necessary condition for usefulness. This replaces B1 as the arithmetic workstream: B1 dissected the proof, and this
   item asks which *property* of the base the proof consumes.
3. Do **not** search for towers of particular quintics, and do not test RD lower bounds numerically.

## Not checked / caveats

- Farb–Wolfson's "RD of a tower $\le$ max of steps" and $\mathrm{RD}(8)\le4$ are used as in `C1.md` §5. They were not
  re-derived here.
- The extension of S98.3 (closed under real trinomial roots and PRC $\Rightarrow$ real closed) from subfields of
  $\mathbb R_{\rm alg}$ to $\mathcal T(F_0(c^0))$ is `[unchecked]`. It is used only in a remark (§3.1).
- Faltings over finitely generated fields, Moriwaki heights, and the global-field restriction of Rumely and Moret-Bailly
  are `[cited from memory]`.
- The real-radical illustration in §4 uses the Isaacs-type argument sketched in §5. It needs $\zeta_p\notin\mathbb R$ for
  odd $p$ and that a prime-degree extension meeting a Galois extension nontrivially lies in it. Both are standard.
- Literature: one web search ("ordered field closed under real roots of trinomials, not real closed") found no source,
  either for the generic-point transfer or for the question.
