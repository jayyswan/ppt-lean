# Front 4: All-Degree Frontier — Trinomial Closure, PRC, Auxiliaries & Unbounded Towers

**Status:** **Highest-priority strategic front** (Jason's Dec 12 direction in Codex turn [171]: prioritize all-degree methods / unrestricted trinomials rather than spending all budget on degree-9-specific tricks that break above degree 10).

**Three nested questions:**
- **(Q1) $M = \mathbb{R}_{\mathrm{alg}}$?** (MO 518307: closure of $L = \mathbb{R} \cap \mathbb{Q}^{\mathrm{solv}}$ under real roots of $x^n + ax + b$).
- **(Q2) $M_8 = \mathbb{R}_{\mathrm{alg}}$?** ($M$ + real roots of all degree-$\le 8$ polynomials).
- **(Q3) $P = \mathbb{R}_{\mathrm{alg}}$?** (Full PowerPoint toolkit of `Pptc/Defs.lean`).

---

## 1. Equivalent Forms of Real Closedness (The Frontier Ladder)

Every one of these is **equivalent** to real closedness of $P$ (and the starred ones hold for $M$ and $M_8$ too, using only `F1` + `F2` trinomials!):

1. **`(MS-tr)`:** $\mathbb{Q}^{\mathrm{tr}} \subseteq P$ (`S81.1`, audited confirmed `S92.1`; `S92.2` proves $(B) \Rightarrow (A)$ using only `F1, F2` `*`).
2. **`(MS-2)`:** Every polynomial over $P$ of degree $n \ge 10$ with $r = 1$ ($n$ odd) or $r = 2$ ($n$ even) real roots has its real roots in $P$ (`S91.1`, audited confirmed `S107.1`). *Price:* degree doubling — degree $2m$ at $r = 2$ contains all of degree $m$ (`S91.3`), so degree 18 contains every open nonic case.
3. **`(MS-C)` $\iff$ PRC:** Every geometrically integral curve over $F$ with a smooth real point has an $F$-point (`S91.2`, audited confirmed `S107.1`; uses only `F1, F2` `*`). **For any $F \subset \mathbb{R}_{\mathrm{alg}}$ closed under real trinomial roots: $F$ is real closed $\iff$ $F$ is PRC** (`S98.3`, audited `S121.5`).
4. **`(MS-Sym)`:** $F$ absorbs real roots of every degree-$d \ge d_0$ polynomial with group $S_d$ over a number field inside $F$ (`S98.3`, `*`; also Codex S02 equivalence: $S_N$ with $r = 2$ or $r = N$, $N = k!$ suffices).
5. **`(RG_S)`:** $P$ has no real Galois $S$-extension for any nonabelian simple $S$ with $m(S) \ge 9$ (`S82.1`, audited confirmed `S97.1`).
6. **`(MS-43′)`:** Every twisted Chebyshev moment surface $M_{n,K}$ has a $P$-point with a real conjugate in $[-1,1]$ (`S43.1` → corrected `S43.1′` in `S102.1`; automatic for $r \ge 5$, `S102.2`).
7. **Affine quadratic systems `P_k` (`real-points.md` Thm B `[proof-review]`):** $M = \mathbb{R}_{\mathrm{alg}} \iff P_k$ for all $k$ (density of $M$-points on geometrically integral curves cut by $k$ quadrics in $k+1$ vars with a singular homogenized member). **$P_1, P_2, P_3$ are proved unconditionally over $M$**; an explicit quintic target becomes **34 quadrics in 35 variables** (`trace_quadrics.py`, `quadrics.json`).
8. **Taylor's question ($S = \{\infty\}$):** $\mathbb{Q}^{\mathrm{tr}} \cap \mathbb{Q}^{\mathrm{solv}}$ is PRC $\implies$ `(SR)` $\implies$ $M = M_8 = P = \mathbb{R}_{\mathrm{alg}}$ (strictly stronger than our goal; Lean conditional implication proved in `Pptc/Taylor/Statement.lean` `[Lean]`).

**Why a disproof is hard (`S98` Route 5 + Landscape §3):**
- For full $P$ (which contains $\exp, \log, \text{trig}$), an unconditional disproof requires Schanuel-strength transcendence (not known even for $S_5$ quintics, Chow 1999).
- For purely algebraic closures ($M, M_8$, algebraic-$P$), **all soft invariants are void**: local, archimedean, height, cohomological (`vcd ≤ 1`), real-root-count, and composition-factor invariants fail (`S98.1`–`S98.2`, Landscape §3). A disproof of $M_8$/algebraic-$P$ must exhibit **non-density of points on a curve of genus $\ge 6$ and $P$-gonality $\ge 9$** (or for $M$, e.g. the genus-5 Humbert exception below!).

---

## 2. Settled Positive & Negative Landmarks (Codex Dec 11–13 + Claude S85–S115)

### 2.1 Settled on $M$ (MO 518307) & $T$ (MO 214693)
- **Every irreducible quintic over $M$ is totally real** `[proof-review]` (Codex S02, `real-points.md` §2): 1-real-root quintics close by Bring–Jerrard over $L$; **3-real-root quintics** close over $L$ via the conjugate-pair secant trick on the twisted Bring curve (residual binary sextic $= g_2 g_4$). First open case of $M$ is **totally real $S_5$ quintics**.
- **Chebyshev closure covers ALL quintics** `[proof-review]` (Codex S02): positive-definite 2-plane in $V$ kills $p_3$ by a binary cubic, scaling $p_2 = 5/2$ gives $T_5(X) + a T_1(X) + c$.
- **MO 214693 answered NEGATIVELY** `[proof-review][exact]` (`trinomial-ramification.md`, `trinomial-rounds.md`, `check.py`):
  - For odd $p$ and finite $K/\mathbb{Q}_p$, wild inertia of any trinomial $AX^n + BX^r + C$ has derived length $\le 6$ ($\le 4$ if $\gcd(n,r) = 1$; refined to exponent $\mid p$ on coprime roots).
  - **Explicit witness:** $\alpha$ the unique real root of $X^{27} + 2X^9 - 1$, $\beta = (1 + \alpha)^{1/3}$ (degree 81) satisfies **$\beta \notin T$** (field of all complex roots of all rational trinomials), requiring exactly 2 rounds! *(Since $\beta \in L$, this does NOT settle MO 518307.)*
  - **Strict round hierarchy:** $T_0 = \mathbb{Q} \subsetneq T_1 \subsetneq T_2 \subsetneq \dots$ strictly at every step, real or complex, even for $r = 1$ only.
- **Genus 2–5 real-point density over $M$** `[proof-review]` (`real-points.md` Thm A): Smooth geometrically integral curves of genus $2, 3, 4, 5$ over $M$ have dense $M$-points in $C(\mathbb{R})$, **with ONE explicit genus-5 exception** (Humbert curve: five transitively conjugate real lines in $\det(\text{net}) = 0$, i.e. $x^2 \in u\langle 1, \theta\rangle_M$ for totally real quintic $K = M(\theta)$). **Test question:** does $u(s-\theta) \in M^\times K^{\times 2}$ have a solution $s \in M$ in an interval of uniform sign? A single negative instance disproves $M = \mathbb{R}_{\mathrm{alg}}$!
- **Genus 0, 2–5, non-bielliptic 6 over $P$ (`S85.2`):** Dense $P$-points via fact 3. **Genus 1 (`G1`, `S86`, `S112`–`S115`):** Closed as a main line at `S116`! `(G1)` reduces to `(T)` (real $\ell$-torsion for $\ell \ge 11$, test curve $\Phi_{11}(X, 6912/31)$, `PGL(2,11)`) or `(A)`; solvable-point side (`Çiperiani–Wiles`, `S115.2`) gives unconditional dense $P$-points on semistable/rank-$\le 1$ $\mathrm{Sha}(E/\mathbb{Q})$ curves, *but* `S115.7` showed all points produced lie in $L$ (no new numbers enter $P$).

### 2.2 Independent Auxiliaries & the PRC Enlarged Field $U$ (`independent-auxiliaries.md`, `sparse-degrees.md`)
- **One independent field $F$ (`independent-auxiliaries.md` §5 `[proof-review]`):** There exists a single field $F \subset \mathbb{R}_{\mathrm{alg}}$ with $F \cap \mathbb{Q}^{\mathrm{tr}} = \mathbb{Q}$ and $(LF)_{\le k} \cap \mathbb{Q}^{\mathrm{tr}} = L_{\le k} \cap \mathbb{Q}^{\mathrm{tr}}$ for **every** $k \ge 2$ (adding $F$ does *nothing* to the totally real part even under octics!), yet **one single real trinomial** $Z^{2m} - tZ + t$ with $t \in F$ produces every real algebraic number!
- **Free auxiliary degrees AND signatures (`sparse-degrees.md`; §§2–5 `[proof-audited]` 2026-12-15 in `notes/algebraic/Audit-sparse-degrees.md`, the $U$ bullet below still `[proof-review]`):** For **any** unbounded degree set $\mathcal{N}$ (e.g., arbitrarily sparse odd primes) and **any** admissible signature $r_n \equiv n \pmod 2$ (e.g., unique real root $r_n = 1$) and even prescribed open root configuration, one can pick at most one $S_n$ auxiliary per degree with jointly linearly disjoint splitting fields such that:
  - One real root of each + $L$ + square roots + trinomials $X^{2p} - uX + u$ ($p$ odd prime, two real roots) generate **all of $\mathbb{R}_{\mathrm{alg}}$**.
  - Before the trinomials, the relative real solvable closure $U$ of the chosen 1-real-root auxiliaries is **PRC**, yet its totally real elements are **strictly $L \cap \mathbb{Q}^{\mathrm{tr}}$**!
- **Exact remaining gap:** Obtaining suitable auxiliary roots using only permitted operations ($M / M_8 / P$). An open box of root configurations near a trinomial does *not* hit the exact trinomial locus.

### 2.3 Exact-Cost Inverse Trees & Complete Orderings (`inverse-trees.md`, `orderings.md`, `unbounded.md`)
- **Inverse trees (`inverse-trees.md` `[proof-review][exact]`):** Explicit depth-$m$ trees $g^{(m)}(X) = 2/67$ (in $M$, $3^m$ real roots) and $f^{(m)}(X) = 1036/229$ (in $P$, all $9^m$ roots real, iterated $A_9$-wreath product). Even allowing **all polynomials of degrees 9–80** as 1 counted step (with degree $\le 8$ free), one leaf costs **exactly $m$** sequential steps and all real leaves cost $(3^m-1)/2$ or $(9^m-1)/8$. For $f$, unrestricted trinomial exponents satisfy $\sum \max(0, \lfloor\log_9(n_j/2)\rfloor) \ge N$, so **octics + all trinomials of exponent $\le 17$ miss every leaf of $f$** (even though all leaves lie in $P$).
- **Complete orderings (`orderings.md` `[proof-review][exact]`):** Over $M_8$, complete orderings are dense for trinomial signatures $(13,3), (12,2), (11,1), (11,3)$; pointwise degree-72 family at $q = 31/63$ has 14 real roots, full wreath group $S_9^8 \rtimes S_8$, **unreachable by octics alone**, solved by 1 octic + 1 degree-13 trinomial. *(Gap: split conjugation action only, not twisted target embedding action.)*
- **Exponent gap (`unbounded.md` `[proof-review]`):** For $n = 3p$ ($p > 8$ prime), degree $m = n - 2$ residual $S_m$ family solved by exponent $n$ cannot be reached over $\overline{\mathbb{Q}}(t)$ or a fixed finite solvable $K$ unramified at $p$ using octics + any single exponent $e < n$ (inseparable residue / $v(d) = 1/p$). *(Does not survive base change to $L$, which contains $p^{1/p}$.)*

---

## 3. Structural Obstructions on Restricted Towers & Decisive Curves

All of these are **necessary conditions on restricted towers or map families** — none rules out unrestricted $L / M / M_8 / P$:

1. **Decisive curves $C_K$ (`decisive-curves.md` `[proof-review][exact]`):**
   - **Important correction:** First *group drop* $\ne$ first *acquisition of a root* ($A_5$ has a transitive dihedral subgroup of order 10 giving a degree-6 field without a quintic root!).
   - Reaching a totally real $S_m$ target ($m = 5$ for $M$, $m = 9$ for $M_8$) requires a **sign-admissible** point on a labelled-block curve $X^n + aX + b = h(X) N_{K/F} g(X)$ ($n \ge 2m$).
   - Explicit quintic $f = Y^5 - 7Y^3 - 2Y^2 + 8Y - 1$ ($\operatorname{disc} = 24217 = 61 \cdot 397$): labelled-pair twist $C_K$ has degree $113\,400$, genus **$13\,225$**, **12 real circles** (for $m = 9$: genus $2.23\times 10^{12}$, $20\,160$ circles).
   - **Gonality obstruction:** Even unlabelled moving block families have gonality $\ge 6$; labelled $C_K$ has gonality **$\ge 630$** ($m=5$) and **$\ge 2.04 \times 10^{10}$** ($m=9$). Rational/elliptic moving families are **excluded**.
   - **Map obstruction:** Any nonconstant map $X_N \to C_K$ over a field $F'$ whose normal closure misses $E$ forces **$24217 \mid N(N-1)$** (killing all $N < 794$!). Any **fixed finite menu** of smooth projective source curves over $\mathbb{Q}$ fails for some target (inertia at a target-chosen Eisenstein prime).
2. **Finiteness vs local insufficiency (`decisive-parameters.md`, `local-tests.md` `[proof-review]`):**
   - For fixed $K$ whose normal closure misses $E$ and fixed $n$, $\{t \in K^\times : E \subseteq \mathrm{Spl}_K(Z^n - tZ + t)\}$ is **finite** (Faltings on $X/D$, `g(X/D) ≥ 2`).
   - Counterweight: one finite real solvable $K \subset L$ satisfies **every** local completion test for the degree-$2d$ encoding simultaneously, and any finite list of places is met by infinitely many $c \in K$ whose splitting field still misses $E$. **Local tests alone can never decide MO 518307.**
3. **Global height / 5-prime / $Q_8$ obstructions (`parameter-obstructions.md`, `five-prime-obstruction.md` `[proof-review][exact]`):**
   - Unrestricted $n, D$, tower length: $\prod_p p^{D - \lfloor D/e_p\rfloor} \mid \Delta_K A_0 A_D$. Bounded height + root discriminant (or fixed prime support) reaches only finitely many $S_m$ fields.
   - Explicit quintic $X^5 - 215X^4 - 6880X^3 + 52890X^2 + 105780X - 52890$: for nilpotent/abelian parameter normal closure (barring $S_3$/$F_{20}$ sections or full $S_4$ at 2), every decisive step satisfies **$n \ge 36$**, $15 \mid n(n-1)$, and $[4 \mid N \text{ or } (6 \mid N \wedge 12 \mid r)]$ (the last small case $n = r = 25$ killed by free $Q_8$ action on $\mathbb{F}_5^2 \setminus \{0\}$!). Unconditionally at $n = 10, 11$: $3 \mid e(w/p)$ for $p \in \{2, 41\}$.
4. **Trace-killing ladder (`local-traces`, `six-traces`, `seven-traces`, `quartic-descent`, `arbitrary-traces`):**
   - Removes 4 traces locally at any prescribed trinomial ($n \ge 9$, sextics or $M$ with $s \ge 7$); 6 traces in a chosen quadratic extension ($d \ge 9$, quartics suffice for totally real!); 7 traces ($d \ge 14$ totally real via 7-dim pencil + $S_6$ outer automorphism); any fixed $k$ traces for $n \ge N_0(k)$.
   - **Crucial self-correction (`arbitrary-traces.md` top):** Fixed-$k$ trace vanishing already holds over **$L$** via binomial recursion, and $k = n - 2$ violates the dimension rule. **Do not pursue fixed-$k$ vanishing or open boxes on their own** — they cannot distinguish $M$ from $L$.
5. **Claude all-degree route closures (`S95`–`S111`):** Graded/Kummer algebras descend (`S95.2`), Moret-Bailly realisation varieties carry $K \equiv \pi^*\mathcal{O}(2g-2)$ (`S96`), Belyi/3-point covers are W3 (`S104`), trinomial incidence $I_{C,n,m}$ has ample $K$ over $\mathcal{G}_C$ (`S109`), $2\cos(2\pi/23)$ in $T$ lands on a genus-$10^{17}$ curve (`S110`, while $x^6 + 49x - 49$ carries $2\cos(2\pi/7)$), offset towers have generic group $S_D$ and stay W1 (`S111`), `P2prime` solvable base change cannot clear infinite-order f-ab classes, `P5prime` Rumely–Moret-Bailly cannot steer sparse shapes for $N \ge 5$, `F2` non-arithmetic triangle groups kill Hecke families for $d \ge 7$.

---

## 4. Immediate Next Actions (Top Priority)

0. **Next session: `notes/algebraic/PLAN-wall.md` (written 2026-12-17).**
   - *Meta-wall audit:* no theorem in the ledger rules out a proof that is uniform along one curve (Level 1), or a pointwise arithmetic proof. The RD obstruction covers only constructions uniform over moduli, and even then it is conditional. (Extended 2026-12-18 by `Wall-Arith.md` to every pointwise proof that also works over transcendental bases.)
   - *New normal form `[exact]`:* a trinomial step is a real fibre of the tree dessin $B_n(w)=w(w-1)^{n-1}$. So $M$ is the closure of $L$ under real fibres of one sequence of dessins (`scripts/WALL_shabat_check.py`).
   - *Workstreams:* A0, the specialisation lemma; A1, literature on whether the trinomial closure of $\mathbb C(t)$ is algebraically closed; A2, a Belyi-compatible tower test (finite by Mason–Stothers); A3, the real Level-1 question for totally real quintic families, which is MO 518307's first open case in Level-1 form.
   - **2026-12-18 (`notes/algebraic/Wall-L1.md`):**
     - A0 settled `[proof-review]`: Theorem A, no exceptional set. A tower anchored at the target point is equivalent to the target (Cor. A.3).
     - A1: no source found.
     - $A_\mathbb C\iff\mathbb C(t)^h\subseteq T_\mathbb C$; $A_\mathbb R$ at a point $\iff$ real algebraic power series reachable. Both are "trinomials determine henselianity" for one field.
     - New nodes **H**$(F)$ ($T_{0^+}(F(t))=\mathrm{PS}_{\rm alg}(F)$; $\subseteq$ proved) and **A5 radius**, the break point. **H**$(F)$ + A5 $\Rightarrow$ wall.
     - Merged parallel session: **Theorem D** `[proof-review]`. A tower reaching an $F$-point specialises to a constant tower of the same shape, so families never lower step degrees or depth. Prop. S: $A_\omega(L)\iff$ wall $\wedge$ **H**$(\mathbb R_{\rm alg})$, whereas **H**$(M)$ + A5 stays a genuine route. Tarski makes A4 free from $\mathbb R$ to $\mathbb R_{\rm alg}$. Lemma P checks `[exact]`.
     - Next: A5; B1 if A5 stalls.
   - **2026-12-18 (`notes/algebraic/Wall-A5.md`), A5 recast `[proof-review]`:** the orderings of $F(t)$ over $[a,b]$ form a compact space of cuts, and the set where $y$'s germ is reachable is open. So (Theorem C) "radius" for $y$ $\iff$ finitely many towers cover $[a,b]$ $\iff$ some semialgebraic tower-data set $W_\sigma(y)$ has an $F$-point.
     - C1: over real closed constants, germ completeness **H**$(\mathbb R)$ along $[a,b]$ gives radius by compactness alone. C2: over $F$ the residue is $F$-points on $W_\sigma(y)$, which is W3 made explicit.
     - Verdict: L1 is not an independent route. It is path 1 (§4.4, P-tame maps) applied to tower-data sets, plus **H**$(\mathbb R)$ for nonemptiness. **H** is off the critical path. B1 already exists (`P5prime.md`, §4.2).
     - Open uniform question: is there a type of family through every target whose $W_\sigma(y)$ contains an $F$-rational curve meeting its valid region? A negative answer for a class of families would be a no-go for L1 with that scope.
   - **2026-12-18 (`notes/algebraic/Wall-Arith.md`), arithmetic necessity `[proof-review]`:**
     - Theorem 1, generic-point transfer: for $c^0\in\mathbb R^n$ algebraically independent, a real root of $f_{c^0}$ in $\mathcal T(F_0(c^0))$ is a real tower over $F_0(c)$ valid near $c^0$, i.e. local L0.
     - Theorem 3: the wall over $F_0(c^0)$ implies $\mathrm{RD}(n)\le1$ ($M$), resp. $\le4$ ($M_8$). Conditionally on RD unbounded, $\mathcal T(F_0(c^0))$ is not real closed, even for $F_0=\mathbb R_{\rm alg}$, and every base-agnostic proof is excluded: first-order proofs from the closure axioms, archimedean or density arguments, and the whole L1 apparatus.
     - L2 splits into agnostic (excluded conditionally) and arithmetic (isolated real places, Belyi, global-field existence theorems). RD vanishes on number fields, so it cannot disprove.
     - New node **N1**: a real casus irreducibilis for trinomials over function fields would make this unconditional for $M$. The Isaacs argument transposes and stops exactly at the decisive curves (N1-key). Next: N1-key, or the L2-arithmetic inventory.
   - **2026-12-18 (`notes/algebraic/Wall-Ladder.md`), one-variable completeness is RD-strength `[proof-review]`:**
     - Theorem E: $A_\mathbb C(\mathbb C)$ $\Rightarrow$ RD $\equiv1$, since $\overline{K(c)}\cong\mathbb C$ lets one-variable completeness climb one variable at a time. **H**$(\mathbb R)$, $A_\omega(\mathbb R)$ and (TH) imply it. All are false conditionally. This corrects `Wall-Arith.md` §3.2.
     - With algebraic constants, these nodes are bottom rungs of a ladder whose upper rungs fail conditionally, so their proofs must be arithmetic. No geometric node is left.
     - Theorem L: the wall over a generic base of dim $n$ $\iff$ wall + $n$ one-variable rungs $A^{(j)}$ over archimedean real closed fields of tr.deg $j$. N1 for quintics sits at rungs $\le2$.
     - Next: an unconditional failure of one rung, or Belyi as the input for $A_\mathbb C(\overline{\mathbb Q})$.
   - **2026-12-18 (`notes/algebraic/Wall-Complex.md`), the wall factors into an order-free half and a real-descent half `[proof-review]`:**
     - Theorem C: $M=\mathbb R_{\rm alg}\iff W_\mathbb C\wedge\mathrm{CRT}(M)$, where $W_\mathbb C$ says $T_\mathbb C(\mathbb Q)=\overline{\mathbb Q}$ ($T_\mathbb C$ = iterated closure under all complex trinomial roots) and $\mathrm{CRT}(M)$ says $M(i)$ is closed under complex trinomial roots. The same holds for $M_8$.
     - $W_\mathbb C$ is order-free and necessary for the wall. It is implied by "$\mathbb Q^{\rm solv}$ PAC" (Fried–Jarden 10.16(a)), and $W_\mathbb C\iff\mathbb Q^{\rm tr}\subseteq T_\mathbb C(\mathbb Q)$, via a complex PAC criterion (Thm 1, the analogue of S98.3). It is RD-excluded over generic bases, so it is purely arithmetic. Its first open case is $A_6/S_6$ sextics; degree $\le5$ and $A_5/S_5$ sextics are in.
     - CRT is a single-step closure property and is not excluded by RD or the ladder. $\mathrm{CRT}_{\le4}$ holds. $\mathrm{CRT}_5\Rightarrow$ totally real quintics split (Bring through $F(i)$), and it is strictly finer Galois-theoretically, since $S_5\wr C_2$ has no index-5 subgroup. Base-agnostic $\mathrm{CRT}_5\Rightarrow\neg$N1$_5$.
     - Disproof side: an order-free obstruction ($\alpha\notin T_\mathbb C(\mathbb Q)$) would refute $\mathbb Q^{\rm solv}$ PAC. Under that standard expectation, a disproof must refute $\mathrm{CRT}(M)$.
     - Next: $\mathrm{CRT}_5$ over a generic real closed base (N1 in a form with no Isaacs obstruction at the first step); outreach question "is the iterated complex trinomial closure of $\mathbb Q$ equal to $\overline{\mathbb Q}$?" (Jason's call).

1. ~~**Recover & test the unfinished Codex turn-[179]–[180] thread.**~~ **Done 2026-12-14** (`notes/algebraic/LeadA-sparse-auxiliaries.md`). The three-prime $S_n$ lemma (Newton-polygon $q$-cycle, Eisenstein, slope-$\tfrac12$ transposition) is proved and certified for fixed-coefficient families in infinitely many degrees `[proof-review][exact]`. It **fails the relevance test**: a root of $F(t,t^N)$ is a point of $\{F=0\}$, so obtaining it is `(MS-C)` again. The shapes we can solve carry only curves whose points are already dense. Closed; not a route.
2. ~~**Genus-5 Humbert square-class question over $M$ (`real-points.md` §6).**~~ **Demoted 2026-12-14** (`notes/algebraic/LeadDF-triage.md` §1). Any instance presupposes a totally real quintic outside $M$, so it is not a disproof route. It stays open as an intermediate density question. Its sub-question is whether the Humbert curves of rational $S_5$ quintics have $L$-points.
3. ~~**One totally real $A_9$ or $S_9$ field in $M_8$ alone.**~~ **Triaged 2026-12-15** (`notes/algebraic/LeadB-M8-benchmark.md`). Bound (3) of `decisive-curves.md` at $m=9$ puts every decisive step on $X_n/B$ with $n\ge18$. The cheapest case, $(18,9,2)$, has gonality $\ge 56{,}307$ and genus $6{,}136{,}613$. At $n=18$ it is a trinomial root algebra with a fixed-point-free involution. A rational sieve found nothing, with controls passing `[exact]`. Either direction is `(MS-C)` for $M_8$. Not a work item.
4. ~~**Audit `sparse-degrees.md` §§2–5**~~ **Done 2026-12-15** (`notes/algebraic/Audit-sparse-degrees.md`). Every step re-derived. I found no gap that affects a statement. The Hilbert-square pairing is what makes "index one over $\mathbb{Q}(i)$" enough. Three one-line repairs: smoothness at nonreal support needs the separate generic perturbation; shrinking in §4 may drop the $B(i)$-point; $m \ge e$ suffices in §5. The identities are checked in `scripts/audit_sparse_degrees.wl` `[exact]`. Source §6 ($U$) was not in scope.
5. **Audit `real-points.md` §§2–4** (genus 2–5 density over $M$, Humbert exception) before building further on it. Optionally also `sparse-degrees.md` §6 ($U$ closed under real cyclic steps, $U \cap \mathbb{Q}^{\mathrm{tr}}$).
6. ~~**Ideation: can $M$ or $P$ meet the "trivial class mod $k$-th powers" conditions** (Humbert square class, $A_9\ r=5$ cube class)?~~ **Done 2026-12-15** (`notes/algebraic/Class-conditions-kummer.md`). Both are $F$-points on Kummer–Veronese varieties $x^k\in vF[\theta]_{\le m}$, with $K_X=\pi^*((n(k-1)/k-m-1)H)$. The Humbert condition is exactly two-cover descent on the genus-2 curve $w^2=\pm f(x)$ (Hast 2020). Over $L,M,P$ every admissible class is hit by a degree-2 divisor, since the ambient dP4 has dense points, so the obstruction is $\Theta\cap(c+2J(M))=\varnothing$ `[proof]`. Over $M$, one point gives density through the osculating degree-5 projection; two $S_5$ examples were checked `[numerical]`, conditional on the quintic theorem. The cube class has a general-type ambient ($K=\pi^*3H$), so it is strictly harder. No route; item closed.
