# Front 2 · Nonics over the constructible field (historical, paused)

> **Current status.** [AllDecics](../../../../Pptc/Algebraic/Decic/AllDecics.lean#L39)
> [Lean] covers every signature through degree ten over $P$. This front
> records earlier methods. Its open cases and next steps predate that theorem.
> See [INDEX](../INDEX.md) for the distinct $M$ and $M_8$ questions.

> **Notation (2026-12-22, `AGENTS.md` §2.1):** text dated before 2026-12-22 writes $P$ for $P_{\mathrm{Alg}}$ (the algebraic PowerPoint-constructible numbers) and $P_{\mathrm{all}}$ for $P$ (all `PConstructible` reals). New entries use the new names.

**Scope:** Irreducible degree-9 polynomials with coefficients in $P$ (needed for towers over $P$). By Theorem C (GAP-checked) and `S48` (audited confirmed `S112.4`), the **only** remaining non-totally-real cases over $P$ are **$A_9$ with $r = 5$ ($s = 2$)** and **$S_9$ with $r = 7$ ($s = 1$)**. *(Note: over $\mathbb{Q}$, ALL nonics with any nonreal root are already `[Lean]`-proved in `Pptc/Algebraic/Nonic/NonrealRationalNonics.lean`.)*

---

## 1. Closed: Nonics over $P$ with $r \le 3$ ($s \ge 3$)

- **Status:** **Closed on paper `[proof-audited][interval]`** (`S48.1` + `S48.2`, audited **confirmed** by fresh agent in `S112.4`; `cert48.py` rerun with `mpmath.iv` at 203 bits). Supersedes repo's `THREE-PAIRS` (`T4`, `N1a.md`, `Z8.md`).
- **Mechanism:** Uniform-in-$K$ chain of steps of degree $\le 6$ (and square roots) using lines in $V_3 = \{p_1 = p_2 = p_3 = 0\}$ through a $P$-point (a genus-13 $(2,2,3)$ curve on a quartic del Pezzo; a real $(2,2)$ singular member of its pencil gives a degree-6 $P$-map) to reach $V_4 = \{p_1 = \dots = p_4 = 0\}$, which feeds the `[Lean]` engine $x^9 = \text{quartic}$ (`T1`, `Pptc/Algebraic/Octic/QuarticPowerLaw.lean`).
- **Independent confirmation (Codex `real-octics.md`):** Independently proved 4-trace killing ($p_1 = \dots = p_4 = 0$) in every degree $n \ge 9$ with $r \ge 1, s \ge 3$ over $M_8$ via line on $V_3$ + isotropic plane + degree-8 conic $\cap$ quartic `[proof-review][exact]`.
- **Lean gap:** Not formalized; formalization is parked until there are real research results (`FRONTS/lean-queue.md`).

---

## 2. Open Case A: $A_9$ with $r = 5$ ($s = 2$)

### 2.1 Sharpest Reduction: Totally Real $\mathrm{PSp}_4(3)$ of Degree 27 (`Nonic-five-cubic.md`)
- **Theorem `[proof-review][interval]`** (`notes/algebraic/Nonic-five-cubic.md`, `notes/algebraic/scripts/nonic_five_cubic.py`, Dec 11, 2026):
  If an irreducible nonic over $F$ ($F = P$ or $P_{\mathrm{all}}$) has **exactly five real roots**, then there is a finite Galois extension $E/F$ inside $\mathbb{R}$ with
  $$\mathrm{Gal}(E/F) \simeq \mathrm{PSp}_4(3) = U_4(2), \qquad [E:F] = 25\,920,$$
  realized as the field of the **27 real lines** of a smooth cubic surface $S_{x,L}$ over $F$ (transitive action).
- **Mechanism:** Uses only degree-$\le 8$ closure (`Pptc/Algebraic/AllOctics.lean`) and $T^9 = B(T)$ ($\deg B \le 4$, `T1`). Choose $x = 1 + u$ with $p_1(u) = p_2(u) = p_3(u) = 0$ and $T(1/x) = 9$ (constructed over $F$ via Bézout $\le 6$ + a **quintic** scale step $N'(t)/t^3 = 0$). On $W_x = \{v : T(v) = T(x^2 v) = 0\}$, $B_x(v,v') = T(xvv')$ has signature $(5,4)$ with radical $\langle 1/x - x\rangle$. For a maximal null 4-space $L \subset W_x$, a "good" $F$-line $\langle y, z\rangle$ on $S_{x,L} = \{[v] \in \mathbb{P}(L) : T(v^3) = 0\}$ cuts a smooth conic $p_2 = 0$ in $V_3$ on which $p_4 = 0$ is a binary **octic** with a real root $\implies w \in V_4 \implies$ contradiction.
- **Interval certificate (`nonic_five_cubic.py`, outward rounding $10^{-36}$):** Certifies existence, smoothness (resultant $\in (-0.00831, -0.00830)$), and all 27 lines real (5 sign changes of $12\det H(k)$ on $(-405,-403), (-26.5,-26.3), (-12.1,-12), (-0.97,-0.96), (1.44,1.45)$). By ATLAS maximal subgroups of $W(E_6) = U_4(2).2$ and degree-$\le 8$ closure, $\mathrm{Gal}(E/F) \in \{1, \mathrm{PSp}_4(3)\}$. **Consequence:** Finding *any* single $F$-line on *one* such surface closes $A_9\ r = 5$ completely!
- **Smaller singular-surface target (§5):** Imposing $T(Y^2/x) = T(Y^4/x) = 0$ makes $[Y]$ a singular point of $S_{x,L}$ (splitting the residual $(2,2,3)$ degree-12 system into two **sextics**!). Second Krawczyk certificate passes; **missing step:** an $F$-point $Y$ near that branch on the $(2,2,3,4)$ surface in $\mathbb{P}^6$.
- **Note:** $\mathrm{PSp}_4(3)$ is **distinct** from Claude's 21 simple groups of `S82.4` (it has minimal permutation degree 27).

### 2.1a Line-First Form and the Twisted-Cubic Locus (`Nonic-five-twisted-cubic.md`, 2026-12-15)
- **Line-first form `[proof]`:** the construction above is equivalent to: a line $\mathbb P(M)$ on $X=\{T(v)=T(v^3)=0\}\subset\mathbb P^7$, plus $u$ with $T(uMM)=T(u^2M)=0$ and $81T(u^3)=T(u)^3$. Then $p_3=-\tfrac{T(u)}3 s\,p_2$ on $N=\langle u-T(u)/9, M\rangle$. Over each $M$ there are 12 planes, cut out on $\mathbb P^3$ by a pencil of quadrics $\{T(vu^2)\}_{v\in M}$ and a cubic.
- **No rank-2 member `[proof]`:** every member has rank $\ge3$ ($=3$ iff $T(w^4/v)=0$). The §5 trick (rank 2 gives 6 + 6) has no line-first analogue.
- **Twisted-cubic locus $Z'$ `[proof-review]`:** if the base quartic contains a line, then 12 = 3 + 9 and a cubic gives an $F$-plane. $Z'$ is exactly $V_4=hF[g]_{\le3}$ (extension-field Vosper), and by the residue theorem the cubic on $V_4$ has Waring rank 2. Normal form: $g f_g'(g)\in F^\times K^{\times3}$ plus two trace conditions on the cube root, a Kummer (cube-class) condition.
- **Tests `[numerical]`:** fibre over generic $g$ = **2916** ($=2^2 3^6$, full Bézout; homotopy with 0 failures), monodromy orbit of one solution $\ge 200$. Real-type solutions with good real conics ($p_4$ sign change) **exist** for signature $(5,2)$, so there is no S45.1-type sign obstruction. Verdict: real-feasible, but an $F$-point on a 2916-sheeted cover, which is the same wall as §5 and D3P.
- **Codim-1 leads:** "coplanar four" (12 = 4 + 8 on the base elliptic quartic, a quartic and an octic step) is untested. Eckardt points on $S_{x,L}$ are **done** (§2.1b).

### 2.1b Eckardt Divisor (`Nonic-five-eckardt.md`, 2026-12-15)
- **Mechanism `[proof]`:** an $F$-surface $S_{x,L}$ with a unique Eckardt point has an $F$-line through it (real binary cubic over $F$). This needs no 27 real lines and no $\mathrm{PSp}_4(3)$ argument.
- **Degree `[proof]` + `[numerical]`:** the Eckardt divisor in $\mathbb P^{19}$ has degree 100 (calibrated), with weight 75, so at fixed $x$ it is a surface $D_x\subset\mathbb P^3_{\rm spinor}$ of degree **150**. Along the certificate's spinor line there are exactly 150 distinct nonsingular points. 20 are real, and 15 of those have a good real line.
- **Monodromy:** **$S_{150}$** (transitive, primitive 107-suborbit, 41-cycle, odd element; Jordan).
- **v-first form `[proof]`:** Eckardt at $v$ $\iff$ the pencil $\langle B_x, T(v\,w^2)\rangle$ on a 4-space $U_v$ has a line in its base quartic, the $Z'$ condition again.
- **Verdict:** real-feasible, but an $F$-point is needed on an irreducible degree-150 surface. Same wall.

### 2.2 Other $A_9\ r = 5$ Routes & Scoped Kills
- **Trace-form obstruction on $V_3$-lines (`S45.1` `[proof-review]`):** For $r = 5$ ($s = 2$), $p_4 > 0$ strictly on every real line in $V_3$ (isotropy/radical sign lemma; numerically $\ge 0.12 |y|^4$). **Lines in $V_3$ are dead for $r = 5$.**
- **Conics in $V_3$ (`S45`–`S56`):** Real conics *do* reach $V_4$ when the plane has trace signature $(2,1)$ (`Lemma C`, $\operatorname{Tr}(Q_1 Q_2) < 0$), *but* every natural slice has high degree with full monodromy:
  - Conics through 2 $P$-points of $V_3$: $N = 12$, monodromy $S_{12}$ (`S46`).
  - Conics through $Q \in V_{124}$ (surface $S_Q$): linear/tangent slices $\ge 328, 299, 34$ (`S53`).
  - Twisted cubics through $Q \in V_{124}$ ($T_Q$): 2-point $\ge 246$, tangent $\ge 1920$ (`S54`).
  - Quadrilateral residual conics curve $\Sigma$: natural maps of degrees $65, 65, 166, 230$, irreducible (`S56`); genus uncomputed (Gröbner timed out).
- **Planes & quadric surfaces in $Y_4 = X \cap \{Q_4 = 0\}$ (`S78`–`S80`, audited `S115.5`):** No real genuine planes for $r = 5, 7, 9$ (`S78`–`S79`, the `S78` planes were block planes); clean $P$-quadric surfaces/scrolls of dim $\le 3$ ruled out by component lemma `S80.1` ($A_9$ acts faithfully on no RC variety of dim $\le 3$).
- **Engine O:** Explicit $A_9\ r = 5$ fields *exist* in $P$ via Engine O + $D_K$ (`S39.4`).
- **Signature transfer (`S81.3`, `S82.3`):** Plane sections of $D_K$ reach 20/20 real points for $r = 5, 7, 9$, so $A_9\ r=5$ and $S_9\ r=7$ are interchangeable with totally real extensions of degree $\le 20$ (the 21 simple groups of `S82.4`).

---

## 3. Open Case B: $S_9$ with $r = 7$ ($s = 1$)

Hardest non-totally-real nonic signature: the trace quadric $\{p_1 = p_2 = 0\}$ has Lorentzian signature $(7,1)$, so it contains **no real lines** (`S44.1`), and $x^9 = \text{quartic}$ is blocked by Rolle ($r \le 5$).

### 3.1 Surviving Engines Reaching $r = 7$
- **$y^3 = x^4 \times$ cubic Bézier (`S71.3` `[numerical][exact]`):** Patterns A (no cusp passage, $\{p_1 = p_2 = p_5 = 0\} \cap \{\Delta(F) = 0\}$ in $w = 1/c$) and B (transversal through cusp) have **codimension 3** (dim 5 in $c$, matching what $x^9 = \text{quintic}$ would have had!) and reach $r = 7$ robustly on hill-climbs. **Gap:** no $P$-point source (conics in $\{p_1 = p_2 = 0\}$ make $p_5$ degree 10, plus $\Delta = 0$).
- **Row M2 (cubic Bézier $\times$ egg, `S57`–`S58`):** Genuine eggs reach $r = 7$ (`S57`; nodal eggs disallowed by Jason Nov 20, so M2 is $r = 7$ only). Fixed generator has $N \ge 2638$ solutions ($\ge 662$ Klein $V$-orbits, primitive monodromy `S58`). Needs a mechanism choosing the generator $y$ whose fibre splits.
- **Row $D_K$ (`Bézier × y = x^3`, `S77.1`):** Closes **every** signature including $r = 7$; lines through $Q$ live on a general-type surface $S_Q$ ($K = O(3)$) with real lines in a sub-region for $r = 7$; conics through $Q$ in $T_Q$ give $N = 198$ (`S77.2`).
- **Row G (`Bézier × P-quartic`, `D0-G.md`):** Reaches every $r$, irreducible degree 180, no line mechanism.
- **Row EQ (`egg × Q-quintic`, `S74.4`):** Hypersurface $Z_{EQ}$ of degree 144 on lines, Galois $\supseteq A_{144}$.

### 3.2 Scoped Kills for $r = 7$
- **Engine O:** Reaches $r \in \{1, 3, 5, 9\}$, **never $r = 7$** (`S39.3`, `S41.1`).
- **S48-type chains:** Negative dimension counts for $r \in \{7, 9\}$ with any toolkit engine (`S52.1`).
- **$P$-quintic graphs:** Disallowed by Jason (Nov 19), closing `S51.3` which would have settled both $r = 5$ and $r = 7$.

---

## 4. Next Concrete Moves

1. **Test the singular-surface $(2,2,3,4)$ target of `Nonic-five-cubic.md` §5** for any $P$-rational curve / fibration structure, or check whether $\mathrm{PSp}_4(3)$ is easier to rule out / attack than $A_9$ itself.
1a. **Codim-1 splittings (`Nonic-five-twisted-cubic.md` §5):** the Eckardt divisor is **done** (150 points per spinor line, monodromy $S_{150}$; `Nonic-five-eckardt.md`), and so is the twisted-cubic locus $Z'$ (2916-sheeted). Coplanar four $Z_4$ remains, but it has the same shape (a divisor in the 8-dimensional family of lines $M$). Do not start it without a structural reason to expect a degree-$\le 8$ restriction.
2. **Note on strategic priority:** By `S81.1`/`S91.1`, closing totally real nonics (or degree-18 $r = 2$ in `(MS-2)`) implies both $r = 5$ and $r = 7$; treat $r = 5, 7$ as specialized laboratories (especially `Nonic-five-cubic`) rather than independent blockers of the full goal.
