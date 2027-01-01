# Front 4: All-Degree Frontier — Trinomial Closure, PRC, Auxiliaries & Unbounded Towers

> **Notation (2026-12-22, `AGENTS.md` §2.1):** text dated before 2026-12-22 writes $P$ for $P_{\mathrm{Alg}}$ (the algebraic PowerPoint-constructible numbers) and $P_{\mathrm{all}}$ for $P$ (all `PConstructible` reals). New entries use the new names.

**All-degree reference.** For an unqualified request to continue research,
follow [the full-toolkit assignment](../INDEX.md) and check [Front 5](engines-and-ppt-primitives.md).
The Q1–Q3 labels below identify questions without ranking them.
See the [30 December review](../../Wall-Review-2026-12-30.md) for route
comparisons. In historical summaries below, read the algebraic wall for
$P$ as the wall for $P_{\rm Alg}$. Results using the full toolkit do
not transfer automatically to $M$ or $M_8$.

**Three nested questions:**
- **(Q1) $M = \mathbb{R}_{\mathrm{alg}}$?** (MO 518307: closure of $L = \mathbb{R} \cap \mathbb{Q}^{\mathrm{solv}}$ under real roots of $x^n + ax + b$).
- **(Q2) $M_8=\mathbb R_{\rm alg}$?** Start at $L$ and iterate real trinomial roots and real roots through degree eight.
- **(Q3) $P_{\rm Alg}=\mathbb R_{\rm alg}$?** Here $P_{\rm Alg}=P\cap\overline{\mathbb Q}$, with $P$ given by [Defs](../../../../Pptc/Defs.lean).

---

## 1. Equivalent Forms of Real Closedness (The Frontier Ladder)

**2026-12-25 UTC · A class of (MS-C) curves [proof-review].**
[Sextic reach §2](../../../beyond-octics/Sextic-reach.md) proves density
over $P_{\rm Alg}$ and $P$ on every smooth projective plane curve of
degree eleven. A real line with two nonreal pairs exists in every
smooth plane degree at least five. In degree eleven, oddness and the
new root theorem (§1, [interval] and [exact] [checks](../../../beyond-octics/scripts/sextic_reach.py))
give a point, and projection has residual degree ten. This leaves the
general (MS-C) and the totally real symmetric criterion open. Over
$M_8$ only the four-trace reduction transfers. There is no new root
conclusion for $M_8$ or $M$.

The following list mixes equivalences with stronger sufficient hypotheses.
Read the scope of each entry separately. Taylor's hypothesis is sufficient.
The common PRC equivalence for $M,M_8,P_{\rm Alg}$ is S98.3. Asterisks mark uses of the trinomial operations alone.

1. **`(MS-tr)`:** $\mathbb{Q}^{\mathrm{tr}} \subseteq P_{\rm Alg}$ (`S81.1`, audited confirmed `S92.1`; `S92.2` proves $(B) \Rightarrow (A)$ using only `F1, F2` `*`).
2. **`(MS-2)`:** Every polynomial over $P_{\rm Alg}$ of degree $n \ge 10$ with $r = 1$ ($n$ odd) or $r = 2$ ($n$ even) real roots has its real roots in $P_{\rm Alg}$ (`S91.1`, audited confirmed `S107.1`). *Price:* degree doubling — degree $2m$ at $r = 2$ contains all of degree $m$ (`S91.3`), so restricting the signature alone gives no degree descent.
3. **`(MS-C)` $\iff$ PRC:** Every geometrically integral curve over $F$ with a smooth real point has an $F$-point (`S91.2`, audited confirmed `S107.1`; uses only `F1, F2` `*`). **For any $F \subset \mathbb{R}_{\mathrm{alg}}$ closed under real trinomial roots: $F$ is real closed $\iff$ $F$ is PRC** (`S98.3`, audited `S121.5`).
4. **`(MS-Sym)`:** $F$ absorbs real roots of every degree-$d \ge d_0$ polynomial with group $S_d$ over a number field inside $F$ (`S98.3`, `*`; also Codex S02 equivalence: $S_N$ with $r = 2$ or $r = N$, $N = k!$ suffices).
5. **`(RG_S)`:** $P_{\rm Alg}$ has no real Galois $S$-extension for any nonabelian simple $S$ with $m(S) \ge 9$ (`S82.1`, audited confirmed `S97.1`).
6. **`(MS-43′)`:** Every twisted Chebyshev moment surface $M_{n,K}$ has a $P_{\rm Alg}$-point with a real conjugate in $[-1,1]$ (`S43.1` → corrected `S43.1′` in `S102.1`; automatic for $r \ge 5$, `S102.2`).
7. **Affine quadratic systems `P_k` (`real-points.md` Thm B `[proof-review]`):** $M = \mathbb{R}_{\mathrm{alg}} \iff P_k$ for all $k$ (density of $M$-points on geometrically integral curves cut by $k$ quadrics in $k+1$ vars with a singular homogenized member). **$P_1, P_2, P_3$ are proved unconditionally over $M$**; an explicit quintic target becomes **34 quadrics in 35 variables** (`trace_quadrics.py`, `quadrics.json`).
8. **`(MS-Sym/Q)` (2026-12-18, `notes/algebraic/Wall-Sym.md`, `[proof-review]` on cited GJR17/JR18):** $F$ is real closed $\iff$ every totally real irreducible $f\in\mathbb Q[x]$ with $\mathrm{Gal}(f/\mathbb Q)\cong S_{\deg f}$ has **one** root in $F$ $\iff$ $\mathbb Q^{\rm tr}_{\rm symm}\subseteq F$ (the compositum of totally real $S_d$-Galois extensions of $\mathbb Q$ is PRC, by Geyer–Jarden–Razon's PSC theorem). The list is over $\mathbb Q$, independent of $F$, symmetric groups only. Cor. S3: for any $m$, degrees $d\ge m$ suffice, so the wall has no first open degree (source-reading of GJR17's "large $k$" quantifiers). Disproof shape: a $\mathbb Q$-family $h(T,Y)$ with $S_d$ monodromy whose totally real rational members on an interval are cofinitely missed by $F$. `*`
9. **Taylor's question** ($S=\{\infty\}$). PRC for $\mathbb{Q}^{\rm tr}\cap\mathbb{Q}^{\rm solv}$ would suffice via trinomial lifts [conditional]. [TaylorHypothesis](../../../../Pptc/Algebraic/Trinomial/TaylorHypothesis.lean#L243) [Lean] proves the implication from the stated lift hypothesis to PowerPoint constructibility. It does not prove Taylor's hypothesis.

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
  - **2026-12-16 exact re-check of the witness** `[exact]` (`scripts/check_trinomial_rounds.py`): `X^27+2X^9-1` irreducible (deg 27); `N(1+\alpha) = -f(-1) = 4` not a cube, so Capelli gives `[Q(\beta):Q] = 81` with 28-term minpoly; `f_\beta \bmod 3 = h^{27}` with `h` the irreducible cubic `X^3+2X-1` (one residue class over the unramified cubic `D`, matching local degree `3\cdot 27`); Section 9 congruences and the independence of `l(\theta), l(1+\theta)` hold; in `W = C_3^9 \rtimes C_9`, `s^3` and `(as)^3` do not commute. Still `[proof-review]`: the *general* wild-inertia bound (Sections 1-5), Sections 7-8, and "image of `R` is all of `W`". No lefttosolve filing is possible: only Mathlib imports are allowed there and `attribute`/`notation` are banned, so TauCeti's local-field library (128 files, ~35.6k lines) is unusable in a single-file proof.** **PARI re-check 2026-12-16** (`scripts/mo214693_witness_checks.gp`, gp 2.17.3): `nfdisc(g) = -59`, `polgalois(g) = S3`, primes above 2 have `(e,f) = (1,1)` and `(1,2)`, `factorpadic(fb,3,10)` is one factor of degree 81 (hence `[Q_3(beta):Q_3] = 81`), and the Newton polygon of `fb` at 3 is flat. Lean scaffold with the tower inputs pinned: `Scratch/Mo214693.lean` (`g` irreducible proved; five `sorry`s for the tower). **Lean progress 2026-12-16** (`lake build Scratch.Mo214693` OK): down to ONE `sorry`, namely `x9_sub_gen_irreducible` (θ not a cube in ℚ(θ)). Proved since: `four_not_cube`, `f_eq_comp`, `fb_eq_comp`, `f_monic`, `f_irreducible` and `fb_irreducible` (via `Polynomial.irreducible_comp`), `adjoin_add_one_eq`, and Input 2 `x3sub1_sub_gen_irreducible` (1+α not a cube) by the norm computation `N(1+x) = 4` (`minpoly.add_algebraMap` + `PowerBasis.norm_gen_eq_coeff_zero_minpoly` + `equivOfEq`/`norm_eq_of_algEquiv`). **Lean tower complete 2026-12-16** (`lake build Scratch.Mo214693` OK, 0 `sorry`, 0 diagnostics): Input 1 `x9_sub_gen_irreducible` proved without algebraic number theory by `cube_expansion`/`coeffs_eq` (basis `1, θ, θ²`, `θ³ = 1 - 2θ`), clearing denominators to the homogenized integer system (`F0 = 0`, `F1 = W³`, `F2 = 0`), mod-2 triviality (`zmod2_system` by `decide`), parity (`even_of_system`) and descent on `W.natAbs` (`no_int_system`), then `X_pow_sub_C_irreducible_of_prime_pow` (p = 3). The full witness tower `g`, `f = g(X^9)`, `fb = f(X^3 - 1)` is now sorry-free in `Scratch/Mo214693.lean`. Scope: the global disproof of MO 214693 (wild inertia §§1-5, Frobenius/Kummer §§7-8, §10a monodromy image, compositum) remains unformalized.
- **Genus 2–5 real-point density over $M$** `[proof-review]` (`real-points.md` Thm A): Smooth geometrically integral curves of genus $2, 3, 4, 5$ over $M$ have dense $M$-points in $C(\mathbb{R})$, **with ONE explicit genus-5 exception** (Humbert curve: five transitively conjugate real lines in $\det(\text{net}) = 0$, i.e. $x^2 \in u\langle 1, \theta\rangle_M$ for totally real quintic $K = M(\theta)$). **Test question:** does $u(s-\theta) \in M^\times K^{\times 2}$ have a solution $s \in M$ in an interval of uniform sign? A single negative instance disproves $M = \mathbb{R}_{\mathrm{alg}}$!
- **Genus 0, 2–5, non-bielliptic 6 over $P$ (`S85.2`):** Dense $P$-points via fact 3. **Genus 1 (`G1`, `S86`, `S112`–`S115`):** Closed as a main line at `S116`! `(G1)` reduces to `(T)` (real $\ell$-torsion for $\ell \ge 11$, test curve $\Phi_{11}(X, 6912/31)$, `PGL(2,11)`) or `(A)`. **`(T)` at $\ell=11$ now holds `[proof-review]` (2026-12-26, CLAIMS `(T)`$_{11}$):** [one sextic crossing plus radicals](../../../beyond-octics/Level11-sextic.md) gives $E[11]\subset E(P(i))$ for every $E$ over $P$, the test curve included, so $11\notin B(E)$ and the open part of `(T)` is $\ell\ge13$. Its free-vanishing argument never forces $e_6$, so it does not reach level 13 ([Level 13 landing](../../../beyond-octics/Level13-landing.md)), and G1 stays open. Solvable-point side (`Çiperiani–Wiles`, `S115.2`) gives unconditional dense $P$-points on semistable/rank-$\le 1$ $\mathrm{Sha}(E/\mathbb{Q})$ curves, *but* `S115.7` showed all points produced lie in $L$ (no new numbers enter $P$).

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

## 4. Results and dated proposals

### 2027-01-01 UTC · Fixed shifts, global square identities and a missing embedding

[Local Sections §§9–10](../../Wall-Local-Sections.md#L610) [proof-review,
[exact checks](../../scripts/WALL_local_sections.mjs)] chooses the auxiliary
field **after** the input. For $k$ large, $d=k2^{k-1}$, the field has
normal group $S_d$, is totally real of odd squarefree discriminant,
and a single positive generator has every one of the $k$ fixed square
shifts in the field. The unique relation in the offset pole space
has a bounded number of radicals per term. The prescribed linear
cut **fails** there for $k>e+3$. Only that generator and shift list
are excluded.

For arbitrary input (6) one embedding suffices, with $e=2^{n(n+1)}$.
For (12) take $e=2^{n-1}$ and collect $n+1$ positive settings even
from unrelated fields. It suffices to acquire **one** for each
prescribed center. A missing root implies that for all but at most
$n$ rational centers the entire corresponding family has no embedding
in $P$. **Open** how to reach one setting for arbitrary input and
center. The proof uses [Prescribed Frobenius](../../Wall-Prescribed-Frobenius.md)
[audited](../../Audit-Cyclic-Torsion-Frobenius.md) on the fixed base.

**Local matching completed in scope and paused.** [§§1–8, 11](../../Wall-Local-Sections.md)
[proof-review] match the entire field at every completion by these
fixed shifts under the specified unramified exceptions. One rational
cut can match any finite list with at most $3d$ new ramified primes
and still have disjoint normal closure. Even eliminating ramification
over a drawable base can preserve the full group. The smaller prime
bound $(2+\eta)d$ in §7 for the input fields does not impose the
square identities of §9. No new membership in $M$ or $M_8$ follows.

### 2026-12-31 UTC · The four fixed twists fail for some prescribed fields

[Dyadic Descent §§1–6](../../Wall-Dyadic-Descent.md) [proof-review],
[replay](../../scripts/WALL_dyadic_descent.gp) and
[units](../../scripts/WALL_dyadic_units.gp) [exact]. **Completed
negative test.** For the totally real $S_{17}$ field of prime
discriminant in §6, the four curves $\delta b^2=C_m(a)$ with
$\delta=\pm1,\pm2$ have no nonrational argument for **any**
power of two $m\ge4$, including 16. Poles are immaterial. The
same failure holds in the $S_9$ example with $m=8$. Thus the
original every-field assignment is **abandoned**. This leaves
open restricted input classes, including fields split at 2.

The projection to $E_d:y^2=x(x^2-4dx+2d^2)$ already fails.
With 2 inert and odd narrow class number, the abscissa classes
of one isogenous pair are scalar for every odd squarefree
$s>0$ supported on primes having a unique place. For the other
pair §4 takes units of specified signs in $K(\sqrt2)$ and tests
their residues modulo 4.
In degree 17 both maps have rank 16 on the even-sign subspace,
so all four $E_{\pm s},E_{\pm2s}$ have only rational points
over $K$. The second map has rank 6 of 8 in degree 9. The
argument uses neither the higher CM factors nor relative descent
up towers. A successful Common Shifts multiplier for the degree-17
field needs at least one odd prime with several places in $K$,
with the common residue condition. Existence for varying
multipliers and [Global Factors (9)](../../Wall-Global-Factors.md#L852)
remains open. See [INDEX](../INDEX.md) for the active assignment.

### 2026-12-31 UTC · Reversing the norm and varying both sets of points

[Relative Tests §§1–3](../../Wall-Relative-Tests.md) [proof-review],
[controls](../../scripts/WALL_relative_tests.mjs) [exact]. Normalizing
the signs of square roots by the relative norm gives a second
proof of the descent below. It allows free support at any finite
set $R$ containing 2, with new split tests chosen **after** $R$
and any fixed helper towers. For $S_n,A_n$ input the exact test
count is $\lceil r/(n-1)\rceil$ for the entire bottom group of
dimension $r$. The same author rechecked §1. Independent audit
remains pending.

[Scalar Norms §§1–3](../../Wall-Scalar-Norms.md) [proof-review],
[controls](../../scripts/WALL_scalar_norms.mjs) [exact]. Fix the
shift polynomial $g$ first. Its degree is even and at least $n-1$.
The choice $g=C_{2^r}$ by iteration of $X^2-2$ costs only
$R=\{2\}$. Consecutive integral shifts cost all primes up to
$n-2$. For totally real odd $S_n$ inputs seek $a\in K\setminus
\mathbb Q$ with $g(a)$ of even valuation off $R$ and poles at
the split tests. The ratios obtained by descent feed
[Nearby Poles Theorem 1](../../Wall-Nearby-Poles.md)
[proof-audited]. The cyclic quotient step on the rational
pencil (2) is **completed** outside an enlarged fixed $R$.
The universal parity target for $C_{2^r}$ with $R=\{2\}$ and
the split poles **fails** by [Dyadic Descent](../../Wall-Dyadic-Descent.md).
Other polynomials, larger exceptional sets and simultaneous
variation remain available.

[Common Shifts §§1–3](../../Wall-Common-Shifts.md) [proof-review]
relaxes this condition. Odd valuation of $g(a)$ at a new prime $p$ is
allowed when $a$ reduces to one common rational root of $\bar g$ at
every odd-index place over $p$; at unramified $p$ this is a gcd test,
and the multiplier may then carry arbitrarily many new primes. For
$g=C_m$ the conic family (3) is sufficient. Still missing: a
nonrational solution of (3), or any admissible $a$.
[Local controls](../../scripts/WALL_common_shifts.mjs) [exact]
compare norm correction with 584,472 weighted arrays. Over
$\mathbb Z_5^5$ two valuation lists of five ones have opposite
verdicts when the residues change from common to mixed. The
ramified factor can meet a different shift to even order.

[Chebyshev Division](../../Wall-Chebyshev-Division.md)
[proof-review, [exact controls](../../scripts/WALL_chebyshev_division.mjs)]
**excludes** torsion, division of classes over solvable fields and
homomorphic transfers from products of abelian varieties each of
dimension below $m/4$, even in combination. On the original
$R=\{2\}$ test, norm and the bottom tests force just four rational
twists $\delta=\pm1,\pm2$. Conversely a nonrational argument on
one of them with the poles would suffice. Universal existence
is disproved above. With a further split
test $3\bmod4$, only the positive twists remain. The enlarged
common-shift rule still forces a rational twist, with no fixed
list. Every layer $d=4,8,\ldots,m$ on that twist has to gain
rank over $K$ on the simple Jacobian of
$\delta v^2=u C_{d/2}(u-2)$. Independent rank growth does
not produce compatible point coordinates as in §2 (4).
The curve of Global Factors (9) is different.

[Quadratic Completion](../../Wall-Quadratic-Completion.md) [exact §1,
proof-review §§2–3] reverses the order: build $g=Q^2-FR^2/c$ from the
minimal polynomial $F$ of $a$, so the parity is automatic at every
root. The cost moves to the tower: layer 1 is a Mumford pair on a twist
$c'y^2=F$ for $\deg g=n+1$ (a Mordell–Weil requirement, as in Global
Factors (9)) and **free** for $\deg g=2n+2$. A failed square test can
never be repaired by enlarging the tower (§3). **Break point (QC-tower):**
layers $\ge2$ need a further totally real inert-only 2-tower splitting;
heuristically thin, and a degree-7 search found no valid octic
[numerical]. Follow-up §6: the free layer is only a base change, and
successful outputs are points of the $r_0=0$ quotient
$X_{n,n-2}/(N_h\rtimes G)$ of the Joint Variety, so QC-tower **merges**
with the joint variety approach. Check the number of columns and
any common row factors before transferring a quotient result.

[Sign Rank](../../Wall-Sign-Rank.md) [proof-review] **completes**
(R0-C2) and (RU-C2) for $n\ge6$ and exactly $m=n-2$ columns.
The determinant differential at signs separates the degrees
of a movable hub and the cofactor weights of the one column
of degree six. Top forms extend by an independent integration
argument. [Direct expansion](../../scripts/WALL_sign_rank.mjs)
[exact mod p] handles $n=6,7,8$ at two primes. This supersedes the
diagonal-order proposal of [No Rational Columns](../../Wall-Joint-No-Rational-Columns.md).
The full helper quotient and every subgroup quotient are of
general type. [Review §3](../../Wall-Review-2026-12-31.md) needs
a scope qualification. This rules out **covering** families
of rational or elliptic curves. Proper subvarieties and points
remain possible. The review's pause on family constructions
stands. An arithmetic source of a point is missing.

[Special Curves](../../Wall-Special-Curves.md) [proof-review; exact checks] (2027-01-01): single non-covering
curves in $(R_{K/F_0}H_m)/\iota$ (direction 3 of the 12-31 directions note). Rational curves beyond the diagonal
exist on $H_m^{2m}/\iota$ for $g=C_m$ (Chebyshev exception to Pakovich) but lie in no $W_K$. Theorem E: a curve of
small genus relative to its degree has branch points generating the input's Galois closure. Theorem Q: curves of
gonality $\le10$ are $x$-determined for $n\ge11$. Theorem G: twists of curves with $S_n$-action have gonality
$\ge1+\sqrt{1+n!/168}$. Break point (SC-A): $x$-determined low-gonality curves branched at the input roots,
which lead back to $c'y^2=F(x)$. Engine-dominated curves untreated. Wall unchanged.

[Helper After Field](../../Wall-Helper-After-Field.md) (2027-01-01): choosing the helper after the
field or the generator is legitimate at no test cost when its discriminant lies on solitary primes
(Lemma 1, Corollary 2) [proof-review], but for $n\ge7$ the 2-group helpers in each degree $m$ form a
variety of general type (Theorem 3 for a fixed generator [proof-review]; total space [heuristic]).
It merges with the expected count over all $m$ (directions note §1).

[Count Before Searching](../../Wall-Count-Before-Searching.md) (2027-01-01) [heuristic, calibrated numerically]: sporadic points are **not expected**. Summed over every 2-group helper of every degree, every $\delta$, $R$ and bounded-degree base, the expected number of certificates for $K$ is $\asymp2^{\rho}\lambda(K)^{1-(n-1)(n-3)/2}\to0$; only a density-zero set of fields carries one. What survives is special curves, (SC) there §8: $\varphi\in K(C)\setminus\mathbb Q(C)$ on a curve $C/\mathbb Q$ of genus $\le1$ with $g\circ\varphi\in\mathbb Q(C)^\times K(C)^{\times2}$ [proof-review]. Direction 2 ([PR #35](https://github.com/jayyswan/ppt-lean/pull/35)) reduces to this count.

[Six Sections](../../Wall-Six-Sections.md) [proof-review,
external logarithmic Miyaoka–Yau], [controls](../../scripts/WALL_six_sections.mjs)
[exact] and [Moving Rectangles](../../Wall-Moving-Rectangles.md)
[proof-review] **exclude** a nonconstant configuration with
infinitely many simultaneous square specializations in the
bounded-degree range of §1 on a rational or elliptic base.
Only one side of the array needs degree bounds in the parameter.
The field of all specialized witnesses after cancellation must
be fixed. This is a restriction on families, leaving isolated
arithmetic choices and the unrestricted moving-form bound open.

### 2026-12-31 UTC · Norms and rational formulas for offset settings

[Relative Offsets §§1–4](../../Wall-Relative-Offsets.md) [proof-review]
extends the arithmetic target of [Global Factors §8.3](../../Wall-Global-Factors.md).
For odd $n$ divide $z-a$ by its relative norm $f(z)$, for any
integral generator $a$. The resulting square class has square
norm. In a tower of quadratic steps ramified only above primes
inert and unramified in $K$, the fixed split tests kill all such
classes unramified at finite places. Several primes may ramify
at once. With the stated poles at bad primes and tests, only
the numerator ideal of $f(z)$ has to be square. At one generator
of the totally real $S_n$ input, $n\ge5$, $n-2$ distinct finite
shifts from totally real towers suffice for full $P$ by
[Nearby Poles](../../Wall-Nearby-Poles.md) Theorem 1 [proof-audited].
The variant comparing local classes uses $n-1$ conjugates.
[Replay](../../scripts/WALL_relative_offsets.mjs) [exact] tests
the separate $n+1$ signed reading with both signs and odd poles.
Forcing numerator parity simultaneously at all good integral
places remains open. The original scalar target is **superseded
as the default** by the fixed polynomial in [INDEX](../INDEX.md).

[Cyclic Rank §§1–5](../../Wall-Cyclic-Rank.md) [proof-review,
exact controls] **closes** bounded rational formulas mixing
arbitrary pure elements of the two fields for a single growing
orbit of projective square witnesses. The local bound uses a
totally ramified $q>2m$ inert in the input. The sign-product
argument also excludes bounded formulas for linearly disjoint
helpers without this prime for $S_n,A_n$. Neither argument
excludes growing formulas or pooling small orbits. The separate
[Cyclic Torsion §4](../../Wall-Cyclic-Torsion.md) [proof-audited]
excludes torsion for the stated primitive cyclic coordinates.
[Prescribed Frobenius](../../Wall-Prescribed-Frobenius.md)
[proof-audited] permits 3 inert in its pooling test
([audit](../../Audit-Cyclic-Torsion-Frobenius.md)).

### 2026-12-30 UTC · Families of doubled points for the offset test

[Offset Families](../../Wall-Offset-Families.md) [proof-review]. With the
local tests of §8.3 the helper needs no list $T$, and the point test is
exactly an honest point of $C$ over $J$ near $(0,1)$ at $S\cup T_0$.
Such points are automatically doubled (§1). When $u$ lies in the
index-two subfield, the test is a point of $D_t/\{\pm1\}$ over that
subfield (§5). The family question is the centered-form case of
**(MOG$_3$)** ([Moving Gonality §4.2](../../Wall-Moving-Gonality.md)). Its
scalar and isotrivial cases follow from Offset Gonality Thm 1 and
Moving Gonality (D2)–(D3), and the open part is (MOG$_3^s$). The Klein
boundary of [Wall-Loop2](../../Wall-Loop2.md) does not apply to the offset
varieties, which are not twists of a fixed $S_n$-variety (§5).
Global Factors §§8.2–8.3 are audited
([audit §5](../../Audit-Cyclic-Torsion-Frobenius.md)), and so is the
reduction to odd-degree totally real $S_n$ inputs, Global Factors §§3–6
([audit §6](../../Audit-Cyclic-Torsion-Frobenius.md), 2026-12-31). Only
then is the implication from the point test to the wall for
$P_{\rm Alg}$ audited at every step.


**Centered MOG$_3$ via the split Jacobian (2026-12-30)** — [Humbert Arrays](../../Wall-Humbert-Arrays.md) [proof-review]. The family question is the $4\times N$ array problem $a_j+b_i=\square$ over a function field (Guy D14). $4\times4$ arrays exist parametrically (prior work), so at gonality one there are 8 honest slots with non-Möbius-constant forms (Lemma A makes non-isotriviality automatic). Through the five elliptic quotients, uniform Mordell–Lang bounds slots only by $c^{1+\text{rank}}$. **Break:** a rank-free count, i.e. (MOG$_3^s$) itself (not smaller). The adjunction heuristic fails at $3\times N$. Next: a $4\times5$ array over $\overline{\mathbb Q}(\mu)$, or route (BP).

### 2026-12-30 UTC · Torsion in the cyclic offset test, and prescribed Frobenius

[Cyclic Torsion](../../Wall-Cyclic-Torsion.md) [proof-audited in its scopes,
[audit](../../Audit-Cyclic-Torsion-Frobenius.md)], [controls](../../scripts/WALL_cyclic_torsion_controls.gp)
[exact]. In the point test of [Global Factors §8.3](../../Wall-Global-Factors.md#L852),
torsion points and classes divisible from proper subfields of the helper
cannot give a primitive $u$ when the helper ramifies only at primes inert
in $K$. With 3 inert, pooled quadratic torsion settings are bounded by 18.
**Closed in scope:** torsion and lower-layer division as sources of the
point. **Open:** the point test itself. By 2-descent, (10) is equivalent to
$[P-O]\in2\operatorname{Jac}(C)(H)$, which needs a class of infinite order
([audit §2](../../Audit-Cyclic-Torsion-Frobenius.md)).
[Prescribed Frobenius](../../Wall-Prescribed-Frobenius.md) lets the sufficient
target for $P_{\rm Alg}$ carry any unramified local types at finitely many
primes chosen after the degree, for example 3 inert. Its §§2.1 and 4 are
audited in full after a second pass.

### 2026-12-30 UTC · Squarefree discriminants with real trinomial steps

[Squarefree Trinomials §§1–7](../../Wall-Squarefree-Trinomials.md)
[proof-review], [controls](../../scripts/WALL_squarefree_trinomials.mjs)
[exact]. For each of $M,M_8,P_{\rm Alg}$ take any unbounded degree
set and prescribe a signature with a real place, a finite list of
split primes and a finite normal field to avoid at each degree.
It suffices to obtain one real embedding of every such $S_d$ field
with **odd squarefree absolute field discriminant**. In particular
one can take odd primes and a unique real place, or total reality.
The previous full-$P$ limitation of the criterion is superseded.
The direct offset implementation of [Global Factors §6](../../Wall-Global-Factors.md)
still uses full $P$.

The unconditional point construction in §§3–6 uses a pencil with
a split fibre over every completion, a single nilpotent group acting
on a product of sets, and a signed degree-one divisor on a curve
through the resulting marked points. The genus is fixed before
requiring the marks to split at small primes. Large primes permit
one ordinary node away from the marks. The relative nilpotent lift
becomes available only after the pointed sublist and cyclic argument
of §7, using [Sparse Degrees §§2–5](../../Audit-sparse-degrees.md)
[proof-audited]. The actual embeddings are still missing. No
unconditional extra degree for any field. See [IDEAS](../IDEAS.md)
for the audit order.

### 2026-12-30 UTC · Translations and moving shifts

[Translation Gonality §§1–5](../../Wall-Translation-Gonality.md) [proof-review],
[replay](../../scripts/WALL_translation_gonality.py) [exact controls].
Put the translation in the ambient quadrics. For $n\ge16$ distinct translates
and nonconstant helper $t$, the projective square test forces
$2\operatorname{gon} C\ge m(m+1)+2$, $m=\lfloor n/16\rfloor$.
For $n\ge1024$ this excludes one helper of degree $\le n-5$ over a
genus-one base in the fixed-shift translation setting, including the
conjugate $S_n$ maps of §5. It leaves isolated arithmetic choices,
moving $A,B$, (T3) and general (OG-τ) open.

[§6](../../Wall-Translation-Gonality.md) [exact, proof-review] gives
a $4\times4$ square array over $\overline{\mathbb Q}(z)$ with three
moving shifts. Thus $F(8)\le1$. The general (MOG$_3$) remains open.
See [INDEX](../INDEX.md) for recommendations. Older “next” lines below
describe the state at their dates.

### 2026-12-30 UTC · Inside the constantterm section proof

[Inspection result](../../Wall-gln-Internals.md) [proof-review].
Deprioritize this route to selecting a section. The generic
diagonal works over the function field. Restricting it to the
number field uses the given splitting. A stable peripheral orbit
in one mod-$\ell$ homology layer already gives a section of the
filled quotient of geometric order at least three. The local
tower takes a section, and the automorphic companion argument
transfers Frobenius data for an existing extension.

[Mixed lifts §§1–5](../../Wall-Mixed-Lifts.md) [proof-review],
[controls](../../scripts/WALL_mixed_lifts.py) [exact].
On any pointed proper curve of genus at least two over $k\subset T$,
one can choose a compatible section over $k$ through all $A_5$
layers above the tests in Proper sections B(1) with $m=5$.
It can agree with the point on those tests and at any prescribed
finite set of places, yet **every** full lift of its restriction
to $G_T$ has unbounded orbits. A single further abelian kernel
of exponent two already prevents descent over every finite
$k\subseteq F\subset T$. Each finite level has local point
classes cofinitely, with no common cofinite set. The obstruction
concerns a chosen lower section. Choosing one that lifts remains
open in general.

[Inspection plan](../../PLAN-gln-sections.md) · original test, completed above.
Trace the once-punctured extension back to its first choice of
section. Check if the group data can be formed over one allowed
field before assuming the point. The [reader](../../scripts/WALL_gln_sections.ps1)
uses pinned GitHub trees and selective in-memory reads. No clone
or Lean build. The ten-file seed is 32,654 source bytes [exact].
No change to the mathematical status below.

### 2026-12-30 UTC · Testing constantterm on one fixed proper curve

[Proper sections §§1–2](../../Wall-Proper-Sections.md) [proof-review].
For one full section over Taylor's field $T$, a uniform bound on
the Galois orbit sizes of the finite geometric projections is enough
to descend to one number field. Its least degree is the maximum
orbit size. [Conditional on the classical section conjecture]
This gives a point. Section 7 handles the boundary of an open
curve by choosing a proper double cover before seeking the section.

[§§3–6](../../Wall-Proper-Sections.md) [proof-review],
[replay](../../scripts/WALL_proper_sections.py) [exact].
Fix $d\ge0$ and $m=5$ or $m\ge7$. On a pointed proper curve
of genus at least two over a number field $k\subset T$, a single
full section over $T$ can agree with a point on all geometric
quotients of nonsolvable length $\le d$, all perfect quotients
and all quotients omitting $A_m$, yet fail descent at length
$d+1$. The detecting covers have geometric towers of individual
degrees $\le m$. This includes agreement on every pro-$p$
projection. The drop's recognition of curves would still leave
the choice of a full section to descend.

Over $k$ itself pure alternating layers excluding $A_6$ always
admit a compatible section matching the real components. With
only $A_5$ factors it can match point sections at any prescribed
finite list of places. Schinzel's quartic separates this from
full section existence over $\mathbb Q$. No obstruction to other
sections over $T$, to Taylor's question or to (MS-C).

### 2026-12-29 UTC · Taylor's field and bounded descent on all real curves

[Taylor sections §§2–4](../../Wall-Taylor-Sections.md) [proof-review].
For every smooth geometrically integral curve over a number field
inside $F=L,M,M_8,P_{\rm Alg}$ with a point at the chosen real place,
all finite étale descent tests up to any chosen order bound pass
simultaneously over some finite stage in $F$. Includes nonabelian
tests, arbitrary prescribed local points at finitely many finite
places where available and no rational divisor hypothesis. The field
may have to grow even for one fixed adelic tuple. Over
$\mathbb Q^{\rm tr}\cap\mathbb Q^{\rm solv}$ one can also produce
birational sections with no point interpretation and no descent to
a number field. This tests a route to (MS-C) independent of offsets.
Finding better sections over a single finite field extension stays open.

### 2026-12-29 UTC · Testing sections on the offset curves

[Section descent §§2–3](../../Wall-Section-Descent.md) [proof-review].
For (11) and (13) below, every finite list of finite étale descent
tests admits simultaneous affine local witnesses near infinity.
For fixed data and any fixed finite list of totally real fields,
only $O(\sqrt X)$ permitted multipliers up to $X$ can give an affine
point in those fields. The generator and field may still vary.
The [constantterm review](../../../generalization/CONSTANTTERM.md)
distinguishes the proper and open section claims. [Conditional on
the classical section conjecture] Fixed compact local bounds away
from infinity allow a finite obstruction when no point meets them.
Nothing here supplies an affine point or settles (MS-C).

### 2026-12-29 UTC · Joining local branches

The restriction to full $P$ for the target list is **superseded**
by [Squarefree Trinomials](../../Wall-Squarefree-Trinomials.md)
[proof-review] via a different construction.

[Global factors §§2–6](../../Wall-Global-Factors.md)
[proof-review]. The old scalar can be kept irreducible
through the local boxes. A change of metrics gives a
stronger sparse-degree target for full $P$. Prescribe
any unbounded set of degrees and finite split lists per
degree. It suffices to put one embedding of every totally
real field of those degrees with odd squarefree discriminant
and those splittings into $P_{\rm Alg}$. The closed point
argument uses two sections and a uniform local divisor lemma.

[§§7–9](../../Wall-Global-Factors.md) [proof-review, exact
controls]. Use variable labels for a disjoint symmetric helper,
or use the same finite test primes throughout quadratic
towers with one ramified finite prime per layer. This
removes the odd class number hypothesis of the latter
approach at the cost of requiring complete splitting
at the tests. Try to produce an affine rational point in
(11) or a point of coordinate degree $\ge 2(n+1)$ on (13)
in an eligible real cyclic field. Points at infinity and
mere local solutions are insufficient.

### 2026-12-29 UTC · Forcing a factor carrying the settings

[Available factors §§1–2](../../Wall-Available-Factors.md)
[proof-review] decides the proposed small-factor strategy
on a fixed finite list of general rational weight lines and
planes. At good primes inertia orbits on normalized sections
have size at most three. Towers from the rationals of
these sections and degree-at-most-ten steps miss infinitely
many totally real rational $S_n$ inputs for every $n\ge11$.
This includes all rational preparations and iteration counts.
Allowing arbitrary radicals or other $P$ steps is outside it.

§§3–7 [proof-review] force a rational factor by cancelling
a square ratio in the slope algebra. For each fixed depth
and large $k$, a single plane through order-eleven contact
gives totally real symmetric inputs in degree $k2^{k-1}$
escaping any such old list. The rank proof uses the four
inactive signs and a lemma on linear projections of powers.
[Replay](../../scripts/WALL_available_factors.py) [exact,
exact mod p] checks contact and a finite-grid scalar decoder.
This does not prepare general prescribed fields.
§9 [proof-review] gives a separate solvable preparation
for all rational inputs. One radical removes ramification
above $p>n$. A cyclotomic step permits one polynomial
change giving simultaneous simple local factors at a
specified finite set of large primes and at infinity.
No local-to-global implication is claimed.

### 2026-12-29 UTC · Preliminary changes forcing the last equation

[Iterated preliminary §§1–5](../../Wall-Iterated-Preliminary.md)
[proof-review]. For every separable degree-$n$ input with
a real root, $n\ge11$, a common shift followed by $j$
rational duplications meets the smooth recoverable part
of the fixed pencil hypersurface in at least $C2^j$ simple
real shifts for all large $j$. Alternatively fix the shift
rationally and solve only for a final quadratic coefficient,
in degree bounded independently of $j$. Mixed signatures
use one real circle per real root and one complex torus per
pair. [Replay](../../scripts/WALL_iterated_preliminary.py)
[exact, interval] checks both rows on the same matching.

[Quadratic preliminary §§1–6](../../Wall-Quadratic-Preliminary.md)
[proof-review] uses just $X+\lambda X^2$ on the original
input with $4n+4$ metrics. A rational plane chosen for the
input separates the presentations by $\lambda$. The scalar
field can be disjoint from a prescribed Galois field over
number fields. [Replay](../../scripts/WALL_quadratic_preliminary.py)
[exact, interval] tests a rounded rational line. Neither
argument proves an available scalar or real closedness.

### 2026-12-29 UTC · Inverse change and the residual intersection test

[Inverse hypersurface §§1–5](../../Wall-Offset-Inverse-Hypersurface.md)
[proof-review, exact mod p]. For $x=R(y)$ the unknown rational
function and the point on the weight line or plane are recoverable
on a hypersurface. At $n=k2^{k-1}$ it has dense rational totally
real $S_n$ examples. [Replay](../../scripts/WALL_offset_inverse_hypersurface.py)
tests the degree-94 map at degree 192 over a finite field.
§6 [proof-review] decides the residual-pencil suggestion for
the general fixed line in the previous handoff. The moving
degree is at least $n!$ on the matched curve. The proof leaves
individual special choices open. No arbitrary-input scalar acquired.

### 2026-12-29 UTC · A change of generator for prescribed inputs

[Offset hypersurface §§2–5](../../Wall-Offset-Hypersurface.md)
[proof-review]. A polynomial change of degree $n-r$ into an
affine-invariant $r$-dimensional family is generically recoverable
on a hypersurface for $n\ge4r-3$. With a fixed pencil of rational
metrics, degree $n-3$ gives the hypersurface and degree $n-2$
with one rational pole gives a simple real scalar equation
for **every** separable input with a real root, $n\ge11$.
Equation (9) extracts the matched generator. The auxiliary
setting need not be available in $P$. [§6](../../scripts/WALL_offset_hypersurface.py)
[exact mod p] tests two different changes on a dense input.
[§7](../../scripts/WALL_offset_single_pole.py) [exact] recovers
the missing weight after squaring all 192 slopes. That shortcut
requires the special forward presentation. See the
[handoff](../../../generalization/PLAN-algebraic-acquisition.md).

### 2026-12-29 UTC · Full $P$ acquisition from square ratios

[Projective offsets §§2–6](../../Wall-Projective-Offsets.md)
[proof-review, exact mod p]. A homogeneous cut recovers a
dependence in one common square class using $k$ terms for
$N=k2^{k-1}$. On the factor locus the inverse needs only
the prescribed degree-$n$ factor for $7\binom{k}{2}+2k+1\le n\le N$.
The remaining degree-$k$ centre equation must be available,
and positivity is required. There are totally real rational
$S_{N-j}$ examples for $0\le j\le4$ with no individual square
even over the splitting field. §6.2 gives towers with irreducible
centre equations. [§7 certificate](../../scripts/WALL_projective_real.json)
[exact] checks 192 signed crops from a finite list of forms.
The coefficient spaces have dimension $3k-1$. A way to reach
them from an arbitrary target remains open, as does any
implication from a period relation to a displacement dependence.

### Next session on full $P$ acquisition · 2026-12-28 UTC

Use the [current handoff](../../../generalization/PLAN-algebraic-acquisition.md).
The proposed subtraction and comparison tests have been run.
The remaining all-degree problem requires a source of settings
from the given input. Neither a larger weight nor an unbounded
number of unrelated signs suffices in the class below.

### 2026-12-28 · Degree of length marks and two independent helpers

[Algebraic length bound §§1–4](../../../generalization/ALGEBRAIC-LENGTH-BOUND.md)
[proof-review, exact]. The analytic subgroup theorem places all
conjugates on one harmonic level. For a differential with higher
poles, two uses of Rolle on a compact curve and its critical
correspondence give the degree bound (2) over the data of (1).
This excludes large alternating sections in bounded-complexity
towers, including any fixed number of ellipse metrics at
arbitrary weights, and bounded-degree polynomial parametrizations
with boundedly many surviving offset metrics. §6 isolates
each nontrivial sign class as a mark with complete periods,
so even a single bounded-size class per step suffices. Arbitrarily
growing classes, transcendental endpoints and nonlinear use of
periods remain open. No change for $M$ or $M_8$.

[Helper comparison §§1–4](../../Wall-Helper-Comparison.md)
[proof-review, exact]. For independent symmetric helper actions
in [Elliptic Shifts §6](../../Wall-Elliptic-Shifts.md), (10)
requires individual projective hits in odd helper degree and
a common twist from $K$ in even degree. At a fixed alternating
or symmetric input and generator, a partition of the roots of
$DH$ bounds the support of the twists. Frey–Faltings gives
finiteness of pairs. A prescribed prime list can eliminate
nontrivial matches, without forcing a trivial one. Varying
the generator and entangled actions are outside that finiteness
argument.

### 2026-12-28 · Producing multiple helper orbits by division

[Residual helpers §§1–4](../../Wall-Residual-Helpers.md)
[proof-review, exact]. Try dividing $W^2-cQ(T,s)$ to leave a
bounded-degree factor over the input field and all helper
orbits over the data. Missing coefficients at infinity force
high multiplicities in a family of polynomial equations on
the remaining roots. The input degree satisfies (4) and,
when $d\ge2(h+\ell+1)$, is at most $(8\mathrm e)^\ell$.
Moving $s$ or entangling the helper orbits does not evade
this bound. Unrestricted Chinese remainder witnesses may
fall outside the coefficient range. [Jet checks](../../scripts/WALL_residual_helpers.py).

### 2026-12-28 · Two moving directions and the exact length error

[Two ellipses](../../../generalization/TWO-ELLIPSE-BOUND.md)
[proof-review, exact]. For $1:3$ the second coordinate reduces
the cost after elliptic division to at most ten and a square
root. Thus even towers of these steps introduce no $A_n$
section for $n\ge11$. The normalized length, together with
the sign character of the full Jacobi curve, gives a separate
bound of ten real conjugates for any weight ratio at an
$A_n,S_n$ target. This rules out a direct two-direction mark
for a new generator in a totally real splitting field even
after the auxiliary enlargements of §7. Towers with
$a^2+b^2<2n$ preserve the alternating action on such a field.
In larger towers a first loss of that action would require
even blocks of conjugates over the splitting field. These
results concern algebraic phases and (2) only. No consequence
for unrestricted $P$, $M$ or $M_8$.

### 2026-12-28 · Degree of rotated ellipse marks

[Ellipse roundtrip §2](../../../generalization/ELLIPSE-ROUNDTRIP.md)
[proof-review]. On the independent sign cover, individual
elliptic maps have degree $2^{k-1}$ and orthogonal pullbacks
of the invariant differential. This bounds acquisition by
$2^{k-1}\sum_i a_i^2$ after elliptic division for primitive
integer weights $a_i$. Arbitrary towers of such algebraic-phase
marks of cost at most ten as in §2 cannot supply an $A_n$ section
for $n\ge11$. With two terms this includes independent weights
and ratios of magnitudes $1:1$ or $1:2$. The positive controls
of §3 [exact, numerical] therefore validate the geometry only.
Ratio $1:3$ passes this first degree threshold. The new
correction argument above excludes it.

### 2026-12-28 · Choosing the ellipse and bounding the square witnesses

[Orientation search](../../../generalization/ORIENTATION-SEARCH.md)
[proof-review, exact] advances the preparation problem of the
entry below. For $A_n,S_n$, $n\ge11$, one sign component forces
each active orientation to supply a projective square on four
branch points. Theorem B decides (1) with all projective changes
and settings as in §8 over fixed $F$ using external effective
Vojta. In the two-direction case the free center is bounded by
specialization of two independent elliptic points. Theorem A
also handles fixed-phase cyclotomic recipes independently of
Vojta. The [implemented test](../../../generalization/scripts/orientation_filter.py)
is necessary only.

For [Nearby Poles](../../Wall-Nearby-Poles.md), §6 lists
projective quadratic witnesses in principle at a fixed generator
of degree at least eleven, including nonsplit quadratics.
[Four fixed shifts](../../Wall-Four-Fixed-Shifts.md)
[proof-review, exact] settles the question following
[Infinite Bases Prop. 4.1(e)](../../Wall-Infinite-Bases.md)
for at least four shifts and seven distinct squared conjugates.
All twists together yield finitely many generators over each
fixed number field extension. This uses external non-density.
Neither result controls the union over available fields. The
general three-shift question and a supply of simultaneous squares
remain open. No wall, $M$ or $M_8$ conclusion.

### 2026-12-28 · Rotated ellipse marks and paired lengths

[Paired lengths §§9–10](../../../generalization/PAIRED-LENGTHS.md)
[proof-review, exact, numerical]. For a given algebraic phase,
modulus and finite set of rotations the offset distances in a
given number field can be solved for by ordinary elliptic group
relations, their first derivatives and linear algebra. The
preparation problem of choosing the modulus and rotations
is addressed above in two scopes. The proof handles every number of
rotations. The [replay](../../../generalization/scripts/paired_lengths.py)
uses known endpoints to test cancellation.

[§§1–8](../../../generalization/PAIRED-LENGTHS.md) [proof-review].
The analytic subgroup theorem and a strictly monotone ratio of
periods exclude new $A_n$ sections for $n\ge11$ from towers of
the listed mismatched crossings at algebraic phases. This allows
arbitrary affine offset depth and the indicated known periods.
For length marks, one separated elliptic class suffices (§7).
The result leaves nonlinear uses of transcendental data open.
No change to the wall, $M$ or $M_8$.

### 2026-12-28 · Wave factors at arbitrary depth

[Wave §2](../../../generalization/WAVE-ACQUISITION.md)
[proof-review, exact]. The extra radical from a text diagonal
carries a restriction at all finite depths. Given a real
irreducible factor of degree above two occurring once in the
signed norm, ratios of parameter derivatives give the signed
displacements in the factor field. They recover even the
preliminary square root $y^2=\ell^2(1+q^2)$ there. With
multiplicity, averaging works over the field enlarged by $y$.
These are statements for vertical cuts in the original frame.
[Replay](../../../generalization/scripts/wave_acquisition.py).
[Cancellation §1](../../../generalization/OFFSET-LENGTH-CANCELLATION.md)
[proof-review] gives a different test over the function field
for a length primitive. Neither approach supplies the forms and
relation of Wave §2.1 for arbitrary input. No change for $M,M_8$.

### 2026-12-27 · Fixed elliptic shifts and moving helpers

[Elliptic multiples](../../Wall-Elliptic-Multiples.md) [proof-review].
For $K/F$ of degree $n\ge9$ with group containing $A_n$ and
$E:Z^2=Y(Y+a)(Y+b)$ fixed, consider $U\in E(K)$ with primitive
$Y$ admitting a further projective witness $W^2=c(Y+t)$ of
joint degree $k<2^{n-6}$ over $F$. Theorem A gives only finitely
many classes in $E(K)/E(F)$, so only finitely many successful
multiples of a point of infinite order modulo $E(F)$. Theorem C
gives finiteness of the points themselves when $8k\le n$.
These arithmetic statements invoke the December 11 OpenAI
Bombieri–Lang manuscript by citation. Theorem B is geometric
and independent of that input. For fixed $a,b$ the relative
projective symmetric power over $E^n$ is of general type for
$k<2^{n-5}$. This treats arbitrarily varying helper fields at
the proposed $k=n-5$. It leaves isolated solutions, translations
within surviving classes at larger $k$, varying the initial
elliptic curve, and the two-orbit comparison open.

### 2026-12-25 · A square certificate with a quintic change of slope

[Offset inverse §§7–8](../../../beyond-octics/Sextic-offset-inverse.md) [proof-review, exact].
For every real input field of degree $n\ge11$ the fixed quintic slope
admits $k=\lceil(n-1)/3\rceil$ projective square witnesses with an extra
vertical crossing relation over a finite field extension. System (14)
has a simple real solution in every signature. For number fields the
ordered parameters can preserve the entire target Galois group, and the
centre equations can be treated recursively over extra constants.
[Checks](../../../beyond-octics/scripts/sextic_factor_inverse.py) cover
the differential. The field generated by the unordered shapes need not
be known in $P$. Disjointness is not claimed for its normal closure.
Nearby Poles still gives the $n-3$ rule for arbitrary supplied forms.
No change to the wall status or the assertions for $M$ and $M_8$.

### 2026-12-30 · Helper families in the Elliptic Shifts shape: the fixed elliptic curve (Claude Code)
[Helper E0](../../Wall-Helper-E0.md) [proof-review]. No missing root; wall status unchanged.
* **Lemma E.** With the two ES squares honest (constant $A\ne B$, witnesses over the base) every slot is a morphism $\Gamma\to E_0$. Rational bases cannot carry a moving generator in this shape, at any interpolation weight. Genus-one bases must be isogenous to $E_0$, slots $y_i+\alpha_i$.
* **OG-Σ.** OG Theorem 1 holds for slots on any smooth curve with a fixed line bundle of degree $b$, same bound (the genus of the slot curve cancels from OG (1)). Branch-count point checked in a second pass.
* **Break point (OG-τ), then (T-E$_0$) §4.** Translation families $Y_i=g(y_i+u)$: the class moves by $8u$ in ${\rm Pic}^0E_0$. Genus bound transfers (stronger), the stabiliser-field step of OG §3 does not. Mixed multipliers collide (Joint Families E3).
* **Audit (2026-12-30, [Helper E0 Audit](../../Wall-Helper-E0-Audit.md)).** Lemma E and the OG-Σ genus bound (incl. branch count) verified [proof-audited]; Lemma E's content was already in GF §1 / Joint Families E2 / Moving Gonality D3. The §2 'Consequence' (Thm A on Σ verbatim) is false as stated and fixed there (§2.3). Prop T [proof-review]: in the arithmetic non-CM case every family is a translation family, so (OG-τ)/(T-E$_0$) is the whole remaining case.
* Also: Moving Gonality §4.3 cites Caporaso as $N(g,q'',s)$. The theorem is $N(q,g,d)$ in the modular degree, independent of $s$ (IDEAS 2026-12-30).

### 2026-12-30 · (MOG$_3$) counterexample search, ES shape, gonality 1 (Claude Code)
[MOG3 Search](../../Wall-MOG3-Search.md). Evidence only. (MOG$_3$), (MOG$_3^s$) and the wall are unchanged.
* **Search (filter, then [exact] confirmation).** (M1) Mordell–Weil combinations on $E'$ with square $Z$: 5,954 random rational families with 1, 2 or 3 built-in slots, about 209,000 classes, plus 105 third forms on the Theorem N2 family. No unforced square $Z$.
* **Lemma G** [proof-review]. Galois-orbit slots (base change) transpose the problem: $m$ conjugate slots are an $L$-point of the genus-5 curve of four shifts. The cyclic polynomial ansatz ($m=3..6$) gives at most two moving forms.
* **Decided** [exact]. Six honest slots over $\mathbb P^1$ with non-Möbius-constant forms (a $4\times3$ array), so any $F$ has $F(6)\le1$. [Translation Gonality §6](../../Wall-Translation-Gonality.md) gives eight [exact].
* **Update.** The suggested $N\le3$ cutoff is false. The remaining question is uniformity in the family, and the search is complete.

### 2026-12-23 · Offset Gonality for moving configurations: false for two forms (Claude Code)
[Moving Gonality](../../Wall-Moving-Gonality.md) [proof-review], checks [exact]. No missing root; wall status unchanged.
* **Theorem N.** The scheduled lemma, Offset Gonality Thm 1 for curves in the relative $\mathcal X_b$ over a moving configuration, is false for $b\le4$. Over $\mathbb P^1$ and for every $n$: (N1) one constant honest form with adapted slots; (N2) two honest positive definite forms, one moving ($X^2+1$, $X^2+\lambda(\mu)$), slots from Mordell–Weil multiples on an elliptic curve over $\mathbb Q(\mu)$; (N3) square slots over $\mathbb Q(\lambda)$ with (T1) honest for a degree-2 helper, so the Helper Gonality §6 bound fails at $k_t=2$. The pre-registered failure occurred, but globally (Mordell–Weil), not at collisions. Geometric only: the slots are not Galois conjugate.
* **Repair (labelled).** Helper Gonality Thm A, Step 3, fails when $A+tB$ is a constant times a square (counterexample $b=4$, $k_t=2$, $n\ge24$). Holds for $k_t\ge4$ and off that case; the ES application and Cor. A3 are unaffected.
* **Prop. D and the remaining statement.** For honest forms the dividing line is the genus of the curve of forms: $J\le2$ forms allow any $n$; $J\ge3$ non-Möbius-constant forms allow finitely many slots per family (Manin–Grauert); constant forms force $\operatorname{gon}\ge2^{J-3}$. The family node of Arena B now reads **(MOG$_3$; $F$)**: three honest forms on a curve of gonality $<F(n)$ are constant up to Möbius. $F\to\infty$ settles coupled slots (Lemma C) and (GC$^{\rm hw}$); $F(n)>(n-5)\operatorname{gon}\Gamma$ settles every ES helper family with both constant forms, whatever its weight. Break point (MOG$_3^s$): a bound on sections of non-isotrivial genus-5 families $c_jw_j^2=Q_j$ uniform in the number of singular fibres. This is (MOG$_3$) restated; recorded as the target.
* **Update 2026-12-30.** The time-boxed search above is complete. For three moving forms the split-Jacobian idea remains untested.

### 2026-12-23 · Arena B mechanisms decided in scope; two audits; toolkit escape (Claude Code, eight subagents)
No missing root acquired; the wall status is unchanged. New proofs [proof-review] unless stated.
* **Mordell–Weil and rank growth** ([Rank Growth](../../Wall-Rank-Growth.md)). **Theorem RS:** in a family whose generator is a fixed function of a point of $R_{K/B}(A_0)$ (slot $i$ depends only on the $i$-th conjugate point; $A_0$ abelian, rationally connected, or a product), every non-degenerate honest or projectively honest form is constant and at most two are coprime ($n\ge10$; also after a Möbius change of generator; $n\ge11$ on isogenous covers of the trace-zero part). Elliptic Shifts attains two. **Cor. MW:** forms honest on a finite-index coset of $E(K)$ give at most two distinct forms, whatever the rank (CDJLZ, Compositio 158 (2022)). **Prop. P:** a degree-$d$ map carries $m$ forms to at most $2+(m-2)/d$; isogenies, $[m]$, torsion translation and 2-descent add nothing. Lead (a) (rank growth for $E_t$) is closed in this scope. **Break point BP1:** slots coupled through symmetric functions of the point = Offset Gonality for moving configurations (`Wall-Helper-Gonality.md` §6).
* **Solvable points** ([Solvable Points](../../Wall-Solvable-Points.md)). Unconditional solvable-point theorems (Pál 2004: genus 0, 2, 3, 4; Çiperiani–Wiles: genus one over ℚ, ring class fields of imaginary quadratic fields, not totally real; Wooley: huge dimension) act only through curves of genus $\le4$; reality is not the obstruction (Prop. 3.3). **Theorem 3.7:** for $n\ge12$ such curves give nothing for fixed shifts (Lemma W: genus $\ge1+2^{m-1}(m-2)$), a fixed generator (Offset Gonality Thm 1), or a moving generator of substitution degree $a\le n/12$ (Offset Gonality Thm 5). Lead (A4) is subsumed by the gonality route. **Break point (GC$^{\rm hw}$):** genus $\le4$ curves with a moving generator of substitution degree $>n/12$ (the generic case). Taylor's question and $V_K(L)\ne\emptyset$ imply the wall (Remark 2.3); none is weaker.
* **Infinite bases** ([Infinite Bases](../../Wall-Infinite-Bases.md)). Scope table of every finiteness result (geometric / field-theoretic / self-limiting / arithmetic). **Theorem I:** for a non-entangled real base $B\subseteq P_{\rm Alg}$, finite or infinite, honesty over $B(s)$ ⟺ projective honesty over the configuration number field with scalar in $B^{\times2}$ (automatic if $B$ is Euclidean). Infinite shift fields are retired as a separate source. **Labelled repair:** Lemma F's reading ("at most two fixed forms on infinitely many generators") and Quadratic-Layer §3(ii) are proved for honest witnesses only; for projective witnesses the object is the union of twists $X_T$ (dimension $n$, general type for $m\ge3$), whose finiteness off the diagonal is open (Bombieri–Lang type). Decided parts: Lemma 4.2/Cor. 4.3 (bounded index support), Prop. 4.4 (finitely many genus $\le1$ curves for $m\ge7$, via Bogomolov).
* **Fresh mechanisms** ([Fresh Mechanisms](../../Wall-Fresh-Mechanisms.md)). (a) trinomial/engine steps inside witness towers: closed (Lemma ER: every engine is linear in one dial, so free-dial families are rational, then G0); (b) special generators and (d) norm-torus/Hilbert 90: exact reformulations; (c) forms at different generators: closed inside offset crossings (Prop. C); (e) 2-adic/Pythagorean structure of $P$: **Theorem B** (Becker): wall ⟺ $P_{\rm Alg}$ hereditarily Pythagorean ⟺ $\mathrm{Gal}(P_{\rm Alg}(i))$ abelian; Lemma W (trace-form transfers are hyperbolic), Prop. J (odd $n$: honest ⟺ $R_\zeta\in2J_f(F)$; odd torsion honest). Route (e) has no leverage short of the wall. New proposal N1 (odd-torsion witnesses) has a named exact test; N2 reduces to R5; N3 closed.
* **Lead (RU), families at $r_0\le2$** ([RU Families](../../Wall-RU-Families.md)). The named mechanism (Mordell–Weil sections of the pulled-back Legendre surface) fails: a section gives a row only if its $u$-coordinate descends to the base, and descended sections are points of a non-isotrivial curve of genus $1+2^k(k-1)\ge5$ (Prop. 5). Decided: Lemma 1 (isotrivial column curve ⇒ constant family at $r_0\ge2$), Lemma 2 (no fixed-generator family for $k_t\gamma<2^{n-3}$, every $n\ge5$; supersedes Helper Gonality Cor. A3), Theorem H (covering families of genus $\le1$ curves at $r_0\le2$ need helper curves of genus $\ge2$; open step covered for $n\ge9$). **Break point (BP):** covering gonality of the $r_0=3$ variety with $n-5$ projective helpers exceeds $k$ ($r_0=2$) or $k(k-1)$ ($r_0=1$); only horizontal curves remain.
  *Update 2026-12-31:* [BP Horizontal](../../Wall-BP-Horizontal.md) [proof-review]: Theorem K bounds the horizontal covering gonality of $X_{n,3}$ below by $\lfloor n/2\rfloor$ (Cayley–Bacharach against $\lambda^*|\mathcal O((n-4)/2)|$, fibre condition). So (BP) at $r_0=2$ is open only for helper curves of gonality in $(n/2,n-4]$ or with paired gonal fibres. $r_0=1$ is out of reach. Horizontal (BP) follows from centered (MOG$_3$), so the two routes merge on single curves.
  *Update 2026-12-31.* [Canonical Forms](../../Wall-Canonical-Forms.md) gave the alternating determinants and D-move. [C2 Induction](../../Wall-C2-Induction.md) settled the three-rational-column case. [Sign Rank](../../Wall-Sign-Rank.md) [proof-review, base exact mod p] now resolves the generic finiteness question at $m=n-2$ for every $n\ge6$ and every helper subgroup. This supersedes (BP) for the covering-family question and the proposed (W), (RU-C2), (RU-C2′) routes. [Canonical Quotient](../../Wall-Canonical-Quotient.md) remains relevant to pluricanonical arguments.
* **Audits.** [Witness Traces](../../Audit-Witness-Traces.md): T, T1–T3, Prop. 4.1 [proof-audited] (same family); T2 needs $\ge m-3$ forms (any if $m\le8$); T1: $L$ is contained in, not generated by, $B(s_i,y_i)$; the Arena E retirement now rests on Lemma V (unaudited). [Elliptic Shifts](../../Audit-Elliptic-Shifts.md): Thm 1 passes (repair R1); its only external input is finiteness of Ш$[2^\infty]$ over ℚ and $K$, which has a complete Lean proof (statement-identical, text-clean). **Theorem 1 is unconditional** (user's decision, 2026-12-23).
* **Next (wall).** T1 and T3 end independently at the same point: extend Offset Gonality Thm 1 to moving configurations (relative $\mathcal X_b\to M_{0,n}$); pre-registered failure: low-gonality curves created at collisions (Lemma Col). Do not reopen (a)–(e), Mordell–Weil cosets, solvable-point theorems on genus $\le4$ curves, or infinite shift fields.

### 2026-12-22 · Arena E closed: witness traces (Claude Code)
* [Witness Traces](../../Wall-Witness-Traces.md) [proof-review]. **Theorem T:** for any field $E$, $\sqrt{Q(s)}\in E(s)$ iff the twisted traces $\tau_k=\sum_{i\in O}s_i^k\sqrt{Q(s_i)}$ lie in $E$ for one coherent sign choice; $O$ is the set of $E$-conjugates of $s$. The proof is a trace and Lagrange interpolation, with no group theory. **Cor. T1:** every witness field contains its trace field $L$, which is generated by the $O$-roots and real square roots of the form values. **Cor. T2:** for totally real $f$, $L\subseteq P\iff\{s_i\}_{i\in O}\subseteq P$; if $f$ is irreducible over $E$, iff $N\subseteq P$. **Cor. T3:** over a non-entangled shift field each form is either projective (Arena B; honest over $B(\sqrt c)$ or $B(\sqrt{cd})$) or has entangled $L$ with $[L:B]\ge2^{n-1}$ (Vandermonde).
* **Outcome (F1), pre-registered:** Arena E is a restatement of the target (§0.1). It is retired as a certificate route, as Reciprocal Extensions Thm D retired drawing descent. The program has one arena: projective witnesses over shift fields $B\subseteq P$. (NE) survives only as the R5 tower question (not scheduled); the trinomial $m$-cycle lead is moot for certificates.
* Side result, **Prop. 4.1:** a form is projective iff one signed sum of square roots has degree $\le2$. This gives a signed-distance ($n$-ellipse) model of honest forms. Checks: `scripts/WALL_witness_traces.gp` ([exact] degrees $[16,16]$ in the sum-zero case, $n=5$; [numerical] trace identities). Incidental [exact]: $(2s^4-8s^2-s+3)^2=s^2-2s+5$ for $s^5-5s^3+4s-1=0$.

### 2026-12-22 · Direction: square certificates only (review, Claude Code)
* [Wall-Review-2026-12-22](../../Wall-Review-2026-12-22.md) §6, no new mathematics. All wall effort goes to square certificates: Arena B (base-field points with the generator moving) and Arena E (entangled auxiliary fields through root-free entry steps). R5 one-step exclusions, R5 loop measures and R4 are not scheduled. The Ampleness Ladder entry below was an assessment; its premise fell with Theorem GF, and (A4) is the solvable case of Arena B. Next sessions: `../../PLAN-wall.md` §4.

### 2026-12-22 · Audit of Entry Steps and Odd Towers General; quadratic layer (R-c) stopped (Claude Code)

* [Audit](../../Audit-Entry-Steps-Odd-Towers.md) **[proof-audited]** (same model family): Entry Steps Thm A, Lemma A1, Cor. A2, Ex. 2.3, Thm C, Prop. 3.2, Cor. 4.1–4.3 and Odd Towers General Thm C′, Cor. C′1, Prop. E, Lemma F pass. All three check scripts were rerun with GAP 4.12, PARI 2.15 and SymPy, and match. Dixon–Mortimer 5.2B is replaced by a Bochert argument. Scope: C′ needs an $n$-cycle in $G$, so it is vacuous for $A_n$ with $n$ even.
* [Quadratic Layer](../../Wall-Quadratic-Layer.md) [proof-review]. **Lemma Q1:** both roots of $x^2+px+r$ are honest shifts at $s$ iff $(2ws)^2=\Delta w^4+2pw^2+1$, $w\in K^\times$. One quartic covers ES Thm 1 ($\Delta$ square) and Prop. E ($\Delta$ non-square). The layer is finite per generator (Audit-RL-4 Prop. B) and has no families at ES generators (Joint Families via a finite map). Neither pre-registered outcome occurred: no uniform bound is provable (uniform Mordell–Lang depends on rank), and there is no many-pairs mechanism. **R-c stopped.** Check `[exact]`: `scripts/WALL_quadratic_layer.py`.

### 2026-12-22 · Witness collapse and entry steps (Claude Code)

* [Entry Steps §2](../../Wall-Entry-Steps.md) [proof-review]. **Theorem A:** $n\ge5$, $G\in\{A_n,S_n\}$, $E$ any auxiliary field with $N\not\subseteq\hat E$, $x\in K$, $\sqrt x\in\hat EN$ $\Rightarrow$ $x\in c\{1,d\}K^{\times2}$, $c\in F$. Non-entangled auxiliary witness fields give only projective witnesses over the shift field (Cor. A2), so Joint Variety B / Joint Families / Helper Gonality cover them. **Example 2.3:** the entangled $J_t=F(\sum_j\sqrt{s_j^2+t})$ makes every generic rational shift honest (sharp; as hard as the target). [exact] `scripts/WALL_entangled_example.gp`.
* [§3](../../Wall-Entry-Steps.md) [proof-review]. **Theorem C:** any tower, any base. The step at which $N$ enters has carrying constituent of degree $m\ge n$; $m=n$ ($n\ne6$) adjoins a root of $f$; root-free entries have $m\ge2n$ for $n\ge7$, $n\ne8$ (Prop. 3.2; [exact] GAP sweep `scripts/WALL_entry_degrees.g`).
* [§4](../../Wall-Entry-Steps.md) **Cor. 4.1–4.3:** offset-line auxiliary freedom = root-free entry steps; Loop3 gap splits into (R5-dir) direct entries over non-$\mathfrak S_D$ bases and (R5-rf) root-free entries of degree $\ge2n$; engines of degree $<2n$ ($n\ge9$) never enter $N$ except by adjoining a root.
* **Break point (NE):** root-free entry steps, engine equation of degree $\ge2n$ with a non-generic group having an $A_n$ quotient. Question (DE): disjoint entries of degree $\ge2^{n-2}$?

### 2026-12-22 · Chain check, and odd-tower helpers without the pencil (Claude Code)

* [Chain Check](../../Wall-Chain-Check.md): rule (b) end-to-end validation of ES Thm 1 → Nearby Poles placement → drawing under `Pptc/Defs.lean`. Planted inputs $f=XR_1^2-(X+A)(X+B)$ with $(A,B)\in\{(1,3),(2,7),(1,8)\}$, every real embedding: unique crossing (independent 2-D root finding), Bézier and offset identities, guard readout and recovery all pass at $\le10^{-53}$ [numerical, 60 digits] `scripts/WALL_chain_e2e.py`. **F1:** the guard readout is a tangency of multiplicity 2 (legal: `inter_*` needs only a singleton); NP §3 should say so. **F2:** the readout is optional, because the placement point generates $F'(s)$.
* [Odd Towers General §1](../../Wall-Odd-Towers-General.md) [proof-review]. **Theorem C′:** $h^+(K)$ odd, $J$ a one-step odd-tower field, $t\in\mathcal O_J$ totally positive, $(-1)^nD(-t)$ with even valuations off ${\rm disc}D$, local conditions at ${\rm disc}D$ $\Rightarrow Y+t^\sigma\in (KJ)^{\times2}$ for all $\sigma$. Contains ON Theorem C. No pencil, every $n\ge5$, several fields. **Break point (HJ)** ⊊ (CYC): $J_i$-points of $v^2=\prod(x+s_j^2)$ (genus $\lfloor(n-1)/2\rfloor$) with $\ge n-3$ conjugates.
* [§3](../../Wall-Odd-Towers-General.md) [proof-review]. **Prop. E:** $t=a+b\sqrt q$, $b\ne0$, $a^2\ne qb^2$: $s^2+t\in K(\sqrt q)^{\times2}$ iff $s$ comes from $E_t(K)$, $E_t=\{\beta^2+q\gamma^2-s^2=a,\ 2\beta\gamma=b\}$, an elliptic curve over $\mathbb Q$. Rank growth over $K$ not proved.
* [§4](../../Wall-Odd-Towers-General.md) [proof-review]. **Lemma F:** a fixed Galois-stable shift set of size $m$ is honest only on $\Gamma_T(K)$, genus $1+2^{m-1}(m-2)$ (0, 1, 5, 17, …). Fixed shifts supply at most 2 forms on infinitely many generators. Checks [exact] `scripts/WALL_odd_towers_general.py`.
* [§5](../../Wall-Odd-Towers-General.md) **Remark H** [heuristic, labelled]: the random model predicts $\asymp\Delta^{2/n-1}\to0$ solutions to the problem ES Thm 1 solves for every $K$. Heuristic-finiteness verdicts in this line are not evidence of nonexistence.

### 2026-12-22 · Odd narrow class number makes the Elliptic Shifts square test a valuation test (Claude Code)

* [Odd Narrow §1](../../Wall-Odd-Narrow.md) [proof-review]. **Lemma S:** $F$ totally real with $h^+(F)$ odd; $d\gg0$ with all finite valuations even $\Rightarrow d\in F^{\times2}$.
* [§2](../../Wall-Odd-Narrow.md) [proof-review]. **Theorem G:** $h^+(K)$ odd, $J$ real cyclic of degree $2^r$ ramified only at $q$, one prime of $K$ over $q$ with odd $e$ $\Rightarrow h^+(KJ)$ odd. Iterable (later steps need odd $n$). Check [numerical]: `scripts/WALL_odd_helpers_genus.gp` (inert $q$ gives $h^+=1$, split $q$ gives 2).
* [§3](../../Wall-Odd-Narrow.md) [proof-review]. **Prop. R:** for odd $h^+(K)$, $t=a/c^2$, $N(c^2Y+a)$ a square coprime to ${\rm disc}D$ $\Rightarrow Y+t\in K^{\times2}$. Rational shifts are points of $v^2=N(t+Y)$ up to $p$-adic conditions; honest and projective rational columns coincide there. Cor. R′: $n-3$ such points with $t_j>0$ give $s\in P$. Check [numerical]: `scripts/WALL_odd_helpers_shifts.gp` (19/19 odd-$h^+$ cases square; 16/35 even-$h^+$ cases not).
* [§4](../../Wall-Odd-Narrow.md) [proof-review]. **Theorem C:** odd $h^+(K)$ and an ES helper field in an odd tower $\Rightarrow$ $\chi_d=0$, no local square test at 2, $S_0$, and the helper is in $L$. Degrees: odd $n\ge11$, $n\ne2^m+1$. [§5] Lemma B: even $h^+(K)$ persists under base change disjoint from $H^+_K$.
* **Break point (CYC$_k$):** rational $u$ with $G_{u^{2k}}$ having a root generating a cyclic $2^r$-field ramified at one prime inert in $K$. Heuristically finitely many (pre-registered failure). Not searched.

### 2026-12-22 · Gonality excludes low-weight families at the Governing Field break point (Claude Code)

* [Helper Gonality §§1–2](../../Wall-Helper-Gonality.md) [proof-review], built on Offset Gonality Thm 1 and §4. **Interpolation weight**: $b(Y)$ is the least $a+\deg B_1$ over interpolations $Y_i=\psi(\alpha_i)$, where the slots $\alpha_i$ are fixed and distinct and $\psi=A/B$ has degree $a$ over the base, with $B=B_1B_2^2$. Fixed, Möbius and translated generators have $b\le2$, and $Y=\phi(y)^2$ has $b\le2\deg\phi$. Always $b\le n$.
* **Theorem A.** Suppose (T2) holds for an algebraic helper orbit $t$ of degree $k_t\ge2$ over a base curve of gonality $\gamma$ ((T1) implies (T2)). Then $m(m+1)+2\le k_t\gamma$, where $m=\lfloor n/2b\rfloor-2\ge1$. *Why:* the helper curve becomes a curve of projective square witnesses in $X_b$, and conjugating $t$ over the base makes the map nonconstant. This was the pre-registered failure point, and it held.
* Cor. A1, at $k\le n-2$: $b\le2$ is excluded for $n\ge28$ ($\gamma=1$) and $n\ge44$ ($\gamma=2$). In general $b\lesssim\frac12\sqrt{n/\gamma}$ is excluded. Cor. A2: the same holds over rational bases of any dimension (Bertini). Cor. A3: at fixed generators, every helper of degree $\le n$ fails for $n\ge28$; this extends GF Lemma 1 beyond the ES pencil. The exact thresholds are in `scripts/WALL_helper_gonality.py` [exact].
* **Not covered:**
  * weight $\ge b_{\min}$, which includes all of $9\le n\le27$;
  * rigidly split helpers with $k_t=1$, where (T2) can hold over $\bar{\mathbb Q}$;
  * (T3);
  * non-uniruled bases;
  * sporadic preparations.
* **Break point (strictly smaller):** high-weight or rigidly split families over genus $\le1$ that also have the nodes required by Helper Nodes H′. The density route is **not proven dead**. The earlier "closed in practice" wording is amended, since it rested on a heuristic. Named next mechanism: Offset Gonality Thm 1 for a *moving* slot configuration. Wall status unchanged; no root acquired.

### 2026-12-22 · Helper curves must be very nodal: Hodge-index bound at the Governing Field break point (Claude Code)

* [Helper Nodes §2–3](../../Wall-Helper-Nodes.md) [proof-review]. For a family over any curve $\Gamma$ (genus $\gamma$), with $u$ of polar degree $m$ and $s$ of total pole order $f<m$ placewise (GF Prop. F at poles of $Y$), the helper curve is a member of the pencil $\{a-u^{2k}=c\}$. It has $\Gamma'\equiv k\infty_-+2kmF$ and $\Gamma'^2=2k^2(2m-f)$, and $k$-branch base points over the poles of $u$. **Prop. 2:** $g(\tilde\Gamma')=1+k(\gamma-1)+km(n+p+k-3)-\delta_{\rm nb}$, independent of $Y$. Node-free families are dense. Discriminant degree, simple part and $h$-square part are [exact] on six families, $n=9$–$12$ (`scripts/WALL_helper_nodes.py`).
* [§4](../../Wall-Helper-Nodes.md) [proof-review]. **Theorem H:** one vanishing difference class $c_i-c_1$ forces $\delta_{\rm nb}\ge\frac12k^2m$ (Hodge index on the étale double cover; base points can supply at most half of what is needed). **Theorem H′:** (T2), hence (T1), forces $\delta_{\rm nb}\ge(1-2^{1-2g})k^2m$ (Fourier form on the $(\mathbb Z/2)^{2g}$ cover; node vectors form a binary code of distance $\ge k^2m/2$). **Cor. H1:** (T1)/(T2) fail on all node-free families; this reproves GF Lemma 1. **Cor. H2:** density on families of dimension $\ge2$ needs a helper variety that is non-normal off its base locus. The cup-product invariant is void (pre-registered failure).
* §5, heuristic: the required nodal stratum has expected dimension $\lesssim n-(k^2-n-2)m<0$ in every degree. A solution must be a non-transverse point.
* **Break point (strictly smaller):** a non-transverse family over genus $\le1$ with $\ge(1-2^{1-2g})k^2m$ helper nodes that kill the classes. Recommendation: no computer search; continue only with a named mechanism forcing the coincidences, otherwise treat the density route to (CV) as closed in practice *(amended: heuristic only, route open; see Helper Gonality above)*. Wall status unchanged; no root acquired.

### 2026-12-22 · Governing fields for the Elliptic Shifts character: decided no-go (Claude Code)

* [Governing Field §2](../../Wall-Governing-Field.md) [proof-review]. **Lemma 1:** at a fixed generator, the honest test (T1), the projective test (T2) and the two-orbit comparison (T3) all fail at the generic point of the $u$-line, even over $\bar{\mathbb Q}$. Proof by divisors on $C_D$: $a=2(hv-R_*)$ has a simple zero at $\infty_+$, so $\bar{\mathbb Q}(X)/\bar{\mathbb Q}(C_D)$ is cyclic of degree $2k$ with unique quadratic subfield $\bar{\mathbb Q}(C_D)(\sqrt a)$. Hypotheses (H1)–(H2) checked on $S_9$/$S_{10}$ inputs [exact] (`scripts/WALL_governing_field.py`).
* [§3](../../Wall-Governing-Field.md) [proof-review]. **Theorem GF:** on any irreducible parameter family $Z$, either the test holds at the generic point of $Z$, or the successful preparations form a thin set ($O(B^{m+1/2}\log B)$ of height $\le B$ for rational $Z$). So governing fields, Chebotarev and positive-density methods (Smith, Koymans–Pagano type) cannot produce a preparation unless the character vanishes identically on $Z$. At a fixed generator, none exists. This decides the pre-registered failure of the Ampleness Ladder mechanism. GF3: on Mordell–Weil parameters, coset rules are excluded the same way, since the relevant covers are ramified [CDJLZ 2022 citation to check].
* [§4](../../Wall-Governing-Field.md), attempt. Families with generic vanishing have moving-generator dimension $1\le r\le4+\lfloor\log_2k\rfloor$ (Joint Witness Thm 1, $r_0\ge2$). **Prop. F:** over $\bar{\mathbb Q}(\Gamma)$, with $u$ given deep poles at bad places, $d$ has even divisor on the helper curve $\Gamma'$, so the obstruction is a class in ${\rm Pic}^0(\Gamma')[2]$. If $\Gamma'$ is rational, only a constant $c\in K^\times/K^{\times2}$ remains. Lemma R: the class is locally constant in smooth families. Lemma Col: moving generators over genus $\le1$ bases always have row collisions.
* **Break point (strictly smaller):** is there a genus-$\le1$ base $\Gamma$, a moving square generator and $u$ as in Prop. F with $c_i=0$ (T1) or $c_i-c_1=0$ (T2) in ${\rm Pic}^0(\Gamma')[2]$? Not computed. The genus-0 question for $\Gamma'$ is open. Wall status unchanged; no root acquired.

### 2026-12-21 · Ampleness of $\mathbb Q^{\rm solv}$ is not the target (Claude Code)

* [Ampleness Ladder §1](../../Wall-Ampleness-Ladder.md), bookkeeping. The sufficient statements are (A4)/(A5): many $z\in\mathbb Q^{\rm solv}$ with $\alpha-z$ square in $\mathbb Q^{\rm solv}(\alpha)$. The analogue over $P$ is equivalent to the wall. The working form is inductive: IH$(<n)$ + (CV$_K$), one vanishing Elliptic Shifts character. No further variants (PLAN §0.1).
* [§2](../../Wall-Ampleness-Ladder.md) [proof-review]. **Prop. SP:** $C_f$ ($D\ge6$, group $\supseteq A_D$) is not dominated by modular, Shimura or Fermat curves, so no Heegner/CM supply of solvable points. With S98.1 and Offset Gonality, every known ampleness mechanism is blocked on $C_f$.
* Recommendation (§4): attack (CV) with a governing-field mechanism. Elliptic Shifts Theorem 1 is usable: its Sha input has an external Lean proof in openai/math, `lean/OAI/NumberTheory/ShaAV/Comparator.lean`. A text audit of the import closure is clean (`scripts/EXT_lean_closure_audit.py`); not yet kernel-checked here (2026-12-22).

### 2026-12-21 · The open step admits no covering rational or elliptic family (Claude Code)

* [Joint Families §§1–3](../../Wall-Joint-Families.md) [proof-review]. Forgetting the helper columns fibres $X_{n,r_0+k}/(N_h\rtimes S_k)$ over $X_{n,r_0}$ with fibre ${\rm Sym}^kD_Y$. Lemma 1: $\kappa(X_{n,3})=1$ for $n\ge5$, by a $t=1$ certificate in the $z$-differences [exact]; its Iitaka fibration is the cross-ratio $\lambda$, with abelian fibres. **Theorem U:** for $r_0\ge3$ the helper-varying variety is uniruled iff $k\ge g(D_Y)+1$ (honest: $g(C_Y)+1$). So the open step ($r_0=3$, $k=n-5$) has no covering rational family of solutions.
* [§4](../../Wall-Joint-Families.md) [proof-review]. **Theorem G:** with $r_0\ge4$ rational columns the helper-varying variety is of general type for every $k\le g-1$ (subadditivity over the general-type base).
* [§5](../../Wall-Joint-Families.md) [proof-review]. **Theorem E:** for $r_0=3$ and $k\le\min(g(D_Y)-1,2^{n-2}-n)$ there is no covering family of genus-$\le1$ curves. The images lie in the abelian fibres of $\lambda$. Every pair of rows collides along such a curve, so the $K/\mathbb C$-trace of ${\rm Jac}\,D_Y$ has codimension $\ge2^{n-2}-n+1$; function-field Mordell–Lang then contradicts density. [Script](../../scripts/WALL_joint_families.py) [exact].
* **Superseded on the diagonal.** [Sign Rank](../../Wall-Sign-Rank.md) [proof-review, base exact mod p] covers $r_0\le2$ as well for $m=n-2$, $n\ge6$. Individual points remain open.

### 2026-12-21 · The joint generator–helper variety is of general type (Claude Code)

* [Joint Variety §§1–3](../../Wall-Joint-Variety.md) [proof-review]. The simultaneous squares $w_{ij}^2=Y_i+z_j$ form a Kummer cover $X_{n,m}$ of the $K_{n,m}$ graphic arrangement. Its wonderful model has canonical singularities, and the discrepancy over the flat $L_{A,B}$ is $(a-2)(b-2)-1$. **Theorem B:** $X_{n,m}$ is of general type iff $\min(n,m)\ge4$. The proof is an exact certificate for $X_{4,4}$ plus induction by curve fibrations (Viehweg/Kollár). Projective witnesses (helper columns up to scalar, $X/N_h$): general type iff $n\ge5$. So with a fixed helper field the abelian-fibration mechanism of Elliptic Shifts Theorem 1 does not extend to a fourth form.
* [§4](../../Wall-Joint-Variety.md) [proof-review; base cases exact]. With the helper field varying, the quotients $X/S_k$ and $X/(N_h\rtimes S_k)$ are of general type for $n\ge n_0$. In the tables $n_0^{\rm proj}=2k+3$ for $k\le12$, and $n_0\le13$ for honest squares with $k\le8$. They are uniruled for $k>g(C_Y)$ resp. $g(D_Y)$. [Script](../../scripts/WALL_joint_variety.py) [exact].
* Scope: no covering families only (Cor. 5.1 unconditional; Cor. 5.2 `[proof-review]` via OpenAI's strong Bombieri–Lang, formerly conditional on Bombieri–Lang). Sporadic points and special subvarieties are untouched. The LP gap at $k=n-5$ is superseded by [C2 Induction](../../Wall-C2-Induction.md) and [Sign Rank](../../Wall-Sign-Rank.md) [proof-review, base exact mod p]. The §6 route of Elliptic Shifts (row scalars) and the $S_n$ quotient are not treated.

### 2026-12-21 · Cusp engines and power-class transfer (Codex proposals, assessed)

* [Cusp Engines](../../Wall-Cusp-Engines.md) §1 [proof-review]. Theorem C: sign changes of $\sum_j\lambda_j((t-p_j)^2+q_j^2)^{-3/2}$ are in $P$, read by `box_ymax` and the Reciprocal Sections circle readout. The exp, sine, power and parabola slope bases add $1/t$, $-1/\sqrt{1-t^2}$, $t^{r}$ and a constant.
* §2 [proof-review]. Theorem T: a step polynomial in real radicals of $F(t)$-rational functions ($F$ its data field) splits by Kummer class at its output. Its only arithmetic input is power-class coincidences of the radicand values. **Cusp and transcendental bases do not weaken the simultaneous-square demand.** Scope: single isolated points; not towers or two-parameter crossings.
* §§3–5 [proof-review]. Multiplicative dependence is 8-dial (B-ar); valuations apply over the data field, but only per $(m,n)$ and generator. $P_4$ common-kernel case proved (Lemmas Q4, K), bottom rung only. Gonality $\ge2^{k-1}$ (Lazarsfeld) blocks octic fibrations for $k\ge5$ under any presentation or cover. Do not schedule these lines further in their current form.

### 2026-12-21 · Two simultaneous rational shifts and an unramified character

* [Elliptic Shifts §§1–2](../../Wall-Elliptic-Shifts.md) [proof-review]. For every totally real $S_n$ input, $n\ge9$, twist at two primes of opposite Frobenius sign to obtain rational and relative rank on one split cubic. Doubling yields $Y=s^2,Y+A,Y+B$ squares in the presented field for fixed positive rational $A\ne B$ and dense primitive $Y$. This uses the December 19 number-field Sha finiteness preprint by citation. The remaining count at this slope is $n-5$.
* [§§3–5, 7](../../Wall-Elliptic-Shifts.md) [proof-review]. With those two squares prepare a degree-$k$ shift, $k=n-5$ for $n\ge10$ and $5$ at $n=9$. In $F=K\mathbb Q(t)$ the character of $t^{n\bmod2}(Y+t)$ is unramified everywhere, split at any prescribed finite primes, and kills classes extended from both subfields. Construct the helper by congruences. Without the rank input the same proof works with one square and the previous $k=n-4$ or $n-3$. [Script](../../scripts/WALL_elliptic_shifts.py) [exact controls].
* [§6](../../Wall-Elliptic-Shifts.md) [proof-review]. Even without a prior form, comparing two characters costs two equations of degree at most $\lceil n/2\rceil+1$. A common square class on the two orbits is sufficient by changing slope. Acquisition needs a successful comparison or the §5 witness, and the helper equations beyond eight are recursive tasks. For (9) it would suffice to force generation modulo 2 by the prescribed split primes and the two subfields while varying both the generator and the helper. No such choice has been proved.

### 2026-12-21 · Joint variation of generator and helper

* [Joint Witness](../../Wall-Joint-Witness.md) [proof-review]. For $n\ge15$ a rational choice of $u$ over generic coefficients requires joint degree $\ge2^{\lceil n/2\rceil-4}$ for one further shift and witness. This covers substitutions of arbitrary degree. Even a finite list of generically finite algebraic rules selecting $(u,G)$ in the input number field succeeds only on a thin set. Individual arithmetic choices remain open. Full $P$ only.
* [Second audit](../../Audit-Reciprocal-Lift-Second.md) [proof-audited]. Reciprocal Lift Theorems 1, 4 and 5 and Nearby Poles Theorem 1 pass. The new proof [proof-review] descends (8) to (9) for all transitive targets and gives fixed-generator finiteness for even a single pair test. A line of constant $u$ needs admissible specializations before one can claim dense failures on it.

### 2026-12-21 · Prescribed norms and one missing product

* [Reciprocal Lift §§4–6](../../Wall-Reciprocal-Lift.md) [proof-review]. Choose $u$ anywhere in the presented algebra and $s=(u-u^{-1})/2$. In every $n\ge9$ one can obtain $k=n-4$ (odd $n$) or $k=n-3$ (even $n$) positive shifts in a single $S_k$ orbit independent of the target. Equation (10) witnesses the product up to scalar and simultaneously enforces the individual norms. A proper nonempty subproduct square as in (8) gives all $k$ witnesses. The only smaller-degree readout is the totally real helper equation.
* For $A_n,S_n$ the test is the split of $P_*(U^2)$ into equal degrees. [Preparation](../../scripts/WALL_reciprocal_lift.py) and [recovery](../../scripts/WALL_orbit_test.py) [exact] check the identities. The real box contains dense failures for each input [proof-review]. Force an exceptional split with $D$ still the norm polynomial of the given $s^2$. Acquiring the general input remains open.
* [§§1–3](../../Wall-Reciprocal-Lift.md) [proof-review]. Smooth (RD$_f$) is excluded for $n\ge26$ when the target group is not a 2-group. The square equations extend to the split ambient surface, contradicting its Galois action. Branch separation on a normalization requires (4), with different bounds for ample components. Full $P$ only.
* **Audit 2026-12-21** ([Audit-Reciprocal-Lift-4](../../Audit-Reciprocal-Lift-4.md)) [proof-review]. Theorem 4 checks out step by step. Relation (8) is a degree-$k$ point on $C_D$ for $D$ the norm polynomial of $s^2$. This is the PLAN §0.3 exceptional shift with a relaxed field, not a smaller break. By Frey, a fixed generator admits only finitely many successful $R(0)$, and in odd $n\ge11$ a fixed helper serves only finitely many inputs. Do not search $R(0)$ or §6 factorizations at fixed $u$.

### 2026-12-21 · Two nearby poles

* [Nearby Poles](../../Wall-Nearby-Poles.md) §§1–4 [proof-review]. Full $P$ acquires the real generator from $n-3$ positive definite quadratic square witnesses at one slope. The change of pole has rank at most two and first derivative of rank one with nonzero trace after normalization. A real quadratic supplies a crossing even in the exceptional odd-degree case of Moving Line, without assuming lower degrees. The sufficient mixed shift count is $3D-10$ finite conjugates. [Exact placements](../../scripts/WALL_nearby_poles.py) [exact] include a case with no real line direction at either pole.
* §6 [proof-review]. Higher covers proposed in Double Offsets are excluded at every degree for a single offset source with rational base of slope degree $\le5$ or monomial slope up to projective changes, while any root of the totally real input is missing. The four-subset character spaces detect the root action. No $A_D$ hypothesis.
* §§4, 7 [proof-review]. The first square is available from the given algebra. Producing $n-4$ others at that same generator remains open. Isolated choices or a nonlinear form curve in (RD$_f$) escape §6. With just $n-4$ total forms, matching both pairs of projected lines as in §7 would suffice.

### 2026-12-20 · Unbounded products and the two square-witness curves

* [Double Offsets](../../Wall-Double-Offsets.md) §§1–3 [proof-review]. Two independent offset curves of degrees $k2^k$ and $e=m2^m$ give totally real symmetric inputs needing all $k+1$ radicals in one term when $k\le e<k2^k$, $k\ge3$. Reconstruct the first weights at one pole and the second drawing from the tangent equation. [Exact control](../../scripts/WALL_double_offsets.py) [exact] recovered both drawings, certified $S_{512}$ and all 512 crossings.
* §§4–5 [proof-review]. Translating the hidden roots left of all shifts makes the ordinary norm incompatible with every partner of the matching degree for those lifts. Moving the certificate to $V$ gives the plane equation (8) for all $f$, with totally real sections. All its points at infinity are real, excluding offsets from rational bases in this embedding.
* §§6, 8 [proof-review]. With even one branch orbit of size at least nine, rational-base offsets cannot draw any birational model of either (8) or $C_f$. The image field calculation forces a rational quotient by an elementary abelian 2-group defined elementwise over the available constants. For a higher cover, look for two distinct target subfields related by a deck transformation. This leaves (RD$_f$), other curves on $S_f$ and individual arithmetic hits open.

### 2026-12-20 · From prescribed squares to a conic crossing

* [Square Sections](../../Wall-Square-Sections.md) §§1–3, 7–8 [proof-review]. Full $P$ recovers weights, origin and ellipse from the unique relation in a fixed pole space. At $N=k2^k$ there is no linear relation even using ordinary radicals and reciprocals together. With $s^2=x$ the tilted conic gives $2N$ and requires a product of three radicals in this space. Symmetric, totally positive specializations in every $k\ge2$. The [two 64-degree controls](../../scripts/WALL_square_sections.py) and [128-degree tilt](../../scripts/WALL_square_tilt.py) passed [exact].
* §§4–5 [proof-review]. For arbitrary translated totally real $f$ of degree $D$, $k=2^{D-1}$ matches the same fixed shifts and degrees with a hyperplane on the cover adding $v(T)^2=x-T\bmod f$. Its $S_N$ field can be disjoint from the input splitting field. Obtaining $D$ distinct $x$ in $P$ supplies the final signed reciprocal drawing. One can force a term using every radical in the unique relation, excluding the conic representation with these poles. The construction of the polynomials alone leaves those roots unavailable by this argument.
* The positive target of §9 on unbounded products is answered in Double Offsets above. Acquiring the specific auxiliary roots is still open.

### 2026-12-20 · Extending the reciprocal drawing (Jason's question)

* [Reciprocal Extensions](../../Wall-Reciprocal-Extensions.md) §2 [proof-review]. Theorem G: the design-first norms extend to the full Ampleness Lemma 1 class (general positive definite forms, cubic Bézier base). Every real root is in $P$, witnesses come from weight derivatives, the group is $S_N$ with $N=(k+3)2^k$, and the image has dimension $3k+2$. [Controls](../../scripts/WALL_reciprocal_towers.py) [exact]. Still a thin class.
* §3 [proof-review]. Iteration adds nothing at the level of fields. Corollary R removes the "$k\le8$" limit of RS Theorem 4 (level-2 nonemptiness open). Prop. I: generic steps give no new symmetric fields, so targets enter only through special members (B-ar). Prop. Q: reciprocal varieties of dimension $\ge2$ dominate no curve of positive genus.
* §4 [proof-review]. Theorem D: descent to conjugate slots on $S_f$ is **equivalent** to the roots of $f$ lying in $P$. It is the wall target, not an intermediate step. Prop. K: the conjugate sum is not a tower function.
* §5. Open node (RD$_f$): curves on $S_f$ over constants retaining $A_D$ dominated by split reciprocal curves of gonality $>D$.

### 2026-12-20 · From a polynomial to an offset drawing

* [Reciprocal Sections](../../Wall-Reciprocal-Sections.md) §§1–2 [proof-review]. Full $P$ draws every isolated real zero of a weighted sum of reciprocals of square roots of positive affine functions. The number of terms is unbounded. For rational data (4), weight derivatives give simultaneous square identities in the input algebra before drawing.
* §§3–5 [proof-review]. The real-point conclusion of (MS-C) holds for smooth curves (6), including every real point above an available line. Gonality grows at least as $(m-1)2^{m-4}$. For each $m\ge4$ there is a symmetric projection with a totally real interval giving infinitely many linearly disjoint totally real $S_N$ splitting fields in $P$. [Drawings](../../scripts/WALL_reciprocal_sections.py) and [smoothness and group checks](../../scripts/WALL_reciprocal_curves.py) [exact] include the genus-101 curve with $N=80$.
* §6 [proof-review]. On a nonempty Zariski open of the $2k$-dimensional family (4) with $c=1$ and $k\ge5$, recover the shifts and squared weights up to permutation by arithmetic from the polynomial alone. A Wronskian argument makes the shifts real for totally real simple input, so the remaining equation has degree $k$ and is solvable in $P$ through $k=8$. [Rank and inverse checks](../../scripts/WALL_reciprocal_inverse.py) [exact] include the induction base. General implicit elimination is on paper.
* §6.4 [exact]. The [coefficient-only test](../../scripts/WALL_reciprocal_input.py) on [this input](../../scripts/WALL_reciprocal_input.json) uses the fixed family rule to recover an irreducible quintic, verifies the entire norm by rational traces and reaches all 80 real roots with full $S_{80}$. This construction supplies the shifts without adjoining any target root. Producing a presentation for an arbitrary input remains open.

### 2026-12-20 · Factoring the witness map into smaller steps

* [Offset Towers](../../Wall-Offset-Towers.md) §§1–5 [proof-review]. Assume the root action still contains $A_D$. Every nonbirational map from the linear-shift curve to a curve over the base has degree at least $2^{D-3}$ for $D\ge7$. This includes every line in the plane of forms. For the whole quadratic surface the corresponding minimum is at least $2+(D-6)\max(3,\lfloor D/4\rfloor)$ for $D\ge9$. These bounds exclude **direct** factorizations through any number of steps of degree $<D$.
* §§1, 4–5, 7 [proof-review]. For an auxiliary space mapping to the witnesses with degree $e$, a tower to rational parameters needs $e(d-1)\ge L_D$ on the curve and $e(d-1)>M_2$ on the surface. Galois steps over the base can have arbitrary degrees, with $d=2$ if all steps are Galois. This includes arbitrary orders of radicals after adding roots of unity.
* §§6–8 [proof-review]. A finite linear shift on a generic unordered input in a quadratic tower forces coefficient degree $\ge2^{D-2}L_{D-1}$ for every polynomial relation. For nonlinear curves the extra obstruction (8) assumes an individual geometric lift. General hyperplane sections fail that assumption. [Exact checks](../../scripts/WALL_offset_towers.py) [exact]. No conclusion on isolated choices or full real closedness.

### 2026-12-20 · Can one produce the simultaneous squares by degree descent?

* [Offset Gonality](../../Wall-Offset-Gonality.md) §§1–4 [proof-review]. For any $D\ge28$, every curve on $S_f$ outside the sign lines has geometric gonality $>D$. This closes the proposed curve induction in large degree, including individual curves of low self-intersection. It uses a genus estimate for square values of binary forms, interpolation at isolated points of intersections of quadrics and linear Kneser.
* §§5–6 [proof-review]. For $D\ge96$ a parameter curve of gonality $<D$ cannot vary the shift $r$ in the first-square construction while retaining a second distinct positive form. Varying the input one slot at a time also excludes any finite list of algebraic formulas of total degree $<D$ for this second witness on a dense set of inputs for $D\ge97$. [Exact checks](../../scripts/WALL_offset_gonality.py) [exact].
* §6.2 [proof-review]. The original finite linear-shift witness has exact minimum field degree $2^{D-4}$ over independent ordered slots. The lower bound applies to witnesses over the generic coefficients. The upper bound already uses the ordered roots.
* The remaining construction problem includes isolated arithmetic choices and towers of large total degree. A lower bound on total degree does not bound the degree of each step. No acquisition or nonmembership follows.

### 2026-12-20 · Constructing the slope with one fewer square

* [Moving Line](../../Wall-Offset-Moving-Line.md) §§1–3 [proof-review]. With lower-degree roots available, $n-3$ square forms at one slope suffice in every even degree. In odd degrees a computable gcd of degree $<n$ suffices with the same square count. A missing slope requires odd content degree $n\le h\le2n-9$ in (1), with the diagonal restriction in Theorem B. Theorem A gives the actual drawing, including singular outputs. This sharpens the $n-2$ requirement **under degree descent**.
* §3 guarantees the first form for any input. The additional $n-4$ forms must coexist at the same generator. No source for them yet. [Exact checks](../../scripts/WALL_moving_line.py) [exact] verify the endpoint formulas, with no claim of a new field solved. Full $P$ only.

### 2026-12-20 · Rational changes of generator before the sine crossing

* [Rational Generators](../../Wall-Rational-Generators.md) §§1–3 [proof-review]. For the scaled $T_n+aY+b$ test in the input algebra, allow $y=R(x)$ or $x=R(y)$ separately. Each dominates coefficient space exactly at $2d+3\ge n$, where $d$ bounds the degree of the rational function. For $n\ge3d+5$, $d\ge2$, the relative generic generator in either locus is unique up to scale and recoverable by arithmetic. The interval restriction still applies.
* At $n=2d+3$ the two finite counts in (2) are single orbits even over ordered inputs. For any fixed prior number field, a dense set of totally real rational $S_n$ inputs has these costs. In odd degrees $\ge13$ no tower of octic steps starting there prepares either change at that bound. This leaves $L$, larger steps and higher degrees open. §4 gives a finite-fibre decision criterion for interleaving real octic and solvable steps [proof-review].
* [Recovery script](../../scripts/WALL_rational_generators.py) [exact]. Both directions, endpoint supports, $S_{11},S_{14},S_{17}$ witnesses, and two residue-degree-one exclusions checked. This script searches rational maps with rational coefficients. The group algorithm of §4 is on paper. The general construction in $P$ and the $M,M_8$ walls remain open.

### 2026-12-19 · Successive crossings in full $P$

* [Dependent Crossings](../../Wall-Dependent-Crossings.md) [proof-review]. Theorems A–B separate a square root used in a sine coefficient from simultaneous fixed lists with arbitrary rational dependence, including Chebyshev degrees and sine widths through $2n-3$. Full $S_n$ in every $n\ge9$, then full symmetric trees at every prescribed finite height. The algebraic bound counts entire parallel rounds, with the first-round and exceptional-set quantifiers in §0.
* Theorems C–D recover hidden coordinates and the chain by arithmetic. [Exact tests](../../Wall-Dependent-Crossings.md#9-verification-and-use) [exact] include PARI/GP certificates for the two-level action and recognition after a fractional-linear change. The open step for arbitrary input is producing a suitable generator when these recognition tests fail. No transfer to $M,M_8$.

### 2026-12-19 · Steering for the offset line (Jason)

0. **Next action: the general square certificate.** Attack the open step of [Wall-Offset-Ampleness](../../Wall-Offset-Ampleness.md) §5 for totally real $S_D$ targets over $\mathbb Q$ (enough by item 8a, any $D\ge m$ by Cor. S3). Produce $z\in\mathbb Q^{\rm solv}$ of degree $>3D-8$ with $(-1)^Df(z)(X-z)$ square modulo $f$ over $\mathbb Q(z)$, without first solving $f$. Alternatively, prove a no-go for a named class of certificate constructions whose scope covers general $f$. Rules, acceptable outputs and the known obstructions: [`PLAN-wall.md`](../../PLAN-wall.md) §0.3.
1. **Parked: the Chebyshev-family label sub-line.** The Generators, Pair-Readout, Pair-Ramification and Affine-Readout entries below are scoped to two families whose real roots are already in $P$ (Generators §1). They are obstructions to named methods, kept with that scope. Do not extend them.
0a. **2026-12-19 session on item 0 ([Wall-Offset-Certificate](../../Wall-Offset-Certificate.md)) `[proof-review]`.** The square-class certificate is reparametrised by single forms: $S_f=\{w^2\in\langle1,X,X^2\rangle\}$, a smooth complete intersection of $D-3$ quadrics, of general type for $D\ge7$. Theorem P: $\deg_P(s)-2$ points of $S_f$ over $P$ itself suffice; over $\tilde E$ (the largest Galois-stable field with real part in $P$, which contains $\mathbb Q^{\rm solv}$) **one** totally real, totally positive definite form with $\ge D-2$ conjugates suffices. No-go theorems for all $f$ with group $\supseteq A_D$, over $\tilde E$: (G0) no curve of genus $\le1$ other than $\ell_0$ for $D\ge9$, via a Plücker bound for sign-free curves; (L) no curve of degree $<D$ for $D\ge11$ (`[exact]` window check, `scripts/WALL_certificate_window.py`); covering gonality $\ge D-4$ (BDELU). Curve induction (Prop. 5.1) would prove the wall. Its break point (CI$^\flat$): sign-free curves of degree $\ge D$ with gonality $\le D-1$. ~~Next: a Serrano/Reider argument that very general $S_f$ has none.~~ (withdrawn, see 0b)
0b. **2026-12-19 second session ([Wall-Offset-Kummer](../../Wall-Offset-Kummer.md)) `[proof-review]`.** The Reider step is withdrawn: G0 allows $\Gamma^2<0$, "very general" covers no target over $\mathbb Q$, and Cayley–Bacharach bounds only covering families. Theorem K: $S_f\cong\mathrm{Sym}^2(C_f)/V$ (generalised Kummer surface). Cohomology gives a line relation (R) for every $f$. With group $\supseteq A_D$ (Zarhin), the lines span NS, $\rho=2^{D-1}-\binom D2$, and $\Gamma^2$ is exact from the line profile. Theorem W: $A_D$-stable curves other than lines have degree $\ge\frac14\min_{|D-2w|\le\sqrt D}\binom Dw$ (21 at $D=9$, 1287 at $D=15$); sign-free ones have $d\ge63$ at $D=9,10$. Break point (CI$^{\flat\flat}$). **Next:** the low-$\Gamma^2$ regime (Kummer §7.1), then Reider in the explicit lattice (§7.2).
2. **Housekeeping: done 2026-12-19.** All three checks pass (outputs in `Wall-Offset-Certificate.md` §1). [Wall-Dependent-Crossings](../../Wall-Dependent-Crossings.md) `[proof-review]` was written by a Codex session that stopped at its usage limit at 18:42 on 2026-12-19. Its last action patched an assertion in `scripts/WALL_dependent_crossings.py`. The three checks of its §9 (`WALL_dependent_crossings.py`, `WALL_dependent_crossings.gp`, `WALL_recover_crossing.gp`) were **not rerun** after that patch. (Rerun 2026-12-19: all pass.) The note proves that one square root used as a coefficient beats any fixed menu of independent first-round equations (Theorem A, $n\ge9$), and gives $h+1$ round bounds in degree $n^h$ (Theorem B). It counts rounds in special families and is not on the wall map; do not extend it.

### 2026-12-19 · Full $P$ via offsets and solvable points

* **[Ramification for the first label](../../Wall-Pair-Ramification.md) [proof-review].** In both Pairs families for all $n\ge9$, any fixed finite list of covers over the parameter line or the ordered real marks with individual normalized ramification below the pair threshold (1) jointly fails outside finitely many inputs from a fixed number field. Includes fixed rational and elliptic pencils, fixed signed-offset levels by pole order, and polynomial dependence through degree eight on one real root at $n=9,10$. The signed group survives with the earlier Pairs auxiliary field and subsequent real degree-eight or solvable towers. Pair sheets attain the bound as abstract algebraic inputs. Before adjoining the discriminant square root, for any no-real-root $S_8$ octic even the normal closures of all real inputs individually of degree at most 27 preserve $A_8$ (§7). [exact] Checks in notes/algebraic/scripts/WALL_pair_ramification.py.
* **[Plane label](../../Wall-Affine-Readout.md) [proof-review].** One quartic expression in the rows separates all 15 affine structures of either orientation. Projective changes of the rows only rescale it. Even allowing projective changes of the output, Engine S at $p=8$ and cosine at $p=15,16$ fail outside finitely many parameters in both eight-row families [exact mod p] (notes/algebraic/scripts/WALL_affine_readout.py). The rational-input builder in notes/algebraic/scripts/WALL_affine_resolvent.py [interval][exact] returns both degree-15 polynomials using the drawn real marks and a square root. No legal root extraction found.

* **[Positive sum via pair labels](../../Wall-Offset-Pair-Readout.md) §§1–3 [proof-review].** Start after the real-root drawing of Wall-Offset-Generators §6. For $d=2m\ge8$ nonreal rows the minimum largest step for one positive sum over that base is 15 at eight rows and $\binom d2$ thereafter. This allows unrestricted real algebraic towers. One real affine label in degree 15 leaves a real septic and complex quartics. Otherwise $m-3$ real pair labels and the sextic finish suffice. The first step changing the signed group contains a subfield with at least $m$ real embeddings. If that step is primitive and all its real embeddings are drawable, the rows split in $P(i)$.
* **[Drawing tests](../../Wall-Offset-Pair-Readout.md) §§4–8 [proof-review].** The separated pair phases fail by off-diagonal matrix rank. The product (9) gives another generator after adding its inverse. Formula (10) recovers the positive sum on $(-2,2)$, but conjugates on one ray exclude direct Engine S at any frequencies. Two-power crossings and bounded offsets have the real-embedding bounds in §6, for proper cuts with the indicated whole point fields. Freely weighted sums can avoid local clustering. [exact] Checks in `notes/algebraic/scripts/WALL_offset_pair_readout.py`. The first legal drawing remains open.

* **Construction [proof-review]** in [Wall-Offset-Ampleness](../../Wall-Offset-Ampleness.md) §§1–3. Add a large circle offset, draw the desired signed ellipse offsets, subtract the circle offset and intersect horizontally. A circle about the crossing retrieves the previous point and hence the target slope even at a singular final point. This removes both extra hypotheses of `notes/algebraic/Y1a.md` Theorem R for this construction. The cubic Bézier base needs only $n-2$ positive definite forms square at the target in its degree-$n$ field.
* **Bound [proof-review].** For $E=\mathbb Q^{\rm solv}$ and a missing real $s$ of degree $n$ over $L$, at most $3n-7$ parameters $z\in\mathbb P^1(E)$ belong to any one square class of $s-z$ over $E(s)$, counting $\infty$ in the trivial class. Complex parameters give norms. Real ones give positive forms after sending the neighbors of $s$ to $0,\infty$.
* **Consequence [conditional].** $E$ ample implies $P=\mathbb R_{\rm alg}$. The curve $v^2\in\langle1,x\rangle$ in the projective root algebra has the point $[1]$ over $\mathbb Q$. No analogue for $M$ or $M_8$ follows. One solvable parameter of degree $>3D-8$ suffices in degree $D$. Section 5 gives a finite square test for $A_D,S_D$ and proves that there are also maximal-degree failures in every shift degree $\ge2$. The existence of an exceptional shift remains open. `[exact]` identities and singular endpoint in `notes/algebraic/scripts/WALL_offset_ampleness.py`.

* **[Author audit](../../Wall-Offset-Audit.md) `[proof-review]`.** A–C pass after making explicit the standing real algebraic assumption and the monic normalization for norms. Independent audit still pending. Existing Lean inputs built. Both scripts passed their exact checks.
* **[Fixed sweeps](../../Wall-Offset-Sweeps.md) §§1–5 `[proof-review]`.** Five regular levels with odd contact force genus at least two on every component parametrizing lifts of selected subsets of sheets. Over a fixed number field this leaves finitely many successful inputs even for reducible fibres. This applies to generic cuts on the indicated offset towers, including arbitrary fixed rational expressions in the coordinates under the nonsolvable-root hypothesis. Separate polynomial result for simple critical points with distinct values. A single exceptional input remains possible.
* **[Forcing a norm](../../Wall-Offset-Sweeps.md) §§6–8 `[proof-review]`.** In two infinite progressions of degrees we can draw an entire degree-$4n$ orbit and force its monic polynomial square modulo the target. Even so, every individual lift fails over the solvable closure of that orbit. At $7$ the opposite norm fails in even degree and a pair product fails in odd degree. The local test follows descent to the shift field. This only excludes the proposed norm shortcut. `notes/algebraic/scripts/WALL_offset_sweeps.py` `[exact]`.

* **[Pair products in nonnormal towers](../../Wall-Offset-Pairs.md) §§1–3 `[proof-review]`.** For each $n\ge5$ infinitely many members of the preceding Chebyshev families have exactly one relation among the $4n$ shifts over the solvable closure $B$ of the auxiliary splitting field, namely the full product. Even every proper nonempty subproduct fails on every pair of target roots in the target splitting field over $B$. The $2n$ positive offset forms have rank $2n-1$.
* **Cost of repair `[proof-review]`.** For any $A_n$ target over $B=B^{\rm solv}$, making $r$ independent classes of $B(s)$ square before acquiring $s$ up to solvable extension needs $r$ nonsolvable primitive affine steps in characteristic two in every refinement into primitive steps. This allows a drop in target group. Keeping $A_n$, the cost for $n-2$ of the above forms is exactly $2^{d(n-2)}$ in field degree before solvable closure, $d=n-1$ for odd $n$, $n-2$ for even. The fields exist with real generators. Each required real primitive step in these families then has $2^{d/2}$ real embeddings. An imprimitive step with too few real roots incurs an extra factor two by §1.5. The legal construction of the required fields is open. Seven checks in `notes/algebraic/scripts/WALL_offset_pairs.py` `[exact]`.

* **[One offset generator](../../Wall-Offset-Generators.md) §§1–3, 6 `[proof-review]`.** For the preceding Chebyshev targets put $X=(t-t^{-1})/2$, $t>0$, and $b=1$ even, $2$ odd. A translated hyperbola in $t^{n-b},t^{n+b}$ crossed with a power law gives every real root. For one $q$, use $\beta=(\sum_i\sqrt{q(\alpha_i)})^\nu$ with compatible signs and $\nu=1$ odd, $2$ even. Formula (4) recovers the entire witness. All real conjugates together split $f$, so one primitive signed-offset slope construction would suffice for all forms by drawing its real embeddings. The real-root-first construction draws all generators with at most six nonreal roots remaining. For $n\ge9$ a single positive residual squared sum of degree $2^{d-2}$ now suffices. The smaller step remains open.
* **[Drawing tests](../../Wall-Offset-Generators.md) §§4–7 `[proof-review]`.** In every $n\ge9$ infinitely many original examples exclude direct five-term readouts of both scalars through the specified low-degree relations, with no bound on the frequencies. The obstruction only applies while the scalar orbit persists. For fixed $f$ with distinct root squares and $\lambda\in K$ in $q=X^2+\lambda$, (9) excludes infinitely many successes for any fixed rational pencil ($n\ge8$) or any parallel level cut of the signed offsets in §5 ($n\ge10$). `[exact]` Ten proof-step checks in `notes/algebraic/scripts/WALL_offset_generators.py` and four decoder checks in `notes/algebraic/scripts/WALL_offset_resolvent.py`.

### Earlier work on pencils and trinomials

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
   - **2026-12-18 (`notes/algebraic/Wall-Isaacs.md`), four real embeddings force a decisive step `[proof-review]` + `[exact]`:**
     - Theorem I: let $\theta$ be real over a real field $E$, with group $G$, conjugation $c$ and solvable residual $G^\infty$. Suppose every $K$ with $c\in K\le G^\infty\langle c\rangle$ and $K\not\supseteq G^\infty$ has $\ge4$ $c$-fixed cosets ($m(\theta)\ge4$). Then every real $\mathcal T_M$-tower reaching $\theta$ (over any base) has a trinomial step $x^n+ax+b=h\cdot N_{E'/E_j}(g_0)$, with $q=[E':E_j]$ blocks of even size $r$, $\ge m$ of them $c$-stable, exactly one holding real roots (two). The same holds for $M_8$ when $q_{\min}>8$. For $c=1$ this is the decisive-curve theorem (§3.1).
     - Lemma 2: generic complex degree-$n$ trinomial data ($S_n\wr C_2$): $m\ge5$, $q_{\min}=n^2$. For $n=5$: $m=5$ at $(A_4\times A_4)\rtimes c$, index 25 (`scripts/WALL_isaacs_fixedpoints.py`, Goursat enumeration of all 319 $c$-stable subgroups `[exact]`).
     - **Correction to the previous bullet:** $\mathrm{CRT}_5$ is *not* free of Isaacs obstructions (`Wall-Complex.md` Remark 4.2 is wrong). Its first nonsolvable step is decisive with $q\ge25$, $n\ge50$: the same break point (N1-key) as the totally real quintic, on larger curves. No-go: towers whose trinomial steps all have degree $<2n^2$ never reach $\operatorname{Re}z$, over any real base.
     - $m\le3$ (no decisive step forced): quintics with 1 or 3 real roots (consistent with §2), sextics with 2 or 4 real roots, real-data $\mathrm{CRT}_6$ `[exact]`.
     - Next: N1-key as the common break point; find a base-specific invariant forbidding sign-admissible block points with $\ge4$ stable blocks.
   - **2026-12-18 (`notes/algebraic/Wall-Sym.md`), the target class shrinks to totally real $S_d$-polynomials over $\mathbb Q$ `[proof-review]`, on cited GJR17 Props 12.4, 13.3 and JR18 Lemma 3.3:**
     - Theorem S: every field between $\mathbb Q^{\rm tr}_{\rm symm}$ (compositum of totally real $S_d$-Galois extensions of $\mathbb Q$) and $\mathbb Q^{\rm tr}$ is PRC. The GJR hypothesis "weakly symmetrically $\mathbb Q$-stably PSC" is checked by Hilbert irreducibility with archimedean density.
     - Theorem S′ (with Lemma P, a proof that algebraic extensions of PRC fields are PRC, and S98.3): $F=\mathbb R_{\rm alg}\iff$ one root of every totally real $S_d$-polynomial over $\mathbb Q$ lies in $F$ ($d\ge5$ for $M$, $d\ge9$ for $M_8,P$) $\iff$ every $S_d$-family $h(T,Y)$ over $\mathbb Q$ with a totally real fibre has infinitely many rational members with a root in $F$.
     - Cor. S3: any threshold $d\ge m$ suffices, so the wall has no first open degree (source-reading). Cor. S2: $W_\mathbb C\iff$ every $S_d$-polynomial over $\mathbb Q$ has a root in $T_\mathbb C(\mathbb Q)$ ($\mathbb Q_{\rm symm}$ PAC, Fried–Jarden 18.10.4).
     - Consequences: non-symmetric totally real targets ($A_n$, $\mathrm{PSL}_2(8)$, $\mathrm{PSp}_4(3)$) are not needed by any proof; the base-field rows of INDEX §2 follow from the $\mathbb Q$-list. Disproof: a $\mathbb Q$-family of totally real $S_d$-fields missed cofinitely on an interval. This completes the L2-arithmetic inventory item of `Wall-Arith.md` §6: the strongest known global-field existence theorem gives a target reduction, not a construction.
     - Next: Thm S′(4), "infinitely many members of each family", is the untested middle ground between L1 (uniform in the parameter, excluded conditionally) and pointwise; N1-key unchanged.
   - **2026-12-18 (`notes/algebraic/Wall-Members.md`), member selection is not a middle ground `[proof-review]`:**
     - Thm S″: "infinitely many members" $\iff$ "**one** member" per family. A family with finitely many hit members reparametrises ($T=t_0+\varepsilon s^2$) into one with none. Disproof shape sharpened: a $\mathbb Q$-family of totally real $S_d$-polynomials **entirely** missed by $F$.
     - Lemma R: every curve over $K\subseteq\mathbb R$ with a real oval is the root curve of some $h\in\mathcal H_K$ (geometric = arithmetic $S_d$) whose zero fibre lies on that oval. This uses real Jacobi inversion on one oval (sumset argument) and the general-pencil lemma. No Hilbert irreducibility is needed.
     - Thm R: if every $h\in\mathcal H_K$ has a hit member over $K=\mathbb Q(c^0)$ ($c^0$ generic), then the real root of $f_{c^0}$ is in $\mathcal T_M(K)$, via the twisted trinomial curve $V_f$ (S91.2 mechanism, $r=1$), so $\mathrm{RD}(n)\le1$. Base-agnostic member-selection proofs are excluded conditionally, even with base-dependent members. Linear-in-$T$ families do not transfer, but they are hit for free.
     - Consequence: the freedom in S′(4) is the freedom of (MS-C). Lead S is closed except for its outreach question. N1-key is unchanged. Its one-variable rung $A^{(0)}$ needs a property of tower curves, not of decisive curves.
   - **2026-12-18 (`notes/algebraic/Wall-Twist.md`), decisive steps are specialisations of fixed dessin covers; N1-key restated without the target `[proof-review]`:**
     - Thm T: the decisive curve is the twist of a fixed curve $W_\Pi=X_n/B_\Pi$ over $\mathbb Q$ by the target's Galois set. The family is isotrivial, which corrects `Wall-Arith.md` §5. Mordell over function fields does not apply. Points over $k(C)$ are equivariant maps $\tilde N_C\to W_\Pi$, finite per tower curve by de Franchis.
     - Thm Y: $\mathcal T_M(E)$ is 4-real-free $\iff$ (Y-av)$_E$: no intermediate field has a decisive point on any of the countably many fixed dessin curves $Y_\Pi=X_n/N_\Pi$ over $\mathbb Q$. (Y-av)$_{R(t)}$ gives N1 for every 4-real target at once; (Y-av)$_\mathbb Q$ is a target-free disproof shape.
     - Cor Y2 (unconditional scoped no-go): over $k(Y_{(2q;q,2,0)})$ one real trinomial step reaches a totally real $S_q$ element. So no argument valid for all function fields of real curves proves N1, and the needed property is reachability from $R(t)$ itself. Local and fixed-point obstructions are void: real radicals kill inertia, and over henselian bases $\mathcal T_M$ is real closed.
     - Restated break point (Y-av)$_{R(t)}$: no real tower curve over $\mathbb P^1_R$ maps sign-admissibly and nondegenerately onto a $Y_\Pi$. First instance: the real quadratic factorisation $\lambda(u)$ of $Z^{10}-uZ+u$ is in $\mathcal T_M(R(u))$ $\iff$ the real parts of all its nonreal roots are (silent targets, $m=2$). So real-data $\mathrm{CRT}_{10}$ over $\mathcal T_M(R(u))$ would refute (Y-av).
   - **2026-12-19 (`notes/algebraic/Wall-BaseChange.md`), silentness is not stable under reachable base change:**
     - Lemma 1: Theorem I applies over any reachable intermediate base, so silentness must be measured by $m^*=\sup_{E_*}m(\theta/E_*)$. Directly reachable elements (trinomial roots) stay silent.
     - Thm B: $(S_{2k},c)$, $c$ fixed-point-free, is 4-real for every $k\ge4$ ($k=4,5,6$ `[exact]` GAP, `scripts/WALL_basechange_fpf.g`; $k\ge7$ `[proof-review]`); $k=3$ fails ($m=2$).
     - Cor B1/B2: real-data CRT for $S_n$ trinomials with $\ge8$ nonreal roots is decisive-hard. For $Z^{10}-uZ+u$ over $R(u)$, adjoining the two real roots makes each $\operatorname{Re}z_k$ 4-real ($m=4$, $q\ge15$). So **one** real part in $\mathcal T_M(R(u))$ refutes (Y-av)$_{R(u)}$, and the `Wall-Twist` §4 label "silent, RD type" is superseded. The break point (Y-av)$_{R(t)}$ is unchanged.
   - **2026-12-19 (`notes/algebraic/Wall-RD.md`), what an RD-unbounded hypothesis proves (Jason's question):** over $\mathbb Q$ only method exclusions and a shape constraint. Thm W: a single template working on a Zariski-dense set of rational degree-$n$ coefficient vectors gives $\mathrm{RD}(n)\le1$ (unconditional). So if the wall holds and $\mathrm{RD}(n)>1$, $M$'s constructions are Zariski-wild, and the complexity of a library covering height $\le B$ grows at least linearly in $B$. Positive RD consequences are non-closure theorems over transcendental bases and the first-order independence of "trinomial IVT $\Rightarrow$ RCF". RD can neither prove nor disprove the wall `[proof-review][conditional]`.
   - **2026-12-19 (`notes/algebraic/Wall-Review-2026-12-19.md`), review and audit:** Theorem I, Theorem B ($k\ge7$) and Cor. Y2 are sound `[proof-audited]` (same-model-family session). Gap: `Wall-Arith` §0's $\mathcal T_M(\mathbb Q)=M$ is unproved; use $\mathcal T_M^L$ for membership claims. **The map is frozen** (PLAN-wall §0.1, AGENTS §5.7): no further restatements of (Y-av) or new RD-conditional exclusions. Next: R5, a direct attack on (B-ar) (a measure that drops around the W3 loop), plus a consolidated audited write-up. (Y-av)$_{R(u)}$ is a methods node only. Outreach is withdrawn (Jason).
   - **2026-12-19 (`notes/algebraic/Wall-Loop.md`), R5 session 1 `[proof-review]`:** the W3 loop written with exact degrees (`scripts/WALL_loop_numbers.py` `[exact]`). Degree, $m$ and the 2-part are not decreasing measures. The degree drops only at $D\le5$ (gon$(T_D)\ge(D-2)!/2$). **Theorem K:** for $D\ge6$, Galois-stable pencils on the Tschirnhaus curve have nonsolvable monodromy, and equivariant chains stop at genus $\ge1+D!/168$. Bring–Jerrard is the $D=5$ stable icosahedral pencil, so it has no analogue for $D\ge6$. Lemma K.4: every solvable pencil factors equivariantly. New break point (GP): non-stable solvable pencils over $kL$. Next: the (GP$_6$) test, then the primitive-pencil Riemann–Hurwitz attempt.
   - **2026-12-19 (`notes/algebraic/Wall-Loop2.md`), R5 session 2 `[proof-review]`:** descending pencils are stable or **free** (Lemma O), so the (GP$_6$) test is void. (GP) needs solvable *arithmetic* monodromy (Lemma A). **Theorem F:** if the maximal free intermediate curve has genus $\ge1$, then $N_f\subseteq\hat\kappa_Dk^{\rm solv}$, which over $\mathbb Q$ leaves finitely many targets. The stable segment is pullback type of degree $\le\lfloor42\chi_D\rfloor$ (module type excluded, `scripts/WALL_loop2_module_type.g` `[exact]`). The free step is a primitive affine pencil with $1+\sqrt{g(Y)}\le n\le168(g(Y)-1)$ ($p\ge173$), and rigid such pencils serve finitely many targets. New break point (GP$_0'$): positive-dimensional families of free primitive affine pencils on finitely many fixed curves. Next: a rigidity attempt with fixed source.
   - **2026-12-19 (`notes/algebraic/Wall-Loop3.md`), R5 session 3, full toolkit `[proof-review]`:** Lemma O, Lemma A and Theorem F extend from solvable auxiliaries to the section class $\mathfrak S_D$ (no section $\cong A_D$), which holds every auxiliary the $P$-toolkit can build without $A_D$; the class is sharp (general $S_n$-pencils, $n\ge D$, always give points). First-$A_D$-step lemma: every $P$-tower meets $A_D$ first in an engine of degree $\ge D$ over an $\mathfrak S_D$-base. Prop. B's only genuine use of solvability is replaced by Neftin–Zieve (2403.17167 Thm 1.1): the free primitive pencil has bounded degree, rigid ones serve finitely many targets, branch (β) closed. Lemma T (trace criterion): fixed-point-free branch cycles force rigidity. Thm K$_\delta$ extends the Klein boundary to the surface/3-fold engines via Cremona finite subgroups ($D\ge7$, $D\ge8$). Escape for $P$: non-$A_D$-stable curves in the Tschirnhaus 3-fold, which is Fano iff $D\le7$ `[exact]` (`scripts/WALL_loop3_numbers.py`). Break point (GP$_0''$): $A_D$-stable isotrivial Hurwitz families of free primitive $\mathfrak S_D$-pencils on finitely many fixed curves.
   - **2026-12-22 (`notes/algebraic/Wall-Tschirnhaus-Stable.md`), R5 line, Loop3 Next (2) `[proof-review]`:** (1) $V_{D-m-1}$ is a smooth complete intersection for all $m<D$ ($\gcd(F,F')\mid Dq-Xq'$), so $K_V=\mathcal O(c_m)$ and $\operatorname{cov.gon}(V)\ge c_m+2$ (BDELU Thm 1.10); $\ge D$ from $D=8$ (surface) and $D=10$ (3-fold) `[exact]`. (2) Theorem SR: Fact 0 acts on the Hilbert point of a curve over an $\mathfrak S_D$-field. Outside finitely many targets (per degree bound), a curve with a closed $S_D$-invariant property is $A_D$-stable or moves in an $A_D$-stable family covering an $A_D$-stable subvariety of dim $\ge2$; rigid non-stable curves serve finitely many targets. (3) Theorem Q ($x^D=$ quadratic, $D\ge8$): no pencils of degree $<D$ on curves of $V_f$ over $\mathfrak S_D$-fields; degree $\le c_2+1$ reduces to (GP$_0''$). Theorem C ($x^D=$ cubic, $D\ge10$): the same except through non-canonical $A_D$-stable surfaces $V\cap\{\Phi=0\}$ ($\deg\Phi\ge D-3$). New break point (c$'$) ⊊ Loop3 (c). Scope: one step, Hilbert-generic, exceptional set finite per degree bound.
   - **2026-12-22 (`notes/algebraic/Wall-Tschirnhaus-Adjoint.md`), R5 line, TS Next 1 `[proof-review]`:** Lemma A (Jacobian ideal ⊆ adjoint ideal, valuative proof). An irreducible $A_D$-stable surface in $V_{D-4}$ is $S_D$-stable (symmetric $\bar\Phi$) or chiral (image totally tangent to the discriminant). Theorem D: for $S_D$-stable $S^*$, $G_j=\pi^*\partial_{e_j}\bar\Phi$ lies in $\operatorname{adj}(S^*)$ wherever coordinates are distinct ($V\to V/S_D$ étale), so under a diagonal condition $(\star)$, $\operatorname{cov.gon}(S^*)\ge c_3+D-1$ whatever the singularities off the diagonal. Prop. T gives $(\star)$ at rational points and transversal-product points. Break point (c$''$) ⊊ (c$'$): chiral surfaces, or bad singularities on the diagonal with non-simple discriminant contact. Tangent fields of $V$ fail (invariant fields start at degree $(D-3)(D-4)-1$, `[exact]` $D=8,9,10$). Scope as TS Thm C.
   - **2026-12-22 (`notes/algebraic/Wall-Chebyshev-Moment.md`), R5 line on the goal-equivalent engine `[proof-review]`:** Remark R: the TS/Adjoint engines $X^D-q$ ($\le m+2$ real roots, Rolle) never reach totally real targets, so those exclusions are automatic there. Lemma Q: $\gcd(f,f')\mid n^2(1-(ax+c)^2)-a^2(1-x^2)$ for $f=T_n+ax+c$. Prop S: $\bar M_n$ is normal, with singularities exactly the Humbert-curve cones above $(0,\pm1)$ (discrepancy $3-r$; S118.4 explained). Theorem K: cov.gon $\ge\gamma_n\sim n^2/4>n$ ($n\ge9$), repairing the S94.4 $M_{n,K}$ row. Lemma 4′: TS Thm Q(b) is a full exclusion and Thm C has no (GP$_0''$) clause. **Theorem Ch:** the TS one-step exclusion holds on $\bar M_{n,f}$ for pencils of degree $<\gamma_n$, for **totally real targets too**. Prop N: the Engine S $(p,1)$ model is non-normal along a divisor ($(p-2)!$ branches); break point (ES-c). Checks `[exact]` in `notes/algebraic/scripts/WALL_chebyshev_moment.py`.
   - **2026-12-22 (`notes/algebraic/Wall-Engine-S-Conductor.md`), R5 line, (ES-c) `[proof-review]`:** Lemma D: for $b_4\ne0$, $\gcd(F,F')$ divides the quartic $R=rq-4p^2b_4z^2$, so the deficiency is $\le4$ off $\Sigma_0$ except at $F=(z^p+c)^2$. Theorem 1: $\operatorname{Sing}W_p=\Sigma_0\cup\{\delta\ge4\}$. Lemma C: the conductor along $\Sigma_0$ is $\binom{p-2}2$ per branch ((ES-c) settled; the tangent cone is the reduced CI $e_1=\dots=e_{p-2}=0$). Props 4.1–4.2 resolve $\Sigma_{00}$ and $P_*$; Prop. O: the other deficiency-4 points are ODPs. **Theorem K$_S$:** cov.gon$(W_p)\ge q_p+2\sim n^2/8$, $>n=2p$ for $p\ge8$ (S94.4/S118.4 Engine S row repaired). **Theorem Ch$_S$:** the one-step exclusion holds for Engine S ($n=2p\ge16$, totally real included) except via $A_n$-stable surfaces: break point (ES-s). Checks in `notes/algebraic/scripts/WALL_engine_s_conductor.py`.

1. ~~**Recover & test the unfinished Codex turn-[179]–[180] thread.**~~ **Done 2026-12-14** (`notes/algebraic/LeadA-sparse-auxiliaries.md`). The three-prime $S_n$ lemma (Newton-polygon $q$-cycle, Eisenstein, slope-$\tfrac12$ transposition) is proved and certified for fixed-coefficient families in infinitely many degrees `[proof-review][exact]`. It **fails the relevance test**: a root of $F(t,t^N)$ is a point of $\{F=0\}$, so obtaining it is `(MS-C)` again. The shapes we can solve carry only curves whose points are already dense. Closed; not a route.
2. ~~**Genus-5 Humbert square-class question over $M$ (`real-points.md` §6).**~~ **Demoted 2026-12-14** (`notes/algebraic/LeadDF-triage.md` §1). Any instance presupposes a totally real quintic outside $M$, so it is not a disproof route. It stays open as an intermediate density question. Its sub-question is whether the Humbert curves of rational $S_5$ quintics have $L$-points.
3. ~~**One totally real $A_9$ or $S_9$ field in $M_8$ alone.**~~ **Triaged 2026-12-15** (`notes/algebraic/LeadB-M8-benchmark.md`). Bound (3) of `decisive-curves.md` at $m=9$ puts every decisive step on $X_n/B$ with $n\ge18$. The cheapest case, $(18,9,2)$, has gonality $\ge 56{,}307$ and genus $6{,}136{,}613$. At $n=18$ it is a trinomial root algebra with a fixed-point-free involution. A rational sieve found nothing, with controls passing `[exact]`. Either direction is `(MS-C)` for $M_8$. Not a work item.
4. ~~**Audit `sparse-degrees.md` §§2–5**~~ **Done 2026-12-15** (`notes/algebraic/Audit-sparse-degrees.md`). Every step re-derived. I found no gap that affects a statement. The Hilbert-square pairing is what makes "index one over $\mathbb{Q}(i)$" enough. Three one-line repairs: smoothness at nonreal support needs the separate generic perturbation; shrinking in §4 may drop the $B(i)$-point; $m \ge e$ suffices in §5. The identities are checked in `scripts/audit_sparse_degrees.wl` `[exact]`. Source §6 ($U$) was not in scope.
5. **Audit `real-points.md` §§2–4** (genus 2–5 density over $M$, Humbert exception) before building further on it. Optionally also `sparse-degrees.md` §6 ($U$ closed under real cyclic steps, $U \cap \mathbb{Q}^{\mathrm{tr}}$).
6. ~~**Ideation: can $M$ or $P$ meet the "trivial class mod $k$-th powers" conditions** (Humbert square class, $A_9\ r=5$ cube class)?~~ **Done 2026-12-15** (`notes/algebraic/Class-conditions-kummer.md`). Both are $F$-points on Kummer–Veronese varieties $x^k\in vF[\theta]_{\le m}$, with $K_X=\pi^*((n(k-1)/k-m-1)H)$. The Humbert condition is exactly two-cover descent on the genus-2 curve $w^2=\pm f(x)$ (Hast 2020). Over $L,M,P$ every admissible class is hit by a degree-2 divisor, since the ambient dP4 has dense points, so the obstruction is $\Theta\cap(c+2J(M))=\varnothing$ `[proof]`. Over $M$, one point gives density through the osculating degree-5 projection; two $S_5$ examples were checked `[numerical]`, conditional on the quintic theorem. The cube class has a general-type ambient ($K=\pi^*3H$), so it is strictly harder. No route; item closed.
7. ~~**Spin-off: $F$ trinomial-closed and $F(i)$ PAC $\Rightarrow$ real closed?**~~ **Triaged 2026-12-16** (`notes/algebraic/Triage-Fi-PAC.md`). No converse to Prestel's "PRC $\Rightarrow K(i)$ PAC" was found in the literature. The $\mathbb{Z}/2*\hat{\mathbb{Z}}$ idea is void: by Haran–Jarden every projective Artin–Schreier structure occurs for a PRC field. Results: Weil restrictions never dominate curves of genus $\ge 2$ `[proof]`; genus one gives pairs $\Rightarrow$ points over any Euclidean quartic-closed $F$ by halving in the $-1$ twist `[proof]` (reproves `S85.2`/`S115.1` over $M$); on genus $g$, pairs become points at the price of $r=2$ roots in degree $\le g+1$ `[sketch]`, i.e. `(MS-2)` in degree $\ge 630$ on decisive curves. Same wall. Remaining: the trinomial-free expert question (Q-a) "$K\subset\mathbb{R}$, $K(i)$ PAC $\Rightarrow K$ PRC?" (yes would give $\mathbb{Q}^{\mathrm{solv}}$ PAC $\Rightarrow M=\mathbb{R}_{\mathrm{alg}}$); whether to post it is Jason's decision.
