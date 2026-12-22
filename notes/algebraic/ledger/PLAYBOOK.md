# Algebraic Research Playbook & CAS Hygiene

> **Notation (2026-12-22, `AGENTS.md` §2.1):** text dated before 2026-12-22 writes $P$ for $P_{\mathrm{Alg}}$ (the algebraic PowerPoint-constructible numbers) and $P_{\mathrm{all}}$ for $P$ (all `PConstructible` reals). New entries use the new names.

Distilled from 123 Claude sessions (`Workspace and pitfalls.md`, `Condensed summary` §5), repo notes (`D0`–`R3`), and 8 Codex sessions. Read the **Pre-Flight Checklist** before running any new computation or proof search.

---

## 1. Pre-Flight Checklist (Every New Attack)

1. **Name the forcing mechanism BEFORE computing.** Historical list of mechanisms that actually produced points: (i) jointly linear dials (linear algebra); (ii) quadrics over a Euclidean field; (iii) Hasse–Minkowski on a conic/quadric over $\mathbb{Q}$; (iv) a low-degree scheme that visibly splits (e.g., 9 points on a cubic, R5); (v) dense $P$-points on a $P$-dense Fano/CY locus. Every bare degree count without a forcing mechanism came back huge with full monodromy ($65, 180, 198, 1680, \ge 2638, \ge 73963$).
2. **Relevance test (Codex turn [142] / Claude `S115.7`):** Ask explicitly: *does this acquire an actual missing root with the permitted operations?* Flag diagnostic reductions and curve-density-only results honestly.
3. **Charpoly-endpoint check (`S51.1`):** Write the exact nonzero degrees of the endpoint characteristic polynomial and match it against a verified toolkit engine (`FRONTS/engines-and-ppt-primitives.md`). In degree $n$, $V_k = \{p_1 = \dots = p_k = 0\}$ feeds $x^n = (\text{deg } n - k - 1)$ — padding never reduces the codimension of a fixed-parameter engine.
4. **Degree, dimension, and canonical-class budgets first:** Compute expected dimension $-K \cdot C + (n-3)(1-g)$, canonical class $K_X = \mathcal{O}(m)$ (one-cut chains need $K \le \mathcal{O}(6)$; `cov.gon ≥ m + 2`), and chain budgets ($n - 2 - \Sigma$ for lines, $2n - 2 - 2\Sigma$ for conics).
5. **Real-signature & Hermite filter:** Check trace-form signature $(r+s, s)$ on $K \otimes \mathbb{R} \cong \mathbb{R}^r \times \mathbb{C}^s$ before searching.
6. **Mandatory controls:** Run a **predicted-failure control** (e.g. Rolle-forbidden signature $r = 7$ next to $r = 5$), a **planted positive control** (must hit $10^{-16}$ / exact identity), and use **dense** test fields (never sparse fields like $x^{10}+x^3-2x+1 \in V_6$ or $\prod(x-a_i)+c$, which is degenerate for all top-coefficient routes!).
7. **Quote black-box facts verbatim, side conditions included** (e.g., fact 7 covers $[-1,1]$ only!).
8. **Precision rule:** Floats for discovery only; exact integer/rational/mod-$p$ or outward-rounded interval arithmetic (`mpmath.iv`) to claim a result. Never pass a constant through a Python float inside a high-precision normalization (`S122.1`).

---

## 2. Structural Mathematical Filters

- **Hermite / Trace-Form Isotropy (`S45.1`, `S93.1`):**
  - Trace form $T(u,v) = \operatorname{Tr}(uv)$ has negative index $s$ on $K \otimes \mathbb{R} = \mathbb{R}^r \times \mathbb{C}^s$.
  - *Isotropy lemma:* $p_{2m} \equiv 0$ on real subspace $\Lambda \implies \Lambda^m$ isotropic $\implies \dim \Lambda^m \le s$ (nondegenerate line needs $s \ge m+1$).
  - *Coupled isotropy (`S93.1`, audited `S117.5`):* $p_1 = \dots = p_{2m} \equiv 0$ on $\Pi \implies \Pi + \dots + \Pi^m$ isotropic and $\perp 1$, $\dim \le \text{Witt index}$. Always use the **odd** power sums too!
  - *Sign lemma:* A positive numerical minimum (like $p_4 \ge 0.12|y|^4$ on lines in $V_3$ for $r=5$) is the cue to look for a radical on $\langle 1, \Lambda, \Lambda^2\rangle$.
- **Power-curve / Lacunary Filter (`S71.2`):** Read $y^q = x^p$ in its own parameter $(c^q, c^p)$: crossing polynomial $F(c^q, c^p)$ immediately reveals missing exponents. Two consecutive missing exponents $\implies$ no totally real member (Descartes); vanishing top coefficients $=$ power sums of $1/c$.
- **$P$-Linear-Space Cost (`S123.1`–`S123.2`):** Ideal of a Tschirnhaus variety has lowest degree $=$ lowest weight of the row's coefficient ideal. Finding a $P$-linear space through a $P$-point of a hypersurface $H$ costs $(\deg H)!$, so only **cubics** ($a_3 \in I$) work.
- **Over $P$, check $P$-gonality, NOT genus (`S85`, `S103`):** Faltings does not apply to the infinite non-finitely-generated field $P$. For versality over $P$, complex-geometry / dimension / essential-dimension obstructions are vacuous on isotrivial twisted targets (`S41.1`, `S101.2`); only real-signature obstructions or Galois/ramification/gonality obstructions bite.
- **Degeneration & $p$-field Checks:**
  - *Brassil–Reichstein / $p$-fields (`S70`–`S71`):* Failure over a valued $p$-field kills every field-independent / prime-to-$p$ transfer.
  - *Multiplicity prime to $p$ at a rational point is an INPUT, not an obstruction* (`S69.1`).
  - *First group drop $\ne$ first root acquisition* (`decisive-curves.md`): check transitive proper subgroups like $D_{10} \subset A_5$.
  - *Disjointness $\ne$ descent* (`independent-auxiliaries.md`) and *open-box density $\ne$ exact locus membership* (`sparse-degrees.md`).

---

## 3. CAS & Computational Recipes

### 3.1 Exact mod-$p$ Elimination (`Singular` / `msolve`) — Default for 0-Dim Slices
- Prefer exact mod-$p$ counts over random-start Newton lower bounds: seconds, exact `vdim`, squarefree check, and irreducibility over $\mathbb{Q}$ by intersecting factor-degree subset sums across ~15 primes on the **same integer slice**.
- **Reduce before computing:** Use Cramer kernel bases or symbolic determinants instead of 24-variable kernel systems. Run `fglm` + `factorize` *before* `radical`.
- **Silent traps:**
  - **Singular:** Constant subexpressions evaluate in machine ints and silently overflow — reduce every constant mod $p$ in Python or make parameters ring variables with $a - a_0$. Parenthesise powers (`X^2/4` parses as fractional exponent!). `sat` returns a list in 4.3.x.
  - **msolve:** Silently misreads integers $\gtrsim 2^{31}$ (reduce mod $p$ in Python first!) and rejects parentheses (expand via Singular).

### 3.2 PARI/GP Exact Arithmetic — Silent-Failure Catalogue
- **Variable priority (#1 bug):** Earlier variables have higher priority (`x` highest). Always declare `X; l; L; z;` first, then the field variable (`y`), then `t`.
- **`default(parisize|parisizemax, ...)`** must be on its own line in the caller (silently dropped if chained on the same line or inside `read()`).
- **`factormod(f, p, 1)`** returns `[degree, multiplicity]` rows, NOT factors — use `factormod(f, p)[,1]~`; always `lift` `t_INTMOD` first; guard `polgalois` with `polisirreducible`.
- **`D % p`** on rational $D$ with $p \mid \text{den}$ aborts silently — clear denominators (`f/content(f)`) and skip primes dividing $\operatorname{disc}\cdot \operatorname{lc}$.
- Run as `gp -q < file.gp` with an explicit final `quit;`; parenthesise every interpolated expression when generating GP from Python (`-5^2 = -25`; `x - -3` syntax error).
- High-value PARI primitives: `padicfields` (flag 1, complete local field tables), `matkerint` + iterated `qfsolve` (exact Witt decomposition), `polredbest` (instant even at 144-digit height), `bnfisnorm`.

### 3.3 Monodromy Solving, Damped Gauss–Newton & Krawczyk Certification
- **Monodromy beats random starts by 10–100$\times$** (181 from 12,000 starts vs $\ge 2638$ from 25 loops). Keep step $\le 0.02$, check corrector contraction & condition-number jumps, require moving base points to return on loops (track in root coordinates with column scaling when possible).
- **Underdetermined real searches:** `scipy.optimize.least_squares(method='lm')` refuses underdetermined systems — use damped minimum-norm Gauss–Newton with random affine gauge rows, analytic Jacobians (DFT on $2d+1$ nodes for power sums along a curve), and print **singular values** (never thresholded ranks).
- **Krawczyk interval certification (`mpmath.iv` or outward-rounded integers):** Fix $n - k$ dyadic/rational coordinates, verify $\|Bf(c)\|_\infty$ and $\sup_{\text{box}} \|I - B\,Df\|_\infty < 1$ on the box (proving contraction + isolation + smooth real solution), certify inertia on both sides of a simple determinant root, and print every check explicitly.
- **Certified Galois groups:** `polgalois` up to deg 11; Dedekind/Frobenius cycle types ($n$-cycle + $(n-1)+1$ + transposition = exactly one even part equal to 2 $\implies S_n$; Jordan prime cycle $N/2 < q \le N-3 \implies A_N$). In GAP, `ConjugacyClassesMaximalSubgroups(S_9)` misses $\mathrm{P\Gamma L}(2,8)$ (maximal only in $A_9$!) — always include $A_n$'s transitive maximals.

---

## 4. Top Numerical & Convergence Traps

1. **Pairing spaces & zero coordinates:** Line/conic searches on $L_{135}$ converge mostly to $z_i = -z_j$ or $z_i = 0$ (no $P$-points for 2-transitive $G$). Always print ratio classes $[Q_i : v_i]$ and filter pairing components (including residual lines!).
2. **$E$-lines vs $S_{\mathrm{ord}}$ lines:** $\operatorname{rank}[1, Z^2, Za, a^2]$ is $3$ on $E$, $4$ on $S_{\mathrm{ord}}$ (threshold $sv_4$ at $10^{-3}$, not $10^{-7}$, or test $\operatorname{disc} g = 0$).
3. **`NaN` passes `norm > tol`:** Always assert `isfinite`.
4. **Float root counts overcount near degenerations:** Confirm real counts by Sturm on exact rational data or sign changes on explicit isolating intervals, never raw `np.roots` with imaginary tolerances.
5. **PSLQ / continued-fraction false positives:** Require residual $\ll 1/\text{den}^2$, confirm at a second precision (80 digits gave a bogus group at $S=2/3$; 1500 digits gave $10^{-1521}$ error and the true group), and check via `polredbest`.
6. **Spurious attractors:** Double-line conics, $m = 0$ pencils, colliding roots, $t_1 = t_2$. Always filter by local dimension + non-degeneracy guards + exact mod-$p$ saturation.
7. **Always test scale-free invariants first** ($c_i/c_1^i$) before checking normalized models, and check for duplicate fields under affine substitutions ($x \mapsto 3-x$, `R1` C6) via `polredabs`/Trager.
