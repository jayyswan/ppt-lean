# 05 — Claude Playbook & Hygiene Digest

Durable **methodology** distilled from:

- `notes/imports/RealAlgebraicsProject/claude/Condensed summary - plan and progress.md` §5 "What has been learned (by theme)" (lines 723–905, incl. every per-session "Method lesson (Sxx)")
  and §8 "Ground rules" (lines 1595–1603).
- `notes/imports/RealAlgebraicsProject/claude/Workspace and pitfalls.md` (full: key facts, §3 setup, §4 numerical pitfalls).

Container quirks are dropped (`/mnt/project/` mirrors, `project_write`,
`edit*.py` orchestrators, web-shell time limits) **except** where they encode a
real lesson (long-run logging, CAS string hygiene, background jobs). Everything is
phrased so it transfers to a normal machine: Singular/msolve, PARI/GP, GAP,
numpy/scipy, mpmath.iv.

Status tags used by the parent project and reused here: **exact** (symbolic /
integer / mod-$p$), **certified** (interval, uniform in $K$), **numerical**
(float, no enclosure), *unchecked* (argument not audited), **retracted**
(superseded by a correction).

---

## 1. Research Operating Rules & Epistemic Hygiene

### 1.1 Mechanism before count — the falsifiable-test rule

- **A route is only a route if you can name the mechanism that forces the point.** The complete historical list: (i) linear algebra / a forcing lemma on a slice; (ii) quadrics over a
  Euclidean field; (iii) Hasse–Minkowski on a conic/quadric; (iv) a low-degree scheme that visibly splits (nine points on a cubic); (v) a dense family of P-points on a P-dense locus.
  Everything else — every natural degree count — came back large with transitive monodromy.
- So: *before running a count, say which mechanism would force a point through it.* Otherwise the number is a statement about a general fibre, not evidence.
- **Every route ends in a 0-dimensional scheme.** Write its degree first (Bézout on the slice: $20\cdot\deg\Sigma$ for surfaces in $X$, $60$ for the cone 3-spaces), then list which
  P-components could give a factor of degree $\le 8$ (factor-pair lemma). Usually they are curves already owned by another program — which retires the route in arithmetic, not in tracking.
- **Count before computing.** Expected dimension $\dim = -K\cdot C + (n-3)(1-g)$ for curves on a complete intersection; a Calabi–Yau ambient has only 2-dimensional families of rational
  curves and none through a general point.
- **Compute the canonical class of the target before inventing a mechanism.** Fano/CY targets can carry P-dense chains; general-type targets are not uniruled; a one-cut chain (curves of a
  uniruled $Y$ cut by one degree-$\le8$ condition) needs $K \le \mathcal{O}(6)$.
- **Check the fibre hypothesis before the rank.** On a Fano of index 1 with $\rho = 1$ the rank condition of a fibration method is free (looks like progress); the binding condition is
  rational connectedness of the generic fibre, which needs a maximal singularity (Noether–Fano).

### 1.2 Charpoly-endpoint verification (the most expensive lesson)

- Newton's identities: $\{p_1=\dots=p_k=0\}$ in degree $n$ $\iff$ $\chi = x^n + (\deg\, n-k-1)$. So $V_k$ is the Tschirnhaus variety of $x^n = (\deg n-k-1)$.
- **Whenever a chain moves to another degree or a padded algebra, rewrite the charpoly of its endpoint and match it against the engine list before anything else.** `cert49.py` printed a
  visibly nonzero $p_5$ for $n\ge10$ for two sessions; nobody read it, and sessions 49–50 closed the wrong variety (all retracted S51.1: in degree $n$, $V_4$ feeds $x^n=(\deg n-5)$, not
  $x^9$ = quartic).
- **Every certificate must print the charpoly's nonzero degrees**, not the power sums it was built to kill. "CERTIFIED" refers only to the chain's real conditions, never to the endpoint
  feeding a toolkit engine.
- Padding: an engine with $k$ free coefficients has Tschirnhaus variety of dimension $k$ (up to scaling) **in every degree**, so padding only adds equations. $x^n=$ quartic needs $V_{n-5}$
  (a 5-fold in every degree): padding never helps it.
- **Check where a proof uses that $K$ is a field.** Here only the last step did, so chains extend to étale algebras; but padding changes the real model while keeping $K$ a factor, so
  obstructions in $K$'s own model bind only routes built from $K$ alone.

### 1.3 Audits and retractions

- **Brief an auditor with the claim, the facts verbatim, and a check list — never the proof.** Ask which facts each implication uses: this found a sharper statement (S92.2: totally real form
  needs only facts 1–2) and narrowed a reduction (S97: F3 not needed for solvable layers).
- **Quote black-box facts verbatim, side conditions included.** The S43.1 gap ("fact 7 covers only roots in $[-1,1]$") survived sessions 43→102 because the project's own restatements dropped
  the side condition. When a reduction ends "by fact $k$, its real roots are in $P$", check *which* roots fact $k$ covers.
- **Include side claims in the brief** — the one real gap found sat in a side remark. **Size a gap before reacting**: a two-line convexity lemma showed the missing condition was automatic
  for $r\ge5$, i.e. for every open case.
- Retraction discipline: restate the corrected frontier; propagate to every closure that consumed the wrong endpoint; record which certificates survive *as statements about their own
  conditions only*; when the rule set later gains an engine (S73: degree $\le6$ $\mathbb{Q}$-graphs), rerun the row census in every open degree and recheck retractions whose only defect was
  the missing engine.
- **Sort closed mechanisms by the wall that killed them** (bounded-dial step vs family/uniform construction). A checkpoint whose output is "nothing tried outside two classes" is a real
  result.
- **Grep the ledger before planning** — A3 was already answered for every three-point PSL(2,8) family in S90.1, one line of ledger.
- **Before calling something progress, say which numbers it puts into $P$** — otherwise a "P-point" lives in the real solvable closure and moves nothing. **Read every number a script
  prints**; twice a session's error was in its own output.

### 1.4 Controls and ground rules

- **Always run the predicted-failure control** beside the target: the Rolle control $r=7$ next to $r=5$ (0/12 vs 10/17 samples); a degenerate control $a=0$ (group $D_9$) to prove a filter
  can pass; a planted positive for every membership/normal-form test (planted $10^{-16}$, chance hits $10^{-7}$–$10^{-4}$).
- **Ground rules as policy:** only the allowed facts/tools, each with a status tag; rational-shape families only where the scope is rational; inherited scoped negatives respected exactly as
  your own dropped list; **mark every unchecked argument**; match every endpoint against an engine.
- **Over $P$, versality of a family is not decidable short of the goal** (vacuous if the goal holds). Hence dimension counts, essential dimension and thin sets prove nothing, and **only
  real-signature obstructions are legitimate**. Rank programs by mechanism, not parameter counts.
- **If the targets are twists of one variety per degree, complex-geometry obstructions are vacuous on them** — only the torsor's arithmetic separates cases.

### 1.5 Pre-flight checklist

Paste this at the top of any new computation.

1. Which **mechanism** forces the point? If none, don't run the count.
2. Write the **charpoly shape** of the endpoint and name the **engine** it feeds.
3. **Degree and dimension budgets** (Bézout / $-K\cdot C$ / chain budget), and the expected rank including gauge.
4. Which **real-signature / index obstruction** applies (trace form, Hermite, Lemma C, Rolle)? Is the signature possible at all?
5. **Controls**: predicted-failure signature, degenerate parameter value, planted positive.
6. **Filters**: pairing spaces, zero coordinates, $E$ vs $S_{ord}$, $C_b^{pen}$ vs $C_b^{gen}$, separation 0, $m=0$, ratio classes.
7. **Precision policy**: floats to search, exact/interval to claim; no float constant in the final normalisation.
8. Which facts each step used, with side conditions quoted **verbatim**; anything unproved tagged *unchecked*.
9. If a correction lands: what is **retracted**, and which results consumed it?

---

## 2. Mathematical Structural Lessons (Section 5 Themes)

### 2.1 The trace form is the universal real filter (Hermite)

- Model $K\otimes\mathbb{R} = \mathbb{R}^r\times\mathbb{C}^s$; $T(u,v) = \operatorname{Tr}(uv)$ has signature $(r+s,s)$ — **negative index $s$**. Every real obstruction found in the project
  is an index count for $T$.
- **Pointwise Hermite filter:** the project's stated form is $p_{2k} > 0$ on $V_{2k-1}(\mathbb{R})$ when $s<k$; the instances actually proved (via the radical argument below) are $p_4>0$ on real $s$-dimensional linear spaces of $V_3$ for $r\ge4$ (degree 9) and $r\ge5$ (degree 10), i.e. $s\le2$. Always recompute the index bound for the form at hand rather than quoting one.
- **Isotropy lemma:** if $p_{2m}\equiv0$ on a real subspace $\Lambda$ then $\Lambda^m$ is isotropic for $T$, so $\dim\Lambda^m \le s$; a nondegenerate real line with $p_{2m}\equiv0$ needs $s
  \ge m+1$. Solutions breaking the bound are *degenerate* ($\le m$ ratio classes) — always print the number of distinct ratio classes $[Q_i:v_i]$.
- **Sign lemma via the radical:** for linear spaces in $V_3$, $T$ on $1+\Lambda+\Lambda^2$ is positive semidefinite with radical $\Lambda$ when $\Lambda^2=0$; equality reduces to a lacunary
  charpoly (Rolle). **A positive numerical minimum is the cue to look for such a radical** ($p_4 \ge 0.12|y|^4$ on lines in $V_3$, $r=5$: numerical S44.3, proved S45.1).
- **Lemma C (conics):** for $s=2$, a real conic in $V_3$ whose plane has trace signature $(1,2)$ has $p_4>0$; only pairs with $\operatorname{Tr}(Q_1Q_2)<0$ count. The plane signature of a
  real conic through two real points is the sign of $T(Q_1,Q_2)$ — the signature question is settled by *choosing the pair*.
- **Use every vanishing power sum, odd ones included:** $p_3\equiv0$ couples $\Pi$ with $\Pi^2$ and the coupled bound kills what the single-$p_{2m}$ lemma allows (S93.1). At minimal
  signature the real Witt index equals the complex one, so an isotropy obstruction there is a complex obstruction — test over $\mathbb{C}$ first (a ten-line Newton search shows it).
- **Gram route for sign questions along a curve:** Gram matrix of $\langle1,q,q',q^2\rangle$ (pairings forced to vanish by $p_1,p_2,p_3\equiv0$ and derivatives) plus the index count
  (negative index + radical $\le s$).
- These are obstructions, not sufficiencies: they bind only routes built from the field's own real model, and conics escaped where lines did not.

### 2.2 Chain budgets and engine bookkeeping

- **Run the chain budget before designing a chain.** For $S$ the killed power sums, $\Sigma=\sum_{S\setminus k}$: lines through a general point of $V_{S\setminus k}$ have dimension
  $n-2-\Sigma$ ($7-\Sigma$ at $n=9$), conics $2n-2-2\Sigma$ ($16-2\Sigma$); the last step has degree $k$ (lines) or $2k$ (conics) and must be $\le8$.
- **Rerun it whenever the step set grows.** S48 added "degree-9 steps with $\le3$ real roots"; the budget still assumed $e\cdot k\le8$, and the $e\cdot k=9$ shape (twisted cubics cut by
  $p_3$) was missed for six sessions (S54).
- **Engine list by "graph degree $d$ × power law":** each $d$ gives $x^n=(\deg d)$ fed by $V_{n-d-1}$; the toolkit stops at $d=4$, and $d=5$ alone would make $V_3$ itself an engine variety.
- **Count essential parameters before using an engine as a step** (quotient by $x\mapsto\lambda x$): a trinomial has one scale-invariant parameter, so its root field is pulled back from
  $\mathbb{P}^1_j$ and the target must dominate a curve. Uniform unbounded steps need $\ge2$ essential parameters.
- **A family finite through one point is a step only if its count is $\le8$ or it visibly splits.** Count first by random-start complex Newton: if almost every start is new, the count is in
  the hundreds and the shape is dead.
- Reference degrees: lines through a point of a $(1,2,3)$ CI form a $(2,2,3)$ curve on a quartic del Pezzo; conics through a point of $V_3$ $=$ lines on a quintic in $\mathbb{P}^6$ ($10$);
  through **two** points of $V_3$ $=$ cubic section of a genus-one curve, count $12$, monodromy $S_{12}$; decic two-point conics $=$ genus-13 $(2,2,3)$ curve; conics through a point of
  $V_{124}$ have natural slices $\ge328,\ge299,\ge34$.
- **Real conditions in trace coordinates are the same for every $K$ of a given signature** — one sample with margins per $r$ covers all fields.

### 2.3 Tschirnhaus / lacunary shapes

- **Read a power-curve row in its own parameter**, $(x,y)=(c^q,c^p)$: the crossing polynomial is $F(c^q,c^p)$, support visible at once, and the Tschirnhaus variety is a lacunary
  elementary-symmetric locus plus the partner's conditions. Immediate filters: **Descartes** (two consecutive missing exponents $\Rightarrow$ no totally real member) and **reciprocals**
  (vanishing top coefficients $=$ power sums of $1/c$).
- **Write conditions on charpoly coefficients in the triangular basis:** top degrees give the closure and $K$, lowest degrees give the tangent cone at 0. A torus/Cayley condition linear in
  $\chi_s$'s coefficients is a Tschirnhaus variety of a linear family.
- **$y$-quadratic partners in Cayley form** $x=\mathrm{Möbius}(t^2)$: partner type $=$ order of a root of the odd part of $\chi_t$ ($3$ egg, $4$ conic, $\infty$ B5), and the acting
  symmetries are only $t\mapsto\lambda t,\lambda/t$.
- **A P-linear-space mechanism costs $(\deg H)!$**, so only cubics help, and a cubic in the row's ideal means $e_3\equiv0$ on the row — which no closing row has. Reduce to the row's
  coefficient ideal first (upstairs ideal $=$ extension of the weighted ideal downstairs, so low-degree forms are a small interpolation over $\mathbb{F}_p$).
- **Beware rigid "cheap" spaces:** real lines on $6p_4-p_2^2=0$ are forced by Cauchy–Schwarz into imprimitive triangle position, so primitive targets get none; quadrics are useless for
  totally real targets ($p_2$ definite).
- **Check whether a component is secretly an engine.** Test: fix the base parameters, count the fibre of unordered configurations, compute that curve's genus. Rational over the base
  $\Rightarrow$ it is a known family's Tschirnhaus variety, and its P-points only say "$K$ is a fibre".

### 2.4 Versality, group theory, what can obstruct

- **A ramification shape does not fix the group:** degree-9 genus-0 covers with types $2^41,3^21^3$ come in PΓL(2,8) *and* $A_9$ components, and a naive real search finds the $A_9$ ones
  first. Verify covers by root-tracking monodromy and continue from verified seeds.
- **Classify real families by the group generated together with complex conjugation**, not monodromy alone: reflections in real arcs generate the extended group, so for PΓL(2,8) the outer
  part needs complex-conjugate branch points — exactly where genus 0 appears.
- **Reality test for rigid one-parameter families, without computing them:** both ends of a totally real interval must be involutions with all fixed points and 2-cycles real (all partial
  products $h_i=g_1\cdots g_i$ involutions).
- **Component filter:** a P-point of a twisted $S_n$-variety lies on a component fixed by the twisted action, so absolute special subvarieties help a primitive $K$ only via $G$-stable
  components — which must still be rationally connected ($A_9$ acts on none of dimension $\le3$).
- **Hurwitz / gonality:** $84(g-1)\ge|G|$; over $P$ the invariant is **P-gonality, not genus** (Faltings is the wrong stop rule); covering gonality from $\omega=\mathcal{O}(m)$ is $\ge m+2$,
  and a degree-$d$ first step onto $Y$ needs $d\cdot\mathrm{cov.gon}(Y)\ge\mathrm{cov.gon}(T)$.
- **$p$-field obstructions (Brassil–Reichstein):** no points over some $p$-closed field kills every mechanism built from steps solvable over all $p$-fields (linear, rational, quadrics,
  conics, roots of degree prime to $p$), and names both the arithmetic input and the first prime to test.
- **Multiplicity prime to $p$ at a rational point is an *input*, not an obstruction:** a generic plane through it leaves a residual 0-cycle of degree prime to $p$. Compute the multiplicity
  before drawing any leading-term conclusion.
- **Dual basis trick:** $\theta^j/f'(\theta)$ has $\operatorname{Tr}=0$ for $j\le n-2$ (Euler), so linear trace conditions are automatic there. **Node lines:** a node $\nu$ with $\nu^2$
  scalar restricts the quintic to $\kappa^4(5\operatorname{Tr}(\nu v^4)+\kappa\operatorname{Tr}v^5)$ — look for points whose powers are scalars before projecting.
- **Degeneration loci are not shortcuts:** a codimension-$c$ locus needs a P-point on a codimension-$c$ subvariety; a degeneration helps only if a known P-rational family sits inside. Check
  that *before* computing the locus.
- **Local monodromy filters:** Hajós (a $k$-term polynomial has no nonzero root of multiplicity $\ge k$) is free for sparse engines — large cyclic local monodromies live on the Newton
  boundary; a small-group local monodromy needs large multiple-root defect ($\ge4$ for PΓL(2,8)).
- **Compute the reduced Hurwitz curve before concluding finiteness** (forgetting labels took genus 3 to genus 0 and finitely many covers to a rational family), and **a numerical normal form
  is not checked until its field of definition is**.

---

## 3. Computational & CAS Playbook

### 3.1 Exact mod-$p$ counts (Singular / msolve) — default for 0-dimensional slices

- **Exact counts beat random-start Newton lower bounds:** seconds not minutes, exact, with a squarefree check and factor degrees. `apt-get update` first — plain `apt-get install` does not
  find the packages.
- Working recipe: random line or plane over $\mathbb{F}_p$, get `vdim`/degree, squarefree test, factor; repeat the *same integer* slice over many primes and intersect the factor-degree
  subsets — the common subset is the true degree, and an irreducible restriction proves a component irreducible.
- **Reduce before computing.** A ramification count via a kernel vector over a free base parameter wanted 24–25 variables and never finished (5 GB, 15–25 min). Take the kernel basis by
  Cramer (4 variables left), or a symbolic determinant instead of kernel variables. Saturate in Singular; never feed a 17 MB expanded resultant.
- Singular ordering: `fglm` + `factorize` **before** `radical` (radical on 13 variables: no finish in 15 min). Validate a new method on a known curve first ($C_Q$: $g=13$, degree 12,
  $R=48$).
- **Singular string hygiene (silent wrong exact answers):** constant subexpressions are evaluated in machine ints and overflow (`((928+22101*11889))*…` gave 82 instead of 65) — keep
  parameters as ring variables with $a-a_0$ equations, or reduce every constant mod $p$ in Python; `X^2/4` parses as a fractional exponent (parenthesise powers); `sat` returns a *list* in
  4.3.x (check `typeof`); `IN` is reserved; use `option(noredefine);`; `write` needs `short=0;`; without `singular-data` there are no libraries.
- **msolve:** excellent on 5 variables of degrees 4–8 (1680 points in seconds). **Misreads integer coefficients $\gtrsim2^{31}$** — reduce mod $p$ in Python first (a type $[1,2,87]$ became
  $[17,73]$; Singular agreed). Does not parse parentheses (expand through Singular); honours `ORDER=`. If its separating variable is wrong, compute the charpoly of your coordinate modulo the
  eliminant in PARI and factor that mod $p$ (degree 840 ≈ 6 min).
- Start long exact runs in the background at session start; dense $9\times9$ degree-$\le6$ systems did not finish in 5–12 min in either CAS.
- **Ordinariness:** $\deg$ Jacobian scheme $=$ $\deg$ radical $\Rightarrow$ all singular points are $A_1$ (Singular over $\mathbb{Q}$, under a minute in 9 vars).
- **Local multiplicity:** avoid local standard bases in 10 variables; intersect with random 2-planes and take `vdim` (sub-second, stable over seeds). $m$-adic order equals ordinary
  exceptional order only if the tangent cone is integral — print its Hilbert function first (gives the multiplicity and $a(E)$).

### 3.2 PARI/GP exact arithmetic — silent-failure traps

- **Variable priority is the #1 silent wrongness.** Earlier variables have higher priority and `x` is highest: a polynomial in `X` with polmod coefficients in a higher-priority variable
  becomes a polmod of polynomials, `gcd` returns 1 and `factor` fails. Create `X; l; L; z;` first, then the absolute-field variable, then `t`; use `rnfequation` with a monic integral
  relative polynomial.
- `nffactor` / `nfroots` raise "incorrect priority" when the polynomial's variable is lower than the field's — define the field in `y`, the polynomial in `x`.
- **`default(parisize|parisizemax,…)` on the same line as an assignment or `read()` is silently dropped** (functions then "not a function in function call"). Own line; set `parisizemax` in
  the caller, never inside a `read()` file.
- **`D % p` with rational $D$** and $p\mid\mathrm{den}$ raises "impossible inverse" and skips the rest of the file: make $f$ primitive integral ($f/\mathrm{content}$) and skip primes
  dividing $\mathrm{disc}\cdot\mathrm{lc}$.
- **`factormod(f,p,1)` returns `[degree, multiplicity]` rows, not factors** — `poldegree` on it gives zeros and a cycle-type filter silently rejects everything. Use `factormod(f,p)[,1]~`;
  squarefree test `vecmax(f[,2])>1`. **Test every filter on a known positive first.**
- `factormod` refuses `t_INTMOD` (from `subst(...,Mod(r,p))`): `lift` first. `deriv(f,x,2)` does not exist (nest, or `derivn`). `polinterpolate` is not a cypari method
  (`pari('polinterpolate(...)')`). `psi` reserved. `polgalois` needs galdata ($\le11$) and **errors on reducible input** — guard `polisirreducible`.
- **Run GP as `gp -q < file.gp` with a final `quit;`.** Without it the process waits on stdin, looks hung, and a timeout loses completed output. `read("file.gp")` can silently do nothing —
  pipe files. Multi-line functions need `{f(x)=…}`; `f(x) = {` + newline defines an *empty* function from stdin. `\p 120` after `;` on one line is a syntax error.
- **Build GP strings from Python defensively:** parenthesise every substituted value (`(({a})+({b})*w)*X^k`); `{G}%{F}` binds `%` to the first term; `x-{c}` with $c<0$ gives `--`; `-5^2` is
  $-25$; column vectors are `[a,b,c]~`; `Mat(Vec(rows))` is a column of vectors — build `matrix(...)`. Pass parameters by piping, since `gp -D` accepts only PARI defaults.
- **Useful exact primitives:** `matkerint` + iterated `qfsolve` for the Witt decomposition of $\operatorname{Tr}u^2$ on $K_0$; `polredbest` is instant on $\Phi_\ell(X,j_0)$ of height
  $10^{144}$; `allocatemem(2\cdot10^9)` before factoring a bivariate discriminant; `polmodular(11,,'X,'Y)`; `ellfromeqn` on floats is unstable (use binary-quartic invariants of a
  projection).
- **Split symbolic from numeric:** substitute numbers first, do algebra in PARI. Sympy is too slow for Molien series, resolvents and small systems; sympy `Float` resultants fail; do power
  series by hand with `Fraction` lists; do Gaussian-integer arithmetic with Python ints; sympy prints `**` which PARI cannot parse.

### 3.3 Monodromy solving beats random starts

- **Order of magnitude:** 181 solutions from 12 000 random starts vs $\ge2638$ from ~25 parameter loops. Seed by choosing parameters at a root of a random member.
- Pre-filter every tracked endpoint by **local dimension and cleanness** (an unfiltered run gave 437 points, 71 on the sought component); **count distinct endpoints** (duplicates at
  $10^{-16}$).
- **Steps $\le0.02$**, corrector contraction test, reject condition-number jumps, and verify every endpoint against the critical values. A loose tracker (steps to 0.05) lost 1–3 of 60 paths
  to path-jumping.
- **Loops must return:** with a moving point on a variety, solve for it by Newton in a *fixed complementary linear space* (holomorphic family) and discard loops where it does not return — at
  radii 0.2–0.5 about a third return, at radius 1 almost none, so ask for 14–16 loops.
- **Complete-intersection slices:** total-degree homotopy + parameter loops is cheap when the slice is linear (60 points × 40 loops ≈ 3 min). Parametrise isotropic planes of a split quadric
  as graphs of a skew matrix so the family is linear in the parameter; retry lost paths in a new random chart and merge.
- **Batched membership:** one hyperplane through up to 35 points in $\mathbb{C}^{36}$ tests them all with one witness tracking; calibrate with 30 known points (hit rate $=$ completeness).
  Save permutations per run and union orbits; union–find blocks from *partial* permutations are lower bounds (they prove primitivity, not imprimitivity).
- Upgrades to try first: Macaulay2 `MonodromySolver`/`NumericalAlgebraicGeometry`, Julia `HomotopyContinuation.jl`, `polymake` for Newton polytopes.

### 3.4 Damped Gauss–Newton / LM for underdetermined real searches

- `least_squares(method='lm')` **refuses underdetermined systems**: use damped minimum-norm Gauss–Newton with 2–3 random affine gauge rows.
- Power-sum coefficients along a curve by a **DFT on $2d+1$ nodes** (exact for degree $2d$, gives the analytic Jacobian). Prefer the analytic Jacobian: near a non-reduced solution set Newton
  stalls at position error $\approx\sqrt{\text{residual}}$, so finite differences show a **spurious extra rank**.
- Check the Jacobian rank against expected dimension *plus gauge*; for conics check $\mathrm{rank}[A,B,C]$ (degenerate double-line conics are the common attractor — filter by the smallest
  singular value).
- **Print singular values, never thresholded ranks:** a $10^{-8}$ threshold reported $\dim 5$ on half the lines where $sv_5 \approx 2$–$10\times10^{-8}$ against residuals $10^{-13}$.
- **Residuals from an SVD basis of a moving subspace are not smooth** (basis jumps between finite-difference evaluations) — use a least-squares projection instead. Plain GN converged 1/6
  where damped LM with minimum-norm finish converged ~1/2.

### 3.5 Krawczyk interval certification (`mpmath.iv`)

- **Reduce a chain uniform in $K$ to finitely many open real conditions at one point of $\mathbb{R}^r\times\mathbb{C}^s$** (smoothness, simple roots, nonzero quantities, inertia, sign
  changes), prove density of the first P-points by a P-rational conic through it, then certify with the whole chain's data computed as intervals over the Krawczyk box of the base point —
  **one box covers every $Q$ in it**.
- Working shape: float stage finds a sample with margins; rigorous stage at 60 digits does Krawczyk for $Q^*$ with $n-3$ (or $n-8$) **dyadic coordinates fixed**; interval kernel basis by
  elimination in the best-conditioned float pivots; interval functionals; finally print each check and `True/False`.
- **Inertia at a simple root of a pencil determinant is certified on both sides** ((3,2) and (2,3) give (2,2,1)); kernel dim $\le$ order of vanishing of $\det$. Pivot-free elimination was
  fine at widths $10^{-40}$; retry with a random symmetric permutation if a pivot interval contains 0.
- **Unramifiedness needs no ruling:** $M(T,T)\ne0$ for the curve's tangent rules out both rulings. In higher degree, state transversality *without choosing the linear space* (nonsingular
  $M$-Gram of the tangent space puts the vertex outside it, then an isotropic direction outside exists).
- **Interval hygiene:** endpoints via `mpf(x.a)`; `iv.mpf(Fraction)` raises, so use dyadic mpf for exact rationals; for padding add a check that the $K$-part is not constant; the certified
  root may be a *different* simple real root than the float sample's — fine.
- Always pass a small `maxattempts` for the signature predicted to have no sample; when conditions are far from tight ($r\le n-5$) the float stage succeeds on the first point, and the
  control $r=n-4$ never does.

### 3.6 Certified Galois / group computations

- `polgalois` (with galdata) to degree 11 is cheapest; otherwise **Dedekind / Frobenius cycle types**: an $n$-cycle, an $(n-1)+1$, and $2+$odd parts settle $S_n$ in milliseconds even at
  degree 75; a transposition pattern is **exactly one even part, equal to 2**.
- **Jordan for $A_N$:** a prime cycle $q$ with $N/2<q\le N-3$, coprime to the other lengths, plus subset sums $\{0,N\}$.
- **One rational specialisation with group $S_n$ proves the generic group is $S_n$** — instant, and it exposed a "fact 7 family" with $\gcd(n,q)>1$ as a composite.
- **Cycle-type filters are necessary only:** $T_{12}(x)=-c$ passes a PGL(2,11) filter at every $c$; exclude known families and confirm survivors by resolvent or subfield.
- **Count real places as fixed points of $c$ on cosets**, never as conjugates of $H$ containing $c$; free check: degree $\equiv$ #real places $\pmod 2$.
- GAP: `ConjugacyClassesMaximalSubgroups(S_9)` misses PΓL(2,8) (maximal only in $A_9$) — include $A_9$'s transitive maximal classes; no `IsMaximal` (use `MaximalSubgroupClassReps`);
  `PGL(2,q)` is already a permutation group on $\mathbb{P}^1(\mathbb{F}_q)$; take PSL as `DerivedSubgroup`; `CycleLengths` is immutable (`ShallowCopy`); run with `< /dev/null` and a timeout
  or an error sits at `brk>`; skip $A_n/S_n$ by `IsNatural…Group` before `LowIndexSubgroups`.
- **Genus/ramification by fixed-point counting** on coset actions needs only cycle-type fixed points (small DP, sub-second at degree $44$); validate against a known genus and a trivial case
  first.
- **Gonality by degeneration:** point counts over $\mathbb{F}_q$ bound only $\mathbb{F}_q$-gonality; use the dual graph and Baker's lemma with **treewidth** $\le$ divisorial gonality; check
  $\Sigma g_v+b_1$ against the generic genus and run controls (point stabiliser, $A_n$). Minor-min-width bounds depend on tie-breaking (11, 12, 14 across rules) — save branch sets and verify
  the minor.
- **Molien series with permutation characters are exact and instant** (eigenvalues from cycle types): count covariants before searching for equivariant maps.

---

## 4. Known Traps & Numerical Pitfalls

### 4.1 Convergence traps (most false positives came from here)

- **Pairing spaces / zero coordinates.** Line and conic searches on $L_{135}$ converge *mostly* to curves with a zero coordinate or paired coordinates ($z_i=-z_j$ along the whole curve);
  these have **no P-points for 2-transitive $G$**. Filter them everywhere, including residual lines and everything built from them (cone slices, triangle planes). Print ratio classes and
  pairing structure per line.
- **E-lines vs $S_{ord}$:** $\mathrm{rank}[1,Z^2,Za,a^2]=3$ on $E$, $4$ on $S_{ord}$; at LM accuracy $E$-lines show $sv_4\approx10^{-7}$, so threshold at $10^{-3}$ (or test
  $\mathrm{disc}\,g=0$). Separate $C_b^{pen}$ from $C_b^{gen}$ (cubic-monomial gap, harmonic ranks, 5 collinear points).
- **NaN passes a `norm > tol` test** — always `isfinite`.
- **Float root counts overcount near degeneration** ($c'\approx10^{-20}$ gave "10 real roots" with none): count sign changes on the interval that must contain them, keep dials away from
  degeneration, confirm by exact Sturm on rational data. `np.roots` is unreliable near degeneracy (a degenerate line reported 2 real roots with $\min p_4>0$) — trust $\min p_4/|y|^4$.
- **Random real sampling underestimates reach** (1500 samples found 7 once; hill-climbing reaches 7 on most restarts). Measure reach by hill-climbing with a robust sign-change counter, then
  confirm exactly.
- **"Distinct points" from GN starts on a curve** $=$ number of starts (each lands elsewhere on the same curve). Count curves/lines instead.

### 4.2 Spurious solutions and attractors

- Known attractors: double-line conics; $m=0$ in rank-2 pencil searches (~half the converged points); constant $X$ at an inflection in a membership test; $Q'=Q$ with free $\sigma$ in a fibre
  (~a third of starts); $t_1=t_2$ and collision clusters in family normal forms. **Filter with an explicit test and never trust a membership test alone** — use the exact mod-$p$ test with a
  saturation that removes the degenerate component plus a planted control.
- On a many-component variety the overdetermined sliced system is also satisfied on larger components — filter endpoints by local dimension and cleanness.
- A loose Newton acceptance relative to $|z|^8$ accepted non-solutions: **test the step size, not the residual**; linear convergence means a singular Jacobian; a residual of $10^{-11}$ is
  not a solution.
- A modulus equation written as a ratio of remainder coefficients is satisfied *degenerately* when both vanish — add the branch values as unknowns.
- Random rational specialisations need **non-degeneracy guards on every parameter** (an offset $d=0$ lowered depth and gave a reducible degree-72 polynomial; a hand-picked pair had
  proportional metrics). Print parameters with results.

### 4.3 Test-field and shape traps

- **Sparse test fields are not generic:** $x^{10}+x^3-2x+1$ already lies in $V_6$ — a sparse polynomial can satisfy the very conditions you test. Test fields for Tschirnhaus targets must be
  dense.
- Coordinates $\pm v$ create spurious rational factors at the poles $\mu=-1/v^2$ in irreducibility tests on random integer configurations.
- Repeated eliminant factors on special lines can come from non-generating points (coinciding coordinates; min separation 0) — locate them before reading structure, and filter such points
  out before using them as generators of $K$.
- **A shape fit needs affine normalisation and a planted control:** with a projective readout and the projection centre far away, high coefficients shrink and fake residuals of
  $10^{-6}$–$10^{-7}$; normalised, misses are $10^{-3}$–$10^{-1}$ and a planted member $10^{-13}$. And subtract the shape's stabiliser ($x\mapsto\alpha x$) or you lose a codimension.

### 4.4 Recognition, precision, high-precision normal forms

- **Never pass a constant through a Python float inside a high-precision normalisation.** Floats are fine for tracking, not for the final model. If scale-free invariants pass and one
  normalised quantity fails, look for a low-precision constant in the normalisation before doubting the theory.
- **Test scale-free quantities first** (ratios $c_i/c_1^i$, $pA(0)^2/B(0)^2$), then the normalisation.
- **PSLQ / continued-fraction hits near the coefficient bound are spurious.** Require fit error far below $1/\mathrm{den}^2$; confirm at a second precision or by `polredbest` (no subfield
  but huge discriminant $\Rightarrow$ spurious). At $S=2/3$ the fibre polynomial has 500-digit coefficients: 80 digits gave plausible fits and a wrong group, 1500 digits gave errors
  $10^{-1521}$ and the right one.
- **Least-squares squareness tests on a sampling circle are ill-posed** (clustered roots are near-squares at relative $10^{-7}$; 50-digit polishing does not move it; a planted control stalls
  identically). Use root-pairing or elimination.
- **Track in root coordinates with column scaling** for coefficient-space continuation: conditioned 30–100 vs $10^7$–$10^{13}$; accept a step only when corrections contract and keep the
  critical-value test on every endpoint.
- Validate every count/section search in **two independent charts** before believing it.

### 4.5 Engineering lessons (general)

- Long jobs: background, unbuffered, log to a file, save pickles incrementally. Never pipe a producer into `head` (SIGPIPE kills it before it writes); a job killed by a timeout before
  printing leaves an empty log — reduce work per job.
- `mkdir d && cd d && (…) &` backgrounds the *whole chain*; create directories in a separate foreground command.
- Two background jobs starve the foreground (foreground LM then exceeds a short limit and prints nothing). Batched numpy Newton emits LAPACK `DLASCL` — filter it; route harmless overflow
  warnings to `/dev/null`.
- When a script `exec`s another's header, split on `"\nif __name__ == '__main__'"`, and remember headers leak variables (an inherited `out` name made two runs race on one pickle).
- Continuation scripts need exact parameters as printed (e.g. `3.6001259260692606`), not rounded values.
- Anything fetched or transcribed from a PDF/web page is a *transcription*: check it with an invariant a wrong coefficient would break (degree, ramification and Frobenius types caught a bad
  coefficient and a $D_{24}$-vs-$S_4$ ambiguity at once).
