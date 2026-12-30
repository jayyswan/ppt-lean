# General real nonics: what has been ruled out

Companion to `THREE-PAIRS.md`. This is a record of the search, not a plan. Every number below
was computed in Wolfram. "Measured" means an explicit count. "Estimate" means a structural
argument only.

## The form any route must take

The Galois closure of a generic nonic root has `A₉` as a composition factor. A tower of
degree-≤ 8 equations has composition factors of order ≤ |S₈|, so it cannot reach `A₉`. A route
is therefore:
- a tower of degree-≤ 8 steps that finds a Tschirnhaus element `τ ∈ A`, followed by
- exactly one drawable degree-9 crossing (an "engine") that solves the resolvent of `τ`.

The cost of a route is the cost of finding `τ`.

Transcendental tools do not offer a shortcut. Arc lengths of Béziers are elliptic integrals and
arc lengths of power laws are beta integrals. `arc_of_length` inverts one integral at a time,
which gives PSL₂-type Galois groups. Reaching `A₉` this way would need simultaneous inversion of
4 integrals (2-torsion on a genus-4 hyperelliptic Jacobian). That is an argument, not a proof.

## Engine census

Notation: `p_k = Tr τ^k`, centered so that `p₁ = 0`. `s` = number of conjugate pairs.

| engine (curves crossed) | resolvent shape | conditions on τ | real τ exists for | cost of finding τ |
|---|---|---|---|---|
| `power_law 9` × quartic graph | `y⁹ = quartic` | `p₂ = p₃ = p₄ = 0` | `s ≥ 2` (Descartes); construction works only for `s ≥ 3` | all steps ≤ 6 (`THREE-PAIRS.md`) |
| `power_law(−1/2)` × quartic graph | `t·Q(t²) + c` | `p₃ = p₅ = p₇ = 0` | all `s` (odd conditions) | needs a point on the 2-dimensional line family of `{S₃ = S₅ = 0}`; Schubert bound 344,925, inflated by 945 excess pairing ℙ³'s |
| Bézier × `y = x³` | `M³ + v` | `6p₄ = p₂²`, `18p₅ = 5p₂p₃` | all `s` | a line through `P₀` on the quartic `6p₄ = p₂²`: degree 24, Galois S₂₄ (measured); plane slice: degree 20, S₂₀ (measured); lines in the quadric∩cubic polar: 180 |
| Bézier × nodal Bézier | `M³ + λM² + v²` | 1 condition | — | degree ≈ 111–115 along lines; S₁₀₇ along `X² + cX` (measured) |
| … with Möbius `1/(α − c)` | | 1 equation in `c` | — | the reduced equations already have degree 27–63 in `c` (measured) |
| Bézier × arbitrary quartic graph (linear in `Y`, `Q`) | `R·C = Q(X) − Y` | 1 condition (a rank drop) | — | degree ≈ 180 along a line (measured: 180 solutions, 179 distinct μ, 14 real) |
| offset Bézier × line | `R·(t − r) = y²(x′² + y′²) − d²x′²` | 2 conditions | — | not measured (11-unknown system); conditions spread over all coefficients, so expect large degree (estimate) |
| power-law parametrization × Bézier implicit, e.g. `F(s², s³)` | (no shift freedom) | includes `e₈ = 0` and a weight-60 singularity condition | — | worse (estimate) |
| any sparse shape with auxiliary roots (`y^n = quartic`, `n > 9`) | | | `≤ 5` real roots (Descartes) | no help |

**Pattern.**
- Low-degree conditions come only from *sparse* shapes, which kill the top power sums. All
  sparse shapes except the odd one are capped at 5 real roots by Descartes' rule.
- *Dense* engines (Bézier crossings) have one condition of degree ≥ 100, or two conditions with
  a full symmetric Galois group.
- The two engines with low-degree conditions **and** no realness obstruction are the odd shape
  and `M³ + v`. Both are blocked by the same kind of object: a P-constructible line on a
  low-degree variety in ℙ⁷.

## Facts established along the way

- **Real lines in `{6p₄ = p₂²}` exist for every `s`, including `s = 0`** (mismatch 3·10⁻¹⁵).
  Random `P₀` do not lie on them, which is the same situation the totally-real octic certificate
  dealt with. The Fano variety of lines has dimension 7, and a line passes through every point.
- **Non-pairing real lines in `{S₃ = S₅ = 0}` (`s = 0`) form the expected 2-dimensional family**
  (Jacobian rank 15). Pairing lines form 4-dimensional families (rank 13). Lines of the first kind
  do **not** satisfy `S₇ = 0` automatically: at 40 digits the odd moments of order ≤ 5 vanish to
  10⁻⁴⁰, while the 7th moments are about 10⁻⁴. The regular 9-gon line is special and lies in all
  odd conditions.
- **Every line is spanned by `P` and `ρP`** for some `ρ ∈ A`, with `ρ` defined up to Möbius
  transformation. In this form the line conditions for `6p₄ = p₂²` are 2 linear conditions and
  5 quartics in `P` (one curve of `P` for each fixed `ρ`). For the odd route they are
  `Tr(P^k ρ^j) = 0`, which is overdetermined for each fixed `ρ`.

## The A₉ filter (a quick test for any construction)

Let `L` be reached from `K = ℚ(coeffs of q)` by a tower of degree-≤ 8 algebraic steps, and let
`Ω` be the splitting field of a generic `q`. Then `Ω ∩ (Galois closure of L) ⊆ K(√disc)`,
because `A₉` is not a composition factor of anything built from degree-≤ 8 steps. So
`Gal(ΩL/L) ⊇ A₉` acts on the roots. Consequently, **any discrete structure on the roots that an
`L`-rational object determines must be `A₉`-invariant**. Examples are a partition of the roots
into triples, a chosen pair, or a cyclic order. Such an object can never be constructed.

The filter rules out pairing ℙ³'s, regular-polygon lines, and the cube-route lines below. It does
not cover transcendental steps.

## Results of the latest round

**1. Cube route, s = 0: closed off (proof).** A real line in `{p₁ = 0, 6p₄ = p₂²}` has 9 planar
points `pᵢ` (`τ = ⟨pᵢ, (a, b)⟩` along the line). Normalize the second moment to the identity.
Then `p₂` is constant on the unit circle, so `6p₄ = p₂²` forces `p₄` to be constant too.
- Averaging over θ gives `(3/8)Σ|pᵢ|⁴ = (Σ|pᵢ|²)²/24`. This is the equality case of
  Cauchy–Schwarz, so all `|pᵢ|` are equal: `zᵢ = ρζᵢ` with `|ζᵢ| = 1`.
- The vanishing Fourier modes give `Σζ = Σζ² = Σζ⁴ = 0`. Newton's identities then give
  `e₁ = e₂ = e₄ = 0`.
- Unimodular roots give a self-reciprocal polynomial, so `e₅ = e₇ = e₈ = 0` as well. Hence
  `∏(X − ζᵢ) = X⁹ − e₃X⁶ + e₆X³ − e₉`, a polynomial in `X³`.

So every real line is **three equilateral triangles inscribed in one ellipse**. Numerically
confirmed: on 4 of 4 random real lines the `ζ³` take exactly 3 values. The triangles partition
the roots into triples, so the A₉ filter kills the route for totally real nonics.

**2. Cube route, s = 1: real lines are degenerate.**
- Real lines exist, but they are singular points of the 7-dimensional line variety. Newton
  converges only linearly, and the Jacobian is stuck at rank 6 of 7.
- Their real locus looks about 4-dimensional (perturb-and-reconverge spread).
- No triangle partition and no common central conic was found, so the A₉ filter does not apply.
- A generic `P₀` lies on no such line.

**3. y⁹ route, s = 2: lines can never work; conics can.**
- Real points of `{p₁ = … = p₄ = 0}` exist for `s = 2`. They are smooth (Jacobian rank 4, so
  `p₄` changes sign on `{p₁ = p₂ = p₃ = 0}`).
- But on **every real line** in `{p₁ = p₂ = p₃ = 0}` (25 of 25 sampled), `p₄ > 0` strictly.
  With `p₃ = 0` dropped, both signs occur. Lines through a real point of `Y` do not exist (minimum
  0.13–0.47). This explains the `s = 2` failure recorded in `THREE-PAIRS.md` §3.
- **Real conics** in `{p₁ = p₂ = p₃ = 0}` on which `p₄` (now an octic) has real roots do exist:
  2 of 12 random real conics.
- The cheapest conic construction found so far:
  - Fix a tangent direction `u₀` at `P₀`. It lies on the pencil member `3C₂ − αQ` with
    `α = 3C₂(u₀)/Q(u₀)`.
  - Solve for the second vector `v`. This is a 0-dimensional system of degrees `1, 2, 3, 4`
    (24 solutions), which is too big as it stands.

**4. Odd route, s = 0: no obstruction.** Non-pairing real lines in `{S₁ = S₃ = S₅ = 0}` include
genuinely asymmetric 9-point configurations: no antipodal pair, no zero-sum triple, unequal radii.
They come in at least two kinds:
- a generic kind, not on a conic;
- an ellipse-inscribed kind: `Σζ = Σζ³ = Σζ⁵ = 0` with `|ζ| = 1`, so `∏(X − ζ) =
  X⁹ + aX⁷ − e₉āX² − e₉`.

Both are 2-dimensional. **This is the only line-based route still alive for `s = 0`.**

**5. Odd-route lines, in closed form (partial fractions / Euler–Jacobi).** Write a line as
`span(P, ρP)` with `ρ ∈ A`. Let `D` be the characteristic polynomial of `ρ`, and recall
`Tr(f(ρ)/D′(ρ)) = 0` for `deg f ≤ 7`. Requiring the odd moments of order 1, 3, 5 to vanish means
`P^k·D′(ρ)` is a polynomial in `ρ` of degree `≤ 7 − k` for `k = 1, 3, 5`. Comparing these forces
`N₃² = N₁N₅` as polynomials, which leaves two cases:
- **generic component:** `P = Q(ρ)²/D′(ρ)`, with `Q` cubic, `R` linear, and
  `Q(ρ)⁵ = R(ρ)·D′(ρ)²` in `A`;
- **ellipse component:** `P = S(ρ)Q(ρ)²/D′(ρ)`, with `S`, `Q` quadratic, and
  `S(ρ)²Q(ρ)⁵ = D′(ρ)²`.

Checked on the numerical configurations: the roots of `N₁` and `N₅` have exactly these
multiplicities. Given such a `ρ`, the vanishing of `S₁, S₃, S₅` is automatic by Euler–Jacobi. The
7th moment is `Tr((a + bρ)⁷Q⁴R²/D′³)`, which is not of Euler form, so `S₇ ≠ 0`, as observed.

**Consequence.** Finding an odd-route line is the same as finding a Tschirnhaus element `ρ`
satisfying a codimension-4 condition. That condition involves `D′(ρ)`, which has degree 8 in `ρ`.
This is the same kind of problem as hitting an engine family directly, at much higher degree. **So
lines are not a shortcut for the odd route.** What the odd route really needs is a point of the
(3, 5, 7) complete intersection `{S₁ = S₃ = S₅ = S₇ = 0}` ⊂ ℙ⁸ off the pairing ℙ³'s, by some
method other than lines.

## Other routes (round 4): constraints and a new class of engines

**R1. The number of real roots is preserved (argument; covers algebraic routes).**
- The final `A₉` step of any algebraic route solves a nonic `R` over a real field `K′`.
- `A₉` is simple and has a single conjugacy class of index-9 subgroups. So the roots of `R`
  correspond to the roots of `q` equivariantly.
- The centralizer is trivial, so the correspondence is also equivariant for complex conjugation.
  Hence **`R` has exactly `s` conjugate pairs**.

Consequences:
- For `s ≤ 1`, no route can end in the y⁹ engine.
- Solving auxiliary nonics with `s ≥ 3` cannot change the final engine's `s`.
- Tschirnhaus transforms cannot raise `s`, by the same argument.

**R2. Condition degrees are bounded below.** Engine conditions are `S₉`-invariant forms on
`V = {p₁ = 0}`.
- The only invariant quadric is `p₂`, so every engine with a quadratic condition needs `s ≥ 1`.
- For `s = 0` the cheapest possible conditions are `p₃` (cubic), then `p₄ + c·p₂²`, then
  `p₅ + c·p₂p₃`, and so on.

**R3. Why lines work in one route and not the others.**
- y⁹ route: lines live in the `(2, 3)` complete intersection, which is Fano and has lines through
  every point.
- Odd route: `{S₁ = S₃ = S₅ = 0}` is a `(3, 5)` complete intersection in ℙ⁷, a Calabi–Yau 5-fold.
  Its rational curves are rigid (a 2-dimensional family in every degree, none through a general
  point).
- Cube route: `{G = H = 0}` is of general type.

**R4. More sparse engines (measured).** In each case the lowest τ-degree among the defining
relations is given.
- `x^{−1/2}` crossed with an affine image of `x^{−2}`: codimension 3, lowest relation degree 12.
- `x^{−1/2}` crossed with a Bézier: `e₁ = 0` comes for free, but there is a degree-9 relation
  `e₃³ ∝ e₉` plus the nodal condition.

Both are worse than the odd and cube engines.

**R5. Offset curves give dense engines that need no Tschirnhaus step.** Count the parameters of the
two curves, minus the symmetry group (affine, 6; or similarity, 4, once an offset is involved).
Compare with the 9 conditions "the 9 roots appear as parameters of intersection points":

| crossing | excess (with τ = x fixed) |
|---|---|
| Bézier × Bézier, Bézier × quartic graph | −1 (one Tschirnhaus condition, degree ≈ 111 / 180) |
| offset Bézier × line | −2 |
| parabola offset (rational sextic) × conic, × Bézier | 0 (finitely many realizations) |
| PH (Tschirnhausen) cubic offset | rational quartic; meets a conic in only 8 points, so useless |
| **parametrized conic × offset of a cubic Bézier** | **+2** |
| parametrized Bézier × offset of a Bézier | +2 |

Note on the realization: put the parameter on the conic or Bézier, and use the offset curve
*implicitly*. Then no square root `√(x′² + y′²)` has to be rational, and the foot points are
automatically rational over `K′(αᵢ)`.

Numerical check (Wolfram, totally real random nonic):
- Real solutions exist with all 9 foot points real and spread over `[0, 1]`. The residual is
  10⁻²⁷ and the Jacobian has 3 null directions, so the real realization set has dimension ≥ 2.
- Degenerate solutions (`d → 0`, or all feet clustered) also occur and have to be excluded.
- Recovering the root: the crossing point `P = C(α)` gives `α = C⁻¹(P)`, a rational function.

**Status.** This class of engines evades R1 and R2 completely: no Tschirnhaus element, and real
solutions for `s = 0`. The open problem becomes finding a **P-constructible point on the
realization variety** (dimension 2–3, defined over `K`). For example: fix the Bézier's shape
(2 parameters modulo similarity), then count the remaining finitely many realizations and compute
their Galois group.

## Round 5: the realization variety of the offset engines

Setup: a conic `C`, a cubic Bézier `γ`, and a distance `d`, with `C(αᵢ)` on the `d`-offset of `γ`
for all 9 roots. Let `σᵢ` be the foot parameters.
- **Foot points are rational:** `σ ∈ A`. The foot point is the gcd of two equations over
  `K′(αᵢ)`.
- **Hidden square root:** write `C(x) − γ(σ) = μ·Jγ′(σ)`. Then `μ²·S(σ) = d²`, where
  `S = |γ′|²` is a quartic. So `ψ := d/μ ∈ A` satisfies `ψ² = S(σ)`. In other words
  `(σᵢ, ψᵢ)` is a `K′(αᵢ)`-point of the elliptic curve `E_γ : v² = S(s)`.
- **Consequence for a fixed Bézier shape:** realizations map to `K′`-points of the Weil
  restriction `Res_{A/K′} E_γ`, a 9-dimensional abelian variety. Abelian varieties contain no
  rational curves, so the realization variety has no rational curves outside the fibres of this
  map. Its points cannot be found by line or conic constructions; only by the group law, or by
  solving equations of high degree.
- **The escape and its cost:** use a cuspidal Bézier, or a parabola (`S` acquires a square factor).
  Then `E_γ` degenerates to a conic, the offset becomes a rational curve with parameter `m ∈ A`,
  and the square root is free. But the engine turns back into an ordinary codimension-4
  Tschirnhaus condition: 9 points `O(mᵢ)` on a common conic, i.e. a rank drop of
  `[1, X, Y, X², XY, Y²]` in `A`. Bound on the degree of a 4-dimensional slice (parabola offset, a
  sextic, so `P_Q` has degree 12):
  `#{(Q, m)} ≤ coeff of h⁵k⁴ in (h + 12k)⁹ = C(9, 4)·12⁴ ≈ 2.6·10⁶`
  (bidegree count, before removing excess). Compare 105 for the odd route.
- **Cheap α-points do exist.** Choosing `γ` with `S(x)` a square in `A` is a point on a `(2,2,2,2)`
  complete intersection `Z ⊂ ℙ⁸` that contains the plane `⟨1, x, x²⟩`. Projecting from that plane
  shows `Z` is birational to a determinantal quartic in ℙ⁵, so a point costs one quartic. Then
  `P₁ = (α, ψ(α)) ∈ E_γ(K′(α))`, and `nP₁ + E(K′)` gives continuous families of candidate `σ`.
  Matching the 4 remaining conic conditions in the 6 available parameters (`Z`, `Q ∈ E(K′)`, `d`)
  is again a 2-dimensional variety with no visible rational structure.

**Verdict:** the offset engines turn the problem into elliptic-curve arithmetic over `K′(α)`. With
a smooth offset curve this has no line/conic structure. With a cuspidal one it reverts to a
Tschirnhaus condition of very large degree. No cheaper than the odd route.

## Round 6: a reduction of *all* real nonics to one primitive

**The engine family `M³ + w₄`.** Let `M = t³ + bt + c` and let `w₄` be a quartic. For centered
`R`, `R = M³ + w₄` holds if and only if `e₄ = e₂²/3`, i.e. **`G = 6p₄ − p₂² = 0`, a single quartic
condition.** (`e₂ = 3b`, `e₃ = 3c`, `e₄ = 3b²`, and everything below `t⁵` is free.) Compare the
cube engine `M³ + v` (`v` cubic): there `w₄`'s `t⁴`-coefficient is forced to 0, which is the second
condition `H`.

**Tschirnhaus cost: trivial, for every `s`.**
- Center `τ`.
- Take any line in `V` through a point with `G < 0` and a point with `G > 0`. Both exist for every
  `s`: e.g. `y = (1,1,1,1,−1,−1,−1,−1,0)` gives `G = −16`, and a concentrated `y` gives `G > 0`.
- Solve the quartic `G = 0` on the line.

No lines in `G`, no cascade, no realness obstruction. Since `G` takes both signs, a real root
exists.

**Decomposing `w₄` costs one cubic** (verified numerically, identity exact):
1. `t₀` is a real root of the cubic `w₄′(t₀) − (4w₄₄t₀ + w₄₃)·M′(t₀) = 0`.
2. Set `f₁₀ = 4w₄₄t₀ + w₄₃`. Then `w₄(t₀ + u) − f₁₀·M(t₀ + u)` is even in `u`; write it as
   `a(u² + β)² + const`.
3. Then `R(t) = 𝓔(P(t))` with
   - `P(t) = (M(t), (t − t₀)² + β)`: a cubic Bézier, drawable;
   - `𝓔 : X³ + f₁₀X + κ + aY² = 0`: a **Weierstrass cubic, smooth in general** (genus 1).
   (`𝓔` is the curve, not the complete elliptic integral `E(k)`.)

**Theorem (conditional).** Suppose isolated real crossings of a cubic Bézier with a real
Weierstrass cubic `aY² = −(X³ + pX + q)` (P-constructible `a, p, q`) are P-constructible. Then
every real root of every real nonic with P-constructible coefficients is P-constructible, for every
`s`. Recovery: the crossing gives the root `t` of `R = charpoly(τ)`. The wanted root `α` of `q`
is then a root of the degree-≤ 8 polynomial `τ(x) − t`, so the octic theorem applies.

**Why the existing primitives miss it.** Every primitive curve is rational, and offsets have
genus 1 but degree 10. A Bézier crossing a rational cubic of this shape is the nodal family: one
more condition, of degree ≈ 111. The cuspidal one (`y² = x³`, power law 3/2) is the cusp family.
Other ways of getting `M³ + w₄` lead to curves of genus ≥ 1 as well (`x³ + x·h(y) + g(y) = 0` has
genus 3). So the gap between "solved" and "open" for real nonics is exactly **one smooth cubic
curve**.

**Other findings this round.**
- Bézier×Bézier realizability is exactly linear algebra:
  `dim(span{1, τ, τ², τ³} ∩ span{1, τ′, τ′², τ′³}) ≥ 3` (codimension-2 sections of
  `{(t, t², t³, s, s², s³)}`). No nodal side conditions.
- Engine `x·V(x)² = c` (quartic graph × `x^{−1/2}`): totally real is possible and translation is
  free. But it is the even engine in disguise (`σ = C/W²`), and the even engine is the odd one under
  `W = −c/τ`.

## Round 7: can the toolkit reach `𝓔 ∩ Bézier`? (No, not by drawing `𝓔`)

**Lemma (circular points; proof sketch, every step elementary).** Let `C` be an irreducible
algebraic curve containing an arc of a `PConstructibleCurve`. Then either
- `C` is rational, or
- `C` passes through a pair of **non-real conjugate points on the line at infinity**.

*Proof sketch.* Look at the last constructor used.
- `restrict` and `arc_of_length` give subsets, so the Zariski closure is unchanged.
- `translate`, `scale`, `rotate` are affine: they map points at infinity to points at infinity and
  keep conjugate pairs non-real.
- Base curves: `ellipse`, `rectangle`, `poly_graph`, `power_law` (rational exponent) and
  `cubic_bezier` are rational; `exp_two` and `sine` are transcendental.
- `offset` of an arc of an algebraic curve `X` that is not a line: the speed² `S = x′² + y′²` has
  complex zeros `t*`, where the tangent is isotropic. As `t → t*`, the offset point
  `γ + d·Jγ′/√S` runs to infinity in the direction `Jγ′(t*)`, which is isotropic. So every
  component of the algebraic offset passes through the circular points `I`, `J`. This holds in the
  Pythagorean-hodograph (split) case too, on each sheet. Checked numerically for a random Bézier
  offset: all 4 branches tend to infinity with slope `±i`.
- `offset` of a transcendental arc stays transcendental. Offsetting back by `−d` would put
  `sine`/`exp` inside an algebraic curve.

So the closure of a drawable arc is rational (an affine image of a primitive), or an affine image
of an offset, which passes through `A(I)` and `A(J)`. ∎

**Consequence.** The Weierstrass cubic `𝓔` is not rational, and its only point at infinity is the
real flex `[0:1:0]` (triple; checked). The same holds for every affine image of `𝓔`. **So no arc
of `𝓔` is a `PConstructibleCurve`.** More generally: every drawable curve whose only point at
infinity is real, as for the cube-top implicit curves the `M³ + …` engines need, is rational. That
is exactly the "nodal/cuspidal" penalty measured before. It is a theorem, not bad luck.

**Getting the points another way.** The 9 points `P ∩ 𝓔` are the zeros of a function
`Φ = F_P|_𝓔 ∈ L(9O)`. As `P` ranges over our Béziers, this divisor is a generic member of `|9O|`.
Its Galois group is that of a generic centered nonic with `G = 0`, so `S₉`.
- The elliptic-number results (`Jacobi*.lean`) give points of `𝓔` at chosen elliptic parameters
  `z`. The crossing points have parameters `zᵢ` that are themselves the roots of an order-9
  elliptic equation. No shortcut.
- Re-embedding `𝓔` as a drawable genus-1 curve, i.e. a Bézier offset `O ≅ 𝓔` (every positive
  quartic `S` is `|h|²`), turns the task into "a drawable curve through 9 given points of `O`":
  - conic: deficit 1;
  - Bézier: excess 0 (finitely many solutions, no structure);
  - offset: excess 1 (elliptic arithmetic again).

  Same realization problem as before.

**Net effect of rounds 6–7.** All real nonics reduce to one crossing, `Bézier ∩ 𝓔`, and the
Lemma shows that this crossing is not available. What the Lemma leaves open: drawable curves of
genus ≥ 1 exist, but only as (affine images of) offsets, which are circular. An engine for real
nonics with a cheap condition would have to use the *circular* structure, for example
`Bézier × A(Off(B′))` with a condition in the top coefficients coming from `I`, `J`. The `M³`-type
cube top is impossible.

## Round 8: offset × conic measured, and what inverting `F` would buy

All numbers in this round are from Wolfram (exact rationals, or 40–60 digit precision).

**Offset × implicit conic.** Offset a cubic pair `γ = (x, y)` by `d` and cross it with a conic
`Q(X, Y) = 0` given implicitly, with the parameter `t` on the offset. Put `w = √S`,
`S = x′² + y′²`, and let `q` be the quadratic part of `Q`. Then
`Q·S + d²·q(−y′, x′) + d·w·(−y′Q_X + x′Q_Y) = 0`, and rationalizing gives

  `(Q·S + d²·q(−y′, x′))² − d²·S·(−y′Q_X + x′Q_Y)² = 0`,

which has degree 20 in `t`.
- **Image dimension 10.** The Jacobian of 15 parameters (8 Bézier, 1 `d`, 6 conic) → 21
  coefficients has rank 11 at every random point. That is 15 minus the similarities (4) minus the
  conic's scale (1), so there is **no hidden collapse**, unlike offset × line
  (`offsetCrossPoly_normalForm`, image 7 in degree 10). Still codimension 10 among monic
  degree-20 polynomials.
- **An S₂₀ example.** `x = t³ − t² + 2t + 1`, `y = 2t³ + 3t² − t`, `d = 2`,
  `Q = X² + 2Y² − X + 3Y − 5`. The polynomial is irreducible of degree 20 with leading coefficient
  164025, and has 2 real roots, `≈ −0.66722` and `≈ 0.29334`. Both satisfy the un-squared equation
  with `d = −2`. Factor type `1+1+1+17` mod 67 gives a 17-cycle, and transitivity forces primitivity
  (17 > 20/2), so Jordan's theorem gives `⊇ A₂₀`. The discriminant is negative, so the group is
  `S₂₀`. `A₂₀` has no proper subgroup of index < 20, so these roots are outside every tower of the
  existing engines, including the degree-10 offset × line one.
- **Lean cost.** `offsetCubicPair_cross_root_Pconstructible` already accepts any second curve.
  A conic instance needs only the rationalization identity and a nonvanishing lemma for the
  degree-20 polynomial.

**The nonic engine (conic parametrized by `s`, offset implicit), realization dimension.**
Condition: `C(s) = (A, B)/D` (quadratics) lies on the `d`-offset of `γ`. Parameters are 8 + 9 + 1 = 18.
The 20 crossing values `s_j` were computed with implicit differentiation of
`{(C − γ(σ))·γ′(σ) = 0, |C − γ(σ)|² = d²}`.
- The Jacobian `∂s_j/∂p` has rank **11** (singular-value gap 10⁻² → 10⁻⁵⁹), and any 9 of its rows
  have rank 9. So for a generic nonic the realization variety has dimension **11 − 9 = 2**,
  which confirms Round 5's "≥ 2".
- The kernel is 7-dimensional. 5 directions are explained (similarities 4 and the `(A, B, D)`
  scale 1). **2 are unexplained**: possibly a hidden symmetry of the offset × conic family. Not
  yet identified.

**What constructing `am` would buy: division values, first new at `p = 11`.** With
`m = 1/5`: `℘(u) = 1/sn²(u) − (1 + m)/3`, with `g₂ = (4/3)(1 − m + m²)` and
`g₃ = (4/27)(1 + m)(m − 2)(2m − 1)` (checked numerically). The 11-division polynomial has degree 60,
is **irreducible over ℚ**, and vanishes at `℘(4K/11)`. Frobenius data (`a_p` for `p ≤ 173`):
- not Borel, since `ψ₁₁` is irreducible;
- not the normalizer of a split Cartan, which is not transitive on the 60 classes;
- not the normalizer of a non-split Cartan, since e.g. `a₂₃ = −4` has `a² − 4p` a nonzero square mod 11
  and `a ≠ 0`;
- not exceptional, since some Frobenius has projective order 10.

So the image contains `SL₂(𝔽₁₁)`. `PSL₂(𝔽₁₁)` has no proper subgroup of index < 11, so
`sn²(4K/11)` (degree 60) needs a step of degree ≥ 11 that no current engine supplies. For `p = 5`
and `p = 7` the division values reduce to steps of degree ≤ 6 and ≤ 8 (line, then vector in the
line), so they bring nothing new. `K = F(π/2)` is P-constructible (`ellipticF_Pconstructible`), so
`am(4K/11)` is a single, well-posed target.

**The construction of `am` is unchanged.** No construction near 0 was found. The obstruction in
`Jacobi.lean` (arc-length inversion solves `J(T) = L`, not `J(T) − algebraic = L`, and every drawable
arc-length differential has poles) still stands. Its two loopholes (several inversions whose
derivatives cancel, and curve parameters computed from `u`) remain unexplored.

## Open problem everything reduces to

Find, using only auxiliary equations of degree ≤ 8 (with real roots, certifiable), a
P-constructible line on either

- `{p₁ = 0, 6p₄ = p₂²}` ⊂ ℙ⁷. Then the `M³ + v` engine applies: F₅ on the line is a quintic,
  which always has a real root. **This route is now ruled out for `s = 0`** (result 1 above), and
  degenerate for `s = 1` (result 2).
- `{p₁ = p₃ = p₅ = 0}` ⊂ ℙ⁷, avoiding the pairing ℙ³'s. Then S₇ on the line is a septic, and the
  `t·Q(t²) + c` engine solves every real nonic.

The generic constructions measured so far give full symmetric groups of degree 20 or more.
