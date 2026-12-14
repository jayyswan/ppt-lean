# Digest 01 — `notes/algebraic/` after `SUMMARY.md`

**Scope.** Research notes written after `SUMMARY.md` (last section §11 C1, 2026-11-11): the 11-12/13 streams `D1E`, `D1`, `D3`, `D4`, `F1`, `G2`, `P1prime`, `P2prime`, `P5prime`, `R1`, `R2`, `R3`, `R3-revisions`, `PLAN-forward-search`, plus `D0`/`D0-G`/`D5`/`PLAN-degree9` (11-13 → 11-20) and `Nonic-five-cubic` (12-11). Earlier streams cited inside them (`A1`, `B3`, `C1`, `H1`, `N1a`, `Q1`–`Q3`, `W1`, `X1`, `Y1a`, `Z4`, `Z5`, `Z8`) are referenced, not re-digested.

**Tags.** Sources use `[Proof]`, `[Proof sketch]`, `[Computed, exact]`, `[Computed, numeric]`, `[Computed, exact mod p]`, `[Computed, filter only]`, `[Wolfram]`, `[Python]`, `[Heuristic]`, `[Cited]`, `[Cited from memory]`, `[Open]`, `[Lean]`; `Q1` also `[Inferred]`, `[Search result]`. Canonical Proof/Defs tags: `[Lean]`, `[exact]`, `[exact mod p]`, `[interval]`, `[numerical]`, `[proof-sketch]`, `*unchecked*`. Universal scoping rule: **a negative is about one route and one searched box, never about `algebraic_Pconstructible`.**

---

## 1. Overview & Timeline

### 1.1 Where the baseline stopped

`SUMMARY.md` ends at the *bookkeeping* stage. Its frontier is `{p₁ = p₃ = p₅ = p₇ = 0}` in the trace-zero hyperplane; its laws count parameters: an engine with `F` linear dials carries `c = n + 1 − F` conditions (N2), offsets buy degree exponentially in depth, and every all-`K` construction is blocked because a uniform one would bound resolvent degree (C1 §5). The only known engine family recorded there is `tri(D)` / `pp(p, q)`, with C1's sine × sine engine as the last addition.

### 1.2 Three shifts

1. **From "is any route in range?" to "which is cheapest at n = 9?"** `Q1`–`Q3` certify that no circle-method or solvable-point theorem reaches these varieties and state the obstruction as a dimension/equation ratio `dim X / R`. The D-stream and `PLAN-degree9` then run a *census* at n = 9, where Hilbert's nonic makes degree counting concrete.
2. **From "uniform formula" to "one field, one named base class".** `P1prime` shows the plan's conjecture is vacuous unless `𝓛` is fixed, and isolates `(T_β; 𝓛)`. `P2prime` and `P5prime` then kill the two obvious mechanisms (finite abelian descent under solvable base change; Rumely–Moret-Bailly steering).
3. **From "all constructions alike" to "least number of squares".** `R1`–`R3` recast Theorem R as an isogeny condition on `C_B = H̃`, prove a strict linear minimum `J_min(n) = n − 2`, and park the route because no computation can see `L`-points.

Terminal state: one explicit degree-10 hypersurface (E), one explicit degree-180 hypersurface (G), one lower bound `deg S ≥ 1466`, one rigid class of possible subvarieties in `W₂`, one scoped `PSp₄(3)` exclusion, and two Lean layers (solvable, Taylor-conditional) green.

### 1.3 Timeline

| date | note(s) | event |
|---|---|---|
| 2026-11-06 | `Q1`,`Q2`,`Q3` | Lemma LS, Theorem H\*, regime table, `dim/R` invariant |
| 2026-11-11 | `SUMMARY.md` §11 | C1 sine × sine engine (baseline end) |
| 2026-11-12 | `P1prime` | `(T_β; 𝓛)`, class chain, Lemma D, Theorem 2 |
| 2026-11-12 | `R1` | isogeny reformulation; review corrections C1–C7 |
| 2026-11-12 | `R2` | `J_min = n − 2`; Type I/II split; review corrections |
| 2026-11-12 | `R3`, `R3-revisions` | n = 5/6/7 search; **parked, not closed** |
| 2026-11-12 | `P2prime` | Stoll restates the target; Proposition B |
| 2026-11-12/13 | `F1` | `W_m`, Kodaira table, Bring–Jerrard calibration |
| 2026-11-13 | `D1E` | row E: `4725 s_λ = H(p₁,p₃,p₅,p₇)` |
| 2026-11-13 | `D1`,`D3`,`D4` | degree 30 / genus-1 trick / degree ≥ 36 |
| 2026-11-13 | `P5prime` | RMB cannot steer a sparse shape |
| 2026-11-13 | `F2` | families in `W₂` = isomorphism correspondences |
| 2026-11-13 | `PLAN-forward-search` | enumerate `λ`, not `K`; stages A,B done |
| 2026-11-19 | `D0-G` | row G hypersurface degree 180 |
| 2026-11-20 | `D0`, `D5`, `PLAN-degree9` | census; `deg S ≥ 1466`; `K_S = 13H − 3R` |
| 2026-12-11 | `Nonic-five-cubic` | `PSp₄(3)`, `[E:F] = 25920`, interval certificate |

---

## 2. Key Results & Claims

### 2.1 D-stream: degree-9 linear-dial census

**Framework (`D0.md` §1) [Proof].** A route is a carrier `t ↦ (X(t),Y(t))` plus partner `G(x,y)=0`; `N(t) = G(X(t),Y(t))`. Split dials into jointly linear ones (`Λ`, `F = dim Λ`) and the rest `V`. Then `c_lin = 10 − F` conditions on `(τ,V)` (N2's `n+1−F` with trivial identities removed) and `c_τ = 9 − r`, where `r` is the rank of the root Jacobian `∂τ_j/∂(dials) = −(∂N/∂u)(τ_j)/N′(τ_j)`; `s` is its rank after appending `dV`, `s − r` the fibre dimension. `c_lin` is the arithmetic number: it cuts the locus out of `(τ,V)`-space, and a rational or `L`-point is needed on it.

**Census at n = 9 (`D0.md` §2) [Computed, exact].** Max `F = 9` (`c_lin = 1`) is attained exactly by **E**, **D1**, **F** — all with a rational sextic, hence rational generator (T9Q). `F = 8`: **H**, **C**, **L**, **K**. `F = 7`: **G**. `F = 6`: **I**, **J** (= D4), **A**, **B**. `F = 5`: **N**. So *no drawable pair has 10 jointly linear dials*; pure linear algebra cannot close T9Q or T9P, every route pays ≥ 1 condition.

**Row E, the Schur condition (`D0.md` §3.1; `D1E.md` §1–2) [Proof].** Cubic Bézier `(t², Y(t))` against `y = g(x)`, `g ∈ ℚ[x]`, `deg ≤ 6`: `N = Y(t) − g(t²)` has support `{0,1,2,3,4,6,8,10,12}`, and the construction exists iff

> `s_{(4,3,2,1)}(τ₁, …, τ₉) = 0`,

i.e. the dual Jacobi–Trudi determinant `det [[e₄,e₅,e₆,e₇],[e₂,e₃,e₄,e₅],[1,e₁,e₂,e₃],[0,0,1,e₁]] = 0`, linear in `e₇`, involving only `e₁ … e₇`. Centred: `e₃(e₇ − e₃e₄ + e₂e₅) = e₅²`, which contains `{p₁ = p₃ = p₅ = 0}`. `Z_K` is a degree-10 cone over a hypersurface of `ℙ⁸`; `10 > 9` makes it general type (`K_Z = O(1)`), so rational points are not expected Zariski dense `[Heuristic]`.

**Row E, power sums (`D1E.md` §0.1) [Proof].** Write `χ(t) = A(t²) + tB(t²)`. D0's determinant is the Hankel determinant `c₁c₃ − c₂²` of `A/B` at `u = ∞` — the Padé condition that `A/B` matches a `(1,1)` function to order `u⁻³`. Since `χ(−t)/χ(t) = −exp(2S)`, `S = Σ_{k odd} p_k/(k t^k)`, one has `A/B = −t·tanh S`, so the `c_k` are polynomials in the odd power sums alone, and

> `4725·s_{(4,3,2,1)}(τ) = H(p₁,p₃,p₅,p₇)`,
> `H = p₁¹⁰ − 15p₁⁷p₃ − 175p₁p₃³ + 63p₁⁵p₅ + 315p₁²p₃p₅ − 189p₅² − 225p₁³p₇ + 225p₃p₇`.

Centred, this is **`25 p₃ p₇ = 21 p₅²`**, the determinant of `[[25p₃,21p₅],[p₅,p₇]]`. The identity is a polynomial identity in `p₁ … p₇` (Newton), hence a proof by algebraic independence in 9 variables. `H` is linear in `p₇` with coefficient `225(p₃ − p₁³)`. Loci: `{p₃ = p₅ = 0}` (old frontier, CY base) and `{p₅ = p₇ = 0}` (a `(5,7)` CI, `K = O(4)`, worse). The pencil parameter `μ = c₂/c₁` is a weight-2 invariant, so scaling `τ` moves it by squares: searching the pencil is the same search.

**Row E, normal form (`D1E.md` §0.2, §2) [Proof].** A monic nonic `χ` is an E polynomial iff `χ(t) = σ(t)·E(t²) + r(t)` with `σ` monic cubic, `E` monic cubic, `deg r ≤ 1`; then `N = χ(t)·σ(−t)`. Over ℚ, `σ,E,r` are rational whenever `χ` is, and `(σ,E,r) ↦ (e₁…e₉)` has Jacobian rank 8, so the map is dominant onto the irreducible E hypersurface `[Computed, exact]`. Hence **K is E-solvable iff K is the root field of some rational `σ(t)E(t²) + r(t)`**: an explicit 8-parameter rational family of nonics. In `K`: there are rational cubic `σ`, rational linear `r` with `−r(τ)/σ(τ) ∈ τ⁶ + span_ℚ(1, τ², τ⁴)`.

**Row E, controls and searches (`D0.md` §3.2–3.3; `D1E.md` §0.4–0.5) [Computed, exact].** `q_c = ∏_{a∈A}(x−a) + x + 1`, `A = {−10,−9,−8,−7,1,6,8,9,10}`, is totally real with Gal `S₉` (Frobenius `(9)`, `(4,5)`, `(1,8)`); its crossing polynomial is integral, `N = q_c(t)·(−(t−7)(t+1)(t+6))`, with `Y = −t³ + 993244219t² + 85t − 914457558` and `g(u) = u⁶ − 331u⁵ + 42603u⁴ − 2665993u³ + 81410297u²`. The non-degenerate test field is `q₃ = ∏_{a∈{−9,−6,−4,−1,0,2,5,7,10}}(x−a) + 3x⁶ + 5x⁵ − 2x⁴ + x³ + 2x + 1`, totally real, `S₉`. Search: LLL-reduced trace-zero lattice, `c ∈ {−2..2}⁸` (195,312 directions), shift free over ℚ → **no hit on `q₃`**, exactly the planted solution on `q_c` (`c = (1,0,…,0)`, `h = 0`; 378 vs 364 mod-13…73 survivors). D0's height-1 box on `q₃` (3,280 classes) is likewise null. ≈ 6 s per 24k directions.

**Test-field caution (`D0.md` §0.4) [Proof].** `q₁ = ∏_{i=−4}^{4}(x−i) + 1 = x·Q(x²) + 1` has `e₁ = e₃ = e₅ = e₇ = 0` at `β`, so both the odd engine and E solve it; more generally **every `∏(x−aᵢ) + c` is degenerate for E**, since E sees only `e₁ … e₇`, which `c` does not move. Such fields must be avoided for any top-coefficient route. `D1E.md` §2 explains why integer controls exist: if `A = S ∪ (−S′) ∪ S′` with `|S| = |S′| = 3` then `∏_{a∈A}(x−a) = σ(x)E(x²)`.

**D1 (`D1.md`) [Computed, exact + Proof].** Cubic Bézier against a ℚ-sextic graph: the ℚ-condition is a `66 − 36 = 30` degree determinant; on `q₃` along `τ = β + sβ²`, the 66-degree determinant is the Vandermonde factor of degree 36 times an **irreducible** degree-30 factor (for `X = t³` and `X = t³ + t`). With `b` free: weighted hypersurface of degree 30 in `ℙ(1⁹,2)`, `K = O(19)`. **Over ℚ, D1 is dominated by E** (30 vs 10, same kind of point). Over `F` with `g` fixed rational: `r = 8`, `c_τ = 1`, **real capacity 18, attained** (`g = T₆`, `X = T₃` gives `T₁₈ − Y` with 18 real roots); degree unmeasured.

**Row F (`D0.md`) [Proof sketch + Computed].** Egg × ℚ-sextic: `F = 9`, `c_lin = c_τ = 1`, real cap 12, locus a **hypersurface of degree 26**. Dominated by E (same `F`, 26 vs 10, no shift).

**Row G (`D0-G.md`) [Computed, exact mod p].** Bézier × P-quartic: the locus `Z ⊂ K ⊗ ℂ ≅ ℂ⁹` is a hypersurface of degree **180**, **irreducible over ℚ**. Normalise `X = t³ + at² + bt`; `τ ∈ Z` iff the `5 × 3` matrix of `t⁴ … t⁸` coefficients of `X^k mod χ_τ` (`k = 2,3,4`) has rank ≤ 2 (codim 3 in `(τ,a,b)`). Restrict to a random line, solve the `3 × 3` minors in `(a,b,s)`: p = 32003 (seeds 1–3), 1000003, 65521 all give 180 solutions of eliminant degree 180, squarefree, no conjugate collisions; control plants `X₀ = t³ + 16801t² + 31491t` and recovers `(a,b)` exactly; irreducibility from factor-degree subsets over 16 primes (`{0,180}` from p = 32057). Scoped negative: a line through `Z` meets it in 179 further points, a tangent in 178, so **the tangent-line (Lemma-A-style) use of G at n = 9 fails**; nothing about low-gonality curves on `Z`. Degrees: E 10, F 26, G 180.

**D4 (`D4.md`) [Computed, exact mod p + Proof].** `y = Q(x)`, `x = R(y)`, crossing degree 16, one condition on `τ`, `F = 6` (D0's count confirmed). Weighted homogeneous in centred `e₂ … e₉`; a relation of weight `w` propagates to `[30,35]`, and nullity is 0 at w = 10, 16, 20, 24, 28, 30,…,35 (p = 10007, 468–907 monomials, +60 points), so **`deg H ≥ 36`** (control cubic∘cubic: nullity 1 at w = 4, 6; 3 at w = 8). `Q = R` impossible: a Galois-stable 9-set would make `R` commute with a primitive group, hence fix all 9 points, but `R(x) = x` has 4 roots. Killed for Lemma A (`< 9`), dominated by E for T9Q, and for T9P the same kind of object as M1/G.

**D3, offset towers (`D3.md`) [Proof + Computed].** Layer 1 is free (a conic with an `F`-point). Layer 2 is **genus 1**: a `K_F`-point of `D : s₁² = h(t), σ² = g(t)`, an unramified double cover of `w² = g·h`. `D` is genus 0 iff `g,h` share a root, which for two positive definite real quadratics forces `B₂ ∝ I` (layer 2 conformal, merged with layer 1). Real structure: `D(ℝ) → ℙ¹(ℝ)` is unramified 4-sheeted with monodromy `V₄`, so Harnack leaves exactly 2 components: `Δ > 0`, `j(D) ≥ 1728`. With `h = 4t² + 1`, `g = 4t² + b²`:

> `j(D) = 256(b⁴ − b² + 1)³ / (b⁴(1 − b²)²)`, `J(D) = −4096(b² − 2)(b² + 1)(2b² − 1)`,

so `b ∈ (0,1)` covers `[1728, ∞)`, the sign of `J` changes at `b² = ½`, and both real forms occur. **R5:** the nine conjugates of any `Q ∈ K²` lie on a cubic `Γ_Q` over ℚ; solve `j_Legendre(b²) = j(Γ_Q)` (sextic in `b`) and match the `J` sign; `F*/F*² = {±1} = ℝ*/ℝ*²`, so equal `j` plus equal real form gives an `F`-isomorphism `D_b ≅ Γ_Q`. On `q₃`, `Q = (β, 2β² + β⁴)`: `j(Γ_Q) = 318376.9606377513151543713…` (103-digit numerator, 97-digit denominator, residual `< 10⁻⁵⁸⁶`), sextic roots `0.16730…, 0.98590…, 1.01429…, 5.97716…`, and `b = 0.1673033562…` matches; 11 of 18 small `Q` have `Δ > 0`. Remaining: **4 conic-support conditions** (rank ≤ 5 among `1, X, Y, X², XY, Y²`) against 3 free `F`-parameters for fixed `Q`, so `Q` must move and degrees in `Q` are very high; no sequential order with steps ≤ 8 was found.

**D5, surface of good lines (`D5.md`) [Computed, numeric with 45-digit refinement].** `S` = good component of the Fano scheme of lines of `X = {p₁ = p₃ = p₅ = 0} ⊂ ℙ⁸`. `deg S ≥ #(S ∩ σ₁₁(H))` for a general rational hyperplane `H` of the trace-zero `ℙ⁷`; damped Newton on 10 chart unknowns (4 cubics + 6 quintics), pairing lines (`Σ(u+sv)⁷ ≡ 0`) filtered as non-isolated. **1466 distinct lines, 952 real**, from 10,400 starts, seeds 1–5 (56, 372, 384, 384, 371), still growing; all refined at 45 digits (residual `< 10⁻³⁸`, moved `< 10⁻⁶`). Hence **`deg S ≥ 1466`** (B3: 25). Serrano (`C² > (k+1)²` ⇒ degree-k maps to `ℙ¹` extend) applies since `1466m² > 81`; intrinsic curves lie in `|42H|` (`Γ₇`, discriminant of a binary septic), `|8H|` (`Γ₂,₄`, `Res(p₂|_l,p₄|_l)`) and an unknown class `Γ_pl`. `q(S) = 0` expected (Lefschetz kills `H³(X)`), not proved. **Second pass §8 supersedes §2:** the normal map `N_Y → E|_Y` has a corank-1 jump along a curve `J'_π` on each of the 945 pairing components; a branch probe (ratio constant 1.0 and 1.4 for `ε = 3·10⁻² … 3·10⁻⁴`, positive control 1.09, negative control dying below `ε = 3·10⁻²`) shows `S ∋ l₀` at generic jump points. So `S ∩ Y_π ⊇ J'_π`, `R := Σ_π J'_π`, `deg J'_π ≥ 52` (52 isolated points on one `σ₁` hyperplane of `G(2,4)`; 6000 starts). Blow-up gives

> `K_S = 13H + 7R − 10R = 13H − 3R`, `p_a(D) = 1 + (13d − 3R·D)/2`,
> necessary condition `R·D ≥ d(16 − d)/3` (≥ 5 at d = 1, ≥ 22 at d = 8).

Upper bounds `R·D ≤ (13d+2)/3` and `R·D ≤ μ_max(Sym⁷S*|_D) ≤ 7d` are compatible, so the pencil is **not excluded**; `K_S ≠ 13H` and the Castelnuovo kill fails. D5 is **open**.

**Ranking (`D0.md` §4; `D1E.md` §8).** T9Q: **E** (degree 10, contains `{p₁=p₃=p₅=0}`), then **D1 on `q₃`** (E is D1's boundary `x₃ → 0`), then **H** (two rational sextics, one rotated; `c_lin = 2` but a 3-dimensional family of rational sextics for every generator, the largest fibre in the census), then F, C/L, K. P dials: M2 (Bézier × egg, `c_τ = 0`, finite fibre, ≤ 8 real crossings found), I (ℚ-sextic × rotated P-quartic, codim-4 locus of generators over `L`), then M1/G/J. "Do no more box searches."

### 2.2 F/G-stream: engines, families, what constructors can draw

**`W_m` (`F1.md` §2.2) [Proof sketch; corrects the plan].** `W_m = Ĉ^m/(S_d × S_m)`, `S_d` diagonal, `S_m` permuting factors; `π: W_m → Sym^m ℙ¹ = ℙ^m` is finite of degree `(d!)^{m−1}`, `dim W_m = m`. It is **one variety over ℚ, not a twist** (the twist appears only after `L`/`K` is fixed); `ℚ`-points over irreducible `h` correspond to the degree-`d` fields `K₀` of Prop. 2.1.

**Descent criterion (`F1.md` §2.1) [Proof].** `(g,λ)` is a solution iff `B_h = ℚ[x]/(N_h)` has a subalgebra `K` of dimension `d` with `K·ℚ(λ) = B_h`; for a field `B_h` this is a `G`-invariant partition of the `n = dm` embeddings into `d` blocks meeting each fibre once. If the fibre group over `ℚ(λ)` is primitive and `m < d`, every block system of size `m` is automatically of this kind.

**Engine collapse (`F1.md` §2.4) [Proof].** `tri(D)` is `pp(D−1,1)` after `x ↦ 1/x`, `λ ↦ −1/λ`; `pp(p,q) = pp(q,p)` after `x ↦ 1−x`. The degree-`d` engines are exactly `pp(p,q)`, `p > q ≥ 1` coprime, `p+q = d`: d = 5: `pp(4,1)`, `pp(3,2)`; d = 6: `pp(5,1)`; d = 7: `pp(6,1)`, `pp(5,2)`, `pp(4,3)`; d = 8: `pp(7,1)`, `pp(5,3)`; d = 9: `pp(8,1)`, `pp(7,2)`, `pp(5,4)` — **11 engines**, not 11 plus 5 `tri`.

**Kodaira table (`F1.md` §2.3) [Computed, exact; `scripts/F1_kodaira.py`].** `p_g = dim (Λ²V)^{S_d}`, `q = 0`, `K_W² = (K_X − R)²/|Γ|`; singular points resolved by Hirzebruch–Jung after removing reflections; `K_S²` computed twice (Noether and locally) and they agree in every case. Key rows: `pp(8,1) = tri(9)`: `g(Ĉ) = 47881`, `p_g = 3304`, `K_S² = 23670`, general type; `pp(5,4)`: `g = 61489`, `p_g = 5307`, `K_S² = 39584`, general type; `pp(7,2)`: 57601, 4777, 34628. Controls `pp(2,1)`, `pp(3,1)` rational. `pp(4,1) = tri(5)`: `g = 4` (Bring's curve `{Σx = Σx² = Σx³ = 0} ⊂ ℙ⁴`), `p_g = 0`, `K_S² = 2` — rational **or** general type `[Open]`; `pp(3,2)`: `K_S² = −1`, undecided; `pp(5,1) = tri(6)`: `K_S² = −2`, `κ ≥ 0`, undecided. **`W₂` is of general type for all eight engines with `7 ≤ d ≤ 9`**; not shown for d = 5, 6.

**Bring–Jerrard calibration (`F1.md` §5) [Computed, exact].** All 20 quintic fields (10 `S₅`, 5 `A₅`, 5 totally real `S₅`): Bring–Jerrard gives a `tri(5)` solution, each proved by an exact Trager check that `K` has a root in `B_h`; 40 wrong-field pairings return `False`. Sizes: `m = 6` (tower 2·3) when `Tr y²` has a small rational zero (8 fields, `h` of 32–118 digits); `m = 12` (tower 2·2·3) otherwise (11 fields, 186–351 digits); `x⁵ − x − 1` gives `m = 4`, 18 digits. Stage C boxes for comparison: `m = 2` at `H = 300`, `m = 3` at `H = 40`, `m = 4` at `H = 12`. **Realness [Proof + Computed]:** for totally real `K` no real `λ` exists (`Tr y² = Σyᵢ² > 0`; `tri(5)` real capacity 3); all 5 totally real `h` have signature `(0,6)`. C4 should enumerate by the tower, not by `h`.

**Families in `W₂` (`F2.md`) [Proof + Computed].**
- **Prop. 3.1:** for all five engines with `d ∈ {8,9}`, any family `Y ⊂ W₂` of geometric genus ≤ 1 reaching a `K` with group ⊇ `A_d` lies over `Γ ⊂ ℙ¹ × ℙ¹` along which the two fibre covers are **isomorphic** (`λ₁*g ≅ λ₂*g` over `ℚ̄(Γ)`); then `Y ≅ Γ`, `g(Γ) ≤ 1`, and every other curve in `W₂` has genus ≥ 2. Goursat + Riemann–Hurwitz, corrections exact: `d!χ′/4` vs bracket = 2340/1550 (`pp(7,1)`), 3108/1608 (`pp(5,3)`), 23940/7762 (`pp(8,1)`), 28800/9874 (`pp(7,2)`), 30744/7838 (`pp(5,4)`). Too crude for `d ≤ 7`.
- **No extra automorphisms [Proof, Singerman]:** `Aut(Ĉ) = S_d` for all 11 engines (`Δ(2,pq,d)` maximal); graphs of automorphisms lie over the diagonal, giving only trivial solutions.
- **No Hecke families for `d ≥ 7` [Proof, Margulis + Takeuchi; computed arithmeticity]:** `Δ(2,pq,d)` is arithmetic exactly for the d = 5, 6 engines (`scripts/F2_arith.py`, validated on Takeuchi's list: `(2,4,5)`, `(2,5,6)` arithmetic; all eight `d ∈ {7,8,9}` not). For `d ≥ 7`, `Comm(Δ) = Δ`.
- **d = 5 commensurator element fails [Computed, exact over `F_ℓ`]:** `Δ(4,4,5) ⊂ Δ(2,4,5)` (index 6) and in `Δ(2,4,10)`; Belyi map `λ₁(s) = −(s²−6s+25)(s−1)⁴/(3125 s)`, involution `α(s) = 25s/(6s−25)`. Cycle types of `x⁴(1−x) − λ_i(s)` disagree at **4120 of 13375** étale points, in every residue class of `ℓ mod 20` (not a constant twist); every type is an F20 type, so `D = Ĉ/F20` and this reaches only solvable quintics.
- **Low bidegrees:** `(1,k)`, `(k,1)`, `(2,2)` excluded by proof (Lemma 5.1, Cor 5.2); `(2,3)`, `(3,2)`, `(3,3)` by exact `F_ℓ` search at `ℓ ∈ {101,103,107,109,113}` for the five `d ∈ {8,9}` engines (75 runs, all null; constant-table control passes, real tables fail within 4 points).
- **Remaining [Open]:** a *ramified* isomorphism correspondence `Γ` of genus ≤ 1, bidegree outside `{1,2,3}²`. No mechanism known.

**G1, resolvent-degree literature (`G1.md`) [Cited].** `RD(n) ≤ n − r` for `n ≥ F(r)`, `F(1..7) = 2,3,4,5,9,41,121`; Sutherland `G(r) ≤ F(r)`; Brauer `n ≥ (r−1)! + 1`. An `x^n = (poly of degree d)` engine needs `r = n − d − 1` removals: quartic engine reaches n = 9 (Hilbert's nonic, `F(5) = 9`), sextic engine `x^n = P₆(x)` reaches n ≤ 12 and fails at n = 13. **Realness is the first-order obstruction, not auxiliary degree:** (R1) totally real `f` has no real `τ` with `p₂ = 0`; (R2) a real Tschirnhaus image of a totally real `f` is totally real, so a `t`-term shape needs `n ≤ 2(t−1)` (Descartes); (R3) isotropic subspaces of `{p₁ = p₂ = 0}` have dimension ≤ `s` (or `s−1`) by Sylvester; (R4) for `n ≥ 6`, `s ≥ 1` the trace-zero part is indefinite and isotropic over ℚ (Meyer). Lead: **square lift** `g(y) = f(y² + c)`, degree `2n`, 2 real roots and `n−1` conjugate pairs, group in `C₂ wr S_n` (only nonabelian composition factor `A_n`).

**G2, catalogue (`G2.md`) [Proof sketch + Wolfram].** Every algebraic `PConstructibleCurve` is a piece of `Aff ∘ (offset ∘ Aff)^j (B)`, `B` ∈ {line, ellipse, closure of a cubic Bézier, ℚ-polynomial graph of degree ≤ 6, rational power law}; no union constructor. **`M_j ≤ 6 + 3j`** (2 shape + 1 distance per layer; equality measured j ≤ 2). **Cubic Béziers carry no invariant** (8 control coordinates → 6-dim image; closure is an affine image of `y² = x²(x±1)` or the cusp). Towers: `D_j = (j+2)·2^j` (measured 2, 6, 16, 40 for j = 0..3 over the parabola) and

> `g_j = 1 + 2^j (g₀ − 1 + j m/2)`,

verified j ≤ 3 (parabola 0, 1, 5, 17, 49, …). Parameters ≈ `3 log₂ D`: **linear in depth, logarithmic in degree**. A line crossing is versal on monic degree-`D` polynomials iff `M − 2 = D`; only `D ≤ 4` in the catalogue. The parabola offset is the closest miss (dimension 5 inside the 6-dim monic sextics, codimension 1). Quintic invariant `J = A³/B²`; sextic invariants `A³/B²`, `A²/C`: an arbitrary P-quintic/sextic graph is not an `Aff`-image of a ℚ-graph, and the obstruction is purely in the invariants.

### 2.3 P′-stream: minimal conjecture and two failed mechanisms

**Vacuity and class chain (`P1prime.md` §0.1, §2) [Proof].** If `L` may be any real subfield of `F`, `(T_K)` is equivalent to `β ∈ F` (take `L = ℚ(β)`); a conjecture with content must fix `𝓛`.

| `𝓛` | fields | known ⊂ F by | implied by |
|---|---|---|---|
| TR-solv | totally real solvable | X1 | Taylor's question |
| R-solv | real solvable (only `L ⊂ ℝ` constrained) | X1 | TR-solv |
| E | subfields of E (degree ≤ 8 and solvable) | (E-deg8), (E-solv) | R-solv |
| F_{<n} | real fields generated over E by degree < n numbers | induction | E |
| 𝓛_∞ | closure of E under real engine steps | definition | F_{<n} for all n |

The last row is self-referential, so only TR-solv, R-solv, E and the inductive `F_{<n}` are non-circular.

**Lemma D (`P1prime.md` §2) [Proof].** For `n ≥ 9`, `Gal(Ω/ℚ) ⊇ A_n`, and every `L ⊂ F_{<n}`, `L ∩ Ω ⊆ ℚ(√disc q)`. Hence `q` stays irreducible over `L` and `K_L = L(β)` has group `A_n` or `S_n` over `L`. Proof: composition factors of `Gal(L̂/ℚ)` are abelian, sections of `S₈`, or sections of `S_k` for `k < n`, while `A_n` is not a section of `S_m` for `m < n`. Consequence: enlarging the base never simplifies `K`.

**The conjecture (`P1prime.md` §3).** `(T_β; 𝓛)`: there are `L ∈ 𝓛`, finite real `M ⊇ L(β)`, an engine `e` and `λ ∈ B_e(L)` with `M = L(x₀)` for a real root `x₀ ∈ D_e` of `f_{e,λ}`. Engines: `tri(D)` (`x^D + ax + b`, `ℝ∖{0}`), `pp(p,q)` (`x^p(1−x)^q − λ`, `ℝ∖{0,1}`), `cheb(p,q)` (`T_p + aT_q + c`, `[−1,1]`), `five(p,q)` (five-term sine in `t = tan(θ/2)`, `ℝ`). **Theorem 1 [Proof]:** if `𝓛` consists of subfields of `F`, `(T_β; 𝓛)` implies `β ∈ P`. Allowed: `M ⊋ L(β)` (Theorem X: `M = L(√(β−c))`), overshoot (only one factor of the fibre algebra need be `M`), and only `σ₀` is constrained.

**Theorem 2 (`P1prime.md` §4) [Proof].** (I) twisted variety `Y_e^{M/L} ⊂ R_{M/L}𝔸¹ × B_e`; (II) specialisation (`M` is an `L`-factor of `L[x]/(f_{e,λ})`); (III) dependence. For `pp(p,q)`, (III) is **`τ` and `1−τ` multiplicatively dependent modulo `L^×`**: `τ^p(1−τ)^q ∈ L^×`. For `cheb`, it is collinearity of the Lissajous points `(T_q(τ_i), T_p(τ_i))`.

**The canonical curve (`P1prime.md` §4.2) [Proof].** For `pp(p,q)` the twist is a **curve**; its Galois closure `Ĉ_{p,q}` is Belyi with `S_d` action and branch points `{0, ∞, λ*}`, `λ* = p^p q^q/(p+q)^{p+q}`. With `e₀ = pq`, `e_∞ = d`:

> `2g − 2 = d!·(1 − 1/e₀ − 1/e_∞ − 1/2)`.

At `D = 9` (`tri(9) = pp(8,1)`): `g = 47881` — exactly H1's `Γ_{K′}`; at `(p,q) = (5,4)`: `g = 61489`. The only normal intermediate covers are `1`, `A_d`, `S_d`; `Ĉ/A_d` has genus 0 and its twist is the discriminant conic, which always has a point.

**Descent (`P2prime.md`) [Proof + scoped negative].** Under Stoll's `X(𝔸_L)^{f-ab}_• = X(L)`, `(T_β; 𝓛)` is *equivalent* to "for some `L,M,(p,q)` the f-ab set contains a point off the three branch fibres" — a restatement, since no unconditional non-emptiness proof avoids exhibiting a point. **Proposition B:** base change `L ⊇ k` removes the abelian descent obstruction for a fixed adelic point only if `[L:k]·c(x) = 0` in `∏_v J(k_v)_•/\hat{Sel}(J/k)`; an infinite-order point stays obstructed over **every** finite extension. Each odd level is cleared by some totally real solvable `L_n`, but local degrees grow like `log n` while a number field has bounded local degrees, so all levels cannot be cleared over the *same* `L`. Layer 1 (the class of `Pic¹_X` in `H¹(L,J)`) is the only place base change can act `[Open]`; Layer 2 (Abel–Jacobi image inside `\hat{Sel}(J/L)`) is a Chabauty / Mordell–Weil-sieve condition on position, which Lemma LS cannot move. **Kill criterion met in scoped form only.**

**Rumely–Moret-Bailly (`P5prime.md`) [Proof + scoped negative].** Without integrality conditions RMB is: local functions `f_v`, weak approximation in a Riemann–Roch space, optional Hilbert irreducibility in `f − t`. "Some `f` has a fibre over `t₀` that is an e-field" is equivalent to "`X` has a point over an e-field" (Prop. 2.1), so a shape constraint restates the problem. The shape condition is **not local once `N ≥ 5`**: "`M` is a tri(N)-field" is a point on the twist of a fixed curve of genus 0, 0, 4, 49, 481, 4681, 47881 for N = 4,…,10; at `N ≤ 4` it is local (Hasse–Minkowski) but those degrees are solvable anyway. Generic shape is high codimension: pulled-back `pp` covers form a family of dimension `2m + 1` in a Hurwitz space of dimension `2m(N−1)`, codimension `2m(N−2) − 1 ≥ 11` at `N = 5, m = 2`. The PRC output is totally real, but a totally real field of degree ≥ 4 is never tri- or pp (real capacity ≤ 3), so one must use Moret-Bailly's general local conditions, never the PRC statement. Chebyshev survives only in genus 0. **Verdict: no.**

**Enumerate `λ`, not `K` (`PLAN-forward-search.md`).** Fix `g`, enumerate `λ` over small solvable fields, compute the field each produces, keep those coming from a field `K` over ℚ. `K` is an *output*; dimension `m = [ℚ(λ):ℚ]` instead of `n·m`. Success would be a family (= special subvariety of `W_m`), a calibration, or a clean null with known coverage.

### 2.4 Q-stream: no counting theorem reaches these varieties

**Lemma LS (`Q1.md` §1) [Proof].** For number field `k`, finite `S`, finite `K_v/k_v`, there is finite `M/k` that is a tower of cyclic prime-degree steps, in which every real place of `k` splits completely, and every completion above `v ∈ S` contains a `k_v`-copy of `K_v`. Local Galois groups are solvable by the ramification filtration; serialise the steps; Grunwald–Wang applies because the special case needs `8 | n` while `n = ℓ` is prime. Totally real + solvable is preserved.

**Theorem H\* (`Q1.md` §4a) [Proof sketch, ingredients Cited].** For `X ⊂ ℙ^m_k` smooth, geometrically integral, `X^{σ₀}(ℝ) ≠ ∅`, and either `dim X ≥ (deg X − 1)2^{deg X} − 1` or in the Frei–Madritsch hypersurface / nonsingular-system / two-form ranges: there is solvable `L/k` with `X(L)` dense in `X^{σ₀}(ℝ)`; for `k = ℚ` the quadratic step is skipped and `L` is totally real. **Flaw found:** the statement over `k ⊂ ℝ` is false unless `k ⊂ ℚ^{tr,solv}`; counterexample `k = ℚ(α)` with `α` a real root of `x⁵ − x − 1` and `X = {(1:α)}`. Correct for `k = ℚ`. Novelty: LS is folklore, HP+WA is Frei–Madritsch 2017; the combination is a short observation Wooley did not make.

**Regime table (`Q2.md`) [Proof of the arithmetic].** Every route against its best threshold: sextic exact `V₂` (quadric in `ℙ⁷`; `H` applies but needs ℚ-points, done by Meyer/Hasse–Minkowski); MI-1 `V′_K` (`(2,3)` CI, 9 variables vs 36); Theorem O `O_4`/`W_r`/`W_0` (`(3,5,7)`, `(3,5,7,12)`, `(3,5,7,6)`; 9 vs `10^{5.7}`/`10^{9.5}`/`10^{7.6}`); Engine C (`(6,7,6)`, `(3,6,7)`); Theorem X's `I_{K′}` (surface, `D = (2n−2)!`); Theorem R's `V_τ` (`n−3` diagonal quadrics, dim 2); offset towers (`M = 3j + 4` against `δ_j ≥ 2^j`). **No row is in range.** For power sums `H` never beats Lemma A (`c = 4`: 4096 vs 25; `c = 6`: 1.99e7 vs 721). Offsets need `M ≥ n + n(n+1)(δ−1)2^{δ−1}` (δ = 8, n = 10: 98570), and `3j + 4` never catches `2^j`.

**The invariant (`Q3.md` §1.0) [Proof].** With `M` `L`-unknowns, `u` `K`-unknowns, `e` independent `K`-equations: `dim X = M + n(u−e)`, `R = ne`. Birch needs `dim ≳ 2R²` for quadrics; best linear-in-`R` bounds need `dim ≥ 8R`; Theorem H(a) needs `(deg X − 1)2^{deg X} − 1`. Design target: `dim X ≥ c·n·e`. Theorem R's `X_J`: `dim = n + 2J`, `R = nJ`, so `dim/R → 0` — the deficit is *dimension*, not the number of unknowns. Source by source: every non-base summand of a drawn tower is `d·√Q(u)` with `Q` **binary** quadratic, so square conditions are always `Q_j(1,τ)` (3 coefficients, `n` equations); a second field element costs a whole `K`-equation (net loss for `n > 8`); a cubic Bézier with quadratic `x` gives one extra linear base parameter, so Theorem R needs **`J ≥ n − 2`** instead of `n − 1`; non-square `ρ_j` is the same problem one level up. Conclusion: `dim X ≤ 4e + n + O(1)` against `R ≥ ne`, i.e. `dim/R ≤ 4/n + 1/e + o(1)`. **The missing object is a constructor with ≥ `c·n` P-parameters per `K`-condition.**

### 2.5 R-stream: the simultaneous-squares route

**Isogeny form (`R1.md` §0) [Proof].** `H: y² = ∏_{j=1}^J Q_j(x)` has genus `g = J−1` and no real branch points; `H̃ = C₁ ×_{ℙ¹} ⋯ ×_{ℙ¹} C_J` with `C_j: v_j² = Q_j(x)`. Then `π: H̃ → H`, `(x,v₁,…,v_J) ↦ (x, ∏v_j)`, is an **unramified** Galois cover with group `(ℤ/2)^{J−1}`, and for `P = (τ, y_τ) ∈ H(K_L)`:

> `Q_j(τ) ∈ K_L^{×2}` for all `j` ⟺ `P ∈ π(H̃(K_L))` ⟺ `[P − ∞⁺] ∈ im(π_*: Jac(H̃)(K_L) → Jac(H)(K_L))`.

The obstruction is the `J−1` Kummer classes `[Q_1(τ)], …, [Q_{J−1}(τ)]` in `H¹(K_L,(ℤ/2)^{J−1})`. The plan's "point lies in `2·Jac(H)(K_L)`" is **too strong**: `2·Jac(H) ⊂ im(π_*)`, `[Jac(H):im(π_*)] = 2^{J−1}`, `[im(π_*):2·Jac(H)] = 2^{J−1}`. The strong condition "`2R = [P−∞⁺]`" has codimension `g−1 = J−2`, i.e. `(J−2)n` equations over `L` (the plan's count); for fixed `H` the solutions form `R_H → H`, étale of degree `4^g`, of genus

> `g(R_H) = 1 + 4^{J−1}(J−2)`, i.e. `1, 17, 129, …` at `J = 2, 3, 4`.

**Review corrections (`R1.md` top) [Proof].** C1: `π_*` is **not** an isogeny; `dim Jac(H̃) = 1 + 2^{J−1}(J−2) > J−1 = dim Jac(H)`, so `ker π_*` has positive dimension. The right object is an isogeny `φ: A → Jac(H)` of degree `2^{J−1}` with `ker φ ≅ (ℤ/2)^{J−1}`; the class lives in `H¹(K_L, ker φ)`. C2: "index = degree" is geometric only; what is proved is `2·Jac(H)(K_L) ⊂ φ(A(K_L)) ⊂ Jac(H)(K_L)`, no index on rational points. C3: for even degree the descent lands in `A^×/(K_L^×·A^{×2})`, so 2-divisibility asks the classes `[c_j]` to be **equal** modulo `±K_L^{×2}`, not to vanish; `K_L(ω_j) = K_L(i)` makes the case distinction vacuous. C4: `Jac(H)[2](L)` has rank `J−1` for odd `J`, `J` for even `J`; only `ker φ` is always `J−1`. C5: Faltings does not apply to `L` (infinite, closed under square roots). C6: `∏_{i=1}^{5}(x−i) + 1` is `−(x⁵ − 5x³ + 4x − 1)` under `x ↦ 3−x`, so Y1a §5 and Y1b §5 are the **same field**. C7: `H̃ = C_B`; the doubling route costs genus `1 + 4^{J−1}(J−2)`; **no group-law handle**.

**Two counts (`R2.md`) [Proof].** **Type I:** a parameter jointly linear with the offsets in the single `K_L`-equation; linear algebra guarantees a nonzero `L`-solution once unknowns exceed the `n` equations (Lemma 1). **Type II:** linear for fixed tower but applied to a tower whose parameters enter nonlinearly; gives a determinantal condition of codimension `n − P` (Lemma 2), no guaranteed point.

**Strict linear minimum (`R2.md` §0.2) [Proof].** The maximum is the cubic Bézier base of Q3 (two jointly linear base parameters) plus a fixed-slope line (one intercept):

> `J_min(n) = n − 2`, uniformly in `K`; at `n ≥ 9`, `J ≥ 7` and `g(C_B) ≥ 321`.

Parabola and power-law bases give one, every other base zero; no partner other than a fixed-slope line contributes a jointly linear parameter uniformly in `K` (the `K`-specific `exp` exception gives ≤ 2 and `J ≥ n−3` for special `K`).

**Dimension-count bound (`R2.md` §0.3) [Proof + Wolfram].** A conic (5 projective parameters) or a quartic graph (5 coefficients) gives the generic rank condition `n − 5`, so `J = n − 7` sharp or `J = n − 6` in the plan's convention; this is an **upper** bound. The catch: conic/quartic parameters are **Type II** (a nonzero binary quadratic cannot vanish on a 2-dimensional direction space), so at n = 9 the conic route is `SS` plus a 4-condition `L`-point problem — a sum of two open problems.

**`R2.md` C1 (overrides the body).** "Sharp `n − 7`" is wrong: the solution set in the `T = J + B` tower parameters is a cone of projective dimension `T − 1`, and `T − 1 ≥ n − 5` gives `J ≥ n − 6` with `B = 2`. Hence **n = 9 needs `J = 3` (genus 5), not `J = 2` (genus 1)**; n = 9, `J = 2` is generically only the zero tower; n = 10 needs `J = 4` (genus 17); the n = 6, 7 remarks shift by one (n = 6: `J = 0`; n = 7: `J = 1`); H1's `n − 6` convention was right.

**Source table and sine no-go (`R2.md` §2.4, §5) [Proof].** Sources: parabola/power-law base (1), cubic Bézier base (2), fixed-slope line (1), circle (3), conic (5), quartic graph (5), cubic graph and ℚ-quintic/sextic graph (4). The **five-term sine partner is not a source**: at an algebraic crossing `τ` and `ωτ+φ` are algebraic, so algebraic `sin(ωτ+φ)` makes `e^{i(ωτ+φ)}` algebraic, contradicting Lindemann–Weierstrass unless `ωτ+φ = 0`, where the sine curve is a horizontal line. Amplitude, frequency, phase do not enter linearly. Overshoot is a degree/realness device, not a parameter source.

**R3 search (`R3.md`, `R3-revisions.md`) [Computed, exact].** Field scope: `ℚ` in boxes `|coords| ≤ H`, plus `ℚ(√d)` at `H = 1`; no cubic `L`. `V_τ = {ρ ∈ K : ρ² ∈ ⟨1,τ,τ²⟩}`, `ℓ_τ = ℚ⟨1,τ⟩`.
- n = 5 control: the same `V_τ` code recovers all four of Y1a's positive-definite forms at `H = 11` (first at `H = 6`) plus five further forms; all nine identities `ρ² = Q(β)` and discriminants verified in Wolfram.
- n = 6 K3: for `τ = β`, every ℚ-point with `|ρ| ≤ 9` lies on `ℓ_τ`; same for 324 `τ`-classes at H = 2,3 and 48 at H = 4,5.
- n = 7: `τ = β` through `H = 6`, 324 classes at H = 2, 48 at H = 3 — every ℚ-point in the box is on `ℓ_τ`, so neither `J = n−2 = 5` nor `J = n−1 = 6` is met by a ℚ-point there.
- n = 6 K3 genus-1 fibrations: none descends to `L` among the 15 rank-4 net members; quadrics and both rulings are defined over the same degree-15 fields (stabiliser `S₂ × S₄`), ruling discriminant `δ = ∏ w_k` a square there with norm `(7^15 · 23^3 · 53^6)²`. `[Proof; Wolfram]`
- Quadratic `L`-search at H = 1 is close to vacuous (`{−1,0,1}`), and finds nothing at n = 5 where forms are known: **no positive control**, so not evidence.
- **Verdict `[Heuristic]`: kill criterion not established; route parked, not closed.**

### 2.6 Nonic-five-cubic (`Nonic-five-cubic.md`, 2026-12-11)

**Theorem [computer-assisted proof].** Let `F` be `P_all` of `Pptc/Defs.lean` or `P = P_all ∩ ℚ̄`. If an irreducible nonic over `F` has **exactly five real roots**, then there is a finite Galois `E/F` inside `ℝ` with

> `Gal(E/F) ≃ PSp₄(3)`, `[E:F] = 25920`.

`E` may be taken as the field of the 27 lines of a smooth cubic surface over `F` with every line real; the action is transitive. A counterexample in this signature forces a totally real degree-27 extension with that normal closure.

**Closure properties.** (i) Every real root of a nonzero polynomial of degree ≤ 8 over `F` lies in `F` (`Pptc/Octic/Main.lean`, `root_Pconstructible_deg8_coeffs`). (ii) Every real root of `T⁹ = B(T)`, `deg B ≤ 4`, lies in `F` (quartic via `Pptc/Octic/Engine.lean`, `quarticGraph_general_PConstructibleCurve`, crossed with `power_law 1 9`). No nonic closure theorem is assumed.

**Trace construction (§1) [Proof].** `K = F[α]`, `T` the trace, `K ⊗_F ℝ ≅ A = ℝ⁵ × ℂ²`, `K` dense in `A`. A nonzero `w ∈ K` with `p₁ = ⋯ = p₄ = 0` contradicts irreducibility: Newton gives characteristic polynomial `T_var⁹ + quartic` for multiplication by `w`, so the real embedding puts `w ∈ F`, and `0 = T(w) = 9w`. Choose `x = 1+u` with `p₁(u) = p₂(u) = p₃(u) = 0`, `T(1/x) = 9`; then `T(x) = T(x²) = T(x³) = 9`. With `W_x = {v : T(v) = T(x²v) = 0}`, `B_x(v,v′) = T(xvv′)`, `r = 1/x − x`: `B_x` has signature `(5,4)`, `W_x` has radical `⟨r⟩`, `W_x/⟨r⟩` signature `(3,3)`. For a maximal totally isotropic `L ⊂ W_x` (vector dimension 4), the cubic surface is

> `S_{x,L} = {[v] ∈ ℙ(L) : T(v³) = 0}`.

For a line `M = ⟨y,z⟩` and `w = su+v`, `T((sx+v)³) = 9s³`, hence `p₃(w) = −3s·p₂(w)`: the plane `ℙ(⟨u,y,z⟩)` cuts a conic `p₂ = 0` in `V₃`. A **good** line has independent `u,y,z`, smooth conic, and a transverse real zero of `p₄`; parametrising the conic over `F` turns `p₄` into a nonzero binary octic with a real zero, and (i) gives the impossible `w`. Everything except the line is constructed over `F` (§2): approximate `u_*` in `V₃` by `F`-points (Bézout degree ≤ 6), correct the scale by a **quintic** `N(t) = Norm(1+tv)` using `T((1+tv)^{-1}) − 9 = −tN′(t)/N(t)`, approximate `L_*` by maximal isotropic `F`-spaces via signed Gram–Schmidt.

**Group uniqueness (§3) [Proof].** `E` generated by normalized Plücker coordinates of all 27 lines is Galois and real, with `G ≤ W(E₆) = U₄(2).2`. No subgroup has index 2 through 8 (closure (i) plus the primitive element theorem), so `G ≤ U₄(2) = PSp₄(3)`; the ATLAS maximal subgroup list leaves only `1` or the whole group. `G = 1` would make the good line defined over `F`, contradicting §1; hence `G = PSp₄(3)`, transitive as a normal index-2 subgroup of a transitive group of odd degree 27. **Practical consequence:** finding *any* `F`-line on *one* surface suffices.

**Interval certificate (§4).** `python notes/algebraic/scripts/nonic_five_cubic.py`, standard library only, integer interval endpoints with outward rounding at `10⁻³⁶`. 22 equations in `(x,y,z,t,d)`; 15 of 37 coordinates frozen, 22 in a closed box of radius `10⁻¹¹` about `c`; with `B` inverse to the midpoint Jacobian,

> `‖Bf(c)‖∞ < 4·10⁻²⁸`, `sup_box ‖I − B Df‖∞ < 8·10⁻⁹`,

so `v ↦ v − Bf(v)` is a contraction of the box. Smoothness: the two normal derivatives along the line are binary quadratics whose resultant lies in `(−0.00831, −0.00830)`, so no singular point even over ℂ. Five real lines: `12 det H(k)` changes sign on `(−405,−403)`, `(−26.5,−26.3)`, `(−12.1,−12)`, `(−0.97,−0.96)`, `(1.44,1.45)`, all simple, no root at infinity, `ac − b² < 0` throughout; the five pairs give the ten lines meeting the original one, and the other sixteen are forced by incidence (two meeting lines have one common neighbour; three skew lines with five common transversals would force eight points in a degree-six intersection of a smooth cubic). Conjugation fixes all 27.

**§5 smaller target.** Impose `T(Y²/x) = T(Y⁴/x) = 0`; then `A_Y = Y²/x` is null and orthogonal to `Y`, and `[Y]` is a **singular** point of (2); conversely singularity forces (4). Lines through it are cut out in `ℙ(L/⟨Y⟩)` by `T(Yv²) = T(v³) = 0`, a specific `(2,2,3,4)` intersection in `ℙ(W_x) = ℙ⁶`. Second certificate: 19 active coordinates of 28, radius `10⁻¹¹`, displacement `< 5·10⁻¹⁴`, Lipschitz `< 5·10⁻⁸`, determinant in `(−0.187, −0.186)`.

**Scope.** One sufficient Galois exclusion in one signature; it does not prove the exclusion, does not settle the algebraic question, does not advance the degree bound over ℚ, and its group differs from the 21 groups of S82.2–4. `F`-density of the good line is the missing arithmetic step.

### 2.7 Lean

**`PLAN-solvable-lean.md` [Lean].** Issue #14: every real algebraic number with solvable Galois closure is `PConstructible`; headline `Group.IsSolvable q.Gal`, engine `z ∈ solvableByRad ℚ ℂ`. Milestones 1–5 implemented, compiling, **no `sorry`**: `Pptc/Solvable/Basic.lean` + `Roots.lean` (`PConstructibleC`, `PComplex`, `exists_P_angle`, `exists_PComplex_nth_root`, `PComplex.mem_of_pow_mem`, `mem_PComplex_of_mem_solvableByRad`), `Galois.lean` (maximal-normal-prime-quotient lemma, `le_solvableByRad_of_solvable_tower`), `AbelRuffini.lean` (`mem_solvableByRad_of_isSolvable_gal`; the prime divisibility step restricts `Gal(E/K₀)` injectively instead of using a degree bound), `Main.lean` (`root_Pconstructible_of_solvable_gal`). `lean_verify` reports only `propext`, `Classical.choice`, `Quot.sound`. Missing from Mathlib: the Abel–Ruffini converse, plus the two P-specific gaps (`PConstructible` lives on `ℝ`; complex `n`-th roots preserve P).

**`PLAN-taylor-lean.md` [Lean / Open].** T0 `Pptc/Taylor/Field.lean` (`PReal`, coordinate wrappers `SolvableReal → P`, `DegreeLE8Real → P`, `DegreeLE2Real → P`, `PTowerReal → P`); T1 `Lift.lean` (`TrinomialLift`, `PReal[X]` gcd, Möbius inverse); T2 `Statement.lean` + `Main.lean` (`realAlgebraic_Pconstructible_of_taylorTrinomial`, `SR` as `TrinomialLift SolvableReal`) — all `[Lean]`, no `sorry`, whole library `lake build` green (3956 jobs); T3 `Engine.lean` (`trinomial_root_Pconstructible`) `[Lean]`, optional, delivered. **T4** `Geometry.lean` (surface `I_{K′}`, `TaylorTrinomial` from `PSCForI`/Taylor), **T5** a concrete unconditional `PConstructible β`, **T6** the low-degree search (`SR_quad`, `SR_8`, `SR_0cycle8`, `SR_cover8`) are `[Open]`. Critical path T0 → T1 → T2 has no geometric input; T4/T6 are the frontier.

---

## 3. Ruled-Out Mechanisms & Scoped Obstructions

| mechanism | verdict | evidence | source |
|---|---|---|---|
| 10 jointly linear dials at n = 9 | impossible | max `F = 9` over the catalogue | `D0.md` §0.2 |
| Row E by box search | no hit | `q₃`, height 2, 195,312 directions; controls hit | `D1E.md` §4 |
| Row E local obstruction | none | soluble at ∞, 2, odd p ≤ 97, p = 271 | `D1E.md` §6 |
| E via P-points | dominated | becomes 3 conditions; M1/G/J have 1 | `D1E.md` §7 |
| D1 over ℚ | dominated | degree 30 vs E's 10, same point type | `D1.md` §1 |
| Row F (egg × sextic) | dominated | degree 26, no shift, same `F` | `D0.md` |
| Row G via tangent line | dead | degree 180; line meets `Z` in 179 points | `D0-G.md` |
| D4 (two P-quartics, rotated) | killed for Lemma A | degree ≥ 36 vs < 9; `Q = R` impossible | `D4.md` |
| D3 layer-2 square condition | genus 1, irremovable | 2 real components, `j ≥ 1728`; only `B₂ ∝ I` | `D3.md` §2 |
| D5 Castelnuovo kill | fails | `K_S = 13H − 3R`, pencil not excluded | `D5.md` §8 |
| Lemma A on `S` | dead | `deg S ≥ 1466` | `D5.md` §1 |
| Bring–Jerrard by height search | hopeless | 32–351-digit `h` at d = 5 | `F1.md` §5.3 |
| Hecke/isogeny families, d ≥ 7 | impossible | non-arithmetic; `Comm(Δ) = Δ` | `F2.md` §4 |
| Extra automorphisms of `Ĉ` | none | `Aut(Ĉ) = S_d` (Singerman) | `F2.md` §2 |
| Low-bidegree correspondences | none | `(1,k)`,`(k,1)`,`(2,2)` proof; `(2,3)`,`(3,2)`,`(3,3)` null | `F2.md` §5 |
| Versal line crossing, `D ≥ 5` | impossible in catalogue | `M − 2 = D`; `M ≈ 6+3j`, `D ≈ (j+2)2^j` | `G2.md` §5 |
| `p₂ = 0` with real `τ`, totally real `f` | impossible | positive definiteness | `G1.md` (R1) |
| Uniform all-`K` construction | impossible | would bound resolvent degree | `G1.md`, `Q3.md` |
| `(T_β; L ⊂ F)` as stated | vacuous | take `L = ℚ(β)` | `P1prime.md` Remark V |
| Solvable base change removing f-ab obstruction | no | Prop. B: `[L:k]·c(x) = 0` required | `P2prime.md` §4 |
| Solvable base change, all levels at once | no | local degrees `~log n`, bounded | `P2prime.md` §5 |
| RMB steering a sparse shape, `N ≥ 5` | no | point on a curve of genus ≥ 4 | `P5prime.md` §3 |
| Circle method on current engines | no | `dim/R ≤ 4/n + 1/e` | `Q2.md`, `Q3.md` §1 |
| Theorem H on `I_{K′}`, `V_τ`, `O_m`, Engine C | no | 9–11 variables vs `10^{5.6}`–`10^{9.5}` | `Q2.md` §1 |
| R1 doubling / group law | no new handle | `π_*` not an isogeny; genus `1+4^{J−1}(J−2)` | `R1.md` C1, C7 |
| `J_min` lowered by a conic partner | not a lowering | Type II: codim `n−5` determinant added | `R2.md` C2 |
| Five-term sine as parameter source | no | Lindemann–Weierstrass | `R2.md` §5 |
| Search over `K ⊗ L` boxes at n = 7 | not evidence | general-type `V_τ`; null expected | `R3.md`, `R3-revisions.md` §2 |

---

## 4. Retractions, Corrections, Supersessions

These override the body text of their notes; later streams must use the corrected forms.

1. **`R1.md` C1–C7 (2026-11-12 review).** `π_*` is not an isogeny — use `φ`, `ker φ ≅ (ℤ/2)^{J−1}`, `dim Jac(H̃) = 1 + 2^{J−1}(J−2)`. "Index = degree" is geometric only. Even-degree 2-descent asks the `[c_j]` to be *equal* mod `±K_L^{×2}`, not to vanish, and `K_L(ω_j) = K_L(i)` voids the case distinction. Rational 2-torsion has rank `J` for even `J`, so `J = 4` gives 4, not 3; only `ker φ` is always `J−1`. Faltings is N/A for the infinite `L`. **The two quintics are the same field** (C6), contradicting R1's final "not independent" bullet. Net: `H̃ = C_B`, no group law.
2. **`R2.md` C1–C4.** "Sharp `n − 7`" → **`n − 6`** (projective cone, dimension `T−1`); at n = 9 that is `J = 3` (genus 5), `J = 2` being generically the zero tower; n = 10 needs `J = 4`; n = 6, 7 shift by one. "Conic class open with a sharper target" → the conic variant **inherits** the old obstruction. `J_min(n) = n−2` is the only theorem-yielding count (first half of the E-R criterion, `c = 2`). Lemmas R2a/R2b rest on G2's catalogue, so `Theorem R2.A` is proved only modulo it.
3. **`R3.md` revision (2026-11-12, `R3-revisions.md`).** Computations unchanged and independently reproduced, but the verdict overreached. Now: field searched stated up front (ℚ; ℚ(√d) at H = 1); every "no point" is "no ℚ-point of height ≤ H"; the H = 1 quadratic search is close to vacuous with no positive control; the n = 7 null is the **expected Bombieri–Lang outcome**; the verdict is `[Heuristic]` and reads **"kill criterion not established; route parked, not closed"**; the n = 6 warm-up's "Mordell–Weil rank 0" guess is deleted and replaced by the fibration field-of-definition analysis; outputs re-encoded UTF-8/LF; commands given as `python3 …` too.
4. **`D5.md` §8 supersedes §2.** `S` meets every pairing component along a curve, so `K_S ≠ 13H`; the canonical class is `K_S = 13H − 3R`, the adjunction/Castelnuovo argument fails, and the necessary condition is `R·D ≥ d(16−d)/3`. The first-pass "everything else killed" is withdrawn; D5 is **open** and nothing in it is a negative about the target.
5. **`D1E.md` §0.6 / §7 corrects `D0.md` §3.4.** "P-points do not help E" is too strong: with `g` fixed rational, `τ ∈ K ⊗ F` and `Y ∈ F[t]` give a valid construction. It becomes an all-P row with `c_τ ≥ 3`, dominated by M1/G/J (1 each); the conclusion survives, the reason changes.
6. **`D0.md` §0.4–0.5 corrects the test field and D1's count.** `q₁`, `q₂` are degenerate for E (`+c` does not move `e₁ … e₇`); D1's plane curve on `q₁` has total degree **20**, not 19, and is irreducible (degree 18 in `a`, 15 in `b`). D1 must redo counts on `q₃`.
7. **`F1.md` corrects the plan.** `W_m = Ĉ^m/(S_d × S_m)`, not "a twist of `Ĉ^m/S_d`"; the twist appears only after `L`/`K` is fixed. "`W_m` general type for the `d` of interest" holds for `d ≥ 7`, not `d = 5, 6`, where `W₂` may be rational (`tri(5)`: `p_g = q = 0`, `K_S² = 2`). C1 has 11 engines, not 11 plus 5 `tri`. PARI is replaced by FLINT/Trager, so fields are recorded by defining polynomial, not `polredabs` form.
8. **`Q2.md` corrects X2.** Replace the "RW"/BHB columns by the best Theorem H column; bounds drop from `10^{10^k}` to `10^k` type, but no engine variety comes into range.
9. **`Q3.md` corrects Theorem R's count.** A cubic Bézier with quadratic `x` (`−x₀ + 3x₁ − 3x₂ + x₃ = 0`) is parametrised by tangent slope, giving two jointly linear base parameters, so Theorem R needs `J ≥ n−2`, not `n−1`.
10. **`Nonic-five-cubic.md` is explicitly scoped.** The `PSp₄(3)` theorem is a sufficient Galois exclusion in one signature; it does not prove the exclusion, does not settle the algebraic question, does not advance the degree bound over ℚ, and its group differs from the 21 groups of S82.2–4. Lean formalisation is **open**.
11. **Housekeeping.** `R3_counts.txt`/`R3_readout.txt` were UTF-16 CRLF (undiffable), now UTF-8 LF. `D1E.md` §8: no more box searches; only structural families can succeed.

---

## 5. Open Questions, Named Next Mechanisms, Lean Queue

### 5.1 Open, priority order

1. **E versality (`D1E.md` §6).** Is `σ(t)E(t²) + r(t)` (8 parameters) versal for totally real fields with groups `A₉`, `S₉`, `PSL(2,8)`, `PΓL(2,8)`? Equivalently, does every such `K` have rational `τ` with `−r(τ)/σ(τ) ∈ τ⁶ + ℚ⟨1, τ², τ⁴⟩`? Known: `ed(S₉) ≥ 4` does not forbid 8 parameters; the abelian fixed-point (Reichstein–Youssin going-down) test passes; no point-producing structure. Needs a Tschirnhaus formula rational in the coefficients, or a field-by-field argument. A scoped kill would be `X_K(ℚ_p) = ∅` (none for `q₃`) or non-versality.
2. **D1 on `q₃` (`D1.md` §3).** Does D1's condition also factor through a few power sums (the analogue of `D1E` §1)? One symbolic run.
3. **H.** `c_lin = 2`, but a 3-dimensional family of rational sextics per generator: measure the fibre 3-fold's degree and structure.
4. **D1-over-F (`D1.md` §2).** A 7-parameter rational family of F-hypersurfaces, one per `g`. Measure the degree for 2–3 special `g` (`T₆`, `x⁶`-like, products of linear factors) by homotopy continuation outside the MCP; only degree < 9 or a reducible locus justifies more.
5. **D3 partner condition (`D3.md` §5).** Find `Q ∈ K_F²`, `T ∈ D_{b(Q)}(F)`, `d₁,d₂ ∈ F` with `P₂(ι_Q(Q)+T, d₁,d₂)` on an `F`-conic; equivalently an `F`-point on the fibre curve. A degree-≤ 8 sequential order for the 4 conic-support conditions, or gonality ≤ 8, would suffice. Not done: the fibre curve's degree/components (homotopy continuation on ~10 equations), and R5 at the partner (needs a second tower).
6. **D5 (`D5.md` §8.4).** Decide whether `S` has a pencil with `D·H = d ≤ 8` and `R·D ≥ d(16−d)/3`. (a) Compute `NS(S)`, or `R²`, `R·H`, components of `R` (Macaulay2/Singular on the zero scheme, or Hodge theory — not installed, too large for the Wolfram MCP). (b) Test the `R_π` and their `W(B₄)`-components as fibre candidates (`R_π² = 0`, degree ≤ 8; number and degrees unknown).
7. **Families in `W₂` (`F2.md` §6).** A ramified isomorphism correspondence `Γ ⊂ ℙ¹ × ℙ¹` of genus ≤ 1, bidegree outside `{1,2,3}²`, with `λ₁*g ≅ λ₂*g` and some `λ_i` ramified outside the orbifold structure. No construction is known for any non-arithmetic triangle group. Lemma 5.1 applies up to bidegree `min(pq,d) − 1` (7 at `pp(8,1)`; 8 at `pp(7,2)`, `pp(5,4)`).
8. **`W₂(tri(5))` (`F1.md` §2.3).** Rational or general type: `p_g = q = 0`, `K_S² = 2 > 0`, and every invariant bicanonical monomial extends at the two `1/5(1,2)` points, so `P₂ = h⁰(W₂, 2K_W)`; that `h⁰` is the next computation. `pp(3,2)` (`K_S² = −1`) and `tri(6)` (`K_S² = −2`, `κ ≥ 0`) also undecided.
9. **Stage C (`PLAN-forward-search.md`).** Vectorised filter over the 11 engines, then C1 at `H = 300`; C4 should enumerate by the tower, not by `h`. Stage B's calibration says a null is weak evidence.
10. **P2′ Layer 1 (`P2prime.md` §6).** Does the class of `Pic¹_X` in `H¹(L,J)` vanish after some totally real solvable base change? Plausible (the genus-1 analogue is Ciperiani–Wiles); the only place base change can act. Layer 2 is where it cannot.
11. **`Nonic-five-cubic.md` §5.** Construct `Y` over `F` with a good residual line: an `F`-point near the certified branch of `T(Y²/x) = T(Y⁴/x) = 0`, plus the `(2,2,3,4)` intersection in `ℙ⁶` and a real feasibility check. Also open: the `F`-line itself (§2, "the only step for which density over `F` has not been established").
12. **`PSp₄(3)` formalisation.** The paper proof is computer-assisted; Lean formalisation of the five-real-root exclusion is untouched.

### 5.2 Named next mechanisms

- **Schur-support heuristic (`D0.md`).** Nine monomials give one condition `s_λ(τ) = 0` with `|λ| = Σe − 36`; a drawable support with smaller `|λ|` would beat E. None found: the other `F = 9` rows (cubic `X`, egg) are not monomial, and every other monomial support has `F ≤ 8`.
- **Low-degree subvarieties of `X_K` (`D1E.md` §3)** beyond `{p₃ = p₅ = 0}` and `{p₅ = p₇ = 0}`.
- **Special rational `g` (`D1.md` §2)** making the F-hypersurface reducible or of low degree.
- **Square lift (`G1.md`).** `g(y) = f(y²+c)` removes (R1)/(R2) at the price of `2n`, keeps the `A_n` filter; the cost is finding `τ`.
- **A new constructor (`Q3.md` §1.2)** with ≥ `c·n` P-parameters per `K`-condition; the only unbounded source (offsets) pays `δ ≥ 2^j` against `M = 3j+4`.
- **`exp` exception (`R2.md` §5).** Two jointly linear parameters for special `K`, hence `J ≥ n−3` — the only known way to lower the strict minimum by one.
- **Tower enumeration (`F1.md` §5.3).** Enumerate Bring–Jerrard by the solvable tower, not by `h`.

### 5.3 Lean queue

| item | file | status |
|---|---|---|
| `root_Pconstructible_of_solvable_gal` (+ complex form) | `Pptc/Solvable/Main.lean` | `[Lean]`; axioms `propext`, `Classical.choice`, `Quot.sound` |
| `mem_PComplex_of_mem_solvableByRad` | `Pptc/Solvable/Roots.lean` | `[Lean]` |
| `le_solvableByRad_of_solvable_tower` | `Pptc/Solvable/Galois.lean` | `[Lean]` |
| `mem_solvableByRad_of_isSolvable_gal` | `Pptc/Solvable/AbelRuffini.lean` | `[Lean]` |
| T0 `PReal` wrappers | `Pptc/Taylor/Field.lean` | `[Lean]` |
| T1 `TrinomialLift` | `Pptc/Taylor/Lift.lean` | `[Lean]` |
| T2 `realAlgebraic_Pconstructible_of_taylorTrinomial` | `Pptc/Taylor/Statement.lean`, `Main.lean` | `[Lean]`, `lake build` green (3956 jobs) |
| T3 trinomial engine | `Pptc/Taylor/Engine.lean` | `[Lean]`, optional |
| T4 geometry of `I_{K′}` | `Pptc/Taylor/Geometry.lean` | `[Open]` |
| T5 concrete unconditional instance | — | `[Open]` |
| T6 low-degree points on `I_{K′}` | — | `[Open]` |

---

## 6. Method Lessons & Key Scripts

### 6.1 Lessons

1. **A negative needs a named field and box.** `R3` searched ℚ (and ℚ(√d) at H = 1), not the infinite `L`; `D0`/`D1E` nulls are height-1/2 on one field; `F1` boxes are in `(g,λ)`; `F2` nulls are over ℚ with `c_{0b}c_{a0}` a unit at one of five primes. Unstated scope makes a result unusable.
2. **Test fields can be degenerate.** `∏(x−aᵢ) + c` defeats every top-coefficient route (`D0` §0.4); `q₁`, `q₂` and N2's `(x−1)…(x−9) − 1` all fall to it, `q₃`/`q_c` do not. Always run the code on a planted control in the same coordinates.
3. **A search cannot replace a structure.** `D1E` §5: `B⁹` points of height ≤ B against `H`-values `B¹⁰`, so expected solutions grow at best like `B⁰` and in practice decay; controls work only because they are built (`S ∪ (−S′) ∪ S′`). `F1`'s calibration makes it quantitative: 32–351-digit `h` at d = 5. `R3-revisions` §2: a null on a general-type surface is expected either way.
4. **Distinguish a condition from its dimension count.** `R2`'s Type I/II split: `n − 7`/`n − 6` is a dimension count, not a linear-algebra theorem, because a nonzero binary quadratic cannot vanish on a 2-dimensional direction space. The arithmetic number is `c_lin`, not `c_τ`.
5. **Check vacuity before proving.** `P1prime` Remark V: allowing `L ⊂ F` makes `(T_K)` equivalent to `β ∈ F`. Naming the base class is part of the mathematics.
6. **Check for the same field twice.** `R1` C6: two quintics differing by `x ↦ 3−x` are the same field; the two "independent" checks were not. A cheap Trager/`polredabs` test prevents this.
7. **Separate the paper claim from the computation.** `Nonic-five-cubic` states exactly what the box certificate proves (existence, ranks, smoothness, five real lines) and what it does not (`F`-density of the line, the exclusion). `D4`/`D0-G` label "irreducible over ℚ" as "from factorisation patterns over 16 primes".
8. **Refinement certifies isolation, not existence.** `D5`: quadratic convergence to `< 10⁻³⁸` at 45 digits rules out positive-dimensional components and singular points, but the count is a lower bound and far from saturating.
9. **Benchmark a tool substitution.** `F1` replaces PARI by FLINT/Trager and records what changes (defining polynomial, not `polredabs` form); `R3-revisions` re-encodes UTF-16 output; `D1E`'s mod-13…73 filter has a measured 0.2% survival. A tool change changes what a result means.
10. **Read the corrections block first.** `R1`/`R2` put review corrections at the top that override the body; `D5` §8 supersedes §2; `D1E` §0.6 corrects `D0`. Skimming reproduces retracted claims.

### 6.2 Scripts and reproduction

| script | purpose | command |
|---|---|---|
| `scripts/nonic_five_cubic.py` | interval certificate, `PSp₄(3)` construction | `python notes/algebraic/scripts/nonic_five_cubic.py` |
| `scripts/D5_s11lines.py` | Newton count of good lines of `X ∩ H` | `py -I scripts/D5_s11lines.py SEED NSTARTS` |
| `scripts/D5_refine.py` | merge + 45-digit refinement | `py -I scripts/D5_refine.py` |
| `scripts/D5_jump3.py`, `D5_probe.py`, `D5_probe_jump.py`, `D5_Jdeg.py` | jump locus, branch probe, special loci, `deg J'_π ≥ 52` | — |
| `scripts/G_deg.py`, `G_ctl.sing`, `G_irr.py` | row G: degree 180, control, irreducibility (Singular 4.3.2) | — |
| `scripts/F1_core.py`, `F1_test_core.py` | `cycle_table`, `filter`, `certify` (FLINT/Arb) | `python3 F1_test_core.py` |
| `scripts/F1_kodaira.py` | Kodaira table of `W₂`, all 11 engines | `python3 F1_kodaira.py` |
| `scripts/F1_bring.py`, `F1_bring_run.py` | Bring–Jerrard calibration, 20 quintics | `python3 F1_bring_run.py construct`, then `pipeline 20` |
| `scripts/F2_genus_bound.py`, `F2_arith.py`, `F2_d5_hecke.py`, `F2_lowbideg.py` | genus bound, arithmeticity, d = 5 commensurator, low bidegrees | — |
| `scripts/R3_search.py`, `R3_experiments.py`, `R3_scan.py`, `R3_readout.py`, `R3_Lsearch.py` | `V_τ` arithmetic, boxes, τ-classes, read-out, quadratic `L` | `python3 notes/algebraic/scripts/R3_experiments.py n7 6` |
| `scripts/P1prime_checks.py`, `P5prime_checks.py` | genus formula, adjunction-vs-Belyi genus | — |

Wolfram-heavy streams reproduce from the blocks quoted in the notes: `D0.md` §5 (`census`, `sl`/`fpoly`), `D1E.md` §9 (`ps`/`sl`/`H` identity), `D3.md` §7 (`IJ`/`fD`), `D4.md` §5 (`nullity[w]`), `D0-G.md` (the `3 × 3` minor system). `D1E` search prep is in `HANDOFF-alg-D1E.md`; `D5` runs at ≈ 11 s per 400 starts and 52 s for the refinement.
