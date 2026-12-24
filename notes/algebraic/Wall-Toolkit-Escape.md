# Wall-Toolkit-Escape — arc length and the other transcendental primitives transfer torsion, they do not create it (scoped)

2026-12-23 · Claude Code (subagent: toolkit escape) · Front 5 · [proof-review] (Lemma D, Thm B) + [conditional] (Thm A, Rem B4, Thm C)

Track T6: is there a mechanism in `Pptc/Defs.lean` that produces algebraic numbers without passing through the
square-certificate bottleneck (`PLAN-wall.md` §0.3, §4), in particular ℓ-division on an elliptic curve for ℓ ≥ 11?

## Short answer

- **No escape mechanism found.** Every route tried reduces to a radical-type single-point engine (the scope of
  `Wall-Cusp-Engines.md` Theorem T), or needs the answer as input.
- **Theorem A** `[conditional: Huber–Wüstholz Thms 1.1, 1.6]`. One `arc_of_length` / `arc_length` step on a drawable
  algebraic curve with algebraic data and an algebraic output is a disguised algebraic step. The endpoint is either
  on a level set of an exact arc-length function, or in a fibre π⁻¹(π(R)) of a morphism to a quotient of the
  generalised Jacobian. This extends `Triage-arc-length-division.md` §2 from Σ_d to every drawable algebraic curve.
- **Lemma D + Theorem B** `[proof-review]`, elementary, no transcendence input when ds has no residues. Suppose the
  speed cover is an elliptic curve E/F₀, the start point is R ∈ E(F₀), and the length is (k/ℓ)·Per + α₀. Then the walk
  lands on the torsion translate R + t_k exactly when **α₀ = h(t_k)**, for an explicit h ∈ F₀(E). Assume further:
  - the mod-ℓ image of Gal(F̄₀/F₀) contains SL₂(F_ℓ);
  - the exact part f of ds has deg f < (ℓ² − 4)/2.

  Then h(t_k) generates over F₀ a field whose Galois closure has PSL(2,ℓ) as a composition factor (the only exception
  is ds = c·du, pure first kind). So the step **transfers** PSL(2,ℓ)-data from α₀ to t_k and **never creates it**.
  This applies to the repo's test object y² = x³ + x + 1, whose mod-11 image is GL₂(F₁₁) ([exact] Frobenius data).
- **Theorem C** `[conditional: André's generalised period conjecture for 1-motives (GPC1); Schanuel for the G_m part]`,
  proof sketch. Chains on fixed curves over a number field, with lengths combined by arbitrary field operations,
  give no algebraic numbers beyond the algebraic engines plus real radicals. The exception is curves whose ds is of
  *ℓ-descent type*, which needs deg f ≥ ℓ² − 1 (Lemma D).
- **Part (B)** `[proof-review]`. Box extrema and intersections of sine / 2^x curves, their offsets and their affine
  images are algebraic equations in (cos t, sin t), or in 2^x, over the data field (Engine S is one of them). The
  arc length of a sine curve equals that of an ellipse. No engine with a weaker certificate than squares appears.
- **Break point.** Iterated offset∘affine words have unbounded degree and genus, and their arc-length differentials
  could in principle be of ℓ-descent type. Whether some drawable curve has an ℓ-descent arc-length differential
  (ℓ ≥ 11, nonsolvable image) is the exact open point (§6).

---

## 0. Relevance gate (written before computing)

- **Uniform statement (U_esc).** For every finite construction in a stated fragment of `Defs.lean`, every real algebraic
  output lies in the closure of the base field under the algebraic engines and real radicals. Real radicals are free
  in P (`Pptc/Solvable/Main.lean`, `root_Pconstructible_of_solvable_gal` [Lean]). In particular, real ℓ-torsion with
  nonsolvable Galois action, ℓ ≥ 11, is not produced unless the algebraic engines produce it.
- **Wall nodes.**
  - engines front §2 row "Elliptic-logarithm inverse (jacobiAm) … no direct ℓ-division";
  - the genus-one node (T) ⟹ (G1) (`ledger/digests/02_claude_core_status.md`, S86.3, S112);
  - the PLAN-wall §4 decision "all wall effort goes to square certificates". That decision presumes that no
    transcendental primitive escapes the bottleneck.
- **Outcomes.**
  - *Positive* (a construction lands on real ℓ-torsion, ℓ ≥ 11, from data without torsion information): (T) for
    that (E, ℓ), progress on (G1), and the §4 decision must be revisited.
  - *Negative* (scoped no-go): the engines entry is settled in the stated scope, and §4 stands.
- **Named positive mechanism (pre-registered).** *Remainder-cancelling division of periods*: walk (k/ℓ)·Per + α₀
  (Per = a perimeter or another closed-loop length, α₀ ∈ P) on a drawable curve. The candidate couplings are:
  - (M1) division of perimeters;
  - (M2) Fagnano / Landen / Gauss combinations of measured arcs;
  - (M3) chains where later lengths are field-operation combinations of earlier lengths and endpoint coordinates;
  - (M4) "ℓ-descent" curves, whose ds is pulled back along [ℓ].
- **Pre-registered failure.** The mechanism fails if the landing condition always contains the algebraic remainder at
  the torsion point (circularity), unless ds descends along [ℓ], and descent is impossible for the drawable curves in
  scope.
- **Time box.** One hour of computation in total, used only to check proof steps (§7).

## 1. Setup and the structural lemma

**Speed cover.** C is a drawable algebraic curve: ellipse, rectangle, `poly_graph`, `power_law`, `cubic_bezier`, text
glyph outline, and their affine images, crops and offsets. Its arc-length element ds = √(dx² + dy²) is a rational
differential on the double cover Ĉ = normalisation of {(P, w) : P ∈ C̄, w² = (dx² + dy²)/dτ²}, for a local
parameter τ. The arc_length hypotheses (integrable speed) imply that the lifted path σ avoids the poles of ds,
endpoints included: an integrable singularity on the normalisation is a regular point. When the data lie in F₀,
both Ĉ and ds are defined over F₀.

**Decomposition** (genus 1, Weierstrass model over F₀, u = elliptic logarithm, du = ω₁):
ds = df + c·du + c′·℘(u − p)du + Σ_j r_j ω_{3,j}, with f ∈ F₀(E) (the *exact part*), first kind c, second kind c′,
and third kind r_j.

Facts used `[exact]` (`scripts/WALL_escape_checks.py`, output `.out`):
1. For y = c x³: s(X) = (X/3)√(1+9c²X⁴) + (2/3)∫₀^X dx/√(1+9c²x⁴). The speed cover w² = 1+9c²x⁴ is lemniscatic (CM).
   Here c′ = 0, there are no residues, and deg f = 6.
2. For a cubic Bézier with speed² = R(t) quartic: √R dt = d(A√R) + (c₀+c₁t+c₂t²)dt/√R with A = t/3 + r₃/(12r₄)
   always. So f = A√R is never constant (deg f = 6). The remainder is pure first kind iff R = α(t+3b)⁴ + β (the
   Hermite criterion quoted in the task; lemniscatic).
3. Offsets: with the left normal, γ_d′ = (1 − dκ)γ′, so ds_offset = ds ∓ d·dθ. An offset has the same speed cover and
   the same exact part, plus a log term dθ = Im d log(x′ + iy′).
4. Ellipse, z = e^{iφ}: ds = √Q(z) dz/(2iz²) with Q even of degree 4. There are four double poles and no residues,
   so deg f ≤ 4 and c′ ≠ 0.

**Lemma 1.1 (triangularity)** `[proof-review]`; cf. `notes/offset-inversion/R4-combinations.md`, `R6-chains.md`,
`notes/archive/NOTES-jacobi-X2.md`. Each constructor introduces a new number in one of three ways:
- as a coordinate of a point solving the defining equations of curves already drawn. These equations are algebraic
  or elementary in the point's coordinates. Arcs and crops only select among solutions;
- as a definite integral between known points (`arc_length`);
- as the endpoint Q of `arc_of_length`, solving Λ_C(Q) = λ, where Λ_C is the arc-length function of one fixed curve
  and λ is already known.

No step solves an equation in which the unknown is a parameter of an integrand (a modulus). *Proof:* by inspection
of the constructors in `Pptc/Defs.lean`. Curves are built only by unary operations, and the point set of an arc,
crop or offset lies in a curve whose equation is known in advance. ∎ So the Hermite–Kronecker route (inverting
k ↦ K′/K) is not a single step. Chains are the subject of Theorem C.

## 2. Theorem A (one step with algebraic data) `[conditional]`

*Inputs:* Huber–Wüstholz [HW] Thm 1.1 (= Thm 13.9): a 1-period ∫_σ ω is algebraic iff ω = df + ω′ with f ∈ Q̄(X) and
∫_σ ω′ = 0. HW Thm 1.6 (= Thm 9.7), the subgroup theorem for 1-motives: if ⟨σ, ω′⟩ = 0, then σ lies in a sub-1-motive
M₁ and [ω′] comes from M/M₁. These are published theorems without a Lean proof, so they are tagged [conditional]
following the project convention of 2026-12-22.

**Theorem A.** Let C, Ĉ and ds be defined over Q̄. Let X = Ĉ minus the poles of ds, R̂ ∈ X(Q̄) the lifted start point,
λ ∈ Q̄, and Q the endpoint of `arc_of_length`. Suppose some coordinate of Q is algebraic. Then Q̂ ∈ X(Q̄), and one of
the following holds:
- (a) **rectifiable:** ds = dF is exact with F ∈ Q̄(X), and F(Q̂) = F(R̂) + λ;
- (b) **special position:** there is a nonconstant morphism π: X → H to a quotient H ≠ 0 of the generalised Jacobian
  with π(Q̂) = π(R̂), ds = df + π*ω_H, and λ = f(Q̂) − f(R̂).

Either way Q̂ is a real point of a finite algebraic set cut out over Q(data, λ) by polynomial equations in (τ, w). That
is a radical-type single-point engine. The same holds for `arc_length` between algebraic points with an algebraic
value.

*Proof.*
1. If x(Q) is algebraic, so is y(Q), because C̄ is not a vertical line; w is algebraic over both.
2. λ = ∫_σ ds is a 1-period with algebraic value. HW 1.1 gives ds = df + ω′ with ∫_σ ω′ = 0, so λ = f(Q̂) − f(R̂).
3. Apply HW 1.6 to the 1-motive M = [Z → G] of (X, {R̂, Q̂}); G is the generalised Jacobian and 1 ↦ [Q̂ − R̂]. Let M₁
   be the smallest sub-motive through σ.
   - If M₁ = M, then [ω′] = 0 in relative de Rham cohomology. So ω′ = dk with k(Q̂) = k(R̂), and F := f + k gives (a).
   - Otherwise M₁ = [Z → G₁] with G₁ ⊊ G (σ has boundary Q̂ − R̂ ≠ 0, so its lattice part is nonzero). Then [ω′] comes
     from H = G/G₁, and the image of σ in H has zero logarithm, so π(Q̂) = π(R̂). Fibres of π are finite because AJ(X)
     generates G. This gives (b). ∎

*Scope.* One step, algebraic data. Q̂ algebraic forces (a) or (b), and for λ outside a countable set the endpoint is
transcendental unless (a) holds. Rectifiable drawable curves give only solvable engines: Pythagorean-hodograph cubic
Béziers give cubic equations, and the semicubical parabola (`power_law`, exponent 3/2) gives (1 + 9x/4)^{3/2} = c.

## 3. Torsion landing: Lemma D and Theorem B

Notation:
- t̃ is a lift of t ∈ E[ℓ] (fixed by the path); η is the quasi-period map, extended Q-linearly;
- g(w,t) := ζ(w+t̃) − ζ(w) − η(t̃) is elliptic in w;
- e(t) := ζ(t̃) − η(t̃);
- L_ℓ := ψ_ℓ′/ψ_ℓ = ℓζ(ℓu) − ℓ²ζ(u), with ′ = d/du.

Identities `[proof-review]`, each checked numerically to 10⁻¹¹⁴ on the test curve for ℓ = 5, 11
(`scripts/WALL_escape_torsion.gp`):
- (I1) e(t) = −L_{ℓ−1}(t)/(ℓ(ℓ−1)). This is an explicit element of F₀(t), checked against PARI `elldivpol`, so e is
  Galois-equivariant.
- (I2) g(w,t) = e(t) + ½(℘′(w) − ℘′(t))/(℘(w) − ℘(t)).
- (I3) L_ℓ(w+t) − L_ℓ(w) = −ℓ² g(w,t).

**Lemma D (ℓ-descent)** `[proof-review]`, unconditional. Let f be elliptic, c′ ∈ C and p ∈ E, and suppose
f(P+t) − f(P) = c′·g(P−p, t) for all P and all t ∈ E[ℓ]. Then:
- if c′ ≠ 0, deg f ≥ ℓ² − 1;
- if c′ = 0, f = f̃∘[ℓ], so f is constant or deg f ≥ ℓ².

Conversely, f₀ = −(c′/ℓ²)L_ℓ(· − p) satisfies the identity (checked in the script). The identity means that
ds − c·du descends along [ℓ] modulo constants.

*Proof.*
1. Sum the identity over t ∈ E[ℓ]. Since Σ_t ζ(w+t̃) = ℓζ(ℓw) + const, this gives
   f = ℓ⁻²Σ_t f(·+t) − (c′/ℓ²)L_ℓ(·−p) + const.
2. The first term is E[ℓ]-invariant, so it has the same principal part at all ℓ² points of p + E[ℓ]. The term L_ℓ(·−p)
   has residue 1 at p + t (t ≠ 0) and 1 − ℓ² at p.
3. Suppose f has no pole at the ℓ² − 1 points p + t, t ≠ 0. Then the invariant term has residue c′/ℓ² there, and
   hence f has residue c′ ≠ 0 at p. The invariant term is F∘[ℓ], where F has residue c′/ℓ at ℓp. F has further poles,
   because its residues sum to 0, and each of them gives ℓ² poles of f. So deg f ≥ ℓ² + 1.
4. Otherwise f has poles at the ℓ² − 1 points p + t.
5. If c′ = 0, f is invariant. ∎

**Theorem B (torsion landing)** `[proof-review]`. Let F₀ ⊂ R be a field, and let C have genus-1 speed cover E/F₀ with
ds = df + c·du + c′℘(u−p)du, with f, c, c′, p over F₀ and **no residues**. Let R̂ ∈ E(F₀), let γ be the real loop through
R̂ with Per = ∫_γ ds, and let t_k be the real ℓ-torsion point with u(t_k) = k·per_γ/ℓ, 0 < k < ℓ. Put
h(t) := f(R̂+t) − f(R̂) − c′·g(R̂−p, t).
- (B1) The arc of length (k/ℓ)·Per + α₀ from R̂ ends at R̂ + t_k **iff α₀ = h(t_k)**.
- (B2) Suppose α₀ lies in an extension of F₀ whose Galois closure has no composition factor PSL(2,ℓ), ℓ ≥ 5, and the
  image of Gal(F̄₀/F₀) on E[ℓ] contains SL₂(F_ℓ). If the condition in (B1) holds, then h is constant on E[ℓ] − 0.
- (B3) If deg f < (ℓ² − 4)/2, then h is not constant on E[ℓ] − 0, unless c′ = 0 and f is constant (ds = c·du).

*Proof.*
- (B1) Along the 1/ℓ-arc, ∫_σ ds = f(R̂+t_k) − f(R̂) + c·k per/ℓ − c′[ζ(w+t̃_k) − ζ(w)], with w = R̂ − p. Also
  Per = c·per − c′η(per), because f is single-valued. Subtracting (k/ℓ)Per gives h(t_k). The arc length is strictly
  increasing along the arc, which gives the converse.
- (B2) h ∈ F₀(t) is Galois-equivariant by (I1) and (I2). Let N be the absolute Galois group of the Galois closure F̃₁
  of F₀(α₀). The image of N is normal in the image of Gal(F̄₀/F₀), with a quotient that has no PSL(2,ℓ) factor.
  Normal subgroups of SL₂(F_ℓ) are 1, ±1 and SL₂, so the image of N contains SL₂(F_ℓ), which is transitive on E[ℓ] − 0.
  N fixes α₀ = h(t_k).
- (B3) Write w = R̂ − p. On the coset, ζ(w+t̃) − η(t̃) = −ℓ⁻²L_ℓ(w+t̃) + const. So h(t) = Ψ(R̂+t) + const with
  Ψ := f + (c′/ℓ²)L_ℓ(· − p) elliptic. If Ψ is constant on R̂ + (E[ℓ] − 0), then for each t ≠ 0 the function
  Ψ_t := Ψ(·+t) − Ψ = f(·+t) − f − c′g(· − p, t) (by I3) has at least ℓ² − 2 zeros (at R̂ + t′, t′ ∉ {0, −t}) and degree
  at most 2 deg f + 2. When deg f < (ℓ² − 4)/2, this forces Ψ_t ≡ 0 for all t, which is the hypothesis of Lemma D.
  Lemma D then contradicts deg f < (ℓ² − 4)/2 unless c′ = 0 and f is constant. ∎

So, under the hypotheses of (B2) and (B3), landing on a real ℓ-torsion translate requires α₀ = h(t_k): a number whose
Galois closure over F₀ contains PSL(2,ℓ), of the same kind as the target of (T). The step converts such data into
t_k; it does not produce them. This is the Triage §2 circularity, made into a theorem with an explicit degree bound.
For Σ_d (deg B = 10, c′ = 0) the bound gives deg f ≥ ℓ² − 1 > 10 for ℓ ≥ 5.

**Corollary B5 (test object)** `[exact]` + `[proof-review]`. E: y² = x³ + x + 1 (j = 6912/31) has no rational
isogeny (`ellisomat`). Frobenius at p = 7 has a_p ≢ 0 and a_p² − 4p a nonzero square mod 11, which excludes the
normaliser of a non-split Cartan. Frobenius at p = 13 has a non-square discriminant, which excludes the normaliser of
a split Cartan. Frobenius at p = 5 has projective order ≥ 6, which excludes A₄, S₄ and A₅. By the classification of
subgroups of GL₂(F_ℓ) (Serre 1972 §2; external, tagged as used), the image contains SL₂(F₁₁), so it is GL₂(F₁₁).

Every drawable curve with this speed cover (up to twist) and deg f ≤ 58 is subject to Theorem B over any F₀ that has
no PSL(2,11) factor (e.g. F₀ ⊂ a degree ≤ 8 or solvable tower over Q). An example is the ellipse whose modulus is a
real root of j(m) = 6912/31 (a degree-6 equation, root in P): deg f = 4, residue-free.

**Remark B4 (residues, other periods)** `[conditional: Baker's theorem; HW Thm 1.3]`.
- With residues r_j (Béziers in general; offsets, through dθ), the landing condition acquires Σ_j (r_j/ℓ)(log β_j(t)
  + 2πik_j) with β_j(t) algebraic. Baker's theorem separates the algebraic part, so α₀ = h(t_k) is still necessary,
  and (B2), (B3) apply unchanged. For offsets with algebraic distance, Hermite–Lindemann suffices.
- If λ − α₀ is any Q̄-combination of 1-periods of the same curve, HW Thm 1.3 (all Q̄-linear relations come from
  bilinearity and functoriality) forces λ = (k/ℓ)Per + α₀. This covers (M1) and (M2) Fagnano-type combinations.
- Landen and Gauss relate isogenous curves through 2-isogenies (dyadic), in line with `Pptc/JacobiHalving.lean`. An
  ℓ-isogeny defined over F₀ has an abelian kernel field.

## 4. Theorem C (chains) `[conditional: GPC1]` — proof sketch

**Fragment 𝔄_fix(K₀).**
- K₀ is a real number field.
- Curves: a finite set of drawable curves defined over K₀, up to translations, integer-degree rotations and
  similarities. Speed covers are non-CM elliptic curves, or circles. Offsets may use any distance.
- Operations: field operations, the algebraic engines, and `arc_length` / `arc_of_length` on these curves, with start
  points and lengths in the current field.

**GPC1** (André, *Une introduction aux motifs* §23; equivalent for these motives to Bertolin's elliptico-toric
conjecture; Schanuel for the G_m part): for a 1-motive M over a finitely generated k ⊂ C,
trdeg_Q k(per M) ≥ dim G_mot(M).

**Claim.** Assume GPC1, and assume no curve used is of ℓ-descent type for a prime ℓ ≥ 5 (Lemma D). This holds
whenever deg f < 24 and the curve is not pure first kind, so it covers ellipses (deg f ≤ 4) and cubic Béziers
(deg f = 6); for ℓ ≥ 11 alone it suffices that deg f < 120. Descent at ℓ ∈ {2, 3} is allowed: Landen-type 2-isogeny
relations of ellipses are of this kind, and 2- and 3-division fields are solvable. Then every real algebraic number in
𝔄_fix(K₀) lies in the closure of K₀ under the algebraic engines and real radicals.

*Sketch.*
1. **Count.** Each `arc_of_length` step adds one point Q_n (one degree of freedom), its logarithm (2 components), and
   one relation λ_n = r_n(previous). The upper bound for trdeg Q̄(points, logs, ω, η) is 4 + 2N, and GPC1 gives the
   same number as a lower bound. So all algebraic relations are forced by the motivic ones, i.e. by Z-linear relations
   among the Q_n modulo K₀-points and torsion.
2. **Matching.** In a forced relation ℓQ_n = Σ m_j Q_j + P′, the relation λ_n = r_n has to hold identically. The only
   available linear forms in the logarithms are the earlier λ_j. So f(Q_n) − (c′/ℓ)·(ζ-addition term) must be a
   function of earlier points, i.e. invariant under Q_n ↦ Q_n + E[ℓ]. That is Lemma D's identity, which is excluded.
   Integral relations are rational functions (the group law). Circles are pure (ds = dθ) and give angle division,
   i.e. radicals.
3. **Specialisation.** The remaining points are algebraically independent, and algebraic outputs are constant Nash
   germs of them. Specialising to nearby rational values gives constructions over K₀ (the converse of
   `Wall-Arith.md` Thm 1). ∎

**Gaps in the sketch.** Genus ≥ 2 speed covers (glyphs, power laws), CM curves, curves with transcendental moduli
(non-similarity affine factors), and sine / 2^x implicit steps (under Schanuel these would only add generic
parameters).

## 5. Part (B): other non-radical engines `[proof-review]`

- **Sine family.** sine curves under the affine maps and offsets of `Defs.lean`: the slope, the normal and every
  derivative of a linear functional depend on t only through (cos t, sin t). Box extrema and intersections with
  algebraic curves are therefore algebraic equations in (cos t, sin t) over the data field: radical-type single-point
  engines.
  - The output is either algebraic in (cos t, sin t), or linear in t plus such a term; cos and arccos are P-operations
    (`Pptc/Basic.lean`).
  - Engine S (A cos pθ + … + E = 0, read through tan(θ/2)) is of this type. It is studied as an algebraic engine in
    `Wall-Engine-S-Conductor.md`.
- **2^x.** The same holds with z = 2^x, over a field containing ln 2.
- **Arc length on these curves.** The arc of y = a sin(bx) from 0 to x equals the arc of the ellipse with semi-axes 1/b
  and √(a² + b⁻²) from φ = 0 to φ = bx (classical). The 2^x graph has genus-0 speed cover (algebraic plus logs).
  Neither adds anything beyond ellipses and G_m.
- **Incommensurable intersections** (sin x = ax + b, sine against 2^x). These produce exponentially transcendental
  numbers which, under Schanuel, only enter later algebraic engines as generic parameters.

No engine with a certificate requirement weaker than squares was found in scope.

## 6. Exact break point

**(BP) ℓ-descent problem.** Is there a drawable curve whose speed cover has an elliptic quotient E with mod-ℓ image
⊇ SL₂(F_ℓ), ℓ ≥ 11, such that the E-part of its arc-length differential satisfies the identity of Lemma D? Such a
curve needs deg f ≥ ℓ² − 1, about 120 poles.

- Base curves, their affine images and one offset have bounded deg f (≤ 4 for ellipses, ≤ 6 for cubic Béziers and
  cubic graphs) and are excluded by Theorem B.
- Iterated offset∘affine words have unbounded degree and genus and are not excluded.
- A *yes* gives (T) at (E, ℓ) through (M1).
- A *no*, together with a genus-g version of Theorem B, settles the single-step period-length route unconditionally,
  and under GPC1 also the chains.

This is a uniform statement about a class of constructions. It is not a per-instance shave (AGENTS §5.8).

Also open:
- chains with transcendental moduli, where the Hermite route needs GPC over the moduli field;
- genus ≥ 2 versions of Theorem B and of Lemma D.

## 7. Checks

- `notes/algebraic/scripts/WALL_escape_checks.py` → `.out`, [exact]: facts 1–3 of §1, ALL CHECKS PASSED. The first
  run reported a failure in check (4), caused by a sign error in the script. The script used the factor 1 + dκ with the
  left normal; the correct factor is 1 − dκ. The claim ds_off = ds ∓ d·dθ stands.
- `notes/algebraic/scripts/WALL_escape_torsion.gp` → `.out`:
  - (I1)–(I3) and the Lemma D construction on y² = x³ + x + 1, ℓ = 5, 11: residuals ≤ 10⁻¹¹⁴ [numerical].
  - (I1) matches the explicit `elldivpol` expression. For even n, PARI returns f_n = ψ_n·ψ₂ in this model.
  - mod-11 image data: no isogeny, p = 7, 13, 5 [exact].

## 8. What this changes; errors and gaps found

- **Engines front §2, row jacobiAm.** Theorem A and Theorem B settle the row in scope. A single arc step with algebraic
  or period-length data never creates PSL(2,ℓ)-torsion on drawable curves with deg f < (ℓ² − 4)/2. Chains need GPC1.
  "No direct ℓ-division" should read: *transfer only; creation would need an ℓ-descent curve (§6)*.
- **(T) ⟹ (G1).** Unchanged. The only remaining arc-length route to (T) is (BP).
- **PLAN-wall §4.** Supported. No engine escapes square certificates in scope.
- **Gaps in existing notes.**
  - `Pptc/JacobiHalving.lean` states in its docstring that β and the remainder R are "never both zero". That is an
    unproved assertion. Fact 2 proves it for cubic Béziers (A = t/3 + …), and §1 proves it for ellipses (c′ ≠ 0). It
    is open for iterated words.
  - `Triage-arc-length-division.md` §1: the offset-word case split ("not written out") is still not written. Theorem B
    makes it unnecessary for bounded deg f, but not for iterated words.
  - The engines front wording "inverse … open (dyadic multiples only)" refers to the transcendental route. Division by
    3, 5 and 7 is algebraic (solvable or degree ≤ 8; `notes/algebraic/H4.md`, partly heuristic there).

## References

- A. Huber, G. Wüstholz, *Transcendence and Linear Relations of 1-Periods*, Cambridge Tracts in Math. 227 (2022);
  arXiv:1805.10104. Thms 1.1 (13.9), 1.3 (9.10), 1.6 (9.7).
- G. Wüstholz, Algebraische Punkte auf analytischen Untergruppen algebraischer Gruppen, Ann. of Math. 129 (1989).
- A. Baker, Linear forms in the logarithms of algebraic numbers I, Mathematika 13 (1966).
- J.-P. Serre, Propriétés galoisiennes des points d'ordre fini des courbes elliptiques, Invent. Math. 15 (1972), §2.
- Y. André, *Une introduction aux motifs*, Panoramas et Synthèses 17 (2004), §23. C. Bertolin, Périodes de 1-motifs et
  transcendance, J. Number Theory 97 (2002).
- Repo: `Pptc/Defs.lean`, `Pptc/JacobiHalving.lean`, `Pptc/Solvable/Main.lean`,
  `notes/algebraic/Triage-arc-length-division.md`, `notes/warp/FIRST-KIND-IDEAS.md`, `notes/algebraic/H4.md`,
  `notes/algebraic/Wall-Cusp-Engines.md`, `notes/algebraic/Wall-Arith.md`, `notes/offset-inversion/R4-combinations.md`,
  `notes/archive/NOTES-jacobi-X2.md`, `ledger/FRONTS/engines-and-ppt-primitives.md`.
