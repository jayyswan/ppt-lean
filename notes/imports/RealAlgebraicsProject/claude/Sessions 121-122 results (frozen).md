# Sessions 121-122 results (frozen)

Frozen Dec 10, 2026, at the end of session 122: the full Sections 0ct and 0cu of `claude/Condensed summary - plan and progress.md` (sessions 121–122, labels S121.1 … S122.6). Read only; the summary is authoritative.

## 0ct. Session 121 (Dec 10): main line P8, Phase C1: the real normal form Z_S at S = 2/3 explicit (interlacing confirmed; its field of definition is not the predicted one, S121.1–S121.2); D_K as an elliptic row (S121.3); uniform containment in D_K (X moving) and fact 5: negative expected dimension for every dial curve (S121.4); audit of S98.2–S98.3: both confirmed with minor gaps (S121.5)

Topic: Phase C1 (uniform containment) of line P8 after Arya's answer (Dec 10, after session 120: rational-function graphs of degree > 1 are not drawable, so the S120.2 route is closed), with the S98.2–S98.3 audit (queue item 14) run in parallel by a fresh background agent. **Mechanism named:** a dial curve Γ of D_K (X moving) or of fact 5 along which the row's members are the S119 family; equivalently (k = 1) a ℂ(λ)-point, and over P a P(λ)-point, of the row's Tschirnhaus variety of the generic member. It would put every member over P into P at once. **Tests that could fail:** (i) the real normal form at S = 2/3 (interlacing, nine real roots on the arc, field F of the inv pair); (ii) the dimension of the space of such dial curves. **Result:** (i) interlacing and the real structure confirmed; the coefficients are not in F in the leading-constant-1 normalisation, although every scale-free invariant is (open discrepancy); (ii) negative expected dimension for every section degree, every dial line and every dial conic, for both rows (W1). M-P0, M-P1 not reached.

**S121.1 (Z_S at S = 2/3, real normal form).** [numerical] (`seeds121.py`, `orb119.py`, `real121.py`, `z121.py`; 300–2400 digits).
- Seeds regenerated from the S118 vectors (14 covers, residual ≤ 10⁻¹³), the fibre completed to 24 covers by the S119 loops, real covers 18 and 23 as in S119 (cover 18: 9 real fibre points at λ = −0.5√m, −2√m). Cover 18 tracked to θ₀ = arccos μ₀ (μ₀ = R(2/3)) and refined.
- **Normal form.** Real structure x ↦ κx̄ (|κ| = 1), y = x/√κ, ℓ = λ/√m, then ℓ′ = ℓ/(2cos(θ₀/2)) and an x-scaling to leading constant 1: **ℓ′ = X·B̃(X)²/Ã(X)²**, outer values the roots of ℓ² − ℓ + 1/(2(1 + μ₀)) (checked at the triple points to 15 digits),
  - roots of Ã: −0.3616685878, −0.1641631685, −0.1518635247, −0.1116846710;
  - roots of B̃: −0.5935894233, −0.1993436345, −0.1587647992, −0.1464767495 (50 digits in `runs121.log`).
- **Interlacing confirmed:** b₁ < a₁ < b₂ < a₂ < b₃ < a₃ < b₄ < a₄ < 0, as S120.2 derived. Members X·B̃² − ℓ′Ã² have 9 real roots at ℓ′ = −0.05, −0.3, −1, −3, −20 and 1 real root at ℓ′ = 0.3, 3. So the S120.5 target (the real form of cover 18) is now computed; S120.5's degenerate candidates are discarded.

**S121.2 (field of definition: discrepancy).** [numerical] (`z121.py`, `zt3.py`, `zt4.py`, `zt6.py`, `q121.gp`).
- **In F = ℚ(√(3·53·1069)) (the predicted field of the inv pair, S119.4; 3·53·1069 is the squarefree part of 3(1 − μ₀²)):** every scale-free invariant tested (c₂/c₁², c₃/c₁³, c₄/c₁⁴ of Ã, B̃₁/Ã₁, B̃₄/Ã₁⁴; traces and norms with 10–40 digits under the inversion model x ↦ k′/x, ℓ′ ↦ p/ℓ′, p = 1/(2(1 + μ₀))), and ℓ′ at the two S119.5 points ([exact] from H). The constant k′ = p·Ã(0)²/B̃(0)² is rational.
- **Not in F:** Ã₁ (the X³-coefficient) in the leading-constant-1 normalisation. No relation over F with coefficients < 10⁵⁸⁰ at 2400 digits; Ã₁^k ∉ F for k ≤ 6; Ã₁ ∉ F(√d) for d ∈ {2, 3, 53, 1069, 1 ± μ₀, 2(1 + μ₀), 1 − μ₀², p}; no minimal polynomial of degree ≤ 4 below 10⁴⁵⁰ (the PSLQ hit at the bound is spurious: no subfield, huge discriminant).
- So the model is F-rational up to one x-scaling t ∉ F; the inversion model behaves like the conjugate up to t ↦ t⁻¹ (products cᵢcᵢ′ rational, traces not). **This contradicts the descent argument of S120.2 ("Field": cover over F, so Ã, B̃ ∈ F[x] for k = 1).** Either that argument has a gap (field of moduli versus field of definition for the cover with the inv points ordered, or the source coordinate), or the normalisation has a numerical slip. **S120.2 "Field" is downgraded to gap (open).**
- Nothing on the open-case table depends on it. The member fields over ℚ (S119.5) are computed scale-free and stand. The S120.2 drawability route is closed (Arya). The per-member work (C2) needs the field of the model, so resolving this is the first item of session 122.

**S121.3 (D_K is an elliptic row).** [exact] (identity) + *unchecked* (short).
- For C monic depressed cubic and A cubic with distinct roots, the D_K member C(t)³ + A(t) is the norm, from the genus-one curve E_A: w³ = −A(t) to ℙ¹_t, of the function w − C(t) ∈ L(3D_∞), where D_∞ is the degree-3 divisor at infinity. Res_w(w³ + A, w − C) = C³ + A.
- Its nine roots are the t-coordinates of the nine zeros of w − C(t) on E_A, which project injectively. **So a field is in the D_K row iff it is the residue field of a degree-9 point of some E_A cut out by a cubic graph w = C(t).**
- Uniform containment of the S119 family (k = 1) is therefore a rational 9-section R ≅ ℙ¹_x of an elliptic surface w³ = −A_λ(t) over ℙ¹_λ, cut out by w = C_λ(t), with R → ℙ¹_λ equal to φ.

**S121.4 (uniform containment in D_K with X moving, and in fact 5: negative expected dimension).** *unchecked* (dimension counts).
- **Section form.** For any dial curve and k = 1, containment ⟺ a rational function T on ℙ¹_x with Tr_φ T ≡ 0, Q₄(T) ≡ 0, Q₅(T) ≡ 0 as functions of λ (Q₄ = 6p₄ − p₂², Q₅ = 18p₅ − 5p₂p₃; the D_K equations of S77.1), modulo T ↦ αT + β with α, β ∈ ℂ(λ). Then Γ is the image of λ ↦ (C_λ, A_λ).
- **Count.** For deg T = d ≤ 8 there are 2d − 1 parameters and d + (4d + 1) + (5d + 1) conditions, so the expected dimension is −8d − 3. For d ≥ 9 the affine freedom grows only by O(d/9). Negative for every d. **Fact 5:** its Tschirnhaus variety is the degree-108 hypersurface Z_K, so there are about 108d conditions; worse.
- **Dial lines and conics, directly.**
  - Along a dial line the members are X_λ³ − Y_λ, with coefficients of degree ≤ 3 in λ. The root curve has bidegree (9, 3), p_a = 16, and the discriminant has degree 48 = 16 + 2δ, so a rational root curve needs δ = 16 tangencies to the discriminant.
  - The 2⁴1 and 3²1³ loci of the 6-dimensional D_K dial space are surfaces (codimension 4 in monic depressed nonics, D_K of codimension 2). Meeting them at four points costs 4 × 3 = 12 conditions.
  - Total: 28 + 1 (cross-ratio = the family's) conditions against 10 parameters for lines; 12 + 40 + 1 against 17 for conics (bidegree (9, 6), p_a = 40). Fact 5 has the same degrees (U³ cubic in the dials) and the same counts.
- **Why (principle).** By Tsen–Lang, a row whose Tschirnhaus variety is a complete intersection in ℙ⁷ with Σ deg ≤ 7 (a Fano row) contains every one-parameter family over ℂ(λ) uniformly. The closing rows are of general type (S76.4: D_K is (4, 5), K = O(1); Z_K has degree 108). Their uniform sections are rational curves on general-type fibrations, with negative expected dimension. Rows with Fano Tschirnhaus varieties are P-dense but do not close fields (S76.4).
- **Result: Phase C1 for D_K (X moving) and fact 5 is W1.** It is not proved impossible: excess solutions are not excluded. The remaining rows with both curves moving (G3_S, row E, Engine O) have general-type targets too (S76.4, S61), so the same count applies; they are recorded as not tested individually.

**S121.5 (scheduled audit of S98.2–S98.3, fresh background agent, 5 minutes).** S98.2 **confirmed with minor gaps**, S98.3 **confirmed with minor gaps**. The agent wrote its checklist before reading §0bw and ran `toy121.py` (sympy, 0.2 s).
- The four queue checks pass.
  - The general pencil has monodromy S_d (simple branching). Toy check: y² = x⁵ − x + 1, u = x + 2y, group S₅ at t = 1999/1000.
  - Hilbert sets are dense at one real place (Geyer).
  - The real point x_t gives v(x_t), a root of an S_d polynomial. It needs less than stated: E(x_t) = E(v(x_t)) by degrees.
  - S91.2 (⇐) uses only fact 2 and density, not fact 1.
- **Gaps (wording):**
  - The pencil must be chosen E-rational while its genericity conditions sit at x₀; intersect the conjugate good sets.
  - "Subdirect product of copies of S_d" should be "of normal subgroups of S_d".
  - "PRC, i.e. (MS-C)" holds through the chain of equivalences (or Prestel: curves suffice); only (MS-C) is used.
- The toy pencil also shows the "unramified at x₀" choice is needed (a tangent pencil loses the real points on one side).
- Consistency: F_{cyc ∪ alt} satisfies (MS-C) but is not real closed, so it must fail fact 2, as S98.2 says.

**S121.6 (state and next).**
- **Done:** Z_S at S = 2/3 numerically with interlacing (S121.1); field discrepancy found (S121.2); D_K as an elliptic row (S121.3); uniform containment W1 for D_K and fact 5 (S121.4); audit of S98.2–S98.3 (S121.5).
- **Phase C1 (uniform) is W1 for the closing rows** by S121.4. The line continues with **C2, per member**: a P-point on the twisted target T_E(K_b) of one ℚ-member b. The family lets b move in a two-parameter set, so b can be chosen where T_E(K_b) has extra structure.
- **Next (session 122):** (1) resolve S121.2: compute the Galois conjugate model by a second, independent route (track the ι- or τ₀-image of cover 18, or recompute with the inv points swapped in rt119 coordinates) and find the F-rational x-normalisation. (2) C2 at the ι-symmetric end S → S* and at members with extra automorphisms: the D_K target D_{K_b} = {Q₄ = Q₅ = 0} ⊂ ℙ(K_b⁰), and through S121.3 degree-9 points on the curves E_A; look for a structured P-point (block or symmetric sub-loci of D_{K_b} fixed by the residual symmetry). Checkpoint at 124. Audit queue item 15 (S100.3) in parallel.

## 0cu. Session 122 (Dec 10): main line P8, Phase C2 begun: S121.2 resolved (a float slip; Z_{2/3} is exactly F-rational, S122.1–S122.2); the line mechanism for D_K: real lines on Q₄ = 0 are imprimitive, so no P-line exists for primitive K (S122.3); lines on Q₅ = 0 and 4-secant lines are the live form (S122.4); audit of S100.3: gap (S122.5)

Topic: line P8 Phase C2 (per member) after C1 met W1 (S121.4), with the scheduled audit of S100.3 (queue item 15) run in parallel by a fresh background agent. **Mechanism named:** a P-rational line ℓ on one of the two equations of the D_K Tschirnhaus variety D_K = {Q₄ = Q₅ = 0} ⊂ ℙ(K⁰) (Q₄ = 6p₄ − p₂², Q₅ = 18p₅ − 5p₂p₃) on which the other equation has a real root. The root is a root of a polynomial of degree ≤ 5 over P, so it is a P-point of D_K and puts K into P (D_K closes). **Tests that could fail:** (i) S121.2, the field of the explicit model; (ii) whether real lines on Q₄ = 0 exist for primitive K; (iii) whether real lines on Q₅ = 0 form a positive-dimensional primitive family. **Result:** (i) resolved, exact; (ii) none, by a short proof (Cauchy–Schwarz forces imprimitivity), confirmed numerically; (iii) yes (dimension 6), so the mechanism survives only as a P-point question on a twisted Fano scheme (core). M-P0, M-P1 not reached.

**S122.1 (S121.2 resolved: a numerical slip, not a gap).** [numerical] (`z122.py`, `exact122.py`).
- `z121.py` computed θ₀ = arccos μ₀ as a Python float (`th=float(mp.acos(mu))`) and then used `2cos(th/2)` for the λ-normalisation ℓ′ = λ/(√m · 2cos(θ₀/2)). So the x-scaling to leading constant 1 was off by about 10⁻¹⁶ relative. Every scale-free invariant was unaffected, which is exactly the S121.2 pattern.
- With 2cos(arccos(μ₀)/2) at full precision (one changed line), all eight coefficients of Ã, B̃ satisfy relations over F = ℚ(√169971), 169971 = 3·53·1069, with 1–43-digit coefficients. They are recognised as r + s√169971 identically at 600 and 1200 digits (`runs122.log` lists them; r, s have 17–84 digits).
- So the S120.2 descent argument stands. Over the H_0-point the cover has field of moduli F; the simple points over ℓ′ = 0, ∞ fix x = 0, ∞; Aut φ = 1; Hilbert 90 for the scaling cocycle gives an F-model with leading constant 1. S120.2 "Field" is restored (*unchecked* in general, [exact] at S = 2/3 by S122.2).

**S122.2 (Z_{2/3} exactly over F).** [exact] (`cert122.gp`, `cert122_2.gp`; PARI).
- (1) disc_X(X·B̃² − ℓÃ²) = c·ℓ⁴(ℓ² − ℓ + p)⁴, p = 1/(2(1 + μ₀)). The discriminant has degree ≤ 16 in ℓ, and agreement at 17 rational ℓ proves the identity. So the branch locus is exactly {0, ∞, outer pair}.
- (2) Over F(L), L² − L + p = 0, the member factors as (quadratic)³·(cubic): type 3²1³ at the outer pair. Types 2⁴1 at ℓ = 0, ∞ hold by the shape.
- (3) Both real embeddings of F give real, negative, interlaced roots b₁ < a₁ < … < b₄ < a₄ < 0. The conjugate model (t ↦ −t) is also of totally real type.
- (4) The S119.5 ℚ-points have τ = ℓ′ + p/ℓ′ = 1 + (4p − 1)/H = −5852849339617173/3770384317927531, and (τ² − 4p)/169971 is a square. So ℓ′ ∈ F with N(ℓ′) = p, and Galois conjugation is the inversion ℓ′ ↦ p/ℓ′, as S121.2's invariants showed. (The denominator 3770384317927531 is the large prime in the nfdisc of the first S119.5 field.)
- **Consequence:** Z_{2/3} is an explicit plane quintic over the real quadratic field F, and the two S119.5 PΓL(2,8) fields are its crossings with two parabolas x = ℓ′y², ℓ′ ∈ F. This is the C2 input for those two members.

**S122.3 (Q₄-line lemma: no P-line on Q₄_K = 0 for primitive totally real K).** *unchecked* (short proof below) + [numerical] check (`lines122.py`, 120 lines).
- **Lemma.** Let W ⊂ ℝ⁹ be a real 2-plane in the trace-zero hyperplane with Q₄ ≡ 0 on W. Take a basis u, v of W, orthonormal for p₂, and put z = u + iv ∈ ℂ⁹. Then |z₁| = … = |z₉| and the characteristic polynomial ∏(x − z_j) is a polynomial in x³. Conversely, every such z gives a real line on Q₄ = 0.
- **Proof.**
  - On W, p₂(cos θ·u + sin θ·v) = 1. Q₄ ≡ 0 means p₄(y(θ)) ≡ 1/6, where y_j(θ) = Re(z_j e^{−iθ}).
  - The constant Fourier term of Σ Re(z_j e^{−iθ})⁴ is (3/8)Σ|z_j|⁴. So Σ|z_j|⁴ = 4/9 while Σ|z_j|² = 2.
  - Cauchy–Schwarz gives Σ|z_j|⁴ ≥ 4/9, with equality iff all |z_j| are equal.
  - The e^{−4iθ} term gives Σz_j⁴ = 0. The e^{−2iθ} term is (2/9)Σz_j², which vanishes by orthonormality. Trace zero gives Σz_j = 0.
  - With z̄_j = r²/z_j, the power sums p₋₁, p₋₂, p₋₄ vanish too. By Newton (e₁ = e₂ = 0 ⇒ p₄ = −4e₄), e₁ = e₂ = e₄ = 0, and applying the same to 1/z, e₈ = e₇ = e₅ = 0.
- **Twisted form.** Let K be a totally real nonic, and suppose a line ℓ ⊂ {Q₄_K = 0} is defined over P (so it is real). Orthonormalise its P-basis (square roots of positive elements of P lie in P). Then z = u + iv ∈ K ⊗ P(i) has χ_z(x) = g(x³), so w = z³ has at most three distinct conjugates.
  - If K ⊗ P(i) is a field without a cubic subfield, w ∈ P(i). Then z ∈ P(i), so u, v are trace-zero scalars, which is impossible.
  - This applies whenever the group of K over P(i) is primitive. In particular it covers all of (P8): the group over P contains PSL(2,8) (S116.2), and an index-≤ 2 subgroup still does.
  - **So D_K has no P-point on a P-line of Q₄_K = 0.** Over ℂ the real lines are exactly the lines of the "triangle planes" {z : χ_z = g(x³)}, which lie inside D_K itself (C = y³ + a/3). Each is defined only over a field that sees a 3-block system.
- **Numerical check.** From 120 random starts, every real line found on Q₄ = 0 has a spread of |z_j| ≤ 2·10⁻⁸ and |e_k| ≤ 3·10⁻⁹ for k = 1, 2, 4, 5, 7, 8 (least-squares accuracy at a degenerate minimum).

**S122.4 (the live form: Q₅-lines and 4-secant lines).** [numerical] (`lines122.py`) + *unchecked* (short).
- **Q₅-lines.** Real lines on Q₅ = 0 (trace-zero, split real form, which is the real form for totally real K) form a family of dimension 6 at all 120 solutions found (tangent rank). They are primitive: the spread of |z_j| is ≥ 0.016 and the imprimitivity defect is ≥ 2.7·10⁻³ (median 0.09).
- On about 92% of them, Q₄|ℓ has 2 or 4 real roots. **So a P-line on Q₅_K = 0 along which Q₄ changes sign gives a P-point of D_K (quartic over P), hence K ⊂ P.**
- **Secant form.** Equivalently, take a P-line ℓ with Q₄|ℓ dividing Q₅|ℓ, i.e. a line on some quintic L·Q₄ + Q₅ = 0 (L linear). These are the 4-secant lines of D_K, an 8-dimensional family. Generally, a P-line meeting D_K in a P-rational 0-cycle of length ≤ 8 with a real point gives a P-point, because P has no proper real extension of degree ≤ 8 (fact 3).
- **Status.** This restates C2 for D_K as a P-point on the twisted Fano scheme F(Q₅_K) (dimension 6; K_F = O(15 − 8) = O(7) if smooth, so general type expected) or on Sec₄(D_K). It is the per-target core in a new form, not a shortcut.
- **Principle recorded for the row census.** A closing row whose Tschirnhaus ideal contains a cubic with real points, plus one further equation of degree ≤ 8, would close every totally real target. Lines through a P-point of a cubic 6-fold are cut out by a (2,3) complete intersection in ℙ⁵, so a P-plane section is a 0-cycle of degree 6. By contrast, a quadric is useless: p₂ is definite for totally real K. D_K has degrees (4, 5) and no cubic. Fact 5 is a hypersurface of degree 108.

**S122.5 (scheduled audit of S100.3, fresh background agent, about 7 minutes): gap; with wording fixes, confirmed with minor gaps.** The agent wrote its checklist first, reran `gen100.gp`, `gen101.gp`, `off101.gp`, `pow101.gp` (all reproduce), and checked S_8 in GAP.
- **Confirmed:**
  - (1a) Composition factors of the closure of a tower lie among those of the step groups. Over the closure of F_j the next layer is a subdirect product of normal subgroups of Gal(g_j/F_j); using g_j rather than E_b is harmless (reducible means special).
  - (1b) The nonabelian composition factors of subgroups of S_8 are A5, L(2,7), A6, A7, A8 only (296 classes). The subgroups of order divisible by 63 are A7, S7, A8, S8. PSL(2,8), PSL(2,11), M_11 are exotic (PSL(3,4) too).
  - (1c) Over F_j the generic group contains the geometric group, normal in the arithmetic one, so it is A_n or S_n when the arithmetic group is S_n, n ≥ 5.
- **Gap 1 (the example in the hypothesis is false as written).** "A real Galois S-extension of a number field inside P" does not force a special step.
  - Counterexample: L = splitting field of T_9 + (3/7)T_1 + 2/11 (group S_9, totally real) is in P through one non-special fact-7 step plus fact-3 steps. L is a real PSL(2,8)-extension of its PSL(2,8)-fixed field.
  - **Fix:** the extension N/K must have K/ℚ Galois (e.g. K = ℚ), so that Gal(Ñ/K) is normal in Gal(Ñ/ℚ). S100.4(a) ("every real Galois PSL(2,8)-extension in P") needs the same restriction.
  - The main line P8 is unaffected: its targets are nonics over ℚ or over the cyclic cubic resolvent, which is Galois over ℚ.
- **Gap 2 (degree generality).** S_n is shown only at sampled degrees (trinomials, fact 7, fact 4 at n = 9, 10; Engine S (5, q); power curves p, q ≤ 13).
  - Trinomials are S_n in every degree (classical), and fact 4 and T1 inherit this.
  - Fact 7 with gcd = 1 needs an all-n argument (suggested: distinct simple critical values for small generic a, then Serre, *Topics in Galois Theory* §4.4).
  - Engine S (p, q) and the crossing rows in general degree are open, as are fact 6, offset towers of depth ≥ 2 (S101.4), and Engine O (not staged).
- **Minor:** step (3)'s "arithmetic group S_n for every unbounded engine" is false for fact 7 with gcd > 1 (the list handles it; (10, 5), a solvable group of order 400, is missing). The lemma should say whether algebraic dial functions take values in F_j or are adjoined as separate steps.

**S122.6 (state and next).**
- **Done:** S121.2 resolved and Z_{2/3} exact over F (S122.1–S122.2). Line mechanism for D_K: the Q₄ side is dead for primitive K (S122.3); the Q₅ and 4-secant side is live over ℝ and is the core over P (S122.4). Audit of S100.3: gap, fixes recorded (S122.5).
- **Next (session 123):** a **line census of the closing rows**. For each closing row with Tschirnhaus ideal of codimension ≤ 3 (D_K, G3_S, row E, Engine O, fact 6, the Bézier × quartic rows), list low-degree elements of the ideal (degree ≤ 3, or degree-4 elements with primitive real lines). Decide whether the P-linear-space mechanism of S122.4 applies: a cubic with real points plus one equation of degree ≤ 8 closes every totally real target.
  - For D_K, compute the degree-≤ 5 part of the ideal of D_K and of the Tschirnhaus varieties of the rows with both curves moving.
  - Then the checkpoint at 124.
  - Audit queue item 16 (S103.1–S103.2) in parallel. Add the S100.3 follow-up (all-degree generic groups) to the queue.
