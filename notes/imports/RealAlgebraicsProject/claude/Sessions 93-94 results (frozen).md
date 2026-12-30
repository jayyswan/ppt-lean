# Sessions 93–94 results (frozen)

Frozen Dec 5, 2026, at the end of session 94: the full Sections 0br and 0bs of `claude/Condensed summary - plan and progress.md` (labels S93.1 … S94.5: Route 1 of the research plan, (1a″), (1a), (1a′) and the first (1b) census). Read only; the condensed summary (one line per session in its Section 0, rows in Section 3), `claude/Claims ledger.md` and `claude/Start here.md` are the living record. Status tags as in the summary.

## 0br. Session 93 (Dec 5): Route 1 (1a″) and (1a) — decic targets at r = 2; lines in V_4 are Laurent lines

Topic: research plan Route 1. (1a″) ranks the decic targets at r = 2; (1a) tests the plan's highlighted mechanism for A_10 r = 2: a P-line in V_4 = {p1 = … = p4 = 0} (degree 10), cut by the quintic p5, gives a P-point of V_5, the Tschirnhaus variety of the T1 engine x^10 = quartic. **Mechanism named:** P-line in V_4 → quintic step → V_5 → T1. **Test that could fail:** do P-lines in V_4 exist for a general decic K at r = 2 (the plan expected the isotropy lemma to allow them at s = 4)? **Result: no.** Adding p3 couples Π with Π², and Π + Π² must be isotropic inside the 9-dimensional space 1^⊥, whose Witt index is 4 already over ℂ. So every line in V_4 is a degenerate *Laurent line*. A decic field has a P-line in V_4 only if r = 2 and K lies in an explicit 2-dial family, and that family is a subfamily of T1's own fields (S93.2). The ranking is in S93.3. The (1a) stop rule is met: no decic r = 2 shape has a cut of degree ≤ 9. Nothing closed; the open-case table is unchanged.

Notation: P_j(σ) = Tr σ^j for j ∈ ℤ (Laurent power sums); Π^i = span of i-fold products of elements of Π; K_0 = 1^⊥ (trace zero).

**S93.1 (coupled isotropy lemma).** *unchecked* (short, complete) + [numerical] (S93.2(h)).
- **Statement.** Let K be an étale algebra of degree n over a field F of characteristic 0, and Π ⊂ K an F-subspace with p_j|Π ≡ 0 for 1 ≤ j ≤ 2m. Then W_m = Π + Π² + … + Π^m is totally isotropic for Tr(xy) and orthogonal to 1. So dim W_m ≤ the Witt index of K_0: ⌊(n − 1)/2⌋ over ℂ, and s over P (or ℝ) when r ≥ 1.
- *Proof.* Polarising p_j|Π ≡ 0 gives Tr(x_1⋯x_j) = 0 for x_i ∈ Π and j ≤ 2m. For u ∈ Π^a, v ∈ Π^b with a + b ≤ 2m, Tr(uv) is a sum of such traces, and Tr(1·u) = Tr u with a ≤ m. ∎
- **Relation to S45.1.** S45.1 used one power sum (W = Π^m). With all p_j, j ≤ 2m, the cross terms add up: for lines a generic W_m has dimension 2 + 3 + … + (m + 1) = m(m + 3)/2.
- **Minimal signature.** At r ≤ 2 (r = 1 for odd n, r = 2 for even n) one has s = ⌊(n − 1)/2⌋, the complex Witt index of K_0. So at minimal signature every bound of this type is a complex bound (a W1-type statement), not a real one. This agrees with the plan's §2 (real isotropy obstructions vanish at r ≤ 2) and sharpens it: what remains there is purely complex.

**S93.2 (lines in V_4 in degree 10 are Laurent lines; the V_4 → V_5 line chain reaches only T1 fields).** *unchecked* (short, complete) + [exact] (`lau93.gp`, `span93.gp`, `unit93.gp`, `scan93.gp`) + [numerical] (`fano93*.py`).
- **(a) Degeneracy.** Let K be a decic field over P (K ⊂ ℝ) and Π = ⟨a, b⟩ a P-line in V_4(K).
  - dim Π² = 3: a relation αa² + βab + γb² = 0 factors over P(i), and K(i) is a field (i ∉ K), so a and b would be dependent.
  - By S93.1 (m = 2), W = Π + Π² is isotropic in K_0, so dim W ≤ 4: over ℂ (Witt index 4) and over P (s ≤ 4).
  - Hence Π ∩ Π² ≠ 0. It is exactly 1-dimensional (by (b)), so dim W = 4, which needs s ≥ 4: **r = 2**. For r ≥ 4 there is no P-line in V_4 at all.
- **(b) Normal form.** With t = a/b (a generator, since K is primitive: r = 2 decics are primitive, S91.3), Π ∩ Π² ≠ 0 means b = L(t)/Q(t) with L a binary linear form and Q a binary quadratic form, coprime (if L | Q, then Π ∋ 1, against Π ⊥ 1). So Π = {(c_1 t + c_2)L(t)/Q(t)}, and Π ∩ Π² = ⟨L²/Q⟩.
- **(c) Moment form.** The functions x^k (x ∈ Π, 1 ≤ k ≤ 4) span the 8-dimensional space {f ∈ L(4D) : f(t_0) = 0}, where D is the zero divisor of Q and t_0 the zero of L ([exact]: rank 8 in the Möbius normal form, `span93.gp`; rank 2m for every m ≤ 8). So **p1, …, p4 ≡ 0 on Π ⟺ Tr f(t) = 10·f(t_0) for all f ∈ L(4D)**: the ten conjugates of t have the moments of the point mass 10·δ_{t_0} on L(4D).
- **(d) Three types, by Q over P.**
  - *Split* (distinct real roots of Q): a Möbius map over P sends them to 0, ∞ and t_0 to 1. Then σ ∈ K has P_j(σ) = 10 for 0 < |j| ≤ 4, i.e. its characteristic polynomial is
    **G(x; e5, e10) = A(x) − e5·x⁵ + e10·A*(x),** with A(x) = Σ_{k≤4} (−1)^k C(10,k) x^{10−k} and A* = x^{10}A(1/x) (2 dials).
  - *Unitary* (conjugate roots): the same over P(i), with σ̄ = 1/σ. The characteristic polynomial is self-inversive: e10 = ω², e5 = ωρ, |ω| = 1, ρ ∈ P (2 real dials). Real roots of K correspond to roots with |σ| = 1.
  - *Double root*: with τ = 1/(t − r), Tr (τ − τ_0)^j = 0 for j ≤ 8, so τ − τ_0 has characteristic polynomial x^{10} + c_1x + c_0 (fact 2).
- **(e) Converse and the last step** [exact, `lau93.gp`]. If P_j(σ) = 10 for 0 < |j| ≤ 4, then y_κ = (σ − 1)(σ − κ)/σ has Tr y_κ^j ≡ 0 for j ≤ 4 (all κ), and
  **Tr y_κ⁵ = (P_5 − 10) + κ⁵(P_{−5} − 10),** with P_5 = 5e5 − 1250 and P_{−5} = 5e5/e10 − 1250.
  - So the "quintic step" is a pure fifth root (split type), or a unimodular fifth root, |κ⁵| = 1 (unitary type, [exact] `unit93.gp`).
  - y_κ then has characteristic polynomial x^{10} − (quartic) (checked as a charpoly identity at e5 = 300, e10 = 3, with the T⁵ coefficient ∝ 19κ⁵ − 6), so K = P(y_κ) is a T1 field.
- **(f) Consequence.** A decic field over P has a P-line in V_4 only if r = 2 and K is generated by a Möbius image of a root of a split or unitary Laurent decic, or by a trinomial root. These fields are already closed: T1 (or fact 2) directly, the Laurent family being a 2-dial subfamily of T1's 4 dials. **So the line step V_4 → V_5 proposed in (1a) reaches no field that T1 does not reach, and only a 2-dial part of those.** With S51.2 (no lines or conics through general points of V_4; conics give p5 of degree 10), no chain of the S48 type reaches V_5 for any decic.
- **(g) Real roots** [exact, Sturm]. Split type on the grid e5 ∈ [−600, 600], e10 ∈ [−15, 15]: real-root counts 0 (6636 members) and 2 (7884) only; a finer grid gives at most 2. This matches (a): Laurent decics have r ≤ 2. Samples with r = 2 have group S_10 over ℚ, e.g. G(x; −600, −15). Unitary sample (ω = (3 + 4i)/5, ρ = 37/2): a real S_10 decic over ℚ with 2 real roots; the real line α(σ − 1) + ᾱ(1/σ − 1) has charpoly coefficients 0 at X⁹, …, X⁶ [exact].
- **(h) Complex lines** [numerical, `fano93.py` … `fano93e.py`]. Newton on the 14 equations for lines a + κb in V_4 ⊂ ℂ^{10}, gauge-fixed (16 unknowns). Every one of the 41 converged solutions (seeds 1, 2, 3: 24 + 8 + 9) has no zero or proportional coordinates and:
  - dim(Π + Π²) = 4 (fifth singular value about 10⁻⁸, against residuals of 10⁻¹³ to 10⁻¹⁵), with Tr vanishing on Π + Π² to 10⁻¹⁵;
  - a Laurent fit b·Q(t) = L(t) at relative residual about 10⁻⁸;
  - Möbius-normalised moments P_j = 10 for |j| ≤ 4, to 10⁻³–10⁻⁶.
  
  The analytic Jacobian has 13 singular values of order 1 and a 14th of about 10⁻⁸. This is consistent with the Fano scheme being the 2-dimensional Laurent family with a non-reduced structure (tangent dimension 3); *tentative*. A first rank call with a 10⁻⁸ threshold misreported dim 5 on about half the lines (method lesson).
- **(i) Correction to the plan's (1a).** "The isotropy lemma allows real lines with p2, p4 ≡ 0 when s = 4" is true for p2 and p4 alone. But p3 ≡ 0 couples Π with Π², and the resulting bound holds over ℂ. The "locus swept by lines in V_4" is the Laurent locus, of codimension 5 in K (2 dials plus Möbius), the same as V_5 itself, and it contains no general point.
- **Remark (general n, *unchecked*, short).** Laurent lines exist in every degree. P_j(σ) = n for |j| ≤ m puts Π_σ in V_m, and Tr y_κ^{m+1} is again a binomial in κ, so a radical step reaches V_{m+1}, the Tschirnhaus variety of x^n = (degree n − m − 2), in a family with n − 2m dials. For the T1 engine (m = n − 6) that is 12 − n dials: 2 for n = 10, 1 for n = 11, none beyond. For fact 4 (m = n − 5) it is 10 − n dials. So Laurent lines feed the power engines only as small subfamilies in degrees ≤ 11.

**S93.3 ((1a″) ranking of the gap-free decic targets at r = 2).** decision; data from the records except where marked.

| Rank | Target | Row | Codimension in K (mod the row's symmetries) | Kodaira class | Real points at r = 2 | Cheapest known cut |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | H_A = X_A ∩ H | EQ (egg × y = x⁵ ± x³) | 2 | general type (H_A ⊂ E_K, S76.2–S76.4) | yes (reach 10 [exact], S73.4) | lines in X_A: 48 (S73.5); one-parameter subgroups: pairs ≥ 15 (S75.3); no cut chain (S76.5) |
| 2 | V_C | CQ (conic × y = x⁵ ± x³) | 3 | (1,3,6,7) CI in P⁹, K = O(7), general type (*unchecked* singularities) | yes (reach 10 [exact], S74.2; 44 of 126 on an r = 2 P³-section, S83.2) | no S48 chain (S74.2); planes of X: 42 points (S84.1) |
| 3 | Y_K = Z_K/rotation | Engine S (5, 1), T7 | 4 (mod PGL₂) | general type (heuristic K_Y = 5(H1 + H2), plan (1a′)) | yes (dominant q-term) | untested: (1a′), session 94 |
| 4 | V_5 | T1, x^{10} = quartic | 5 | (1,2,3,4,5) CI in P⁹, K = O(5), general type | yes (r ≤ 6, Rolle cap 6) | **lines in V_4: Laurent only (S93.2)**; conics in V_4: degree 10 (S51.2) |
| 4 | {e1 = e2 = e3 = e6 = e7 = 0} | affine y = x⁵ × conic (support {0, 1, 2, 5, 6, 10}) | 5 (mod scaling) | (1,2,3,6,7) CI, K = O(9) | yes: 2702 of 4000 random integer members have r = 2; samples S_10 [exact, `rank93.gp`] | none known; dominated by V_5 |
| 4 | offset of an affine y = x³ × a line | degree 10, contains the ±d twin | about 5 (4 dials + scaling, *unchecked*) | not computed | not checked | dominated |
| — | V_4 + J ∈ ℚ (Q10); W_K + I (B5) | rationality gap | — | — | V_4(P) certified at r = 2 (S49.3) | not gap-free over P |
| — | M_{10,K} (fact 7, T_{10} + aT_q + c) | — | 6 | general type | every r | the goal form itself (S43.1) |

- **Decision for (1a).** The stop rule is met. The top two targets have no cut of degree ≤ 9, and those obstructions (degrees, Kodaira class) are complex, so working at r = 2 does not change them (S93.1, minimal-signature remark). V_5's line step is closed by S93.2. The S50.1 conic chain gives P-points of V_4 at r = 2, but V_4 feeds x^{10} = quintic, not a toolkit engine, and its only way on to V_5 is through Laurent lines. Shapes recorded; next is (1a′) (Engine S (5, 1)), then (1b).
- **For (1b).** S93.1 is the first *proved* lower bound of the kind (1b) asks for. A P-linear first step (a P-line or P-plane) into a power-sum target V_k must keep Σ_{i ≤ k/2} Π^i inside an isotropic subspace of K_0. Lines therefore avoid Laurent degeneracy only while m(m + 3)/2 ≤ ⌊(n − 1)/2⌋ (m = ⌊k/2⌋): for V_4, from n = 11 on.

**S93.4 (status and decision).**
- **Done:** (1a″) ranking (S93.3); (1a) on the V_4 → V_5 mechanism (S93.2, closed by a theorem); the coupled isotropy lemma (S93.1).
- **Corrected:** the plan's expectation of real lines in V_4 at s = 4 (S93.2(i)).
- **Nothing closed;** frontier and open-case table unchanged.
- **Next:**
  - session 94: (1a′), the unitary Bring–Jerrard test on Engine S (5, 1) (half a session; prediction negative), then (1b), starting from S93.1 and the Kodaira and gonality census (S76.4, S87.3);
  - session 95: progress check;
  - session 97: audit of S82.1.

## 0bs. Session 94 (Dec 5): Route 1 (1a′) — Engine S (5, 1) has no chain; (1b) — canonical-class census in degree n

Topic: research plan Route 1. (1a′) tests the unitary Bring–Jerrard mechanism for Engine S (5, 1) on decics (capped at half a session); (1b) starts the general first-step bound. **Mechanism named:** from a P-point τ* ∈ K (dense), move inside the P-rational families of low degree through τ* (orbits of PGL2(P) acting on τ, and Hermitian-isotropic lines) and impose the three complex conditions Tr ζ^k = 0 (k ≤ 3) of Z_K by steps of degree ≤ 9. **Test that could fail:** the cheapest pair of real conditions on such a family costs degree ≤ 9. **Result: it costs 36** (one complex condition on the only family left after rotation), and that exhausts the family; the stop rule is met, as predicted. Nothing closed; open-case table unchanged.

Notation: ζ = (1 + iτ)/(1 − iτ) ∈ K(i), T_K = {ζ : ζζ̄ = 1} (the unitary torus of S75.1), Z_K = {ζ ∈ T_K : Tr ζ = Tr ζ² = Tr ζ³ = 0}, Y_K = Z_K/rotation; g = charpoly of τ*.

**S94.1 (Engine S (5, 1) target, exact).** [exact] (`engS94.gp`).
- For any real polynomial h(t) of degree ≤ 10, put G(x) = (x + 1)^{10} h((x − 1)/(i(x + 1))), which is the charpoly of ζ up to a constant when h is the charpoly of τ. The six real conditions "the x⁹, x⁸, x⁷ coefficients of G vanish" have rank 6 on (a_0, …, a_10), and their kernel is exactly the 5-dimensional span of the Engine S (5, 1) polynomials (1 + t²)^5·{cos 5θ, sin 5θ, cos θ, sin θ, 1}. For an Engine S member G has support {0, 4, 5, 6, 10}, with x^{10} coefficient 512(A − iB).
- So τ ∈ K is a root of an Engine S (5, 1) member ⟺ ζ ∈ Z_K (Newton: e_1 = e_2 = e_3 = 0 ⟺ p_1 = p_2 = p_3 = 0). This confirms the plan's target: 6 real conditions on the 10-dimensional torus, dim Z_K = 4, dim Y_K = 3.

**S94.2 (the low-degree families, and what they cost).** [exact] (`de94.gp`, `de94k.gp`, `plane94.gp`; samples over ℚ with group S_10) + *unchecked* (short arguments and the count heuristic).
- **Rotation absorbs nothing.** Tr (λζ)^k = λ^k Tr ζ^k, so rotation (θ ↦ θ + θ₁, a Möbius map of τ) preserves each condition Tr ζ^k = 0. In the egg row (S75.3) rotation absorbed one condition because the conditions there were imaginary parts only; here they are complex.
- **Hermitian-isotropic lines are rotation orbits.** A P-line in the cone {x ∈ K(i) : xx̄ ∈ P} is, over ℂ, a family ζ_j = λ_j m(κ)^{±1} with one Möbius m; for G ⊇ A_10 the ± pattern must be Galois-stable, so it is constant. This is S75.3's conic lemma (P-conics in the torus are rotation orbits).
- **What remains is the affine family, and it is the P-plane ⟨1, τ*⟩.** Modulo rotation the PGL2(P)-orbit of τ* is {(τ* − x)/y}, the plane spanned by τ* and 1 in K. With z = x + iy and ζ_j = −(τ*_j − z)/(τ*_j − z̄),
  **Tr ζ = 0 ⟺ 10 g(u) + 2iy g′(u) = 0, u = x − iy.**
  The equation is conjugated by y ↦ −y, so it lives on (x, w = y²). For a totally real K this is the conformal barycentre (Douady–Earle), unique in the upper half plane.
- **Cost of one complex condition: degree 36** [exact]. The resultant in w has degree 36 and is irreducible over ℚ for three S_10 decics:

  | sample g | r | real roots w > 0 (genuine maps) | w < 0 |
  | --- | --- | --- | --- |
  | 2T_10(x/2) + x/7 + 1/3 | 10 | 1 | 35 |
  | x^10 + x³ − 3x − 1 | 2 | 3 | 1 |
  | x^10 − 5x⁹ + 2x⁷ + 11x⁴ − 3x² + 7x − 2 | 4 | 2 | 2 |

  Imposing Tr ζ² = 0 or Tr ζ³ = 0 instead costs 144 or 324 (after removing a spurious rational factor), i.e. 36k². The counts fit the bidegree estimate (k, 9k)·(9k, k) = 82k², minus 10k² at the ten boundary points ζ = ζ_l, halved by z ↔ z̄ (*unchecked*).
- **Control: a general P-plane** ⟨τ_1, τ_2⟩ (`plane94.gp`): Re and Im of Tr ζ have degrees 10 and 9, the resultant has degree 90, irreducible, with 6 real roots. The plane through 1 is the cheap one because all ten polar lines 1 − iτ_j = 0 pass through the points (0, ∓i); this is the same degeneracy type as the Laurent lines of S93.2.
- **Exhaustion.** After Tr ζ = 0 the affine family has no dimension left (2 real dimensions, 2 real conditions), and rotation is a symmetry. The remaining 4 real conditions need 4 more dimensions, and no other P-rational family of low degree through a point of T_K is known; S75.3 shows there is none among curves.

**S94.3 ((1a′) decision: Engine S (5, 1) has no chain).** decision.
- The cheapest pair of conditions on every family tried costs at least 36 ≥ 10: rotation 0 (symmetry), Hermitian-isotropic lines 0 (rotation orbits), affine plane 36 (degree 36 in w, irreducible over ℚ), general planes 90. Single real conditions along real scaling cost degree 9 in λ² (S75.3, n − 1), but scaling and translation do not commute with each other's conditions, and together they are the affine plane.
- **Stop rule met.** Record "Engine S (5, 1) has no chain" as an instance of W1: the four P-dials of Engine S give a target of codimension 6 in the torus, and P-rational geometry through a point offers 2 effective dimensions.
- **Test (ii) (Kodaira class) not run.** K_Y = 5(H1 + H2) stays a heuristic. It is not needed for the decision.
- **What survives.** The one-condition step is a genuine degree-36 cover with few real points for r ≤ 4 (4 real roots). It is admissible only if (MS-2) holds in degree 36, which is beyond the current level. Recorded as the cheapest known first step for Engine S.

**S94.4 ((1b) canonical-class census of the engine targets in degree n).** *unchecked* (adjunction for complete intersections; assumes canonical singularities, as in S87.3) + arithmetic (`census94.py`).
- **Bound used.** For a target T with K_T = mH, H very ample, and canonical singularities, BDELU gives cov.gon(T) ≥ m + 2 (S87.2–S87.3). By S87.2(ii) a one-step construction (P-points of T from the fibres of a degree-d map I → B onto a uniruled P-dense base, I dominating T) needs d ≥ cov.gon(T).
- **Formulas.**

  | Target | Engine | K_T |
  | --- | --- | --- |
  | V_{n−4} ⊂ ℙ^{n−1} | fact 4 (x^n = cubic) | O((n − 4)(n − 3)/2 − n) |
  | V_{n−5} ⊂ ℙ^{n−1} | T1 (x^n = quartic) | O((n − 5)(n − 4)/2 − n) |
  | M_{n,K} ⊂ ℙ^n | fact 7 | O((n − 2)(n − 1)/2 − n − 1); 18 for n = 9, as in S87.2 |
  | Y for Engine S (p, 1), n = 2p | T7 | ((p − 2)(p − 1)/2 − 1)(H1 + H2), in the A_{n−1} root-polytope toric variety (−K = H1 + H2) |

  For general q, Engine S (p, q) has K_Y = (p(p − 1)/2 − p + q − 1)(H1 + H2), so q = 1 is the cheapest.
- **Bound m + 2 against n:**

  | n | fact 4 | T1 | fact 7 | Engine S |
  | --- | --- | --- | --- | --- |
  | 9 | 8 | 3 | 20 (12 proved) | — |
  | **10** | 13 | **7** | 27 | **7** |
  | 11 | 19 | 12 | 35 | — |
  | **12** | 26 | 18 | 44 | **11** |
  | 13 | 34 | 25 | 54 | — |
  | 14 | 43 | 33 | 65 | 16 |

  From S87.3 (decics): V_C ≥ 9, H_A ≥ 44.
- **Reading.** For n = 11 and every n ≥ 13, each listed target has bound ≥ n, so no one-step construction of degree < n over a uniruled base reaches it. Route 1's induction then cannot help at one level: W1 is confirmed in gonality form, modulo the singularity assumption. **The exceptions are exactly n = 10 (V_5, Y_K, V_C: 7, 7, 9) and n = 12 (Engine S (6, 1): 11).** So gonality leaves room at the decic level, and only there among n ≤ 12 apart from Engine S at 12. Those decic targets are the ones whose explicit low-degree chains were closed by other means: V_5 by S93.2 (Laurent lines), Y_K by S94.2 (36), V_C by S74.2/S84.1 (42, 126).
- **Limits.** This covers one-step constructions over uniruled bases only. Towers of several steps of degree < n, and bases that are not uniruled (Calabi–Yau, like L_135), are not excluded (S87.2(iii)). Unbounded steps (radicals, Chebyshev, trinomials) escape the bound entirely; that is what (1c) is about.

**S94.5 (status and decision).**
- **Done:** (1a′), with the stop rule met (S94.2–S94.3); first census for (1b) (S94.4).
- **Nothing closed;** the frontier and the open-case table are unchanged.
- **Next:**
  - **session 95: progress check.** The frontier forms changed in S91–S92, but the open-case table has been unchanged since S51, so the rule asks for a change of approach. The census points to (1c): graded or Kummer algebras with radical cuts of unbounded degree, the one kind of step the gonality bound does not see. The alternative is Route 3b (the self-reduction loop as a theorem).
  - session 97: audit of S82.1.
