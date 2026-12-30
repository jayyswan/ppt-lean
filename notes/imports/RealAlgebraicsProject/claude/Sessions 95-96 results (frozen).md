# Sessions 95–96 results (frozen)

Frozen Dec 5, 2026, at the end of session 96: the full Sections 0bt and 0bu of `claude/Condensed summary - plan and progress.md` (labels S95.1 … S96.5: the session-95 progress check, Route 1 (1c) of the research plan, and Route 3c). Read only; the condensed summary (one line per session in its Section 0, rows in Section 3), `claude/Claims ledger.md` and `claude/Start here.md` are the living record. Status tags as in the summary.

## 0bt. Session 95 (Dec 5): progress check; Route 1 (1c) — graded and Kummer algebras descend; radical cuts do not escape the chain stall

**Progress check (Start here §5, every 5th session).** Compared with session 90:
- *Frontier statement:* changed in form, not in content. S91.1–S91.2 added (MS-2) and (MS-C), which need only facts 1–3 and S48. S91.3 priced the r ≤ 2 form (degree doubling). S92.2 showed that the totally real form needs only facts 1–2. The S81.1 audit confirmed it.
- *Open-case table:* unchanged since S51, which is now 44 sessions.

By the rule, a change of approach is due. The change chosen at session 94 was (1c), radical cuts of unbounded degree on graded or Kummer algebras: the one kind of step the S94.4 census does not see. This session runs it, and it closes negatively. With (1c) done, Route 1 is closed for one-step constructions and for power-sum chains with any cut degree, so session 96 changes route (S95.5).

Topic: research plan Route 1 (1c). **Mechanism named:** choose a Kummer overalgebra A = E[θ]/(θ^N − β) ⊇ E (E = K, or any algebra the reduction allows). Its μ_N-grading A = ⊕ θ^j E kills every p_ℓ with N ∤ ℓ on graded subspaces, and weight orbits make the remaining power sums polynomials in t^N, so cuts become radical steps of any degree. **Test that could fail:** does some unbounded engine descend under x ↦ x^N to a family that is not already a step? And does a graded chain reach an engine target without passing through the base E's own target? **Results:** (i) the descents give nothing new for the engines; for the power × conic rows they give one new derived family, dominated by T1 and of odd degree only (S95.2). (ii) Graded subspaces never contain p_N, and a weight torus absorbs one condition and is then exhausted (S95.3). (iii) Independently of the cut degree, power-sum chains stall at the first non-uniruled V_k, which explains why chains closed exactly the degrees n ≤ 9 (S95.4). Nothing closed; the open-case table is unchanged.

Notation: A_j = θ^j E (the μ_N-eigenspaces over P(ζ_N)); L_J = ⊕_{j ∈ J} A_j for J ⊂ ℤ/N; χ_y is the characteristic polynomial over P.

**S95.1 (progress check).** decision (above).

**S95.2 (Kummer descent).** *unchecked* (short, complete) + [exact] (`desc95.gp`, `exc95.gp`, `desc95b.gp`).
- **(a) Identity.** For e ∈ E and y = θe ∈ A: **χ_y(x) = χ_z(x^N), z = βe^N ∈ E.** At each embedding the N conjugates of y are ζ^k w with w^N = z_i, and Π_k(x − ζ^k w) = x^N − z_i.
  - [exact]: checked by an independent 30 × 30 multiplication matrix for E = ℚ[t]/(t^{10} + t³ − 3t − 1), N = 3.
  - So a homogeneous P-point θe of an engine target in A is the same thing as an element z ∈ E with χ_z(x^N) in the engine family: a P-point of the **descended target** in E. The same holds for θ^j e with gcd(j, N) = 1 (rename θ^j).
- **(b) Descents of the unbounded steps.**

  | Step | N = 2 | N ≥ 3 |
  | --- | --- | --- |
  | T1, x^n = quartic | w^m = quadratic (fact 4) | N = 3, 4: trinomial (fact 2); N ≥ 5: radical |
  | fact 4, x^n = cubic | trinomial | N = 3: trinomial; N ≥ 4: radical |
  | fact 2, x^n + ax + b | radical (a = 0) | radical |
  | fact 7, T_n + aT_q + c | fact 7 in degree m: T_{2m}(x) = T_m(2x² − 1) [exact, m ≤ 30] | only n ≤ 4 [exact, n ≤ 40, all q] |
  | Engine S (p, q) | members with B = D = 0 (kernel exactly this [exact, p ≤ 12]), which are fact 7 in degree p after w = t², cos θ = (1 − w)/(1 + w) [exact, (5, 2)] | 23 rigid members, all with p ≤ 12; none for 13 ≤ p ≤ 30 [exact] |
  | power × conic rows, support {0, q, p, 2q, p + q, 2p} | see (c) | see (c) |

  - **Fact 7, N ≥ 3:** the x^{n−2} coefficient of T_n is −n·2^{n−3} ≠ 0 [exact, n ≤ 60]. Cancelling it forces q = n − 2, after which lower terms survive.
  - **Engine S, N ≥ 3:** the 23 members have no free dial, except at descended degree ≤ 2 (e.g. (6, 2, 3): 256t^{12} − 5632t⁶ + 256). They are fixed rational polynomials, so they add no reach.
  - Shifts y ↦ y + b are excluded for T1, fact 4 and fact 2 by the vanishing x^{n−1} coefficient. General Möbius normalisations of Engine S members are not checked (count: about 2p(N − 1)/N conditions on 6 unknowns, *unchecked*).
- **(c) The power × conic rows: the prediction failed, and the new family is dominated.** For p ≤ 40 there are 9090 nontrivial descents, and all but 251 have support inside a row support.
  - **The 251 exceptions** [exact] are exactly the odd-degree tetranomials with support {0, a, (a + b)/2, b}, a < b both odd. They arise from N = 2 with p, q odd: the even part αu^{2q} + βu^{p+q} + γu^{2p} + φ becomes αw^q + βw^{(p+q)/2} + γw^p + φ.
  - **New derived step** (*unchecked*, short): every real root of w^b + c₁w^{(a+b)/2} + c₂w^a + c₃ (a < b odd, c_i ∈ P) is in P.
    - Positive roots are squares of real roots u of the row member g(u²) of degree 2b. All real u are read out: for p, q odd the power curve is an odd function, and its x ≤ 0 branch is the point reflection of the created branch, a P-affine map.
    - Negative roots: w ↦ −w preserves the support (the signs go into the dials).
  - **It is dominated.** The family has 3 dials, and its target in degree b has codimension b − 3 (a projective surface; T1's target has codimension b − 5).
    - In degree 9 the targets are complete intersections with K = O(15), O(21), O(24) for {0,1,5,9}, {0,5,7,9}, {0,7,8,9}, against T1's V_4 with K = O(1) (*unchecked*: complete intersection, singularities).
    - The degree is always odd, so no decic family appears; the open decic cases are unaffected.
    - A tetranomial has at most 3 positive and 3 negative real roots, so it never reaches r = 9.
- **(d) Reading.** Every unbounded engine descends to an engine already on the list. The only exception is the dominated odd tetranomial family, which is itself derived from a row. So graded P-points of engine targets in A restate the problem for the base E with the same engines. **This is W3 (self-reduction) for graded algebras.** It answers one of Route 3b's proposed escapes: graded fibre algebras do not escape.

**S95.3 (graded subspaces and weight tori).** *unchecked* (short, complete) + [exact] (`desc95.gp` (2), (3)).
- **(a) Sum-avoidance.** Tr_A(A_c) = 0 for c ≢ 0. So p_ℓ vanishes identically on L_J iff no ℓ-element multiset of J sums to 0 mod N.
- **(b) p_N survives on every graded subspace.** Let L_J ≠ 0. In p_N on L_J the pure monomials N·Tr_E(β^j y_j^N) cannot cancel against mixed ones. Tr_E(β^j e^N) ≡ 0 in e would force β^j ⊥ E after polarising.
  - So a nonzero graded subspace lies in V_k only for k < N.
  - In degree n = Nm an engine target needs k ≥ n − 5 ≥ N once (m − 1)N ≥ 5, so no graded subspace lies in it.
  - The surviving p_N, p_{2N}, … are, on θE, exactly the descended target of S95.2.
- **(c) Weight orbits.** Along y(t) = Σ_j t^j θ^j y_j every power sum is a polynomial in s = t^N of degree ⌊ℓ(N − 1)/N⌋.
  - [exact]: decic E, N = 3, ℓ ≤ 7, degrees in s 0, 1, 2, 2, 3, 4, 4.
  - So one cut costs a step of degree ⌊ℓ(N − 1)/N⌋ plus an N-th root, which is admissible since P is closed under real radicals (S82.1, S86.1). A general rational curve of degree N − 1 would cost ℓ(N − 1).
  - **But the orbit through the cut point is the same orbit.** The rank-2 torus (weights and scaling; scaling is a symmetry of the homogeneous conditions) absorbs one condition and is then exhausted, the pattern of S94.2.
  - A (ℤ/N)^k-graded algebra has degree N^k·m and a rank-k weight torus: k cuts against about N^k·m conditions.
- **(d) Where gradings come from.** A primitive K (group A_n or S_n) has no automorphisms over P(ζ_N), so it has no grading. Radical-cut orbits therefore need either a Kummer overalgebra (the degree goes up, and (a)–(c) and S95.2 apply), or a *partial* grading: a curve along which the first L power sums happen to be polynomials in t^N. The Laurent lines of S93.2 are partial gradings of order 4 with N = 5. Partial gradings are governed by S95.4.

**S95.4 (chain-stall lemma: the cut degree does not matter).** *unchecked* (short; assumes canonical singularities, as in S94.4) + arithmetic (`chain95.py`).
- **Setup.** p_1, …, p_n is a regular sequence, so V_k ⊂ ℙ^{n−1} is a complete intersection of degrees 1, …, k with **K = O(k(k + 1)/2 − n)**.
  - With canonical singularities, V_k is Fano, hence rationally connected (so uniruled), for k(k + 1)/2 < n.
  - It is not uniruled for k(k + 1)/2 ≥ n: K is pseudo-effective on a resolution (Miyaoka–Mori, BDPP).
- **The lemma.** A chain step V_k → V_{k+1} that cuts p_{k+1} along a P-rational rational curve through a P-point y needs a rational curve in V_k through y. This holds whatever the cut costs: degree ≤ 8, a radical of any order N (S95.3), or an engine.
  - If V_k is not uniruled, y must lie on the locus R(V_k) swept by rational curves, a countable union of proper subvarieties.
  - **So chains through points off R reach at most V_{k₀+1}, where k₀ = max{k : k(k + 1)/2 < n}.**
- **Against the engines** (`chain95.py`):
  - T1 needs V_{n−5}, and k₀ + 1 ≥ n − 5 ⟺ (n − 6)(n − 5)/2 < n ⟺ **n ≤ 9**. Fact 4 needs V_{n−4}: n ≤ 8.
  - This is exactly the history: the nonic chain V_3 (Fano) → V_4 closed r ≤ 3 (S44.2, S48), and no decic chain ever reached V_5 (S51.2).
  - For n = 10 the first non-uniruled level is **V_4, a Calabi–Yau 5-fold (K = O(0))**. Its rational curves come in families of expected dimension dim − 3 = 2, and S93.2 found the lines to be exactly a 2-dimensional (Laurent) family. That is a consistency check.
  - The gap grows with n: V_{k₀+1} ≈ V_{√(2n)} is reached, against V_{n−5} needed. This is the W1 count of the plan's §3, now as a canonical-class statement.
- **Limits.** The lemma does not exclude:
  - chains through the special loci R(V_k): for n = 10, conics and higher-degree rational curves on the Calabi–Yau V_4 are untested (lines are Laurent, S93.2);
  - intermediate varieties other than the V_k;
  - steps along curves of genus ≥ 1 that have P-points;
  - non-uniruled intermediates with dense P-points from another source (V_4 in degree 10 has P-points at r = 2, S49.3/S50.1, but no rational curves through general ones).

**S95.5 (decision and next).** decision.
- **(1c) closed, negative.**
  - Genuine gradings descend: W3 for graded algebras (S95.2). The only new family, the odd tetranomials, is dominated.
  - Weight tori give one radical cut each (S95.3).
  - Radical cuts lower the cost of a cut but not the need for a rational curve through the point, and power-sum chains stall at V_{k₀+1}, so they close exactly n ≤ 9 (S95.4).
- **Route 1 status.** Closed for:
  - one-step constructions over uniruled bases (S94.4);
  - lines and planes (S93.2, S94.2);
  - power-sum chains through points off R(V_k), with any cut degree (S95.4).
  
  Open within Route 1: rational curves of degree ≥ 2 on R(V_4) for n = 10 (the Calabi–Yau level).
- **Next:**
  - **session 96: Route 3c** (Moret-Bailly with engine fibres). First test: the (map, fibre, generator) incidence has dimension d − g + 5 over |D| ≅ ℙ^{d−g}, but its fibres are engine targets T(A_Z) with canonical degree about d²/2. So the predicted answer is negative unless the fibre algebras A_Z can be forced into a special shape. Run the count, then one exact case.
  - If 3c fails as predicted: Route 5 (calibration by attempted disproof, one session).
  - Session 97: audit of S82.1.

## 0bu. Session 96 (Dec 5): Route 3c — Moret-Bailly with engine fibres restates the problem; beyond Route 1 it needs an engine root curve dominating C

Topic: research plan Route 3c. **Mechanism named (Moret-Bailly's):** for a curve C/P with a smooth real point ((MS-C), S91.2), choose a P-rational divisor class D of degree d and a P-rational divisor Z ∈ |D| (a fibre of some map C → ℙ¹) whose algebra A_Z contains an engine element y (χ_y in an engine family, up to affine maps). The real points of Z are then real roots of an engine member, so they lie in P. The freedom is |D| ≅ ℙ^{d−g}, which grows with d. **Test that could fail:** does that growing freedom outpace the conditions? Concretely: is either fibration of the incidence I = {(Z, y) : Z ∈ |D|, y ∈ T(A_Z)} (dimension d − g + N + 2, N engine dials) easier than C itself, and do its rational curves give anything new? **Results:** no, as predicted.
- (i) For a fixed fibre algebra, the variety of its realisations as a fibre is a twisted form of Ĩ_D ⊂ C^d. Its canonical class is π*O(2g − 2), whatever d is: the growth of |D| is used up exactly by the discriminant. Every curve on it has genus ≥ g (S96.1).
- (ii) A rational curve on I either lies in one engine target T(A_Z) (Route 1, closed by S94.4 and S95.4), or it is the root curve of a one-parameter engine family that dominates C (S96.2).
- (iii) Such a root curve gives C a P-rational pencil of degree ≤ m, where m is its degree in the engine root x. For m ≤ 8 that pencil already gives P-points by fact 3, so the engine adds something only for m ≥ 9 (S96.3).
- (iv) For m ≥ 9 the root curves have genus about m(d + 3)/2, against a family of dimension about 5m. The expected dimension of those dominating a fixed curve of genus ≥ 2 is negative for every engine and every d ∈ {10, 12, 18} (S96.4: exact genus checks, heuristic count).

Nothing closed; the open-case table is unchanged.

Notation: C/P is smooth, projective, geometrically integral of genus g, with C(ℝ) ≠ ∅. D is a P-rational divisor class of degree d (non-special for d ≥ 2g − 1). Ĩ_D = {(c_1, …, c_d) ∈ C^d : Σ c_i ∈ |D|}, and π: Ĩ_D → |D| ≅ ℙ^{d−g} is the quotient by S_d. Δ ⊂ |D| is the locus of non-reduced divisors. E is an engine's dial space (N dials plus the affine normalisation), and T(A) is the engine target in an algebra A (S94.4).

**S96.1 (realisation varieties).** *unchecked* (short) + [exact] (`mb96.gp` (1)).
- **Definition.** For an étale P-algebra A of degree d, R_{A,D} is the twist of Ĩ_D by the S_d-torsor of A. Its P-points are the reduced P-rational Z ∈ |D| together with an isomorphism Spec A ≅ Z. Equivalently, R_{A,D} is the fibre over [D] of R_{A/P}C → Pic^d C.
- **(a) No easy curves.** Over P̄, R_{A,D} ≅ Ĩ_D ⊂ C^d. An irreducible curve in Ĩ_D has some nonconstant projection pr_i, so its normalisation maps onto C and has genus ≥ g.
  - So for g ≥ 1 there are no rational curves on R_{A,D}, and no curve on it has lower genus than C.
  - This is W3 for the Moret-Bailly freedom: realising a fixed algebra as a fibre is never easier than finding a point on C.
- **(b) Canonical class.**
  - For d ≥ 2g − 1, Ĩ_D is a fibre of the summation map C^d → Pic^d. It is smooth wherever the divisor's support has ≥ 2g − 1 points (then h⁰(K − Z_red) = 0). So for d ≥ 2g + 1 it is singular only in codimension ≥ 2.
  - Adjunction then gives K = (⊠ K_C)|_{Ĩ_D}, which is ample for g ≥ 2.
  - Through π: K = π*(K_{ℙ^{d−g}} + Δ/2), and deg Δ = 2d + 2g − 2 (Riemann–Hurwitz on a pencil). So **K_{Ĩ_D} ≡ π*O(2g − 2), independent of d.**
  - g = 0 gives Fano type, g = 1 gives K ≡ 0, and g ≥ 2 gives a canonically polarised variety (of general type if the singularities are mild).
  - For special D (r = dim |D| > d − g) the same computation gives π*O(d + g − 2 − r) ≥ π*O(d/2 + g − 2) (Clifford), which is worse.
- **(c) Reading.** The freedom d − g of choosing the fibre grows with d, but half the branching, (2d + 2g − 2)/2, grows at the same rate. So K_{|D|} + Δ/2 = O(2g − 2) for every d. The plan's hope ("the dimension grows with d") fails on the canonical class.
- [exact] (`mb96.gp` (1)): C: y² = x⁵ − x + 1 (g = 2), D = d·∞ with d = 5, 6.
  - Divisors in |D| are the zeros of h(x) + ey, where deg h ≤ 2 (d = 5) or ≤ 3 (d = 6). Their x-coordinates are the roots of h² − e²f.
  - On a random line of |D|, disc_x has degree 16 and 20. It factors as e⁴ × (irreducible of degree 12) and e⁶ × (irreducible of degree 14). So **deg Δ = 12 and 14 = 2d + 2g − 2**, as predicted, and Δ is irreducible.
  - The extraneous factor e is the hyperplane where x does not separate Z (pairs (x₀, ±y₀)).
  - Specialisations have Galois groups S_5 and S_6, so the monodromy of |D| is S_d and Ĩ_D is irreducible.
  - K = π*O(−4 + 6) and π*O(−5 + 7), both π*O(2) = π*O(2g − 2).

**S96.2 (the incidence and its rational curves).** *unchecked* (short).
- I = I_{C,D} = {(Z, y) : Z ∈ |D|, y ∈ T(A_Z)} has dimension d − g + N + 2. Its fibres:
  - over Z ∈ |D|: the engine target T(A_Z), of codimension d − N − 2 in A_Z (canonical classes in S94.4);
  - over an engine member e: the realisation variety R_{A_e,D} (S96.1).
- **Sufficiency.** A P-point (Z, y) with Z(ℝ) ≠ ∅ gives P-points of C, because the real roots of χ_y lie in P.
- **Dichotomy for rational curves.** Let t ↦ (Z(t), y(t)) be a nonconstant P-rational map ℙ¹ → I.
  - If Z(t) is constant, the curve lies in the engine target T(A_Z) of one algebra. That is Route 1, closed for one-step constructions over uniruled bases (S94.4) and for power-sum chains (S95.4).
  - Otherwise let Ĉ ⊂ ℙ¹ × C be the closure of {(t, c) : c ∈ Z(t)}. The map (t, c) ↦ (t, y(t)(c)) identifies Ĉ birationally with the root curve Ĉ_e = {(t, x) : g_{e(t)}(x) = 0} of the engine family along t ↦ e(t) = χ_{y(t)} in E, and the projection Ĉ → C is dominant.
  - If e(t) is constant, the components of Ĉ are rational and cannot dominate C (g ≥ 1). So e(t) is a nonconstant rational curve in E.
- **So, beyond Route 1, the Moret-Bailly mechanism with engine fibres is exactly this: C is dominated over P by the root curve of a one-parameter engine family** (along a P-rational curve in the dial space).
  - Conversely, a domination φ: Ĉ_e → C gives P-points dense in φ(Ĉ_e(ℝ)): over P-points t the real roots of g_{e(t)} are in P.
- This is the curve form of W3. The one-parameter families of fibres are engine pencils, and the question is whether C is a quotient of one.

**S96.3 (gonality transfer: x-degree ≤ 8 adds nothing).** *unchecked* (short, standard).
- **Lemma.** Let φ: Ĉ → C be a dominant P-rational map of curves and h: Ĉ → ℙ¹ a P-rational function of degree m. Then C has a P-rational pencil (a map to ℙ¹ over P) of degree ≤ m.
  - *Proof.* s ↦ φ_*h^*(s) is a P-morphism ℙ¹ → C^{(m)}, nonconstant because φ is dominant.
  - Its composite to Pic^m C is constant, since it is a rational curve in a torsor under an abelian variety. The image [L] is P-rational: it is the class of φ_*h^*(s) for any s ∈ ℙ¹(P).
  - So every φ_*h^*(s) lies in |L| ≅ ℙ^r_P, and together they span a P-rational linear subspace of dimension ≥ 1.
  - A P-rational line in that span, minus its base points, is a P-rational pencil of degree ≤ m. ∎
- **Consequence.**
  - On a root curve the engine root x has degree m, the degree of the curve t ↦ e(t). Every engine on the list is linear in its dials, so the defining equation has degree m in t.
  - If m ≤ 8, C has a P-rational pencil of degree ≤ 8. Then C(P) is dense in C(ℝ) near unramified real points by fact 3 alone: a fibre over a P-point near the image of a real point has a real point and degree ≤ 8. The engine is not used.
  - The t-map gives a pencil of degree ≤ d, which does not help.
- So engine root curves add to the known P-point sources (S85.2, gonality ≤ 8, repo Theorem G) only when their x-degree is m ≥ 9.

**S96.4 (count for x-degree ≥ 9).** [exact] genera (`mb96.gp` (2)) + heuristic count (`count96.py`).
- **Genera.**
  - T1 along a degree-m curve: x^d = Σ_{i≤4} a_i(t) x^i. Its Newton polygon has vertices (0,0), (d,0), (4,m), (0,m), so the genus is the number of interior lattice points, (m(d + 4) − d − m − 4 − gcd(d − 4, m))/2 + 1.
  - [exact] for d = 10, m = 1 … 7 on random integer members: deg_t disc_x = 13m and squarefree. Riemann–Hurwitz for the t-map, with branching 6 − gcd(6, m) over t = ∞, gives genera 0, 6, 12, 19, 26, 30, 39, equal to the polygon count.
  - Fact 2 (x^d + a(t)x + b(t)): polygon (0,0), (d,0), (1,m), (0,m).
  - Engine S, and T1 with a free leading coefficient: smooth curves of bidegree (d, m) (base-point-free linear systems), genus (d − 1)(m − 1).
- **Families.** Dial polynomials of degree ≤ m, modulo PGL2 on t and the engine's scaling, have dimension 5m + 1 (T1, Engine S), 6m + 2 (T1 with a free leading coefficient) and 2m − 2 (fact 2).
- **Count.**
  - Curves of genus g′ with a degree-k map onto a fixed C of genus g have codimension g′ − 1 + k(2g − 2) in M_{g′} (Hurwitz). The expected dimension of root curves dominating C is the family dimension minus that codimension.
  - Over m ∈ [9, 60], g ∈ {2, 6}, every k, and d ∈ {10, 12, 18}, the largest value is **−8** (T1, d = 10, m = 9, g = 2, k = 2). At d = 10 the other engines give −19 (T1 with a free leading coefficient), −23 (fact 2) and −29 (Engine S); d = 12 and 18 are more negative.
  - Asymptotically g′ ≈ m(d + 3)/2 for T1 against a family of dimension 5m, so the count is negative for every d ≥ 8.
  - At d = 10: T1 has (g′, dim) = (51, 46) at m = 9 and (123, 101) at m = 20; Engine S (72, 46) and fact 2 (36, 16) at m = 9.
- **Caveat (why heuristic).** Root curves are special in moduli: each carries a g¹_m and a g¹_d with engine fibres. So the actual dimension of the dominating locus can exceed the expected one. The count is W1 again: an engine has at most six dial functions of t, each costing m + 1 parameters, against a genus that grows like m·d/2.

**S96.5 (decision and next).** decision.
- **Route 3c closed, negative, as predicted.**
  - The Moret-Bailly freedom is used up by the discriminant (S96.1).
  - Its rational curves are either Route 1 (closed) or engine root curves dominating C (S96.2).
  - Those add nothing unless their x-degree is ≥ 9 (S96.3), and in that range they are expected not to dominate any fixed curve of genus ≥ 2 (S96.4).
- **What would reopen it:** curves C that are themselves special in the engine-root sense. The frontier needs the twisted trinomial curves C_E of S91.2 (genus 6,168,961 at n = 10). For them, domination by a root curve of x-degree m would need gon(C_E) ≤ m over P̄ (S96.3). Record this as an open check, not a mechanism.
- **Next:**
  - session 97: scheduled audit of S82.1 (ledger audit queue item 2) by a fresh agent;
  - session 98: Route 5 (calibration by attempted disproof, one session);
  - then Route 4 (PSL(2,8), at most two sessions) and the rest of Route 3b.
