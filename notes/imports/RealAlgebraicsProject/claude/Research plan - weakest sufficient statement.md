# Research plan: the weakest sufficient statement (from session 91)

Written Dec 1, 2026 at Arya's request, after the session-90 progress check. **Revised Dec 5, 2026** using three notes from a parallel thread (the trinomial / MathOverflow thread) about which one-step operations exist. §7 summarizes and assesses the notes, and the changes are marked *(Dec 5)*. In short, the notes leave the crux and the order almost unchanged. They add the full Engine S row to the step list, add one capped test (1a′) and a ranking step (1a″) to Route 1, settle the odd-degree question for Engine S, and raise one question for Arya (§6).

**From session 91 on, this plan replaces the order in `claude/Start here.md` §4.** The session protocol, the facts about P, the operating rules and the scheduled audits and progress checks in Start here still apply. Status tags are as in the summary. The two new equivalences in §2 are our own short arguments and stay *unchecked* until session 91 writes them into the claims ledger with full proofs.

## 1. What "weakest" means here

Any statement that solves the problem implies the goal (P is real closed). So no sufficient statement can be more likely to be true than the goal itself, and the goal is the ceiling. Two things can still be chosen.

- **Never ask for more than the goal.** The literature's versions ask for more:
  - Taylor's question for S = {∞} asks for totally real points over solvable layers;
  - "ℚ^solv is PAC" asks for solvable layers;
  - resolvent-degree bounds ask for uniformity in K.
  
  Each of these is strictly stronger than what we need and could fail while our goal holds. Our goal needs **one** real place, and it allows **non-solvable** layers: S_p-type Chebyshev and trinomial layers in every degree, and every layer of degree ≤ 8.
- **Phrase the goal so that every tool counts.** §2 gives the goal in five equivalent forms. A proof may switch between them at any step.

Assessment of truth (landscape §3): more likely true than false. Fact 7 reaches every signature in every degree. No obstruction can come from versality (S41.1) or from real-root counts (landscape §3). Moret-Bailly gives points over fields with one real place; only the control of the Galois group is missing.

## 2. The statement (MS) and its equivalent forms

**Admissible steps** over a real field L ⊂ P adjoin a real root of one of the following:
- (i) a polynomial of degree ≤ 8 (fact 3);
- (ii) T_p(x) + aT_q(x) + c (fact 7), any p, q. *(Dec 5)* More generally, the full **Engine S** row (repo tool T7: two sine curves with the same shear):
  - the equation is A cos pθ + B sin pθ + C cos qθ + D sin qθ + E = 0, read out as t = tan(θ/2), so a real root of a polynomial of degree 2p in t with 4 P-dials (3 after the rotation θ ↦ θ + θ₁, which is a Möbius map of t, not an affine one);
  - all 2p roots are real when |C| + |D| + |E| < √(A² + B²): the dominant term R cos(pθ − φ) alternates sign at 2p points;
  - **odd degree 2p − 1:** put a root at θ = π, i.e. E = −(−1)^p A − (−1)^q C. This hyperplane meets the all-real region (p, q odd: A = C = 1/10, B = 1, D = 0, E = 1/5), so odd degrees also have totally real members (*unchecked*, short). This settles the odd-degree question left open in the Dec 5 notes;
- (iii) x^D + ax + b (fact 2);
- (iv) x^D − (cubic) (fact 4), or x^D − (quartic) (T1);
- (v) a toolkit crossing (facts 5, 6, the rows);
- (vi) a nonic with ≤ 3 real roots (S48).

Real solvable layers come from (ii) with a = 0 together with square roots (S82.1). P is the union of all real admissible towers over ℚ.

**(MS) P is real closed.** Equivalent forms:

- **(MS-2) For every n ≥ 10, every irreducible polynomial of degree n over P with at most two real roots has its real roots in P.** *unchecked* (new, short; it sharpens the landscape §3 remark from ≤ 3 to ≤ 2). Degree ≤ 8 is fact 3 and degree 9 is S48.
  - *(S91, Dec 5)* **Proved** (ledger S91.1, summary 0bp), in a sharper form: exactly one real root for odd n, exactly two for even n. The underlying lemma holds for any subfield of ℝ. The variant for n ≥ 9 needs only facts 1 and 3, not S48.
  - *Proof sketch (⇐).* Suppose α ∈ ℝ_alg ∖ P, and let E = P(α) with real embeddings τ_1 = id, τ_2, …, τ_r over P.
  - P is dense in ℝ, so there is h ∈ P[x] with h(α) > 0 and h(τ_i(α)) < 0 for i ≥ 2. Perturb h so that β = h(α) generates E; non-generators lie in finitely many proper subfields.
  - Let q be the minimal polynomial of β over P. Then q(x²) has exactly two real roots, ±√β.
  - The irreducible factor containing √β therefore has at most two real roots. If it has degree ≤ 9, the known steps apply; otherwise (MS-2) applies. Either way √β ∈ P, so β ∈ P and E = P, a contradiction.
  - (⇒) is trivial.
- **(MS-C) Every geometrically integral curve over P with a smooth real point has a P-point.** *unchecked* (short; a standard reduction to curves).
  - *(S91, Dec 5)* **Proved** (ledger S91.2) by a shorter route than the one below: by S91.1 only r ≤ 2 is needed, and there the twisted trinomial curve C_E (monodromy S_n) has smooth real points. So (⇐) uses facts 1 and 2 only, with no Theorem 43.1, Bertini or Moret-Bailly.
  - (⇐) Take Theorem 43.1's surface M_{n,K}, which has smooth real points for every r (S81.2). A generic P-rational hyperplane section near a smooth real point is a geometrically integral curve (Bertini over the infinite field P) with a smooth real point. A P-point on it is a P-point of M_{n,K}.
  - A real closed point of degree ≤ 8 already gives a P-point (fact 3). This is why genus ≤ 5, and genus 6 except the bielliptic case, are done (S85.2).
- **(MS-S) For each nonabelian simple S with no subgroup of index ≤ 8, P has no real Galois S-extension** (S82.1). A proof may use **any** transitive action of S, i.e. any subfield of the S-extension; for PSL(2,8) the degrees are 9, 28 and 36 (S90.3(d)).
- **(MS-43) Every twisted Chebyshev moment surface M_{n,K} has a P-point** (Theorem 43.1). *(S102, Dec 6: audit verdict gap; the P-point must have a real conjugate in [−1, 1], since fact 7 reads off only those roots; automatic for r ≥ 5, S102.2. The forms the plan works in, MS-2, MS-C, MS-Sym and the totally real form, do not use it.)*
- **(MS-tr) ℚ^{tr} ⊆ P** (S81.1).

**What (MS-2) changes.** It moves every open case to signature r ≤ 2. A totally real nonic K becomes the degree-18 polynomial q(x²) with 2 real roots.
- At r ≤ 2 the trace form has negative index s ≥ (n − 2)/2.
- P is Euclidean, so quadratic forms over P are classified by signature, as over ℝ, and the trace form has Witt index s over P.
- Every real-signature obstruction the project found is void there: S44.3, S45.1 (isotropy and sign lemmas), S46 Lemma C, the Hermite filter, S78.2, S79.3, and the real-reach walls of S83–S84.
- The price is degree: 9 becomes 18. The first instance is n = 10, r = 2, which is the open case **A_10 r = 2**.
- *(S91)* **The price is exact and cannot be avoided** (S91.3). Every real field F of degree m appears inside a field of degree 2m with r = 2, and nothing smaller works. So an induction on degree in this form meets the whole degree-m problem, in every signature, at degree 2m. Degrees 10–17 are purely primitive at r ≤ 2. Degree 18 contains every open nonic case, including the totally real ones. Real obstructions vanish on the degree-2m targets, but the totally real fields are not avoided.
- *(Dec 5)* **Real reach stops mattering when choosing rows.** Every toolkit row of unbounded degree except Engine S is a crossing of fewnomial curves (power laws, conics, Béziers, sextic graphs and their offsets), so its real reach is bounded independently of the degree (Khovanskii; a sketch from the Dec 5 notes, *unchecked*). At r ≤ 2 that costs nothing. Rows are then ranked only by the codimension and Kodaira class of their targets. This is one more reason (MS-2) is the right form to work in.

## 3. The crux: three walls

Once r ≤ 2 none of these walls involves reality. A proof of (MS) must break at least one of them.

- **W1 (codimension).** Every engine has a bounded number N of P-dials. Its Tschirnhaus target for a degree-n algebra therefore has codimension ≈ n − N, cut by equations whose degrees sum to ~n²/2. Such a target is of general type with covering gonality growing in n (S87.2–S87.3). Chains that kill power sums one at a time stall early: rational curves of degree e through a point of V_{k−1} = {p_1 = … = p_{k−1} = 0} exist only while e·k(k−1)/2 ≲ n(e + 1), i.e. up to k ~ √(2n), while the engines need k ≈ n − 5 (*unchecked* count; Route 1 checks it).
  - *(Dec 5) Confirmed independently* by the one-step catalogue of the Dec 5 notes (§7):
    - every operation has at most about 5 P-dials;
    - no one-step family contains all degree-n polynomials with e₁ = e₃ = 0 for unbounded n (dimension count). That is the family that would suffice by a Bring–Jerrard-type argument (Tr τ = Tr τ³ = 0 is a cubic cone, and a line over P meets it in a cubic).
    
    Engine S has the most dials of any family with all roots real (4). Its decic target is a 3-fold modulo symmetries, and that 3-fold is still of general type by the heuristic in (1a′).
- **W2 (rationality gap).** Targets with dense P-points (Fano or Calabi–Yau) arise only from rows whose shape dials must be rational, so a P-point closes K only if a shape invariant is rational (S76.4, S62–S63).
- **W3 (self-reduction).** Uniform constructions restate the problem over a function field (S89.4). The curve form via a map C → ℙ¹ lands on M_{d,A} for the fibre algebra A, which is the same problem in a new degree. *(Dec 5)* The notes' caution (ed(S_n) ≥ ⌊n/2⌋, Buhler–Reichstein, so no uniform one-step formula for n ≥ 10) is this wall again.

## 4. Routes

Each route names a mechanism, a first test that can fail, and a stop rule. The order is in §5.

### Route 1: induction on degree through (MS-2) (attacks W1)

**Mechanism.** Prove (MS-2) by induction on n. In the step for degree n, every polynomial of degree < n with ≤ 2 real roots is an admissible step. So towers whose steps have degree < n (each cut having few real points) are allowed, which replaces S52.1's budget of steps of degree ≤ 8.

**Tests.**
- **(1a″) First: rank the decic targets at r = 2** *(Dec 5; short, start of session 93)*. Under (MS-2), real-reach caps don't matter (§2). Rank the gap-free decic targets with real points at r = 2 by codimension in K, modulo each row's symmetry group:
  - H_A (row EQ, codimension 2);
  - V_C (row CQ, codimension 3);
  - Engine S (5, 1) (codimension 4, see (1a′));
  - degree-10 rows from the Dec 5 catalogue, if not already in the S71 census: power curve y = x⁵ × conic (support {0, 1, 2, 5, 6, 10}), and the offset of an affine y = x³ × a line (degree 4m − 2 = 10, which contains the ±d twin; check which real roots are read out).
  
  Run (1a) on the top entries.
- **(1a) Decics, r = 2 (A_10 r = 2).** Redo the decic chains with the step set "degree ≤ 9 with ≤ 3 real roots" and r = 2 real conditions:
  - S50.1: the conic chain to V_4;
  - S51.2: V_4 → V_5, the engine x^10 = quartic;
  - row CQ's V_C (S74.2, S83.1).
  
  In particular, study the locus swept by lines in V_4. On those lines p5 is a quintic, so a P-point on a P-line in V_4 closes the case. Find that locus's dimension, its real points at r = 2, and a source of P-points on it. The isotropy lemma allows real lines with p2, p4 ≡ 0 when s = 4. **Stop:** if every decic r = 2 shape needs a cut of degree ≥ 10, record the shapes and go to (1b).
  - *(S93, Dec 5)* **Done; the line mechanism fails for every decic.** With p3 ≡ 0 the space Π + Π² must be isotropic in K_0, whose Witt index is 4 already over ℂ (S93.1), so every line of V_4 is a Laurent line (Π ∩ Π² ≠ 0). A decic field has a P-line in V_4 only if r = 2 and K lies in an explicit 2-dial Laurent family, a subfamily of T1's own fields (S93.2). The sentence above about p2, p4 at s = 4 is true but irrelevant. The ranking (1a″) is S93.3: H_A, V_C, Engine S (5, 1), then codimension 5; the stop rule is met.
- **(1a′) Unitary Bring–Jerrard: Engine S (5, 1), capped at half a session** *(Dec 5; the notes' proposed next step, start of session 94)*.
  - **Target.** With ζ = (1 + iτ)/(1 − iτ) ∈ K(i), so N_{K(i)/K} ζ = 1 (S75.1's unitary torus T_K), τ ∈ K is good for Engine S (p, 1) iff Tr ζ^k = 0 for k = 1, …, p − 2 (complex conditions). The minimal polynomial of ζ over P(i) is then self-inversive with support {0, p − 1, p, p + 1, 2p}. For n = 10 this gives Z_K = {ζ ∈ T_K : Tr ζ = Tr ζ² = Tr ζ³ = 0}: 6 real conditions, dimension 4, and Y_K = Z_K/rotation is a 3-fold.
  - **Properties.** Every dial is in P, so there is no rationality gap. Real points exist at r = 2 (dominant q-term) and at r = 10. The conditions have the Bring–Jerrard degrees 1, 2, 3.
  - **Where it sits.** Modulo PGL₂(P) acting on τ it has codimension 4 in K, which is smaller than V_C (3) and H_A (2). Its only advantage is the low degrees. The notes' comparison ("a 4-dimensional variety instead of a curve") was made against trinomials. It does not apply here: this project already has larger gap-free decic targets.
  - **Kodaira class (heuristic, *unchecked*).**
    - Over ℂ, Z = {p_k(z) = p_k(1/z) = 0, k ≤ 3} ⊂ G_m^10.
    - Y_K lies in the closure of the graph of the standard Cremona map of ℙ⁹. That closure is the toric variety of the A_9 root polytope, which is reflexive, so −K = H1 + H2.
    - Adjunction gives **K_Y = 5(H1 + H2)**, so Y_K is of general type if its singularities are mild.
    - In general K_Y = ((p − 1)(p − 2)/2 − 1)(H1 + H2): Calabi–Yau at p = 3 (n = 6), general type from p = 4 on.
  - **Mechanism.** Use classical Bring–Jerrard over P(i), which is quadratically closed: take an isotropic P(i)-space for p2 inside {p1 = 0}, then a cubic on a line. The obstacle is the real structure z ↦ 1/z̄. It carries the z-side conditions p1, p2, p3 to conditions of degrees 9, 18, 27 in z (the Cremona map has degree 9), so linear algebra on one side does not control the other.
  - **Test.**
    - (i) Look for a positive-dimensional P-rational family in Y_K through a point on which the pull-back of the remaining conditions has degree ≤ 9 with ≤ 3 real roots (or degree ≤ 8). Candidates: rotation orbits, real scalings and translations of τ, and Hermitian-isotropic subspaces of K(i).
    - (ii) Check the Kodaira heuristic: singularities of Y at the toric boundary, or a plurigenus.
  - **Prediction: negative.** Along the one-parameter subgroups, S75.3 priced every pair of conditions at degree ≥ 15. S76.2 closed chains on the egg locus E_K, which has fewer conditions (K = O(10)).
  - **Stop:** when the cheapest pair of conditions costs degree ≥ 10 on every family tried. Record "Engine S (5, 1) has no chain" in the ledger as an instance of W1.
  - *(S94, Dec 5)* **Done; stop rule met, as predicted.** Z_K is exactly the target ([exact], S94.1). Rotation preserves all three conditions, so it absorbs nothing (the egg row's conditions were imaginary parts only). Hermitian-isotropic lines are rotation orbits. Modulo rotation the PGL2(P)-orbit of τ* is the plane ⟨1, τ*⟩, on which Tr ζ = 0 is the conformal-barycentre equation 10g(u) + 2iy g′(u) = 0: a degree-36 step, irreducible over ℚ, after which the family is exhausted (S94.2). "Engine S (5, 1) has no chain" is recorded (S94.3, ledger). Test (ii) was not run.
- **(1b) The general bound.** *(S93)* First proved piece: the coupled isotropy lemma S93.1 bounds P-linear first steps into power-sum targets (Π + … + Π^m isotropic in K_0); lines avoid Laurent degeneracy in V_4 only from degree 11 on. *(S94)* Canonical-class census (S94.4, *unchecked* singularities): the one-step bound cov.gon ≥ m + 2 reaches n for n = 11 and every n ≥ 13 on V_{n−4}, V_{n−5}, M_{n,K} and Engine S (p, 1), so at one level the induction cannot help there (W1 in gonality form). It fails exactly at n = 10 (V_5 and Y_K: 7, V_C: 9) and n = 12 (Engine S (6, 1): 11); the decic chains on those were closed by S93.2, S94.2 and S74/S84. Towers, non-uniruled bases and unbounded steps are not covered. For the degree-n targets (V_{n−4}, V_{n−5}, M_{n,A}, the trinomial locus, and *(Dec 5)* Z_K for Engine S), prove lower bounds on the degree of any first step to a P-dense base (covering gonality, as in S87.2). If every bound is ≥ n, the induction cannot help at one level. That is a decisive negative and must be **proved**, not only measured; W1 is then confirmed as the crux.
- **(1c) Graded algebras.** (MS-2) lets us choose the algebra. Kummer-type algebras A = E[θ]/(θ^N − β) carry P-linear subspaces on which every p_ℓ with N ∤ ℓ vanishes identically. Cuts along graded directions are binomials in t, i.e. radical steps of any degree. Decide whether a graded chain reaches an engine target, applying the S51 charpoly check at every endpoint.
  - *(S95, Dec 5)* **Done; negative.** Kummer descent (S95.2): in A = E[θ]/(θ^N − β), χ_{θe}(x) = χ_{βe^N}(x^N), and every unbounded engine descends to a step already on the list, so graded engine points of A are the problem for E again (W3 for graded algebras). The crossing rows add one derived family (odd tetranomials {0, a, (a + b)/2, b}), dominated by T1. p_N survives on every graded subspace, and weight orbits give one radical cut per torus (S95.3). **Chain-stall lemma (S95.4, *unchecked* singularities):** V_k has K = O(k(k + 1)/2 − n), so cuts of any degree along rational curves stall at V_{k₀+1}, k₀(k₀ + 1)/2 < n; T1 chains close exactly n ≤ 9, and degree 10 stalls at the Calabi–Yau V_4 (lines = Laurent, S93.2). Left open: rational curves of degree ≥ 2 on the rational-curve locus of V_4 for n = 10.

### Route 2: engines with unbounded dials — CLOSED by Arya's answer (Dec 1)

Arya's answer to the §6 questions (Dec 1, after the plan was written):
- **No catalogue curve family has unboundedly many free parameters with degree growing at most linearly.**
  - Cubic Béziers have Zariski closure an affine image of the nodal cubic y² = x²(x ± 1): 6 parameters whatever the control points.
  - Constructed points only select members of families of dimension M ≤ 6; ℚ-graphs have rational, not P, coefficients.
  - Offset towers are the only growing family: M_j ≤ 6 + 3j, but degree D_j = (j + 2)·2^j (measured j ≤ 3), so M ≈ 3·log₂ D.
  - power_law, sine and exp_two are fixed or rational-exponent families; restrict, arc_of_length and the bounding-box readouts don't change the Zariski closure.
- **No operation combines two curves into a curve.** Curves interact only through numbers (crossing coordinates, arc lengths, box readouts), which can feed later curves as control data.
- Arya's notes: crossing two curves gives a family of dimension ≤ M₁ + M₂ − 4 (rank 8 measured for two Béziers); line-crossing families are versal only when M − 2 = D, met only for D ≤ 4.

**Consequence:** W1 holds for the whole toolkit. Every single construction has boundedly many P-dials, and the only unbounded resource is **towers** (numbers feeding later constructions). So Routes 1 and 3, which are about towers, are the only ones that can break W1.

*(Dec 5)* **Independent confirmation.** The Dec 5 catalogue (§7) lists every one-step operation in `Pptc/Defs.lean` with its polynomial family. Unbounded degree comes only from power_law, exp_two, sine and offsets. Every family has a fixed number of dials (≤ about 5 P-dials); offset towers grow only like log of the degree. Engine S is the only family of unbounded degree with all roots real and ≥ 3 dials.

**Arya's caveat checked (rotations take integer degrees).** General P-linear maps are reachable from scale_x, scale_y (nonzero P factors) and rotation by 45°. With S(a) = R45·diag(a, 1/a)·R45⁻¹ = ½[[a + 1/a, a − 1/a], [a − 1/a, a + 1/a]] (entries in P), the word diag(x1, x2)·S(a)·diag(y1, y2)·S(b) equals the shear [[1, t], [0, 1]] with t = −(a² − b²)(a²b² − 1)/(a²(b² − 1)(b² + 1)) and explicit x1, x2, y1 (y2 free) [exact, `scripts/shear91.py`]. For b = 2 this reaches every t ≤ 3/5 (a = √A with 4A² + (15t − 17)A + 4 = 0, A > 0; P is Euclidean). Inverses give the rest, and conjugating by the 90° rotation gives lower shears. Shears and diagonals generate GL₂(P). Example checked: t = −1/2. This assumes negative scale factors are allowed; if they are not, the result holds for orientation-preserving maps, using the 180° rotation. So toolkit rule (1) (any P-affine map) stands.

### Route 3: break self-reduction with arithmetic (attacks W3; the Taylor-type core)

- **(3a) Literature, one session.** Is the iterated closure of ℚ under extensions of degree ≤ d known to be PAC or PRC for some d? If so, it nearly settles (MS). Also: Pop's proof that ℚ^{tr} is PRC; Pop's ℚ^{tr}(i) PAC; the Moret-Bailly and Rumely local–global principles for integral points; Fried–Jarden; the Bary-Soroker–Fehm survey; any work on points over fields generated by special polynomial families.
- **(3b) The loop as a theorem.** State and prove exactly which constructions restate the problem: uniform ones, and fibre algebras of maps from a curve. Then look for the escape: fibre algebras that are not generic, for example algebras with a large P-rational subalgebra, imprimitive ones, or graded ones as in (1c), on which M_{d,A} is easier.
  - *(S100, Dec 5)* **Scheduled for session 101 in two halves.** (i) Geometric: uniform constructions cannot dominate very general targets; make S96.4's expected-dimension count rigorous for bounded-depth towers over ℂ (the Hom scheme from an engine root curve to a fixed curve of genus ≥ 2, against the dial count). (ii) Group-theoretic: S100.3 (exotic simple groups enter only through special steps) and S100.4 (special-group curves of one-dial engines have genus 30 and 346). Together: any proof must use that targets are defined over number fields, and for exotic groups must pass through P-points of special covers.
  - *(S101, Dec 5)* **Done; closed. It cannot be proved as a theorem that bites.** The moduli-dimension form is proved (S101.1: bounded-data curve towers dominate only a locus of dimension ≤ dim B in M_g), but the frontier targets are twists of one ℚ-variety per degree, one point of moduli, so it is vacuous there (S101.2). The uniform form (generic root in the engine closure of P(a)) gives RD(n) ≤ N for steps with ≤ N dials, so it follows from the Farb–Wolfson conjecture RD(n) → ∞ and is otherwise a Hilbert-13 lower bound (S101.3); offset towers of growing depth escape it. Group half: every crossing row tested has generic group S_n, so S100.3 covers the step list except fact 6 and deep offset towers (S101.4).
- **(3c) Moret-Bailly with engine fibres.** In Moret-Bailly's argument, points come from fibres of a finite map over fields with prescribed splitting. Can the map be chosen per K so that the fibre is an engine member up to Tschirnhaus? Use the degree d and the ~d − g + 1 Riemann–Roch choices in the curve form. The dimension of the family of (map, fibre, generator) data grows with d (*unchecked*). Test whether the growth outpaces the degrees of the equations.
  - *(S96, Dec 5)* **Done; negative, as predicted.** The realisation variety of a fixed fibre algebra in |D| is a twist of Ĩ_D ⊂ C^d with K ≡ π*O(2g − 2) for every d: the growth of |D| ≅ ℙ^{d−g} is cancelled by its discriminant (degree 2d + 2g − 2), and every curve on it has genus ≥ g (S96.1, [exact] check in genus 2). Rational curves on the incidence lie in one engine target (Route 1) or are root curves of one-parameter engine families dominating C (S96.2). Pushing forward the engine-root pencil gives C a P-pencil of degree ≤ m, so x-degree m ≤ 8 adds nothing beyond fact 3 (S96.3); for m ≥ 9 the expected dimension of root curves dominating a fixed curve of genus ≥ 2 is ≤ −8 (S96.4, heuristic). Open check: gonality of the twisted trinomial curves C_E.

### Route 4: group-specific, PSL(2,8) (session 90; capped at 2 sessions)

- Real (2,2,2,3) families (genus-1 root curve, Galois closure of genus 43): construct one and test whether a toolkit row contains it.
- Equivariant maps from twisted representations, or from Prokhorov's SL(2,8)-threefold, into varieties of P-curve sources (lines and conics in L_135 or Y). Run a Molien count first, as in `inv90.py`.

*(S99, Dec 5)* **Done; closed, negative.** The (2,2,2,3) Hurwitz curve is ℙ¹_ℚ, so the real families form one ℚ-rational family; every member is a plane cubic E with f a cubic polynomial; an exact C_3-symmetric member over ℚ(√−3) anchors a continuation to real members with totally real fibres and monodromy PSL(2,8) (S99.1–S99.4). The Bézier × y = x³ row with X linear in t does not contain the family (S99.5). Containment would anyway only give P-points on twists of a non-rational surface (S99.6). The equivariant-map item was not run; S98.3 (exotic groups are absorbed by PRC) makes it low priority.

### Route 5: calibration by attempted disproof (one session)

For the purely algebraic closure (no exp, log or trig), look for an invariant preserved by every admissible step but violated by an explicit decic with 2 real roots. By landscape §3 it cannot be a real-root count. Candidates: ramification-based invariants, and resolvent-degree-type invariants relative to the closure. **Stop:** when no candidate survives facts 2, 3 and 7.

*(S98, Dec 5)* **Done; stop rule met.** Every candidate invariant is a subfield F = ℚbar^H (c ∈ H). Local invariants are void on fields containing L (trivial decomposition groups), as are archimedean (P Euclidean), height (2^{1/n} ∈ L) and cohomological ones (vcd ≤ 1) (S98.1). Composition-factor fields bound the degree-≤ 8 closure, but fact 2 forces all alternating groups, which makes them PRC, and PRC + fact 2 is real closed (S91.2), so they die (S98.2). Parameter, resolvent-degree and branch-count invariants are vacuous for individual fields (S98.4). **New equivalent form (S98.3): P real closed ⟺ P PRC ⟺ (MS-Sym): P absorbs the real roots of generic S_d polynomials (large d) over the number fields inside it.** A disproof must prove non-density of P-points on a curve of genus ≥ 6 with P-gonality ≥ 9; no technique for that is known over a non-finitely-generated field. Fact 2 meets PΓL(2,8), M_11 only finitely often per number field (genera 30, 777, S98.5).

### Route 6: arithmetic (Belyi-type) mechanisms (from session 100) — CLOSED (S104)

S100.2 sorted every mechanism of sessions 91–99: each was a bounded-dial step (W1) or a family or uniform construction (W3). The class not yet tried is mechanisms that use, essentially, that the target is defined over a number field, the way Belyi's theorem does (true over ℚbar, false for very general complex curves).

- **First test (session 103), from S100.4(a).** Does the special-group cover X_{E,PΓL(2,8)} of a multi-dial engine with totally real members contain a rational curve through a totally real point? Candidates: fact 7 in the (a, c)-plane, and the odd Engine S (5, q). Start from the curves in the dial plane where branch points collide, which lower the genus of the restricted cover (346 along a generic fact-7 pencil). Stop if every such curve has genus ≥ 2 on the restricted cover.
- **Payoff:** the first positive-dimensional family of totally real exotic nonic fields in P. This is calibration, not a closed cell: the rational PSL(2,8) cell needs every field.
- *(S103, Dec 6)* **First test done; negative.** Over any dial curve with family group A_9 or S_9, the PΓL(2,8) cover has no rational component (genus 1 only for one Belyi datum), so rational curves on X_{E,M} are PSL(2,8)-subfamilies of the engine (S103.1, exact). Fact 7 branches such families only at (0, ±1) and infinity; lines and the conics through both points fail; the expected dimension is negative in every degree (S103.2–S103.4). This is W1, not arithmetic. The stop rule was stated with genus; over P the right invariant is P-gonality ≤ 8 (fact 3), and for the genus-346 pencil cover it is open (S103.4).
- **Later:** Belyi maps of the target curves (S91.2's twisted trinomial curves are defined over number fields) and fibres of 3-point covers over P-points.
- *(S104, Dec 6)* **Done; Route 6 closed.** Belyi maps of target curves and fibres of 3-point covers are the curve form through a map C → ℙ¹ (W3); restated as: goal ⟺ every 3-point cover over a number field inside P is absorbed (S104.1). X_{PΓL(2,8)} along the fact-7 pencil has geometric gonality ≥ 14 for all but finitely many a (K_15 minor in the dual graph of the a → 0 degeneration; Baker specialization, treewidth ≤ gonality), so no fact-3 pencil makes it P-dense (S104.2). Point counts over F_q were not used: they bound only F_q-gonality.
- *(S105, Dec 6)* **Correction of the payoff.** For totally real engines every point of X_{E,M} over a P-dial value in the totally real region is already a P-point (the splitting field lies in P), so the "P-density" payoff of S103.4 and S104 (b) was automatic and empty. The exotic content is in ℚ-points and points of bounded degree: S104.2 with Frey's theorem gives finitely many points of degree ≤ 6 on each pencil curve X_a. The PSL(2,8)-subfamily mechanism of S103 keeps its payoff (ℚ-points of a rational curve over ℚ).

### Route 7: the rational exotic cell, one field at a time (from session 105; capped at two sessions)

After the session-105 progress check (fourth with no change, every route above closed), at the level of a necessary instance of the goal.
- **Target.** The first totally real PSL(2,8) or PΓL(2,8) nonic field over ℚ inside P. None is known. Every such field needs a special step whose exotic group is not already absorbed by its residue field (S100.3 read with S105.2).
- **Mechanisms.** (i) ℚ-points of the special covers X_{E,PΓL(2,8)} of the totally real engines (fact 7: a surface X_7; the odd Engine S (5, q): a 3-fold X_S) over the totally real region; (ii) PSL(2,8)-subfamilies of the odd Engine S (rational curves over ℚ in X_S; the defect-≥ 4 locus is the first computation, S103.5); (iii) points of degree ≤ 8 over ℚ on X_7 and X_S (residue fields in P by fact 3).
- **Payoff.** Calibration: a necessary instance of (RG_{PSL(2,8)}) over ℚ. A robust failure (a proof that a totally real engine has no exotic ℚ-points of some type) would be the first evidence on the disproof side.
- *(S105, Dec 6)* **First test: negative.** No member with group ⊆ PΓL(2,8) among 12,476,952 fact-7 members over ℚ (denominators ≤ 60), 936,000 each over ℚ(√2), ℚ(√5), or 1,748,960 odd Engine S (5, q) members (integer dials ≤ 15), apart from the a = 0 controls (D_9) and a Kummer family (order 54) (S105.3).
- **Second test (session 106).** The defect-≥ 4 locus of the odd Engine S (5, q) and whether a PSL(2,8)-subfamily passes through it; a small-height search for exotic points of degree 2 and 3. **Stop:** no subfamily and no exotic point of degree ≤ 3 at small height.

## 4b. Directions after the session-105 check (Dec 6, chosen by Arya)

After session 105 Arya asked why the plan listed no research directions, given that open problems underlie the whole project. Her reading is right. "Closed" in §4 means that a specific mechanism failed a specific test. Almost every closed route tried to reach a target by a few constructions with a bounded number of P-dials each, and those all met W1 or W3. That kind of attack is exhausted. **The open problems underneath are not**, and they have genuine lines of attack, mostly longer than one session. Arya asked (Dec 6) for the five directions below to become the main line, replacing Route 7 as the default. Each direction names its mechanism, a first test that can fail, a stop rule and a payoff, as in §4. A negative first test closes that mechanism, not the direction, unless the stop rule says so.

### Direction 1: the genus-one case (T), first at ℓ = 11 (main line, first) — STOP RULE MET AT ℓ = 11 (S106)

- **Problem.** (T): for every elliptic curve E over P, the real ℓ-torsion of E is P-rational. By S86.3, (T) makes every genus-one curve over P with a real point P-dense, the first new class of curves since genus ≤ 5 (S85.2). By S86.2, for ℓ ≥ 11 it is equivalent to: a real root of Φ_ℓ(X, j(E)) lies in P (degree ℓ + 1, two real roots, group PGL(2, ℓ) or PSL(2, ℓ)). This has exactly the shape the main induction needs (r = 2, S91.1), at degree 12.
- **Known structure (from S86.1, *unchecked* extension).** P(i) has no solvable extensions, so for ℓ ≤ 7 the image on E[ℓ^k] over P(i) is trivial for every k (the kernel of GL₂(ℤ/ℓ^k) → GL₂(F_ℓ) is an ℓ-group). Hence E(P) is a dense subgroup of E(ℝ) that contains all real ℓ^∞-torsion for ℓ ∈ {2, 3, 5, 7}. (T) at ℓ asks whether E(P) contains the real ℓ-torsion point of the identity component.
- **Test object.** E: y² = x³ + x + 1 at ℓ = 11 (S86.4): Φ_11(X, j(E)), degree 12, two real roots.
- **Mechanisms to test.**
  - (a) **Isogeny transport.** P-rationality of the real ℓ-torsion is an invariant of the P-isogeny class under isogenies of degree prime to ℓ, and E's real {2, 3, 5, 7}-isogeny graph lies over P (Φ_2, Φ_3, Φ_5, Φ_7 have degree ≤ 8). The curves in j(X_0(11)(P)) have P-rational real 11-isogenies, and X_0(11)(P) is dense in X_0(11)(ℝ) (X_0(11) is an elliptic curve over ℚ; points with x ∈ P need one square root). Test whether E's P-isogeny class can be forced to meet j(X_0(11)(P)), or prove that the meeting is the original problem (W3).
  - (b) **Degree-12 engine targets.** The field P(j′) has degree 12 and r = 2. Test it against the degree-12 targets that S94.4 left open: Engine S (6, q), where the one-step gonality bound fails (11 < 12).
  - (c) **Toolkit question (to Arya, not derived).** E(ℝ)⁰ is a circle, and its real ℓ-torsion is the ℓ-division of the real period. Is there a toolkit construction on a drawable genus-one curve (offsets of ellipses are genus one) that reads off the first-kind elliptic logarithm or inverts it? Arya allows arc-length tools when a construction needs them; this one would.
    - **Answered Dec 6 (Arya, from the repo):** forward yes, inverse no. The first-kind integral F(ψ | m) is P-constructible for P-constructible amplitude and modulus < 1 (`ellipticF_Pconstructible_of_pos`, `_of_mem_Icc` in `Pptc/Basic.lean`), and an ellipse offset carries the holomorphic differential (1/a)·F(ψ | 1 − b²/a²) (that a P-point of the offset gives a P-constructible ψ is the agent's own unchecked step). The inverse (`jacobiAm_Pconstructible`) is open: the amplitude is reachable only at dyadic multiples m·F(φ)/2ⁿ, sums and whole multiples of reachable arguments, because the only inverting operations (laying out an arc, the bounding box) invert arc lengths of drawable curves, and every drawable genus-one arc length carries a boundary term (ellipse offset: L = (4A²/3)·F + algebraic). The repo's open toolkit item that would give the inverse is a drawing route for z ↦ log z on a circle or a line (a pole-free curve such as cosh x = c·cos y; `notes/warp/FIRST-KIND-IDEAS.md` §6 item 1). That is a toolkit question and stays on Arya's side. **So (c) does not close (T) now; Direction 1 continues with (a) and (b).** The reachable amplitudes match E(P) ⊇ real 2^∞-torsion; in P the real ℓ^∞-torsion for ℓ ≤ 7 is also present (degree ≤ 8 steps, S86), so the first open level is ℓ = 11, where the target is Φ_11(X, j), degree 12 with 2 real roots (S86.2), not the degree-60 division polynomial.
- **Stop rule.** (a) reduces to the original problem and (b) has no mechanism ((c) is answered: no inverse in the toolkit yet): record ℓ = 11 as open, with the reduction, in the ledger.
- **Payoff.** ℓ = 11 is the first case of (T). A mechanism that works uniformly in ℓ closes genus one.
- *(S106, Dec 6)* **Done; stop rule met at ℓ = 11; ℓ = 11 recorded open with the reduction.**
  - (a) is W3: ℓ ∈ B(E) is invariant under prime-to-ℓ isogenies (S106.1).
  - New form: (T) at ℓ ⟺ the parabolic 3-point cover X_0(4ℓ) → X_0(4) ≅ ℙ¹_u is absorbed, with j(u) = 256(u² − 3)³/(u² − 4). The cover is branched only at u = ±2, ∞ with type (ℓ, 1); r = 2; root genus (ℓ − 3)/2 (S106.2).
  - (b): a one-step mechanism is a modular subfamily of an engine. 11-cycle germs exist only on the dial boundary of trinomials, fact 4, fact 7 (q = 1, 11) and Engine S (6, 5) (S106.3). Trinomials fail on the X_0(4) route, and fact 7 lines and conics fail except the X_0(2)-conic datum (undecided, expected dimension −5); higher degree is W1 (S106.4).
  - Open items: the X_0(2)-conic datum (root-pairing test) and the three-dial engines on the X_0(4) route. A uniform-in-ℓ mechanism would have to absorb X_0(4ℓ) → X_0(4) for all ℓ at once.

### Direction 2: Moret-Bailly with control of the Galois group — STOP RULE MET (S109)

- **Problem.** The goal is (MS-C) (S91.2). Moret-Bailly and Pop already give points over fields with one real place; what is missing is that the residue field lies in P (landscape §3, plan §1).
- **Object.** The incidence I_{C,n,m} = {(D, f) : D an effective divisor of degree n on C, f ∈ L(mH), the characteristic polynomial of f on D a trinomial up to an affine change}, with the algebra of D free to vary. **Correction to what was said in chat:** S96.2 did study this incidence, but only rational curves through *general* points (which reduce to engine root curves dominating C, with negative expected dimension, S96.4). Two things were not done:
  - (i) **The degenerate locus.** When D is the zero divisor of f, the characteristic polynomial is xⁿ (a trinomial with a = b = 0), so I has P-points for free there. Test whether I is smooth along that locus, and whether rational curves or low-degree P-pencils through degenerate points leave the locus with real points. This is the degenerate-then-deform pattern of S84.4, now with a free supply of P-points.
  - (ii) **The Kodaira dimension of I as m and n grow.** S96.1's K ≡ π*O(2g − 2) is for a fixed algebra. With the algebra free the dimension grows with the linear system; compute K_I and test whether I becomes rationally connected or Fano for large m.
- **Stop rule.** The degenerate locus is a component that no curve of low P-gonality leaves through real points, and K_I stays non-negative for every m, n tried.
- **Payoff.** The most direct attack on the full goal: points of every curve over fields controlled by trinomials.
- *(S109, Dec 6)* **Done; stop rule met (stronger form); Direction 2 closed as an attack through I.**
  - Structure (S109.1): I ⇢ 𝒢_C = (Cⁿ × Γ_n)/S_n with fibres G_m × 𝔸^{1 + ℓ − n}. Γ_n ⊂ ℙ^{n−2} (ordered trinomial roots) is a smooth complete intersection (2, …, n − 2), degree (n − 2)!, genus (n − 2)!(n² − 5n + 2)/4 + 1, and Γ_n → ℙ¹_w is a Belyi cover of signature (2, n − 1, n). 𝒢_C → ℙ¹_w has the Weil restrictions of C to trinomial algebras as fibres.
  - (ii) (S109.2): K_{𝒢_C} is ample with canonical singularities for g ≥ 2, n ≥ 5, independent of m. The m-growth is a vector bundle; the MRC quotient of I is 𝒢_C.
  - (i) (S109.3–S109.4): at reduced degenerate points I is (smooth) × (cone over Γ_{A_0}), multiplicity (n − 2)! [exact mod p at n = 5], and any formal arc out of it has a trinomial generator of A_0 as leading term (W3 at first order). Non-reduced points are smooth but étale-local (the same for every C); P-rational curves through them are S96.2 root curves along dial curves through (0, 0).
  - Survives: S96.2 root curves on 𝒢_C (S96.5 open check for C = C_E).

### Direction 3: the fibration method for the rational degree bound (Arya's near-term target)

- **Problem.** A ℚ-point u ∉ ℚ on the Fano 6-fold V_K closes the totally real nonic field K over ℚ (S63.3). For decics, the same holds with W_K (S63.4). There is no Brauer–Manin obstruction (S65.3), and V_K is locally soluble at every real place and unramified prime (S64). What is missing is an unconditional "Brauer–Manin is the only obstruction" statement, known so far only under Colliot-Thélène's conjecture (S65.4, not a milestone).
- **Tool.** The fibration method, unconditional over ℚ when the degenerate fibres lie over rational points: Harpaz–Skorobogatov–Wittenberg (2014) and Browning–Matthiesen–Skorobogatov (2014), using Green–Tao–Ziegler, with Harpaz–Wittenberg (2016) for the general framework. The exact hypotheses must be read before use; this plan cites them from memory.
- **First test.** A literature pass to pin the hypotheses down. Then a census of fibrations of V_K and W_K over ℙ¹ (or ℙ^k): pencils of hyperplane sections through ℚ-rational codimension-2 spaces, and projections from ℚ-rational linear spaces inside V_K, including the singular pairing lines of S65.1. For each, the generic fibre type (needed: a type with a known Hasse principle and weak approximation, such as quadrics, Severi–Brauer varieties, torsors under tori, or cubics in ≥ 9 variables by Hooley IV, S67.1) and where the degenerate fibres lie.
- **Stop rule.** No fibration in the census has generic fibres with a known Hasse principle.
- **Payoff.** Unconditional closure of totally real nonics over ℚ (with W_K, decics over ℚ): the rational degree bound, Arya's stated near-term target (Nov 21).
- *(S108, Dec 6)* **First test done; stop rule met for fibrations of V_K, W_K themselves.**
  - Literature (S108.1): every unconditional theorem (HSW 2014, BMS 2014, Matthiesen 2018, HW 2016, HWW 2022) needs f: X → ℙ¹ with rationally connected geometric generic fibre and BM-dense fibres; known for rank ≤ 2, rank 3 with quadratic splitting, non-split fibres over ℚ-points (over ℚ), one cubic point (over ℚ). The fibre hypothesis is BM-density, not HP + WA as written above.
  - Census (S108.2): V̄ is factorial with Pic ℤH and terminal. Hyperplane pencils have rank 0 (every hyperplane section is integral) but Calabi–Yau fibres; pencils in |dH| have fibres of general type; projections from pairing P⁴'s, singular lines and nodes give Calabi–Yau fibres, finite maps or birational maps. An RC fibration needs a maximal singularity (Noether–Fano).
  - Test (S108.3, [exact mod p]): no maximal singularity over the ordinary blow-ups of the 126 nodes (degrees ≤ 4; equality only for Tr(Ny²)^{n/2}) or of the singular lines (degrees ≤ 2).
  - Superrigidity (S108.4): general (3,5) Fano 6-folds are birationally superrigid (Pukhlikov 2001); V̄ is special and singular, not covered.
  - What survives: the fibration method on an auxiliary Y ⇢ V_A with an RC fibration and cubic-type fibres (the transfer problem of S67.3, S70). Open: weighted valuations over the nodes; superrigidity of V̄.
- *(Dec 6, after S108; discussion with Arya)* **Stop rule corrected.** "A known Hasse principle" was the wrong criterion (it defers to the literature). The right one: fibres whose Hasse principle is more approachable than V_K's own. The census still fails it. Hyperplane sections are the same cubic and quintic in 8 variables instead of 9, Calabi–Yau, where Brauer–Manin need not be the only obstruction (Poonen-type failures), so slicing makes the problem harder and recurses downward. Only rationally connected fibres give a gain, and S108.3–S108.4 suggest V_K has none.
- **Continuation (parked behind Directions 2, 4, 5; Arya, Dec 6: "whichever is more likely to reach a solution"):**
  - (a) **Direct attack:** the Hasse principle for V_K as the trace system Tr u = Tr u³ = Tr u⁵ = 0 on O_K, a twisted diagonal system (diagonal over K̄). Expected count in a box ~P, one power to spare (index-1 Fano), with a 1-dimensional singular locus (the pairing lines) in the way of Birch-type bounds. Beyond current circle-method technique; needs a new idea that uses the Weil-restriction structure (decoupling or efficient congruencing over K, or a descent).
  - (b) An auxiliary Y ⇢ V_A with an RC fibration and cubic-type fibres (norm tori of cubic extensions, index-3 Severi–Brauer varieties).
  - Why Direction 2 goes first: it attacks the full goal (MS-C) with a free supply of P-points at the degenerate locus, while (a) is a critical-margin analytic problem with no model case.

### Direction 4: the disproof side, through a model field — STOP RULE MET (S110)

- **Problem.** By S98, a disproof must show that P-points are not dense on some curve of P-gonality ≥ 9, and no soft invariant does it. No technique for non-density over a field like P is known. Developing one would settle the question either way.
- **Model question (first test).** Let T be the closure of ℚ under real roots of trinomials and of polynomials of degree ≤ 8 (facts 1–3, no fact 7). **Is 2cos(2π/23) in T?** It generates a totally real cyclic field of degree 11. In P it comes from fact 7 with a = 0 (S82.1, S97.2), but in T there is no Chebyshev step, and every trinomial step has at most three real roots. Test whether the action of complex conjugation on the Galois closures of trinomial towers gives an invariant that excludes totally real cyclic layers of prime degree ≥ 11, or find a tower that reaches them.
- **Stop rule.** A tower is found (no invariant at this level), or the bookkeeping reduces to Moret-Bailly-type statements already covered by S92.2.
- **Payoff.** Either the first proved separation of a field closed under trinomials from the real algebraic numbers (a template for non-density), or a proof that trinomials alone generate real cyclic layers, which bears on Arya's MathOverflow question.
- *(S110, Dec 6; pulled forward from 111 as the session-110 change of approach)* **Done; stop rule met (second clause).**
  - One-step lemma: a real cyclic field K of prime degree p ≥ 11 lies in T ⟺ some trinomial step F → F(α) has K ⊄ F and KF ⊂ F(α) (S110.2(a)).
  - Parity lemma (the conjugation half of Hölder's proof): complex conjugation preserves the d blocks of F(α) over a real Galois layer of degree d, so a step with fewer than d real roots needs even block size; for trinomials n ≡ 0 mod 2p and both real roots lie in one block (S110.2(b), (c)). Block size 2 forces the kernel to contain the augmentation submodule of F_2[C_p].
  - So 2cos(2π/23) ∈ T ⟺ a T-point (over a real F ⊂ T, K ⊄ F, off the discriminant) on a block curve Z_{K,m}, m even: the twist of Γ_n/(S_m)^p, geometrically integral with smooth real points, genus ≈ 1.05·10¹⁷ for m = 2 [exact]. If T is PRC the answer is yes; a no needs a non-density theorem (S110.2(e)).
  - The rigidity half of Hölder's proof (subfields of radical extensions are radical) has no trinomial analogue: x⁶ + 49x − 49 has group C_2 ≀ C_3 and carries ℚ(2cos 2π/7) with block size 2 [exact]; Y_cyc(3, 2) has genus 0 (S110.3). At p = 5 the carrying curve has genus 2641 and a box search over ℚ found nothing (S110.4).
  - Remark for P: an exotic real Galois S-layer can enter through a trinomial step only in degree n ≡ 0 mod 2|S| (1008 for PSL(2,8)); fact 7 and Engine S steps are not constrained by parity.
  - Outside input proposed: the model question as a short MathOverflow companion post (Start here §7).

### Direction 5: offset towers of growing depth — STOP RULE MET (S111)

- **Problem.** The only toolkit resource with unboundedly many dials (Route 2: M_j ≤ 6 + 3j at degree (j + 2)·2^j). Open since S101.3: deep offset towers escape both the uniform form of W3 and the composition-factor check (S101.4 covered single offsets only).
- **First test.** For depth j = 2, 3: the generic Galois group of the readout polynomials, and whether special families exist inside them (imprimitive or exotic monodromy). Then the true number of independent P-dials against Arya's measured bound.
- **Stop rule.** Generic group S_{D_j}, no special families, and the dial count as measured: W1 is then confirmed for towers too, and recorded.
- **Payoff.** The only escape from W1 that the toolkit offers.
- *(S111, Dec 7)* **Done; stop rule met. W1 is confirmed for towers.**
  - Metric normal form: a tower read by a line is E = c + ℓ′·c(t) + Σ_k δ_k ℓ′·G_k^{−1}Jc′/√(c′ᵀG_kc′), an order-free sum of single offsets of the base in j metrics; every metric choice is a tower (S111.1, [exact]). This is Theorem R of G1a.3 in the readout parameter.
  - The readout field is the residue field of a closed point of D_j, the fibre product of the j square-root covers (genus (j − 2)2^{j−1} + 1 for the parabola, (j − 1)2^j + 1 for a cubic Bézier); degree (j + 2)2^j or (3 + 2j)2^j.
  - Generic group S_D (uniform position for a fixed tower; exact at D = 16, 40, 28, 72) (S111.2). Dial count 3j + 2 in ℙ^D and 3j modulo Möbius (parabola), 3j + 4 and 3j + 2 (cubic Bézier), within Arya's 6 + 3j (S111.3, [exact]).
  - Natural special families: symmetric towers (blocks of size 2 over S_{D/2}), axis pencils (degree drop), similarity layers (collapse); nothing exotic (S111.4).
  - Square-class reduction: a tower step brings in only P(u), the field of a square-closed sub-tower zero; for degree ≥ 10 this needs points on genus-one layer curves, and a generic relation needs depth n − 2 (genus 321 at n = 9). Per target: a P-point on the twisted n-point cover of the tower dial space (W3 shape) (S111.5).

## 4c. Main line from session 112: G1, genus one over P (multi-session; Dec 7, Arya)

After session 111 all five directions of §4b had met their stop rules in their first session, four at W3 and one at W1. Arya: stop limiting the work to what fits in one session. **The main line is now one hard problem, attacked over many sessions: (G1) every real genus-one curve over P has a P-point.** It is the first open genus of (MS-C) (genus 0, 2–5 and non-bielliptic 6 are done, S85.2), it follows from (T) (real ℓ-torsion for ℓ ≥ 11, S86.3), and it is the obstacle the tower direction hit (S111.5).

- **Phases:** A (exact frame: the converse of S86.3, targeted literature, the two minimal instances of (T)_11); B (ℓ = 11 head-on: subgroup lattice and tower shapes, the matching problem with special engine loci, a per-curve construction for y² = x³ + x + 1, Hecke and CM structure on X_0(44)); C (uniformity in ℓ).
- **Milestones:** M-A ((G1) ⟺ (T) exactly, or the gap described); M-B1 ((T)_11 for the test curve, or a proof that towers of the listed shapes over bounded-degree number fields cannot reach it); M-B2 ((T)_11 for all E); M-C ((G1)).
- **Rules:** no one-session stop rules; each session resumes from the working notes' State section and updates it; checkpoints every four sessions (first at 115); audits run in parallel by a background agent.
- **Working notes:** `claude/Main line G1 - genus one (working notes).md`.
- **Parked behind the line:** S106 leftovers (X_0(2)-conic datum, three-dial engines on the X_0(4) route; they belong to Phase B2), Direction 3 continuation (a), Route 7. Alternatives Arya can switch to: the model question 2cos(2π/23) ∈ T (§4b Direction 4) or the rational degree bound over ℚ (Direction 3).

### Route 7 (session 105): parked

Route 7's calibration stays available but is no longer the default. Its first test was negative (S105.3). It is the natural continuation if Direction 3 succeeds over ℚ, since both concern exotic fields over ℚ.

## 5. Order, milestones, stop rules

| Session | Work |
| --- | --- |
| 91 | **Done Dec 5** (S91.1–S91.6). **Phase 0.** Full proofs of (MS-2) and (MS-C) into the ledger; they become the frontier statement in Start here §3. *(Dec 5)* Add Engine S (T7, five-term, with the odd-degree remark of §2) to the step list in Start here §2 and the ledger inputs. Route 3a literature if time remains. |
| 92 | Scheduled audit (ledger queue item 1, S81.1). |
| 93 | **Done Dec 5** (S93.1–S93.4). Route 1: (1a″) ranking of decic targets at r = 2 (short), then (1a) on the top entries. Lines in V_4 are Laurent lines; the V_4 → V_5 chain reaches only a 2-dial subfamily of T1; stop rule met. |
| 94 | **Done Dec 5** (S94.1–S94.5). Route 1: (1a′) Engine S (5, 1) has no chain (affine plane: degree 36, then exhausted); (1b) canonical-class census (bound ≥ n except at n = 10 and Engine S at 12). |
| 95 | **Done Dec 5** (S95.1–S95.5). Progress check (frontier changed in form only; table unchanged since S51). (1c): Kummer descent restates the problem for the base; weight tori give one radical cut each; chain-stall lemma (T1 chains close exactly n ≤ 9). Route 1 closed except rational curves of degree ≥ 2 on the Calabi–Yau V_4 (n = 10). |
| 96 | **Done Dec 5** (S96.1–S96.5). Route 3c closed, negative: the Moret-Bailly freedom is cancelled by the discriminant (K ≡ π*O(2g − 2) for every d); rational curves on the incidence are Route 1 or engine root curves dominating C, which add nothing for x-degree ≤ 8 and have negative expected dimension for x-degree ≥ 9. |
| 97 | **Done Dec 5** (S97.1–S97.4). Audit of S82.1 by a fresh agent: confirmed (minor gaps only); real solvable layers need only facts 1, 2 (D = 2), 7. |
| 98 | **Done Dec 5** (S98.1–S98.6). Route 5 closed: no soft invariant survives fact 2; P real closed ⟺ PRC ⟺ (MS-Sym); a disproof must be a non-density theorem for P-points on a curve. |
| 99 | **Done Dec 5** (S99.1–S99.6). Route 4 closed, negative: the real (2,2,2,3) PSL(2,8) family exists and is ℚ-rational, explicit; not in the Bézier × y = x³ row with X linear in t; containment would not close (RG_{PSL(2,8)}). |
| 100 | **Done Dec 5** (S100.1–S100.5). Progress check: no change (form only since S95; table since S51). Composition-factor lemma S100.3; X_{PΓL(2,8)} of genus 346 along the fact-7 pencil (S100.4); change of approach (S100.5). |
| 101 | **Done Dec 5** (S101.1–S101.5). Route 3b closed: dominated-locus theorem (vacuous on the isotrivial frontier); uniform form conditional on RD(n) → ∞; crossing rows have generic group S_n. |
| 102 | **Done Dec 6** (S102.1–S102.4): audit of S43.1, gap (fact 7 covers only roots in [−1, 1]), corrected to S43.1′; nothing open changes (r ≥ 5). |
| 103 | **Done Dec 6** (S103.1–S103.5). Route 6 first test, negative: rational curves on special covers need PSL(2,8)-subfamilies (exact); none for fact 7 in low degree, negative expected dimension. |
| 104 | **Done Dec 6** (S104.1–S104.3). Route 6 closed: Belyi items are W3; X_{PΓL(2,8)} along the fact-7 pencil has geometric gonality ≥ 14 for all but finitely many a. |
| 105 | **Done Dec 6** (S105.1–S105.4). Progress check: no change for the fourth time; every route closed. Special covers of totally real engines are trivially P-dense (S105.2), so the S103.4/S104 payoff is restated as ℚ-points; Route 7 first test negative (S105.3); change of approach, options A–D. |
| 106 | **Done Dec 6** (S106.1–S106.5). Direction 1 at ℓ = 11: isogeny transport W3; (T) at ℓ ⟺ X_0(4ℓ) → X_0(4) absorbed; modular subfamilies only on the boundary of five degree-12 engines; trinomials and fact-7 lines and conics fail (one conic datum undecided); stop rule met. |
| 107 | Scheduled audit (ledger queue item 4: S91.1–S91.3, S92.2). |
| 108 | **Done Dec 6** (S108.1–S108.5). **Direction 3**: unconditional fibration theorems need an RC fibration; V_A has hyperplane pencils of rank 0 with Calabi–Yau fibres, and no maximal singularity at the singular strata in low degree; general (3,5) Fano 6-folds are superrigid; stop rule met for fibrations of V_K, W_K themselves. |
| 109 | **Done Dec 6** (S109.1–S109.5). **Direction 2**: I_{C,n,m} is a rational-fibre bundle over 𝒢_C = (Cⁿ × Γ_n)/S_n, K ample for g ≥ 2 and every m; the degenerate locus is a cone vertex over Γ_{A_0}; stop rule met. |
| 110 | **Done Dec 6** (S110.1–S110.5). Progress check: no change for the fifth time; Directions 1–3 each met their stop rule in one session at W3. Change of approach: **Direction 4** done early: one-step and parity lemmas, 2cos(2π/23) ∈ T ⟺ a T-point on a block curve Z_{K,m} (genus ≈ 10¹⁷); Hölder's rigidity fails for trinomials (x⁶ + 49x − 49 carries ℚ(2cos 2π/7)); stop rule met. |
| 111 | **Done Dec 7** (S111.1–S111.6). **Direction 5**: towers read by a line are order-free sums of single offsets in j metrics; readout = point of D_j; generic group S_D; dial count 3j (parabola) or 3j + 2 (cubic Bézier) modulo Möbius; nothing exotic; square-class reduction; stop rule met (W1 for towers). All five directions met their stop rules. |
| 112 | **Main line G1, Phase A** (A1 converse of S86.3; A3 minimal instances of (T)_11); the S48.1 + S48.2 audit in parallel by a background agent. |
| 113 | Main line G1: Phase A continued (A2 literature), then Phase B1. |
| 114 | Main line G1: Phase B (B1–B3). |
| 115 | Main line G1: first checkpoint (milestones M-A, M-B1), then continue. |
| later | Main line G1 until a checkpoint or Arya changes it. Parked: S106 leftovers (inside B2), Direction 3 continuation (a), Route 7. |

**Milestones:**
- **M1:** (MS-2) for n = 10, which closes A_10 r = 2. This would be the first open case closed since S48.
- **M2:** an induction step that reduces (MS-2) to a fixed finite set of degrees. *(S91.3: equivalent to the classical M2, over all signatures, up to a factor 2 in degree.)*
- **M3:** (MS).

**Negative results that count:**
- a proof that Route 1 fails at one level (W1 confirmed);
- a theorem describing the self-reduction loop (W3 confirmed);
- *(Dec 5)* "Engine S (5, 1) has no chain" from (1a′), as an instance of W1.

Each narrows the crux; record them in the ledger.

## 6. Questions for Arya

- *(Dec 6, Direction 1(c); answered the same day: forward yes, inverse open, see §4b Direction 1)* Is there a toolkit construction on a drawable genus-one curve (for example an offset of an ellipse) that reads off the first-kind elliptic logarithm of a point, or inverts it (traces to the point with a given first-kind parameter)? It would give the ℓ-division of the real period, which is exactly the real ℓ-torsion that (T) needs.
- Answered Dec 1 (Route 2 closed; see Route 2).
- *(Dec 5)* **Rational degree bound.** The Dec 5 notes call 9 the current rational bound and treat decics (p = 5) as the next case. Our open-case table has **totally real rational nonics still open** (groups PSL(2,8), PΓL(2,8), A_9, S_9); T0 closes only nonics with a nonreal root. Does your collaborator have a closure for totally real rational nonics? If so, what does it use? The answer changes Start here §3 and whether n = 10 or n = 9 is the next rational target.

## 7. Dec 5 inputs: three notes on one-step operations (assessment)

The notes came from a parallel thread. That thread was working with trinomials, where the cap of 3 real roots forced a reduction through a high-genus (genus-106) curve. Note 1 asked for one-step operations with many real roots and more than one parameter. Note 2 catalogued the operations of `Pptc/Defs.lean`. Note 3 drew conclusions. Their statements, set against this project's record:

| Statement in the notes | Status here | Effect on this plan |
| --- | --- | --- |
| The 3-real-root cap of trinomials is the obstruction; it disappears for the toolkit | This project never had that obstruction: fact 7 reaches every signature (S43.1), and §1 already excludes real-root counts as obstructions | None |
| Toolkit reaches totally real S_{2p} numbers via Engine S | Known (T7, Theorem C1; S43.1 for fact 7) | None |
| Catalogue of one-step families: degrees, dials, real reach, which roots are readable (note 2's table) | Consistent with Route 2's closure; the Khovanskii bound for families 3–6 is their *unchecked* sketch | Supports (MS-2); a few degree-10 rows feed (1a″) |
| No one-step family contains {e₁ = e₃ = 0} for unbounded n (dimension count) | Agrees with W1 | Noted under W1 |
| Engine S is the only all-real family with ≥ 3 dials | Agrees (T7, C1.md) | Engine S added to the step list (ii) |
| Unit-circle Bring–Jerrard: a 4-dimensional solution set instead of a curve is "real progress" | The torus form is S75.1. Here the comparison is with V_C and H_A, which are larger. Y_K is probably of general type (K_Y = 5(H1 + H2), heuristic) | One capped test, (1a′); predicted negative |
| No uniform formula for n ≥ 10 (Buhler–Reichstein) | Same as W3 / S89.4 | None |
| Odd degrees via a root at θ = π: can all roots stay real? | Yes (short argument in §2 (ii)) | Closed |
| "Rational bound is 9; p = 5 is the first case beyond it" | Conflicts with our table (totally real rational nonics open) | Question in §6 |
