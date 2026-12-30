## 4b. Directions after the session-105 check (Dec 6, chosen by Arya)

After session 105 Arya asked why the plan listed no research directions, given that open problems underlie the whole project. Her reading is right. "Closed" in §4 means that a specific mechanism failed a specific test. Almost every closed route tried to reach a target by a few constructions with a bounded number of P-dials each, and those all met W1 or W3. That kind of attack is exhausted. **The open problems underneath are not**, and they have genuine lines of attack, mostly longer than one session. Arya asked (Dec 6) for the five directions below to become the main line, replacing Route 7 as the default. Each direction names its mechanism, a first test that can fail, a stop rule and a payoff, as in §4. A negative first test closes that mechanism, not the direction, unless the stop rule says so.

### Direction 1: the genus-one case (T), first at ℓ = 11 (main line, first)

- **Problem.** (T): for every elliptic curve E over P, the real ℓ-torsion of E is P-rational. By S86.3, (T) makes every genus-one curve over P with a real point P-dense, the first new class of curves since genus ≤ 5 (S85.2). By S86.2, for ℓ ≥ 11 it is equivalent to: a real root of Φ_ℓ(X, j(E)) lies in P (degree ℓ + 1, two real roots, group PGL(2, ℓ) or PSL(2, ℓ)). This has exactly the shape the main induction needs (r = 2, S91.1), at degree 12.
- **Known structure (from S86.1, *unchecked* extension).** P(i) has no solvable extensions, so for ℓ ≤ 7 the image on E[ℓ^k] over P(i) is trivial for every k (the kernel of GL₂(ℤ/ℓ^k) → GL₂(F_ℓ) is an ℓ-group). Hence E(P) is a dense subgroup of E(ℝ) that contains all real ℓ^∞-torsion for ℓ ∈ {2, 3, 5, 7}. (T) at ℓ asks whether E(P) contains the real ℓ-torsion point of the identity component.
- **Test object.** E: y² = x³ + x + 1 at ℓ = 11 (S86.4): Φ_11(X, j(E)), degree 12, two real roots.
- **Mechanisms to test.**
  - (a) **Isogeny transport.** P-rationality of the real ℓ-torsion is an invariant of the P-isogeny class under isogenies of degree prime to ℓ, and E's real {2, 3, 5, 7}-isogeny graph lies over P (Φ_2, Φ_3, Φ_5, Φ_7 have degree ≤ 8). The curves in j(X_0(11)(P)) have P-rational real 11-isogenies, and X_0(11)(P) is dense in X_0(11)(ℝ) (X_0(11) is an elliptic curve over ℚ; points with x ∈ P need one square root). Test whether E's P-isogeny class can be forced to meet j(X_0(11)(P)), or prove that the meeting is the original problem (W3).
  - (b) **Degree-12 engine targets.** The field P(j′) has degree 12 and r = 2. Test it against the degree-12 targets that S94.4 left open: Engine S (6, q), where the one-step gonality bound fails (11 < 12).
  - (c) **Toolkit question (to Arya, not derived).** E(ℝ)⁰ is a circle, and its real ℓ-torsion is the ℓ-division of the real period. Is there a toolkit construction on a drawable genus-one curve (offsets of ellipses are genus one) that reads off the first-kind elliptic logarithm or inverts it? Arya allows arc-length tools when a construction needs them; this one would.
- **Stop rule.** (a) reduces to the original problem and (b) has no mechanism, with (c) answered no: record ℓ = 11 as open, with the reduction, in the ledger.
- **Payoff.** ℓ = 11 is the first case of (T). A mechanism that works uniformly in ℓ closes genus one.

### Direction 2: Moret-Bailly with control of the Galois group

- **Problem.** The goal is (MS-C) (S91.2). Moret-Bailly and Pop already give points over fields with one real place; what is missing is that the residue field lies in P (landscape §3, plan §1).
- **Object.** The incidence I_{C,n,m} = {(D, f) : D an effective divisor of degree n on C, f ∈ L(mH), the characteristic polynomial of f on D a trinomial up to an affine change}, with the algebra of D free to vary. **Correction to what was said in chat:** S96.2 did study this incidence, but only rational curves through *general* points (which reduce to engine root curves dominating C, with negative expected dimension, S96.4). Two things were not done:
  - (i) **The degenerate locus.** When D is the zero divisor of f, the characteristic polynomial is xⁿ (a trinomial with a = b = 0), so I has P-points for free there. Test whether I is smooth along that locus, and whether rational curves or low-degree P-pencils through degenerate points leave the locus with real points. This is the degenerate-then-deform pattern of S84.4, now with a free supply of P-points.
  - (ii) **The Kodaira dimension of I as m and n grow.** S96.1's K ≡ π*O(2g − 2) is for a fixed algebra. With the algebra free the dimension grows with the linear system; compute K_I and test whether I becomes rationally connected or Fano for large m.
- **Stop rule.** The degenerate locus is a component that no curve of low P-gonality leaves through real points, and K_I stays non-negative for every m, n tried.
- **Payoff.** The most direct attack on the full goal: points of every curve over fields controlled by trinomials.

### Direction 3: the fibration method for the rational degree bound (Arya's near-term target)

- **Problem.** A ℚ-point u ∉ ℚ on the Fano 6-fold V_K closes the totally real nonic field K over ℚ (S63.3). For decics, the same holds with W_K (S63.4). There is no Brauer–Manin obstruction (S65.3), and V_K is locally soluble at every real place and unramified prime (S64). What is missing is an unconditional "Brauer–Manin is the only obstruction" statement, known so far only under Colliot-Thélène's conjecture (S65.4, not a milestone).
- **Tool.** The fibration method, unconditional over ℚ when the degenerate fibres lie over rational points: Harpaz–Skorobogatov–Wittenberg (2014) and Browning–Matthiesen–Skorobogatov (2014), using Green–Tao–Ziegler, with Harpaz–Wittenberg (2016) for the general framework. The exact hypotheses must be read before use; this plan cites them from memory.
- **First test.** A literature pass to pin the hypotheses down. Then a census of fibrations of V_K and W_K over ℙ¹ (or ℙ^k): pencils of hyperplane sections through ℚ-rational codimension-2 spaces, and projections from ℚ-rational linear spaces inside V_K, including the singular pairing lines of S65.1. For each, the generic fibre type (needed: a type with a known Hasse principle and weak approximation, such as quadrics, Severi–Brauer varieties, torsors under tori, or cubics in ≥ 9 variables by Hooley IV, S67.1) and where the degenerate fibres lie.
- **Stop rule.** No fibration in the census has generic fibres with a known Hasse principle.
- **Payoff.** Unconditional closure of totally real nonics over ℚ (with W_K, decics over ℚ): the rational degree bound, Arya's stated near-term target (Nov 21).

### Direction 4: the disproof side, through a model field

- **Problem.** By S98, a disproof must show that P-points are not dense on some curve of P-gonality ≥ 9, and no soft invariant does it. No technique for non-density over a field like P is known. Developing one would settle the question either way.
- **Model question (first test).** Let T be the closure of ℚ under real roots of trinomials and of polynomials of degree ≤ 8 (facts 1–3, no fact 7). **Is 2cos(2π/23) in T?** It generates a totally real cyclic field of degree 11. In P it comes from fact 7 with a = 0 (S82.1, S97.2), but in T there is no Chebyshev step, and every trinomial step has at most three real roots. Test whether the action of complex conjugation on the Galois closures of trinomial towers gives an invariant that excludes totally real cyclic layers of prime degree ≥ 11, or find a tower that reaches them.
- **Stop rule.** A tower is found (no invariant at this level), or the bookkeeping reduces to Moret-Bailly-type statements already covered by S92.2.
- **Payoff.** Either the first proved separation of a field closed under trinomials from the real algebraic numbers (a template for non-density), or a proof that trinomials alone generate real cyclic layers, which bears on Arya's MathOverflow question.

### Direction 5: offset towers of growing depth

- **Problem.** The only toolkit resource with unboundedly many dials (Route 2: M_j ≤ 6 + 3j at degree (j + 2)·2^j). Open since S101.3: deep offset towers escape both the uniform form of W3 and the composition-factor check (S101.4 covered single offsets only).
- **First test.** For depth j = 2, 3: the generic Galois group of the readout polynomials, and whether special families exist inside them (imprimitive or exotic monodromy). Then the true number of independent P-dials against Arya's measured bound.
- **Stop rule.** Generic group S_{D_j}, no special families, and the dial count as measured: W1 is then confirmed for towers too, and recorded.
- **Payoff.** The only escape from W1 that the toolkit offers.

### Route 7 (session 105): parked

Route 7's calibration stays available but is no longer the default. Its first test was negative (S105.3). It is the natural continuation if Direction 3 succeeds over ℚ, since both concern exotic fields over ℚ.

