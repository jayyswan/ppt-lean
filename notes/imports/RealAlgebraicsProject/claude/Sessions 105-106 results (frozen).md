# Sessions 105–106 results (frozen)

Frozen Dec 6, 2026, at the end of session 106: the full Sections 0cd and 0ce of `claude/Condensed summary - plan and progress.md` (labels S105.1 … S106.5: the session-105 progress check, the special-cover correction and the Route 7 first test; research plan §4b Direction 1, the genus-one case (T) at ℓ = 11: isogeny transport, the X_0(4ℓ) → X_0(4) form of (T), the local census of degree-12 engines and the modular-subfamily tests). Read only; the condensed summary (one line per session in its Section 0, rows in Section 3), `claude/Claims ledger.md` and `claude/Start here.md` are the living record. Status tags as in the summary.

## 0cd. Session 105 (Dec 6): progress check, the fourth with no change; points of special covers of totally real engines are trivially P-points, so the P-density payoff of S103.4 and S104 is vacuous; Route 7 first test (no exotic member of small height over ℚ); change of approach

**Progress check: no change.** The open-case table is unchanged since S51. The frontier changed in form only since S100: S102.1 corrected S43.1 to S43.1′ (nothing open moved, S102.2) and S104.1 restated the goal for 3-point covers. This is the fourth check in a row with no closed case (S90, S95, S100, S105), and every route of the research plan is now closed (1, 2, 3a–3c, 4, 5, 6). By the operating rule this session proposes a change of approach (S105.4). Before that it checks the payoff that Routes 4 and 6 were aimed at (S105.2), which turns out to be automatic, and runs the cheapest test of the corrected payoff (S105.3).

**S105.1 (progress check).** [decision]
- Frontier statement: as in S100, plus the S43.1′ correction and the dessin form (form only).
- Open-case table: unchanged since S51 (nonics over P: A_9 r = 5, S_9 r = 7, A_9 r = 9, PSL(2,8) r = 9; decics over P: all; nonics over ℚ: totally real PSL(2,8), PΓL(2,8), A_9, S_9; decics over ℚ: open).
- Routes closed since S100: 3b (S101), 6 (S104). Remaining open items from earlier sessions: offset towers of growing depth, the defect-≥ 4 locus of the odd Engine S (5, q), covering gonality of multi-dial special covers.

**S105.2 (points of special covers of totally real engines are P-points; correction of the S103.4/S104 payoff).** *unchecked* (short) + [exact] control (`triv105.gp`).
- **Claim.** Let E be an engine of degree n whose real roots in a readout range R are absorbed by P (fact 7: R = [−1, 1]; Engine S: every real θ). Let d be a dial point in P whose fibre f_d has all n roots real, with at least n − 4 of them in R (for fact 7 with n = 9: at least five roots in [−1, 1]; the remaining ≤ 4 roots are then in P by fact 3). Then the splitting field Ω_d of f_d over ℚ(d) lies in P. Every point of the special cover X_{E,M} over d (any M ⊂ S_n) has as residue field the fixed field of a coset stabiliser, a subfield of Ω_d, so it is a P-point.
- **Consequence.** X_{E,M}(P) is dense in the part of X_{E,M}(ℝ) over the totally real region, with no map of degree ≤ 8 needed. In particular X_a = X_{PΓL(2,8)} along the fact-7 pencil (genus 346, S100.4) is P-dense over the totally real c-interval.
- **Control** [exact]. T_9 + x/3 + 1/5 has group S_9 and nine roots in (−1, 1). Its splitting field Ω lies in P. Over F = Ω^{PΓL(2,8)} ⊂ P it is a totally real PΓL(2,8)-nonic, and Ω/Ω^{PSL(2,8)} is a real Galois PSL(2,8)-extension inside P. Such relative extensions are therefore abundant and carry no exotic information over ℚ (Gal(Ω/ℚ) = S_9 has composition factors A_9 and C_2 only).
- **What this corrects.**
  - The payoff stated for S104's mechanism (b) ("a P-map of degree ≤ 8 from X_a would make P-points dense and give infinitely many real PΓL(2,8)-nonics in P") and S103.4's remark "P-density is about P-gonality, not genus" are vacuous as stated: the density holds anyway, and the PΓL(2,8)-nonics it gives are fibres over residue fields that already contain the coset structure.
  - The mathematics of S103.1–S103.3 and S104.2 stands; only the reading changes. The exotic content of a point x of X_M is relative to its residue field κ(x): it matters when κ(x) is small compared with the coset field, the clean cases being ℚ-points and points of bounded degree over ℚ.
  - For PSL(2,8)-subfamilies Γ ≅ ℙ¹ over ℚ (S103.1), the ℚ-points of Γ give nonics over ℚ with group ⊆ PΓL(2,8), so S103's mechanism keeps a genuine payoff; it was S104's that lost it.
- **S104.2 reread** (*unchecked*, standard). X_a has gonality ≥ 14 over every field for a ∈ ℚ outside a finite set. By Frey's theorem (Israel J. Math. 85, 1994: infinitely many points of degree ≤ d over a number field give a map of degree ≤ 2d to ℙ¹ over it), X_a has only finitely many points of degree ≤ 6 over ℚ. So for each such a only finitely many fact-7 members T_9 + aT_q + c, c in a number field of degree ≤ 6, have group ⊆ PΓL(2,8) over ℚ(c) through a point of that degree. This is the useful content of S104.2.

**S105.3 (Route 7, first test: no exotic member of small height over ℚ).** [exact] (Frobenius filter mod 25 primes, `polgalois` on survivors; `srch105.gp`, `srchQ105.gp`, `srchS105.gp`).
- **Mechanism named.** A ℚ-point of the special cover X_{E,PΓL(2,8)} of a totally real engine over its totally real region. Its fibre is a totally real nonic over ℚ with group PSL(2,8) or PΓL(2,8), and fact 7 or Engine S puts its roots in P. This would be the first explicit totally real exotic nonic field over ℚ inside P. Such fields are a necessary instance of the goal (ℚ^{tr} ⊆ P), and none is known.
- **Test that could fail.** Small-height search. A member survives only if its Frobenius cycle type is a PΓL(2,8) type (1⁹, 1³3², 1 2⁴, 1 2 6, 1²7, 3³, 9) at 25 good primes in [11, 400] (split primes of degree 1 over quadratic fields); survivors go to `polgalois`. Filter controls: the primary PSL(2,8) test nonic passes, T_9 + x/3 + 1/5 fails, and the a = 0 Chebyshev members (D_9) pass.
- **Results.**
  - **Fact 7 over ℚ:** a = n₁/D, c = n₂/D with 1 ≤ D ≤ 60, |n_i| ≤ 3D, a ≠ 0, q ∈ {1, 2, 4, 5, 7, 8}: 12,476,952 members, **no survivor**.
  - **Fact 7 over ℚ(√2) and ℚ(√5):** a = (a₁ + a₂√d)/D, c = (c₁ + c₂√d)/D with D ≤ 3, coefficients of size ≤ 3D, not both in ℚ: 936,000 members each. The only survivors are the a = 0 members (2736 each, group D_9, the control); **no exotic member**.
  - **Odd Engine S (5, q)**, q = 1, …, 4, E = A − (−1)^q C (a root at θ = π), as a nonic in t = tan(θ/2), integers |A|, |C|, |D| ≤ 15, 0 ≤ B ≤ 15, gcd 1: 1,748,960 members. All 276 survivors lie in the degenerate family A = C, B = D, q = 4 (group of order 54, `[3^2]S(3)_6`). There E = 0 and cos 5θ + cos 4θ = 2cos(θ/2)cos(9θ/2), so the member is 2cos(θ/2)(A cos(9θ/2) + B sin(9θ/2)): a Kummer step. **No PSL(2,8) or PΓL(2,8) member.**
- **Reading.** Negative at the first test, as expected: the pencil curves of X_7 have gonality ≥ 14 (S104.2), so their ℚ-points are finite (Faltings) and points of degree ≤ 6 too (S105.2). This does not prove absence. **No explicit totally real PSL(2,8) or PΓL(2,8) nonic field over ℚ is known to lie in P.**

**S105.4 (decision: change of approach).** [decision]
- **Why a change.** Four flat checks; every plan route closed; S105.2 removes the last stated payoff of Route 6. The walls W1 (dial count) and W3 (self-reduction) have stopped every mechanism since S91.
- **Options, with payoffs** (for Arya; the default below runs without an answer):
  - **(A) Route 7: the rational exotic cell, one field at a time (capped at two sessions).** Target: the first totally real PSL(2,8) or PΓL(2,8) nonic field over ℚ inside P. Mechanisms: ℚ-points and points of bounded degree on X_{E,M} for the totally real engines; PSL(2,8)-subfamilies of the odd Engine S (5, q), whose defect-≥ 4 locus is still uncomputed (S103.5) and whose ℚ-points would give infinitely many such fields; points of degree ≤ 8 over ℚ on X_7 and on the odd Engine S cover (their residue fields are in P by fact 3; S105.2 bounds them only per pencil curve and only in degree ≤ 6). Degree-18 fact-7 members add nothing: for even q, T_18 + aT_q + c is the nonic T_9 + aT_{q/2} + c composed with 2x² − 1. **Payoff:** calibration of a necessary instance of the goal. A robust failure (a proof that totally real engines have no exotic ℚ-points of some type) would be the first evidence on the disproof side. **Stop rule:** the Engine S defect locus gives no PSL(2,8)-subfamily and no exotic point of degree 2 or 3 appears at small height.
  - **(B) Outside input.** Update the MathOverflow draft with the PRC form (S98.3) and the dessin form (S104.1); Arya decides whether to post.
  - **(C) Consolidation for experts.** A precise statement of the problem, the reductions (MS-2), (MS-C), (MS-Sym), the walls W1–W3 and what each closed route proves. Arya declined a write-up on Dec 1; offered again only because the checks are flat.
  - **(D) Target switch: decics over ℚ, unconditionally.** The Fano 6-folds W_K (S63.4) close every primitive decic field from one ℚ-point, and S65.4 has the result under Colliot-Thélène's conjecture. An unconditional result needs ℚ-points on (1, 3, 5) complete intersections in ℙ⁹ (circle method or fibration methods), well beyond the project's tools so far.
- **Default order.** 106: Route 7, second test (the defect-≥ 4 locus of the odd Engine S (5, q) and its PSL(2,8)-subfamilies; a small-height search for exotic points of degree 2 and 3 on X_7 and the Engine S cover). 107: audit of S91.1–S91.3, S92.2 (queue item 4, scheduled). 108: Route 7 continued or closed. 110: progress check. Options (B)–(D) go to Start here §7.

## 0ce. Session 106 (Dec 6): Direction 1, the genus-one case (T) at ℓ = 11: isogeny transport is W3; (T) at ℓ is the absorption of one parabolic 3-point cover X_0(4ℓ) → X_0(4); a local census leaves five degree-12 engines that could carry a modular subfamily, and every decided test fails; ℓ = 11 recorded open with the reduction

Topic: research plan §4b, Direction 1 (main line, first): (T) at ℓ = 11, i.e. a real root of Φ_11(X, j) lies in P for every j ∈ P (S86.2 (d)). Mechanisms (a) isogeny transport and (b) degree-12 engine targets; (c) was answered by Arya on Dec 6 (the toolkit has the elliptic logarithm, not its inverse). Test object: E: y² = x³ + x + 1, j = 6912/31 (S86.4). **Results:** (a) is W3 by a one-line Galois-module argument (S106.1). New form of the problem: (T) at ℓ is equivalent to the absorption of a single explicit 3-point cover, X_0(4ℓ) → X_0(4) ≅ ℙ¹_u, with three parabolic branch points of type (ℓ, 1), geometric group PSL(2, ℓ), two real points over every real u, and no elliptic data (S106.2). For (b), a one-step mechanism is a *modular subfamily* of a degree-12 engine. A local census (Hajós's lemma, Newton polygons, an exact defect census) shows that only five engines can carry one, all with their 11-cycles on the dial boundary (S106.3). Every decided test of those five fails: trinomials by Riemann–Hurwitz on the X_0(4) route, and fact 7 by lines and conics on every route except one conic datum (X_0(22) → X_0(2)). That datum stays undecided: a numerical search could not separate solutions from near-squares, and the expected dimension is −5. The count in higher degree is negative (W1) (S106.4). The stop rule of Direction 1 is met: ℓ = 11 is recorded open, with the reduction (S106.5).

**S106.1 (mechanism (a), isogeny transport, is W3).** *unchecked* (short, standard) + [exact mod p] (`iso106.gp`).
- **Claim.** For E/P and a prime ℓ, whether ℓ ∈ B(E) (S86.2) is an invariant of the P-isogeny class under isogenies of degree prime to ℓ. Quadratic twists don't matter either: Φ_ℓ(X, j) depends only on j.
- **Proof.** An isogeny φ: E → E′ over P of degree prime to ℓ restricts to a G_P-equivariant isomorphism E[ℓ] → E′[ℓ]. So it maps the G_P-set of lines of E[ℓ] (the roots of Φ_ℓ(X, j(E))) equivariantly and bijectively onto that of E′, and a P-rational line for one curve gives one for the other.
- **Consequence.** E's real {2, 3, 5, 7}-isogeny class lies over P (fact 3). It meets j(X_0(11)(P)) exactly when E itself has a P-rational 11-line, i.e. when 11 ∉ B(E). X_0(11)(P) is dense in X_0(11)(ℝ), and j(X_0(11)(P)) = {j ∈ P : 11 ∉ B(E_j)} is dense in ℝ, but that says nothing about a given j. Transport through the class is the original problem (W3).
- **Control** [exact mod p]. E′ = E/⟨(α, 0)⟩ with α³ + α + 1 = 0 real (Vélu; Φ_2(j′, j) = 0 checked). At all 368 degree-1 primes of ℚ(α) above p ∈ [13, 3000] where both models are squarefree, Φ_11(X, j) and Φ_11(X, j′) have the same factorisation type. An unrelated j″ (from y² = x³ + 2x + 3) agrees at 101 of the 368.

**S106.2 ((T) at ℓ is the absorption of the parabolic 3-point cover X_0(4ℓ) → X_0(4)).** [exact] (ramification of j(u); `ctl106.gp`) + [numerical] (`mono106.gp`, `ctl106.gp`) + *unchecked* (standard facts on modular curves).
- **The X_0(4) map.** Let E_u: y² = x(x² + ux + 1). The point P = (1, ·) has 2P = (0, 0), so ⟨P⟩ is cyclic of order 4, and j(E_u) = j(u) = 256(u² − 3)³/(u² − 4), a map of degree 6. Ramification [exact]: j = 0 at u² = 3 (e = 3 at both); j = 1728 at u = 0 and u² = 9/2 (e = 2 at all three); poles at u = ±2 (simple) and at ∞ (order 4), the cusps of widths 1, 1, 4. Checked at u = 7: 2P = (0, 0) and j(E_7) = j(7). **Real surjective:** j decreases from 1728 to −∞ on [0, 2) and increases from 1728 to +∞ on [3/√2, ∞). Equivalently, every real elliptic curve has a real cyclic subgroup of order 4 (the one in E(ℝ)⁰).
- **Theorem.** Let ℓ be an odd prime.
  - (T) at ℓ (for every E/P) holds ⟺ for every u₀ ∈ P with u₀² ≠ 4, the real roots of Φ_ℓ(X, j(u₀)) lie in P.
  - The family u ↦ Φ_ℓ(X, j(u)) is the cover X_0(4ℓ) → X_0(4) ≅ ℙ¹_u of degree ℓ + 1. It is branched only at the three cusps u = ±2, ∞, each with local monodromy of type (ℓ, 1).
  - Its geometric group is PSL(2, ℓ), since Γ_0(4) surjects onto SL_2(F_ℓ). Its root curve X_0(4ℓ) has genus (ℓ − 3)/2 (4 for ℓ = 11), and it has exactly two real points over each real u (the eigenlines of complex conjugation, S86.2).
- **Proof.**
  - (⇒) j(u₀) ∈ P.
  - (⇐) Given j₀ ∈ P, the sextic 256(u² − 3)³ − j₀(u² − 4) has a real root, which lies in P by fact 3; the fibre of the family over it is Φ_ℓ(X, j₀).
  - Branching. X_0(4ℓ) is the normalised fibre product X_0(4) ×_{X(1)} X_0(ℓ) (coprime levels). Over j = 0 and j = 1728 every point of X_0(4) has e = 3 and e = 2 respectively, which kills the local monodromy of X_0(ℓ) → X(1) there (of order dividing 3, resp. 2; Abhyankar). Over ∞ the cusp widths 1, 1, 4 give (ℓ-cycle)^w, of type (ℓ, 1) for ℓ odd.
  - Riemann–Hurwitz: 2g − 2 = −2(ℓ + 1) + 3(ℓ − 1). This gives g(X_0(12)) = 0, g(X_0(20)) = 1, g(X_0(28)) = 2, g(X_0(44)) = 4, g(X_0(52)) = 5, which are the known genera.
- **Check** [numerical]. 120 digits, root tracking with 400 steps per loop of radius 10⁻³ (1/20 in 1/u at ∞).
  - Around u = ±2 and ∞ the local monodromy is (11, 1).
  - Around u = ±√3 (j = 0) and u = 0, ±3/√2 (j = 1728) it is trivial.
  - Around u = −2√2 (j = 8000, a CM node of the Φ_11 model and a root of disc_X Φ_11) it is trivial.
  - Control: the same tracker on the j-line itself gives 3⁴ at j = 0 and 2⁶ at j = 1728.
  - Fibre at u₀ = 7: irreducible, 2 real roots. Frobenius types at 2218 primes ≤ 20000 all lie in PGL(2,11) acting on P¹(F_11), and every class occurs (2⁶: 73 against 92 expected; the other classes within 15%).
- **Reading.**
  - In the dessin language of S104.1, (T) at ℓ ⟺ the 3-point cover X_0(4ℓ) → X_0(4) is absorbed. Hence (T) for all ℓ ⟺ every congruence quotient of the free group Γ_0(4) = ⟨parabolics⟩ by PSL(2, ℓ) is absorbed.
  - So (T) is one explicit family per ℓ: three parabolic branch points, no elliptic data, r = 2, the shape of (MS-2) at degree ℓ + 1. It is the cleanest instance of (MS-2) known to the project.
  - The same composition-factor reasoning as S100.3 applies. No composition of the toolkit's absorbed 3-point covers (x^D, trinomials, T_n, degree ≤ 8) has it as a right factor, since PSL(2, ℓ) ≇ A_D for ℓ ≥ 7. A special step is needed: in practice a modular subfamily of an engine (S106.3).

**S106.3 (local census: which degree-12 engines can carry a modular subfamily, and where it branches).** [exact] (`def106.gp`) + cited (Hajós's lemma) + *unchecked* (Newton polygons, short).
- **Mechanism (b), named.** A *modular subfamily* of a degree-12 engine E consists of three pieces of data:
  - a curve Γ over P;
  - a map J: Γ → X(1) of degree m ≤ 8 with real points over the real j needed;
  - a dial map Γ → D̄_E (compactified dial space) whose pulled-back engine algebra is J*(X_0(11) → X(1)).

  With fact 3 and the engine it gives (T) at 11. This is S100.3's special step made concrete.
- **Local data.** The local monodromy of J*X_0(11) at γ ∈ Γ is (3⁴)^e over j = 0, (2⁶)^e over j = 1728 and (11-cycle)^e over ∞, where e = e_J(γ) ≤ 8; it is trivial elsewhere. **Every route has a point with local type (11, 1)** (J has a pole, and e < 11). The X_0(4) route (J of S106.2) has exactly three such points and nothing else.
- **No finite 11-cycles.** An 11-cycle at a finite dial point needs a root of multiplicity ≥ 11, because a Puiseux cycle of length 11 has a common constant term. By **Hajós's lemma** (a polynomial with k nonzero terms has no nonzero root of multiplicity ≥ k), no engine below has a root of multiplicity > 4 at a finite dial point:
  - the trinomial x^12 + ax + b (3 terms);
  - fact 4, x^12 = cubic (5 terms; the zero root has multiplicity ≤ 3);
  - fact 7 in z with x = (z + z⁻¹)/2: z^12(T_12 + aT_q + c) has exponents 0, 12 − q, 12, 12 + q, 24, and an x-root of multiplicity m is a z-root of multiplicity m (2m at x = ±1);
  - Engine S (6, q) in z = e^{iθ} (exponents 0, 6 − q, 6, 6 + q, 12).

  So every 11-cycle lies on the dial boundary.
- **Boundary.** By Newton polygons in x or z, an 11-cycle needs a lower-hull segment of lattice length 11 whose slope has denominator 11.
  - Available:
    - trinomial: segment [1, 12];
    - fact 4: segment [1, 12];
    - fact 7, q = 1: segment [0, 11] (a-dominant: a ~ s^{−m} with 11 ∤ m, 12m ≥ 11k for c ~ s^{−k});
    - fact 7, q = 11: segment [1, 12] (m < k < 12m, 11 ∤ k − m);
    - Engine S (6, 5): segments [0, 11] and [1, 12].
  - Not available:
    - fact 7 with q = 5, 7 (segments 5, 7, 12);
    - Engine S (6, q) with q ≤ 4.
  - Excluded outright: fact 7 with gcd(q, 12) > 1 and Engine S (6, q) with gcd(q, 6) > 1 decompose (T_12 = T_{12/d} ∘ T_d), so their groups are imprimitive and never contain PSL(2,11), which is 2-transitive on 12 points.
- **Fact 7, finite points** [exact, `def106.gp`].
  - For q = 1, 5, 7, 11, the resultants of R(a, v) = Res_x(g_a′, g_a − v) and its first five v-derivatives have gcd a². The only point with defect ≥ 6 is (a, c) = (0, 1), where T_12 + 1 = 2T_6² has six double roots; its local type is 2⁶ for a germ transversal to all six branches.
  - No finite point has defect ≥ 8 (needed for 3⁴) or ≥ 10.
  - Degenerate critical points occur only on one even polynomial in a per q (printed by the script).
- **Fact 7, infinity.** c-dominant germs (c ~ s^{−k}, a smaller) give (12/g)^g with g = gcd(k, 12): 3⁴ for k ≡ ±4 and 2⁶ for k ≡ 6 (mod 12). a-dominant germs give (11, 1), or trivial when 11 | m (q = 1).
- **Conclusion.** Only five degree-12 engines can carry a modular subfamily: the trinomial, fact 4, fact 7 with q ∈ {1, 11}, and Engine S (6, 5). In fact 7 the subfamily's branch points lie over (0, 1) and the line at infinity.

**S106.4 (tests of the modular-subfamily mechanism: every decided one fails).** *unchecked* (Riemann–Hurwitz and Newton counts, short) + [numerical, inconclusive] (`conic106.py`, `polish106.py`).
- **Trinomials** (one dial; normal form y^12 + sy + s with local monodromy a 12-cycle at s = 0, a transposition at s*, and (11, 1) at ∞).
  - A modular subfamily over φ: Γ → ℙ¹_s needs d = deg φ ≥ [S_12 : PGL(2,11)] = 362880, because the image of π₁(Γ minus branch points) has index ≤ d.
  - On the X_0(4) route (Γ ≅ ℙ¹; trivial local monodromy except at three (11, 1) points), every point over s = 0 needs 12 | e, every point over s* needs 2 | e, and every point over ∞ needs 11 | e except three. So R_φ ≥ 11d/12 + d/2 + 10(d − 3)/11 > 2d − 2 for d ≥ 3: **impossible.**
  - For a general J the same count gives only g(Γ) ≥ 0.08d − 3 ≥ 28,900, which does not contradict gonality ≤ 8. That case is open, but it needs a curve of genus ≥ 28,900 and gonality ≤ 8 lying over a special cover of degree 362880.
- **Fact 7 (q = 1, 11), lines and conics, every route.**
  - X_0(4) route: finite intersections with Δ must be unramified, so the group is generated by the local monodromies at infinity. A line has one point there and a conic at most two. For q = 11, the type (11, 1) needs c of larger pole order than a, so a conic has at most one such point. With ≤ 2 branch points the group is cyclic, hence not transitive.
  - J = id route (data (2⁶, 3⁴, 11)): 3⁴ needs a c-dominant pole of order ≡ ±4 mod 12, and lines and conics have pole order ≤ 2.
  - So the only datum a conic can carry is (2⁶, 11, 11): the X_0(2) route (X_0(22) → X_0(2), root genus 2), through (0, 1) with two a-dominant simple poles, q = 1 only.
  - It needs N(t) = Q¹²R(A/Q, −C/Q) = κt⁶S(t)² with S monic of degree 9. For q = 1 the top form of R is −11¹¹a¹², so the poles are off Δ. That is 19 conditions on 4 parameters, expected dimension −5 after the 10 unknowns κ, S.
- **Numerical test of the X_0(2) conics: inconclusive** (`conic106.py`, `polish106.py`).
  - Method: float Levenberg–Marquardt with the degree-24 identity imposed at 25 points on |t| = 0.7, then 50-digit LM polishing.
  - The float search stalls at relative residual 7·10⁻⁸ to 2·10⁻⁷ (best of 60 starts each, seeds 11, 12) for the true R. It stalls at 4·10⁻⁷ for the control R = (v + 1)⁶(v − 1)⁵(v − 1 + a), whose solution set is known (C + Q and A − C − Q both constants times squares).
  - The control's stall points are not solutions: disc(C + Q) = 0.13 and disc(A − C − Q) = 12.1. The roots of the true N/t⁶ at its two best stall points (`conicchk106.py`) are 18 distinct roots, with no pairing. The 50-digit polisher does not move either kind of stall.
  - So this residual does not separate solutions from near-squares. Only the control R = (v + 1)⁶(v − 1)⁴(v − 1 + a)², for which every conic is a solution, reaches 10⁻¹⁵. **The datum stays undecided (expected dimension −5).** A valid test needs the root-pairing parametrisation (nine unknown double roots) or elimination.
- **Higher degree** (heuristic count, as in S103.4). Rational curves of degree e in the (a, c)-plane have 3e − 1 parameters. Even contact with Δ (degree 12 for q = 1, 22 for q = 11) costs about 6e, resp. 11e, conditions, before the boundary conditions. The count is negative for every e: W1.
- **Not done:** the two three-dial engines (fact 4 x^12 = cubic, Engine S (6, 5)) on the X_0(4) route, i.e. the boundary analysis in three dials. Their count is negative in the same way.

**S106.5 (decision: Direction 1 at ℓ = 11, stop rule met).** [decision]
- (a) is W3 (S106.1). (b) has no mechanism at one step: modular subfamilies exist only in five engines, all branching on the boundary. Trinomials are excluded on the X_0(4) route. Fact 7 is excluded among lines and conics on every route, except the X_0(2)-conic datum, which stays undecided (expected dimension −5). Everything else has negative expected dimension (W1). (c) is answered: the toolkit has no inverse elliptic logarithm. **ℓ = 11 is recorded open, with the reduction S106.2, in the ledger.**
- **Payoff kept.** (T) at ℓ is one explicit 3-point PSL(2, ℓ)-cover with r = 2, three parabolic branch points and no moduli: X_0(4ℓ) → X_0(4). It is a natural test object for Direction 2 (curves over P with a smooth real point: here X_0(4ℓ) itself, genus (ℓ − 3)/2) and Direction 4 (field-theoretic separation).
- **Order unchanged:** 107 audit of S91.1–S91.3, S92.2; 108 Direction 3; 109 Direction 2; 110 progress check; 111 Direction 4; 112 audit; 113 Direction 5. Open items from this session: the X_0(2)-conic datum in fact 7 (root-pairing test), and the three-dial engines on the X_0(4) route.
