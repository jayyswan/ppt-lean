# Sessions 99–100 results (frozen)

Frozen Dec 5, 2026, at the end of session 100: the full Sections 0bx and 0by of `claude/Condensed summary - plan and progress.md` (labels S99.1 … S100.5: Route 4 of the research plan, the real (2,2,2,3) PSL(2,8) family; and the session-100 progress check, the composition-factor lemma and the change of approach). Read only; the condensed summary (one line per session in its Section 0, rows in Section 3), `claude/Claims ledger.md` and `claude/Start here.md` are the living record. Status tags as in the summary.

## 0bx. Session 99 (Dec 5): Route 4, the real (2,2,2,3) PSL(2,8) family: built explicitly; no toolkit row found

Topic: Route 4 of the research plan, one session (cut from two by S98.3). **Mechanism named:** a totally real PSL(2,8) nonic field K over P is the fibre, at a P-point, of a real one-parameter PSL(2,8) family that lies in a toolkit row. S90.1 showed that the minimal real families with a totally real fibre have branch data (2,2,2,3), a genus-1 root curve and a Galois closure of genus 43. **Tests that could fail:** (a) construct such a family explicitly; (b) test whether a row contains it. **Result:**
- (a) succeeds. The family is a ℚ-rational one-parameter family. The Hurwitz curve is ℙ¹ over ℚ (S99.1), and every member is a plane cubic E with f = a cubic polynomial (S99.2). It starts from an exact member over ℚ(√−3) (S99.3), and the real members have totally real fibres with monodromy PSL(2,8) (S99.4).
- (b) fails for the row with built-in 3³ fibres, the one that holds the S90.2 dessin (S99.5).
- Even full containment would only move the question to P-points on a non-rational surface (S99.6).

Route 4 closed. The open-case table is unchanged.

**S99.1 (Hurwitz data: the family is rational over ℚ).** [exact] (`hur99.g`, `hur99b.g`, GAP, 7 s each).
- **Nielsen class.** Take PSL(2,8) on the 9 points of ℙ¹(F_8), with classes 2A = 2⁴1 (63 elements) and 3A = 3³ (56).
  - There are 27,216 ordered tuples (g1, g2, g3 ∈ 2A, g4 ∈ 3A, product 1, generating), 486 with a fixed g4.
  - C_{PΓL(2,8)}(g4) has order 27 and acts freely, so there are **18 covers per configuration** (absolute classes).
  - There is **one braid orbit**. The classes are rational, so the Hurwitz space is irreducible and defined over ℚ.
- **Ordered 2A points.** The reduced Hurwitz curve over the λ-line has degree 18 and branch cycles (9, 7, 1, 1) over each of 0, 1, ∞, so it has genus 4.
- **Unordered 2A points.** H → (configuration line) = B_3/centre has branch cycles 3⁵1³ (order-3 point), 2⁹ (order-2 point) and (9, 7, 2) (cusp). **So H has genus 0.**
  - The cusp of width 7 is unique, hence ℚ-rational, so **H ≅ ℙ¹_ℚ**.
  - Covers have no automorphisms, because C_{S_9}(PSL(2,8)) = 1. So every ℚ-point of H is a cover E → ℙ¹ defined over ℚ, with branch set (a ℚ-cubic, ∞).
- **Real covers with a totally real interval.** Take the circle order 2A, 3A, 2A, 2A with g_i = h_{i−1}h_i and all h_i involutions. There are 3024 tuples, i.e. 6 inner classes, i.e. **2 covers per choice of the totally real interval** (half of S90.1's 6048, which counted both interior positions of the 3A point).
- **Symmetric points.** The order-3 cycle fixes 3 points of H (C_3-symmetric covers, S99.3). The order-2 cycle fixes none: over the harmonic configuration (−1, 0, 1, ∞) the 18 covers are swapped in pairs by t ↦ −t.

**S99.2 (normal form: every member is a plane cubic with f a cubic polynomial).** *unchecked* (short).
- The fibre over the 3A point is 3(P1 + P2 + P3). Let D3 = P1 + P2 + P3 (P-rational when the branch point is). Then |D3| embeds E as a smooth plane cubic with D3 = E ∩ (line at infinity).
- f ∈ L(3D3), and plane cubics are projectively normal, so **f = g|_E for a cubic polynomial g(x, w)**, unique modulo the equation e of E and constants.
- So the fibres are E ∩ {g = t}, and every fibre class is 3D3.
- Parameter count: E modulo affine maps (3) plus g modulo e, constants and scale (7) makes 10. The three 4-fold critical values impose 9 conditions, leaving 1, which agrees with S99.1.

**S99.3 (exact anchor: C_3-symmetric members are pullbacks of a PΓL(2,8) polynomial dessin by t ↦ t³).** [exact] (`tree99.g`, `treeex99.py`, `tree99_exact.gp`) + *unchecked* (short pullback argument).
- **The dessin.** If the configuration is {1, ω, ω², ∞}, the rotation t ↦ ωt lifts, and E/C_3 → ℙ¹_s (s = t³) is a degree-9 three-point cover.
  - Its passport is (3²1³ outer, 2⁴1, 9): the lift of the rotation is an outer element of order 3 of PΓL(2,8), and the cube of the local monodromy at ∞ is the 3A element.
  - GAP: in S_9 this passport has **exactly 2 dessins, both with group PΓL(2,8)**. The pulled-back tuple has types (2⁴1)³, 3³ and group PSL(2,8).
  - Riemann–Hurwitz: the dessin has genus 0, and E → E/C_3 ramifies at the three 1-cycles over s = 0, so E has genus 1 (and j = 0).
- **Exact polynomial** (a plane tree). Over ℚ(w), w² = −3: **A³B − x·C² = k**, with
  - A = x² + x + (11 + 5w)/98;
  - B = x³ + (15/7)x² + (123/98 + (3/14)w)x + (32 + 96w)/343;
  - C = x⁴ + (18/7)x³ + ((108 + 9w)/49)x² + ((33 + 15w)/49)x + (207 + 495w)/4802;
  - k = −(56416 + 7968w)/40353607.
  - The identity was checked exactly in PARI. The two dessins are complex conjugates.
- **The symmetric member.** E: w³ = B(x) (a j = 0 cubic) with f = A(x)·w. The fibre over t is {A(x)³B(x) = t³}, and the branch points are t³ = k and ∞.
  - In plane-cubic form, e = w³ − B(x) and g = A(x)w, as S99.2 predicts.
  - This member is not real, and its real fibres have 1 real point: A³B has only 4 turning points, and real PSL(2,8) nonics have r ∈ {1, 9}.

**S99.4 (real members, explicit; totally real fibres; monodromy PSL(2,8)).** [numerical] (`fam99.py`, `explore99.py`, `export99.py`, `jinv99.py`, `mono99.py`) + [exact] group identification (`mono99.g`).
- **Continuation.** The unknowns are e and g (20 coefficients) and the 12 critical points. The equations are e = 0, the Jacobian g_x e_w − g_w e_x = 0, and g(critical point) equal to its branch value, plus a fixed random gauge slice (8 equations).
  - This is a square 44 × 44 system. It was tracked from the symmetric member (critical values t³ = 1) along t³ + pt + q from (0, −1) to (−3, 1), avoiding the discriminant, in 200 steps (7 s).
  - The endpoint configuration is t³ − 3t + 1, with branch points 2cos(2πk/9): −1.8794, 0.3473, 1.5321.
- **The fibre of H over this configuration.** Half-twists of adjacent branch points (both directions, breadth-first) **found all 18 covers**, distinguished by an affine invariant of a fibre. 7 are conjugate pairs and **exactly 4 are real** (an antiholomorphic affine involution σ was found on the fibres).
  - Their real-point counts per interval are (1, 9, 1, 1) twice and (1, 1, 9, 1) twice. That is exactly S99.1's 2 + 2, so every real cover over this configuration has a totally real interval.
  - The j-invariants of the four real E are about 506.10, 2.0617·10⁵, 1.4576·10⁴ and 1690.62 (binary-quartic invariants from a projection, stable to about 10⁻⁵).
- **Monodromy of member 0** (j ≈ 506.10, totally real on (−1.8794, 0.3473)). Fibre tracking around the three finite branch points from t0 = −1 + 2i gives permutations of types 2⁴1, 2⁴1, 2⁴1, with product inverse 3³. GAP: **a group of order 504, primitive, PSL(2,8).**
- **Member 0 in a real affine frame** (coefficients of x^i w^j, 10 digits, in `scripts/runs99.log`).
  - Over t = −1 its fibre is totally real: x-coordinates −1.3343, −0.1089, 1.0994, 1.2915, 1.7685, 1.8335, 1.8694, 2.6833, 2.6889.
  - The fibre polynomial in x is x⁹ − 11.791x⁸ + 54.976x⁷ − 121.135x⁶ + 92.415x⁵ + 121.130x⁴ − 314.745x³ + 239.914x² − 52.858x − 9.0235.

**S99.5 (row test: the Bézier × y = x³ row does not contain the family).** *unchecked* (elementary lemma; heuristic count) + [numerical] (`row99.py`, `rowref99.py`, `rowctl99.py`).
- **Lemma (elementary).** Suppose an engine is linear in a dial, and the readout coordinate s is birational on the crossing curve. Then along a line in that dial (a pencil), t = −Φ0(s)/Φ1(s) and the root curve is rational. So a genus-1 root curve needs a dial curve of degree ≥ 2, or a fixed partner curve of genus ≥ 1. Every drawable curve used in rows so far is rational. The genus-1 exceptions are offset towers of depth ≥ 2 (G1a.3) and, *unchecked*, offsets of ellipses.
- **Shape tested.** This is the row with built-in 3³ fibres (the D_K row; it contains the S90.2 dessin): a cubic Bézier (X_t(s), Y_t(s)) × y = x³ with X_t = X0 + tX1 linear in t and Y_t of t-degree ≤ 3. Its fibre polynomial is Φ(s, t) = Y(s, t) − (X0(s) + tX1(s))³, of bidegree (9, 3).
  - On E, s has degree 3. It comes from the pencil of lines through a point O, with s = ∞ along a direction φ, or from a parallel pencil.
  - For E, Φ_E(s, t) = a3(s)³·Π(t − g(q_i)), with t³-coefficient a3³ (the 3³ fibre). The shape then forces X1 = −a3 and leaves conditions on the t², t¹, t⁰ coefficients: 2 + 6 + 6 = 14 against 3 frame parameters (finite O), and about 9 against 1 + 4 (parallel pencils).
  - Expected: empty, with a deficit of about 10 even along the 1-parameter family.
- **Numerical test.** Least squares over the frame and X0, with s affinely normalised so that the roots of the totally real fibre have mean 0 and rms 1. Without this normalisation, frames with O far away gave spurious residuals of 10⁻⁶–10⁻⁷.
  - **Control:** a planted member e = w³ − B(x), g = X0(x) + c·w, which lies in the row by construction, is recovered at relative residual **5·10⁻¹³** (parallel pencil x = s).
  - **Members 0 and 3** (both intervals):
    - finite O, 50 starts each, best minima refined with tight tolerances: **≥ 2.1·10⁻³ (member 0) and ≥ 1.06·10⁻³ (member 3)**;
    - parallel pencils: **0.112 and 0.182**.
  - No start came near the noise floor. **Negative**, in agreement with the count.
- **Not tested:** dial curves of degree ≥ 2 in X; other rows (Bézier × power curve y = c·x^{−3}, which contains the symmetric member but over ℚ(√−3) with r = 1; rows with a genus-1 partner). The same count gives deficits that grow with the dial degree k (about 8k + 3 for this row).

**S99.6 (payoff even under containment, and decision).** *unchecked* (short) + decision.
- Suppose a row contained the whole family over B = H × ℙ¹_t, which is rational over ℚ. A given totally real K would then be in P iff the twist Ẑ_K of the Galois-closure surface Z → B has a P-point over the totally real region. Z → H is a fibration by genus-43 curves.
- Z carries a faithful PSL(2,8)-action, and PSL(2,8) is not a subgroup of Cr_2(ℂ) (Dolgachev–Iskovskikh: the simple subgroups are A_5, A_6, PSL(2,7)). So Z is not rational. Over ℂ a unirational surface is rational (Castelnuovo), so Z is not unirational either. Ẑ_K therefore has no rational-curve source of P-points. The mechanism would restate (RG_{PSL(2,8)}) on a smaller non-rational variety (W2/W3), as S90.1 already said for the genus-43 curves.
- Over ℚ, containment would still have closed an explicit two-parameter set of totally real nonics with geometric group PSL(2,8) (rational scope). That does not happen for the row tested.
- **Decision.** Route 4 closed (negative). PSL(2,8) one-parameter families exist in the minimal real shape and are rational over ℚ, but no row found contains them, and containment would not close (RG_{PSL(2,8)}).
- **Next:**
  - session 100: progress check. The frontier has changed in form only since S82 (S98.3 added (MS-Sym)), and the table is unchanged since S51, so propose a change of approach (candidate: Route 3b stated as a theorem about PRC);
  - 101: rest of Route 3b;
  - 102: audit of S43.1.
- **Optional data, only if a row appears later:** explicit ℚ-points of H need the degree-18 Belyi map H → configuration line, passport [3⁵1³, 2⁹, (9, 7, 2)].

## 0by. Session 100 (Dec 5): progress check (no change); exotic simple groups enter only through special steps; change of approach

**Progress check: the frontier changed in form only and the open-case table is unchanged since S51.** This is the third check in a row with no closed case (S90: no change; S95 and S100: form only). Every mechanism route of the research plan is now closed except Route 3b, so by the operating rule this session proposes a change of approach (S100.5) instead of the next item. It also proves one short structural lemma that the change rests on (S100.3), with exact inputs.

**S100.1 (progress check).** [decision]
- **Frontier.** At S95 it was: goal ⟺ (MS-2) ⟺ (MS-C) ⟺ (RG_S) ⟺ ℚ^{tr} ⊆ P ⟺ M_{n,K}. Since then, S98.3 added (MS-Sym) and "real closed ⟺ PRC". That is a new form, not a closure.
- **Open-case table.** Unchanged since S51. The last closure is S48 (nonics over P with r ≤ 3).
- **Plan routes.** 1 is closed except one item (rational curves of degree ≥ 2 on the Calabi–Yau V_4, n = 10; S95). 2 closed Dec 1. 3a negative (S91). 3c negative (S96). 4 negative (S99). 5 stop rule met (S98). Only 3b is left.

**S100.2 (where sessions 91–99 went).** [summary; no new claim] Each mechanism tried was one of two kinds.
- **A bounded-dial step into a target of high codimension (W1):** lines in V_4 (S93), Engine S (5, 1) (S94), radical cuts on graded algebras (S95).
- **A family or a uniform construction (W3):** Kummer descent (S95), Moret-Bailly fibres (S96), the (2,2,2,3) PSL(2,8) family (S99; containment would leave twists of a non-rational surface).
- Routes 3a and 5 were literature and calibration and named no mechanism. 5 produced the PRC form.

What is left is non-uniform towers with unbounded steps, chosen per field. By S98.3 that is the PRC problem itself.

**S100.3 (composition-factor lemma: exotic simple groups enter only through special steps).** *unchecked* (short) + [exact] inputs (`gen100.gp`).
- **Exotic.** Call a nonabelian simple group S exotic if it is not alternating and is not a composition factor of any subgroup of S_8. Examples: PSL(2,8), PSL(2,11), M_11. (504 divides 8!, but no section of S_8 has order 504: the subgroups of S_8 whose order is divisible by 7 and 9 are A_7, S_7, A_8, S_8.)
- **Special step.** A step over a number field F_j applies an engine E at a dial point b ∈ F_j^m. It is *special* if b lies in the Hilbert thin set of E over F_j, so that Gal(E_b/F_j) is a proper subgroup of the generic group.
- **Lemma.** If an admissible tower over ℚ contains a field M such that an exotic S is a composition factor of the Galois group of the closure of M (for example a real Galois S-extension of a number field inside P), then some step of the tower is special, and its group has S as a composition factor.
- **Proof.**
  - (1) The composition factors of the Galois closure of a tower F_0 ⊂ … ⊂ F_k are among those of the step groups Gal(g_j/F_j), where g_j is the minimal polynomial of the adjoined real root. Over the Galois closure of F_j, the next layer is a subdirect product of normal subgroups of conjugates of Gal(g_j/F_j), and both operations keep composition factors inside the factors of the pieces.
  - (2) A fact-3 step has group ⊂ S_8, which is excluded by the definition of exotic.
  - (3) At a non-special b, Gal(E_b/F_j) is the generic group G(F_j). This lies between the geometric group and the arithmetic group over ℚ(dials). The arithmetic group is S_n for every unbounded engine checked (below), and the geometric group is a nontrivial normal subgroup of it, so it contains A_n. So the factors are A_n and ℤ/2.
  - (4) Hence S comes from a special step.
- **Generic groups** (one rational specialisation each; a specialisation with group S_n proves the arithmetic generic group is S_n) [exact, `gen100.gp`]:
  - trinomials x^n + ax + b (n = 9, 10), fact 4 x⁹ − cubic and T1 x⁹ − quartic: S_n;
  - fact 7 T_n + aT_q + c with gcd(n, q) = 1 (n = 9, 10): S_n, totally real at the sample points;
  - fact 7 with gcd(n, q) = d > 1: composite (T_n = T_{n/d} ∘ T_d), imprimitive, e.g. S_3 ≀ S_3 for T_9 + aT_3 + c and [2⁵]S_5 for even q with n = 10; the factors come from the two smaller steps;
  - Engine S (5, q), q = 1…4: S_10 with generic dials and in the all-real regime (10 real roots);
  - the odd-degree variant (root at θ = π), (5, 1) and (5, 3), including the plan's values A = C = 1/10, B = 1, D = 0: S_9 with 9 real roots. This checks the plan's §2 (ii) remark.
  - The crossing rows (facts 5, 6, T2–T6, Engine O) are *unchecked* here; Engine O had full monodromy in S39.

**S100.4 (what the lemma says about the exotic cases).** *unchecked* (short) + [exact] (`spec100.g`).
- (a) **Where exotic groups can come from.** Every real Galois PSL(2,8)-extension in P needs a special step somewhere in its tower, i.e. a P-point on a special-group cover X_{E,M} → (dial space) of some engine. For one-dial engines these are curves:
  - trinomials: genus 30 (S98.5);
  - fact 7, along the most favourable one-parameter subfamily, the polynomial-map pencil c ↦ T_9 + aT_q + c (8 simple critical values and a 9-cycle at ∞): **X_{PΓL(2,8)} has genus 346** for each of its two classes in A_9 [exact, GAP]. Transpositions act on the 240 cosets without fixed points, and the 9-cycle has type 1³3¹9²⁶. PΓL(2,8) contains no transpositions and 504 elements of order 9.
  - For comparison, the other transitive maximal classes give genus 807 and 2423 (A_9-maximal), 1212 (AGL(2,3)) and 264 (S_3 ≀ S_3). X_{A_9} is the discriminant double cover, of genus 3, and its P-points are dense (P is Euclidean).
  - So each fixed one-dial pencil meets PΓL(2,8) only finitely often over each number field (Faltings). For multi-dial engines, X_{E,M} is a degree-240 cover of a 2- to 4-dimensional dial space. Whether it carries a rational curve through a totally real point is **open**; this is the only constructive possibility left for exotic groups.
- (b) **The goal requires P-points on special covers.** By S98.3 the goal puts every real PSL(2,8)-extension of every number field in P. By (a) this forces P-points on special-group covers of engines, which are themselves an instance of (MS-C). For exotic groups the constructive route is therefore circular, unless some multi-dial X_{E,M} has a P-dense component with totally real members. This explains why Route 4 (S90, S99) failed: a family in a row is not enough, the twists are needed.
- (c) **Scope.** The lemma says nothing about A_9 and S_9 (generic groups). There the obstruction is W1 alone.

**S100.5 (change of approach: proposal and decision).** [decision]
- **(A) Route 3b as a theorem (session 101).** Two halves:
  - (i) **geometric:** uniform constructions cannot dominate very general targets. Make S96.4's expected-dimension count rigorous for towers of bounded depth over ℂ: the Hom scheme from an engine root curve to a fixed curve of genus ≥ 2, against the dial count of the tower;
  - (ii) **group-theoretic:** S100.3–S100.4.
  - **Payoff:** a proved form of W3. Any proof of the goal must use that targets are defined over number fields (as Belyi's theorem does; it is false for very general complex curves), and for exotic groups it must pass through P-points of special covers. This is the plan's milestone-type negative.
- **(B) Route 6: arithmetic (Belyi-type) mechanisms (design in 103).** These are the only mechanisms not covered by the W1/W3 accounting of S100.2. First concrete test, from S100.4(a): does X_{E,PΓL(2,8)} for a multi-dial engine with totally real members contain a rational curve through a totally real point? Candidates are fact 7 (a, c) and the odd Engine S (5, q). Start from the curves in the dial plane where branch points collide, which lowers the genus of the restricted cover.
  - **Payoff:** the first positive-dimensional family of totally real exotic nonic fields in P. This is calibration, not a closed cell: the rational PSL(2,8) cell needs every field.
- **(C) Outside input (Arya, optional).** The cleanest open statement is now short: a field F ⊂ ℝ_alg containing ℚ and closed under real roots of x^n + ax + b (all n; a, b ∈ F): is F real closed, equivalently PRC (S91.2, S98.3)? It extends the MathOverflow post of Nov 30 by the PRC equivalence, which may draw answers from people working on PRC and ample fields.
- **Decision.** 101: (A). 102: audit of S43.1 (queue item 3, scheduled). 103: (B), design and first test. 105: progress check. The question for Arya about (C) is added to Start here §7.
