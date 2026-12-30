# Sessions 103–104 results (frozen)

Frozen Dec 6, 2026, at the end of session 104: the full Sections 0cb and 0cc of `claude/Condensed summary - plan and progress.md` (labels S103.1 … S104.3: Route 6 of the research plan, arithmetic (Belyi-type) mechanisms; rational curves on the special covers X_{E,PΓL(2,8)}, the Belyi items, and the gonality bound for X_{PΓL(2,8)} along the fact-7 pencil). Read only; the condensed summary (one line per session in its Section 0, rows in Section 3), `claude/Claims ledger.md` and `claude/Start here.md` are the living record. Status tags as in the summary.

## 0cb. Session 103 (Dec 6): Route 6, first test: rational curves on the special covers X_{E,PΓL(2,8)} are PSL(2,8)-subfamilies of the engine; fact 7 has none among lines and the natural conics, and their expected dimension is negative

Topic: Route 6 of the research plan (arithmetic, Belyi-type mechanisms), first test from S100.4(a). **Mechanism named:** a rational curve R on the special-group cover X_M → (dial space) of a degree-9 engine E, M = PΓL(2,8), through a totally real point. Its P-points would give a positive-dimensional family of real Galois PSL(2,8)-nonics in P (calibration payoff of S100.5 (B)). The plan's recipe was to lower the genus of the restricted cover by choosing dial curves Γ on which branch points collide. **Test that could fail:** is there any such curve on which the restricted cover has a component of genus 0? First for every degree-9 engine at once (group theory), then for fact 7 (a, c) in detail. **Result:** colliding branch points can never bring the genus to 0. A rational curve on X_M exists only over a dial curve Γ along which the whole family has geometric group PSL(2,8) or PΓL(2,8) (S103.1). For fact 7 such Γ must branch only over the two Chebyshev points (0, ±1) and at infinity (S103.2); no line and no conic through both points works (S103.3); the expected dimension is negative in every degree (S103.4, heuristic). Stop rule met in a stronger form than planned. The mechanism is W1 (dial count), not arithmetic.

**S103.1 (special-cover lemma for degree 9).** [exact] (`cls103.g`, `exact103.g`) + *unchecked* (short reduction).
- **Setting.** E any engine of degree 9 (any number of dials), Γ̃ → (dial space) a curve with normalisation ℙ¹_t (or any curve), G_Γ ⊂ S_9 the geometric monodromy group of the family of degree-9 polynomials along Γ. The pull-back of X_M to Γ̃ has one component per G_Γ-orbit on the 240 cosets S_9/M. A curve R ⊂ X_M whose generic point carries an exotic group (the fibre group over ℂ(R) contains PSL(2,8)) lies over such a Γ, and its group is G_Γ ∩ M^g ⊇ PSL(2,8)^g. The overgroups of PSL(2,8) in S_9 are PΓL(2,8), A_9, S_9.
- **Claim.** If G_Γ is A_9 or S_9, every component of the restricted cover has genus ≥ 1. Genus 1 occurs for exactly one branch datum, three branch points of types (1 2⁴, 1 4², 1 2 6), G_Γ = A_9 and a genus-0 root curve; both 120-orbits then have genus 1.
- **Proof.** Riemann–Hurwitz on the coset orbit: genus ≤ 1 needs Σ ind ≤ 2·(orbit size). The smallest coset index of a nontrivial element is 112 on 240 cosets (type 1 2⁴; transpositions 120) and 56 on 120 cosets, so there are at most 4 branch points. All class multisets of S_9 (240 cosets) and of A_9 (both classes of M, 120 cosets) under the bound were listed (545 and 127). The filters were: class structure constant ≠ 0, and Σ ind on 9 points ≥ 16 (a transitive tuple has a connected root curve). Eleven multisets survived. For each, every product-one tuple with g_1 fixed was enumerated exhaustively and the generated group recorded. Only (1 2⁴, 1 4², 1 2 6) generates A_9 (1536 tuples, coset-orbit genera [1, 1]). The others generate D_9, groups of order 54, 36, 27 or 18, or PSL(2,8) and PΓL(2,8) themselves: (1 2⁴, 1³3², 9) and (1 2⁴, 3³, 9), (1 2⁴, 3³, 1²7). Run times 72 s and under 2 minutes.
- **Consequence.** A rational curve on X_{E,PΓL(2,8)} through a point with exotic group exists only over a **PSL(2,8)-subfamily** of E: a dial curve Γ ≅ ℙ¹ along which the family itself has geometric group PSL(2,8) or PΓL(2,8). The component is then a section, every P-point of Γ is a PSL(2,8)-point, and Γ ≅ ℙ¹ over P suffices. This holds for fact 7, the odd Engine S (5, q), fact 5, T1, trinomials and every other degree-9 row. "Lowering the genus by colliding branch points" (the plan's recipe) cannot reach genus 0 while G_Γ ⊇ A_9, and reaches genus 1 only through the one Belyi datum above.
- PΓL(2,8) cycle types on 9 points (with index): 1³3² (4, outer), 1 2⁴ (4), 1 2 6 (6, outer), 1²7 (6), 3³ (6), 9 (8; 168 inner, 336 outer).

**S103.2 (fact 7, n = 9: where a PSL(2,8)-subfamily can branch).** [exact] (`def103.gp`) + *unchecked* (Newton polygons, short).
- **General principle (any engine).** A nontrivial local monodromy in PΓL(2,8) at a finite dial point b needs defect deg gcd(f_b, f_b′) ≥ 4 (types 1 2⁴ and 1³3² need 4 coinciding pairs or two triple roots; 3³, 1²7, 1 2 6 need 6; 9 needs 8). On every other point of Γ ∩ Δ the contact must be even (trivial monodromy).
- **Fact 7, finite points.** For f = T_9 + aT_q + c, the defect is the number of critical points of g_a = T_9 + aT_q, with multiplicity, of critical value −c. For q = 1, 2, 4, 5, 7, 8, the resultants E1, E2, E3 of R(a, v) = Res_x(g_a′, g_a − v) and its v-derivatives have gcd a⁴ (leading coefficient constant, so no spurious roots). **The only finite points with defect ≥ 4 are (a, c) = (0, ±1)** (T_9 ∓ 1: four double roots and a simple one), with local type 1 2⁴ when Γ crosses all four branches of Δ transversally.
- **Fact 7, infinity** (Newton polygon of f over ℂ((s)), a ~ s^{−m}, c ~ s^{−k}). The types in PΓL(2,8) that can occur are:
  - the c-direction (c dominant, single segment of length 9): 9, 3³ or trivial;
  - the a-direction (finite roots near roots of T_q + λ, λ = lim c/a, plus 9 − q roots of size s^{−m/(9−q)}): 1 2⁴ for q = 1 (m ≡ 4 mod 8), q = 5 (m ≡ 2 mod 4, λ = ±1, both pairs swap), q = 7 (m odd, λ = ±1) and q = 8 (λ = 1, or the two-segment case);
  - 1²7 for q = 2 (7 ∤ m) and q = 7 (two-segment case, 7 ∤ k − m).
  - Boundary cases (collinear Newton points) give trinomial residuals X⁹ + βX^q + γ with at most one double root (gcd(q, 9) = 1), hence nothing new.
- **Consequences.** The outer types 1³3² and 1 2 6 never occur. So the genus-1 datum of S103.1 is impossible for fact 7, and a PSL(2,8)-subfamily of fact 7 has group PSL(2,8) unless an outer 9-cycle sits at the c-direction. Its branch points lie over (0, ±1) and over the line at infinity only, with types in {1 2⁴, 3³, 9} plus 1²7 for q = 2, 7.
- **Branch data that generate PSL(2,8) from these types** (exhaustive, `psl103.g`, root-curve genus g ≤ 2):
  - genus 0: (2, 3³, 7) and (2, 7, 7), both needing q = 2 or 7;
  - genus 1: (2, 3³, 9), (3³, 3³, 7), (2, 7, 9), (7, 7, 7), (2, 2, 2, 3³), (2, 2, 2, 7);
  - genus 2: (3³, 3³, 9), (3³, 7, 9), (2, 9, 9), (7, 7, 9), (2, 2, 3³, 3³), (2, 2, 3³, 7), (2, 2, 2, 9), (2, 2, 7, 7);
  - outer 9-cycles: (9_out, 9_out, 2) gives PΓL(2,8) (g = 2).
  - Pure-involution data with ≤ 4 points, and (2, 2, 9), give only D_9 (`exact103.g`).

**S103.3 (fact 7: lines and the natural conics give at most D_9).** *unchecked* (short, complete given S103.2).
- **Lines.** A non-vertical line meets {(0, ±1)} at most once and the line at infinity once. So it has at most two branch points, its group is cyclic, and it is not transitive with a 1 2⁴ point. A vertical line a = a_0 branches only at c = ∞ unless a_0 = 0. So **the only line is a = 0** (Chebyshev, D_9, data (2, 2, 9)).
- **Conics through both (0, 1) and (0, −1).** The one-parameter family a = κ(c² − 1), tangent to the line at infinity at the a-direction, has at most three branch points: two of type 1 2⁴ and one at infinity. The product of two involutions generates a dihedral group, so the family has group ⊆ D_9. For q = 2 its infinity type is 1²7, so it is not even that.
- In general every PSL(2,8)-subfamily of fact 7 must pass through the c-direction point (types 3³, 9) or, for q = 2, 7, through an a-direction point with a 7-cycle. It must also have a ≠ const, hence another point at infinity.

**S103.4 (expected dimension, and what counts as P-dense).** *unchecked* (heuristic count; Castelnuovo–Severi standard).
- **Count.** A rational curve Γ of degree e in an N-dial engine whose coefficients are linear in the dials has (N + 1)(e + 1) − 4 parameters. Its root curve has genus g_gen(e) for general Γ. Being a PSL(2,8)-subfamily with b branch points and root-curve genus g costs about g_gen(e) − g (nodes) plus 16 + 2g − b (merging simple branch points), and b ≤ 4 + g/2.
  - Expected dimension ≈ (N + 1)(e + 1) − 16 − g_gen(e) − (g − b + 4 + …) ≤ (N + 1)(e + 1) − 16 − g_gen(e).
  - Check: the linear space of all nonics (N = 9, e = 1, g_gen = 0) gives 4, which is the actual dimension of the (2, 2, 2, 3³) PSL(2,8) pencils (4 branch points + 3 − 3).
  - Fact 7 (N = 2): 3e − 13 − g_gen(e). For q = 2 with one a-direction point of order m (7-cycle) and the c-direction of order K (type 3³), e = m + K, g_gen = 5m + 4K − 2 (bidegree (9, e) has p_a = 8(e − 1); the two infinity singularities have δ = 3(m − 1) and 4K − 3). That gives −2m − K − 11 ≤ −e − 11 < 0 in every degree.
  - Engines with nonlinear dials (fact 5: coefficients cubic in the dials) are worse. A non-negative count needs roughly N + 1 ≥ 8 linear dials, i.e. essentially the space of all nonics, which is the problem itself.
- **Reading.** Route 6's special-cover test is governed by the dial count (W1), not by arithmetic. A PSL(2,8)-subfamily is a complex-geometric object, so Belyi-type arithmetic cannot create one where the count forbids it. The arithmetic content of S100.4 is in the non-rational components, whose P-points are again an instance of (MS-C) (S100.4(b)).
- **P-density is about P-gonality, not genus.** A curve with a P-map of degree ≤ 8 to ℙ¹ and smooth real points has dense P-points (fact 3, as in S85.2). So S100.4's genus 346 along the fact-7 pencil excludes rational curves and, over number fields, infinitude (Faltings), but not P-density.
  - Castelnuovo–Severi against the primitive degree-120 map to the A_9-quotient Z (genus g_Z) gives: a component with a map of degree d ≤ 8 has genus ≤ 120 g_Z + 119(d − 1).
  - For the fact-7 pencil (Z = X_{A_9}, g_Z = 3) the bound is 1193. That does not exclude d ≤ 8 at genus 346, so **the P-gonality of X_{PΓL(2,8)} along the fact-7 pencil is open**. It is a concrete test that could fail; a map of degree ≤ 8 would give infinitely many real PΓL(2,8)-nonics in P.

**S103.5 (decision).** [decision]
- **Route 6, first test: done, negative.** The stop rule (every collision curve has genus ≥ 2 on the restricted cover) is met in a stronger form. Every curve with G_Γ ⊇ A_9 has genus ≥ 1 on every degree-9 engine, and ≥ 2 on fact 7, since the genus-1 datum needs an outer type 1 2 6 that fact 7 never produces. Rational curves need PSL(2,8)-subfamilies, which fact 7 lacks in degree ≤ 2 (lines; conics through both Chebyshev points) and which have negative expected dimension in all degrees (heuristic).
- The odd Engine S (5, q) (3 dials, nonlinear in t = tan(θ/2)) falls under S103.1. Its PSL(2,8)-subfamilies have the same negative count; its defect-≥ 4 locus was not computed.
- **Next:** 104: Route 6 continued.
  - (a) Short: check that the plan's remaining items (Belyi maps of the target curves C_E, fibres of 3-point covers over P-points) are maps C → ℙ¹ with fibre algebras, hence covered by S96.2 (W3).
  - (b) The test S103.4 opened: a lower bound for the P-gonality of X_{PΓL(2,8)} along the fact-7 pencil (genus 346; e.g. point counts over F_q, since a degree-d map over F_q forces #Y(F_q) ≤ d(q + 1); or a smaller-index special cover).
  - 105: progress check. 107: audit queue item 4.

## 0cc. Session 104 (Dec 6): Route 6 continued: the Belyi items restate the problem (W3), and X_{PΓL(2,8)} along the fact-7 pencil has geometric gonality ≥ 14 (tropical bound from the a → 0 degeneration), so no fact-3 pencil makes it P-dense

Topic: the two items S103.5 left for Route 6. **Mechanism named (b):** a P-map of degree ≤ 8 from X_a := X_{PΓL(2,8)} of the fact-7 pencil c ↦ T_9 + aT_q + c (degree 240 over the c-line, genus 346, S100.4) to ℙ¹; by fact 3 it would make P-points dense and give infinitely many real PΓL(2,8)-nonics in P (S103.4). **Test that could fail:** a lower bound ≥ 9 for the geometric gonality of X_a. The plan proposed point counts over F_q; those bound only F_q-gonality, so a degeneration bound was used instead. **Result:** gon_ℂ(X_a) ≥ 14 for all but finitely many a (S104.2). The mechanism is dead for generic a. Item (a) is W3 (S104.1). Route 6 is closed (S104.3).

**S104.1 (Belyi items are W3; a dessin form of the goal).** *unchecked* (short).
- **Belyi maps of target curves.** A Belyi map β: C → ℙ¹ over a number field F ⊂ P is a map from the target curve with fibre algebras. A P-point of C is a dial value t ∈ P whose fibre algebra has a real factor of degree 1, i.e. a real root in P of a rigid one-dial engine of degree deg β ≥ gon_F(C). Degree ≤ 8 is fact 3 (S85.2, S96.3); otherwise this is the curve form through a map C → ℙ¹, which restates the problem in degree deg β (W3: S96.2, S101 (3b)). Rigidity (three branch points, no moduli) changes nothing: one value t is needed, and the fibres over P-points are again arbitrary twists.
- **Fibres of 3-point covers over P-points:** the same statement with C replaced by the cover.
- **Dessin form.** Call a cover β: Y → ℙ¹ over F ⊂ P *absorbed* if every real point of Y over a P-point of ℙ¹ is a P-point.
  - (i) Absorbed covers are closed under composition. A right factor of an absorbed cover is absorbed: if φ∘β is absorbed and s ∈ P, then β⁻¹(s) ⊂ (φ∘β)⁻¹(φ(s)).
  - (ii) **Goal ⟺ every 3-point cover defined over a number field inside P is absorbed.** (⇐) Let C/P be a curve with a smooth real point; it is defined over a number field F ⊂ P. Take a nonconstant f: C → ℙ¹ over F; by Belyi's construction φ∘f is a 3-point cover for a polynomial map φ over F. By (i), f is absorbed. f is nonconstant on the real branch through the smooth real point, so f(C(ℝ)) contains an interval; take t ∈ P in it. A real point over t is a P-point, so MS-C (S91.2) holds. (⇒) is trivial.
  - The toolkit's absorbed 3-point covers: x^D (cyclic), the trinomial normal form x^D + sx + s (fact 2), Chebyshev T_n (fact 7 with a = 0; outside [−1, 1] through cosh of a number in P, as recorded Dec 6), and every cover of degree ≤ 8 (fact 3).
- **Payoff:** none new. The dessin form is MS-C written with rigid one-dial engines; it does not separate cases.

**S104.2 (gonality of X_{PΓL(2,8)} along the fact-7 pencil).** [exact] (`deg104.g`, `tw104.py`, `cert104.py`) + cited (Baker's specialization lemma, Algebra & Number Theory 2008; treewidth ≤ divisorial gonality for finite and metric graphs, van Dobben de Bruyn–Gijswijt, Algebraic Combinatorics 2020) + *unchecked* (admissible-cover limit, short).
- **Claim.** For q ∈ {1, 2, 4, 5, 7, 8} and all a ∈ ℂ outside a finite set (depending on q), X_a has gonality ≥ 14 over ℂ. Hence it has no map of degree ≤ 13 to ℙ¹ over P either.
- **Degeneration a → 0.** The critical values of T_9 + aT_q are ±1 + a·cos(qkπ/9) + O(a²) at the critical points near cos(kπ/9), k = 1, …, 8 (k odd for one sign, even for the other).
  - They are distinct at first order for every q here: qk ≡ ±qk′ (mod 18) forces k ± k′ ≡ 0 (mod 9), which needs opposite parities.
  - So the stable limit of the base is ℙ¹_c with nodes at c = ±1 (and the point ∞), plus two bubbles ℙ¹_u, u = (c ∓ 1)/a, each carrying 4 branch points.
  - Label the 9 roots over c_0 ∈ (−1, 1) in increasing order; the dessin of T_9 is a path. The bubble monodromies are the disjoint transpositions (12), (34), (56), (78) and (23), (45), (67), (89). The main component carries the Chebyshev data (τ₊, τ₋, 9-cycle), group D_9. The global group is S_9.
  - In characteristic 0 the stable limit of the coset cover is the admissible cover with these local data (Harris–Mumford).
- **Dual graph G** (bipartite, no loops).
  - Vertices: the orbits of D_9 (23 orbits) and of each (C_2)⁴ (16 + 16 orbits) on the 240 cosets.
  - Edges: the cycles of τ₊ and τ₋, 128 + 128 = 256 (232 as a simple graph).
  - Genus check [exact]: the components have genera 0 (main), 5 (bubble orbits of size 16) and 1 (size 8), Σ g_v = 144; b₁ = 202; total 346, the generic genus.
- **Treewidth.** G has a K_15 minor: 15 connected, pairwise adjacent branch sets (`minor104.txt`, checked independently of the search). So tw(G) ≥ 14; the heuristic upper bound is 16.
- **From the graph to the curve.**
  - A degree-d map X_a → ℙ¹ over the algebraic closure of ℂ((a)) is defined after a finite base change. Its divisor then specializes to a degree-d divisor of rank ≥ 1 on the dual graph of a regular semistable model, which is a subdivision of G (Baker).
  - Hence d ≥ dgon(subdivision) ≥ tw(subdivision) = tw(G) ≥ 14.
  - The locus {a : gon(X_a) ≤ 13} is Zariski closed in the a-line of smooth members and misses the generic point, so it is finite.
- **Controls** (same scripts, other subgroups M; gonality known): point stabiliser S_8 (the root curve, genus 0): a tree, tw 1. A_9 (genus 3, hyperelliptic): tw 2. Pair stabiliser (genus 9): tw 3.
- **Comparison.** Castelnuovo–Severi (S103.4) allowed d ≤ 8 up to genus 1193. The degeneration bound is far stronger here because the genus sits in a graph with a large complete minor.
- **What it does not say.**
  - P-points of X_a can still come from steps other than fact 3: gonality ≥ 14 is not non-density, and Route 5's remark stands (no non-density technique over P).
  - Finitely many a per q are not covered.
  - It says nothing about the 2-dial surface X_{fact 7, PΓL(2,8)} (whose covering gonality is the relevant invariant).
- **Method.** This is the first certified gonality bound ≥ 9 on a frontier curve. The tool (tropical gonality of an admissible-cover degeneration, plus a minor certificate) applies to every special cover of a one-dial family that has a degenerate member, and it takes seconds.

**S104.3 (decision).** [decision]
- **Route 6: closed.** Rational curves on special covers are a dial-count question (W1, S103). Belyi maps and 3-point fibres are the curve form (W3, S104.1). The P-gonality mechanism fails on the fact-7 pencil covers for all but finitely many a (S104.2).
- The test planned in S103.5 (point counts over F_q) was replaced: it bounds only F_q-gonality, while a P-map of degree d is defined over some number field and reduces to maps over every residue field.
- **Next:**
  - 105: progress check. Expected verdict: no change since S95 in the frontier and since S51 in the table, the fourth check in a row; a change of approach is due there.
  - 107: audit queue item 4 (S91.1–S91.3, S92.2).
  - Open items: offset towers of growing depth; the defect-≥ 4 locus of the odd Engine S (5, q); covering gonality of the multi-dial special covers (the same tool on a 2-parameter degeneration).
