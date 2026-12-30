# Sessions 97–98 results (frozen)

Frozen Dec 5, 2026, at the end of session 98: the full Sections 0bv and 0bw of `claude/Condensed summary - plan and progress.md` (labels S97.1 … S98.6: the scheduled audit of S82.1, and Route 5 of the research plan, calibration by attempted disproof). Read only; the condensed summary (one line per session in its Section 0, rows in Section 3), `claude/Claims ledger.md` and `claude/Start here.md` are the living record. Status tags as in the summary.

## 0bv. Session 97 (Dec 5): scheduled audit of S82.1 (simple-layer reduction): confirmed

Topic: the scheduled audit (Start here §5; ledger audit queue item 2). A fresh agent got only the claim, facts F1, F2, F3, F7, and the definitions ("real" = inside ℝ; "totally real" relative to σ0 only; m(S); (RG_S)). It did not get the original argument and was told not to open project files, and it re-derived (i), (ii), (2) ⇔ (3), (3) ⇔ (4) and remarks (b)–(d). (1) ⇔ (2) is S81.1, audited in session 92. The comparison with the original text (81–82 archive, Section 0bg) was done afterwards in the main session. **Verdict: confirmed**, with three minor presentational gaps and one sharpening. Nothing closed; the open-case table is unchanged.

**S97.1 (audit of S82.1: verdict).** *unchecked* (independent re-derivation) + [exact] for (b), (d) (`rem97.g`).
- **(i) Real cyclic layers, every prime p.** The auditor's route:
  - F1 gives ζ_p ∈ P(i). K ∩ P(i) ⊂ ℝ ∩ P(i) = P, so K and P(i) are linearly disjoint, and conjugation c commutes with a generator τ of Gal(K(i)/P(i)).
  - Write K(i) = ⊕ V_j, the ζ^j-eigenspaces of τ. Since c(ζ) = ζ^{−1}, c maps V_j to V_{−j}, so c(β) = uβ^{−1} for a Kummer generator β ∈ V_1. Then u = β·c(β) = |β|² ∈ P_{>0}.
  - Normalise by √u (F2 with D = 2, or F3). Then y = Re β′ is fixed by c, so y ∈ K, and y ∉ P because it has nonzero components in V_{±1} ≠ V_0 (p ≥ 3).
  - Writing β′ = e^{iφ}, T_p(y) = cos(pφ) = Re β′^p ∈ P, so F7 with a = 0 gives y ∈ P. Contradiction.
  - The original normalises by |a| = s^p (F2 with a = 0) instead of √u and reaches the same generator 2cos((θ + 2πk)/p). Both routes are correct.
- **(ii), (iii):** re-derived exactly as in the original. Only the top quotient (a maximal normal subgroup) is used. **No composition series inside ℝ is needed**, which settles the queue's second check: every subfield of a real M is automatically real.
- **(2) ⇔ (3)** is exact with the σ0-relative definition; other orderings of P never enter. This is the definition S81.1 and S92.2 use (P·ι(L)/P totally real means every P-embedding is real).
- **Gaps found (all minor, none affecting the statement):**
  - (g1) The original's "β ∉ P (otherwise γ ∈ P(i))" needs one more line: if β ∈ P, then γ is a root of x² − βx + 1, and since |β| ≤ 2, √(β² − 4) = i√(4 − β²) ∈ P(i) (F2 with D = 2). Or use the eigenspace argument above.
  - (g2) The original states c(a) ≡ a^{−1} mod p-th powers but never uses it after normalising |a| = 1. It is true (Kummer pairing equivariance), but not needed.
  - (g3) Remark (d) should say "A_9 or PSL(2,8), or trivial (f splits over P)". H is not normal in G a priori; transitivity follows because every orbit of size k gives a subgroup of index k, so each orbit has size 1 or ≥ 9 by (ii).
- **The auditor's side remark (consistent with S81.4 / S92.2, nothing to change):**
  - With σ0-relative definitions, (2) ⇒ (1) is not a general fact about subfields of ℝ. For example, iterate "adjoin all real Galois extensions" starting from ℚ. The limit has no proper real Galois extension, but it does not contain ∛2.
  - That field violates F1 (and F2), so S81.1's (2) ⇒ (1) must use the facts. It does: S92.2 uses F1, F2 and Moret-Bailly, and S81.4 already records that (B) ⇒ (A) is not formal.

**S97.2 (sharpening: solvable layers need only F1, F2 with D = 2, and F7).** *unchecked* (short; from S97.1).
- The Kummer argument of S97.1 works for every odd prime p, including p = 3, 5, 7. p = 2 needs only real square roots.
- **So "P has no nontrivial real Galois extension with solvable group" holds for any subfield of ℝ satisfying F1, F2 (D = 2) and F7 (a = 0).** F3 is not needed for it.
- F3 enters S82.1 only in (ii), to exclude subgroups of index ≤ 8, i.e. to get m(S) ≥ 9.
- The reduction "(3) ⇔ (RG_S) for every nonabelian simple S" therefore holds with F1, F2, F7 alone. The bound m(S) ≥ 9 is F3's contribution.

**S97.3 (remarks (b)–(d), exact).** [exact] (`rem97.g`, GAP 4 from passagemath-gap, 3 s).
- Transitive groups of degree 9 or 10 with no proper subgroup of index ≤ 8 are primitive: block stabilisers have index 3, or 2 and 5.
- Among the primitive groups:
  - Degree 9: 11 groups. The perfect ones are PSL(2,8) and A_9, both with least index 9. The affine groups, PΓL(2,8) and S_9 have least index 2 or 3.
  - Degree 10: 9 groups. The perfect ones are A_5 (least index 5), PSL(2,9) (6) and A_10 (10).
- So a totally real nonic over P has group PSL(2,8) or A_9, and a totally real decic has group A_10 (remarks (b), (c)).
- Normal subgroups: S_9 has 1, A_9, S_9; PΓL(2,8) has 1, PSL(2,8), PΓL(2,8). This is consistent with (d) as corrected in (g3).

**S97.4 (decision and next).** decision.
- **S82.1 audited: confirmed** (ledger). The reduction chain (A) ⟺ (B) ⟺ (RG_S) for all S with m(S) ≥ 9 now has both of its own links audited (S81.1 in session 92, S82.1 in session 97). S43.1 (queue item 3) is the next audit, in session 102.
- **Next:**
  - session 98: Route 5 (calibration by attempted disproof, one session), as planned;
  - then Route 4 (PSL(2,8), at most two sessions) and the rest of Route 3b.

## 0bw. Session 98 (Dec 5): Route 5, calibration by attempted disproof: no soft invariant survives; P real closed ⟺ P is PRC ⟺ P absorbs generic S_d fibres

Topic: Route 5 of the research plan. Look for a property of fields that holds for ℚ, is preserved by every admissible step, and fails for ℝ_alg (equivalently, is violated by an explicit decic with 2 real roots). Every candidate is a property of a subfield F ⊂ ℝ_alg, because P is a field. In Galois terms F = ℚbar^H with c ∈ H. The test object is the pair x^10 − x − 1 (a trinomial, so its real roots are in P by fact 2) and x^10 − x^3 − 1 (open). Both have group S_10, exactly 2 real roots and squarefree discriminant, so every ramification is a single tame transposition [exact, `dec98.gp`]. **Result: the stop rule is met. Every candidate class dies by fact 2 (fact 3 only for one explicit kill). The calibration gives a new equivalent form of the goal (S98.3): P is real closed ⟺ P is PRC ⟺ P absorbs the real roots of generic S_d polynomials over the number fields inside it.** The open-case table is unchanged.

**S98.1 (local, archimedean, height and cohomological invariants are void).** *unchecked* (short; standard inputs).
- **Finite places.** Every field F with L ⊆ F ⊆ ℝ_alg satisfies D_w ∩ G_F = 1 for every place w of ℚbar above a prime p. So the algebraic part of every p-adic completion of F is algebraically closed.
  - (i) D_w ∩ G_{ℚ^solv} = 1. Every finite extension N of ℚ_p is solvable, hence a tower of cyclic layers. Adjoin μ_ℓ (globally abelian); then a cyclic ℓ-layer over K_w ∋ ζ_ℓ is K_w(a^{1/ℓ}). Replace a by a global a′ ∈ K close to a: a′/a is an ℓ-th power, so K(a′^{1/ℓ})_w ⊇ K_w(a^{1/ℓ}). By induction some solvable M/ℚ has M_w ⊇ N.
  - (ii) G_L/G_{ℚ^solv} = ⟨c⟩ ≅ ℤ/2, so D_w ∩ G_L injects into ℤ/2. D_w ≅ G_{ℚ_p} is torsion-free, since ℚ_p is not orderable (Artin–Schreier). So D_w ∩ G_L = 1, and the same holds for every F ⊇ L.
  - Consequently any invariant built from decomposition, inertia or ramification data of F at finite places takes the same value on P and on ℝ_alg. It already fails to see the difference between L and ℝ_alg.
- **Archimedean.** Fact 2 with D = 2 makes P Euclidean: the positives are exactly the squares, so P has exactly one ordering, as ℝ_alg does. Real-root counts are excluded separately (landscape §3; fact 7 reaches every signature).
- **Heights.** L contains 2^{1/n}, of height (log 2)/n → 0. So the Bogomolov and Northcott properties already fail for L.
- **Galois cohomology.** cd G_{ℚ^solv} ≤ 1 (it contains ℚ(μ_{p^∞}) for every p; Serre, *Galois Cohomology* II.4), so vcd F ≤ 1 for F ⊇ L. With a unique ordering, H^n(F, ·) for n ≥ 2 (Brauer group included) is determined by the ordering, as for ℝ_alg. H^1 is the problem itself.

**S98.2 (composition-factor invariants: exact for bounded degree, dead under fact 2).** *unchecked* (short) + [exact] inputs (`dec98.gp`).
- **Definition.** For a set 𝒮 of finite simple groups let ℚ^{(𝒮)} be the compositum of all Galois extensions of ℚ whose composition factors lie in 𝒮 (it is closed under 𝒮-extensions), and F_𝒮 = ℝ ∩ ℚ^{(𝒮)}.
  - A real α lies in F_𝒮 iff the Galois closure of ℚ(α) over ℚ is an 𝒮-group (quotients of 𝒮-groups are 𝒮-groups).
  - F_𝒮 is closed under a step over a subfield E ⊂ F_𝒮 whenever the step's group over the Galois closure of E is an 𝒮-group: the new closure is an extension of an 𝒮-group by a subdirect product of conjugates of that group.
- **Bounded degree: a genuine invariant.** Let 𝒮_8 = {C_2, C_3, C_5, C_7, A_5, A_6, A_7, A_8, PSL(2,7)}, the composition factors of subgroups of S_8. Then the closure P_3 of ℚ under real roots of polynomials of degree ≤ 8 (fact 3 alone) lies in F_{𝒮_8}. So P_3 is not real closed: 2^{1/11} ∉ P_3, and the real root of x^11 − x − 1 is not in P_3. The method is not empty. It measures exactly what unbounded steps add.
- **Fact 2 forces 𝒮 ⊇ cyclic ∪ alternating.**
  - x^p − 2 (fact 2 with a = 0) has a real root and composition factors C_p.
  - x^n − x − 1 has group S_n (Osada 1987, all n; [exact] here for 5 ≤ n ≤ 11) and a real root (1 real root for odd n, 2 for even n).
  - Fact 3 adds PSL(2,7): x^7 − 7x + 3 has group PSL(2,7) and 3 real roots [exact].
- **Fibre lemma (*unchecked*, standard inputs).** If 𝒮 ⊇ {C_2} ∪ {A_d : d ≥ d_0}, then F_𝒮 is PRC with one ordering. Every geometrically integral curve C over F_𝒮 with a smooth real point x_0 has F_𝒮-points arbitrarily close to x_0.
  - C is defined over a number field E ⊂ F_𝒮.
  - Choose f: C → ℙ¹ over E of degree d ≥ d_0 from a general pencil in a very ample system. It has simple branching, so its geometric monodromy is S_d, and it is unramified at x_0.
  - Hilbert subsets of E are dense at the real place, so some t ∈ E near f(x_0) has fibre with group S_d over E. By the implicit function theorem the fibre has a real point x_t near x_0.
  - The Galois closure of E(x_t) over ℚ is an extension of Gal(Ẽ/ℚ) (an 𝒮-group) by a subdirect product of copies of S_d. So x_t ∈ C(F_𝒮).
- **Dead under fact 2.** By S91.2, a subfield of ℝ_alg that is PRC and closed under fact 2 is real closed. Through the twisted trinomial curve C_K: a point gives a trinomial over F with root field K, and the S91.1 reduction to r ≤ 2 uses only density and real square roots.
  - So F_𝒮 is closed under fact 2 only if F_𝒮 = ℝ_alg.
  - Concretely, 𝒮 = cyclic ∪ alternating ∪ {PSL(2,7)} misses PSL(2,8): the primary test polynomial (PSL(2,8), r = 9) has real roots outside F_𝒮. Hence there are a, b ∈ F_𝒮 such that x^n + ax + b has a real root outside F_𝒮.
  - This kill is not constructive (S98.5). Explicitly, the candidate "exclude PSL(2,8)" also dies by S48, since PSL(2,8) nonics with r = 1 exist over ℚ.

**S98.3 (calibration theorem; a new equivalent form of the goal).** *unchecked* (short; S91.1, S91.2 and the fibre lemma).
- **Theorem.** Let F ⊆ ℝ_alg contain ℚ and be closed under fact 2 (all D, including D = 2). The following are equivalent:
  - (a) F is real closed;
  - (b) F is PRC, i.e. (MS-C) holds for F;
  - (c) **(MS-Sym_{≥d_0})** for some (equivalently every) d_0: for every number field E ⊂ F and every g ∈ E[x] of degree d ≥ d_0 with Gal(g/E) = S_d, the real roots of g lie in F.
- **Proof.**
  - (a) ⇒ (c) is trivial, and (b) ⇒ (a) is S91.2.
  - (c) ⇒ (b): in the fibre lemma, take a plane model (u, v) of C with u = f, birational near x_0. The coordinate v(x_t) is a real root of a polynomial over E of degree d with group S_d, so it lies in F by (c).
- **For P:** the goal ⟺ (MS-Sym). **Exotic groups (PSL(2,8), M_11, …) never need separate treatment**: they are absorbed through PRC and Tschirnhaus, once P absorbs the generic S_d fibres of large degree over number fields. This is a weaker-looking form of the goal than (RG_S) (S82.1): only symmetric groups, only number-field bases, only large d. It is not a reduction in difficulty. g is arbitrary, and over P its group can drop to A_d or smaller.
- **Cross-check of S81.1 ((A) ⇒ goal) by a route avoiding Moret-Bailly.** If ℚ^{tr} ⊆ P, then P is PRC: ℚ^{tr} is PRC (Pop), and algebraic extensions of PRC fields are PRC (Prestel). So P is real closed by (b) ⇒ (a). This agrees with S81.1 and S92.2.
- **Consequence for disproof.** P ≠ ℝ_alg ⟺ some geometrically integral curve over P with a smooth real point has no P-points near it. By S85.2 such a curve has genus ≥ 6 (bielliptic if 6). It has no P-rational map of degree ≤ 8 (fact 3), and none of degree 9 with fibres having ≤ 3 real points (S48). Every known non-density technique (Faltings, Mordell–Weil finiteness, Chabauty, Northcott) needs a finitely generated field or the Northcott property. P has neither: it is not finitely generated, and S98.1 shows Northcott fails. **A disproof needs a Diophantine non-density theorem over an infinite, non-Hilbertian, locally algebraically closed field; no such technique is known.** P is not Hilbertian: x^D + x + t with D odd is irreducible over P(t), but by fact 2 every specialisation has a root in P.

**S98.4 (parameter, resolvent-degree and branch-count invariants are vacuous).** *unchecked* (elementary).
- **Parameters.** Every finite extension F(β)/F is a fibre, at an F-point, of a one-parameter family defined over ℚ.
  - Write the coefficients of the minimal polynomial of β as h_i(θ), where θ is a primitive element of the field they generate and h_i ∈ ℚ[t]. Then x^n + Σ h_i(t)x^{n−i} at t = θ is the polynomial.
  - So "number of parameters of the steps" is not an invariant of individual fields. The parameter-count obstructions that do exist (ed, RD, Buhler–Reichstein) concern uniform constructions; that is W3 and S41.1.
- **Branch points.** Every number field K is a factor of a fibre of a three-point cover over a ℚ-point: compose its minimal polynomial, viewed as a map ℙ¹ → ℙ¹, with a Belyi map. So branch-point counts are not invariants either.
- **Linear k-dial families** (the shape of every admissible step) reduce to the PRC question for their Tschirnhaus targets, hence to S98.3.

**S98.5 (fact 2 meets exotic groups only finitely often over each number field).** [exact] (`tri98.gp`, `tri98b.gp`, `gen98.g`).
- **Normal form.** Every trinomial x^n + ax + b over ℚ with ab ≠ 0 is a rescaling of y^n + sy + s with s = a^n/b^{n−1}, and s = −y^n/(y + 1) has branch cycles of types (n), (2), (n − 1, 1) over s = 0, s_0, ∞. The square-discriminant members are rationally parametrised:
  - n = 9: s = (w² − 3^18)/2^24;
  - n = 11: s = −(w² + 11^11)/10^10.
- **The cover over the w-line.** Its monodromy is A_n, with branch cycles (n), (n), ((n − 1)/2, (n − 1)/2, 1) [exact, GAP]. Genera of X_M for the maximal subgroups M:
  - n = 9: PΓL(2,8) (two classes): 30 each; 3³:S_4: 70; 3²:SL(2,3): 216; intransitive A_8: 3, S_7: 10, (A_6 × A_3):2: 22, (A_5 × A_4):2: 33;
  - n = 11: M_11 (two classes): 777 each; intransitive A_10: 4, S_9: 18, and larger values for the others.
- **Consequence.** By Faltings, over every number field only finitely many square-discriminant nonic (undecic) trinomials have a group other than A_9 (A_11), or are reducible. The scans agree:
  - n = 9: 19,530 irreducible members with w = m/k, |m| ≤ 400, k ≤ 40: all A_9 with r = 1. A square discriminant forces an even number of complex pairs, and a trinomial has ≤ 3 real roots, so r = 1.
  - n = 11: 2,242 members, all A_11 with r = 3.
  - The integer box |a|, b ≤ 1500 gives 20 (A_9) and 3 (A_11).
- So the kill in S98.2 cannot be made explicit through specialisations of fact 2 over number fields. Exotic groups enter P only through P-points of twisted trinomial curves (Tschirnhaus), which is the open problem itself.

**S98.6 (decision).** decision.
- **Route 5 closed: stop rule met.** These candidate classes all die by fact 2: local, archimedean, height, cohomological, composition-factor, parameter-count and branch-count (fact 3 for one explicit kill, fact 7 not needed).
- **Calibration.** A disproof must show that P is not PRC (S98.3), i.e. prove non-density of P-points on a specific curve of genus ≥ 6 with P-gonality ≥ 9. The assessment "more likely true than false" (plan §1, landscape §3) stands, and no soft obstruction exists to look for.
- **New form for the ledger:** (F) (MS-Sym) ⟺ PRC ⟺ goal, using fact 2 only (plus Hilbert irreducibility over number fields).
- **Effect on the order.**
  - Route 4 (PSL(2,8)) is group-specific. S98.3 says exotic groups are absorbed by PRC rather than attacked one at a time; with S90.1 (rigid families never totally real) and S98.5 (fact 2 meets PΓL(2,8) only on a genus-30 curve), it is cut to one session (99), aimed at its one untested item: a real (2,2,2,3) family and whether a toolkit row contains it.
  - Session 100: progress check; if the frontier and the table have not changed, propose a change of approach (candidate: Route 3b stated as a theorem about PRC). Session 101: rest of Route 3b. Session 102: audit of S43.1.
