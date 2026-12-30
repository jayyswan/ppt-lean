# Sessions 109-110 results (frozen)

Frozen Dec 6, 2026, at the end of session 110: the full Sections 0ch and 0ci of `claude/Condensed summary - plan and progress.md` (labels S109.1 … S110.5: research plan §4b Direction 2, the trinomial incidence I_{C,n,m}, its MRC quotient 𝒢_C = (Cⁿ × Γ_n)/S_n and the cone structure at the degenerate locus; the session-110 progress check and Direction 4, how a real cyclic layer of prime degree enters a tower of trinomial steps, with the parity lemma, the block curves Z_{K,m} and the sextic x⁶ + 49x − 49). Read only; the condensed summary (one line per session in its Section 0, rows in Section 3), `claude/Claims ledger.md` and `claude/Start here.md` are the living record. Status tags as in the summary.

## 0ch. Session 109 (Dec 6): Direction 2, the trinomial incidence I_{C,n,m}: its MRC quotient is (C^n × Γ_n)/S_n, canonically polarised for every m; the degenerate locus is the vertex of a cone over the frontier curve Γ_{A_0}; stop rule met

Topic: research plan §4b, Direction 2 (Moret-Bailly with control of the Galois group). **Object:** I = I_{C,n,m} = {(D, f) : D an effective divisor of degree n on C, f ∈ L(mH), the characteristic polynomial of f on D a trinomial up to translation}. **Mechanisms named:** (i) degenerate-then-deform: when f − β vanishes on D the characteristic polynomial is xⁿ, so I has P-points for free there; leave the degenerate locus along a P-rational curve or a low-degree P-pencil through real points; (ii) growth: with the algebra of D free, the dimension of I grows with m; test whether I becomes rationally connected or Fano. **Tests that could fail:** the local multiplicity of I at degenerate points (exact, model case), the structure of I as m grows, and the arc analysis at the degenerate locus. **Result: negative on both, with a structure theorem.** I is, birationally, a bundle with rational fibres (G_m × affine space) over 𝒢_C = (Cⁿ × Γ_n)/S_n, where Γ_n ⊂ ℙ^{n−2} is the smooth complete intersection of type (2, 3, …, n − 2) of ordered trinomial roots (S109.1). 𝒢_C has canonical singularities and ample canonical class for g ≥ 2, n ≥ 5, independent of m (S109.2). At a reduced degenerate point I is a cone over Γ_{A_0} (multiplicity (n − 2)!, exact in a model case), and any arc leaving it already gives a trinomial generator of A_0 (S109.3). Non-reduced degenerate points are smooth but étale-local, and P-rational curves through them are S96.2 root curves through the dial origin (S109.4). Stop rule met; nothing closed; the open-case table is unchanged.

Notation: C/P is smooth, projective, geometrically integral of genus g with C(ℝ) ≠ ∅; H a P-rational divisor of degree h; ℓ = h⁰(mH); n ≥ 5. A_D is the algebra of D, and A_D ≅ ∏ P(c) when D is reduced. "Trinomial up to translation" means that the values of f on D, centered, have e_2 = … = e_{n−2} = 0 (n − 3 conditions), so the expected dimension of I is n + ℓ − (n − 3) = ℓ + 3.

**S109.1 (structure: I ⇢ 𝒢_C = (Cⁿ × Γ_n)/S_n).** *unchecked* (short) + [exact mod p] (`gam109.sing`) + [exact] (genus identities).
- **The curve Γ_n.** Γ_n = {[v] ∈ ℙ^{n−2} : Σ v_i = 0, e_2(v) = … = e_{n−2}(v) = 0}, the projectivised ordered roots of x^n + ax + b with (a, b) ≠ (0, 0).
  - It is a smooth complete intersection of type (2, 3, …, n − 2), of degree (n − 2)! and genus g_n = (n − 2)!(n² − 5n + 2)/4 + 1: 4, 49, 481, 4681, 47 881, 524 161 for n = 5 … 10 (K = O((n² − 5n + 2)/2), ample for n ≥ 5).
  - Smoothness: a trinomial with (a, b) ≠ (0, 0) has at most one double root (x₀ = −nb/((n − 1)a)), the coefficient map ℂⁿ → ℂⁿ is a fold along simple collisions, and the trinomial plane meets the discriminant transversally away from the origin (disc = ±(nⁿb^{n−1} + (−1)^{n−1}(n − 1)^{n−1}aⁿ) is reduced there).
  - [exact mod p] (`gam109.sing`, p = 32003, integer equations): for n = 5, 6, 7, 8 the cone has dimension 2, degree (n − 2)!, empty projective singular locus, and arithmetic genus from the Hilbert series equal to the formula (n = 8: 296 s; n = 9 did not finish in 10 minutes).
  - **Belyi structure.** S_n permutes coordinates and Γ_n/S_n = ℙ¹_w (w = b^{n−1}/aⁿ). The quotient map has degree n!, branched over three points with stabilisers of order 2 (discriminant), n − 1 (b = 0) and n (a = 0). Riemann–Hurwitz gives 2g_n − 2 = n!(1/2 − 1/(n − 1) − 1/n), which equals the complete-intersection formula for every n [exact, identity of rational functions; table n = 5 … 18 in `runs109.log`].
  - **Cross-check with S91.2.** The curve C_E of S91.2 (normalised a = 1) is the (n − 1)-fold cover of Γ_n branched at the (n − 1)! points with a = 0. Riemann–Hurwitz gives genus 524 161 (n = 9) and 6 168 961 (n = 10), exactly S91.2's values (audited S107.1). (As formulas, g(C_E, n) = g_{n+1}; no isomorphism is claimed.)
- **Twists.** For an étale P-algebra A of degree n, Γ_A is the twist by A's S_n-torsor. Its P-points are the trace-zero elements of A, up to P^×, whose characteristic polynomial is a trinomial. By S109.3(a) such a point puts the real points of Spec A in P (facts 1, 2). Γ_A is the projective form of the frontier curve C_E of (MS-C) (S91.2).
- **Structure theorem.** Suppose deg(mH) ≥ n + 2g − 1, so that L(mH) → A_D is onto for every D.
  - (D, f) ↦ (D, [f|_D − mean]) is a rational map I ⇢ 𝒢_C := (Cⁿ × Γ_n)/S_n (the Γ_{A_D}-bundle over C^{(n)}), defined off the degenerate locus.
  - Its fibre over (D, [u]) is {λũ + β + k : λ ∈ G_m, β ∈ 𝔸¹, k ∈ L(mH − D)} ≅ G_m × 𝔸^{1 + ℓ − n} (ũ a lift of u).
  - So I is, birationally, a bundle with rational fibres over 𝒢_C, which has dimension n + 1. **m enters only through the rank of the vector bundle L(mH − D).**
- **The second fibration.** 𝒢_C → Γ_n/S_n = ℙ¹_w. The fibre over w ∈ ℙ¹(P) with trivial stabiliser is the Weil restriction R_{A_w/P}(C), A_w = P[x]/(xⁿ + ax + b): its P-points are the points of C over the trinomial algebra A_w. This is S96.2's "fibre over an engine member", now as one global fibration. A P-point of a fibre off the diagonal puts the real points of the corresponding divisor in P; the diagonal points (D = n·c) are the P-points c ∈ C(P) themselves and give nothing new. So the goal for C is: some fibre has a P-point off the diagonal, real at the right place (W3).

**S109.2 (Kodaira dimension: mechanism (ii) fails for every m).** *unchecked* (short; Reid–Tai).
- **Free in codimension 1.** The fixed locus of σ ≠ 1 on Cⁿ × Γ_n is (a proper diagonal) × (a finite set), of codimension ≥ 2. So the quotient map is étale in codimension 1 and K_{Cⁿ × Γ_n} = q*K_{𝒢_C}.
- **Canonical singularities (Reid–Tai).** Stabilisers of points of Γ_n are cyclic: ⟨transposition⟩, ⟨(n − 1)-cycle⟩, ⟨n-cycle⟩. A cycle of length l on Cⁿ contributes age (l − 1)/2, so every element of order ≥ 3 that fixes a point already has age ≥ 1 on Cⁿ (n ≥ 5). A transposition has age 1/2 on Cⁿ plus 1/2 on Γ_n (an involution acts by −1 on the tangent line at an isolated fixed point). Every age is ≥ 1, so the singularities are canonical.
- **Ampleness.** K_{Cⁿ × Γ_n} = ⊠K_C ⊠ K_{Γ_n} is ample for g ≥ 2 and n ≥ 5. So **𝒢_C is a canonical model of general type for every m and every n ≥ 5 (g ≥ 2).**
  - g = 1: κ(𝒢_C) = 1, with Iitaka fibration 𝒢_C → ℙ¹_w and fibres R_{A_w/P}(C) with K ≡ 0.
  - g = 0 is trivial (C = ℙ¹).
- **Reading.** The MRC quotient of I is 𝒢_C (g ≥ 1). I is uniruled, but every rational curve through a general point lies in a fibre of I ⇢ 𝒢_C (fixed D, fixed [u]) and gives nothing new. The growth of I with m is entirely in L(mH − D). This is the analogue of S96.1, where the d-freedom of |D| was eaten by the discriminant; here the m-freedom is a vector bundle.

**S109.3 (degenerate locus, reduced points: W3 at first order).** *unchecked* (short) + [exact mod p] (`cone109b.sing`).
- **The degenerate locus** Δ_I = {(D, f) : f − β is nilpotent on D for some β} = {supp D ⊂ f^{−1}(β)}. It has P-points for free: (f^{−1}(β), f) for every f ∈ L(mH)(P) and β ∈ P with n = deg f. Along reduced D it has dimension ℓ + 1, codimension 2 in I.
- **(a) Generation lemma.** Let A be étale of degree n and u ∈ A of trace 0 with characteristic polynomial xⁿ + ax + b, (a, b) ≠ (0, 0). Then u has at most one repeated eigenvalue pair, so u generates A unless that pair is Galois-stable, i.e. A ≅ A′ × Q with deg Q = 2. In every case the real points of Spec A have residue fields in P (fact 2 for A′, fact 1 for Q).
- **(b) Tangent cone.** Near (D_0, f_0) with D_0 reduced, the map (D, f) ↦ (values of f on D) ∈ A_D is a submersion (the points of D move freely and f_0′ ≠ 0 there), and A_D ≅ A_0 étale-locally. So **I is locally (smooth, of dimension ℓ + 1) × (the cone over Γ_{A_0})**: it is singular along Δ_I with multiplicity (n − 2)!, and the exceptional divisor of the blow-up of Δ_I over (D_0, f_0) is the frontier curve Γ_{A_0} itself.
  - [exact mod p] (`cone109b.sing`). Model C = 𝔸¹, n = 5, I ⊂ 𝔸^{10} (σ monic quintic, f of degree ≤ 5 without constant term), 2 equations. On three random 2-plane slices through each point, the multiplicity is 6 = 3! at the reduced degenerate point σ_0 = z⁵ − z − 1, f_0 = z⁵ − z, and 1 at the non-degenerate point σ_0 = z⁵ − z − 1, f_0 = z.
- **(c) Arc lemma.** Let γ: Spec P[[t]] → I be an arc with γ(0) = (D_0, f_0), D_0 reduced, not inside Δ_I.
  - A_γ ≅ A_0[[t]] (étale over a Henselian base), and the centered values are v(t) = t^k(u_k + O(t)) with u_k ≠ 0 of trace 0.
  - The equations are homogeneous in v, so u_k is a P-point of Γ_{A_0} with (a, b) ≠ (0, 0). By (a), the real points of D_0 are already in P.
- **Consequence.**
  - A degenerate point can be left only if its fibre D_0 is already absorbed. Then the line ε ↦ (D_0, f_0 + εũ_k) with D constant already lies in I.
  - **The free supply of P-points is not free: leaving Δ_I at a reduced point costs exactly a P-point of Γ_{A_0}, the frontier curve of S91.2 for A_0.** This is W3, at first order and for formal arcs, not only for rational curves.
  - The incidence's own singular stratum reproduces the frontier: its exceptional divisor is the family of twisted trinomial curves.

**S109.4 (degenerate locus, non-reduced points).** *unchecked* (short) + [exact mod p] (`cone109b.sing`).
- **Smooth.** At D_0 = n·c (c ∈ C(P)) with f_0 − β ≡ z mod m_cⁿ (z a P-rational local parameter), I is smooth. The map (σ, g) ↦ charpoly(g mod σ) is a submersion at g = z, since charpoly(z mod σ) = σ. [exact mod p]: multiplicity 1 at σ_0 = z⁵, f_0 = z⁵ + z.
- **Étale-local.** Formal arcs leaving such points exist in abundance (Hensel), but they are the same for every curve C, since C ≅ 𝔸¹ étale-locally at c, and for C = 𝔸¹ every P-point is trivial. **No local analysis at Δ_I distinguishes a curve of genus ≥ 1 from ℙ¹; only global P-rationality does.**
- **Global.** A P-rational curve through (n·c, f_0) not inside Δ_I cannot keep D constant: every element of the local algebra P[z]/(zⁿ) has characteristic polynomial (x − u_0)ⁿ. So by S96.2 it is an engine (trinomial) root curve dominating C, along a dial curve through the origin (a, b) = (0, 0). That is S96.2 with one extra condition: the S96.4 counts drop by one (fact 2: 2m − 2 → 2m − 3). W1.
- **In 𝒢_C.** The fibre of 𝒢_C → C^{(n)} over n·c is Γ_n/S_n = ℙ¹_w, a P-rational curve of smooth points (stabilisers are trivial off three points). So every c ∈ C(P) gives a rational curve of P-points of 𝒢_C. P-points of 𝒢_C near it but off it are points of C over trinomial algebras near c: the problem again.

**S109.5 (decision: Direction 2 closed, negative).** decision.
- **Stop rule** (plan §4b: the degenerate locus is a component that no curve of low P-gonality leaves through real points, and K_I stays non-negative for every m, n tried): **met, in a stronger form.**
  - Δ_I is not a component. It is the vertex stratum of a cone over Γ_{A_0}, and arcs leave reduced points only through P-points of Γ_{A_0} (S109.3).
  - Non-reduced points are smooth and étale-local; curves through them are S96.2 root curves through the dial origin (S109.4).
  - The MRC quotient of I is 𝒢_C, with ample canonical class for every m and every n ≥ 5 when g ≥ 2 (S109.2).
- **What survives:** rational curves on 𝒢_C that lie in neither fibration. These are S96.2's root curves, with S96.5's open check for C = C_E. Curves of P-gonality ≤ 8: S96.3.
- **New form recorded:** (MS-C) for C ⟺ some fibre R_{A_w/P}(C) of 𝒢_C → ℙ¹_w has a P-point real at the right place, i.e. C has a point over a trinomial algebra (S109.1). The exceptional divisor of I along its degenerate locus is the family of frontier curves Γ_A.
- Nothing closed; the open-case table is unchanged. **Order:** 110 progress check; 111 Direction 4; 112 audit (S48.1 + S48.2); 113 Direction 5.

## 0ci. Session 110 (Dec 6): progress check (no change for the fifth time; Directions 1–3 each met their stop rule in one session, all at W3); Direction 4 pulled forward: how a real cyclic layer of prime degree enters a trinomial tower (one-step and parity lemmas, the block curves Z_{K,m}, a sextic trinomial carrying ℚ(2cos 2π/7)); stop rule met

Topic: the scheduled progress check (every 5th session), and, as the change of approach, research plan §4b Direction 4 (the disproof side through the model field T), moved forward from session 111. **T** is the smallest subfield of ℝ containing ℚ and closed under real roots of trinomials x^n + ax + b and of polynomials of degree ≤ 8 (facts 1–3, no fact 7). **Model question:** is 2cos(2π/23) ∈ T? It generates K = ℚ(ζ_23)^+, totally real and cyclic of degree 11. **Mechanism named:** Hölder's proof of the casus irreducibilis, which separates the real-radical closure from the real algebraic numbers through complex conjugation acting on a radical step that contains a real Galois layer. **Test that could fail:** transfer the argument to trinomial steps; find what survives, and test the surviving configuration exactly (genus of the carrying curves, explicit examples over ℚ). **Result:** complex conjugation forces only a parity condition (even block size, n ≡ 0 mod 22 for K) (S110.2). The rest of Hölder's argument, the rigidity of subfields of radical extensions, has no trinomial analogue: x⁶ + 49x − 49 carries ℚ(2cos 2π/7) with block size 2 [exact] (S110.3). So 2cos(2π/23) ∈ T is equivalent to a T-point on one of the twisted block curves Z_{K,m} (m even), geometrically integral with smooth real points and of genus about 10¹⁷ (S110.2–S110.4). That is the (MS-C) shape for T, so the stop rule is met (S110.5). Nothing closed; the open-case table is unchanged.

**S110.1 (progress check: no change for the fifth time).** decision.
- **Frontier statement** (Start here §3), compared with session 105: changed in form only.
  - S106.2: (T) at ℓ ⟺ the parabolic 3-point cover X_0(4ℓ) → X_0(4) is absorbed. This is a form of a sub-case (genus one), not of the frontier.
  - S107.1: the plan's working forms (MS-2), (MS-C), degree doubling and the totally real form were audited and confirmed.
  - S109.1: (MS-C) for one curve C ⟺ a fibre R_{A_w/P}(C) of 𝒢_C → ℙ¹_w has a suitable P-point.
  - S110.2 (this session) is a statement about the model field T, not about P.
- **Open-case table:** unchanged since S51. Checks 90, 95, 100, 105 and 110 all report no change.
- **The five directions chosen after session 105:** Direction 1 (S106), Direction 3 (S108), Direction 2 (S109) and Direction 4 (this session) each met their stop rule in their first session, and each at W3. The mechanism ended at a point on a twisted curve of the frontier type:
  - Direction 1: the cover X_0(4ℓ) → X_0(4);
  - Direction 3: V_A itself (no RC fibration in low degree);
  - Direction 2: Γ_{A_0}, at the vertex of the incidence cone;
  - Direction 4: the block curves Z_{K,m}, for the model field T (S110.2).
- **Change of approach** (S110.5): Direction 4 moved forward to this session, so that the order ends on Direction 5, the one direction that attacks W1 rather than W3. A proposal for outside input goes to Arya (Start here §7).

**S110.2 (one-step and parity lemmas: how a real Galois layer enters a trinomial tower).** *unchecked* (short) + [exact] (genus table, `blk110.py`).
- **(a) One-step lemma.** Let K ⊂ ℝ be cyclic over ℚ of prime degree p ≥ 11 (for example ℚ(ζ_23)^+). Then K ⊂ T ⟺ some step F → F(α) of a T-tower has K ⊄ F and KF ⊂ F(α).
  - Proof. Take the first step F_{j−1} → F_j of the tower with K ⊂ F_j. K ∩ F_{j−1} is a subfield of K other than K, so it is ℚ (p prime). So KF_{j−1}/F_{j−1} is cyclic of degree p ≥ 11. It does not fit in a step of degree ≤ 8, so the step is a trinomial step.
  - For a nonabelian simple group the same argument gives only a layer Gal(K/K ∩ F_{j−1}), a nontrivial subgroup that need not be normal, so the lemma is stated for C_p.
- **(b) Parity lemma.** Let F ⊂ ℝ, f ∈ F[x] irreducible of degree n, α a real root, and F ⊂ M ⊂ F(α) with M/F Galois of degree d.
  - The roots of f fall into d blocks of size n/d: the fibres of Hom_F(F(α), ℂ) → Hom_F(M, ℂ).
  - Complex conjugation c fixes M pointwise (M ⊂ ℝ is Galois), so c preserves every block.
  - Hence if n/d is odd, f has at least d real roots. If n/d is even, c has an even number of fixed points in each block, so α's block contains a second real root.
- **(c) For trinomials.** A trinomial has at most 3 real roots, and at most 2 when n is even. So for d ≥ 4:
  - n ≡ 0 mod 2d;
  - f has exactly two real roots, both in α's block;
  - c acts without fixed points on the other d − 1 blocks.
  - For K = ℚ(ζ_23)^+ this means n ≡ 0 mod 22.
  - The same holds for any step polynomial with at most R < d real roots, since n/d odd would force d real roots.
- **(d) Block size 2.** Then the Galois group lies in S_2 ≀ G, and its kernel N on the blocks is a G-submodule of F_2[G]. It contains c = (1, …, 1) − e_1, hence c + g·c = e_g − e_1 for every g, hence the augmentation submodule. So N has index ≤ 2 in F_2[G], and the step is as large as a block-size-2 step can be.
- **(e) The block curves.** Write n = dm and let H_lab = (S_m)^d (the stabiliser of an ordered partition into d blocks of size m) and H_cyc = S_m ≀ C_p (d = p prime).
  - Y_lab = Γ_n/H_lab and Y_cyc = Γ_n/H_cyc. Both are irreducible, since S_n is transitive on the cosets and Γ_n is irreducible (S109.1).
  - A point of Y_cyc is a trinomial up to scaling together with a partition of its roots into p blocks, cyclically ordered. Over F its block field M is a cyclic degree-p extension of F, or split.
  - For a fixed C_p-field K, the curve Z_{K,m} = {g ∈ R_{KF/F}(monic of degree m) : N_{KF/F}(g) is a trinomial}/scaling is the twist of Y_lab by K. It has the genus of Y_lab.
  - **Converse of (a).** Let z ∈ Z_{K,m}(F), F real with K ⊄ F, with f = N(g) squarefree, and let α be a root of g. If F(α) ⊉ KF, the minimal polynomial h of α over F has degree [KF(α) : KF]. Then h is the KF-irreducible factor of g through α, and it divides every conjugate σ(g). So h^d | f, contradicting squarefreeness. So F(α) ⊇ KF.
  - **Real points.** For m even, every real trinomial with two real roots gives a real point: pair each nonreal root with its conjugate and the two real roots with each other. K ⊗ ℝ = ℝ^p is split, so the twist is trivial over ℝ. These are smooth points (trivial stabiliser off the three branch values). So Z_{K,m} is geometrically integral with smooth real points, and Moret-Bailly gives it points over fields with one real place, but not over T.
  - **Genus** [exact] (`blk110.py`: Riemann–Hurwitz on Γ_n → ℙ¹_w with branch cycles (n), (n − 1)(1), (2)(1)^{n−2}; fixed points of each power counted on labelled partitions by dynamic programming, cyclic relabellings by p^{#cycles}; checks: Γ_5 … Γ_8 give the S109.1 genera, one block gives genus 0):

| p | m | n | g(Y_cyc) | g(Y_lab) = g(Z_{K,m}) |
| --- | --- | --- | --- | --- |
| 3 | 2 | 6 | **0** | 2 |
| 3 | 4 | 12 | 1088 | 3278 |
| 5 | 2 | 10 | 2641 | 13 225 |
| 5 | 4 | 20 | 9 729 043 705 | 48 645 218 785 |
| 7 | 2 | 14 | 15 236 065 | 106 652 521 |
| 11 | 2 | 22 | ≈ 9.56·10¹⁵ | ≈ 1.05·10¹⁷ |
| 11 | 4 | 44 | ≈ 3.33·10³⁷ | ≈ 3.66·10³⁸ |

- **Reading.** 2cos(2π/23) ∈ T ⟺ for some even m and some real F ⊂ T with K ⊄ F, Z_{K,m} has an F-point off the discriminant with a real root (by (a), (c) and the converse in (e)). If T is PRC (equivalently real closed, S98.3 for fields closed under fact 2), this holds. A proof that 2cos(2π/23) ∉ T would have to show that no curve Z_{K,m} (m = 2, 4, …) has a T-point. That is a non-density theorem for points over a field closed under trinomials, the technique S98 found missing.

**S110.3 (what Hölder's argument uses and trinomials lack: an explicit sextic).** [exact] (`sx110.gp`, `ex110.gp`, `ex110b.gp`).
- **Radicals.** For a real radical step x^n − a over a real field F, the parity lemma leaves even block sizes open, as for trinomials (x^n − a also has at most two real roots). Hölder's proof closes them by subfield rigidity: every intermediate field of F(a^{1/n})/F is of the form F(a^{e/n}) (for real F and real a^{1/n}; recalled, not checked against a source). So a Galois layer M of odd prime degree d would be F(a^{1/d}), a real radical extension of odd degree that is Galois, which is impossible (x^d − a has one real root).
- **Trinomials have no such rigidity.** f = x⁶ + 49x − 49 over ℚ:
  - Galois group 2 wr 3 = C_2 ≀ C_3 (order 24, 6T6), two real roots, disc f = 7¹⁰ · 29 · 83²;
  - its stem field contains the cyclic cubic field ℚ(2cos 2π/7) (polredabs x³ − x² − 2x + 1). Over that field f factors into three conjugate quadratics; with t = 2cos(2π/7):
    x² + (−t² − 2t + 1)x + (−2t² + t + 6), x² + (−t² + t + 2)x + (3t² + 2t − 2), x² + (2t² + t − 3)x + (−t² − 3t + 3);
  - **2cos(2π/7) = (20α⁵ + 24α⁴ − 21α³ + 91α² − 7α + 623)/581 for either real root α** (−2.33862…, 0.98172…; checked to 38 digits). Both real roots give the same value: they lie in one block, as S110.2(c) requires.
- So the classical casus irreducibilis number, which is not in the real-radical closure, is a polynomial in one real trinomial root with block size 2. (It is also a root of its own depressed cubic, a trinomial with three real roots and block size 1. The point of the sextic is that the even-block configuration, the only one open for d ≥ 4, does occur.)
- **Search** (`sx110.gp`, x⁶ + ax + b, 1 ≤ a ≤ 300, |b| ≤ 3000, Frobenius filter for C_2 ≀ C_3 then `polgalois` and `nfsubfields`): two hits, (49, −49) above, and (133, 209) with group C_6 and no real root (c then fixes no root, as in the regular action). A larger box (1 ≤ a ≤ 1500, |b| ≤ 6000, 6.5 minutes) gives the same two. Points of Y_cyc(3, 2) over ℚ have fast-growing height (the map to ℙ¹_w has degree 30), so boxes see few.
- Since Y_cyc(3, 2) has genus 0 and a ℚ-point, it is ℙ¹ over ℚ. So sextic trinomials over ℚ with a cyclic cubic block field form a rational one-parameter family (the block field varies), while each fixed cubic field occurs only finitely often over a given number field (Z_{K,2} has genus 2).

**S110.4 (the first case where the parity lemma bites: d = 5 over ℚ).** [exact] (`dec110.gp`).
- 2cos(2π/11) generates the cyclic quintic field. Its depressed quintic has five real roots, so it is not a trinomial (at most three). In T it is free (degree 5 ≤ 8), so d = 5 is a calibration of the block-size-2 mechanism, not a test of T.
- Over ℚ the carrying curve Y_cyc(5, 2) has genus 2641 (S110.2(e)), so only finitely many decic trinomials over ℚ carry any cyclic quintic layer with block size 2.
- **Search:** x¹⁰ + ax + b with 1 ≤ a ≤ 200, |b| ≤ 2000, and with 1 ≤ a ≤ 1000, |b| ≤ 8000 (16 million polynomials, two parallel runs of about a minute; Frobenius filter for S_2 ≀ C_5: all factor degrees ≤ 2, or all in {5, 10}, at every prime up to 600, then irreducibility; the filter passes x⁶ + 49x − 49 in its C_2 ≀ C_3 form, `ctl110.gp`): none.
- So already at d = 5 the block-size-2 mechanism leaves rational families: over number fields it is sporadic, and the genus grows with the degree n!/(m!)^p of Y_lab → ℙ¹_w (S110.2(e)).

**S110.5 (decision: Direction 4, first test; stop rule met).** decision.
- **Stop rule** (plan §4b: a tower is found, or the bookkeeping reduces to Moret-Bailly-type statements): **met, second clause.** Complex conjugation gives only the parity of S110.2(c). The surviving configuration is a point of a twisted curve of genus ≈ 10¹⁷ with smooth real points (S110.2(e)), and T being PRC would supply it. Hölder's other ingredient, subfield rigidity, fails for trinomials (S110.3).
- **What was learned:**
  - the exact entry condition for prime-degree real cyclic layers into trinomial towers (S110.2);
  - the Hölder template splits into a parity part, which transfers to every engine with boundedly many real roots, and a rigidity part, which is special to radicals;
  - the same parity applies in P to exotic layers: a real Galois PSL(2,8)-layer can enter through a trinomial step only in degree n ≡ 0 mod 1008, and never through a step of degree ≤ 8. Fact 7 and Engine S steps, which can have many real roots, are not constrained (remark, *unchecked*).
- **For Arya (Start here §7):** the model question is short and self-contained and may suit MathOverflow, as a companion to the trinomial-closure post: is 2cos(2π/23) in the smallest real field closed under real roots of trinomials and of polynomials of degree ≤ 8? The sextic of S110.3 shows why the casus irreducibilis argument does not settle it.
- Nothing closed; the open-case table is unchanged.
- **Order (change of approach, S110.1):** 111 Direction 5 (offset towers of depth 2 and 3: generic groups, special families, dial count); 112 scheduled audit (S48.1 + S48.2); 113 the open items of S106 (the X_0(2)-conic datum by a root-pairing test; the three-dial engines on the X_0(4) route); 114 Direction 3 continuation (a), the trace system Tr u = Tr u³ = Tr u⁵ = 0 as a twisted diagonal system, if a concrete analytic model case can be named; 115 progress check.
