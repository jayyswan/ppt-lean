# Sessions 91–92 results (frozen)

Frozen Dec 5, 2026, at the end of session 92: the full Sections 0bp and 0bq of `claude/Condensed summary - plan and progress.md` (labels S91.1 … S92.3; Section 0bq is the first scheduled audit, of S81.1). Read only; the condensed summary (one line per session in its Section 0, rows in Section 3), `claude/Claims ledger.md` and `claude/Start here.md` are the living record. Status tags as in the summary.

## 0bp. Session 91 (Dec 5): Phase 0 of the research plan — minimal-signature and curve forms of the goal

Topic: Phase 0 of `claude/Research plan - weakest sufficient statement.md` (written Dec 1 at Arya's request, revised Dec 5): full proofs of (MS-2) and (MS-C) for the ledger, Engine S (T7) in the step list, and the Route 3a literature pass. **Mechanism named:** none; this session proves reformulations, not P-points. **Tests that could fail:** (i) are (MS-2) and (MS-C) equivalent to the goal with the dependencies the plan states? (ii) Does working at r ≤ 2 really remove the real-signature obstructions from an induction on degree? **Results:** (i) yes, with fewer dependencies than the plan stated. (MS-2) needs only facts 1 and 3 and S48 (a variant needs only facts 1 and 3), and (MS-C) needs only facts 1 and 2: neither uses Theorem 43.1 or Moret-Bailly (S91.1, S91.2). (ii) **Partly no.** Working at r ≤ 2 trades signature for degree exactly: the induction step in degree 2m contains the whole degree-m problem in every signature, so the totally real nonics reappear at degree 18 (S91.3). Nothing closed; the frontier statement gains two forms that no longer depend on S43.1 or S81.1.

**S91.1 (minimal-signature lemma; (MS-2)).** *unchecked* (short, complete) + [exact] example (`ms2_91.gp`).
- **(a) Lemma.** Let F ⊂ ℝ be any subfield. For a finite extension E ⊂ ℝ of F, let r(E) be the number of embeddings E → ℝ over F. Then **F is real closed ⟺ F has no proper finite extension E ⊂ ℝ with r(E) ≤ 2.** Since r(E) ≡ [E:F] mod 2, the condition is r = 1 in odd degree and r = 2 in even degree (the *minimal signatures*).
- *Proof.* (⇒) A real closed field has no proper algebraic extension inside ℝ. (⇐) Let E ⊂ ℝ be a proper finite extension with real embeddings σ_1 = id, σ_2, …, σ_r and r ≥ 3 (if r ≤ 2 there is nothing to do).
  - E ⊗_F ℝ ≅ ℝ^r × ℂ^s through the roots of a defining polynomial, and E is dense in it: an F-basis of E is an ℝ-basis, and F ⊇ ℚ is dense in ℝ. So there is β ∈ E with β > 0 and σ_i(β) < 0 for i ≥ 2.
  - Put E′ = E(√β) ⊂ ℝ. Then √β ∉ E (otherwise σ_2(β) = σ_2(√β)² ≥ 0), so [E′:E] = 2.
  - A real embedding of E′ restricts to a real embedding σ_i of E with σ_i(β) > 0, so only σ_1 occurs, and it extends in two ways. Hence r(E′) = 2 and E′ ≠ F. ∎
- **Optimality.** Any E′ ⊋ E with r(E′) ≤ 2 < r(E) has [E′:E] ≥ 2, so doubling the degree is the least possible cost.
- **(b) (MS-2).** Apply (a) to F = P. Real extensions of degree ≤ 8 are trivial by fact 3, and nonics with r = 1 by S48. So **P is real closed ⟺ for every n ≥ 10, every irreducible polynomial over P of degree n with exactly one real root (n odd) or exactly two (n even) has its real roots in P.** Variant **(MS-2⁺):** the same statement for every n ≥ 9 is equivalent to the goal using only facts 1 and 3; it does not depend on S48.
- **Groups.** Over P (Euclidean) the discriminant of a field of degree n and signature r has sign (−1)^s with s = (n − r)/2. So a minimal-signature field has group inside A_n iff n ≡ 1 or 2 mod 4. Examples: n = 10 gives A_10 (s = 4); n = 9 gives A_9 or PSL(2,8).
- **(c) Example** [exact]. Take the primary PSL(2,8) r = 9 test nonic f and β = 577 − (x − 60)². Then β is positive at the root α ≈ 60.155 and negative at the other 8 roots. Its characteristic polynomial q is irreducible with 9 real roots, 1 of them positive. The polynomial q(x²) has degree 18, is irreducible and has exactly 2 real roots. So the totally real PSL(2,8) nonic field lies inside a degree-18 field with r = 2 (polynomial in `scripts/runs91.log`).

**S91.2 ((MS-C) through twisted trinomial curves).** *unchecked* (short, complete; classical in substance).
- **Statement.** **P is real closed ⟺ every geometrically integral (not necessarily complete) curve over P with a smooth real point has a P-point.**
- *(⇒)* A real closed P, being algebraic over ℚ, equals ℝ ∩ ℚ̄, which is an elementary substructure of ℝ (Tarski). So an existential statement over P that holds in ℝ holds in P.
- *(⇐), using only facts 1 and 2.* Let E ⊂ ℝ be a proper finite extension of P of degree n with r(E) ≤ 2. Let C_E ⊂ Res_{E/P} 𝔸¹ be the curve of u ∈ E whose characteristic polynomial over P is x^n + x + b for some b. By Newton's identities it is cut out by Tr u^k = 0 for k ≤ n − 2 and Tr u^{n−1} = −(n − 1).
  - Over ℂ, C_E is the curve of ordered root tuples of x^n + x + b, b ∈ ℂ: the preimage of a line under ℂ^n → ℂ^n/S_n. The polynomial map x ↦ −(x^n + x) has n − 1 simple critical points c (with c^{n−1} = −1/n) and distinct critical values −c(1 − 1/n). So its monodromy is transitive and generated by transpositions, hence S_n, and C_E is geometrically irreducible. It is a complete intersection and generically reduced, hence reduced. It is smooth wherever the coordinates are distinct (Vandermonde).
  - Real points: u ∈ E ⊗ ℝ = ℝ^r × ℂ^s with characteristic polynomial x^n + x + b, b real. For n odd (r = 1), x^n + x + b has exactly one real root for every real b. For n even (r = 2), x^n + x has the two real roots 0 and −1. Choosing b off the discriminant gives smooth real points.
  - Apply (MS-C) to C_E minus the finitely many points with colliding coordinates. This gives u ∈ C_E(P) with distinct conjugates. Then u generates E, and u ∈ E ⊂ ℝ is a real root of x^n + x + b with b ∈ P. So u ∈ P by fact 2, and n = 1. Hence P has no proper real extension with r ≤ 2, and S91.1(a) gives the goal. ∎
- **Remarks.**
  - (1) The plan derived (⇐) from Theorem 43.1 and S81.2 (moment surfaces in every signature, then Bertini). With S91.1 only r ≤ 2 is needed, where trinomials have the right real-root counts, so neither fact 7, Theorem 43.1 nor Moret-Bailly is used.
  - (2) **Trinomial form of the frontier:** the goal ⟺ for every real E/P of degree n ≥ 10 with r(E) ≤ 2, the twisted Bring–Jerrard surface Z_E = {u ∈ E : Tr u^k = 0, k ≤ n − 2} has a P-point with distinct conjugates. Like Theorem 43.1 this is tautological given fact 2 (such a point exists iff E = P). Its use is that Z_E is a fixed geometrically integral surface with smooth real points. Z_E is V_{n−2} in degree n, the endpoint of the Bring–Jerrard chain of wall W1.
  - (3) C_E is far from small. Its smooth projective model is the S_n-Galois closure of x^n + x, of genus 1 + (n!/2)((n − 1)/2 + (n − 1)/n − 2) by Riemann–Hurwitz: 524,161 for n = 9 and 6,168,961 for n = 10.
  - (4) "Real closed ⟺ existentially closed in ℝ" is classical; only the choice of curves is ours.

**S91.3 (the price of r ≤ 2: degree doubling).** *unchecked* (short, complete).
- **Notation.** All(m): every real extension of P of degree m is trivial. Min(N): every real extension of P of degree N with r ≤ 2 is trivial. Min(<N) and All(<m) are defined in the same way.
- **(a)** Min(<N) ⇒ All(m) for every m ≤ (N − 1)/2, by S91.1(a): a degree-m field with r ≥ 3 lies in a degree-2m field with r = 2. Conversely All(<N) ⇒ Min(<N).
- **(b) The induction step.** Given Min(<N), Min(N) holds iff
  - (i) every *primitive* real extension of degree N with r ≤ 2 is trivial, and
  - (ii) if N = 2m, All(m) holds.
  
  *Proof.* By (a), a proper intermediate field of degree d < N/2 is trivial, so an imprimitive E has a subfield F of degree exactly N/2 with [E:F] = 2. Every real F of degree m with r(F) ≥ 2 occurs this way (S91.1(a)), and F with r(F) = 1 is covered by Min(<N). Given All(<m), All(m) is the classical step: primitive real fields of degree m in every signature. ∎
- **Consequence.** Up to degree 17 the minimal-signature induction is purely primitive with r ≤ 2, because All(5), All(6), All(7) and All(8) hold by fact 3 (they enter at degrees 10, 12, 14 and 16). **Degree 18 contains All(9), i.e. every open nonic case, including the totally real A_9 and PSL(2,8) ones.** In general an induction in the (MS-2) form meets the full degree-m problem, in every signature, at degree 2m.
  - Real-signature obstructions are void on the targets of the degree-2m algebra E′ = F(√β). The induction does not avoid them, though: it trades them for a doubling of degree, and by the optimality remark in S91.1 the doubling cannot be avoided.
- **Effect on the plan.**
  - M1 (A_10, r = 2) is a genuine minimal-signature target. Decics with r = 2 are primitive (subfields of degree 2 or 5 are trivial by fact 3) and have group A_10.
  - M2 (an induction step reducing (MS-2) to finitely many degrees) is equivalent to the classical M2 up to the factor 2 in degree. It cannot avoid totally real fields.
  - Degrees 10–17 are the pure r ≤ 2 range of Route 1.

**S91.4 (Engine S in the step list).** [exact] (`engS91.gp`) + *unchecked* (short) + [repo paper] (T7).
- **Row.** A cos pθ + B sin pθ + C cos qθ + D sin qθ + E = 0 with P-dials A, …, E. It is read out through t = tan(θ/2) (P is closed under trig, rule 5). Multiplying by (1 + t²)^p gives a polynomial of degree 2p in t: A Re(1 + it)^{2p} + B Im(1 + it)^{2p} + (1 + t²)^{p−q}(C Re(1 + it)^{2q} + D Im(1 + it)^{2q}) + E(1 + t²)^p. Fact 7 is the subfamily B = D = 0, in the variable cos θ.
- **All real** when (|C| + |D| + |E|)² < A² + B²: the dominant term R cos(pθ − φ) alternates in sign at 2p points, so all 2p roots in θ are real.
- **Odd degree 2p − 1.** The coefficient of t^{2p} is (−1)^p A + (−1)^q C + E. Setting E = −(−1)^p A − (−1)^q C puts a root at θ = π (t = ∞), and the dominance condition can still hold.
- **Checks** [exact, Sturm counts over ℚ]:
  - totally real irreducible odd members of degree 7 (p = 4), 9 (p = 5; q = 1, 2, 3), 11 (p = 6) and 17 (p = 9);
  - generic all-real members of degree 10 and 14;
  - Galois groups over ℚ: S_10 for a (5, 1) decic, S_9 for an odd (5, 1) member, S_11 for an odd (6, 1) member.
- The status of T7 is unchanged ([repo paper], Theorem C1). The odd-degree remark answers the question left open in the Dec 5 notes. Engine S is now listed in `Start here` §2 and in ledger §1.

**S91.5 (Route 3a, literature).** literature (abstracts and surveys read Dec 5; statements as given there).
- ℚ^{tr} is PRC: Moret-Bailly (1989), with an elementary proof by Green–Pop–Roquette (1995). Pop: ℚ^{tr}(i) is PAC. S81.1 uses this.
- Whether ℚ_solv is PAC is a long-standing open question. Frey showed that ℚ_ab is not PAC, and whether ℚ_ab is ample is open (Bary-Soroker–Fehm, *Open problems in the theory of ample fields*, arXiv 1106.1310).
- **Iterated bounded-degree closures.** By the argument of S82.1–S82.2, the iterated closure of ℚ under extensions of degree ≤ d is the maximal extension whose finite Galois subextensions have all composition factors in C_d = {C_p : p ≤ d} ∪ {simple T with m(T) ≤ d} (*unchecked*, short).
  - No result on PAC or PRC for these fields was found. The closest case, all cyclic factors (ℚ_solv), is the open question above.
  - Such a result would not apply directly anyway: P contains S_n layers of every degree (facts 2 and 7), so P lies in no ℚ^{C} with C bounded.
- **For Route 3c:** Moret-Bailly, C. R. Acad. Sci. 311 (1990), constructs extensions F/E/K with Gal(F/E) ≅ G and prescribed local structure at a finite set of places. That gives points over fields with a controlled Galois group, but the fields are fibres of an arbitrary finite map, not engine members.
- **Answer to 3a:** no known result settles (MS) or any intermediate closure. The stronger statements in the plan's §1 are open as well.

**S91.6 (status and decision).**
- **Done:**
  - Phase 0: S91.1 and S91.2 with full proofs, ledger rows, and the frontier statement updated;
  - Engine S in the step list (S91.4);
  - Route 3a (S91.5).
- **Changed:**
  - (MS-2) depends only on facts 1 and 3 and S48, and (MS-2⁺) only on facts 1 and 3;
  - (MS-C) depends only on facts 1 and 2 (the plan went through Theorem 43.1);
  - new: the trinomial (Bring–Jerrard) form of the frontier (S91.2, remark 2) and the exact price of working at r ≤ 2 (S91.3).
  - **The frontier now has equivalent forms that do not depend on S43.1, S81.1 or S82.1**, so the audit of S81.1 (session 92) can no longer change what the project is trying to prove.
- **Ruled out:** an induction in the (MS-2) form that avoids totally real fields beyond degree 17 (S91.3).
- **Next:**
  - Session 92: the scheduled audit by a fresh agent (ledger queue item 1, S81.1).
  - Session 93: Route 1 (1a″), ranking the decic targets at r = 2, then (1a); the target is primitive A_10 r = 2 (S91.3).
  - The research plan's §2 and Route 1 now carry a note on S91.3.

## 0bq. Session 92 (Dec 5): scheduled audit of S81.1 (ledger queue item 1)

Topic: the first scheduled audit (Start here §5, offset 92). A fresh agent that had not seen the work was given only the statement of S81.1, facts 1–7, the meaning of "totally real over P" (r(E) = [E:P]), the names of the tools in play (Moret-Bailly with one real place, Pop / Green–Pop–Roquette, the ℤ_ℓ ⋊ ℤ/2 remark of S81.4) and the ledger's check list. It was told not to read the project. It re-derived every implication, looked up the theorem statements, and reported; this session then compared its report with the original argument (archive 81–82, Section 0bf). **Mechanism named:** none (audit). **Test that could fail:** an implication of S81.1 that does not hold, or holds only with hypotheses the original does not check (Moret-Bailly's hypotheses; whether the point field lies in P and not just in ℝ; whether the point gives a generator). **Result:** **S81.1 confirmed.** The comparison gives one sharpening: the direction "no proper totally real extension ⇒ real closed" needs only fact 2 (with S91.1), not fact 7 (S92.2). It also restricts the side remark S81.4. Nothing is closed and the open-case table is unchanged.

Notation: (A) P is real closed; (B) P has no proper finite totally real extension; (C) ℚ^{tr} ⊆ P. R0 = ℝ ∩ ℚ̄.

**S92.1 (audit verdict on S81.1).** literature + *unchecked* (independent re-derivation by a fresh agent, compared here).
- **Auditor's verdicts:**
  - (A) ⇒ (B), (A) ⇒ (C), (B) ⇒ (C): proved, using no facts. (B) ⇒ (C): the P-conjugates of a totally real θ are among its ℚ-conjugates, so they are real.
  - (C) ⇒ (A): proved, using only fact 7 (q = 1) and Moret-Bailly **over ℚ with Σ = {∞}**. The auditor's variety: the open part U of {(y, a, c) : y ∈ F = ℚ(β), T_p(y) + ay + c = 0, disc ≠ 0, conjugates of y distinct} with p = 4n. It is geometrically integral because line sections of the curve y = T_p(x) have monodromy S_p (uniform position). It has a real point for every signature (r, s) of F, because T_p + 1 is a square with p/4 positive and p/4 negative double roots, and a small a > 0 gives p/2 real roots and p/4 conjugate pairs. Moret-Bailly gives a totally real K/ℚ and a point over K. Then ι(K) ⊆ ℚ^{tr} ⊆ P, y* = ι(g)(β) is a real root of T_p + ι(a)x + ι(c), so y* ∈ P by fact 7, and distinct conjugates give ι(K)(y*) = ι(K)(β). Hence β ∈ P.
  - (B) ⇒ (A): by chaining, or directly over a number field k ⊆ P with Σ = {σ0}. In the direct form, P·ι(L)/P is totally real because every P-embedding restricts to an extension of σ0 to L, so (B) gives ι(L) ⊆ P.
  - **Caveat (auditor):** a proof from (C) must not use Σ = {σ0} over a non-totally-real k. The field it produces is totally real only at σ0, so it need not lie in ℚ^{tr}. It must use k = ℚ (or a totally real k with all real places in Σ).
- **Literature (read by the auditor):**
  - Moret-Bailly, Ann. Sci. ENS 22 (1989) 181–194. The form used is arXiv 1204.5441, Thm 3.3: a smooth, geometrically connected variety over a number field K, a finite set S of places (archimedean allowed), and nonempty open Ω_v ⊂ X(K_v). The conclusion is a finite F/K, split completely at every v ∈ S, and a point x ∈ X(F) lying in Ω_v at every place above v.
  - Fried–Haran–Völklein, C. R. Acad. Sci. 317 (1993): G_{ℚ^{tr}} is a free product of copies of ℤ/2. The paper credits Pop (Annals 1996) for "ℚ^{tr} is PRC" and Prestel for finite extensions of PRC fields.
  - Monodromy of line sections: Pirola–Schlesinger, arXiv math/0312375; Harris (Duke 1979).
- **Comparison with the original (archive 81–82, 0bf):**
  - (2) ⇒ (1) in the original is the auditor's direct (B) ⇒ (A): Moret-Bailly over the coefficient field F0 with Σ = {σ0}, L split at σ0, the roots of L's defining polynomial real, so they lie in P by (2). It uses the moment variety M_{n,K0} and S81.2 for geometric integrality and real points, fact 7 at the end, and a generator by distinct conjugates. **Agrees.**
  - (3) ⇒ (1) in the original does **not** fall into the auditor's caveat. It uses the PRC property of L′ = ℚ^{tr}F0 for **all** orderings of L′, which restrict to all real places τ of F0. It needs X^τ(ℝ) ≠ ∅ at every τ, and S81.2 gives that because fact 7 reaches every signature. The one recalled step, "an algebraic extension of a PRC field is PRC", is needed only for the **finite** extension ℚ^{tr}F0/ℚ^{tr}. That is Prestel's extension theorem (Prestel 1981, Thm 3.1, as cited by Jarden and by FHV; this session's search, Dec 5). The original's "*unchecked* recollection" tag can go. The auditor's route (Moret-Bailly over ℚ on a Weil restriction) is an independent second proof.
  - Neither proof uses Theorem 43.1, only the fact-7 variety. **S81.1 does not depend on S43.1**; the ledger's dependency is corrected to S81.2 (or uniform position), fact 7 and the cited theorems.
- **Verdict: confirmed.**

**S92.2 ((B) ⇒ (A) needs only fact 2).** *unchecked* (short, complete; the auditor's side observation combined with S91.1).
- **Statement.** If P satisfies facts 1 and 2 and has no proper finite totally real extension, then P is real closed. So **P real closed ⟺ P has no proper totally real extension** holds with facts 1–2 alone (plus Moret-Bailly). Fact 7 is needed only to bring in (C), the ℚ^{tr} form.
- *Proof.* By S91.1(a) it suffices to show that P has no proper finite extension E ⊂ ℝ with r(E) ≤ 2.
  - Let E = P(α) be one, of degree n ≥ 2, with minimal polynomial g over P. Let k ⊂ P be the number field generated by the coefficients of g, σ0 its real place from P ⊂ ℝ, and E0 = k[x]/g, so E = E0 ⊗_k P.
  - Let X ⊂ R_{E0/k}(𝔸¹) be the open part of the twisted trinomial curve C_{E0} = {u : charpoly of u is x^n + x + b} (S91.2) where the conjugates of u are distinct. It is smooth and geometrically integral over k (monodromy S_n, S91.2). At σ0 it has a real point, because E0 ⊗_{σ0} ℝ = ℝ^r × ℂ^s with r ≤ 2 and r ≡ n mod 2. For n odd, x^n + x + b has one real root for every real b. For n even, take b real off the discriminant with two real roots, e.g. near b = 0.
  - Moret-Bailly over k with Σ = {σ0} and Ω = X(ℝ) gives a finite L/k, split completely at σ0, and u ∈ X(L). Fix a k-embedding ι: L → ℝ over σ0. Every P-embedding of P·ι(L) restricts on ι(L) to an extension of σ0, which is real. So P·ι(L)/P is totally real, and (B) gives ι(L) ⊆ P.
  - Then ι(u) ∈ E has characteristic polynomial x^n + x + ι(b) with ι(b) ∈ P and n distinct roots, so it generates E. Its image under the real embedding x ↦ α of E is a real root of a trinomial over P, so it lies in P by fact 2. Hence E = P, a contradiction. ∎
- **Remarks.**
  - (1) The auditor states it slightly more generally: (B) plus fact 2 excludes every real E with r(E) ≤ 3, since trinomials have up to 3 real roots. With S91.1 the case r ≤ 2 is enough.
  - (2) **S81.4 is restricted.** The pro-dihedral field F (G_F ≅ ℤ_ℓ ⋊ ℤ/2, ℓ ≥ 11) satisfies (B) and fact 3, but it violates fact 2. Its unique degree-ℓ extension has r = 1, and the argument above produces a trinomial root outside F. So the example shows that (B) ⇒ (A) is not formal for abstract fields. It does **not** show that fact 7 is needed given facts 1–3. Given fact 2, fact 7 is not needed (S92.2). Whether facts 1 and 3 alone give (B) ⇒ (A) is open and does not matter here.
  - (3) The auditor's existence argument for F inside R0 (two basis involutions of G_{ℚ^{tr}} generate ℤ/2 ∗̂ ℤ/2 ≅ Ẑ ⋊ ℤ/2, by Hopficity) is its own and not checked in print. S81.4 needs only some example.
  - (4) S92.2 is S91.2's (⇐) argument with "(MS-C) gives a P-point on C_E" replaced by "(B) plus Moret-Bailly gives one". So the totally real form (B) sits with (MS-2) and (MS-C) among the forms that depend on neither S43.1 nor S81.2.
- **Not changed:** (C) ⇒ (A) still needs an every-signature engine (fact 7). The coefficient field of a totally real E/P need not be totally real, so its other real places can have any signature.

**S92.3 (status and decision).**
- **Done:** the scheduled audit of S81.1. Verdict **confirmed** in the ledger. Corrections:
  - S81.1 does not depend on S43.1;
  - the Prestel step is sourced;
  - S81.4 is restricted (S92.2(2)).
- **New:** S92.2. The totally real form (B) of the goal needs only facts 1–2, S91.1 and Moret-Bailly.
- **Audit queue:** item 1 is done. The next audit (session 97) takes S82.1.
- **Method lesson:** brief the auditor with the claim, the facts and the checklist, never with the proof. Ask for the facts each implication uses: the auditor's fact bookkeeping found S92.2, which the original had missed.
- **Next:** session 93, Route 1 (1a″): rank the decic targets at r = 2, then (1a) on primitive A_10 r = 2, as in the research plan §5.
