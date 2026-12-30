# V_moves_noncube_radical: proof plan (Claude, 2026-12-25; UNAUDITED, Lean signatures NOT compiled)

This REPLACES the brief's step 1/2/3 split. It is a simpler route. Target (frozen):

    theorem V_moves_noncube_radical (D : IntermediateField ℚ_[3] K3) [FiniteDimensional ℚ_[3] D]
        (hD : D ≤ Qur) {a c : K3} (ha : a ∈ D) (ha0 : a ≠ 0) (hnc : ∀ d ∈ D, d ^ 3 ≠ a)
        (hc : c ^ 3 = a) : ∃ σ ∈ Vsub, σ c ≠ c

Notation: `nrm` = spectralNorm; `Gal3` = `K3 ≃ₐ[ℚ_[3]] K3`; w = a primitive cube root of unity in K3
(w^3 = 1, w ≠ 1); `Qur` = adjoin of roots of unity of order prime to 3.

## Idea in one paragraph

Let `Ebase` = {all roots of unity} ∪ {b | b^m = 3, 0 < m, 3 ∤ m} and `E = adjoin ℚ_[3] Ebase`.
(P4) Every σ fixing `E` pointwise is wild, hence in `Vsub`. (P10) `c ∉ E`, so some σ fixing `E`
moves `c`. For `c ∉ E`: if there were g, h in Gal(K3/Qur) with g(h c) ≠ h(g c), then c ∉ E because
any two elements of Gal(K3/Qur) COMMUTE on `E` (P9). Such g, h exist from the S_3 picture (P7).

## Lemmas, in the order to prove them (write each file/lemma to disk as soon as it compiles)

P0. `exists_pow_nrm_eq_zpow`: x ≠ 0 → ∃ N : ℕ, 0 < N ∧ ∃ e : ℤ, nrm (x ^ N) = 3 ^ e (real zpow).
    Source: x lies in a finite extension L of ℚ_[3]; nrm x ^ [L:ℚ_[3]] = ‖Norm x‖ ∈ 3^ℤ.
    (Check first whether the repo or Mathlib already has the value group of K3. grep Local.lean,
    FrobLift.lean (has `integral_iff_norm`, `frob_norm_three`), Commutator.lean.)
P1. `nrm_aut`: nrm (σ x) = nrm x for σ : Gal3 (uniqueness of the extension of the norm;
    spectralNorm is Galois invariant; look for `spectralNorm_aut`-style lemma, else prove).
P2. `pow3_step`: nrm w ≤ 1 → nrm (w ^ 3 - 1) < 1 → nrm (w - 1) < 1.
    Proof: with s = w - 1, w^3 - 1 = s^3 + 3 * w * s, so nrm (s^3) < 1, so nrm s < 1.
    Then `pow3k_step` by induction on k: nrm w ≤ 1 → nrm (w ^ (3 ^ k) - 1) < 1 → nrm (w - 1) < 1.
P3. `exists_teich`: nrm u = 1 → ∃ z n, 0 < n ∧ ¬ 3 ∣ n ∧ z ^ n = 1 ∧ nrm (u - z) < 1.
    Proof WITHOUT residue fields: u is integral over ℤ_[3] (integral_iff_norm), so
    R = ℤ_[3][u] is spanned by 1, u, ..., u^(d-1) and R/3R is FINITE (at most 3^d elements).
    Pigeonhole on u^i mod 3R gives i < j with u^j - u^i ∈ 3R, so nrm (u^(j-i) - 1) <= nrm 3 < 1
    (nrm u = 1). Write j - i = 3^s * n' with 3 ∤ n'; pow3k_step applied to w = u^n' gives
    nrm (u^n' - 1) < 1. Finally the polynomial X^n' - 1 splits in K3 with roots the n'-th roots
    of unity, and prod over roots z of (u - z) = u^n' - 1 has nrm < 1, so some factor has nrm < 1.
P4. `isWild_of_fixes_E`: (∀ z ∈ Ebase, σ z = z) → IsWild σ.
    Proof: x ≠ 0. By P0 pick N = 3^k * m (3 ∤ m) with nrm (x^N) = 3^e. Put y = x^(3^k): then
    nrm y ^ m = 3 ^ e, so nrm y = 3^(e/m). Take b with b^m = 3 (algebraically closed; nrm b^m =
    3⁻¹) and t = b^(-e) (zpow): nrm t = nrm y, σ t = t (t is a power of b ∈ Ebase). u = y/t has
    nrm u = 1. P3 gives a root of unity z of order prime to 3 with δ = u - z, nrm δ < 1; σ z = z.
    Then σ u / u - 1 = (σ δ - δ) / u has nrm < 1 (P1, ultrametric). And (σ x / x)^(3^k) = σ y / y
    = σ u / u. Apply pow3k_step to w = σ x / x (nrm w = 1 by P1). QED.
    Then σ fixing E is in Vsub: IsWild (P4) and FixesRootsOfUnity (roots of unity are in Ebase).
P5. `omega_not_mem_Qur`: w ∉ Qur.  THE HARDEST, UNAVOIDABLE LEMMA (Q_3(w)/Q_3 is ramified, Q_ur
    is unramified). Do a feasibility spike on it EARLY (see "Spike" below).
P6. `comm_on_cyclo`: g h : Gal3, x ∈ adjoin ℚ_[3] {z | ∃ n, 0 < n ∧ z ^ n = 1} → g (h x) = h (g x).
    Generators: z a root of unity; take n = orderOf-style primitive root; `IsPrimitiveRoot.
    eq_pow_of_pow_eq_one` gives h z = z^j, g z = z^k, so both orders give z^(j k).
    Then the equalizer of (g ∘ h) and (h ∘ g) is an intermediate field containing the generators.
P7. `noncomm_pair`: B : IntermediateField ℚ_[3] K3, w ∉ B, a ∈ B with no cube root in B, c^3 = a →
    ∃ τ ρ : Gal3, (∀ b ∈ B, τ b = b ∧ ρ b = b) ∧ τ (ρ c) ≠ ρ (τ c).
    Proof: X^3 - a has no root in B (a root is c, w c or w^2 c, each a cube root of a, none in B
    since w ∉ B), so is irreducible over B of degree 3 = minpoly B c. Hence [B(c):B] = 3, and
    w has degree 2 over B (minpoly dvd X^2+X+1, w ∉ B). (i) w ∉ B(c): else 2 | 3 (minpoly.degree_dvd
    / tower). So some τ fixes B(c) with τ w ≠ w, so τ w = w^2, τ c = c. (ii) c ∉ B(w): else 3 | 2.
    So some ρ fixes B(w) with ρ c ≠ c, so ρ c = w^j c with j ∈ {1,2}, ρ w = w.
    τ (ρ c) = τ (w^j c) = w^(2j) c and ρ (τ c) = ρ c = w^j c, different since w^j ≠ 1.
    Existence of τ, ρ: an element not in a subfield B' is moved by some automorphism fixing B'
    (K3 is algebraic closed of char 0, so Galois over any B'; use `IntermediateField.
    fixedField_fixingSubgroup` for infinite Galois ext, or lift an embedding with `AlgEquiv.
    liftNormal` / `IsAlgClosed.lift`). B may be infinite over ℚ_[3]: use `minpoly B c` and
    `IntermediateField.adjoin.finrank`, never `FiniteDimensional ℚ_[3] B`.
P8. `no_cube_root_in_Qur`: ∀ d ∈ Qur, d^3 ≠ a.  Proof: suppose d ∈ Qur, d^3 = a. Apply P7 with
    B = D (w ∉ D by P5 and hD, hnc) and cube root d (d^3 = a): get τ ρ fixing D with
    τ (ρ d) ≠ ρ (τ d). But Qur ≤ adjoin (roots of unity), so g h commute on d by P6. Contradiction.
P9. `comm_on_E`: g h : Gal3 fixing Qur pointwise → ∀ x ∈ E, g (h x) = h (g x).
    On roots of unity: P6. On b with b^m = 3, 3 ∤ m: g b / b and h b / b are m-th roots of unity,
    hence in Qur, so fixed by g and h; then g (h b) = g ((h b / b) b) = (h b / b) (g b) =
    (h b / b)(g b / b) b, symmetric in g, h. Extend from generators by the equalizer (adjoin_le_iff).
P10. Assembly. By P8 and P7 with B = Qur get τ ρ fixing Qur with τ (ρ c) ≠ ρ (τ c). So c ∉ E
    (else P9 contradicts). Get σ fixing E with σ c ≠ c (same existence lemma as in P7). σ ∈ Vsub
    by P4. Done.

## Why this is cheaper than the brief

No maximal tame extension, no ramification groups, no finite Galois theory over D. All the
"S_3 is non-abelian" content is the one-line computation in P7, and E is never shown abelian,
only that two specific automorphisms commute on it.

## Spike on P5 (do before anything else after P2; STOP and report if it looks > 40 KB)

Claim: the valuation of every nonzero element of Q_3(zeta_n), 3 ∤ n, is integral (nrm x ∈ 3^ℤ).
Then w - 1 has nrm 3^(-1/2) (since (w-1)^2 = -3 w), so w - 1 ∉ Qur, so w ∉ Qur.
Candidate routes (pick the cheapest, write the choice here before coding):
 (a) f = minpoly ℚ_[3] zeta has ℤ_[3] coefficients (zeta integral). Its reduction divides
     X^n - 1 over F_3, hence is squarefree. If the reduction were reducible, Hensel (Mathlib
     `HenselianLocalRing`, `Mathlib/RingTheory/Henselian.lean`; check an instance for ℤ_[3]
     exists, else `IsAdicComplete`) would factor f over ℤ_[3]. So the reduction is irreducible
     of degree d = deg f, so 1, zeta, ..., zeta^(d-1) are independent mod 3 and
     nrm (sum a_i zeta^i) = max |a_i| ∈ 3^ℤ.
 (b) Any Mathlib API for unramified extensions of ℚ_[p] (search `Unramified`, `IsUnramified`,
     `ramificationIdx` with `ℤ_[p]`).
 (c) Anything shorter you find. Any argument that ω ∉ Qur is acceptable.

## Rules for the agent (read the brief for the rest)

* WRITE EARLY. After each lemma compiles, append it to the module file at once and add one line
  to `Scratch/Mo214693-LOG.md`. Never reason for more than ~15 lines without writing a file or
  running a tool. Long derivations in your head are lost at context compaction.
* Keep a running state file `Scratch/Mo214693-VMOVES-STATE.md` (what is done, what is next,
  names and byte sizes). Update it after EVERY lemma. After a compaction, read ONLY this file,
  this plan, and the brief; do not re-read upstream modules wholesale (use lean_file_outline or
  grep for single declarations).
* Put the lemmas in new modules `Mo214693Skel/VMoves1.lean` (P0 to P4), `VMoves2.lean` (P5),
  `VMoves3.lean` (P6 to P9) and finish in `VMoves.lean` (P10), chained by imports in that order
  between `DArith` and `VMoves`. Fix the import of the module that follows each new one.
* If a lemma here is false or the statement needs changing, STOP and write the reason in the
  state file; do not silently change the plan.
* Budget: report in the state file at 60 KB added. Hard cap 110 KB.
