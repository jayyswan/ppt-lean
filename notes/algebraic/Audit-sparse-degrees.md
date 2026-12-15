# Audit: Codex `sparse-degrees.md` §§2–5

2026-12-15. Ledger `IDEAS.md` audit queue item 2, front `FRONTS/trinomial-and-PRC.md` §4 item 4.
Source: `notes/imports/codex-2026-12/workspaces/2026-12-12_can/outputs/sparse-degrees.md`.
Research only. Backend for the explicit checks: Wolfram Language
(`scripts/audit_sparse_degrees.wl`).

**Verdict: §§2–5 hold. I found no gap that affects a statement. There are three places where
the text is terse or slightly off, all repairable in a line (§6 below). The Sparse-PRC claim's
part from §§2–5 moves to `[proof-audited]`. §6 of the source (properness of U, its totally real
part) was not in scope and stays `[proof-review]`.**

What "audited" means here: each step was re-derived by hand. Standard theorems the source
cites were taken as known and not re-proved. They are: smoothness of the Hilbert square;
Bertini with finitely many base points; Harris's uniform position (full symmetric sectional
monodromy in char 0); Hilbert irreducibility with real approximation (Serre, *Topics*, §3.5);
Hilbert sets of a finite extension containing Hilbert sets of the base (Fried–Jarden 12.3.3);
Prestel's definition of PRC. I did not open the linked papers.

## 1. Logical skeleton

1. **§2 (lemma).** X smooth, geometrically integral, positive-dimensional over ℚ, with a real
   patch V. If **ind(X over ℚ(i)) = 1**, then for every n ≥ n₀(X) and every signature r ≡ n
   (mod 2), r ≥ 1: there is a degree-n S_n field H, disjoint from any given Galois field. Each
   real embedding of H gives a point of V after at most one real quadratic step.
2. **§3.** A Sylow quotient X′ = (Xᵐ ∖ Δ)/G has index prime to p and dividing the old one.
   Points of X′ in its patch lift to X through real cyclic steps of degree p. Iterating gives
   index one.
3. **§4.** Enumerate all (variety, basic patch) requests and give each index-one request an
   auxiliary of a new degree in N. Weil restriction moves the result from ℚ to any real B ⊇ A
   closed under positive square roots. If B is also closed under real cyclic steps, it is PRC.
4. **§5.** The pair-twisted trinomial surface, together with §4, forces B to have no real
   cyclic extension of odd prime degree. A second use of the surface, with
   T = B(α) × B^{m−e}, puts every α in B.

The dependency is 2 → 4 (first assertion) → 5 (cyclic step) → 3 → 4 (second assertion) → 5
(final step). It is not circular. The cyclic-step argument in §5 uses only §4's first
assertion, which needs a B(i)-point and not a closed cyclic tower.

## 2. §2, the real specialization lemma

**§2.1, one real component.** Y = Hilb²Z(ℝ) has three kinds of point: pairs of distinct real
points, conjugate pairs {z, z̄}, and real double points (real point plus real tangent direction).
- *Conjugate pairs are connected.* For dim Z ≥ 2, Z(ℝ) has real codimension dim Z ≥ 2 in
  Z(ℂ), so Z(ℂ) ∖ Z(ℝ) is connected. For curves it can fall into two halves (a dividing curve),
  but conjugation swaps them, so the quotient is still connected. ✓
- *Double points are limits of conjugate pairs.* Local model (midpoint m, direction [v], s): the
  pair is m ± √s·v, so s > 0 gives two real points and s < 0 a conjugate pair. So the closure of
  the conjugate-pair set contains every real double point, and M is a single component. ✓ The
  same model at a double point over V gives the patch W (s > 0). ✓
- *Degree-one zero-cycle with real support in M.* The geometric orbit O of a ℚ(i)-point and its
  conjugate Ō are Gal(ℚ̄/ℚ(i))-orbits (the subgroup is normal), so they are equal or disjoint.
  - Equal: O is a ℚ-point of degree m. A direction rational over its residue field gives m
    double points with real direction at the real members. ✓
  - Disjoint: complex conjugation swaps O and Ō. A real member {a, b} of O × Ō then has b = ā
    with a nonreal, so it is a conjugate pair in M. ✓
  - A prime dividing every m_j or m_j² divides every m_j, so the gcd stays 1. ✓

The pairing trick is what makes the weaker hypothesis "index one over ℚ(i)" enough
(ind_ℚ(i) | ind_ℚ | 2·ind_ℚ(i)). Good design, and correct.

**§2.2, a curve through the support.** Checked:
- A finite set in a connected manifold of dimension ≥ 2 lies on an embedded circle.
- The circle is cut out transversely by d − 1 functions. C¹ approximation uses even-degree
  forms over (ΣX²)^e. The real support is imposed exactly with interpolants. The nonreal
  support is imposed by first dividing by a sum-of-squares form Q that is positive on the real
  locus.
- The vanishing conditions are ℚ-linear, so rational tuples are dense in the real subspace.
- Bertini on Bl_S Y: |eH − E| restricts to hyperplanes on each exceptional P^{d−1}, so d − 1
  general members meet it in one point and the image curve is smooth at S. A smooth complete
  intersection of positive dimension is connected, hence geometrically integral.
- Transverse stability in the tube gives one circle through the real support. ✓

Then [D − P] ∈ T (the identity component). Real support points move to P along the circle.
Nonreal pairs move to 2P along a path and its conjugate. ✓

**§2.3, prescribing the signature.** Checked:
- Ball from real points. The real holomorphic differentials have real dimension g. One that
  vanishes on an arc is zero, so g points on I give a submersion.
- Ball from conjugate pairs. In a local coordinate with conj (x, y) ↦ (x, −y) and ω = f dz, f
  real on the axis: z ↦ [z + z̄ − 2P] is 2 Re ∫ω. Its x-derivative is 2 Re f(z), which tends to
  2f(x). So pairs near the real points of a submersive tuple are submersive too. ✓
- Filling the torus. k copies of a ball of radius ρ, lifted to ℝᵍ, give a ball of radius kρ.
  With r + 2h = n, one of r and h is at least n/3, so the threshold is uniform in the
  signature. ✓
- Coincidences. Each one is a proper condition on the smooth fibre of the sum map, because
  there are two reserved blocks to compensate in. ✓
- From real divisor to rational point. A real divisor in |nD| has a real section. Simple
  divisors with the given real pattern form an open set of hyperplanes. Then sectional
  monodromy S_n (regular), Hilbert irreducibility with real approximation, and disjointness from
  K through Hilbert sets over K. ✓
- Back to X. At a real embedding of H the point is a pair of distinct real points of V, i.e.
  H[t]/(t² − δ) with δ > 0 there. That is one real quadratic step. ✓
- Primitive element in the open configuration. H is dense in H ⊗ ℝ ≅ ℝʳ × ℂʰ. ✓

## 3. §3, lowering the index

- *Free action.* A nontrivial permutation moves every tuple with pairwise distinct entries, so
  X′ is smooth and geometrically integral. ✓
- *ind(X′) divides ind(X).* We have ind(Xᵐ) = ind(X) by projection and the diagonal. Deleting
  a closed set does not change the index (the source's own proof, via a curve through the point
  and differences of large multiples). Pushforward to the quotient can only lower degrees. ✓
- *Prime to p.* The cycle of G-orbits of injective m-tuples from the d conjugates has degree
  C(d, pᵃ)·pᵃ!/|G|. By Lucas, C(d, pᵃ) ≡ d/pᵃ (mod p) when v_p(d) = a, and pᵃ!/|G| is prime
  to p by Sylow. Checked mechanically for p ≤ 7, a ≤ 3, d ≤ 400. ✓
- *Iteration terminates.* Each pass clears one prime without raising the others. ✓
- *Lifting.* The fibre over an F-point is a G-torsor. Galois commutes with G, so it acts through
  a subgroup of G (via an anti-homomorphism, which does not matter). Over the designated patch
  the fibre is G·(real tuple), all real, so the splitting field is real. A p-group has a
  subnormal series with factors of order p. ✓

## 4. §4, the list and passage to B

- *Joint disjointness.* Each new S_n field is disjoint from the compositum of the earlier ones.
  ✓
- *First assertion.* A chosen real root θ_j gives ℚ(θ_j) ≅ H_j with one real embedding, and the
  lemma covers every real embedding. So the point is over A(√δ), whatever root was chosen. ✓
- *Passage to B.*
  - Every real place of b′ = b(√e) lies over the selected place of b (e > 0 there, < 0 at the
    other real places), and √e ∈ B.
  - The restriction R = Res_{b′/ℚ} X is smooth and geometrically integral.
  - R(ℝ) is the product over places, so a patch can be imposed in the factor of the actual
    embedding.
  - R(B) → X(B) via b′ ⊗ B → B.
  - R(ℚ(i)) = X(b′(i)) ∋ the B(i)-point. This uses that b′ is real, so b′ ⊗ ℚ(i) is a field. ✓
- *PRC.* Positive square roots force the ordering to be unique. With dense points on smooth
  real loci this is Prestel's PRC. ✓

## 5. §5, trinomials supply the cyclic steps

- *The surface.*
  - For (a, b) ≠ (0, 0), X^{2m} + aX + b has at most one repeated root, and it is double. If
    a ≠ 0, f = f′ = 0 forces x = −2mb/(a(2m − 1)), where f″ ≠ 0. If a = 0, b ≠ 0 the polynomial
    is separable. (A triple root forces a = b = 0, checked with `Reduce` for m = 2, 3, 4.)
  - So every nonzero list has at least 2m − 1 distinct entries. That gives the (2m − 2) ×
    (2m) power-sum Jacobian full rank (Vandermonde).
  - So the projective curve is a smooth complete intersection, hence connected and integral.
  - The cone minus the discriminant, divided by the free (ℤ/2)ᵐ, gives a smooth geometrically
    integral surface. Twisting the labels by Hom(T, B̄) keeps that. ✓
- *Kummer point.*
  - ζ_p ∈ L(i) ⊆ B(i). This is the only use of L ⊆ B.
  - T(i) = B(i)(w), wᵖ = c, and N(X² − w²) = X^{2p} − c², which is separable. Identity checked
    for p = 3, 5, 11; in general it is Π(T − ζᵏS) = Tᵖ − Sᵖ.
  - The point has a = 0. That is allowed, since the surface only removes the discriminant. ✓
- *Real patch.*
  - X^{2p} − X − 1 is convex with f(0) < 0, so it has exactly 2 real roots (checked for
    p ≤ 13).
  - The two real roots go to the selected label, and the p − 1 conjugate pairs go to the other
    p − 1 real labels. ab ≠ 0 there. ✓
- *Rescaling.* X = κY with κ = −b/a gives Y^{2p} − uY + u, u = a^{2p}/b^{2p−1}. Checked
  symbolically for p = 3, 5, 7. ✓
- *Contradiction.* g(ρ) ∈ T with σ₀(g(ρ)) = 0. If T is a field, σ₀ is injective, so every
  conjugate quadratic vanishes at ρ. That is a repeated root of a separable norm. ✓
- *Final step.* T = B(α) × B^{m−e}. Root bookkeeping:
  (r_α − 1 + m − e) + 2·(e − r_α)/2 = m − 1 conjugate pairs, checked for every
  (m, e, r_α) with m ≤ 11. The B(α)-component of g(ρ) vanishes, so e = 1. ✓

## 6. Remarks (none changes a statement)

1. **§2.2, smoothness at the nonreal support.** After the Q-division the approximants are Q·pᵢ.
   At a nonreal point of S, where Q = 0, every differential d(Q·pᵢ) = pᵢ·dQ is a multiple of
   dQ. So the tuple has rank ≤ 1 there, which is singular once d − 1 ≥ 2. Independence at S
   therefore comes only from the separate clause "require independent first derivatives at S
   by interpolation". That is a nonempty Zariski-open condition on the ℚ-space of tuples
   vanishing on S (in high degree, sections vanishing on S surject onto ⊕ T*_s), so it is
   compatible with the Euclidean-open approximation. The text should say that the
   Q-construction alone does not give it.
2. **§4, shrinking can lose the B(i)-point.** "Shrink to a smooth affine variety about a real
   point" may delete the B(i)-point that is later used to show ind_ℚ(i)(R) = 1. There are two
   one-line repairs: choose an affine open containing both points, or invoke the
   index-invariance lemma of §3.
3. **§5, the bound m ≥ [B(α):B] + 2 is larger than needed.** Any odd prime m ≥ e works. The
   contradiction needs only e ≥ 2 conjugate quadratics vanishing at ρ. Harmless.

## 7. What this does and does not change

- **Sparse construction theorem (§1, first block): `[proof-audited]`.** So is the "consequence
  for the original problem": in a field ⊇ L closed under positive square roots and
  X^{2p} − uX + u, it suffices to have one root of every rational S_n polynomial in prescribed
  open configurations along an unbounded sequence of degrees.
- **U-bullets of §1 (U is PRC, its totally real part is that of L, one trinomial over U):** PRC
  follows from §4 once U is closed under real cyclic steps. That closure, the commutator
  argument for U ∩ ℚ^tr, and the trace formula are §6 of the source. They are unaudited and stay
  `[proof-review]`.
- **The gap of §7 of the source is untouched.** The theorem needs *some* S_n polynomial in
  each open configuration. Open boxes never reach the exact trinomial locus (PLAYBOOK: "open-box
  density ≠ exact locus membership"). This audit makes the reduction safe to build on. It does
  not move (MS-C).
