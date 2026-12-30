# Real nonics with at least three conjugate pairs

**Claim.** Let `q ∈ ℝ[X]` have degree 9 and P-constructible coefficients, and suppose `q` has at
least three conjugate pairs of nonreal roots (so `s ∈ {3, 4}`, and at most three real roots).
Then every real root `β` of `q` is P-constructible.

**Status.** The construction is complete and every auxiliary equation has degree ≤ 6. Realness at
each step is supported by numerical evidence only (§4). A proof needs a rational certificate for
`s = 3` and `s = 4`, as `TotallyReal/Certificate.lean` provides for totally real septics and
octics (§5). Nothing here is formalized yet.

Notation: `A = ℝ[X]/(q)`, `Tr` is the trace on `A`, and `p_k(φ) = Tr(φ^k)`. `V = {φ : p₁(φ) = 0}`
is 8-dimensional. `s` is the number of conjugate pairs of nonreal roots.

---

## 1. Outline

1. Find `φ ∈ A`, P-constructible, with `φ ≠ 0` and `p₁(φ) = p₂(φ) = p₃(φ) = p₄(φ) = 0` (§2).
2. By Newton's identities the characteristic polynomial of multiplication by `φ` is
   `R(y) = y⁹ − (c₄y⁴ + c₃y³ + c₂y² + c₁y + c₀)` with P-constructible `cᵢ`. So `y = φ(β)`
   satisfies `y⁹ = quartic(y)`.
3. **Engine.** `y` is P-constructible. Cross `restrict (power_law 1 9)` with the general quartic
   graph (`scale_y c₄` of Lemma Q). This is the `n = 9` copy of the octic engine
   `powerLaw_quartic_root_Pconstructible`. The case `c₄ = 0` is
   `powerLaw_cubic_root_Pconstructible (n := 9)`, and negative `y` is handled by reflection.
4. **Recovery.** `β` is a root of `φ − y`, which is nonzero (`φ ≠ 0` and `p₁(φ) = 0` make `φ`
   nonconstant) and has degree ≤ 8. The octic theorem `root_Pconstructible_deg8_coeffs` returns
   `β`.
5. Non-monic `q`: normalize. Non-separable `q`: the `gcd(q, q')` argument with the octic
   theorem, as in `root_Pconstructible_of_nonSeparable_eight`.

Steps 2–5 are routine copies of existing degree-8 code. Step 1 is the new content.

## 2. Constructing φ (killing four power sums)

All forms below have P-constructible coefficients in the basis `1, X, …, X⁸` of `A` (traces of
products of companion-matrix powers).

**(a) A point `P₀ ≠ 0` with `p₁ = p₂ = p₃ = 0`.** This is the octic construction in dimension 8,
`s ≥ 2` branch:
- a cone point (`p₂ = 0`, one quadratic);
- definite 2-planes from two conjugate pairs, projected orthogonally to the cone point;
- a totally isotropic plane, on which `p₃` is a binary cubic, killed by `binary_cubic_zero`.

**(b) The surface of lines through P₀.** A line `P₀ + t·x` lies in `{p₁ = p₂ = p₃ = 0}` if and
only if `x` satisfies

| condition | degree in `x` |
|---|---|
| `p₁(x) = 0`, `B(P₀, x) = 0`, `C(P₀, P₀, x) = 0` | linear |
| `Q(x) := p₂(x) = 0` | 2 |
| `C₂(x) := C(P₀, x, x) = 0` | 2 |
| `C₃(x) := p₃(x) = 0` | 3 |

Here `B` is the polar of `p₂` and `C` the polarization of `p₃`. The conditions are unchanged by
`x ↦ x + cP₀`. Working modulo `P₀`, `x` lives in a 5-dimensional space `W`, i.e. in `ℙ⁴`. There
`{Q = C₂ = 0}` is a quartic del Pezzo surface `S`, and the lines are the curve `S ∩ {C₃ = 0}`.
That curve has degree 12, and slicing it generically gives a degree-12 equation. The next step
avoids that.

**(c) Conics on S (avoiding the degree-12 equation).**
1. Solve `det(Q + λC₂) = 0` on `W`. This has degree 5, so a real root always exists. Choose a
   real root `λ` whose rank-4 member has signature `(2, 2)`.
2. That member is a cone over a ruled quadric surface. Writing it as `X₁² + X₂² − X₃² − X₄²`
   (square roots of positive P-numbers), its ruling planes are
   `Π_μ : X₁ − X₃ = μ(X₄ − X₂),  μ(X₁ + X₃) = X₄ + X₂`, with `μ` rational.
3. On `Π_μ`, `Q = −λC₂`, so the conic `Π_μ ∩ {Q = 0}` lies on `S`. A point on it costs one
   square root, and projecting from that point parametrizes the conic rationally.
4. `C₃` restricted to the conic is a **sextic** in the parameter. A real root gives `x`.

**(d) The quartic.** `p₄(P₀ + t·x)` is a quartic in `t`. A real root gives
`φ = P₀ + t·x`, with `p₁ = p₂ = p₃ = p₄ = 0` and `φ ≠ 0`.

Equations solved in this step: degree 2 and 3 for `P₀`, then 5, square roots, 6 and 4. All have
degree ≤ 6, so `root_Pconstructible_le_six_coeffs` suffices, and degree 6 is needed only for the
sextic.

## 3. Why `s ≥ 3`

The construction above is algebraic and works over `ℂ` for every `s`. The hypothesis on `s`
enters through realness.
- **`s ≤ 1` is impossible for any method.** If `p₁ = … = p₄ = 0`, then `R = y⁹ + c₄y⁴ + … + c₀`.
  The gap from `y⁹` to `y⁴` has odd length, so Descartes' rule allows at most 5 real roots. But
  `R` has at least `9 − 2s` real roots, which forces `s ≥ 2`.
- **`s = 2` fails for this construction.** Across ~140 real lines, real lines through `P₀` existed
  only when `p₄(P₀) > 0`, and on every one of them `p₄` stayed positive. The quartic in step (d)
  never had a real root. This is structural: on every real line in `{p₁ = p₂ = p₃ = 0}`,
  `p₄ > 0` holds when `s = 2` (numerical, 25 of 25; see `NOTES-general.md`, result 3). Real conics
  do avoid this, with `p₄` an octic on them, but no cheap conic construction is known yet.
- **`s = 3, 4`: every step has real solutions** (§4).

## 4. Numerical evidence

All in Wolfram, machine precision. Root-value coordinates make the forms universal for each `s`:
in `φ ↦ (φ(αᵢ))`, `p_k = Σ y_j^k + 2 Σ Re (u_l + i v_l)^k`, independent of `q`.

| check | s = 3 | s = 4 |
|---|---|---|
| eliminant degree of the line curve on a generic slice | 12 | 12 |
| real lines through random `P₀` (counted over slices) | 96 | 58 |
| … of which the quartic of step (d) has a real root | 88 | 56 |
| pencils with a real `(2, 2)` member | 2 of 2 | 2 of 2 |
| ruling parameters `μ` with a real sextic root (step c4) | 5 of 24 | 24 of 24 |
| … of which the resulting line had a real quartic root | 5 of 5 | 24 of 24 |
| real solutions of `p₁ = … = p₄ = 0` (minimum of `Σ p_k²` on the sphere) | ≈ 10⁻²⁶ | ≈ 10⁻¹⁷ |

In all 6 pencils tested (`s = 3, 4`, two seeds each, plus the `s = 2` runs), exactly one real
singular member had signature `(2, 2)`.

## 5. What is still needed for a proof

1. **Realness certificate.** Following `TotallyReal/Certificate.lean`: for each `s ∈ {3, 4}`, a
   rational configuration in root-value coordinates where every step has a *simple* real root.
   For step (c1) that means a simple root of the degree-5 determinant with the right signature.
   Chain openness (Lemma C) and density of P-constructible inputs (§2.6 of
   `archived files/PLAN-totallyreal.md`) then cover all `q` with that `s`.

   The construction is in coefficient coordinates, but realness depends only on `s`, because the
   forms in root-value coordinates are universal. So two certificates suffice.
2. **The `n = 9` engine:** a copy of `Octic/Engine.lean`.
3. **The trace-form layer in dimension 8**, plus the dimension-generic `stereo`/projection helpers
   already written for `Octic/`.
4. **The pencil step (c1–c3):** symmetric 5×5 matrices, the determinant, signature, and ruling
   planes. This part is new.

## 6. Reproducing the numbers

Every computation used root-value coordinates `z ∈ ℝ⁹`, where `r = 9 − 2s` coordinates are real
roots and `s` pairs `(u, v)` represent conjugate pairs:

```wolfram
pk[z_, k_, r_, s_] := Sum[z[[i]]^k, {i, r}] +
  2 Sum[ComplexExpand[Re[(z[[r + 2 j - 1]] + I z[[r + 2 j]])^k]], {j, s}];
```

The construction itself:
- `P₀`: `NSolve` of `{p₂ = 0, p₃ = 0}` on a random 3-dimensional subspace of `V`.
- `W`: `NullSpace` of `{c₁, ∇p₂(P₀), ∇p₃(P₀)}`, orthogonalized against `P₀`.
- Pencil: `NSolve[Det[AQ + λ AC2] == 0]`.
- Ruling planes from the eigen-decomposition of the singular member.
- Step (c4): `NSolve[{Q == 0, C₃ == 0}]` on `Π_μ`.
