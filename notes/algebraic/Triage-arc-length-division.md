# Triage: arc-length elliptic division (2026-12-16)

Triage requested by `Outreach-and-next-steps.md` §4 ("Option for P only"): does any curve P can draw
have an arc-length differential that is holomorphic on a non-CM curve, so that `arc_of_length` divides
a real period by ℓ and puts real ℓ-torsion (hence (T), hence genus-one density) into P?

**Verdict: no. Keep the route parked.** Most of the answer was already in the repo, spread over five
notes, and the outreach note was written without them. The one new piece is §2, which shows why the
near-miss of `FIRST-KIND-IDEAS.md` §2.3 is useless for division. Labels: [Proof], [Cited-repo].

## 1. No drawable curve has a pure first-kind arc length on a non-CM curve [Cited-repo]

| Drawable family | Arc-length differential | Source |
| --- | --- | --- |
| `poly_graph`, cubic Bézier, any polynomial curve and its affine images | pole at the points over `t = ∞` (`w ~ t²`) | `H4.md` §1.2 |
| cubic Bézier, pure first kind | only when `Q = q(t−t₀)⁴ + q₀`, i.e. lemniscatic (CM) | `warp/FIRST-KIND-IDEAS.md` §4 |
| `power_law` | Fermat quotients `z² = 1 + t^{2n}`, CM, so torsion groups are abelian | `H4.md` §1.2 |
| ellipse, sine, and every tower word on them (affine maps, offsets) | double pole at `∞±` that offsets cannot touch; residue `±i⟨p,r⟩/|r|` | `offset-inversion/R4-combinations.md` §3 |
| orthogonal-column words with offsets | third-kind residues at the finite roots of `Q_i`; these cancel only when the net offset is 0 | R4 §3 item 3 (exhaustive case split not written out) |
| text and polar presets, at every handle value | never pure first kind | `FIRST-KIND-IDEAS.md` §7 |
| `exp_two` | genus 0 | `H4.md` §1.2 |

Composition does not create new shapes: chains are triangular (`R4` table, `R6-chains.md`).

## 2. "First kind plus a boundary term" does not divide [Proof]

`FIRST-KIND-IDEAS.md` §2.3 builds a legal curve `Σ_d`, for every modulus, with
`ds = c·ω + dB`, where `ω` is the invariant differential on `E: w² = Q(t)`, `c ∈ P^×`, and `B ∈ k(E)` is a
nonconstant rational function over a field `k ⊂ P` (there `B = tw/3 + (b₂/B²)·tw/(1+t²)`). R4 proves the
boundary term cannot be removed inside the tower.

**Lemma.** Suppose a single `arc_of_length` step on such a curve lands on a real ℓ-torsion point `P_ℓ`.
The arc starts at a P-point `R` and has length `λ ∈ P`. Then the algebraic number `B(P_ℓ)` already lies
in `P`.

*Proof.* Integrating gives `λ = c·(∫_O^{P_ℓ} ω − ∫_O^R ω) + B(P_ℓ) − B(R)`.
- `∫_O^{P_ℓ} ω` is a rational multiple of the real period `Ω`. `Ω` is a closed arc length, so it is in
  P.
- `∫_O^R ω` is in P because `F` is P-constructible on P-points.
- `B(R)` is in P because `B` is defined over `k` and `R` is a P-point.

Every term except `B(P_ℓ)` therefore lies in P. ∎

So the transcendental step is a disguised algebraic one: it reaches `P_ℓ` exactly when `B(P_ℓ) ∈ P`.
That condition is a membership question for an algebraic number in the ℓ-torsion field, and its
conjugates still carry the `GL₂(F_ℓ)` action unless `B` is special. When `deg B ≤ 8` the fibre
`B = B(P_ℓ)` has degree ≤ 8 over P, so the condition is equivalent to `P_ℓ ∈ E(P)`. In §2.3,
`deg B = 10` (pole orders 3+3 at `∞±` and 1 at each of the four points over `t = ±i`). This is the precise
form of Jason's Dec 1 remark that the route is "circular without a purely first-kind arc length".

## 3. Ceiling even if it worked [Cited-repo]

By Dickson, elliptic division values contribute only `PSL(2,ℓ)` and `A₅` as nonabelian composition
factors (`H4.md` §0 item 4). The route could close (T) and so genus-one density (`G1`, `S86.3`). It can
never supply `A_n` for n ≥ 6, nor `PSL(2,8)`, `PSL(2,9)`. Reaching `A_n` this way would need 2-division on
hyperelliptic Jacobians of genus ≥ 4 with free branch points, and drawable arc lengths never see more
than 5 free branch points (`W3.md` item 1).

## 4. What would reopen it

A new primitive whose arc length is pure first kind on a non-CM curve. The cleanest candidate is
`cosh x = c·cos y` (`FIRST-KIND-IDEAS.md` §3.1: arc length exactly `F(y | c²/(c²−1))`, no boundary term;
it is `Log` of a circle orthogonal to the unit circle). A Serret curve would also do. Adding either
is a toolkit decision for Jason, not a research step. Even then the gain is bounded by §3.
