# Collaborator notes on Row E for nonics (2026-12-14), checked against the ledger

Sources: `notes/imports/collaborator-2026-12-14/Nonic-Generators.pdf` (3 pp.) and
`Nonic-Local-Theorem.pdf` (7 pp.), both dated 14 December 2026. Read and checked 2026-12-15.
Backend: Wolfram only. Script: `scripts/collab_nonic_rowE.wl`; every check in it passed.
Labels as in the ledger: `[exact]`, `[proof-review]` (paper proof read and its identities checked),
`[unchecked]`.

**Verdict.** Both notes are about **Row E** (`D1E.md`): the condition
`χ(t) = σ(t)E(t²) + at + b`, which is the same as `H(p₁,p₃,p₅,p₇) = 0`. Their `H` is exactly
`D1E.md` §0.1's, and the cubic form is `D1E.md` §2's normal form. **No field gets closed that was
not already closed, and the open targets (`q₃`, primitive totally real nonics in general) stay
open.** What the notes add:

1. Row E has rational points on real fields: all 11 Voight nonics, the first non-planted ones
   `[exact]`.
2. Row E has no local obstruction for *any* nonic étale algebra, by a hand proof
   `[proof-review]`. Most of this already follows from the B5 local theorem (§3).
3. There are infinitely many totally real `S₉` nonics in `P` with any finite set of prescribed
   local completions, and their defining polynomials are dense `[proof-review]`.
4. An independent proof of `S122.3` (the `Q₄`-line lemma), which had been marked *unchecked*.

**Notation.** The notes write **`M`** for the field of the PowerPoint toolkit. In this ledger that
field is **`P`**; `M` is the MathOverflow 518307 field (`CLAIMS.md` §2). Every construction in the
notes uses a rational sextic graph and a cubic Bézier, which are `P`-primitives. **Read every "lands
in M" in the notes as "lands in `P`".** None of it is a statement about the MO field `M`.

---

## 1. The eleven generators (`Nonic-Generators.pdf`)

**Claim.** Each of the 11 totally real nonic fields with root discriminant `≤ 14` (Voight's list)
has a generator `β = g(α)` whose characteristic polynomial is `σ(t)E(t²) + at + b`, with `σ, E`
monic rational cubics and `a, b ∈ ℚ`.

**Checked `[exact]`** (`collab_nonic_rowE.wl` §1). For each of the 11 rows:
- `f` is irreducible with 9 real roots, and `disc f ≤ 14⁹`.
- The square-free part of `disc f` is the printed one.
- `Res_x(f, t − g(x))` equals `σ(t)E(t²) + at + b`, using the p. 3 data.
- The result is irreducible, so `β` generates.

The row 01 example is right too: `χ(t)σ(−t) = P(t²) − Y(t)` with
`P = −u⁶ + 17u⁵ − 93u⁴ + 177u³ − 113u² + 10u` and `Y = t³ + t`.

**What is new.**
- All 11 fields were already in `P`. The 5 cubic towers were closed by solvable/imprimitive
  methods, and the 6 primitive `S₉` fields by B5 (`codex-2026-12/.../voight-nonics.md`). So no new
  field is closed.
- New: these are the **first rational Row E points on fields that were not built to have them**.
  `D1E.md` §4 found only the planted control `q_c`. Its §5 heuristic said the expected number of
  solutions "decays", and the variety is a degree-10 hypersurface, general type by a margin of
  one (§3). For small-discriminant fields that heuristic is too pessimistic, as it was for B5.
- From `σ = (t + c₀)(t² + h) + c₁` one gets `c₁ = s₀ − s₂s₁`. This is nonzero in ten rows,
  including all six primitive ones. So those points are not B5 points (`c₁ = c₂ = 0`) in
  disguise. Row 06 (a cubic tower, `σ = t³`) has `c₁ = 0`: it is the degenerate stratum where
  `c₁ = c₂ = c₃ = 0`.
- The search of the notes also ran on `q₃` and found **nothing**. That agrees with `D1E.md` §4,
  and `q₃` stays open.
- Row 09: Voight's printed Table 5 discriminant disagrees with the polynomial's. The value
  computed from the polynomial, 18,756,753,353, is the one the ledger already uses.

**Construction** (same as `D1E.md` §3). Draw the Bézier `(t², Y(t))` and `poly_graph P`. Restrict
to a rational box, read `t²`, take the root with the right sign, then apply the rational inverse
`x = R(β)`. Only `P`-primitives are used. The remark "no quartic graph over M is required" means
no `P`-quartic graph is needed.

## 2. The local theorem (`Nonic-Local-Theorem.pdf` pp. 1–5)

**Claim.** For every prime `p`, every degree-9 étale algebra over `ℚ_p` has a generator in cubic
form at a smooth zero of `H` with `c₁ ≠ 0`. The same holds over `ℝ`. No discriminant bound is
needed, and wild ramification at 2 and 3 is included.

**Structure of the proof**, with what was checked:
- **p. 2.** A smooth zero of `H` with `c₁ ≠ 0` gives the cubic form, with
  `σ = (t + c₀)(t² + h) + c₁` and `h = −c₂/c₁`. This is the Padé argument of `D1E.md` §1. Near a
  smooth local zero one can avoid repeated squares (`x_i = ±x_j`) and `c₁ = 0`, a codim-2 locus
  that also forces `c₂ = 0`. Needed: `H(9,9,9,9) ≠ 0` and `H(7,7,7,7) ≠ 0` `[exact]`.
- **p. 3, total degree 3.** If some factors have degrees summing to 3, put 1 there and vary one
  other factor of degree `m`. The linear term is `37800·m·s` `[exact]`. This also covers `ℝ`.
- **p. 3, cubic subfield.** Take `y` of trace zero in the cubic subfield. Then `H(y) = 0` and
  `∂ₛH(y+s)|₀ = −1400p₃³` `[exact]`. This covers every nonic field with residue degree > 1, and the
  tame totally ramified case `p ≠ 3`.
- **p. 3, 7+2, 7+1+1, 5+2+2, 5+4 (odd p).** Use a block with entries `±a`. Then
  `ε⁻⁶H = 1575·m·a⁶(n − n³)q + O(ε)` `[exact for m = 2, 4]`.
- **p. 3, 5+4 at p = 2.** `H = 4725·32(q+1)⁶(2q⁴ + 28q³ + 102q² + 133q + 32)` `[exact]`; Hensel
  from `q ≡ 0 (mod 2)`.
- **p. 4, D × ℚ_p** (8+1, 4+4+1). `ε⁻⁴H = −1575a⁶(P₁⁴ − 4P₁P₃ + 3P₂²) + O(ε)` `[exact]`, followed
  by isotropy of a rank-6 form over `ℚ_p`.
- **p. 4, totally ramified octic at 2.** The lowest term is `105·S·ε⁶`, with
  `S = p₁⁶ − 5p₁³p₃ + 9p₁p₅ − 5p₃²` `[exact]`. The trace-valuation rule then reduces `S` to `T₁T₅`.
  The rule and the table of `r` by `d mod 8` are `[proof-review]`, not recomputed.
- **p. 5, totally ramified nonic at 3 with no cubic subfield.** A case table in the different
  exponent `d ∈ {9, …, 26}` with a trace-valuation argument. **`[unchecked]`**: the table and the
  valuation inequalities were read but not recomputed. This is the one part worth an independent
  check. Cheapest way: rerun `check_b5_local.py`'s 3-adic fields, see the next paragraph.

The case list is complete: the partitions of 9 with no sub-sum equal to 3 are exactly 9, 8+1, 7+2,
7+1+1, 5+4, 5+2+2 and 4+4+1.

**Relation to the B5 local theorem** (`codex-2026-12/.../nonic-b5.md`, `[exact][proof-review]`).
A B5 point `y = (u, s) ∈ V_A` has `Tr u³ = (Tr u)³` and `Tr u⁵ = (Tr u)⁵`. That is exactly
`c₁ = c₂ = 0` for `u`, so `H(u) = 0`.
- At such a point `∂H/∂c₁ = 4725c₃`. So when `c₃ ≠ 0` the point is a smooth zero of `H`, and the
  collaborator's p. 2 "useful variant" moves it to nearby local zeros with `c₁ ≠ 0`.
- Checked on the first Voight field: the Codex B5 witness has `(p₁,p₃,p₅,p₇) = (2,8,32,135)`,
  `c₁ = c₂ = H = 0` and `∇H = (−18900, 1575, 0, 0) ≠ 0` `[exact]`.
- So the Row E local theorem **essentially follows from** the B5 local theorem (6,302 Hensel
  certificates plus a tame proof), up to a generic check `c₃ ≢ 0` on `V_A`. The collaborator's
  proof is independent of those certificates and needs no computer, which is its value.
- Globally, a B5 point has `c₁ = c₂ = 0`, so it does **not** give the Row E cubic form unless
  `c₃ = 0` as well. The notes say so, Generators p. 3. It gives the B5 construction instead, which is already enough.

**Effect on Row E.** `D1E.md` §6 listed a local obstruction as one way to kill Row E. That way is
now closed for every nonic. Row E stays open as a global question.

Compared with B5, Row E is the weaker target for a conditional argument. `V_A` is a klt Fano
(rationally connected), so Colliot–Thélène's conjecture predicts points. Row E is a degree-10
hypersurface in `ℙ⁸`, general type if its singularities are mild (`D1E.md` §3), and there local
solubility predicts nothing (Bombieri–Lang). **The B5 route stays the preferred conditional route.**

## 3. Global consequence (`Nonic-Local-Theorem.pdf` pp. 1, 6) `[proof-review]`

**Claim.** Fix a finite set `S` of primes and a degree-9 étale algebra at each. Then infinitely
many pairwise non-isomorphic totally real `S₉` nonic fields have those completions and a rational
Row E generator, so they lie in `P`. Their discriminants are unbounded.

**Proof.**
- Weak approximation on the 8 parameters `(σ, E, a, b)`, with local stability by Krasner/IFT.
- Three auxiliary unramified primes with Frobenius types `(9)`, `(8,1)` and `(2,1⁷)` force `S₉`.
  The 8-cycle with a fixed point gives double transitivity, and then a transposition gives `S₉`.
- A large ramified prime `ℓ` makes the fields distinct.
- The argument is standard and was read line by line.

A density statement comes with it: allowing a change of generator, the defining polynomials of
such fields are dense among real-rooted monic nonics, simultaneously at finitely many `p`.

**Relevance.**
- The ledger already has infinite `S₉` families in `P`: the PH-offset × conic family and Engine O.
- New: the **prescribed local behaviour**. It makes concrete, for totally real nonics over `ℚ`,
  the ledger's standing principle that no local invariant separates fields in `P` from the rest
  (`INDEX.md` §1).
- It does not reach any fixed field. The notes say so themselves (p. 1, "The distinction that
  matters").

## 4. The line obstruction (`Nonic-Local-Theorem.pdf` p. 7) `[proof-review]`

**Claim.** A primitive totally real nonic `K` has no rational line in `{p₁ = 0, p₄ = p₂²/6}`,
i.e. on `Q₄ = 6p₄ − p₂² = 0` inside the trace-zero hyperplane. The same holds over any real base
field over which `K` stays primitive.

**Comparison.** This is **`S122.3`** (Claude, Session 122, the `Q₄`-line lemma for `D_K`), which
was marked *unchecked* with a numerical check on 120 lines. The two proofs share their first half:
- average `p₄` over the circle, then equality in Cauchy–Schwarz, so every `|zⱼ|` is equal;
- then `e₁ = e₂ = e₄ = 0`, then `e₅ = e₇ = e₈ = 0`, so `χ_z = g(T³)`.

The collaborator's descent is new and avoids complexifying `K`:
`Re(zⱼ³) = 4Xⱼ³ − (2/3)Xⱼ`, which is proportional to `x³ − (p₂(x)/6)x`. That element has at most 3
conjugates, so it is rational, so `x` is rational, which contradicts trace zero. (Identity checked
by hand: `Re z³ = X³ − 3XY²` with `Y² = 2/9 − X²`.)

**Effect.** `S122.3` now has an independent written proof, from a separate author. It is upgraded
from *unchecked* to `[proof-review]`. Its scope over `P` is unchanged: the `Q₄` side of `D_K` is
dead for primitive `K`, and `Q₅` lines and 4-secant lines (`S122.4`) remain the live form.

## 5. What to do with it

- Nothing here changes a front's open problem. Row E, B5 and `D_K` stay where `FRONTS/` has them.
- **Optional audit**, low priority: recompute the p. 5 table (totally ramified nonics at 3 with no
  cubic subfield). Equivalently, test `c₃ ≢ 0` at the B5 Hensel points of `check_b5_local.py` for
  `p = 3`, which proves the same case a second way.
- **Possible Lean target, later.** The 11 certificates are as concrete as the Voight B5 ones
  (`lean-queue.md`: "easiest"). Following the standing decision (no new Lean until there are real
  research results), this is only a note, not a proposal.
