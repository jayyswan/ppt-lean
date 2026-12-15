# Lead B: a totally real A₉/S₉ field in M₈ alone (triage)

2026-12-15. Ledger `IDEAS.md` Lead B, front `FRONTS/trinomial-and-PRC.md`. Research only.
Backend: PARI/GP 2.17 (the sieve) and exact rational arithmetic in Python (the bounds).

**Verdict: no cheap route exists either way. Lead B is the general wall at nonic level, with a
gonality figure of 56,307 attached. Demote it from "falsifiable benchmark" to a reference
statement.**

## 1. What a positive answer needs [proof-review, from `decisive-curves.md`]

Codex's `decisive-curves.md` §1 and §6 (imported, 2026-12-12) already contain the argument. Here
it is specialised to m = 9.

- The decisive step must be a trinomial. Starting from L, the group of EL/L is A₉. A step of
  degree ≤ 8 has group inside S₈, which cannot have A₉ as a quotient. So the first step that
  changes the group is a real root of `Xⁿ + aX + b` over some F ⊂ M₈.
- That trinomial has a block structure. Its roots split into q ≥ 9 blocks of size r. Complex
  conjugation fixes every block (the target is totally real) and fixes at most three roots, so r
  is even, exactly one block is real and n ≥ 18. The step is an F-point on
  `X_n/B`, where `B = (S_r ≀ S_q) × S_{n−qr}`. These points must satisfy the two-real-root sign
  condition.
- Decisive-curves (3) gives a gonality bound, and here it is the key number. The geometric
  gonality of `X_n/B` is at least `(n−2)! / (2 (r!)^q q! (n−qr)!)`. That bound increases in n, q
  and r, so for m = 9 its minimum is at n = 18, q = 9, r = 2.

| shape (n, q, r) | cover degree over the t-line | unlabelled gonality ≥ | labelled gonality ≥ |
|---|---:|---:|---:|
| (10, 5, 2), quintics in M | 945 | 6 | 630 |
| **(18, 9, 2)** | 34,459,425 | **56,307** | 20,432,412,000 |
| (20, 9, 2) | 6,547,290,750 | 8,614,857 | 3.1·10¹² |
| (36, 18, 2) | 2.2·10²⁰ | 8.8·10¹⁶ | 5.6·10³² |

The ledger front quoted only the minimum over all m, "gonality ≥ 6", which is the quintic case.
**For M₈ and nonics the cheapest decisive curve has geometric gonality ≥ 56,307 and genus
6,136,613** (genus from `decisive-curves.md` §5). No degree-≤ 8 map to ℙ¹ exists. A chain of
degree-≤ 8 maps down to a curve with known dense points needs product degree × base gonality
≥ 56,307.

## 2. Reformulation at n = 18 [proof]

- A group preserves the pairing exactly when it commutes with the pairing involution ι.
- So, with no padding, the decisive trinomial is exactly a trinomial whose root algebra
  `F[x]/(xⁿ + ax + b)` has a fixed-point-free F-automorphism of order 2.
- The fixed algebra is the nonic block field D, and the root algebra is `D(√w)`.
- Writing `θ = u + √w` with `u, w ∈ D` gives the condition `Tr_{D/F}((u+√w)ᵏ + (u−√w)ᵏ) = 0` for
  k = 1..16.
- For F = ℚ and fixed D, that is 16 weighted-homogeneous equations (weights u: 1, w: 2) in 18
  coordinates. The labelled curve C_D, of genus 2.2·10¹², is cut out by these.
- [Heuristic] Points of height ≤ H number about `H^{27 − 136} = H^{−109}`. So ℚ-points are not
  expected, in line with Faltings.

## 3. Sanity sieve over ℚ [exact, negative]

**The test.** Suppose `Z¹⁸ − tZ + t` has its group inside S₂ ≀ S₉. Then at every good prime p,
every odd factor degree mod p occurs an even number of times. (A block cycle of length k gives
cycle type (k, k) or (2k).)

**The search.** Script `scripts/B_pairing_sieve.gp`, output `scripts/B_pairing_sieve_out.txt`.
It tested all t = a/b with |a|, b ≤ 150, gcd 1, and the real-root condition `t < 0` or
`t > 18¹⁸/17¹⁷`. That is 13,850 parameters, each against 25 good primes in [19, 2000].
**Survivors: none.**

**Controls.**
- `g(Z²)` with `g = Z⁹ − 3Z⁴ + 7Z + 1` passes 25/25 primes. Its roots pair as ±θ, so this is a
  positive control.
- The generic trinomial `Z¹⁸ − 5Z + 5` passes 12/25 and fails overall, the expected negative.

This only confirms the heuristic. It is not evidence about M₈, whose points need not be rational.

## 4. Consequences

- **Positive direction:** any example needs an M₈-point on a curve of gonality ≥ 56,307. That
  includes the relative version, a totally real A₉ extension of some F ⊂ M₈. No known M₈
  mechanism produces points on such curves. This is `(MS-C)`/PRC for M₈ at nonic level, the open
  problem itself.
- **Negative direction (an obstruction):** it would need non-density of M₈-points on these curves.
  That is the genus ≥ 6, gonality ≥ 9 non-density the ledger already names as the only possible
  disproof (INDEX §1). No soft invariant does it.
- **Contrast with P:** P reaches totally real S₉ fields (Voight, `9T33`) through quintic graphs and
  Béziers, steps of a kind M₈ lacks. So "M₈ ≠ P" is plausible but as hard as the main question.
- **Recommendation:** close Lead B as a work item. Keep the figure 56,307 (vs 6 for quintics in M)
  as the quantitative reason M₈-only constructions of totally real nonics are not expected.
