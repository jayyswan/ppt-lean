# MO 214693 - written proof (blueprint) of the local claim, p = 3

Author: Claude Sonnet 5.5 (subagent), 2026-12-25. Deliverable of Stage A, `Scratch/Mo214693-PLAN.md` section 3.
Source sketch: `notes/imports/codex-2026-12/workspaces/2026-12-12_cont/outputs/trinomial-rounds.md`, sections 1-5.
Lean statement: `local_claim` in `Scratch/Mo214693Skel/LocalClaim.lean`; definitions in `Scratch/Mo214693Skel/Local.lean`.
Progress log: `Scratch/Mo214693-HANDOFF-blueprint.md`.

STATUS: a complete written proof, written from scratch by one agent. It has NOT been independently audited.
Every step is tagged. Nothing is tagged `[unproved]`: I found no step that I could not prove, and no counterexample.
Several steps of the source sketch were wrong or incomplete as written and are repaired here (section 10).
The numerical sanity checks (section 11) test the arithmetic of discs and distances but cannot test the steps that
involve the automorphism sigma (LC10, LC11, LC13); those rest on the written proof alone.

Tags: `[proved here]` = proof written in this file; `[from source, checked]` = taken from the sketch, and I re-derived it;
`[from source, NOT checked]` = taken without re-derivation (none remain except remarks on odd p > 3);
`[numerical]` = Wolfram check, evidence only; `[unproved]` = none.

---------------------------------------------------------------------------------------------------

## 1. Conventions

K := K3 = algebraic closure of Q_3. nrm := the unique absolute value extending |.|_3 (in Lean `nrm x = ||x||`, the spectral norm,
`nrm_eq_norm` is `rfl`). nrm(3) = 1/3 (`nrm_natCast`, `nrm_three_lt_one`).

**Additive valuation (defined once).** For x != 0 put `v(x) := -log_3 nrm(x)`, and `v(0) := +infinity`. So `nrm(x) = 3^(-v(x))`,
`v(3) = 1`, and for an integer m: `v(m) = padicValInt 3 m` (so `v(m) = 0` iff 3 does not divide m). The dictionary:

| statement in v | statement in nrm |
| --- | --- |
| v(x) >= r | nrm(x) <= 3^(-r) |
| v(x) > r | nrm(x) < 3^(-r) |
| v(x) = r | nrm(x) = 3^(-r) |
| v(x) > 0 | nrm(x) < 1 (x lies in the maximal ideal m) |
| v(x) >= 0 | nrm(x) <= 1 (x lies in the valuation ring O) |

In the Lean development it is advisable to NOT define v, and to state every lemma with nrm and real powers `(3:R)^(-r)`, or to define
`val x := -Real.logb 3 (nrm x)` once and prove the five rules below. Strictness is always stated in the table's terms.

Elementary rules (all follow from nrm being multiplicative and ultrametric; `IsUltrametricDist.norm_add_le_max` is already used in Local.lean):

* (V1) v(xy) = v(x) + v(y), v(1/x) = -v(x), v(-x) = v(x), v(x^m) = m v(x) for m in Z (x != 0).
* (V2) v(x+y) >= min(v(x), v(y)), with equality if v(x) != v(y).
* (V3) Unique minimum. If x_1, ..., x_M are finitely many elements and exactly one index j0 has v(x_j0) < v(x_j) for all j != j0,
  then v(sum x_j) = v(x_j0). If only `v(x_j) >= w` for all j then `v(sum) >= w`.
* (V4) If v(x - 1) > 0 then v(x) = 0. If v(x-1) >= r and v(x'-1) >= r (r > 0) then v(xx' - 1) >= r and v(1/x - 1) = v(x-1) >= r.
  (`norm_eq_one_of_norm_sub_one_lt_one`, `norm_mul_sub_one_lt_one`, `norm_inv_sub_one_lt_one` in Local.lean.)
* (V5) For every automorphism sigma over Q_3: v(sigma x) = v(x) (`nrm_sigma`).
* (V6) Existence of an element of prescribed positive rational valuation: for integers m, q > 0 there is D in K with D^q = 3^m
  (`IsAlgClosed.exists_pow_nat_eq`), and then v(D) = m/q. Existence of N-th roots: for c != 0 and N > 0 there is beta with beta^N = c.

**Words.** O = {v >= 0}, m = {v > 0}. A polynomial lies in O[X] if all coefficients have v >= 0.

**Notation fixed for the whole proof (p = 3).**
For N >= 1 write N = 3^a N' with 3 not dividing N' (a = padicValNat 3 N).
`T_i(h) := a - i + 3^i h` (0 <= i <= a), `psi(h) := min_{0<=i<=a} T_i(h)`, `phi(h) := psi(h) - h` (h > 0),
`h_i := 1/(2 * 3^(i-1))` for 1 <= i <= a (so h_1 = 1/2, h_2 = 1/6, h_3 = 1/18, ...), conventions `h_0 := +infinity`, `h_(a+1) := 0`.
`Theta_i := psi(h_i) = a - i + 3/2` for 1 <= i <= a, `Theta_0 := +infinity`, `Theta_(a+1) := 0`.
(If a = 0 there are no breakpoints, psi(h) = h.)

## 2. The statement

**Theorem LC (local claim, p = 3).** Let sigma be an automorphism of K over Q_3 such that
(i) for all x != 0: nrm(sigma(x)/x - 1) < 1 (IsWild);
(ii) sigma fixes every root of unity (FixesRootsOfUnity) [NOT USED anywhere below];
(iii) sigma fixes every x with x^M = a, a in Q_3^x, M >= 1 (FixesRadicals).
Let n > r > 0 be coprime integers, t in Q_3, t != 0, z in K with z^n = t (z-1)^r. Then sigma^3(z) = z.

Hypothesis (ii) is not needed: the only roots of unity that appear get absorbed into radicals of elements of Q_3 (LC8). Nothing about
ramification groups or the order of sigma is used. `[proved here]`.

Which parts use p = 3 specifically, and which work for any odd p, is discussed in section 10 (item G12).

## 3. Overview of the proof

1. z != 0, 1. Split on v(t) (integer, since t in Q_3^x): v(t) = 0 (unit case, LC5), v(t) > 0 (row 1), v(t) < 0 (rows 2 and 3) (LC6).
2. Unit case: at most two roots in a residue class; sigma preserves classes; a swap is impossible because nrm(-2) = 1. Elementary, no disc theory.
3. Non-unit case: after a Mobius-type change of variable y in {z, 1-z, 1/z} one gets `y^N = c (1-y)^u` with v(y) = s > 0,
   gcd(N, |u|) = 1, c in Q_3^x. Roots y cluster around the N-th roots beta of c (which sigma fixes).
4. A radius rho and an index k are chosen from s (LC7). Each root lies in a disc `D(beta) = {y : v(y/beta - 1) >= rho}`, and each disc contains at most 3^k
   distinct roots (LC8, a Newton-polygon counting argument done by hand, LC4).
5. S := the set of roots in one disc is stable under sigma. If |S| <= 3 (k <= 1): sigma^3 = id on S because a transposition would force nrm(-2) < 1 (LC10).
   If all mutual distances in S are equal: telescoping (LC11). Otherwise k >= 2 and the distances are exactly two values d < b < 2d (LC12),
   and a cancellation argument with e = sigma(q)/q gives v(sigma^3(y)/y - 1) > b, forcing sigma^3(y) = y (LC13).
6. Assembly (section 8).

## 4. Part A: valuation lemmas

### LC0. Powers close to 1  `[proved here]`

**Statement.** Let eps in K with v(eps) > 0 and u in Z. Then there is g in K with v(g) >= 0 such that
`(1 - eps)^u = 1 - u*eps + eps^2 * g`. Consequently
(C1) v((1-eps)^u - 1) >= v(eps), with equality when 3 does not divide u (v(u) = 0);
(C2) v((1-eps)^u - 1 + u*eps) >= 2 v(eps).
(Here (1-eps)^u is the zpow; 1 - eps is a unit by V4.)

**Proof.** u >= 0, induction on u: u = 0 take g = 0. If `(1-eps)^u = 1 - u eps + eps^2 g` then
`(1-eps)^(u+1) = (1-eps)(1 - u eps + eps^2 g) = 1 - (u+1) eps + eps^2 (u + g(1 - eps))`, and `v(u + g(1-eps)) >= 0`.
u < 0, write u = -M, M > 0: put `eps' := 1 - (1-eps)^(-1) = -eps/(1-eps)`, so v(eps') = v(eps) > 0 and `(1-eps)^u = (1-eps')^M`.
By the first case `(1-eps')^M = 1 - M eps' + eps'^2 g'` with v(g') >= 0. Now `-M eps' = M eps/(1-eps) = M eps + M eps^2/(1-eps)`, and `eps'^2 = eps^2/(1-eps)^2`,
so `(1-eps)^u = 1 + M eps + eps^2 (M/(1-eps) + g'/(1-eps)^2) = 1 - u eps + eps^2 g`, v(g) >= 0 (V4: v(1-eps) = 0).
(C2) is the identity. (C1): `(1-eps)^u - 1 = -u eps + eps^2 g`; v(eps^2 g) >= 2v(eps) > v(eps) >= v(u eps); and if v(u) = 0 then v(u eps) = v(eps) < v(eps^2 g), so equality by V2.
**Lean notes.** Induction on `Int` via `Int.induction_on` or split `u = ofNat` / `negSucc`; `zpow_neg`, `zpow_natCast`, `field_simp`. No library fact needed.

### LC1. Valuations of binomial coefficients  `[proved here]`

**Statement.** Let N >= 1, a = padicValNat 3 N. For 1 <= j <= N put `i'(j) := min(padicValNat 3 j, a)`. Then
(a) `v(choose N j) >= a - i'(j)` (here v of the integer, i.e. padicValNat 3 (choose N j)); in particular `>= 0`.
(b) for 0 <= i <= a: `padicValNat 3 (choose N (3^i)) = a - i` exactly.

**Proof.** (a) Identity `j * choose N j = N * choose (N-1) (j-1)` (`Nat.add_one_mul_choose_eq` with n = N-1, k = j-1, after rewriting; or `Nat.succ_mul_choose_eq`).
Taking padicValNat: `padicValNat j + padicValNat (choose N j) = a + padicValNat (choose (N-1) (j-1)) >= a`. So `v(choose N j) >= a - v_3(j)`; also `>= 0`; together `>= a - min(v_3 j, a)`.
(b) Same identity with j = 3^i: `i + v(choose N (3^i)) = a + v(choose (N-1)(3^i - 1))`. Claim `v(choose (N-1)(3^i - 1)) = 0` when 3^i divides N. By Kummer
(`padicValNat_choose`, with n = N-1, k = 3^i - 1, n - k = N - 3^i): v equals the number of l >= 1 (l < b, any b > log_3 n) with `3^l <= k % 3^l + (n-k) % 3^l`.
For l <= i: `k % 3^l = 3^l - 1` and `(n-k) % 3^l = 0` (3^i divides N - 3^i), sum `3^l - 1 < 3^l`.
For l > i: `k % 3^l = 3^i - 1`, and `(n-k) % 3^l` is a multiple of 3^i below 3^l, so `<= 3^l - 3^i`; sum `<= 3^l - 1 < 3^l`. So no carries, v = 0.
**Lean notes.** `padicValNat_choose` (Kummer; present in `Mathlib/NumberTheory/Padics/PadicVal/Basic.lean`), `Nat.add_one_mul_choose_eq`, `padicValNat.mul`. Alternative to Kummer:
Lucas (`Choose.choose_modEq_choose_mod_mul_choose_div_nat`) or the product formula `choose (N-1)(j-1) = prod_{d=1}^{j-1} (N-d)/d` with `v(N-d) = v(d)` for 1 <= d < 3^i <= 3^a.

### LC2. Piecewise-linear data  `[proved here]`

All statements are for a fixed N >= 1 with a = v_3(N), h > 0.

* (P1) `T_{i-1}(h) - T_i(h) = 2 * 3^(i-1) * (h_i - h)` for 1 <= i <= a.
  Hence for h in the open interval (h_{i+1}, h_i) (0 <= i <= a, with the conventions h_0 = infinity, h_{a+1} = 0) the minimum in psi is attained at exactly one index, namely i.
  At h = h_i (1 <= i <= a) the minimum is attained exactly at i-1 and i. A number h is called a *breakpoint* iff h in {h_1, ..., h_a}.
  Proof: T_{j-1} > T_j iff h < h_j. For h in (h_{i+1}, h_i): h < h_j for j <= i (as h_j >= h_i), so T_0 > T_1 > ... > T_i; and h > h_j for j >= i+1, so T_i < T_{i+1} < ... < T_a.
* (P2) psi is continuous and strictly increasing; on [h_{i+1}, h_i] psi = T_i; `psi(h_i) = a - i + 3/2` (1 <= i <= a): T_i(h_i) = a - i + 3^i/(2*3^(i-1)) = a - i + 3/2.
* (P3) phi = psi - h equals `a - i + (3^i - 1) h` on [h_{i+1}, h_i]; hence phi is continuous, strictly increasing on (0, h_1] (slopes 3^i - 1 >= 2, needs a >= 1), constant `= a` on [h_1, infinity) (i = 0: phi = a), and phi(h_1) = a.
* (P4) For 2 <= k <= a: `phi(h_{k-1}) = psi(h_k) + 1 - h_{k-1}`. Proof: `psi(h_{k-1}) = a-(k-1)+3/2 = psi(h_k) + 1` by P2.
* (P5) h_1 = 1/2, h_k <= h_2 = 1/6 for k >= 2.

**Lean notes.** Define `T`, `psi` as `Finset.inf'` over `Finset.range (a+1)` or work with the piecewise formulas on the intervals directly. Only (P1) with its unique-minimizer corollary,
the formula psi = T_i on the closed interval, strict monotonicity of phi on (0,h_1], and monotonicity of phi on (0,infinity) are used. Real-analysis facts are elementary (min of affine functions).

### LC3. The valuation of (1+w)^N - 1  `[proved here]`

**Statement.** Let N >= 1, a = v_3(N). Let h > 0.
(T) *Term estimate.* For 1 <= j <= N: `v(choose N j) + j*h >= psi(h)`. Equality holds only if j = 3^i for some 0 <= i <= a with T_i(h) = psi(h).
  In particular if h is not a breakpoint and i* is the unique minimizer of LC2(P1), then equality holds iff j = 3^i*.
(W) Let w in K with v(w) = h. Then `v((1+w)^N - 1) >= psi(h)`, with equality if h is not a breakpoint.

**Proof.** (T) Let i' = i'(j). By LC1(a), `v(choose N j) >= a - i'`. Since 3^{v_3(j)} divides j, `j >= 3^{v_3 j} >= 3^{i'}`. So `v(choose) + jh >= a - i' + 3^{i'} h = T_{i'}(h) >= psi(h)`.
Equality forces `j = 3^{i'}`, so `i' = v_3(j) <= a`, i.e. j = 3^i with i <= a, and T_i(h) = psi(h).
(W) `(1+w)^N - 1 = sum_{j=1}^N choose(N,j) w^j`; each term has v >= v(choose) + jh >= psi(h) by (T); so the sum has v >= psi(h) (V3). If h is not a breakpoint the term j = 3^i* has v exactly psi(h)
(LC1(b)) and every other term has v strictly larger; V3 gives equality.
**Lean notes.** `add_pow`/`Commute.add_pow` for the expansion, `Finset.sum`, the unique-minimum rule V3 is the ultrametric `IsUltrametricDist` lemma `norm_add_lt...`; write a small helper `nrm_sum_eq_of_unique_min` (induction on Finset).

## 5. Part B: counting roots in a disc

### LC4. Counting roots of O-polynomials  `[proved here]`

**Statement.** Let h = sum_{j=0}^{M} a_j X^j in K[X], with `v(a_j) >= 0` for all j, and let `J := {j : v(a_j) = 0}` be non-empty. Then the multiset `roots(h)` contains exactly `max J` elements x with `v(x) >= 0`
(i.e. nrm(x) <= 1), counted with multiplicity.

**Proof.** h != 0. Since K is algebraically closed, `h = lc * prod_{x in roots h} (X - x)` with lc != 0 (`Splits.natDegree_eq_card_roots` and `C_leadingCoeff_mul_prod_multiset_X_sub_C`).
Let B be the sub-multiset of roots with v(x) >= 0 and G the rest (v(x) < 0, so x != 0), r := |B|. Put `P := prod_{x in B} (X - x)` (monic of degree r; coefficients are sums of products of elements of O, so P in O[X])
and `Q_1 := prod_{x in G} (1 - X/x)`; then `X - x = (-x)(1 - X/x)` gives `h = c * P * Q_1` with `c = lc * prod_{x in G}(-x)`.
Each factor `1 - X/x` has constant term 1 and all other coefficients of v > 0 (v(1/x) > 0); hence so does Q_1 (coefficient of X^i, i >= 1, is a sum of products each containing at least one factor of the form -1/x_l). So Q_1 in O[X], Q_1 = 1 + (terms with coefficients in m).
Let `W := P * Q_1 in O[X]`. For every j: `W_j - P_j = sum_{i>=1} (Q_1)_i P_{j-i}` has v > 0 (if the sum is empty it is 0). Hence
* for j > r: P_j = 0, so v(W_j) > 0;
* for j = r: P_r = 1, so v(W_r) = 0 (V4: W_r - 1 in m).
Now `a_j = c * W_j`. From j = r: `v(a_r) = v(c) >= 0` (hypothesis on a_r). From any j in J: `0 = v(a_j) = v(c) + v(W_j) >= v(c)`. So v(c) = 0.
Then v(a_r) = 0 so r in J, and for j > r, v(a_j) = v(W_j) > 0 so j not in J. Hence r = max J. QED.
**Lean notes.** `Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C`, `IsAlgClosed.splits`, `Polynomial.Splits.natDegree_eq_card_roots`, `Multiset.filter`, `Multiset.prod_add`/`Multiset.filter_add_not`,
`Polynomial.coeff_mul` (`Finset.antidiagonal`). No Gauss norm is needed (`Polynomial.gaussNorm_mul` exists in Mathlib with hypotheses `AbsoluteValue`, `IsNonarchimedean`, `0 < c`,
and `NormedField.toAbsoluteValue` gives the absolute value; it is an alternative for proving v(c) = 0 but not needed). There is no Newton-polygon file in Mathlib; this lemma is the replacement and is
the only root-counting fact used in the whole proof except in LC5 where an elementary uniqueness argument is used instead.
**Used for:** a polynomial with exactly one coefficient of v = 0, at index j0, all others v > 0: then exactly j0 roots lie in {v >= 0}.

## 6. Part C: reduction of the equation

### LC5. The unit case v(t) = 0  `[proved here]`

Setting: n > r > 0 coprime, t in Q_3^x with v(t) = 0, `f(X) := X^n - t (X-1)^r` in O[X] (monic since r < n), Z := {z in K : f(z) = 0}. sigma as in Theorem LC (only (i) is used). Note sigma(Z) = Z since sigma fixes t.

**LC5.1 (valuations).** For z in Z: v(z) = v(z-1) = 0. Proof: z != 0, 1 (z = 0 gives 0 = t(-1)^r; z = 1 gives 1 = 0). If v(z) > 0 then v(z-1) = 0 (V4/V2) and v(z^n) > 0 = v(t(z-1)^r). If v(z) < 0 then v(z-1) = v(z) so
n v(z) = r v(z), (n-r) v(z) = 0, v(z) = 0, contradiction. If v(z) = 0 and v(z-1) > 0 then v(z^n) = 0 < v(t (z-1)^r). (v(z-1) < 0 is impossible when v(z) = 0.) So v(z) = 0 and v(z-1) = 0.

**LC5.2 (derivative identity).** For z in Z: `(z-1) f'(z) = z^(n-1) ((n-r) z - n)`. Proof: `f'(z) = n z^(n-1) - r t (z-1)^(r-1)`, so `(z-1) f'(z) = n z^(n-1)(z-1) - r t (z-1)^r = n z^(n-1)(z-1) - r z^n` (using t(z-1)^r = z^n) `= z^(n-1)(n(z-1) - r z)`.

**LC5.3 (second Taylor coefficient).** Let z in Z with v(f'(z)) > 0. Then 3 divides none of n, r, n-r, and `v(f''(z)/2) = 0` (equivalently v(f''(z)) = 0, as v(2) = 0).
Proof. By LC5.2 and LC5.1, eta := (n-r) z - n has v(eta) > 0. If 3 | (n-r) then n = (n-r)z - eta lies in m, so 3 | n, and then 3 | r, contradicting gcd = 1. So (n-r) is a unit; n = (n-r) z - eta is a unit (z is); and `(n-r)(z-1) = r + eta`, a unit times unit, so r is a unit.
Next, `f''(z) = n(n-1) z^(n-2) - r(r-1) t (z-1)^(r-2)`; multiplying by (z-1)^2 and using t(z-1)^r = z^n:
`(z-1)^2 f''(z) = z^(n-2) * B` with `B := n(n-1)(z-1)^2 - r(r-1) z^2`. Then `(n-r)^2 B = n(n-1)(r+eta)^2 - r(r-1)(n+eta)^2 = n(n-1) r^2 - r(r-1) n^2 + (element of m) = n r (n-r) + (element of m)`
(since `(n-1) r - (r-1) n = n - r`). As (n-r) is a unit, `B = nr/(n-r) + m`, a unit. So `v((z-1)^2 f''(z)) = 0`, hence v(f''(z)) = 0.

**LC5.4 (at most two roots per class).** There are no three pairwise distinct z1, z2, z3 in Z with `v(z_i - z_j) > 0` for all i != j.
Proof. Let g(X) := f(z1 + X) = sum_{j>=0} g_j X^j (`Polynomial.taylor`), with `g_0 = f(z1) = 0`, `g_1 = f'(z1)`, `g_2 = f''(z1)/2` (`taylor_coeff`, `hasseDeriv`); each g_j is a Z-linear combination of products of z1-powers and coefficients of f, hence `v(g_j) >= 0`.
Put `delta_i = z_i - z1` for i = 2, 3: nonzero, in m, distinct, and `g(delta_i) = 0`. Divide by delta_i: with `phi(X) = sum_{j>=1} g_j X^(j-1)`, phi(delta_2) = phi(delta_3) = 0.
Subtract: `0 = sum_{j>=2} g_j (delta_2^(j-1) - delta_3^(j-1)) = (delta_2 - delta_3) * [ g_2 + sum_{j>=3} g_j * sum_{l=0}^{j-2} delta_2^l delta_3^(j-2-l) ]`.
The bracket is g_2 plus an element of m (each term of the double sum contains a positive total power of delta's). Since delta_2 != delta_3, the bracket is 0, so `v(g_2) > 0`. Then `0 = phi(delta_2) = g_1 + g_2 delta_2 + ...` gives `v(g_1) > 0`, i.e. `v(f'(z1)) > 0`, and LC5.3 says `v(g_2) = 0`, contradiction.

**LC5.5 (conclusion): for z in Z, sigma(z) = z.** Proof. By (i) applied to z (a unit): `v(sigma(z) - z) = v(z) + v(sigma(z)/z - 1) > 0`; also `sigma(z)` and `sigma^2(z)` lie in Z, and
`sigma^2 z - sigma z = sigma(sigma z - z)` has v > 0 by V5. Suppose sigma z != z; put z' = sigma z. If sigma z' != z then z, z', sigma z' are pairwise distinct (z' != z by assumption; sigma z' != z by assumption; and sigma z' != z', since otherwise sigma z' = z' = sigma z and injectivity gives z' = z)
and pairwise congruent modulo m (all three lie in Z; the differences are z' - z, sigma z' - z' = sigma(z' - z) and sigma z' - z, each of v > 0), contradicting LC5.4. So sigma z' = z. Put delta := z' - z != 0; then sigma(delta) = z - z' = -delta and `sigma(delta)/delta - 1 = -2`, with v(-2) = v(2) = 0, contradicting (i). Hence sigma z = z.
**Lean notes.** `Polynomial.taylor`, `Polynomial.taylor_coeff`, `Polynomial.hasseDeriv`, `Polynomial.derivative`; `nrm_two` is already in Local.lean (`nrm (2 : K3) = 1`). The bracket argument is a finite sum with a nonzero factor; avoid Taylor by working with `f(z1 + d) - f(z1)` expanded via `add_pow` if preferred.

### LC6. Normal form in the non-unit cases  `[proved here]`

Setting: n > r > 0 coprime, t in Q_3^x with v(t) != 0, z in Z (root of f). Then z != 0, 1. v(t) is an integer.

**LC6.1 (which rows occur).**
* If v(t) > 0 then v(z) > 0 (row 1).
* If v(t) < 0 then v(z) < 0 (row 3) or (v(z) = 0 and v(z-1) > 0) (row 2).
Proof. (v(t) > 0): if v(z) < 0 then v(z-1) = v(z), (n-r) v(z) = v(t) > 0, impossible; if v(z) = 0 then v(z^n) = 0 but v(t (z-1)^r) >= v(t) > 0 (v(z-1) >= 0). (v(t) < 0): if v(z) > 0, v(z-1) = 0, v(z^n) > 0 > v(t); if v(z) = 0 and v(z-1) = 0 then 0 = v(t) contradiction; if v(z) = 0 then v(z-1) >= 0, so the remaining possibilities are v(z) < 0 or (v(z) = 0, v(z-1) > 0).

**LC6.2 (the three rows).** Define (N, c, u, y):

| row | when | y | N | c | u | check |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | v(z) > 0 | z | n | (-1)^r t | r | z^n = t (z-1)^r = t (-1)^r (1-z)^r |
| 2 | v(z) = 0, v(z-1) > 0 | 1 - z | r | (-1)^r / t | n | (1-y)^n = t (-y)^r, so y^r = (-1)^r t^(-1) (1-y)^n |
| 3 | v(z) < 0 | 1/z | n - r | 1/t | -r | divide z^n = t (z-1)^r by z^n, (z-1)/z = 1 - y, giving 1 = t y^(n-r) (1-y)^r |

In each row: N >= 1, `gcd(N, |u|) = 1` (rows: gcd(n,r) = 1; gcd(r,n) = 1; gcd(n-r, r) = gcd(n, r) = 1), c in Q_3^x, `y^N = c (1-y)^u` (u may be negative: zpow, y != 1), and v(y) > 0. (Row 2: v(y) = v(z-1) > 0; row 3: v(y) = -v(z) > 0.)
The map z -> y is one of z, 1-z, 1/z; sigma commutes with it, so `sigma^3 y = y` implies `sigma^3 z = z`.

**LC6.3 (consequences).** For y in K with `y^N = c (1-y)^u`, v(y) > 0: v(1-y) = 0, `v(c) = N v(y) > 0`, so `s := v(y) = v(c)/N > 0` is determined by (N, c) alone (the same for all such y).
In particular every such y satisfies `v(y) = s`. Also y != 1 (indeed y = 1 would give 1 = c * 0^u, false for the zpow, or v(1-y) = 0).

## 7. Part D: roots near the binomial centres

From here on fix a row: N >= 1, u in Z with gcd(N, |u|) = 1, c in Q_3^x with v(c) > 0, s = v(c)/N > 0, a = v_3(N). Let
`Y := {y in K : y^N = c (1-y)^u}` (it contains no y with y = 1; it may contain elements of v <= 0, which are irrelevant) and `Y_s := {y in Y : v(y) > 0}` (all have v(y) = s).
Write `u^+ := max(u,0)`, `u^- := max(-u,0)` (naturals, u = u^+ - u^-).

### LC7. Parameters  `[proved here]`

Define the index k in {0, ..., a} as the unique k with `Theta_{k+1} < s <= Theta_k` (conventions of section 1: Theta_0 = infinity, Theta_{a+1} = 0, and Theta_i = a - i + 3/2 for 1 <= i <= a).
(The intervals (Theta_{k+1}, Theta_k] partition (0, infinity) since Theta_i is strictly decreasing in i.) Explicitly: k = a iff s <= 3/2; for 1 <= k < a iff a-k+1/2 < s <= a-k+3/2; k = 0 iff s > a + 1/2 (for a >= 1), and k = 0 if a = 0.
Define `hstar := (s - (a - k)) / 3^k`. Then `h_{k+1} < hstar <= h_k` and `psi(hstar) = T_k(hstar) = s`. (Proof: on [h_{k+1}, h_k], psi = T_k is increasing with T_k(h_{k+1}) = Theta_{k+1} < s <= Theta_k = T_k(h_k); for k = a use T_a(0) = 0; for k = 0 use h_0 = infinity.)
Define `rho := (h_{k+1} + hstar)/2` (a positive rational; rho = hstar/2 if k = a). Choose D in K with `v(D) = rho` (V6; rho = m/q).
Facts:
* (R1) h_{k+1} < rho < hstar <= h_k, so rho lies in the open interval (h_{k+1}, h_k): it is not a breakpoint, and the unique minimizer of psi at rho is k (LC2 P1). Hence `psi(rho) = a - k + 3^k rho`.
* (R2) psi(rho) < psi(hstar) = s (psi strictly increasing).
* (R3) if k >= 1: `s <= Theta_k = psi(h_k) = a - k + 3/2`.
* (R4) if k >= 2 then a >= 2, 3 divides N, so 3 does not divide u (gcd), i.e. `v(u) = 0`; and s <= a - k + 3/2 <= a - 1/2 < a.
* (R5) rho > 0, so v(D) > 0, D in m.

### LC8. Disc lemma  `[proved here]`

Let H(beta) := {y in Y : v(y/beta - 1) >= rho}. For beta with beta^N = c.

**Statement.**
(a) (Covering) For every y in Y_s there is beta in K with `beta^N = c` and `v(y/beta - 1) >= rho`.
(b) (Count) For every beta with beta^N = c: `H(beta)` is finite with at most `3^k` elements.
(c) Every y in H(beta) has v(y) = s (so H(beta) is a subset of Y_s).

**Proof of (c).** v(beta^N) = v(c) so v(beta) = s. If v(y/beta - 1) >= rho > 0 then v(y/beta) = 0 (V4), v(y) = s.

**Proof of (b).** Put `E_pm(X) := (1 - beta - beta*D*X)^(u^pm) in K[X]` (u^+ and u^- are naturals). Let `eps(X) := beta(1 + D X)`: coefficients of v >= s (as v(beta) = s, v(beta D) > s). Then `1 - beta(1+DX) = 1 - eps(X)`, and
`E_pm - 1 = sum_{i=1}^{u^pm} choose(u^pm, i) (-eps)^i` has all coefficients with v >= s (coefficients of a product have v >= the sum of the minimal v's, here >= i s >= s). Define
`H(X) := (1 + D X)^N * E_-(X) - E_+(X)`.
For y = beta(1 + D x) with x in K: `H(x) = (y/beta)^N (1-y)^(u^-) - (1-y)^(u^+) = c^(-1) ( y^N (1-y)^(u^-) - c (1-y)^(u^+) )` since beta^N = c. If y in Y then y != 1 and `y^N = c (1-y)^u`; multiplying by (1-y)^(u^-) gives H(x) = 0.
Hence `y -> x = (y/beta - 1)/D` is an injection of H(beta) into the set of roots x of H with v(x) >= 0 (v(x) = v(y/beta - 1) - rho >= 0).
Expand: `H = [(1+DX)^N - 1] + (1+DX)^N (E_- - 1) - (E_+ - 1)`. Let Err := the last two terms: (1+DX)^N in O[X] (v(D) > 0) so every coefficient of Err has v >= s. Write `(1+DX)^N - 1 = sum_{j=1}^N choose(N,j) D^j X^j`, `v(choose(N,j) D^j) = v(choose) + j rho`.
Let `B := choose(N, 3^k) D^(3^k)` (3^k <= N since k <= a), `v(B) = (a - k) + 3^k rho = psi(rho) < s` by LC1(b), (R1), (R2). By LC3(T) at h = rho (not a breakpoint, minimizer k): for 1 <= j <= N, j != 3^k: `v(choose(N,j) D^j) > psi(rho)`.
Therefore for `H/B`: the coefficient at X^(3^k) is `1 + Err_{3^k}/B` with `v(Err/B) >= s - psi(rho) > 0`, hence has v = 0; every other coefficient (j = 0, 1 <= j <= N with j != 3^k, j > N) has v > 0
(either `Err_j/B` or `choose D^j/B + Err_j/B`). All coefficients have v >= 0. LC4 with J = {3^k}: exactly 3^k roots x of H with v(x) >= 0. So |H(beta)| <= 3^k. (finite because injected into a finite set.)

**Proof of (a).** Let y in Y_s: v(y) = s (LC6.3), v(1-y) = 0. Let `kappa := (1-y)^u`. By C1, `v(kappa - 1) >= v(y) = s`. Choose beta_0 with beta_0^N = c (V6) and put `x := y/beta_0`: `x^N = y^N/c = (1-y)^u = kappa`.
Consider `A(X) := (1 + D X)^N - kappa = [(1+DX)^N - 1] - (kappa - 1)`. Its constant coefficient is `-(kappa - 1)` with v >= s; the coefficient at X^j (1 <= j <= N) is choose(N,j) D^j. Exactly as in (b) (dividing by B, `v(B) = psi(rho) < s`), A/B has a unique coefficient of v = 0, at X^(3^k), and all coefficients v >= 0.
LC4 gives exactly 3^k >= 1 roots in {v >= 0}; take one, X_0, and set `x_1 := 1 + D X_0`: `x_1^N = kappa = x^N` and `v(x_1 - 1) = rho + v(X_0) >= rho`. Then `zeta := x/x_1` satisfies zeta^N = 1; set `beta := beta_0 zeta`. Then `beta^N = c` and `y/beta = x/zeta = x_1`, so `v(y/beta - 1) >= rho`. QED.

**Lean notes.** Polynomial identities in `K[X]` with `Polynomial.eval`, `Polynomial.coeff` of `(1 + C D * X)^N` via `Polynomial.coeff_one_add_X_pow`-type lemmas or `add_pow`; a helper
`coeff_vbound` for `E_pm - 1`. Division by B: use `Polynomial.C B^(-1) * H` (multiplication by a nonzero scalar preserves roots; `Polynomial.roots_C_mul`). This lemma is the heaviest elementary computation. LC4 is applied twice (to H and to A).

### LC9. The set S and its stability  `[proved here]`

Fix a root y in Y_s, choose beta by LC8(a) and put `S := H(beta)`. Then: y in S; S is finite, |S| <= 3^k; all elements have v = s; and for sigma as in Theorem LC (only the facts sigma(c) = c and sigma(beta) = beta are used):
`sigma(S) = S`.
Proof. sigma fixes c (c in Q_3 and sigma is Q_3-linear). `beta^N = c` with c in Q_3^x, so `sigma(beta) = beta` by hypothesis (iii) (this is where radicals of Q_3 are used; (ii) is not needed).
For y' in S: `(sigma y')^N = sigma(c)(1 - sigma y')^u = c(1 - sigma y')^u`, and `v(sigma y'/beta - 1) = v(sigma(y'/beta - 1)) = v(y'/beta - 1) >= rho` (V5). So sigma(S) in S; sigma is injective and S is finite, so sigma restricts to a bijection of S.
**Lean notes.** Use `Set.Finite`/`Finset` with a hand-built `Finset S` from LC8(b) (`Set.Finite.toFinset`); `Function.Injective.bijective_of_finite` or `Finset.surj_on_of_inj_on_of_card_le`.

### LC10. Few roots: k <= 1  `[proved here]`

**Statement.** If k <= 1 (so |S| <= 3), then `sigma^3(y') = y'` for all y' in S.
Proof. sigma permutes S, |S| <= 3. Suppose some y1 in S with `sigma^3 y1 != y1`. The orbit of y1 under sigma has size m in {1, 2, 3} (|S| <= 3), and sigma^3 y1 = y1 when m in {1,3}, so m = 2: y2 := sigma y1 != y1 and sigma y2 = y1.
Put `delta := y2 - y1 != 0`; `sigma(delta) = sigma y2 - sigma y1 = y1 - y2 = -delta`, so `sigma(delta)/delta - 1 = -2` has v = 0, contradicting (i). QED.
(Note the source asserts this 'by the disc size' which is wrong for sigma not of 3-power order, see G2.)

### LC11. Equidistant case  `[proved here]`

**Statement.** Suppose all pairs y1 != y2 in S have the same value `v(y1 - y2) = Lambda`. Then `sigma^3 y' = y'` for all y' in S.
Proof. Let y in S, delta := sigma y - y. If delta = 0 done. Otherwise, sigma y and y are two distinct elements of S, so `v(delta) = Lambda`. By (i) applied to delta and (i) for sigma^2 (isWild_mul): `sigma(delta) = delta(1 + e_1)`, `sigma^2(delta) = delta(1 + e_2)`, with v(e_1), v(e_2) > 0.
Telescoping: `sigma^3 y - y = delta + sigma(delta) + sigma^2(delta) = delta(3 + e_1 + e_2)` (sigma(delta) = sigma^2 y - sigma y, sigma^2 delta = sigma^3 y - sigma^2 y), so `v(sigma^3 y - y) > v(delta) = Lambda` (v(3) = 1 > 0). If sigma^3 y != y then y, sigma^3 y are distinct elements of S and `v(sigma^3 y - y) = Lambda`, contradiction. QED.

### LC12. Distances in a disc when k >= 2  `[proved here]`

Assume k >= 2 (so a >= 2, 3 | N, v(u) = 0 by R4). Let y != y' in S. Put `w := y'/y - 1` and `h := v(w) = v(y' - y) - s`.

* (D1) h >= rho > h_{k+1}. [y/beta and y'/beta are both within rho of 1: `y'/y - 1 = (y'/beta - y/beta)/(y/beta)`, V4.]
* (D2) `v((y'/y)^N - 1) = s + h`. [y'^N = c(1-y')^u, y^N = c(1-y)^u so `(y'/y)^N = ((1-y')/(1-y))^u = (1 - eps)^u` with `eps := (y' - y)/(1-y)`, v(eps) = s + h > 0 (v(1-y) = 0); apply LC0 (C1), v(u) = 0.]
* (D3) `phi(h) <= s`, with equality if h is not a breakpoint. [LC3(W) with w: `psi(h) <= v((1+w)^N - 1) = s + h`, with equality off breakpoints.]
* (D4) `h < h_{k-1}`. [If h >= h_{k-1}, then phi(h) >= phi(h_{k-1}) (phi nondecreasing, P3) `= psi(h_k) + 1 - h_{k-1} >= s + 1 - h_{k-1} > s` (P4, R3, h_{k-1} <= h_1 = 1/2 < 1), contradicting D3.]
* (D5) Hence h in (h_{k+1}, h_{k-1}); the only breakpoint in this interval is h_k =: d. Either h = d, or h is not a breakpoint and `phi(h) = s`. Since phi is strictly increasing on (0, h_1] (P3) and h < h_{k-1} <= h_1,
  there is at most one non-breakpoint value b with phi(b) = s that can occur. So **the set Delta of values `v(y'-y) - s` (y != y' in S) is contained in {d, b}**, where b denotes (if it exists) the unique value in (0,h_1) with phi(b) = s and b != d. No claim is made that b exists.
* (D6) If two different values occur in Delta then Delta = {d, b} with `d < b` and `b - d <= d/(3^(k-1) - 1) <= d/2`; in particular `b < 2d`, `b < h_{k-1}`, and all distances are `>= d`.
  Proof. The two values are d and b (D5). From D3 at d: `phi(d) <= s = phi(b)`, so d <= b by strict monotonicity, so d < b. Both lie in [h_k, h_{k-1}] (b < h_{k-1} by D4), where psi = T_{k-1}, i.e. `phi(h) = a-k+1+(3^(k-1)-1) h` (P3 with i = k-1).
  Hence `(3^(k-1) - 1)(b - d) = phi(b) - phi(d) = s - psi(d) + d <= d` because `s <= psi(h_k) = psi(d)` (R3). As k >= 2, 3^(k-1) - 1 >= 2.
* (D7) numerics for later: since k >= 2, `d = h_k <= 1/6`, so `2d <= 1/3 < 1`.

### LC13. Two distances: the cancellation argument  `[proved here]`

**Statement.** Assume k >= 2 and that two different values occur in Delta (so Delta = {d,b}, d < b <= 3d/2, by LC12). Then `sigma^3 y = y` for every y in S.

Notation. Fix y in S, `y_j := sigma^j y` in S (LC9), `q := y_1/y`, `q_2 := y_2/y`, `e := sigma(q)/q`. Note `sigma(q) = y_2/y_1`, so `e = (y_2/y_1)(y/y_1) = q_2/q^2` (so `q_2 = e q^2`). All of y, y_1, y_2, y_3 are in S, hence nonzero with v = s.
If y_1 = y then trivially sigma^3 y = y. Assume q != 1. Then `v(q-1) in {d, b}`, so `v(q-1) >= d`; and `v(q_2 - 1) >= d` (it is infinity if y_2 = y). Define `lambda := u y/(1-y)`: v(lambda) = s (v(u) = 0, v(y) = s, v(1-y) = 0).

* Step 1. `v(e - 1) > v(q - 1) >= d`. [e - 1 = (sigma(q) - q)/q = (sigma(q-1) - (q-1))/q, and `v(sigma(q-1) - (q-1)) = v(q-1) + v(sigma(q-1)/(q-1) - 1) > v(q-1)` by (i) applied to q - 1 != 0; v(q) = 0.]
* Step 2 (linearize). For x = q, q_2: `x^N = ((1 - y x)/(1 - y))^u = (1 - eps_x)^u` with `eps_x := y(x - 1)/(1-y)` (same derivation as D2 using y_1, y_2 in Y), v(eps_x) = s + v(x-1) >= s + d. By LC0:
  `x^N = 1 - lambda (x - 1) + E_x` with `v(E_x) >= 2(s + d)`. [(1-eps)^u = 1 - u eps + eps^2 g, and u eps_x = lambda (x-1).]
* Step 3 (the N-th power of e). `e^N = q_2^N / q^(2N)`. Write `q^N = 1 - nu` with `nu := lambda(q-1) - E_q`, `v(nu) >= s + d`. Then `(1-nu)^(-1) = 1 + nu + nu^2/(1-nu)`, so `q^(-N) = 1 + lambda(q-1) + E'` with `v(E') >= 2(s+d)`, and
  `q^(-2N) = 1 + 2 lambda (q-1) + E''`, `v(E'') >= 2(s+d)` (products of two terms of v >= s + d have v >= 2(s+d)). Multiplying by `q_2^N = 1 - lambda(q_2-1) + E_{q_2}`:
  `e^N = 1 - lambda(q_2 - 1) + 2 lambda(q - 1) + E'''`, `v(E''') >= 2(s+d)`.
* Step 4. Identity: `(q_2 - 1) - 2(q - 1) = e q^2 - 2q + 1 = q^2 (e - 1) + (q - 1)^2`. Hence
  `(★)  e^N - 1 = -lambda q^2 (e-1) - lambda (q-1)^2 + E'''`, where `v(lambda (q-1)^2) >= s + 2d` and `v(E''') >= 2s + 2d`; both are `> s + b` because `2d > b` (LC12 D6) and `s > 0`. So `e^N - 1 = -lambda q^2 (e-1) + E4` with `v(E4) > s + b`.
* Step 5 (key). **Claim: `v(e - 1) >= b`.** Suppose e != 1 and `h := v(e-1) < b`. By Step 1, `d < h < b < h_{k-1}`, so h lies in (h_k, h_{k-1}), contains no breakpoint, and by LC3(W): `v(e^N - 1) = psi(h)`.
  By (★): `v(lambda q^2 (e-1)) = s + h < s + b < v(E4)`, so `v(e^N - 1) = s + h` (V2). Thus psi(h) = s + h, i.e. phi(h) = s = phi(b); but h < b and phi is strictly increasing on (0, h_1], contradiction.
* Step 6 (conclusion). `sigma(q) = q e`, `sigma^2(q) = sigma(q) sigma(e) = q e sigma(e)`, and
  `y_3/y = (y_1/y)(y_2/y_1)(y_3/y_2) = q sigma(q) sigma^2(q) = q^3 e^2 sigma(e) = q^3 e^3 theta`, with `theta := sigma(e)/e` (e != 0 since e = q_2/q^2, q_2 != 0).
  * `v(theta - 1) > b`: theta - 1 = (sigma(e) - e)/e = (sigma(e - 1) - (e - 1))/e; if e = 1 it is 0; else `v(sigma(e-1) - (e-1)) = v(e-1) + v(sigma(e-1)/(e-1) - 1) > v(e-1) >= b` by (i) and Step 5; v(e) = 0.
  * `v(q^3 - 1) > b`: `q^3 - 1 = (q-1)^3 + 3(q-1)^2 + 3(q-1)`, so `v >= min(3 v(q-1), 1 + v(q-1)) >= min(3d, 1+d) > b` since `b < 2d < 3d` and `b < 2d <= 1/3 < 1 + d`.
  * `v(e^3 - 1) > b`: same identity with `v(e-1) >= b > 0`: `v >= min(3b, 1+b) > b`.
  By V4 (product of elements congruent to 1 modulo valuation > b, in the form `v(xx'-1) >= min(v(x-1), v(x'-1))`), `v(y_3/y - 1) > b`. If `y_3 != y`, both in S, then `v(y_3/y - 1) = v(y_3 - y) - s in Delta`, so `<= b`: contradiction. Hence `y_3 = y`. QED.

**Remark on the proof** The multiplicative identity of Step 6 is exact; the only approximation is in Steps 2-4, with explicit error valuations. R is never claimed to be multiplicative.

### LC14. The non-unit row theorem  `[proved here]`

**Statement.** Let N >= 1, u in Z, gcd(N,|u|) = 1, c in Q_3^x, y in K with `y^N = c (1-y)^u` and v(y) > 0 (so v(c) > 0). Then for sigma as in Theorem LC, `sigma^3(y) = y`.
Proof. Parameters s, k, rho, D from LC7. By LC8(a), choose beta with beta^N = c and y in S := H(beta) (LC9). If k <= 1: LC10. If k >= 2: if Delta has at most one value (including the case |S| = 1, vacuous), LC11 (take Lambda = that value); if Delta has two values, LC13. QED.

## 8. Assembly

Let sigma, n, r, t, z as in Theorem LC. n > r > 0, coprime, t != 0, `z^n = t (z-1)^r`.

1. z != 0 and z != 1 (LC5.1 first line).
2. v(t) is an integer (t in Q_3^x, `Padic.norm_eq_zpow_neg_valuation`). Three cases:
   * v(t) = 0. LC5.5: `sigma z = z`, hence `sigma^3 z = z`.
   * v(t) > 0. LC6.1: v(z) > 0. Row 1: y = z, (N, c, u) = (n, (-1)^r t, r). c in Q_3^x. gcd(n, r) = 1. LC14: `sigma^3 z = z`.
   * v(t) < 0. LC6.1: either v(z) < 0, row 3: y = 1/z, (N, c, u) = (n - r, 1/t, -r); or v(z) = 0 and v(z-1) > 0, row 2: y = 1 - z, (N, c, u) = (r, (-1)^r/t, n). In both, `y^N = c(1-y)^u`, v(y) > 0, gcd(N,|u|) = 1 (n - r >= 1 as r < n), c in Q_3^x. LC14 gives `sigma^3 y = y`; since sigma commutes with `z -> y` and the inverse maps, `sigma^3 z = z`.
3. The coprimality hypothesis is used: (a) in the unit case (LC5.3: 3 | n-r and 3 | n would force 3 | r), (b) in the rows for `v(u) = 0` when k >= 2 (LC12 D2, LC13 Step 2), (c) nowhere else.
4. Sigma was used through: (i) in LC5.5, LC10, LC11, LC13; (iii) in LC9; V5 (`nrm_sigma`, automatic); sigma Q_3-linear (sigma c = c, sigma t = t). (ii) is not used.

## 9. Parameter table (every choice explicit)

| symbol | definition | where |
| --- | --- | --- |
| N, c, u, y | row data, section 6 LC6.2 | table |
| a | padicValNat 3 N | section 1 |
| s | v(c)/N = v(y) > 0 | LC6.3 |
| h_i, T_i, psi, phi, Theta_i | section 1 | |
| k | the index with Theta_{k+1} < s <= Theta_k | LC7 |
| hstar | (s - (a-k))/3^k, in (h_{k+1}, h_k], psi(hstar) = s | LC7 |
| rho | (h_{k+1} + hstar)/2 (rho = hstar/2 if k = a) | LC7 |
| D | any element with v(D) = rho (D^q = 3^m) | LC7, V6 |
| beta | N-th root of c with v(y/beta - 1) >= rho | LC8(a) |
| S | {y' : y'^N = c(1-y')^u, v(y'/beta-1) >= rho}, |S| <= 3^k | LC8, LC9 |
| d | h_k (only for k >= 2) | LC12 |
| b | the unique non-breakpoint with phi(b) = s, if it occurs; d < b <= d(1 + 1/(3^(k-1)-1)) | LC12 |
| precision of the cancellation step | all errors in LC13 Steps 2-4 have v > s + b | LC13 |
| lambda, q, q_2, e, theta | LC13 | |

**Edge cases** (all covered):
* a = 0 (3 does not divide N): then k = 0, |S| <= 1 (LC8(b) with 3^0 = 1); LC10 is trivial. psi(h) = h, h_1 is not defined and is never used.
* k = 0 (a >= 1, s > a + 1/2): |S| = 1 as above. k = 1: |S| <= 3, LC10 (no 3-power order assumption needed).
* k = a: h_{a+1} := 0, rho = hstar/2 = (s)/(2*3^a) when a = k. (Check: T_a(h) = 3^a h, hstar = s/3^a.)
* k >= 2 requires a >= 2, 3 | N, 3 does not divide u (gcd). If N = 3^a (N' = 1) all is the same.
* Negative u: LC0 handles all of Z; in LC8(b) the polynomial identity uses `u^+`, `u^-`.
* Multiple roots of the row equation: counted with multiplicity only inside LC4; all subsequent arguments are about the *set* S of distinct roots, so they never need simplicity. In the unit case multiplicity is handled explicitly (LC5.4 produces a contradiction from three distinct roots only).
* v(t) = 0 forces z unit (LC5.1); z = 0 or z = 1 impossible.
* Row 2 with N = r = 1, or row 3 with N = n - r = 1: a = 0, trivial by the first bullet.
* Roots y of Y with v(y) <= 0 never enter: LC6.1 shows the original root z lands in one row with v(y) > 0.

## 10. Gaps and corrections (every place where the source sketch was wrong, incomplete or needed repair)

**G1. Counting roots in a disc (source section 3).** The source says: 'After scaling to minimum valuation zero, the reduction has degree p^k. This counts integral roots with multiplicity, as seen by factoring into linear factors and scaling each to minimum valuation zero. A nonintegral root contributes a constant on reduction.'
That is a correct idea but it is a sketch: it needs that the coefficient of v = 0 is at index max J (the reduction has degree exactly p^k and the other coefficients are non-units), and the role of the leading coefficient. REPAIR: LC4, a self-contained proof with the factorization h = c P Q_1 and explicit coefficient estimates.
Also, the statement requires *all* coefficients (including those of degree above N, and the constant term) to be controlled; the source's phrase 'replacing the constant 1 by (1-y)^u changes coefficients only in valuations at least s' is stated only for u > 0; for u < 0 the source says 'clear the denominator first', giving `(1+DX)^N (1-y)^(-u) - 1`: we do exactly this uniformly with `u^+, u^-` (LC8(b)) and check that the error polynomial has every coefficient of v >= s (needs the factor (1+DX)^N in O[X], i.e. D in m).

**G2. The cases k = 0, 1 (source section 3: 'the order divides p directly by the disc size').** WRONG as stated for sigma that is not of 3-power order: a transposition of a 2- or 3-element set has order 2. The task statement stresses that sigma is not assumed to lie in wild inertia or to have 3-power order; only IsWild is available. REPAIR: LC10 (a transposition forces `sigma(delta)/delta = -1`, and `v(-1 - 1) = v(-2) = 0`). Same repair in the unit case LC5.5.

**G3. The 'residue labels translate' argument (source section 3).** The source invokes that 'the residue of sigma(delta)/delta is one since this is a finite character of a pro-p group'. For sigma in Rsub this is exactly the hypothesis IsWild, so no ramification theory is needed. REPAIR: LC11 uses IsWild directly, with the one-line telescoping `sigma^3 y - y = delta(3 + e_1 + e_2)` instead of labels.

**G4. Covering of the small roots by the discs (source section 3).** The source proves coverage by (i) disjointness of discs, (ii) counting N/p^k discs times p^k roots, (iii) a total of N integral roots in the y = beta X coordinate. That works but needs the number of discs (cosets of a subgroup of mu_N) and a count of all roots with v(y) = s. REPAIR: LC8(a) produces, for the given y, a centre beta directly, by finding an N-th root x_1 of `kappa = (1-y)^u` close to 1 via LC4 (one application of the same counting lemma). No disjointness and no total count are needed. (The source's total count is correct and could be used instead.)

**G5. Choice of radius (source section 3: 'take rho just below the unique solution of psi(h) = s ... off the breakpoints, with none strictly between').** Underspecified. REPAIR: LC7 gives k and an explicit rho = (h_{k+1} + hstar)/2 with hstar = (s - a + k)/3^k, and records exactly the properties used (R1-R4). Note the source's inequality `rho > h_{k+1}` is R1, and `s <= psi(h_k) = a - k + 1 + 1/(p-1)` is R3 (for p = 3: a - k + 3/2).

**G6. Section 4, v((y'/y)^N - 1) = s + h 'since p does not divide u'.** True only when 3 | N (i.e. k >= 2 forces a >= 2). The source does not say that p dividing N is what makes p not dividing u (via gcd(N,u) = 1). When 3 does not divide N, u can be divisible by 3 and the formula is false. We only use it for k >= 2 (R4). `[from source, checked]`.

**G7. Section 4, 'Only the breakpoint d = h_k and at most one ordinary solution b are possible. If both occur b exceeds d by monotonicity.'** The sketch is right but needs: (a) `phi(h) <= s` with equality only off breakpoints (not equality at h = d), (b) the ordinary solution is not asserted to exist, and if only b occurs, b may be smaller than d (e.g. N = 9, s = 1/9: all distances b = s/8 < d = 1/6; see section 11) — then S is equidistant and LC11 applies; (c) the bound `b - d <= d/(p^(k-1) - 1)` uses `s <= psi(h_k)` and linearity of phi on [h_k, h_{k-1}] which needs `b < h_{k-1}` (D4). All done in LC12. In particular the source's section 5 assumption 'for v(x-1) >= d' (all distances at least d) is justified only in the two-distance case, which is exactly where LC13 is used. `[proved here]`.

**G8. Section 5 'R multiplicative to that precision' and 'e^N == R(e)'.** The route through multiplicativity of R is true but wordy; the sketch also writes 'modulo errors of valuation strictly greater than s+b' without exhibiting them. REPAIR: LC13 Steps 2-4 compute e^N - 1 directly from the equations for q and q_2 with explicit error terms (2(s+d), s+2d, all > s + b because 2d > b), and avoids R(e) altogether.

**G9. Section 5 'Wild inertia gives v(e-1) > d by applying the residue character observation to q-1'.** Correct; for sigma in Rsub it is IsWild applied to q-1 (Step 1). The case v(e-1) = b exactly is not a contradiction and is allowed (Step 5 concludes `v(e-1) >= b`, not `> b`); the following step then needs `v(sigma(e) - e) > b`, which holds because IsWild gives a strict gain (Step 6).

**G10. Section 5 'sigma^j(q) = q e^j' and the formula `q^p e^{p(p-1)/2}`.** For p = 3 the exact identity is `sigma^3(y)/y = q^3 e^2 sigma(e) = q^3 e^3 (sigma(e)/e)` (Step 6); the sketch's `sigma^j(q) == q e^j (mod > b)` is a consequence but the induction was not written. For p = 3 we avoid induction. For p > 3 one would need `sigma^j(q) = q e^j * prod_{i<j}(sigma^i(e)/e)` and the same estimate for each factor (v > b); I believe this works but have not checked it `[from source, NOT checked]` for p > 3.

**G11. Source section 2, the unit case.** The source claims 'each residue class contains at most two distinct roots, so wild inertia acts trivially'. (a) The count of roots in a residue class is claimed from the multiplicity of the reduction; I replace it by the elementary Taylor argument (LC5.4) and explicit unit check of `f''(z)/2` (LC5.3; the source says only 'the logarithmic derivative has a simple zero there and p is odd'). (b) 'Acts trivially' needs the swap exclusion (class of size 2: sigma could swap), done by `v(-2) = 0` in LC5.5. (c) The source says 'a multiple root must be a zero of (n-r)z - n'. True (LC5.2), but also needs `3 does not divide n-r` for the double-root class to exist at all; LC5.3 shows that if v(f'(z)) > 0 then n, r, n-r are all prime to 3 (this uses gcd(n,r) = 1 and units).

**G12. Odd p versus p = 3.** The structure (rows, psi, discs, distance analysis, LC11, unit case) is written for p = 3. For general odd p: constants change (h_i = 1/(p^(i-1)(p-1)), psi(h_i) = a - i + p/(p-1), h_1 = 1/(p-1) <= 1/2, v(-2) = 0 uses p odd); the proof of LC10 fails for p > 3 as written (a permutation of p points need not have order dividing p without a transposition; e.g. a 3-cycle times fixed points). The k = 1 case would need its own distance analysis. So the argument is proved for p = 3 only here; the generalization to odd p is `[from source, NOT checked]`.

**G13. Hypothesis (ii) (fixing roots of unity) is unused.** The Lean statement carries `hσ : σ ∈ Rsub`, which includes it; harmless.

**G14. Section 1/6 matters not belonging to the local claim.** Statements about 'the two equations have the same splitting field', the group-theoretic reformulation ('normal subgroup of exponent dividing p with cyclic quotient'), and the reduction from trinomials to the coprime case (including `gcd(n,m) = g > 1`) are not part of the Lean `local_claim`; the trinomial reduction is already formalized in `R_cube_acts_by_root_of_unity` (LocalClaim.lean). They are not examined here.

**G15. The source's 'Choose rho taking rho rational' and D 'of valuation rho'.** Needs `v(K^x)` to contain rho: fine (V6: rho = m/q, D^q = 3^m).

**No counterexample found.** I could not find a case where the stated claim fails, and no step is left unproved. This is not an audit: all of the above is one agent's written proof, and the numerical checks of section 11 test arithmetic only.

## 11. Numerical sanity checks  `[numerical]` (backend: Wolfram Language, exact integer resultants; evidence only)

Method. For `f(Y) = Y^N - c (1-Y)^u` (u > 0) or `Y^N (1-Y)^(-u) - c` (u < 0), c = w * 3^m with w in {1, 2}, compute `Res_Y(f(Y), f(Y+Z))`; its roots are all differences y_i - y_j (and Z = 0 with multiplicity deg f). The 3-adic Newton polygon of the coefficient list (lower convex hull of (index, v_3(coeff))) gives the multiset of `v(y_i - y_j)`.
Then `h = v(y_i - y_j) - s` with s = m/N; compare with the prediction `h in {d = h_k, b}` of LC12 (the entries with h = -s for u < 0 come from the extra roots of the cleared polynomial with v(y) = 0, irrelevant).

| N | u | m (s = m/N) | predicted k | observed (h : number of ordered pairs) | prediction |
| --- | --- | --- | --- | --- | --- |
| 9 | 1,2,4 | 1 (1/9) | 2 | 1/72 : 72 | one distance b = s/8 (phi(h) = 8h = s), 9 roots, one disc |
| 9 | 1,2,4 | 5 | 2 | 5/72 : 72 | b = s/8 |
| 9 | 1,2,4 | 12 (4/3) | 2 | 1/6 : 72 | b = d = 1/6 |
| 9 | 1,2,4,-1,-2 | 13 (13/9) | 2 | 2/9 : 18, 1/6 : 54 | d = 1/6, b = (s-1)/2 = 2/9 (b - d = 1/18 <= d/2 = 1/12) |
| 9 | 1,2,-1,-2 | 14 | 1 | 5/18 : 18, 1/6 : 54 | three discs of 3 roots: inside b = (s-1)/2 = 5/18, between discs 1/6 = h_2 |
| 9 | 1,2,-1,-2 | 20 | 1 | 1/2 : 18, 1/6 : 54 | inside 1/2 = h_1 |
| 27 | 1 | 5 | 3 | 5/702 : 702 | single distance s/26 |
| 27 | 1 | 30 | 3 | 5/117 : 702 | s/26 |
| 27 | 1 | 40 (40/27) | 3 | 13/216 : 216, 1/18 : 486 | d = h_3 = 1/18, b = (s-1)/8 = 13/216 (b/d = 1.083) |
| 27 | 1 | 41 | 2 | 7/108 : 216, 1/18 : 486 | three discs of 9 roots, one distance b = (s-1)/8 inside, 1/18 between discs |
| 27 | 1 | 64 (64/27) | 2 | 5/27 : 54, 1/6 : 162, 1/18 : 486 | d = h_2 = 1/6, b = (s-2)/2 = 5/27 (b - d = 1/54) |
| 27 | 1 | 67 (67/27) | 2 | 13/54 : 54, 1/6 : 162, 1/18 : 486 | b = 13/54, b/d = 1.444 <= 3/2 |

Every row agreed with the predictions of k, of the disc sizes 3^k (ordered pairs inside discs = N(3^k - 1)), of the distance set contained in {h_k, b}, and of the bound `d < b <= 3d/2`.
Unit case (mod 3 factorization, Wolfram `FactorList[..., Modulus -> 3]`): for (n,r,t mod 3) in (5,1,2), (7,2,2): a double root at z = -1 = n/(n-r) mod 3, all other factors simple; for (7,2,1), (10,1,1), (10,1,2), (8,5,1), (8,5,2), (13,4,1), (13,4,2): multiplicities <= 2, as LC5 predicts.
NOT tested: the sigma-dependent steps (LC10, LC11, LC13) - testing them needs explicit Galois action on roots in an extension of degree up to N!-ish; not attempted. The identity `(q_2 - 1) - 2(q - 1) = q^2(e - 1) + (q-1)^2` was checked by hand (`e q^2 = q_2`).

## 12. Mathlib inventory

Present (confirmed with `lean_local_search`, 2026-12-25) unless marked.

| need | name | status |
| --- | --- | --- |
| absolute value K3, ultrametric | `nrm`, `nrm_eq_norm`, `IsUltrametricDist.norm_add_le_max` | in project (`Local.lean`) |
| nrm invariant under automorphisms | `spectralNorm_eq_of_equiv`, project lemma `nrm_sigma` | present |
| v(2) = 0, v(3) = 1, v(n) = padic | `nrm_two`, `nrm_natCast`, `nrm_three_lt_one`, `Padic.norm_natCast_eq_one_iff` | in project / present |
| 1 + m closed under product/inverse | `norm_mul_sub_one_lt_one`, `norm_inv_sub_one_lt_one`, `norm_eq_one_of_norm_sub_one_lt_one` | in project |
| sigma^2 wild | `isWild_mul`, `isWild_one`, `isWild_inv` | in project |
| N-th roots in K3 | `IsAlgClosed.exists_pow_nat_eq` | present |
| roots multiset, factorization | `Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C`, `Polynomial.Splits.natDegree_eq_card_roots`, `IsAlgClosed.splits`, `Polynomial.Splits` (note: new `Splits f` API, no ring hom argument), `Polynomial.roots` | present |
| Gauss norm (not needed) | `Polynomial.gaussNorm`, `Polynomial.gaussNorm_mul` (needs `AbsoluteValue`, `IsNonarchimedean`, `0 < c`), `NormedField.toAbsoluteValue` | present |
| Newton polygon / root counting in a disc | none | TO BUILD: LC4 (about 150 lines expected) |
| binomial valuations | `padicValNat_choose` (Kummer), `Nat.add_one_mul_choose_eq`, `padicValNat.mul`, `padicValNat_choose'` | present |
| Taylor coefficients | `Polynomial.taylor`, `Polynomial.taylor_coeff`, `Polynomial.taylor_coeff_one`, `Polynomial.hasseDeriv` | present |
| binomial expansion | `add_pow`, `Commute.add_pow`, `Polynomial.coeff_mul`, `Polynomial.coeff_C_mul`, `Finset.sum` | present |
| Int powers near 1 (LC0) | none | TO BUILD (induction, 20 lines) |
| unique-minimum valuation of a finite sum (V3) | none exact; use `IsUltrametricDist` + induction | TO BUILD helper |
| piecewise-linear psi, phi (LC2) | none | TO BUILD (real arithmetic, `Finset.inf'`) |
| p-adic norm of Q_3 elements | `Padic.norm_eq_zpow_neg_valuation` | present |

Which Lean file to start with, suggested order of lemmas (each independently checkable, statements frozen as above): LC0, LC1, LC2, LC3 (valuation toolkit) -> LC4 (counting) -> LC5 (unit case; independent of the rest) -> LC7, LC8, LC9 -> LC10, LC11 (simple) -> LC12 -> LC13 (heaviest arithmetic) -> LC14, assembly. LC5 and LC13 can go to separate agents.

## 13. Do the lemmas prove the claim?

Yes, assuming the written steps are correct: the Assembly (section 8) uses LC5.5 for v(t) = 0, LC14 for the rows, and LC14 uses LC7-LC13. Every lemma has a proof in this file; nothing is left as an unproved claim. The proof is untested by an independent audit and the sigma-dependent steps (LC10, LC11, LC13) are not numerically testable here. The steps most worth an adversarial audit, in order: LC13 (error valuations in Steps 2-4, Step 5 contradiction), LC8 (the coefficient bookkeeping with u^+/u^-, and that D in m makes (1+DX)^N integral), LC7 (explicit k, hstar, rho), LC12 D4, LC5.3 (the unit check of f''(z)/2).
