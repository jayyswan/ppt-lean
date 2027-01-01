# 2027-01-01 · Claude Code (Opus 5.5) · Front 4 · count before searching (directions note §1)

- Mechanism: Lang-type expected count for the INDEX certificate (Scalar Norms / Common Shifts), summed over the generator, every 2-group helper of every even degree m >= n-1, delta, R, denominators and bounded-degree bases. Pre-registered: divergent => counting proof; convergent -> 0 => node heuristically empty.
- Outcome: convergent -> 0 [heuristic]. E(K) ~ 2^rho lambda(K)^{1-(n-1)(n-3)/2}, lambda >= D^{1/(n(n-1))}/2 [exact, Lemma A], typical D^{1/(2n-2)}. Helper count Z^{3m/2} (Lemma B, sketch) cannot beat the cost Z^{mn/2}. Only a density-zero set of fields per degree carries a certificate; finitely many typical fields for n >= 9 (Malle–Bhargava).
- Self-check: the model reproduces conic / genus-one (log) / genus >= 2 regimes; degree 5 with helper summation diverges (Elliptic Shifts).
- Calibration (rule 2(a), ~25 min): degree 5 helper x(x-1)(x-2)(x-3): 56 predicted, 41 found over 4 fields; degree 7 helper prod_{j<6}(x-j): about 1.6 predicted, 0 found over 4 fields (boxes up to 4.8M elements) [numerical].
- Lemma C [proof-review]: R_{K/Q}H_g has no rational or genus-one curves or abelian translates; special curves need the delta-quotient, reformulated as (SC).
- Design rule [heuristic]: m square conditions on one generator pass the count only if m <= 2n/(n-3) (at most 2 for n >= 7).
- Wall unchanged. Note notes/algebraic/Wall-Count-Before-Searching.md; script notes/algebraic/scripts/COUNT_calibration.py (+ .out).

<!-- migrated from LOG/2027-01.md line 26 -->
