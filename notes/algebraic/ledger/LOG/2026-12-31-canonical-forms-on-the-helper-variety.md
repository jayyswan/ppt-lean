# 2026-12-31 · Claude Code (Opus 5.5) · Front 4 · canonical forms on the helper variety

- Coordinator: attack the object where (BP), (RU) and Theorem C meet. Prior work: Joint Variety §§2–6 and its LP script.
- Lemma P [proof-review]: canonical forms are omega*polynomial, decomposed by Kummer characters, valuation = min. So no 'non-polynomial' forms; the LP fails because it only multiplies special divisors.
- Exact h^0(K) by characters [exact mod p] (scripts/WALL_canonical_forms.py): controls match (X_{n,3}, rational, uniruled n=4 -> 0, wrong-sign control -> 62); the window and RU open-step cases at n=5,6 have h^0 = 10650, 1215, 195.
- Theorem R [proof-review]: alternating monomial forms <-> bipartite planar rigidity circuits with even helper degrees. Circuits exist for 6<=n<=30 [exact, pebble game].
- Canonical map of circuit forms generically finite for 6<=n<=11, r0=1,2,3 [exact mod p]. So the open-step varieties are of general type there, given canonical quotient singularities: Theorem C at k=n-5 and (RU) for 9<=n<=11.
- Load-bearing audit: Joint Variety Lemma 4.1 (canonical singularities over the exceptional locus). Uniform targets: (C1) circuits for all n, (C2) generic finiteness for all n.
- Scripts: WALL_canonical_forms.py, WALL_monomial_forms.py, WALL_circuit_forms.py, WALL_canonical_map_rank(_modp).py (+ .out).

<!-- migrated from LOG/2026-12.md line 1399 -->
