# Real-root closure research

Last updated 12 December 2026. This is a checkpoint for continuing the work in another Codex chat. The claims below are working arguments, not independently verified results.

## Main problem

[MathOverflow 518307](https://mathoverflow.net/questions/518307) asks whether the smallest real field M containing the real part L of the maximal solvable extension of the rationals and closed under real roots of x^n + ax + b is real closed. Coefficients may depend arbitrarily on earlier roots. The unrestricted question, its variant allowing all degrees up to eight, and the totally real S5 quintic case remain unresolved in this work.

## Start here

Read the full [editable proof](trinomial-ramification.md) in this directory. The [PDF](trinomial-ramification.pdf) has the same proof with page numbers. The absolute directory is

~~~text
C:\Users\jason\Documents\Codex\2026-12-11\co\outputs
~~~

1. Independently audit pages 2–4. The proposed theorem bounds wild inertia derived length over every finite extension of an odd p-adic field by 4 for coprime exponents and 6 in general. Check the three valuation cases, the disc counts with negative exponent, the breakpoint inequalities and the translation action.
2. Audit pages 5–6. The two-generator 3-group construction, local realization and weak approximation would give a negative answer to [MathOverflow 214693](https://mathoverflow.net/questions/214693), the one-round complex question, and rule out every fixed number of rounds from the rationals. Distinguish that result from arbitrary towers over L.
3. Audit pages 7–8. At the first normal closure containing a target S_m splitting field E, a single factor over Q(t) must account for E, where t = b/(-b/a)^n for ab nonzero. For B = 3^j, j at least 4, m = 729B, the proposed construction forces 3^B to divide every ramification index of Q(t) above three. Parameters of bounded degree or uniformly bounded solvable derived length cannot suffice.
4. Continue the main problem after checking the proofs. L already allows arbitrarily complicated solvable parameters. Local complexity by itself does not rule out the unrestricted tower. Explore a global restriction on the single factor or a construction of accessible points on the ordered-root twists. Keep the distinction between necessary conditions and existence explicit.

## Earlier work

- [Current research thread](codex://threads/01a2689b-131d-74e2-9a89-983a5e3b4cbd) contains the wild inertia argument.
- [Previous thread](codex://threads/01a26876-be0a-7121-b2f7-1dbfc8e46161) covers the totally real quintic case, small permutation groups and gonality bounds. Its note is at C:\Users\jason\Documents\Codex\2026-12-11\con\outputs\real-trinomial-towers.pdf.
- [Original thread](codex://threads/01a267f2-1864-7732-856b-a2251f6c87f1) gives the proposed three-real-root quintic proof, the Chebyshev quintic argument and the conditional reduction using pseudo real closedness of L. Read its full research answer if taking the positive direction.

For future handoffs, save an updated checkpoint alongside the latest proof and link it in the final reply so a single thread link is enough to locate it.
