# Real-root closure research · 12 December 2026

Start with [A five-prime obstruction](five-prime-obstruction.md) and its [standalone arithmetic checker](check_quintic.py). Run the checker with Python 3.9 or newer, without optimization. Nothing has been posted to MathOverflow.

## Problem and present status

[MathOverflow 518307](https://mathoverflow.net/questions/518307) asks whether starting from $L=\mathbb R\cap\mathbb Q^{\rm solv}$ and iterating real roots of $x^n+ax+b$ gives every real algebraic number. The unrestricted question, the variant allowing all real polynomial steps of degree at most eight, and accessibility of every totally real rational $S_5$ quintic remain unresolved in this work. The new example is **not** an unconditional counterexample. Earlier work addressed the three-real-root case and the Chebyshev variant for quintics.

## This continuation

For the totally real $S_5$ target $X^5-215X^4-6880X^3+52890X^2+105780X-52890$, take the step at which its splitting field first appears in successive rational normal closures. Put $t=b/(-b/a)^n$, $K=\mathbb Q(t)$ and $D=[K:\mathbb Q]$. Let $r$ be the degree of the selected normalized real root over $K$, and $N$ the even member of $n-1,n$.

* For $n=10,11$ every ramification index of $K$ over either 2 or 41 is divisible by three. There is no restriction on earlier parameters.
* For $n\le35$ one needs either $3\mid D$ and an $S_3$ section in the normal closure group, $5\mid D$ and a section isomorphic to the order-20 affine group, or containment of the target's local $S_4$ splitting field in a local normal closure at 2. A section means a quotient of a subgroup.
* In the absence of those alternatives one also needs $15\mid n(n-1)$ and either $4\mid N$ or both $6\mid N$ and $12\mid r$. In particular these restrictions and $n\ge36$ apply when the normalized parameter has nilpotent normal closure group, without a degree bound on that field. The first surviving degree is only a necessary possibility.
* Section 9 extends the statements to a fixed congruence class of positive lower density in weighted coefficient boxes.

## Audit priorities and next questions

The proof is a research argument awaiting independent review. Section 6 uses the action of an elementary abelian subgroup with orbits of size at most two mapping onto the Klein four group in $A_5$. Check the descent through block actions and the argument grouping simple factors by equality of orbit partitions. An earlier guess that $4\mid N$ must always hold overlooks the action on six Sylow 5-subgroups, where the Klein group acts on three pairs. Section 7 excludes the affine degree-25 possibility via the quaternion group. Verify the valuation split at $u=2$, the sign character for $u>2$, and the reduction with only degrees four and eight at the tied valuation. The checker verifies finite arithmetic and group computations, not the proof.

Next study $n=36$. At 2 the residue classes can have four roots, so the lemma for orbits of size two no longer applies. At 41 and 43 the selected degree must be zero or one modulo both three and five. The cases $r=30,36$ deserve attention. Alternatively, for degree ten with unrestricted $K$, study simultaneous global restrictions on the five pairs after the local indices at 2 and 41 have been absorbed. Earlier work shows that any prescribed finite list of local matching tests is insufficient over the full starting field. A solution for that field would need another input.

## Threads and files

* [This continuation](codex://threads/01a26b20-ca5b-7730-902d-f120666f5f8e) and [the linked preceding thread](codex://threads/01a26b0d-5ea8-7122-bbaa-d0574ca84d76). The preceding parameter height, prime support and parity arguments are in the sibling directory con/outputs. Its checker concerns a different quintic.
* [Finiteness and local approximation](codex://threads/01a268bf-bd5a-7140-8c14-8a080751cfb3) in cont/outputs includes the separate proposed negative answer to MathOverflow 214693.
* [Small-degree groups and gonality](codex://threads/01a26876-be0a-7121-b2f7-1dbfc8e46161) and [original discussion](codex://threads/01a267f2-1864-7732-856b-a2251f6c87f1).

Preserve a new handoff alongside future work.
