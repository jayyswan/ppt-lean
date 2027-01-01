# 2026-12-21 · Claude Code · Front 4, families at the open Elliptic Shifts step (Joint Variety break point)

- Merged `claude/busy-franklin-sw62ca` (Joint Variety) into main by fast-forward.
- Mechanism tested: could a family parametrised by a rational curve, an elliptic curve or an elliptic-containing abelian variety supply generator–helper pairs at the open step ($r_0=3$, $k=n-5$, projective, helper field varying)? Joint Variety could not decide this in the window $(n-3)/2<k\le g$.
- [proof-review] notes/algebraic/Wall-Joint-Families.md §§1–3. Fibre over the honest columns, with fibre ${\rm Sym}^kD_Y$. Lemma 1: $\kappa(X_{n,3})=1$ ($t=1$ certificate in $z$-differences). Theorem U: for $r_0\ge3$, uniruled iff $k\ge g(D_Y)+1$ (honest: $g(C_Y)+1$).
- [proof-review] §4, Theorem G: for $r_0\ge4$, general type for every $k\le g-1$ (Kollár over the general-type base).
- [proof-review] §5, Theorem E: for $r_0=3$ and $k\le\min(g-1,2^{n-2}-n)$, no covering genus-$\le1$ family. Steps: images in the abelian fibres of $\lambda$; every row pair collides; the Picard–Lefschetz trace bound gives codimension $\ge2^{n-2}-n+1$; function-field Mordell–Lang. Covers $k=n-5$ for all $n\ge9$.
- Prop. K: $\kappa\ge k+1$ [proof-review]; $\ge\dim-4$ under $C^+_{n,m}$ [citation to check].
- [exact] notes/algebraic/scripts/WALL_joint_families.py (Python 3, stdlib, <1 s): genus decompositions, trace counts, the Lemma 1 certificate, the collision lemma. All passed.
- Outcome: the family side of the open step is closed apart from $\kappa=0$ families without elliptic curves. What remains is arithmetic (individual degree-$k$ points on $D_Y$), of (B-ar) type. Drift stop recorded. Wall status unchanged; no root acquired. Updated front 4, CLAIMS, INDEX, IDEAS, PLAN-wall.

<!-- migrated from LOG/2026-12.md line 730 -->
