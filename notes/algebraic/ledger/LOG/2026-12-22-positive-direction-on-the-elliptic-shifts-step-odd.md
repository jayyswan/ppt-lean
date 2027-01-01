# 2026-12-22 · Claude Code · Front 4, positive direction on the Elliptic Shifts step: odd narrow class numbers (PLAN-wall §4)

- Relevance gate: uniform statement = the ES character $\chi_d$ vanishes for a structural reason on a class of targets; mechanism = genus theory keeps $h^+$ odd, then even valuations suffice. Pre-registered failure: helpers in odd towers are heuristically finite.
- [proof-review] notes/algebraic/Wall-Odd-Narrow.md §1 Lemma S (odd $h^+$: totally positive + even valuations ⇒ square); §2 Theorem G (one-prime cyclic $2^r$ steps keep $h^+$ odd; Chevalley, citation page to check).
- [proof-review] §3 Prop. R: for odd $h^+(K)$, rational shifts = points on $v^2=N(t+Y)$ up to disc-adic conditions; honest = projective rational columns there. Cor. R′ (n−3 points ⇒ $s\in P$).
- [proof-review] §4 Theorem C: ES helper field in an odd tower ⇒ $\chi_d=0$, no 2-adic/S_0 square test, helper in $L$ (no drawing); odd $n\ge11$, $n\ne2^m+1$. §5 Lemma B: even $h^+(K)$ survives base change disjoint from $H^+_K$, so scope is odd $h^+$.
- [numerical] notes/algebraic/scripts/WALL_odd_helpers_genus.gp (PARI/GP 2.15, GRH class groups): two $S_5$ quintics with $h^+=1$; inert $q$ (6 cases + 2 cyclic quartics) give $h^+(KJ)=1$, split $q$ give 2.
- [numerical] notes/algebraic/scripts/WALL_odd_helpers_shifts.gp: 19/19 disc-coprime square-norm cases in $h^+=1$ fields are squares; in $h^+=2$ fields 16/35 are not (incl. a totally positive non-square unit). Two script bugs (GP has no `?:`, no `nfissquare`) fixed before the final run.
- Side lead (§6): three free support columns would give $n-4$ witnesses with a cubic eigen-equation; toolkit has no such base (warps are arc-length traced, bilinear gives conics).
- Outcome: decided positive reductions; break point (CYC) = cyclic one-prime specialization of the helper family, heuristically rare, not searched. Wall status unchanged; no root acquired. Updated front 4, CLAIMS, INDEX, IDEAS, PLAN-wall. Pushed directly to main.

<!-- migrated from LOG/2026-12.md line 785 -->
