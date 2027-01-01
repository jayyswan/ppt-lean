# 2026-12-23 · Claude Code · Front 4 (Arena B) · Offset Gonality for moving configurations

- Mechanism (PLAN-wall NEXT SESSION): extend Offset Gonality Thm 1 to curves in the relative $\mathcal X_b$ over a moving configuration; pre-registered failure: low-gonality curves at collisions (Lemma Col). Note: [Wall-Moving-Gonality](../../Wall-Moving-Gonality.md).
- Outcome: the lemma is **false for $b\le4$** (Theorem N [proof-review], examples [exact]). (N1) one constant form, adapted slots; (N2) over $\mathbb Q(\mu)$, two honest positive definite forms $X^2+1$, $X^2+\lambda(\mu)$ with $\lambda$ moving and infinitely many slots (multiples of a point of infinite order on $Y^2=(x+a)(x-2)(x+2)$); (N3) over $\mathbb Q(\lambda)$, square slots with (T1) honest for $t=a+\sqrt\lambda$ ($k_t=2$). The failure is global (Mordell–Weil), not at collisions. Geometric only (slots not Galois conjugate).
- Labelled repair: Helper Gonality Thm A, Step 3 gap when $A+tB$ is a constant times a square; counterexample $b=4$, $k_t=2$, $n\ge24$ [exact]; repaired statement for $k_t\ge4$ or non-square $A+tB$; ES application and Cor. A3 unaffected. CLAIMS row amended.
- Prop. D [proof-review]: honest forms, $J\le2$ unbounded, $J\ge3$ finite per family (Manin–Grauert), constant forms force gonality $\ge2^{J-3}$. Lemma C: coupled slots freeze to slots pulled back from the coupling curve.
- New target (MOG$_3$; $F$); attempt via function-field Mordell + height/gap bounds breaks at uniformity in the number of singular fibres (MOG$_3^s$), recorded as target (restatement), not as a result. §4.3 citations to check.
- Scripts: `scripts/WALL_moving_gonality.py` (→ `.out`, ~65 s, SymPy 1.14), `scripts/WALL_moving_gonality.gp` (→ `WALL_moving_gonality_gp.out`, PARI: infinite order by specialisation). Updated CLAIMS, front 4, INDEX, IDEAS, PLAN-wall.

<!-- migrated from LOG/2026-12.md line 998 -->
