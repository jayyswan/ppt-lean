# 2026-12-30 UTC · Claude Code (Opus) · Front 4, families of doubled points for the offset route

- Mechanism: an algebraic family (curve of genus at most one over Q) of solutions of (10) would supply the doubled point of infinite order. Test: exclude families moving t or u only by a scalar by a genus count. The test could fail if a scalar family survived.
- [Offset Families §1](../../Wall-Offset-Families.md) [proof-review]. Lemma R: for a real cyclic 2-power helper ramified at one prime, the §8.2 induction runs over Q with empty T. The local tests therefore give an honest point of C(J), automatically in O + 2Jac(C)(J).
- §2: the solution variety has a scaling G_m-action. (10) is the identity f = h^2 + (x-u)s^2 over J. Over Q the only quotients of D_t are C and D_t/{±1}.
- §3 [proof-review]: Propositions F1–F2 (genus 1+2^{k-2}(k-3)). Scalar families are single scaling orbits for n >= 5, with at least four distinct conjugates of u.
- Break point (F-mix): families on which both [t] and [u] move. A dimension count predicts none [heuristic, untested]. Point problem open.
- Prescribed Frobenius second pass ([audit §3.1](../../Audit-Cyclic-Torsion-Frobenius.md)). Uniform list length in §2.2 and the codimension-two count in §3 step 2 re-derived. Now [proof-audited].
- Updated CLAIMS, Front 4, INDEX and IDEAS. No new scripts. No Lean changes.
- Continuation (same session). Audited [Global Factors §§8.2–8.3](../../Wall-Global-Factors.md) ([audit §5](../../Audit-Cyclic-Torsion-Frobenius.md)) [proof-audited]. The implication from the §8.3 point test to the wall for P_Alg is now audited at every step.
- Identified the isotrivial sublocus of (F-mix) as the Möbius family u = M(kappa), t^2 = M'(kappa'). It cannot hold identically in kappa, kappa' ([Offset Families §4](../../Wall-Offset-Families.md)). (F-mix) itself remains open.
- Correction after a prior-work check (same session): the family results of [Offset Families §3](../../Wall-Offset-Families.md) are special cases of [Offset Gonality Thm 1](../../Wall-Offset-Gonality.md) and [Moving Gonality](../../Wall-Moving-Gonality.md) (D2)–(D3). (F-mix) is the centered case of (MOG_3^s), and its isotrivial (Möbius) part is already settled by (D3). The note and ledger now say so.
- New in §5 [proof-review]: a doubled point whose u lies in the index-two subfield is an H_0-point of D_t/{±1} (genus 1+2^{n-3}(n-4)). The Klein boundary of Wall-Loop2 does not apply to the configuration-dependent offset varieties. In the centered shape, the split Jacobian of the curve of three forms is five explicit elliptic curves.

<!-- migrated from LOG/2026-12.md line 1367 -->
