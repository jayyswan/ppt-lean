# 2026-12-22 · Engine T1 at exponent 9 (correction of a tag)

**2026-12-22 · Engine T1 at exponent 9 (correction of a tag).** `FRONTS/engines-and-ppt-primitives.md` row T1 says "`power_law 9` × $P$-quartic `[Lean]`". The Lean theorem `powerLaw_quartic_root_PConstructible` (`Pptc/Algebraic/Octic/QuarticPowerLaw.lean`) has exponent 8 hard-coded. Exponent 9 is the same proof (`power_law 1 9`; a negative root $\beta$ gives $(-\beta)^9=-Q(\beta)$, again a quartic in $-\beta$), so T1 at exponent 9 is `[proof-review]` (routine), not `[Lean]`. Every claim that uses T1 in degree 9 (S48, the $r\le3$ nonic theorem) inherits this. Source: `notes/beyond-octics/D9-session-1.md` §2.

<!-- migrated from CLAIMS.md line 40 -->
