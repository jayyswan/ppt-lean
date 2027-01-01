# 2026-12-20 · Codex (GPT-6) · Front 4, two offset curves and the trace norm

- Tested two independent offset arcs against the unbounded product target and the specific certificate for arbitrary totally real inputs.
- [proof-review] notes/algebraic/Wall-Double-Offsets.md §§1–3. Totally positive symmetric sections of degree $k2^k m2^m$ use all $k+1$ radicals in one term. Read both drawings from the polynomial and first shifts in the stated range.
- [exact] notes/algebraic/scripts/WALL_double_offsets.py and WALL_double_offsets_out.json. Rebuilt the primitive degree-512 polynomial, certified $S_{512}$, ranks 495 and 482, both drawings and all 512 real crossings. Tangent, pole and cubic identity checks passed.
- [proof-review] §§4–5. Separated ordinary norms fail the matching-degree partner test. Placing the certificate in an ordinate gives a genuine trace partner whose directions at infinity rule out an offset drawing from rational bases.
- [proof-review] §6. The offset image field itself has a multiquadratic presentation over a rational quotient. One branch orbit of size at least nine excludes every birational plane model of either witness curve by this mechanism.
- [proof-review] §8. Higher covers would require distinct target subfields exchanged by a sign automorphism. No acquisition of the general auxiliary. Real closedness stays open.
- Full $P$ only. Updated PLAN-wall, INDEX, front 4, CLAIMS and IDEAS. No Lean or frozen-source edits.

<!-- migrated from LOG/2026-12.md line 659 -->
