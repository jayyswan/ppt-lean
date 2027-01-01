# 2026-12-31 UTC · Codex (GPT-6) · Front 4, fixed shift polynomials and moving families

- Saved the earlier relative offset and rank results in 7ceea60. Tested whether the scalar norm could tolerate collisions and still give all witnesses.
- [Relative Tests §§1–3](../../Wall-Relative-Tests.md) [proof-review] rederives descent by normalizing square roots. Arbitrary finite free support with new split tests, and optimal prime count for the entire group. Same-author recheck only. Commit 38a18d2.
- [Scalar Norms §§1–3](../../Wall-Scalar-Norms.md) [proof-review] reverses the norm. A fixed list of shifts reduces the target to one generator $a$ with the stated local conditions and parity of $C_m(a)$ away from 2. The rational pencil gives cyclicity off an enlarged fixed set. Commit ea92e3a.
- [Six Sections](../../Wall-Six-Sections.md) [proof-review, external logarithmic Miyaoka–Yau] bounds column height using the second column to control a common twist. Commit ae445a9.
- [Moving Rectangles](../../Wall-Moving-Rectangles.md) [proof-review] excludes infinitely many genuinely moving successes in the bounded-degree range over fixed fields on rational or elliptic bases. Commit 296a716.
- [Relative](../../scripts/WALL_relative_tests.mjs), [scalar](../../scripts/WALL_scalar_norms.mjs) and [surface](../../scripts/WALL_six_sections.mjs) controls [exact] passed. A square determinant can hide two odd valuations at the same prime.
- Updated CLAIMS, Fronts 4–5, IDEAS and INDEX. The arithmetic problem is finding a nonrational generator. The fixed-test restrictions and general acquisition in full $P$ remain open. No Lean changes or new bound for $M,M_8$.

<!-- migrated from LOG/2026-12.md line 1469 -->
