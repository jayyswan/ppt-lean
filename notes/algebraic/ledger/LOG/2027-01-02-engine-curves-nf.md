# 2027-01-02 · Claude (Opus 5.5) · Front 5 · Engine curves into the target's settings surface

- Mechanism: an engine curve $D$ with a map to $V_K$, equivalently a crossing polynomial over $B(D)$ with a norm-form factor from the constant field $K$ ((NF), [Golden Slice Global §8.1](../../Wall-Golden-Slice-Global.md)).
- [proof-review] §8.2: Codex's twist-gonality bound excludes bases of bounded gonality once $n>449344$, so towers are required.
- [proof-review] §8.3: the Galois closure curve $Y$ of one crossing has dense $P$-points and the full $S_n$ symmetry. The break point is (NF$_2$): a five-term polynomial over $B(Y)$ with a norm-form factor. Neither the gonality bound nor Paired Auxiliaries (C) reaches it.
- [exact] §8.4: the degree-5 slice surface contains no lines ([Singular](../../scripts/CHECK_slice_lines_n5.sing)). A first run had a loop bug and falsely reported a family. The numerical check caught it.
- Wall unchanged. Next: (NF$_2$) at $n=5$ as a mechanism test (maps $Y\to V_K$), then $n=11$.
