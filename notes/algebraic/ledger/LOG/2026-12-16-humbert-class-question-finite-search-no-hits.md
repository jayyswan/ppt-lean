# 2026-12-16 - Claude Code (Opus 5.5) - Humbert class question: finite search, no hits

- **Front:** `FRONTS/trinomial-and-PRC.md` (Humbert exception over M, outreach §4.4)
- **Outcome `[exact]`:** f = x^5-5x^3+x^2+3x-1. Two rational points have trivial class: 2-θ and -9/4-θ lie in Q^x K^x2, so test classes built on them degenerate. Over Q the class map on points is almost injective (271,884 points of height ≤ 150 give 271,882 classes). Sum classes are hit only through Mordell–Weil relations: [-2]=[-1]+[3] and [-2/11]=[3]+[1/3]. The targets [0]+[3], [-3]+[1], [1/2]+[3] and θ²+1 have no hits over Q (b ≤ 1500), over Q(√d) for 8 values of d, or over Q(∛m) for 5 values of m. The tangent-quadratic construction gives an S_8 octic in the parameter, with real roots exactly when the class is admissible.
- **Interpretation:** misses at bounded degree are expected for any genus-5 curve. Every source of low-degree points (g^1_4's, conic bundles, automorphisms) is defined only over the S_5 closure. So the outreach premise "systematic misses justify an MO question" fails. A single cubic point would settle existence for its class. Brute-force direction closed.
- **Artifacts:** `notes/algebraic/Humbert-class-search.md`; `scripts/HU_{tangent,verify,splitprimes}.gp`, `scripts/HU_{survey,search}.py` with outputs.

<!-- migrated from LOG/2026-12.md line 180 -->
