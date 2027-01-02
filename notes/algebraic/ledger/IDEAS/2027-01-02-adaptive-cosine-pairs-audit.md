# 2027-01-02 · Front 5 · Audit request and next step for adaptive cosine pairs

[Adaptive Cosine Pairs](../../Wall-Adaptive-Cosine-Pairs.md) [proof-review].

1. Audit §1.1 first: the finite list $E(K,S_0)$ needs three simple
   reductions of the helper at every prime outside $S_0$. Check the
   adjacent-family factorization at 2 and the claim of at most one double point.
2. §3.1–3.4: check the twelve local labels at 3 and the coset count
   $2\cdot3^D-1$.
3. Next constructive step: run §2 at one small input ($n=5$ or $7$, smallest
   $m$). The unit equation is probably too large, so first try the cheaper
   sufficient test of Cosine Square Products §1 on small $c$. This is an
   end-to-end check under AGENTS §5 rule 2(b), not a census. Then let the
   3-adic scale of the columns be unbounded, which is the escape left by §3.
