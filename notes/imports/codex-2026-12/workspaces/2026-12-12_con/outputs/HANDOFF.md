# Real-root closure handoff · 12 December 2026

Start with [Parameter obstructions](parameter-obstructions.md) and [the exact arithmetic check](check_quintic.py). This is research in progress. Nothing has been posted to MathOverflow.

The problem is [MathOverflow 518307](https://mathoverflow.net/questions/518307). Start with the real part $L$ of the maximal solvable extension of $\mathbb Q$ and close under real roots of $x^n+ax+b$. It is still unresolved in this work whether the result is real closed, whether adding all real roots of degree at most eight suffices, or whether all totally real $S_5$ quintics are reachable.

## New results in this thread

1. For a totally real $S_m$ target $E$, at the first normal closure containing $E$ there is a normalized real factor with transitive group $H$ mapping onto $A_m$ or $S_m$. The kernel contains a nonidentity complex conjugation. Every transposition in $H$ dies in the quotient, by the graph of conjugate transpositions. This gives an unramified extension $EK/K$ at every place where $t$ is a unit, regardless of the degree of the trinomial. Here $K=\mathbb Q(t)$ and $t=b/(-b/a)^n$.
2. Section 4 gives a quantitative bound for all degrees. If $D=[K:\mathbb Q]$ and $P$ is the primitive integral minimal polynomial of $t$, the product of $p^{D-\lfloor D/e_p(E)\rfloor}$ divides $|\operatorname{disc}K|$ times the leading and constant coefficients of $P$. It implies a root discriminant and height bound, and finiteness for fixed ramification support or bounded root discriminant and height even with unbounded $n,D$.
3. For $X^5-35X^3+2X^2+97X+23$, the local group at $55441$ is a Klein four group with inertia of order two. At the decisive step either $D$ is even or $n\ge32$. Low trinomial degrees through nine are unrestricted. More generally odd $D$ excludes infinitely many degrees by an order test. The companion Python script independently checks the arithmetic in Section 5.
4. With an arbitrary cap fixed before selecting the target, prescribing local groups $C_q\times C_q$ at suitable primes forces $\operatorname{lcm}(1,\ldots,\lfloor m/2\rfloor)\mid D$. Also $\operatorname{lcm}(1,\ldots,m)\mid Dn(n-1)$. For every fixed cap the parity condition holds for a density-one family in the weighted coefficient boxes of Section 7. The prime-support condition there has no cap.

## Next questions

Audit the transposition argument, the height divisibility and the local cyclicity test. A promising next direction is to study the specialization that must occur when $n=10$ for an $S_5$ target. Can one combine the pairing of the ten roots with restrictions on the coefficient field that survive allowing even-degree parameters? A different approach would seek a global point over a real solvable field on the ordered-root twist. The previous session proved that prescribed finite lists of local tests can be met after passing to one real solvable field, so local arguments alone face a real limitation. A proof for odd parameter degree or any fixed support does not decide the unrestricted question.

## Earlier work

- [Previous thread](codex://threads/01a268bf-bd5a-7140-8c14-8a080751cfb3). The directory C:\Users\jason\Documents\Codex\2026-12-12\cont\outputs contains HANDOFF.md, decisive-parameters.md, local-tests.md, trinomial-rounds.md and its PDF. The latter gives a proposed degree-81 counterexample for [MathOverflow 214693](https://mathoverflow.net/questions/214693), strict growth of rounds over the rationals and wild ramification restrictions over $L$.
- [Earlier quintic group and gonality note](codex://threads/01a26876-be0a-7121-b2f7-1dbfc8e46161) and [original thread](codex://threads/01a267f2-1864-7732-856b-a2251f6c87f1) include the proposed solutions for the three-real-root and Chebyshev quintic cases.
- [This session](codex://threads/01a26b0d-5ea8-7122-bbaa-d0574ca84d76). Keep a fresh handoff alongside any new proofs so the work can continue from one thread link.
