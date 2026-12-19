# MathOverflow draft: real parts of trinomial roots over $\mathbb R(u)$ (2026-12-18)

This is a draft for the person posting to rewrite in their own words. MathOverflow does not allow AI-generated
posts (`Outreach-and-next-steps.md` §3.1; check the current rule on meta). The background is in
`Wall-Twist.md` §4. The checklist at the end says what to verify before posting. The post makes only elementary
claims. It cites none of the project's `[proof-review]` reductions.

---

**Title:** Can real roots of trinomials reach the real quadratic factors of $x^{10}-ux+u$ over $\mathbb R(u)$?

**Tags:** galois-theory, polynomials, real-algebraic-geometry, field-theory

**Body:**

By the casus irreducibilis, the real roots of an irreducible rational cubic with three real roots cannot be written
with real radicals. Isaacs (Amer. Math. Monthly 1985) proved a general version for real radical extensions. I am
interested in what happens when real radicals are replaced by real roots of *trinomials*, and I would like to test
it on one function field first.

**Setup.** Let $K=\mathbb R(u)$, ordered so that $u$ is larger than every real number, and let $R$ be its real
closure (for example, inside the real Puiseux series in $u^{-1}$). Let $\mathcal T\subset R$ be the smallest field
containing $K$ such that:

1. if $a,b\in\mathcal T$ and $n\ge2$, every root of $x^n+ax+b$ that lies in $R$ is in $\mathcal T$;
2. if $\alpha\in R$ lies in a finite extension of $\mathcal T$ whose Galois closure has solvable Galois group,
   then $\alpha\in\mathcal T$.

Take
$$f(x)=x^{10}-ux+u\in K[x].$$
$f$ is irreducible (Eisenstein at $u$) and its Galois group over $\mathbb C(u)$ is $S_{10}$: the monodromy contains
a 9-cycle (at $u=\infty$) and a transposition (at the simple branch point $u=10(10/9)^9$). In $R$ it has exactly
two roots, $r_1\approx1$ and $r_2\approx u^{1/9}$, and both lie in $\mathcal T$ by rule 1. The other eight roots
form four complex-conjugate pairs $z_k,\bar z_k$, so in $R[x]$
$$f=(x-r_1)(x-r_2)\prod_{k=1}^{4}\bigl(x^2-2a_kx+|z_k|^2\bigr),\qquad a_k=\operatorname{Re}z_k\in R .$$

> **Question.** Are $a_1,\dots,a_4$ in $\mathcal T$?

Equivalent forms, each easy to check:

- All $a_k\in\mathcal T$ $\iff$ all four real quadratic factors have coefficients in $\mathcal T$. (The ten roots
  have pairwise distinct pair sums. So an automorphism over $\mathcal T(a_1,\dots,a_4)$ that fixes the five
  sums $r_1+r_2,2a_1,\dots,2a_4$ fixes each pair.)
- The pair-sum resolvent $\prod_{i<j}(y-x_i-x_j)$ has degree 45 over $K$, and its roots in $R$ are exactly
  $r_1+r_2,2a_1,\dots,2a_4$. So the question asks whether the real roots of this degree-45 polynomial are in
  $\mathcal T$.
- Equivalently: does the real point of the degree-$945$ cover of the $u$-line that parametrises partitions of
  the roots of $f$ into five pairs (the point given by complex conjugation) have its residue field inside
  $\mathcal T$?

**Why this case.** For $x^4-ux+u$ the answer is trivially yes by rule 2. The degree-10 case is the first one I
care about, because adjoining the factorisation creates a totally real quintic (the five pair sums) with group
$S_5$. I do not know the answer for any even degree $\ge6$, and I would be glad to hear about $x^6-ux+u$ too.

**Why I ask.**

- [MO 518307](https://mathoverflow.net/questions/518307) asks whether closing $\mathbb R\cap\mathbb Q^{\rm solv}$
  under real trinomial roots gives all real algebraic numbers. For a rational $u_0>10(10/9)^9$, a yes there would
  put the $a_k$ of $x^{10}-u_0x+u_0$ into that closure. The question above is the analogue over a function field,
  where arithmetic plays no role.
- A **no** would be a casus irreducibilis for real trinomial roots: an element of $R$ that real trinomial roots and
  real solvable steps cannot reach. I know of no such result over any base.
- A **yes**, by an explicit tower, would show that real trinomial roots can tell the conjugate pairs of a
  trinomial apart from the other pairs of roots. That is the order-sensitive information that casus-irreducibilis
  arguments use.

Either answer would interest me. So would a reference showing that *some* element of $R$ is known not to lie in
$\mathcal T$, or a pointer to work on the complex version (the closure of $\mathbb C(u)$ under all roots of
trinomials).

---

## Checklist before posting (not part of the post)

1. **Rewrite it in your own words.** MathOverflow's AI rule could not be checked from this session, because
   mathoverflow.net is blocked for agents here. The repo's outreach note says AI-generated posts are not allowed.
   Read the current rule on meta first.
2. **Re-derive the elementary facts yourself.**
   - The real-root count: $u>\kappa=10(10/9)^9\approx25.81$; the double root is at $x=10/9$, and there are no
     negative roots. Checked numerically for $u=26,30,1000$ (two real roots, exactly five real pair sums)
     `[numerical]`.
   - The $S_{10}$ argument: transitive, plus a 9-cycle, gives 2-transitive; adding a transposition gives $S_{10}$.
   - The distinct-pair-sums step.
   - $945=10!/(2^5\,5!)$.
3. **Isaacs reference.** I. M. Isaacs, "Solution of polynomials by real radicals", *Amer. Math. Monthly* 92 (1985),
   571–575. This is from memory; confirm it before citing.
4. **"I do not know the answer for any even degree $\ge6$."** This is true of the ledger as of 2026-12-18. The
   $x^6$ and $x^8$ cases were not examined. Drop that sentence if you are not comfortable with it.
5. **Do not add the project's reductions** (`Wall-Twist.md` Thm Y and Cor. Y2, `Wall-Isaacs.md` Thm I,
   `Wall-Ladder.md` Thm E). They are `[proof-review]` and unaudited. If you mention resolvent degree in connection
   with $\mathbb C(u)$, phrase it as a question, not a claim.
6. **Order and linking.** `Outreach-and-next-steps.md` §§3.1–3.2 put the MO 214693 answer and the 518307 revision
   first. If 518307 is revised, link this question from it. Check 518307's current state first; it could not be
   read here.
7. **What each answer means for the project** (for us, not the post).
   - Yes: refutes (Y-av)$_{\mathbb R(u)}$, so $\mathcal T_M(\mathbb R(u))$ is not 4-real-free (`Wall-Twist.md` §4).
   - No: an unconditional real casus irreducibilis over $R(t)$, which is the failing rung that `PLAN-wall.md`
     latest+1 asks for.
   - **Update 2026-12-19 (`Wall-BaseChange.md` Cor. B2):** for the project, a yes for **one** $a_k$ already refutes
     (Y-av)$_{\mathbb R(u)}$. After adjoining $r_1,r_2$ each $a_k$ is 4-real, so it is not RD-type. The post can still ask for all four.
   - Realistic outcome: no solution, because by our own assessment the target is silent and of RD type. The likely
     gain is references or expert opinion.
