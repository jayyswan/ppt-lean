# MathOverflow draft: K(√−1) PAC ⇒ K PRC? (2026-12-16)

This is a draft for Jason to rewrite in his own words; MathOverflow does not allow AI-generated
posts. The background is in `Triage-Fi-PAC.md` §4. The checklist at the end says what to verify
before posting.

---

**Title:** If $K \subset \mathbb{R}$ and $K(\sqrt{-1})$ is PAC, must $K$ be pseudo real closed?

**Tags:** field-arithmetic (or nt.number-theory), model-theory, real-algebraic-geometry, galois-theory

**Body:**

Recall Prestel's definition. A field $K$ is *pseudo real closed* (PRC) if every geometrically integral
$K$-variety with a smooth point over every real closure of $K$ has a $K$-point. Prestel proved that if
$K$ is PRC, then $K(\sqrt{-1})$ is PAC. I am asking about the converse for archimedean fields.

> **Question.** Let $K \subset \mathbb{R}$ be such that $K(\sqrt{-1})$ is PAC. Must $K$ be PRC?

I would also like to know the answer for Euclidean $K$, where every positive element is a square and
the ordering is unique. Further closure properties may be assumed if they help, for example that $K$
contains the real roots of every solvable polynomial over $K$. The motivating field has all of these
properties (see below).

**What I can see.**

- **Severi–Brauer varieties.** Since $K(\sqrt{-1})$ is PAC, $\operatorname{vcd} K \le 1$. Scheiderer's
  theorem then makes $H^2(K, -)$ agree with the cohomology of the real closures. So $\mathrm{Br}(K)$
  injects into the product over the orderings, and a Severi–Brauer variety with points in every real
  closure has a $K$-point.
- **Genus one.** Let $C$ be a torsor under an elliptic curve $E/K$. Then $C$ has a point over
  $K(\sqrt{-1})$, so its class lies in
  $$H^1\big(\mathrm{Gal}(K(\sqrt{-1})/K),\, E(K(\sqrt{-1}))\big) \;\cong\; E'(K)\,/\,\{\,Q - \bar Q : Q \in E(K(\sqrt{-1}))\,\},$$
  where $E'$ is the quadratic twist by $-1$. Having a point in every real closure $R$ means the
  representative lies in the identity component of $E'(R)$ for every ordering. For genus one the
  question is therefore whether the "norm" group $\{Q - \bar Q\}$ is all of the subgroup of $E'(K)$
  that lies in the identity components. This group contains $2E'(K)$. If $K$ is Euclidean and contains
  the real roots of quartics, halving shows it is everything. I do not see why it should be everything
  in general.
- **Higher genus.** A $K(\sqrt{-1})$-point gives a $K$-rational conjugate pair. To turn pairs into
  points on a curve of genus $g$, the only method I see needs real roots of $K$-polynomials of degree
  about $g$ with exactly two real roots, which is far from what PAC provides.

So I would not be surprised by a counterexample. I would welcome either a counterexample or a
reference showing that this is known.

**Motivation.** Let $L = \mathbb{R} \cap \mathbb{Q}^{\mathrm{solv}}$, so $L(\sqrt{-1}) =
\mathbb{Q}^{\mathrm{solv}}$. Whether $\mathbb{Q}^{\mathrm{solv}}$ is PAC is a well-known open problem
[REF]. By Prestel, "$L$ is PRC" implies "$\mathbb{Q}^{\mathrm{solv}}$ is PAC", and a positive answer
here would make the two equivalent. There is also a link to
[MO 518307](https://mathoverflow.net/questions/518307), which asks whether closing $L$ under real roots
of trinomials $x^n + ax + b$ gives all real algebraic numbers. One can show that a subfield of
$\mathbb{R}_{\mathrm{alg}}$ closed under real roots of trinomials is real closed if and only if it is
PRC. Algebraic extensions of PRC fields are PRC. So a positive answer would give:
$\mathbb{Q}^{\mathrm{solv}}$ PAC $\Rightarrow$ the answer to 518307 is yes.

---

## Checklist before posting (not part of the post)

1. **[REF] for "$\mathbb{Q}^{\mathrm{solv}}$ PAC" as an open problem.** The outreach note gives
   Fried–Jarden Problem 10.16(a) and Bary-Soroker–Fehm, arXiv:1106.1310. Neither was checked this
   session; confirm the problem number and wording before citing.
2. **Prestel's direction:** Prestel, *Pseudo real closed fields*, LNM 872 (1981). It is restated in
   arXiv:math/0306003, Lemma 4.1.3.
3. **Scheiderer:** *Real and Étale Cohomology*, LNM 1588 (1994). The statement used: $H^n(K, A)$ agrees
   with the cohomology of the space of orderings for $n > \operatorname{vcd} K$. Check the exact form.
   For $K$ with infinitely many orderings it is a statement about continuous functions on the space of
   orderings, not a finite product.
4. **"Algebraic extensions of PRC fields are PRC":** the finite case is cited in arXiv:1411.7654. Find
   the reference for infinite algebraic extensions (Prestel 1981, or Fried–Jarden), or say "finite"
   and use that $\mathbb{R}_{\mathrm{alg}}$-points are defined over finite extensions.
5. **"One can show … real closed iff PRC":** this is our `S98.3` (`[proof-audited]`, unpublished). Keep
   it only if you can defend it on request. Otherwise point to a revised 518307 that states it, or drop
   the last paragraph's chain.
6. **The genus-one paragraph** is our `Triage-Fi-PAC.md` §2(d), written as `[proof]`. Re-derive it
   yourself before posting.
7. **Post the 518307 revision first** (`Outreach-and-next-steps.md` §3.2), so the link lands on an
   up-to-date question.
