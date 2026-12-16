# Triage: the F(i)-PAC spin-off question (2026-12-16)

Task 3 of `Outreach-and-next-steps.md` §4: a literature check on the question in §3.3, then a proof
attempt.

> **Question (§3.3).** Let $F \subset \mathbb{R}$ be closed under real roots of trinomials, and suppose
> $F(i)$ is PAC. Must $F$ be real closed?

If the answer is yes, then $\mathbb{Q}^{\mathrm{solv}}$ PAC $\Rightarrow M = \mathbb{R}_{\mathrm{alg}}$
(chain in §3.3: $M(i)$ is algebraic over $\mathbb{Q}^{\mathrm{solv}} = L(i)$, so it is PAC).

**Verdict: this is the same wall in another form. Stop here.** The literature does not settle the
question. $F(i)$ PAC gives $F$ exactly one thing it lacked: conjugate pairs, i.e. index 2 on every
curve, densely. Turning pairs into points on a curve of genus $g$ costs real roots of polynomials
with **two real roots in degree $\approx g+1$** (§3). That is `(MS-2)`, which by `S91.1` is already
equivalent to real closedness on its own. On the decisive curves ($g \ge 13{,}225$) the hypothesis
inflates the degree; it does not remove the requirement. A counterexample needs a trinomial-closed
field that is not real closed, and no such field can be built at present.

The one thing still worth doing is §4: post the cleaner, trinomial-free question to experts. A "yes"
gives the conditional result, and a "no" costs us nothing.

Labels: [Proof] means a complete argument written here; [Sketch] means the steps are given but not
every detail; [Cited] and [Recalled] mean literature, read or not read this session.

## 1. Literature

- **Known direction [Cited].** If $K$ is PRC, then $K(\sqrt{-1})$ is PAC: Prestel, *Pseudo real closed
  fields*, LNM 872 (1981). It is restated as Lemma 4.1.3 in arXiv:math/0306003 and attributed to Pop
  (Lemma A.1.1.3) in Montenegro, arXiv:1411.7654.
- **Converse: not found.** No source found this session states "$K(i)$ PAC (plus a unique ordering)
  $\Rightarrow$ $K$ PRC" or gives a counterexample. We searched Tyrrell, *Finite undecidability in
  fields II* (arXiv:2212.12918; read for this question, and it contains no such statement), Montenegro,
  and Montenegro–Rideau-Kikuchi. Prestel 1981 and Fried–Jarden Ch. 11, 18 and 22–23 were not accessed.
- **Correction to the outreach note.** §3.3 suggested fixed fields with group
  $\mathbb{Z}/2 * \hat{\mathbb{Z}}$ as possible counterexamples. That cannot work: being PRC is not a
  property of the absolute Galois group. Haran–Jarden show that every projective Artin–Schreier
  structure is $\mathfrak{G}_K$ of some PRC field $K$ (quoted as Thm 4.3 in arXiv:2212.12918). So
  $\mathbb{Z}/2 * \hat{\mathbb{Z}}$ occurs for PRC fields. A counterexample has to be arithmetic, not
  group-theoretic.
- **Density [Recalled].** A PAC field is dense in its algebraic closure for every nontrivial valuation
  (Frey–Prestel; Fried–Jarden Prop. 11.5.3; Kollár 2007 for $V(K)$ dense in $V(K^{\mathrm{alg}})$). §2
  uses the **archimedean** case: $V(F(i))$ is dense in $V(\mathbb{C})$. No statement of it was found this
  session. Check it before quoting §2(a).

## 2. What $F(i)$ PAC gives $F$

Setting: $F \subset \mathbb{R}_{\mathrm{alg}}$ with $F(i)$ PAC. If $F$ is trinomial-closed, it is
Euclidean ($x^2 - a$), has a unique ordering, and is closed under real roots of quartics (Ferrari with
real cubic roots).

**(a) Weil-restriction density [Sketch, uses the archimedean density of §1].** For every geometrically
integral $V/F(i)$, the set $W(F) = V(F(i))$ is dense in $W(\mathbb{R}) = V(\mathbb{C})$, where
$W = \mathrm{Res}_{F(i)/F} V$. The same holds for every image of such a $W$ under an $F$-map.

**(b) Weil restrictions never dominate curves of genus $\ge 2$ [Proof].** Let $\varphi:
\mathrm{Res}\,V \to D$ be an $F$-map onto a geometrically integral curve $D$ of genus $\ge 2$. Over
$F(i)$ it is a map $V \times V^{\rho} \to D$ that is equivariant for $\rho(x,y) = (\bar y, \bar x)$.
Maps to a curve of genus $\ge 2$ are rigid, so $\varphi$ factors through one projection, say
$\varphi(x,y) = \psi(x)$. Equivariance then gives $\psi(\bar y) = \overline{\psi(x)}$ for all $x, y$, so
$\psi$ is constant. Genus 1 is different: trace maps $x \mapsto \psi(x) + \bar\psi(\bar x)$ exist.

So on a decisive curve $C_K$ (`decisive-curves.md`: genus $\ge 13{,}225$ for quintics) the PAC
hypothesis acts only through the divisors it produces. No parameter family of points is dominated.

**(c) Index 2, densely [Sketch].** Every $z \in C(F(i))$ gives the $F$-rational divisor $z + \bar z$.
The norms $u + \bar u$, for $u \in J(F(i))$, lie in $J(F)$. They are dense in $J(\mathbb{R})^0$,
because the norm $J(\mathbb{C}) \to J(\mathbb{R})^0$ is onto (a Lie-algebra count) and (a) applies. So
$F$-rational classes of each even degree $d$ are dense in the identity coset of
$\mathrm{Pic}^d(\mathbb{R})$. Odd degrees are reached only if $C$ has index 1, which is the question
itself.

**(d) Genus one: pairs become points [Proof].** Let $C/F$ have genus 1, a real point and a point over
$F(i)$, and let $E$ be its Jacobian. Then $C(F) \neq \varnothing$. This holds for any Euclidean $F$
closed under real roots of quartics.

1. Inflation–restriction: $[C] \in H^1(\langle\rho\rangle, E(F(i))) = E'(F)/N$, where $E'$ is the
   $-1$ twist (the anti-invariant points) and $N = \{Q - \bar Q\}$.
2. Over $\mathbb{R}$ the same group is $E'(\mathbb{R})/E'(\mathbb{R})^0$. So a real point means the
   class representative $P$ lies in $E'(\mathbb{R})^0$.
3. $E'(\mathbb{R})^0$ is divisible. Take a half $P''$ of $P$ in it. Its $x$-coordinate is a real root
   of the halving quartic over $F$, so it lies in $F$. Its $y$-coordinate is the square root of a
   nonnegative element of $F$, so it lies in $F$; fix its sign so that $2P'' = P$.
4. For an anti-invariant point, $P'' - \bar{P''} = 2P'' = P$. So $P \in N$ and $[C] = 0$.

This is an independent proof of `S85.2` / `S115.1` ("index 2 suffices in genus one") over $M$; it needs
only quartics. Under $\mathbb{Q}^{\mathrm{solv}}$ PAC, every genus-one curve over $M$ with a real point
therefore has dense $M$-points. By `S115.7` this adds no number to $M$.

**(e) Genus $g$: the price of a point [Sketch].**

1. Take an even $d \in \{g, g+1\}$ and real points $p, q$ on one oval. By (c) there is an $F$-rational
   class of degree $d$ near $[p + q + \sum_j (w_j + \bar w_j)]$, with the $w_j$ nonreal.
2. Jacobi inversion (for $d = g+1$: a general member of the pencil over $F$) gives an $F$-rational
   effective divisor with **exactly two real points**, near $p$ and $q$.
3. Its points are the roots of a degree-$d$ polynomial over $F$ with $r = 2$.

So: **$F(i)$ PAC together with real roots of $r=2$ polynomials of degree $\le g+1$ gives dense
$F$-points on genus-$g$ curves.**

An alternative route keeps odd degree but needs a halving: $[z] - \tfrac12([z]-[\bar z])$ is an
$F$-rational class of degree 1. That halving is a real lift through the $J'[2]$-cover of
$\mathrm{Res}\,C$, which is geometrically irreducible. For decisive curves the 2-torsion field is
nonsolvable, so this route needs the same kind of real root.

## 3. Why this is the wall

- **Degrees.** By (e), the price is $r = 2$ in degree about $\mathrm{gon}(C)$ or $g+1$. On $C_K$ that is
  at least 630 even for a quintic target (`decisive-curves.md`). But `(MS-2)` ($r \le 2$, every
  degree $\ge 10$) already implies real closedness (`S91.1`), and degree doubling (`S91.3`) runs the
  other way. So the hypothesis turns "a point on $C_K$" into "`(MS-2)` in degree $\ge 630$". That is
  strictly more demanding than the target it was meant to reach.
- **Small genus.** Fact (e) recovers only what the ledger already has: genus $\le 4$ over $M$
  (quartics) and genus $\le 7$ over $P$ (octics; compare the index lemma `S116.3`).
- **Humbert.** For $M$ the Humbert curve (genus 5) would need $r=2$ sextics. Its tetragonal pencils are
  defined only over $M(\theta_i)$, so the PAC pairs do not reach the exceptional case either. The halving
  route reduces to a 2-descent over $K = M(\theta)$ at five real places. That has the shape of the
  Humbert class condition of `Class-conditions-kummer.md` (two-cover descent). The two have not been
  proved identical.
- **Counterexample side.** Every $F \subset \mathbb{R}_{\mathrm{alg}}$ that is trinomial-closed
  contains the trinomial closure $M_0$ of $\mathbb{Q}$. Exhibiting such an $F$ that is not real closed
  would show $M_0 \neq \mathbb{R}_{\mathrm{alg}}$, a sibling of MO 518307. Constructions outside
  $\mathbb{R}_{\mathrm{alg}}$ (free PAC constructions, compactness) would need control of trinomial
  closure, which nobody has.

This is caveat 3 of §3.3 made precise: the pairs-to-points gap is `(MS-2)` again.

## 4. What is left: one expert question

The trinomials play no part in the reduction $\mathbb{Q}^{\mathrm{solv}}$ PAC $\Rightarrow$ $L$ PRC.
The clean question is:

> **(Q-a)** Let $K \subset \mathbb{R}$, so $K$ is archimedean. If $K(\sqrt{-1})$ is PAC, must $K$ be
> PRC?

- **If yes:** $\mathbb{Q}^{\mathrm{solv}}$ PAC $\Rightarrow$ $L$ PRC $\Rightarrow$ $M$ PRC
  $\Rightarrow$ $M = \mathbb{R}_{\mathrm{alg}}$. The middle step uses that algebraic extensions of PRC
  fields are PRC [Recalled; the finite case is cited in the sources of §1]. The last step is `S98.3`.
  Combined with Prestel's direction, this gives $L$ PRC $\iff$ $\mathbb{Q}^{\mathrm{solv}}$ PAC.
- **If no:** nothing changes. A counterexample would most likely already fail in genus 1. By (d), a
  failure means $N = \{Q - \bar Q\}$ is a proper subgroup of $E'(K) \cap E'(\mathbb{R})^0$; such a $K$
  is non-Euclidean or lacks quartic roots, which trinomials supply.
- **Expectation.** Probably "no" in general (point (d) shows what is needed even in genus 1), but a
  field-arithmetic specialist would know at once.

Suggested channel: MathOverflow, tags `field-arithmetic`/`model-theory`/`real-algebraic-geometry`.
Following the rule in `Outreach-and-next-steps.md` §3.1, Jason writes and posts it. It is a
self-contained question that needs no audit of our results.

## 5. Status

- Outreach §4 item 3: **done, negative** (same wall).
- No further agent work on this question.
- Open decision for Jason: post (Q-a) or not.
