# Wall-Complex: the wall splits into an order-free arithmetic half and a real-descent half

2026-12-18, Claude Code (Opus 5.5). Follows `Wall-Ladder.md` §5 and `Wall-Arith.md` §6 ("L2-arithmetic inventory").
Write-first session: paper proofs only, no computation. Every statement below is about all fields, all curves or a whole
class of proofs, so no instance could change its status. Tags are per statement.

**Relevance gate (AGENTS §5).**
- (i) *Uniform statement.* After `Wall-Ladder.md`, the map says "every surviving route is arithmetic" (conditionally on RD
  unbounded). It does not say *which part* of the wall carries the arithmetic, or which part carries the ordering. The
  question here is whether the wall for $M$ factors into
  - an order-free statement, which no real-algebraic argument can touch, and
  - an order-dependent statement, which RD does not exclude.
- (ii) *Outcomes.*
  - If it factors, the disproof side gets a filter (an order-free obstruction would refute a standard open conjecture).
    The proof side gets two separately attackable nodes, one of which is not excluded by the ladder.
  - If it does not factor, the map stays as it is.
- **Outcome: it factors** (Theorem C). Wall$(M)\iff W_\mathbb C\wedge\mathrm{CRT}(M)$:
  - $W_\mathbb C$: the iterated complex trinomial closure of $\mathbb Q$ is $\overline{\mathbb Q}$. It is order-free, and it is
    implied by "$\mathbb Q^{\rm solv}$ is PAC" (Fried–Jarden Problem 10.16(a)). It is RD-excluded over generic bases, so it is
    arithmetic. Its first open case is $A_6/S_6$ sextics.
  - $\mathrm{CRT}(M)$: $M(i)$ is closed under complex roots of trinomials. It is a closure property of a single step. It is
    not RD-excluded at any base. It is the only place the ordering enters, and its first case, $\mathrm{CRT}_5$, contains the
    totally real quintic case of MO 518307.

---

## 0. Setup

Notation as in `Wall-Arith.md` §0. For a subfield $k\subseteq\mathbb C$ of characteristic 0, let $T_\mathbb C(k)\subseteq\mathbb C$ be the
smallest subfield containing $k$ and closed under **all complex roots** of trinomials $x^n+ax+b$ ($n\ge2$, $a,b$ in the
field; $a=0$ allowed). Let $T^8_\mathbb C(k)$ be the same with all complex roots of polynomials of degree $\le8$ added.

Basic facts `[proof-review]` (all elementary):
- (F1) $T_\mathbb C(k)\supseteq k^{\rm solv}$, the solvable closure of $k$: radicals are trinomial roots ($a=0$), and in
  characteristic 0 every solvable extension lies in a radical tower. In particular $T_\mathbb C(\mathbb Q)\supseteq\mathbb Q^{\rm solv}$.
- (F2) If $k=\bar k$ (closed under complex conjugation), then $T_\mathbb C(k)$ is closed under conjugation. By induction:
  the conjugate of a root of a trinomial over a field $E$ is a root of the conjugate trinomial over $\bar E$.
- (F3) For $F\subseteq\mathbb R$: $\mathcal T_M(F)\subseteq T_\mathbb C(F)$ and $\mathcal T_{M_8}(F)\subseteq T^8_\mathbb C(F)$. A real root is a
  root. An $L$-step is a root of a polynomial with solvable group over the current field, so it lies in a radical tower
  over that field.
- $T_\mathbb C(\mathbb Q)$ is the union $T_\infty=\bigcup_jT_j$ of the rounds in the MO 214693 analysis
  (`FRONTS/trinomial-and-PRC.md` §2.1). There each $T_j\subsetneq T_{j+1}$, and wild inertia of one round has bounded derived
  length. So a **bounded** number of rounds never reaches $\overline{\mathbb Q}$. Whether $T_\infty=\overline{\mathbb Q}$ is the question
  below.

---

## 1. The complex PAC criterion `[proof-review]`

**Lemma 1.1 (the trinomial curve is irreducible).** For $n\ge3$ let
$$\Gamma_n=\{x\in\mathbb P^{n-1}:\ p_1(x)=\dots=p_{n-2}(x)=0\},\qquad p_k=\sum_ix_i^k .$$
Then $(\Gamma_n)_{\rm red}$ is a geometrically irreducible curve. All but finitely many of its points have pairwise
distinct coordinates and $e_{n-1}e_n\ne0$.

*Proof.*
- **Shape.** By Newton's identities in characteristic 0, $p_1=\dots=p_{n-2}=0$ iff $e_1=\dots=e_{n-2}=0$. So
  $x\in\Gamma_n$ iff the $x_i$ are the roots, in some order, of $X^n\pm e_{n-1}X\pm e_n$.
- **The map to the modulus line.** $u=e_n^{\,n-1}/e_{n-1}^{\,n}$ is invariant under scaling, so it defines
  $\Gamma_n\to\mathbb P^1_u$. A fibre over a value $u\notin\{0,\infty\}$ with nonzero discriminant consists of the $n!$
  orderings of the roots of one trinomial up to scaling.
  - These are $n!$ distinct projective points. If $\sigma x=\lambda x$ for a permutation $\sigma$, the root set is stable
    under multiplication by $\lambda$. Then $\lambda^n=\lambda=1$, because $e_{n-1}e_n\ne0$, so $\sigma=1$.
- **One dominant component.** The monodromy of $\Gamma_n\to\mathbb P^1_u$ on a fibre is the monodromy of the generic
  trinomial on orderings of its roots. That monodromy is $S_n$, which acts simply transitively on orderings. So exactly one
  component of $\Gamma_n$ dominates $\mathbb P^1_u$.
- **No other component.** $\Gamma_n$ is cut out by $n-2$ equations in $\mathbb P^{n-1}$, so each component has dimension
  $\ge1$. A non-dominant component would lie in a single fibre. The fibres over $u=0$, $u=\infty$ and the discriminant
  values are finite: they are orderings of roots of $X(X^{n-1}+a)$, $X^n+b$, or of a trinomial with a double root. So no
  non-dominant component exists.
- The bad points (repeated coordinates, $e_{n-1}e_n=0$) lie over finitely many values of $u$, so they are finite. $\square$

(Consistency check: $\Gamma_n$ is the Galois closure of the tree dessin $T_n$ of `PLAN-wall.md` §1.2. Riemann–Hurwitz with
passport $[n],[1,n-1],[2,1^{n-2}]$ gives $2g-2=n!\,(\tfrac12-\tfrac1n-\tfrac1{n-1})$, so $g=4,49,481,\dots$ for
$n=5,6,7$. This matches the genera $4,49,481$ recorded in `P5prime.md`, digest 01.)

**Lemma 1.2 (twist).** Let $E$ have characteristic 0, and $f\in E[x]$ separable irreducible of degree $n\ge3$ with roots
$\alpha_1,\dots,\alpha_n$, $K=E(\alpha_1)$. Put
$$V_f=\{c\in\mathbb P^{n-1}:\ \operatorname{Tr}_{K/E}\big((\textstyle\sum_jc_j\alpha^j)^k\big)=0,\ k=1,\dots,n-2\}.$$
Then $V_f$ is defined over $E$, and the Vandermonde map $c\mapsto(\sum_jc_j\alpha_i^j)_i$ identifies it with $\Gamma_n$ over
$\bar E$. So $(V_f)_{\rm red}$ is geometrically integral over $E$. A point $c\in V_f(E)$ outside a finite set gives
$y=\sum c_j\alpha^j$ with $E(y)=K$ and minimal polynomial $X^n+aX+b$, $a,b\in E$. $\square$

**Theorem 1 (complex PAC criterion).** Let $F$ have characteristic 0 and be closed under all roots of trinomials. These
are equivalent:
1. $F$ is algebraically closed;
2. $F$ is PAC;
3. $F$ contains a PAC subfield $F_0$ over which $F$ is algebraic.

The same holds with $T^8$-closure in place of trinomial closure.

*Proof.*
- (1)$\Rightarrow$(3) is trivial.
- (3)$\Rightarrow$(2): an algebraic extension of a PAC field is PAC [Cited: Fried–Jarden, *Field Arithmetic*, Cor. 11.2.5;
  standard].
- (2)$\Rightarrow$(1): let $f\in F[x]$ be irreducible of degree $n\ge3$; degree 2 is itself a trinomial.
  - $F$ is PAC, so $V_f(F)$ is Zariski-dense in the geometrically integral curve $(V_f)_{\rm red}$. Pick a point outside the
    finite bad set of Lemma 1.2.
  - Then $K=F(y)$ with $y$ a root of a trinomial over $F$, so $y\in F$, hence $K=F$ and $n=1$.
  - So $F$ has no proper finite extension. $\square$

This is the complex analogue of S98.3 ("closed under real trinomial roots and PRC $\Rightarrow$ real closed"). The proof is
the same Tschirnhaus argument, without the sign condition.

---

## 2. The order-free half $W_\mathbb C$ `[proof-review]`

$$W_\mathbb C:\qquad T_\mathbb C(\mathbb Q)=\overline{\mathbb Q}\qquad(\text{resp. }W^8_\mathbb C:\ T^8_\mathbb C(\mathbb Q)=\overline{\mathbb Q}).$$

**Theorem 2 (sandwich).**
1. $M=\mathbb R_{\rm alg}\ \Rightarrow\ W_\mathbb C$, and $M_8=\mathbb R_{\rm alg}\Rightarrow W^8_\mathbb C$.
2. $\mathbb Q^{\rm solv}$ PAC $\Rightarrow W_\mathbb C\wedge W^8_\mathbb C$.
3. $W_\mathbb C\iff\mathbb Q^{\rm tr}\subseteq T_\mathbb C(\mathbb Q)\iff T_\mathbb C(\mathbb Q)$ contains some PAC subfield.
4. (Generic bases.) If $c^0=(c^0_1,\dots,c^0_n)$ is algebraically independent over $\mathbb Q$ and $T_\mathbb C(\mathbb Q(c^0))$ is
   algebraically closed, then $\mathrm{RD}(n)\le1$. With octics, $T^8_\mathbb C$ gives $\mathrm{RD}(n)\le4$.

*Proof.*
1. By (F3), $M\subseteq T_\mathbb C(\mathbb Q)$, and $i\in T_\mathbb C(\mathbb Q)$. So $\mathbb R_{\rm alg}(i)=\overline{\mathbb Q}\subseteq T_\mathbb C(\mathbb Q)$.
2. (F1) and Theorem 1, (3)$\Rightarrow$(1).
3. If $T_\mathbb C(\mathbb Q)\supseteq\mathbb Q^{\rm tr}$, it contains $\mathbb Q^{\rm tr}(i)$. That field is PAC:
   - $\mathbb Q^{\rm tr}$ is PRC (Pop) [Cited, as in the ledger, S81.1];
   - $K$ PRC $\Rightarrow K(\sqrt{-1})$ PAC (Prestel) [Cited, `Triage-Fi-PAC.md` §1].

   Then apply Theorem 1. The converses are trivial.
4. The root of the generic polynomial over $\mathbb Q(c)\cong\mathbb Q(c^0)$ lies in a finite tower of trinomial steps. Each
   step has RD $\le1$, since the trinomial is a one-parameter family up to scaling (`PLAN-wall.md` §1.2). RD of a tower is
   at most the maximum over its steps, and RD of a subextension is at most RD of the extension (Farb–Wolfson, used as in
   `Wall-Arith.md` Cor. 2, not re-derived). $\square$

**Corollary 2.1 (what $W_\mathbb C$ is).**
- $W_\mathbb C$ is order-free: it mentions no ordering and no real root.
- It is **necessary** for the wall for $M$ (Thm 2.1).
- It is **strictly below** a standard open problem: $\mathbb Q^{\rm solv}$ PAC $\Rightarrow W_\mathbb C$ (Thm 2.2). The converse is not
  expected: $T_\mathbb C(\mathbb Q)$ is far larger than $\mathbb Q^{\rm solv}$, since it contains $S_n$-fields in every degree.
- *Conditionally on RD unbounded*, its version over generic bases is false (Thm 2.4). So by `Wall-Arith.md` Thm 3 and the
  ladder, any proof of $W_\mathbb C$ must use number-field arithmetic. It is a **purely arithmetic node**, with no real
  geometry in it.

**Proposition 2.2 (first open case of $W_\mathbb C$).** Let $E\subseteq T_\mathbb C(\mathbb Q)$ be a number field and $f\in E[x]$.
- If $\deg f\le5$, all roots of $f$ lie in $T_\mathbb C(\mathbb Q)$.
- If $\deg f=6$ and the Galois group of $f$ over $E$ is solvable, $A_5$ or $S_5$ (acting transitively on 6 points as
  $\mathrm{PSL}_2(5)$, $\mathrm{PGL}_2(5)$), the same holds.

So $W_\mathbb C$ is equivalent to "every polynomial over $T_\mathbb C(\mathbb Q)$ splits there", and its **first open case is an
$A_6$ or $S_6$ sextic** over a number field in $T_\mathbb C(\mathbb Q)$.

*Proof.*
- **Degree $\le4$:** solvable, by (F1).
- **Degree 5:** Bring–Jerrard over $E$ with solvable auxiliaries.
  - The quadric surface $\{p_1=p_2=0\}\subset\mathbb P^4$ has lines over a solvable extension: a point over a quadratic
    extension, then the two lines in its tangent section over a further quadratic extension.
  - $p_3$ restricted to such a line is a binary cubic, so the line meets $V_f$ in points defined over a solvable extension.
  - The bad points of $V_f$ are finitely many (Lemma 1.2). Each lies on two lines of the quadric. The lines over solvable
    extensions are Zariski-dense in both rulings, so some such line avoids the bad points.
  - The resulting $y$ is a root of a quintic trinomial over a field in $T_\mathbb C(\mathbb Q)$, and $E(\alpha)=E(y)$.
- **Degree 6 with group $A_5$ or $S_5$:** the Galois closure is the splitting field of a quintic resolvent over $E$. This is
  the fixed field of a natural-action $S_4$, which exists because the abstract group $S_5$ has index-5 subgroups. That
  quintic splits in $T_\mathbb C(\mathbb Q)$ by the degree-5 case.
- **The other degree-6 groups:** the remaining transitive groups of degree 6 are solvable, and reducible sextics have
  factors of lower degree. $\square$

**Remark 2.3 (what the order-free first case looks like).** For an $S_6$ sextic $K/E$, a one-step Tschirnhaus solution is
a $T_\mathbb C$-point on the twist $V_K$ of the genus-49 curve $\Gamma_6$ (Lemma 1.2). The exceptional automorphism of $S_6$
does not lower the degree. Over the degree-10 field $F_{10}=E(\sigma_A\sigma_{A^c})$ of 3+3 partitions, $f$ splits into two
cubics after one square root. So $K\subseteq T_\mathbb C$ follows from $F_{10}\subseteq T_\mathbb C$. But $F_{10}$ is a
$\mathrm{P\Sigma L}_2(9)$-decic, and its trinomial realisations are points on a curve $X_H$ with $[S_{10}:\mathrm{P\Sigma L}_2(9)]=5040$
sheets over the $u$-line. So this is a restatement, not a reduction. **Break point of $W_\mathbb C$:** existence of
$T_\mathbb C(\mathbb Q)$-points on twists of $\Gamma_n$ for $n\ge6$, i.e. curves of genus $\ge49$ over number fields, with no
sign condition. The known existence theorems for points over infinite algebraic extensions are of the following kinds:
- PAC-by-compositum (Fehm);
- totally $S$-adic fields (Pop, Moret-Bailly, Green–Pop–Roquette);
- solvable points in low genus (Pál, genus $\le4$; Çiperiani–Wiles, genus 1).

All cited as in `L1.md`. None produces fields generated by trinomial towers. This is the order-free core of the wall, and
the ledger has no tool for it.

---

## 3. The real-descent half CRT `[proof-review]`

For $F\subseteq\mathbb R$ with $F=\mathcal T_M(F)$ (closed under real trinomial roots and $L$-steps), put
$$\mathrm{CRT}(F):\qquad F(i)\ \text{is closed under all complex roots of trinomials.}$$
Write $\mathrm{CRT}_n(F)$ for the same with trinomials of degree $n$ only.

**Lemma 3.1.** For such $F$ the following are equivalent:
1. $\mathrm{CRT}(F)$;
2. $T_\mathbb C(F)=F(i)$;
3. $T_\mathbb C(F)\cap\mathbb R=F$;
4. for every $a,b\in F(i)$ and every complex root $z$ of $x^n+ax+b$: $\operatorname{Re}z\in F$ and $\operatorname{Im}z\in F$.

*Proof.*
- (1)$\Leftrightarrow$(2): $F(i)\subseteq T_\mathbb C(F)$ by (F3), and (1) says $F(i)$ is closed.
- (2)$\Rightarrow$(3): $F(i)\cap\mathbb R=F$.
- (3)$\Rightarrow$(4): $T_\mathbb C(F)$ is conjugation-closed (F2), so $\operatorname{Re}z=(z+\bar z)/2\in T_\mathbb C(F)\cap\mathbb R$.
- (4)$\Rightarrow$(1): $z=\operatorname{Re}z+i\operatorname{Im}z\in F(i)$. $\square$

**Theorem C (factorisation of the wall).**
$$M=\mathbb R_{\rm alg}\iff W_\mathbb C\wedge\mathrm{CRT}(M).$$
The same holds for $M_8$ with $W^8_\mathbb C$ and $\mathrm{CRT}^8$ ($F(i)$ closed under complex roots of trinomials and of
degree-$\le8$ polynomials).

*Proof.*
- $T_\mathbb C(M)=T_\mathbb C(\mathbb Q)$, because $\mathbb Q\subseteq M\subseteq T_\mathbb C(\mathbb Q)$ (F3).
- ($\Rightarrow$) $W_\mathbb C$ is Theorem 2.1. Also $M(i)=\overline{\mathbb Q}$ is closed under everything.
- ($\Leftarrow$) By Lemma 3.1, $\mathbb R_{\rm alg}=\overline{\mathbb Q}\cap\mathbb R=T_\mathbb C(M)\cap\mathbb R=M$. $\square$

**Proposition 3.2 (status of CRT).**
1. $\mathrm{CRT}_n(F)$ holds for $n\le4$, for every $F=\mathcal T_M(F)$. A root $z$ of a quartic over $F(i)$ has solvable
   Galois closure over $F$, so $\operatorname{Re}z$ is a real root of a polynomial over $F$ with solvable group. That is an
   $L$-step.
2. $\mathrm{CRT}_5(F)\Rightarrow$ every totally real quintic over $F$ splits in $F$.

   *Proof:* Bring–Jerrard over $F(i)$ (Prop. 2.2) writes a root $\theta$ as an element of $F(i)(s,y)$. Here $s$ is a
   solvable auxiliary over $F(i)$, so its real and imaginary parts are $L$-steps, and $s\in F(i)$. And $y$ is a root of a
   quintic trinomial over $F(i)$, so $y\in F(i)$ by $\mathrm{CRT}_5$. Hence $\theta\in F(i)\cap\mathbb R=F$.

   So $\mathrm{CRT}_5(M)$ contains the first open case of MO 518307. Bring–Jerrard needs $p_2=0$, which is impossible over a
   real field for a totally real quintic (`real-points` (R1)). CRT says that passing through $F(i)$ costs nothing.
3. **$\mathrm{CRT}_5$ is not just "$F$ has no quintic extension".** $\mathrm{CRT}_5(F)$ says $F(i)$ has no quintic extension.
   - Let $K=F(i)(z)$ be a quintic extension, with $z$ a root of a quintic not defined over $F$.
   - Its Galois closure over $F$ generically has group $S_5\wr C_2$, with complex conjugation swapping the two factors.
   - $S_5\wr C_2$ has **no subgroup of index 5**. Let $\varphi$ be a transitive action on 5 points. On $A_5\times A_5$ its
     image is a quotient of $A_5\times A_5$ inside $S_5$, so it kills one factor. By swap-conjugacy it kills the other, so the
     image is a quotient of $(C_2\times C_2)\rtimes C_2$, which is not transitive on 5 points.
   - So such $K$ produces no quintic extension of $F$. The Galois-theoretic implication from "totally real quintics split
     in $F$" to $\mathrm{CRT}_5(F)$ fails.
   - In degree terms, $\mathrm{CRT}_5(M)$ is a statement about the decics $N_{M(i)/M}(h)$ with no real root. Equivalently, it is
     about $\operatorname{Re}z$, which is a root of a degree-25 polynomial with exactly 5 real roots, in the product action of
     $S_5\wr C_2$.
4. **CRT is not RD-excluded at any base** (an observation about the known exclusion theorems, not a theorem that no
   exclusion exists).
   - Over $F=\mathcal T_M(F_0(c^0))$ with $c^0$ generic, CRT asserts nothing about algebraic closure: $T_\mathbb C(F)=F(i)$ may be
     far from $\overline F$.
   - The complexification of $\operatorname{Re}z=(z(\alpha,\beta)+z(\bar\alpha,\bar\beta))/2$, with $(\alpha,\bar\alpha)$ and $(\beta,\bar\beta)$ made
     independent, is a sum of two trinomial roots, which has RD $\le1$.
   - So neither Theorem 1 of `Wall-Arith.md` nor Theorem E of `Wall-Ladder.md` gives an RD consequence of CRT at generic
     bases.
   - **CRT is the first node on the map since `Wall-Ladder.md` that the ladder does not exclude.**
5. **CRT and N1.**
   - By (2), base-agnostic $\mathrm{CRT}_5$ (i.e. $\mathrm{CRT}_5(\mathcal T_M(\mathbb R_{\rm alg}(c^0)))$) implies $\neg\mathbf{N1}_5$.
   - Contrapositive: **if N1 holds at $n=5$, CRT fails over generic bases**. Then the real half also needs arithmetic.
   - If CRT holds base-agnostically, all the arithmetic of the wall sits in $W_\mathbb C$, and (Cor. 3.3)
     $\mathbb Q^{\rm solv}$ PAC $\Rightarrow M=\mathbb R_{\rm alg}$.

6. **CRT already has content for real trinomials.** Take $x^n+ax+b$ with $a,b\in F$. Its real roots (at most 3) lie in
   $F$. The cofactor has degree $n-r\ge n-3$ and no real roots, and CRT asks that its roots lie in $F(i)$.
   - For $n\le5$ the cofactor has degree $\le4$ (an odd $n$ has $r\ge1$), and this is automatic.
   - From $n=6$ on it is not: $x^6+ax+b$ with no real root, or $x^7+ax+b$ with one real root, leaves a sextic cofactor. So the real-descent half is not about
   complex *coefficients*. It is about complex *roots*, already for real data.

**Corollary 3.3 (dichotomy).** Exactly one of the following holds.
- **(a) CRT holds for every field $F=\mathcal T_M(F)\subseteq\mathbb R$.** Then:
  - the wall for $M$ is equivalent to the order-free arithmetic statement $W_\mathbb C$;
  - $\mathbb Q^{\rm solv}$ PAC $\Rightarrow M=\mathbb R_{\rm alg}$, which is the conclusion the F(i)-PAC spin-off wanted;
  - $\mathbf{N1}_5$ fails, so there is a uniform local real-trinomial construction of totally real quintics.
- **(b) CRT fails for some such $F$.** Then no base-agnostic proof of CRT exists. A proof of $\mathrm{CRT}(M)$ must use the
  arithmetic of $M$, as $W_\mathbb C$ must.

*Proof.* (a): by Theorem C, with Theorem 2.2 and Prop. 3.2(5). (b) is the definition of base-agnostic. $\square$

---

## 4. Consequences for the disproof side (`PLAN-wall.md` §3 C) `[proof-review]`

**Corollary 4.1 (order-free obstructions are expensive).** Suppose an argument shows $\alpha\notin M$ for some
$\alpha\in\mathbb R_{\rm alg}$, and the same argument shows $\alpha\notin T_\mathbb C(\mathbb Q)$. That is, the obstruction never uses that
$M$'s steps take *real* roots. Then $\mathbb Q^{\rm solv}$ is not PAC, which answers Fried–Jarden Problem 10.16(a)
negatively (Thm 2.2).

So, assuming the standard expectation that $\mathbb Q^{\rm solv}$ is PAC, **every disproof of the wall for $M$ must refute
$\mathrm{CRT}(M)$**. Concretely, it must give $a,b\in M(i)$ and a complex root $z$ of $x^n+ax+b$ with $\operatorname{Re}z\notin M$.

This complements S98 (soft real invariants are void on fields containing $L$). Order-free invariants are not void a priori.
For example, the MO 214693 wild-inertia bound is a genuine local invariant of *bounded-round* complex closures. But any such
invariant that survived unboundedly many rounds would refute $\mathbb Q^{\rm solv}$ PAC.

**Remark 4.2 (where an obstruction can live).** For $\mathrm{CRT}_5(M)$ the Isaacs reduction (`Wall-Arith.md` §5) has nothing
to work with:
- the degree-10 polynomial $g=h\bar h$ has no real roots;
- $\operatorname{Re}z$ has 5 real conjugates out of 25, and its Galois closure is not real.

So no "totally real subfield" condition appears at the first step where $g$ acquires a quadratic factor over a real tower
field. The totally real obstruction re-enters only through the Bring composition of Prop. 3.2(2). An obstruction to
$\mathrm{CRT}_5$ must therefore see the composite "Bring, then descend", and not just one step. This is the precise form of
the break point on the real side.

---

## 5. What changes on the wall map

| Node | Before | After |
| --- | --- | --- |
| Wall for $M$ (resp. $M_8$) | equivalent forms PRC, (MS-2), (MS-C), ... | additionally $\iff W_\mathbb C\wedge\mathrm{CRT}(M)$ (Thm C): an order-free factor and a real-descent factor |
| **$W_\mathbb C$** (new) | implicit ("complex analogue", `Wall-L1.md` §4.1, left open) | necessary for the wall; implied by $\mathbb Q^{\rm solv}$ PAC; $\iff\mathbb Q^{\rm tr}\subseteq T_\mathbb C(\mathbb Q)$; RD-excluded over generic bases (conditionally), so purely arithmetic; first open case $A_6/S_6$ sextics (Prop. 2.2). Degree $\le5$ and $A_5/S_5$ sextics are in |
| **CRT** (new) | — | single-step closure property of $F(i)$; holds in degree $\le4$; $\mathrm{CRT}_5\Rightarrow$ totally real quintics split, and is strictly finer Galois-theoretically ($S_5\wr C_2$); **not RD-excluded**; base-agnostic $\mathrm{CRT}_5\Rightarrow\neg\mathbf N1_5$ |
| N1 | open, reduced to N1-key | N1$_5$ $\Rightarrow$ CRT fails over generic bases, so the real half is arithmetic too. $\neg$N1 is necessary for the dichotomy branch (a) |
| Disproof side | soft invariants void (S98); RD void on number fields | order-free obstructions would refute $\mathbb Q^{\rm solv}$ PAC (Cor. 4.1). Under that standard expectation, a disproof must refute $\mathrm{CRT}(M)$ |
| `Wall-Ladder.md` "no geometric node left" | stated | refined: no *completeness* node is geometric, but CRT, a *relative* closure node, is not excluded by RD or the ladder. Its base-agnostic truth is equivalent to the dichotomy branch (a) |
| F(i)-PAC spin-off (`Triage-Fi-PAC.md`) | same wall | CRT$(F)$ + $F(i)$ PAC $\Rightarrow F$ real closed (Thm 1). So base-agnostic CRT answers the spin-off |

**Net effect.** The wall for $M$ is the conjunction of two statements of different kinds.
- $W_\mathbb C$ carries all of the order-free arithmetic. It is implied by a standard conjecture and believed true, but no tool
  touches it. It starts at $A_6/S_6$ sextics.
- CRT carries all of the ordering. It is a single-step closure statement with no RD obstruction, and it starts at complex
  quintics (degree-25 real parts with 5 real conjugates).

N1 decides whether CRT can be proved without arithmetic.

**What this does not do.** It proves no new membership in $M$, and it settles neither factor. Theorem C is formal. The
content is in the status of each factor: Thm 2.2–2.4, Prop. 3.2(3)–(5), Cor. 4.1.

## 6. Next

1. **$\mathrm{CRT}_5$ over a generic real closed base, attempted directly.** Given $a,b\in F(i)$ with $F$ real closed of
   tr.deg 4 over $\mathbb Q$ (generic $\alpha,\beta$), is $\operatorname{Re}z$ in $\mathcal T_M(\mathbb Q(\operatorname{Re}\alpha,\operatorname{Im}\alpha,\operatorname{Re}\beta,\operatorname{Im}\beta))$?
   - This is N1 at $n=5$, in a form whose first step has no Isaacs obstruction (Remark 4.2).
   - A proof gives branch (a)'s first instance. A real obstruction is N1$_5$, unconditionally.
   - It is uniform: one statement about all complex quintics.
2. **Outreach (Jason's call).** "Let $T$ be the smallest subfield of $\mathbb C$ closed under all roots of all trinomials
   $x^n+ax+b$ over it. Is $T=\overline{\mathbb Q}$? Equivalently, is $T$ PAC? (It is if $\mathbb Q^{\rm solv}$ is PAC; one round is not
   enough, by MO 214693.)" This is the order-free half of MO 518307, stated without orderings. It is a natural iterated
   version of MO 214693.
3. Do not test sextics or quintics numerically. Do not search for towers of particular fields.

## Not checked / caveats

- Cited, not re-derived: Fried–Jarden Cor. 11.2.5; Pop ($\mathbb Q^{\rm tr}$ PRC); Prestel (PRC $\Rightarrow K(i)$ PAC);
  Farb–Wolfson RD facts; that $\mathbb Q^{\rm solv}$ PAC is open (Fried–Jarden Problem 10.16(a), as in `L1.md`, `SUMMARY.md`).
- Lemma 1.1 uses that the generic trinomial has monodromy $S_n$ over $\mathbb C(u)$. This is classical (a primitive group
  containing a transposition).
- Prop. 2.2's degree-5 case is the classical Bring–Jerrard reduction. The density of solvable lines in both rulings is
  asserted, not written out.
- The list of transitive groups of degree 6 (only $A_5,S_5,A_6,S_6$ nonsolvable) is standard. It was not re-checked by GAP.
- Prop. 3.2(3) shows only that the group-theoretic route from "no quintic extensions of $F$" to $\mathrm{CRT}_5(F)$ fails. It
  does not exhibit a field $F=\mathcal T_M(F)$ with one property and not the other.
- "Exactly one of the following holds" in Cor. 3.3 is a tautology. The content is in what each branch implies.
