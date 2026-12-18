# Wall-Ladder: one-variable completeness is RD-strength (the transcendence-degree ladder)

2026-12-18, Claude Code (Opus 5.5). This session follows `Wall-Arith.md` §§3.2 and 6. It is write-first: paper proofs only.
No computation was run, because every statement below is about a whole class of fields or proofs. Tags are given per
statement.

**Relevance gate (AGENTS §5).**
- (i) *Uniform statement.* `Wall-Arith.md` §3.2 says: "The one-variable nodes of `Wall-L1.md` ($A_\mathbb C$, $A_\mathbb R$,
  **H**$(F)$) are untouched" by the RD meta-wall, because their transcendence degree is 1. These nodes are statements
  about *all* curves, or all algebraic power series, over a constant field. PLAN-wall A2 and A3 and Wall-A5 C1 rest on them.
  The question is whether that "untouched" verdict is right.
- (ii) *Outcomes.*
  - If the verdict is right, A2, A3 and **H** remain geometric routes, the only ones that the RD obstruction misses.
  - If it is wrong, they are RD-strength or arithmetic, and the map has no geometric node left.
- **Outcome: wrong.** Theorem E below shows that the one-variable nodes with *arbitrary* constants
  ($A_\mathbb C(\mathbb C)$, **H**$(\mathbb R)$, $A_\omega(\mathbb R)$, principle (TH)) each imply $\mathrm{RD}(n)\le1$ for every $n$. The
  reason is that a field of constants with transcendence degree $j$ turns one variable into $j+1$ variables.
  - The versions with algebraic constants ($A_\mathbb C(\overline{\mathbb Q})$, **H**$(\mathbb R_{\rm alg})$, **H**$(M)$) sit at the
    bottom rung of a ladder. Conditionally, some rung of that ladder below $n_0$ fails, so any proof of one of them must use
    the fact that the constants are algebraic.
  - Theorem L gives the real form: the wall over a generic base of dimension $n$ is *equivalent* to the wall plus $n$
    one-variable statements.

Notation is as in `Wall-Arith.md` §0 and `Wall-L1.md` §0. A **step class** $\mathcal S$ is one of the following:
- trinomials $x^n+ax+b$ (with $a=0$ allowed, so radicals are included);
- trinomials together with all polynomials of degree $\le8$;
- either of these together with polynomials whose Galois group over the current field is solvable (the $L$-steps of $\mathcal T_M$).

Every step polynomial is defined over $\mathbb Q$ as a *family*, so the class makes sense over any base field. Write
$\rho(\mathcal S)$ for the largest resolvent degree of a single step: $\rho=1$ without octics and $\rho\le4$ with them
(`Wall-Arith.md` Cor. 2). $n_0(\mathcal S)$ is the least $n$ with $\mathrm{RD}(n)>\rho(\mathcal S)$, if one exists
(`Wall-Arith.md` Thm 3).

---

## 1. The complex ladder `[proof-review]`

For an algebraically closed field $K$ of characteristic 0, let $T^\mathcal S_\mathbb C(K(t))$ be the closure of $K(t)$, inside a
fixed algebraic closure, under *all* roots of $\mathcal S$-polynomials over the current field. Put
$$A_\mathcal S(K):\qquad T^\mathcal S_\mathbb C(K(t))\ \text{is algebraically closed.}$$
PLAN-wall A2 is $A_\mathcal S(\mathbb C)$ for trinomials. `Wall-L1.md` Prop. H2 shows that $A(\mathbb C)$ holds iff every complex
algebraic power series lies in $T_\mathbb C$.

**Lemma 1.1 (invariance and monotonicity).**
- (a) $A_\mathcal S(K)$ depends only on the isomorphism class of $K$. By Steinitz, that means it depends only on
  $\operatorname{trdeg}_\mathbb QK$.
- (b) If $K\subseteq K'$ are algebraically closed, then $A_\mathcal S(K')\Rightarrow A_\mathcal S(K)$.

*Proof.*
- (a) An isomorphism $K\to K'$ extends to $K(t)\to K'(t)$ with $t\mapsto t$, and to the algebraic closures. It carries
  $\mathcal S$-polynomials to $\mathcal S$-polynomials, because the families are defined over $\mathbb Q$. So it carries one
  closure onto the other.
- (b) Let $g\in K(t)[x]$ be irreducible. By $A_\mathcal S(K')$, $g$ has a root in a tower
  $K'(t)=E_0\subset\dots\subset E_m$, where $E_j=E_{j-1}(x_j)$ and $x_j$ is a root of an $\mathcal S$-polynomial $p_j$.
  - Write the coefficients of $p_j$ as polynomials in $x_1,\dots,x_{j-1}$ over $K'(t)$. Write the root as
    $y=Y(x_1,\dots,x_m)$. Collect the finitely many constants in $K'$ that occur. They generate a finitely generated
    $K$-algebra $R\subseteq K'$.
  - *Spread out.* There is $h\in R[t]\setminus\{0\}$ such that, over $R[t,1/h]$, the following hold:
    - the monic algebra $A=R[t,1/h][x_1,\dots,x_m]/(p_1,\dots,p_m)$ is free of rank $\prod\deg p_j$;
    - $g(Y)\in\mathfrak p$ for the prime $\mathfrak p$ cut out by the given embedding;
    - the solvable-step witnesses (Remark 1.3) hold as identities.
  - *Specialise.* Choose a $K$-point $R\to K$ at which $h\not\equiv0$. It exists because $K$ is algebraically closed
    (Nullstellensatz). Then $A\otimes K(t)$ is a nonzero free $K(t)$-algebra in which $g(\bar Y)$ lies in a prime.
  - A residue field of a successive monic quotient by $\mathcal S$-polynomials is a tower of $\mathcal S$-root extensions of
    $K(t)$. So $g$ has a root in $T^\mathcal S_\mathbb C(K(t))$. $\square$

**Theorem 1.2 (step-up).** Let $K$ be algebraically closed, $c_1,c_2,\dots$ algebraically independent over $K$, and
$K_j=\overline{K(c_1,\dots,c_j)}$. If $A_\mathcal S(K_0),\dots,A_\mathcal S(K_{n-1})$ all hold, then
$T^\mathcal S_\mathbb C(K(c_1,\dots,c_n))=K_n$.

*Proof.* Induction on $j$; the case $j=0$ is trivial. Suppose $T^\mathcal S_\mathbb C(K(c_{\le j}))=K_j$.
- By monotonicity of closures, $K_j\subseteq T^\mathcal S_\mathbb C(K(c_{\le j+1}))$.
- Hence $T^\mathcal S_\mathbb C(K_j(c_{j+1}))\subseteq T^\mathcal S_\mathbb C(K(c_{\le j+1}))$.
- $c_{j+1}$ is transcendental over $K_j$, so $K_j(c_{j+1})\cong K_j(t)$. The left side is therefore algebraically closed by
  $A_\mathcal S(K_j)$.
- A subfield of $\overline{K(c_{\le j+1})}$ that contains $K(c_{\le j+1})$ and an algebraically closed field containing
  $K(c_{\le j+1})$ is $K_{j+1}$. $\square$

**Theorem E (one-variable completeness is RD-strength).**
1. $A_\mathcal S(\mathbb C)\ \Rightarrow\ \mathrm{RD}(n)\le\rho(\mathcal S)$ for all $n$. For trinomials, this gives $\mathrm{RD}\equiv1$.
2. More precisely, with $K=\overline{\mathbb Q}$ and $K_j=\overline{\mathbb Q(c_1,\dots,c_j)}$:
   $$A_\mathcal S(K_0)\wedge\dots\wedge A_\mathcal S(K_{n-1})\ \Rightarrow\ \mathrm{RD}(n)\le\rho(\mathcal S).$$
3. By Lemma 1.1(b), the rungs weaken as $j$ decreases: $A(K_{j+1})\Rightarrow A(K_j)$. Also $A(\mathbb C)\iff A(K_j)$ for all $j$,
   because a target has finitely many constants. *Conditionally on $n_0$ existing*, there is a threshold
   $j^*\le n_0-1$ such that $A_\mathcal S(K_j)$ holds for $j<j^*$ and fails for $j\ge j^*$. In particular
   $A_\mathcal S(\mathbb C)$ is false.

*Proof.*
- (1) Apply (2), or apply Theorem 1.2 with $K=\mathbb C$ directly: every $K_j\cong\mathbb C$, by Steinitz, since all have
  transcendence degree $2^{\aleph_0}$.
- (2) By Theorem 1.2, the root $\theta$ of the generic degree-$n$ polynomial over $\overline{\mathbb Q}(c_1,\dots,c_n)$ lies in a
  finite tower of $\mathcal S$-steps. After base change to $\mathbb C(c)$ this is a tower over $\mathbb C(c)$. RD of a
  subextension is at most RD of the tower, which is at most the maximum over its steps (Farb–Wolfson, as used in
  `Wall-Arith.md` Cor. 2). Each step has RD at most $\rho$.
- (3) The monotonicity is Lemma 1.1(b). The threshold is then the contrapositive of (2) at $n=n_0$. $\square$

**Remark 1.3 (solvable steps).** "The Galois group of $p$ over $E$ is contained in $G$" is witnessed by a root in $E$ of the
$G$-resolvent of $p$, after a Tschirnhaus transformation that makes the resolvent squarefree. The witness is an element of
bounded shape, so it spreads out and specialises like the other identities. Only (1.1b) uses this. Theorem 1.2 and
Theorem E(1) do not.

---

## 2. The real nodes reduce to the complex ladder `[proof-review]`

**Proposition 2.1.** Let $R$ be real closed and $C=R(i)$. Then $\mathbf H(R)\Rightarrow A_\mathcal S(C)$. Here $\mathbf H(R)$ means
that $T_{0^+}(R(t))$ is real closed, i.e. every real algebraic power series over $R$ is reachable (`Wall-L1.md` H1), with
the same step class $\mathcal S$ used for real roots.

*Proof.*
- By `Wall-L1.md` H2 (whose proof works verbatim over any algebraically closed $C$), it suffices that every algebraic power
  series $Z=\sum z_kt^k\in C[[t]]$ lies in $T_\mathbb C:=T^\mathcal S_\mathbb C(C(t))$.
- Let $\bar Z=\sum\bar z_kt^k$, where the bar is the automorphism of $C/R$. It is algebraic over $C(t)$: apply the bar to a
  polynomial that $Z$ satisfies.
- So $Y_1=(Z+\bar Z)/2$ and $Y_2=(Z-\bar Z)/(2i)$ are algebraic power series with coefficients in $R$, that is, elements of
  $R(t)^h$.
- By $\mathbf H(R)$, $Y_1,Y_2\in T_{0^+}(R(t))\subseteq T_\mathbb C$. A real root of an $\mathcal S$-polynomial is a root.
- $i\in T_\mathbb C$, as a root of $x^2+1$. Hence $Z=Y_1+iY_2\in T_\mathbb C$. $\square$

**Corollary 2.2.**
- $\mathbf H(\mathbb R)\Rightarrow A(\mathbb C)\Rightarrow\mathrm{RD}\equiv1$, and the same with octics, giving $\le4$.
- $A_\omega(\mathbb R)$ ("$T_{0^+}(\mathbb R(t))$ real closed") is $\mathbf H(\mathbb R)$, so it has the same consequence.
- Principle **(TH)** of `Wall-L1.md` §4.1 ("a valued field of residue characteristic 0, closed under all roots of trinomials,
  is henselian") applied to $T_\mathbb C(\mathbb C(t))$ at $t=0$ gives $A(\mathbb C)$ by H2. So (TH) also implies
  $\mathrm{RD}\equiv1$.
- *Conditionally on $n_0$ existing,* all of these are **false**.

With $R_j$ the real closure of $\mathbb Q(c_1,\dots,c_j)$ in $\mathbb R$ ($c$ generic), $R_j(i)\cong K_j$. So
$\mathbf H(R_0)\wedge\dots\wedge\mathbf H(R_{n-1})\Rightarrow\mathrm{RD}(n)\le\rho$. Here $R_0=\mathbb R_{\rm alg}$. Conditionally, some
$\mathbf H(R_j)$ with $j\le n_0-1$ fails.

---

## 3. The real ladder: the wall over a generic base equals the wall plus one-variable rungs `[proof-review]`

Fix an infinite sequence $c^0=(c^0_1,c^0_2,\dots)$ of reals, algebraically independent over $\mathbb Q$. Let $R_j\subset\mathbb R$ be
the real closure of $\mathbb Q(c^0_{\le j})$, and $\mathcal T$ a real closure class as in `Wall-Arith.md` §0. Define:
- $W^{(j)}$: $\mathcal T(\mathbb Q(c^0_{\le j}))=R_j$. Here $W^{(0)}$ is the wall: $\mathcal T_M(\mathbb Q)=M$, and
  $\mathcal T_{M_8}(\mathbb Q)=M_8$.
- $A^{(j)}$: $\mathcal T(R_j(c^0_{j+1}))$ is real closed. This is the one-variable wall over the archimedean real closed field
  $R_j$, at the transcendental point $c^0_{j+1}$ (an ordering of kind (a) in `Wall-L1.md` §0).

To quantify over every generic sequence, read each statement as "for all such $c^0$". Nothing below depends on that
choice.

**Lemma 3.1.** If $W^{(j)}$ holds, then $\mathcal T(\mathbb Q(c^0_{\le j+1}))=\mathcal T(R_j(c^0_{j+1}))$.

*Proof.* $R_j=\mathcal T(\mathbb Q(c^0_{\le j}))\subseteq\mathcal T(\mathbb Q(c^0_{\le j+1}))$, so $\supseteq$ holds. The base inclusion
gives $\subseteq$. $\square$

**Theorem L (ladder).** For every $n\ge0$,
$$W^{(n)}\iff W^{(0)}\wedge A^{(0)}\wedge A^{(1)}\wedge\dots\wedge A^{(n-1)}.$$
Hence, by `Wall-Arith.md` Thm 3(1), $W^{(0)}\wedge A^{(0)}\wedge\dots\wedge A^{(n-1)}\Rightarrow\mathrm{RD}(n)\le\rho$.

*Proof.* It suffices to show $W^{(j+1)}\iff W^{(j)}\wedge A^{(j)}$.
- ($\Leftarrow$) Lemma 3.1.
- ($\Rightarrow$, part $A^{(j)}$) $\mathcal T(R_j(c^0_{j+1}))\supseteq\mathcal T(\mathbb Q(c^0_{\le j+1}))=R_{j+1}$. The field
  $R_{j+1}$ is real closed and algebraic over the base, so the two are equal.
- ($\Rightarrow$, part $W^{(j)}$) Let $\zeta\in R_j$. By $W^{(j+1)}$, $\zeta\in\mathcal T(k(c^0_{j+1}))$ with $k=\mathbb Q(c^0_{\le j})$.
  - The proof of `Wall-Arith.md` Thm 1 needs only that $c^0_{j+1}$ is transcendental over $k$, not that $k$ is algebraic. So
    it gives a real tower over $k(t)$, valid on an interval $I\ni c^0_{j+1}$, whose last entry corresponds to $\zeta$.
  - That entry is constant, equal to $\zeta$: it is a root of the minimal polynomial of $\zeta$ over $k$, and it is continuous.
  - `Wall-L1.md` Thm A, with $F=\mathcal T(k)$, at a rational $\tau\in I$, gives $\zeta\in\mathcal T(k)$.
  - For solvable steps, Lemma B needs one more line: the residue extensions of a solvable step are subquotients of a
    solvable group, hence solvable, and real. This is *unchecked in detail*. For trinomial and degree-$\le8$ classes,
    Thm A applies as written. $\square$

**Proposition 3.2 (kind (b) gives kind (a)).** Let $R\subseteq R'\subset\mathbb R$ be real closed, and $\tau\in R'$
transcendental over $R$. Then $\mathbf H(R')\Rightarrow\mathcal T(R(\tau))$ is real closed. The step class here is trinomials,
optionally with octics; with solvable steps, add witnessed resolvents as in Remark 1.3. In particular,
$\mathbf H(R_{j+1})\Rightarrow A^{(j)}$.

*Proof.*
- **The target.** Let $\zeta\in\mathbb R$ be algebraic over $R(\tau)$, with minimal polynomial $F(\tau,x)$, $F\in R[t,x]$. The
  real zeros of $\operatorname{disc}_xF$ lie in $R$, and $\tau\notin R$. So on an interval $N\ni\tau$ with endpoints in $R$,
  $\zeta=y(\tau)$, where $y$ is "the $k$-th real root of $F(t,\cdot)$", an analytic function on $N$.
- **A tower over $R'$.** Translate $x=t-\tau$; this is allowed because $\tau\in R'$. Then $y(\tau+x)\in R'(x)^h$. By
  $\mathbf H(R')$ there is a real tower over $R'(t)$ of some shape $\sigma$, valid on $(\tau,\tau+\delta)$ and ending in $y$.
  - Shrink the interval so that every step is a simple root throughout. Then "valid on $(s,s+\varepsilon)$ and ending in $y$"
    is a first-order condition in $(b,s,\varepsilon)$, where $b$ are the tower's constants, with parameters in $R$.
- **The definable set.** Let $S_\sigma=\{s\in N:\exists b,\exists\varepsilon>0\ \text{valid}\}$. It is semialgebraic over $R$, and
  $\tau\in S_\sigma$.
  - $\tau\notin R=\operatorname{dcl}(R)$, so $\tau$ lies in an open cell $(p,q)\subseteq S_\sigma$ with $p,q\in R$.
  - On that cell, $\varepsilon^*(s)=\sup\{\varepsilon\le1:\exists b\ \text{valid}\}$ is $R$-definable and positive. By cell
    decomposition it is continuous at $\tau$.
- **Choosing $s$ and $\varepsilon$ in $R$.** $R\supseteq\mathbb Q$ is dense in $\mathbb R$, so we can choose $s\in R$ with $s<\tau$
  and $\tau-s<\varepsilon^*(s)$, and then $\varepsilon\in R$ with $\tau-s<\varepsilon<\varepsilon^*(s)$ achievable. Validity is
  downward closed in $\varepsilon$, which makes such $\varepsilon$ achievable.
- **Descent.** By Tarski ($R\preccurlyeq R'$), the sentence "$\exists b$: valid on $(s,s+\varepsilon)$" holds in $R$. Its witness
  $b\in R^r$ gives a tower in $\mathbb R$ valid on $(s,s+\varepsilon)\ni\tau$, with constants in $R$.
- **Evaluation.** The tower's elements are algebraic over $R(t)$ and analytic at the transcendental point $\tau$. So
  evaluation at $\tau$ is a field embedding (`Wall-Arith.md` Thm 1, converse). Hence $\zeta=y(\tau)\in\mathcal T(R(\tau))$. $\square$

**Corollary 3.3.**
1. *Conditionally on $n_0$ existing, if the wall holds,* some rung $A^{(j)}$ with $j\le n_0-1$ fails. That is, there is an
   archimedean real closed field $R$ of transcendence degree $j<n_0$ over $\mathbb Q$, and a transcendental $\tau$, such that
   $\mathcal T(R(\tau))$ is not real closed. Hence $\mathbf H(R_{j+1})$ fails (Prop. 3.2).
2. **N1 lives in one variable.** Put the generic totally real quintic in normal form $x^5-x^3+bx^2+cx+d$. The steps are a
   translation and a real square root scaling; $p_2>0$ makes the square root real. The image of a generic point is
   generic in $(b,c,d)$. So, with base $F_0=\mathbb R_{\rm alg}$, where the bottom rung is trivial:
   $$\neg\mathbf{N1}_5\ \Longleftarrow\ A^{(0)}_{\mathbb R_{\rm alg}}\wedge A^{(1)}_{\mathbb R_{\rm alg}}\wedge A^{(2)}_{\mathbb R_{\rm alg}},$$
   where $A^{(j)}_{\mathbb R_{\rm alg}}$ is $A^{(j)}$ with $R_j=$ the real closure of $\mathbb R_{\rm alg}(c^0_{\le j})$.
   - Contrapositive: if N1 holds, the one-variable wall fails over some archimedean real closed field of transcendence
     degree $\le2$.
   - More finely, by Lemma 3.1 with base $\mathbb R_{\rm alg}$: either a rung $j\le1$ fails, or N1's root fails already
     as a **one-variable pencil** $t\mapsto$ root of $x^5-x^3+b^0x^2+c^0x+t$ over $R_2$. This is `Wall-L1.md` A3 (a
     totally real quintic pencil), but with transcendental constants $b^0,c^0$ and at a transcendental point.

---

## 4. What changes on the wall map

| Node | Before | After |
| --- | --- | --- |
| A2, $A_\mathbb C(\mathbb C)$ (PLAN-wall §3) | "geometric shadow", neither implied by the wall nor implying it; the first test was the Belyi-compatible GAP check | $\Rightarrow\mathrm{RD}\equiv1$ (Thm E). **Off-limits as a route, and false conditionally.** Only the bottom rung $A_\mathbb C(\overline{\mathbb Q})$ is open without conditions, and any proof of it must use $\overline{\mathbb Q}$ (Thm E(3)). Belyi (dessins, PLAN §1.2) is the natural such input |
| A3 / **H**, $A_\omega$ over $\mathbb R$ | open, "untouched by RD" (`Wall-Arith.md` §3.2) | **H**$(\mathbb R)\Rightarrow\mathrm{RD}\equiv1$ (Cor. 2.2), false conditionally. **H**$(\mathbb R_{\rm alg})$ and **H**$(M)$ are the bottom rung; a proof must fail for some $R_j$, $j<n_0$ (conditionally), so it must use that the constants are algebraic |
| Wall-A5 C1 ("over real closed constants radius follows from **H**$(\mathbb R)$") | a route to nonemptiness of data sets | the hypothesis is false conditionally. C1 remains a correct implication, but it gives nothing |
| (TH), `Wall-L1.md` §4.1 | "at least as strong as the complex analogue of MO 518307" | $\Rightarrow\mathrm{RD}\equiv1$; false conditionally |
| `Wall-Arith.md` §3.2 "one-variable nodes untouched" | stated | **corrected**: with arbitrary constants they are RD-strength; with algebraic constants they are bottom rungs of the ladder, and their proofs must be arithmetic |
| Wall over generic bases | $W^{(n)}\Rightarrow\mathrm{RD}(n)\le\rho$ (Thm 3) | $W^{(n)}\iff W^{(0)}\wedge A^{(0)}\wedge\dots\wedge A^{(n-1)}$ (Thm L); each rung is a one-variable statement over an archimedean real closed field |
| N1 | a tr.deg-5 statement, reduced to N1-key (decisive curves over function fields) | equivalently a one-variable statement: if N1 holds, a rung $A^{(j)}$ with $j\le2$ fails over $\mathbb R_{\rm alg}$-based constants (Cor. 3.3(2)) |

**Net effect.**
- After `Wall-Arith.md`, the map had two kinds of node left: arithmetic ones, and the one-variable "geometric" ones that RD
  could not see.
- This note removes the second kind. Every one-variable node is either RD-strength (arbitrary constants) or a bottom rung
  whose proof must use algebraic constants. So **every surviving route to the wall is arithmetic**, conditionally on RD
  unbounded. With the RD expectation, there is no geometric (constant-agnostic) shortcut, not even in one variable.
- The ladder also says *where* a base-agnostic argument breaks. It breaks at the first rung $A^{(j)}$ that fails. That is
  a one-variable statement over a real closed field of transcendence degree $j$.

**What this does not do.**
- It proves nothing unconditionally about $M$. Every exclusion is conditional on $\mathrm{RD}(n)>1$ for some $n$ (resp. $>4$),
  as in S101.3 and `Wall-Arith.md`.
- It does not touch the bottom rungs $A_\mathbb C(\overline{\mathbb Q})$, **H**$(\mathbb R_{\rm alg})$, or the wall $W^{(0)}$.
- Transcendental $P$ primitives are out of scope.

## 5. Next

1. **An unconditional version needs one failing rung.** By Cor. 3.3, an *unconditional* failure of a single rung $A^{(j)}$,
   or of the pencil statement over $R_2$, would make "arithmetic is necessary" unconditional at that level. This is a
   one-variable real problem: a real casus irreducibilis for trinomials over $R(t)$, with $R$ real closed. It is N1-key
   restated in one variable, where the decisive curves become curves over $R(t)$, i.e. fibred surfaces over a real curve.
2. **The arithmetic inventory now has a concrete first target.** What property of $\overline{\mathbb Q}$ could prove
   $A_\mathbb C(\overline{\mathbb Q})$ but must fail for $\overline{\mathbb Q(c)}$? Belyi is the obvious candidate. Every curve
   over $\overline{\mathbb Q}$ is a dessin, and trinomial steps are pullbacks of the tree dessins $T_n$ (PLAN §1.2). Under Thm
   E(3), the Belyi-compatible A2 test becomes the right test of the bottom rung, not of A2 as stated.
3. Do not test RD lower bounds numerically. Do not search for towers of particular quintics.

## Not checked / caveats

- Farb–Wolfson's "RD of a tower $\le$ the maximum over its steps", and "RD of a subextension $\le$ RD of the extension",
  are used as in `Wall-Arith.md` Cor. 2. $\mathrm{RD}(8)\le4$ is cited. None of these were re-derived.
- Theorem E(1) uses only Steinitz and Theorem 1.2. That is the robust core. Lemma 1.1(b) (spreading out and specialisation)
  is standard, but it is written as a sketch here.
- Prop. 2.1 uses `Wall-L1.md` H2 over an arbitrary algebraically closed $C$. Its proof is field-agnostic.
- Theorem L ($\Rightarrow$, part $W^{(j)}$) uses `Wall-L1.md` Thm A with a transcendental base $k$. Lemma B's proof does not
  use that $k$ is algebraic. For solvable steps, the Lemma B extension is unchecked in detail (see the proof).
- Prop. 3.2 uses o-minimal cell decomposition, and $\operatorname{dcl}(R)=R$ in RCF. The first-order form of "valid tower
  ending in $y$" follows `Wall-L1.md` §4.2 (A4 descent).
- Literature: one web search ("resolvent degree one variable algebraic functions over function field ... transcendence
  degree induction") found no source for Theorem E or the ladder. The Edens–Reichstein and Farb–Wolfson frameworks are the
  closest. The observation that a constant field of transcendence degree $j$ hides $j$ variables is elementary, and it may
  well be folklore in the RD literature.
