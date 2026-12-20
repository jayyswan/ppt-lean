# The general square certificate: the form surface $S_f$, certificates over all of $P$, and what curves cannot supply

2026-12-19 · Claude Code (Opus 5.5) · Front 4, offset line, `PLAN-wall.md` §0.3 (general certificate). Full $P$ only.
New proofs are **[proof-review]**. The one script is `scripts/WALL_certificate_window.py` (output `_out.txt`) **[exact]**.
No Lean. No per-family work: nothing here uses the Chebyshev families of Sweeps/Pairs/Generators.

## 0. Gate, summary, and what is new

**Relevance gate (AGENTS §5, PLAN-wall §0.3).**
- (i) *Uniform statement.* For every irreducible $f$ of degree $D\ge9$ with a real root $s\notin P$: does the square
  certificate of `Wall-Offset-Ampleness.md` exist, and from which classes of constructions?
- (ii) *Outcomes.* §2 answers §0.3's third bullet (larger field) affirmatively, for every $f$. §§3–4 are decided
  no-go theorems for named classes of certificate constructions, valid for **every** $f$ with group $\supseteq A_D$ (no
  family-specific step). §5 is an attempted proof of the wall by induction on $D$ that breaks at a stated, strictly smaller
  point. The only computation checks one inequality step of §4.

**Results.**
1. **Housekeeping** (§1): the three checks of `Wall-Dependent-Crossings.md` §9 pass after the interrupted session's patch.
2. **Theorem P** (§2): Lemma 2 of Ampleness already allows any base $F\subseteq P$ closed under positive square roots. We
   make the point-existence side match.
   - Over $F=P$ itself, $\deg_P(s)-2$ points of a surface $S_f$ with distinct positive definite forms give $s\in P$.
   - Over $\tilde E$, the largest Galois-stable field with real part in $P$ (it contains $\mathbb Q^{\rm solv}$ and grows
     with $P$), **one** point of $S_f$ suffices, if its form lies over a totally real field, is totally positive definite and
     has $\ge D-2$ conjugates. Compare degree $>3D-8$ in Theorem A.
3. **The form surface** $S_f=\{[w]\in\mathbb P(A):w^2\in\langle1,X,X^2\rangle\}$ (§3). It is a smooth complete intersection of
   $D-3$ quadrics in $\mathbb P^{D-1}$, with $K=\mathcal O(D-6)$: a dP4 for $D=5$, a K3 surface for $D=6$, of general type for
   $D\ge7$. Its only lines are the $2^{D-1}$ sign translates of $\ell_0=\mathbb P\langle1,X\rangle$, and they lie over the
   *degenerate* forms. Over any field on which the roots of $f$ still have group $\supseteq A_D$, every curve on $S_f$ is
   **sign-free** or **sign-stable** (Lemma 3.3).
4. **No-go theorems** (§4), for every $f$ with group $\supseteq A_D$ and $s\notin P$, over $\tilde E$ (hence over
   $\mathbb Q^{\rm solv}$):
   - **(G0)** For $D\ge9$, every curve on $S_f$ of geometric genus $\le1$ is $\ell_0$. For $D\ge8$, the same holds for
     genus 0. So no certificate comes in a rational or elliptic family.
   - **(L)** For $D\ge11$, every curve on $S_f$ of degree $<D$ is $\ell_0$. Hence no certificate comes from projecting a
     low-degree curve.
   - **(BDELU, over $\mathbb C$, any $f$)** Covering families of curves on $S_f$ have gonality $\ge D-4$. Dominant maps
     $S_f\dashrightarrow\mathbb P^2$ have degree $\ge D-4$.
5. **Curve induction** (§5). If every $S_f$, for $f$ over $P$, carried a $P$-curve of $P$-gonality $<D$ meeting the
   positive definite region in a real arc, then $P=\mathbb R_{\rm alg}$, by induction from degree 8. The obstructions above
   leave one class, which is the new break point **(CI$^\flat$)**: sign-free curves of degree $\ge D$ and genus
   $\ge1+D(D-8)/4$ whose gonality is $\le D-1$, rather than equal to their degree. For covering families the gonality must
   lie in $[D-4,D-1]$.

**What is not new.** Lemma 2 (the count of $n-2$ positive definite forms) and its use with nonnormal fields are in
Ampleness §2 and Pairs §§0–3. New here: the surface that parametrises single forms, its geometry, the larger-field point
theorem, the no-go theorems, and the induction attempt.

**Not done.** No certificate is constructed. No conditional corollary is added (§0.3 rule).

---

## 1. Housekeeping: `Wall-Dependent-Crossings.md` §9 rerun `[exact]`

On 2026-12-19 all three ran from `notes/algebraic/scripts`, with PARI/GP 64-bit run as `gp -f -q -s 128M`:
- `py -3 WALL_dependent_crossings.py` printed `Exact local, normalization, composition, width and group checks passed.`
  It reported the supports and composition degrees 81, 100, 144 for $n=9,10,12$.
- `WALL_dependent_crossings.gp` printed `All PARI checks passed.` Its witness primes match the §9 table exactly:
  $(13,149,29,109,83,1223)$, $(47,41,37,17,73,2789)$, $(131,13,59,59,3,2593)$. All roots are real, with 81/100/144 real
  leaves.
- `WALL_recover_crossing.gp` printed `All recognition checks passed.` (recovery for $(17,1),(19,2),(22,3)$, two-stage
  recovery, perturbation rejected).

The note's status is unchanged: `[proof-review]`, round counting, not on the wall map. Its checks are now verified.

## 2. Certificates over all of $P$, and over the largest Galois-stable field in $P$

Notation: $A=k[X]/f$ for a polynomial $f$ over a field $k\subseteq P$, $s$ a real root, and
$\Pi_2=\langle1,X,X^2\rangle\subset A$ ($D=\deg f\ge5$, so $X^2$ is reduced).
$$S_f=\{[w]\in\mathbb P(A):\ w^2\in\Pi_2\}.$$
A point $[w]$ with $w^2=a+bX+cX^2$, $c\ne0$, has the **form** $Q_w=X^2+(b/c)X+a/c$. Monic positive definite means
$Q=(X-p)^2+r$ with $p,r$ real and $r>0$.

**Theorem P.** *(a) Over $P$.* Let $n=[P(s):P]$. Suppose $S_f(P)$ has $n-2$ points whose forms are positive definite and
pairwise distinct. Then $s\in P$. (If $n\le8$ this holds anyway: `[Lean]` degree $\le8$ over $P$.)

*(b) Over $\tilde E$.* Let $f\in\mathbb Q[X]$ have degree $D$. Let $\tilde E$ be the largest subfield of $\bar{\mathbb Q}$ that is
Galois over $\mathbb Q$ with $\tilde E\cap\mathbb R\subseteq P$ (Lemma 2.1). Suppose $S_f$ has a point over $\tilde E$ whose
form $Q$ satisfies three conditions:
- its coefficients generate a totally real field $J$;
- $Q^\sigma$ is positive definite for every embedding $\sigma:J\to\mathbb R$;
- the conjugates $Q^\sigma$ are at least $D-2$ distinct forms.

Then every real root of $f$ is in $P$.

*Proof.* (a) Evaluate $w$ in the factor $P[X]/f_P\cong P(s)$ of $A\otimes P$, where $f_P$ is the minimal polynomial of $s$
over $P$. Its image $\bar w$ is nonzero: otherwise $f_P\mid cQ$, which is impossible because $\deg f_P=n\ge9>2$ in the only
open case. So $\bar w(s)^2=c\,Q(s)$ with $Q(s)>0$, hence $c>0$, $\sqrt c\in P$, and $Q(s)\in P(s)^{\times2}$. Lemma 2 of
Ampleness with $F=P$ (it assumes only that $F\subseteq P$ is closed under positive square roots) says that at most $n-3$
such forms exist when $s\notin P$.

(b) $\tilde E$ is quadratically closed, $i\in\tilde E$, and $\tilde L=\tilde E\cap\mathbb R\subseteq P$ is closed under positive
square roots (Lemma 2.1). For each $\sigma$ (extended to $\bar{\mathbb Q}$), $\sigma(w)\in A\otimes\tilde E$ and
$\sigma(w)^2=\sigma(c)Q^\sigma$, because $\tilde E$ is Galois over $\mathbb Q$ and $f$ is rational. Evaluate at $s$. Since
$\sigma(c)$ is a square in $\tilde E$, $Q^\sigma(s)$ is a square in $\tilde E(s)=\tilde L(s)(i)$. Since $Q^\sigma(s)>0$, it is
a square in $\tilde L(s)$ (compare imaginary parts). The coefficients of $Q^\sigma$ lie in $\sigma(J)\subseteq\tilde L$. Lemma 2
with $F=\tilde L$ and $n=[\tilde L(s):\tilde L]\le D$ then gives $s\in P$. $\square$

**Lemma 2.1 ($\tilde E$ exists).**
- *Compositum.* If $G_1,G_2$ are Galois over $\mathbb Q$ with real parts in $P$, then so is $G_1G_2$. First replace $G_j$ by
  $G_j(i)$. A real element of $G_j(i)$ is $a+ib$ with $a\in G_j$ real and $ib$ real. Then $(ib)^2=-b^2$ is a positive element
  of $G_j\cap\mathbb R\subseteq P$, so $ib\in P$. So $G_j(i)=R_j(i)$ with $R_j=G_j(i)\cap\mathbb R\subseteq P$. Now
  $G_1G_2=R_1R_2(i)$, whose real part is $R_1R_2\subseteq P$.
- *Union.* The union of all such fields is $\tilde E$.
- *Square roots.* The quadratic closure of $R(i)$, for $R$ real, is $R^{+}(i)$, where $R^{+}$ closes $R$ under positive
  square roots. Use $\sqrt{a+bi}=\sqrt{(|z|+a)/2}+i\,\mathrm{sgn}(b)\sqrt{(|z|-a)/2}$. The quadratic closure is also Galois.
  Maximality then gives quadratic closedness.

$\square$

**What $\tilde E$ contains.**
- It contains $\mathbb Q^{\rm solv}$, because $\mathbb Q^{\rm solv}\cap\mathbb R=L\subseteq P$, which is `[Lean]`.
- It contains the splitting field of every rational polynomial all of whose roots are real and in $P$. Examples: totally
  real polynomials of degree $\le8$, and every target that Theorem A or P has already closed.
- So it grows as $P$ is shown to be larger, and Theorem P(b) bootstraps.

**Lemma 2.2 (genericity).** If $f\in\mathbb Q[X]$ has group $\supseteq A_D$ and a real root $s\notin P$, then
$\mathrm{Gal}(N\tilde E/\tilde E)\supseteq A_D$, where $N$ is the splitting field.

*Proof.* $N\cap\tilde E$ is Galois over $\mathbb Q$, so it is $\mathbb Q$, $\mathbb Q(\sqrt{\operatorname{disc}})$ or $N$. In the last
case $s\in N\cap\mathbb R\subseteq P$. $\square$

**Remark 2.3 (comparison).** Theorem A needs one $z$ of degree $>3D-8$ with $(X-z)$ a square class modulo $f$. Theorem
P(b) needs one totally real, totally positive definite form with $\ge D-2$ conjugates. Neither implies the other. A nonreal
$z$ gives the form $(X-z)(X-\bar z)$, but its coefficient field need not be totally real. In both cases the open step is a
point, which no general construction yet supplies.

**Remark 2.4 (hyperelliptic reading, odd $D$).** This is a reformulation, recorded as a pointer to 2-descent tools. Let $D$
be odd, $H_f:y^2=f(x)$, $J_f$ its Jacobian, $P_z=(z,\sqrt{f(z)})$. Then $z\in\mathbb Q^{\rm solv}$ is an Ampleness
certificate iff $[P_z-\infty]\in2J_f(\mathbb Q(P_z))$.

*Proof.*
- The Theorem C proof (index-2 subgroups of $S\times A_{D-1}$; $A_{D-1}$ has none) reduces squareness of $s-z$ over
  $\mathbb Q^{\rm solv}$ to squareness of $(-1)^Df(z)(s-z)$ in $J(s)$, where $J=\mathbb Q(z)$.
- Over $J'=J(\sqrt{f(z)})$, that is $z-s\in J'(s)^{\times2}$ (a two-line norm argument).
- Finally use injectivity of the $x-T$ map $J_f(J')/2\to J'(s)^\times/\square$ in odd degree.

## 3. Geometry of the form surface `[proof-review]`

Work over $\bar{\mathbb Q}$ with the roots $\alpha_1,\dots,\alpha_D$ distinct (any field of characteristic 0). In split
coordinates $w_j=w(\alpha_j)$:
$$S_f=\{w_j^2=Q(\alpha_j)\ (1\le j\le D)\ \text{for some }Q\in\Pi_2\}.$$
Put $\pi:S_f\to\mathbb P(\Pi_2)=\mathbb P^2$, $[w]\mapsto[w^2]$. The linear forms $\ell_j(Q)=Q(\alpha_j)$ cut out lines $\ell_j$.
Each $\ell_j$ is tangent to the conic $\Delta=\{b^2=4ac\}$ of squares, at $(X-\alpha_j)^2$, and no three are concurrent (a
nonzero quadratic has $\le2$ roots). The positive definite forms are the interior of $\Delta(\mathbb R)$.

**Prop. 3.1.**
- $S_f$ is a smooth complete intersection of $D-3$ quadrics in $\mathbb P^{D-1}$, of degree $2^{D-3}$.
- $\pi$ is a $V$-Galois cover of degree $2^{D-1}$, where $V=\{\pm1\}^D/\pm1$ acts by sign changes. It is branched exactly
  along $\bigcup\ell_j$.
- $K_{S_f}=\mathcal O_{S_f}(D-6)=\pi^*\mathcal O(D/2-3)$, and $\pi^*\mathcal O_{\mathbb P^2}(1)=\mathcal O_{S_f}(2)$.
- Hence $S_f$ is a dP4 for $D=5$, a K3 surface for $D=6$, and has ample $K$ for $D\ge7$.

*Proof.* The conditions say $(w_j^2)\in\Pi_2(\alpha)$, a 3-space. So $S_f$ is cut out by the $D-3$ diagonal quadrics
$\sum_j\mu_jw_j^2$, with $\mu$ running over the annihilator of $\{(\alpha_j^i)_j:i\le2\}$. The Jacobian drops rank at $w$ iff
some nonzero $\mu$ in the annihilator is supported on $Z=\{j:w_j=0\}$. But $|Z|\le2$, and Vandermonde forbids this. The
rest is adjunction and the definition of $\pi$. $\square$

**Lemma 3.2 (lines).** For $D\ge5$ the lines on $S_f$ are exactly the $2^{D-1}$ lines $\varepsilon\ell_0$, $\varepsilon\in V$,
where $\ell_0=\mathbb P\langle1,X\rangle$. Moreover $\pi^{-1}(\Delta)=\bigcup_\varepsilon\varepsilon\ell_0$, and
$\ell_0^2=4-D$ on $S_f$.

*Proof.*
- $\mathbb P\langle w_1,w_2\rangle\subset S_f$ iff $w_1^2=R_1$, $w_1w_2=R_2$, $w_2^2=R_3$ with $R_i\in\Pi_2$. Then
  $R_2^2-R_1R_3$ has degree $\le4$ and vanishes at $D\ge5$ points, so $R_2^2=R_1R_3$ in $\bar{\mathbb Q}[X]$.
- If $R_1,R_2,R_3$ are proportional, then $w_2\propto w_1$ coordinatewise. Check this at the coordinates where $w_1$
  vanishes too.
- Otherwise unique factorisation gives $R_1=c_1A^2$, $R_3=c_3B^2$, $R_2=c_2AB$ with $A,B$ independent of degree $\le1$. So
  $w_1=\varepsilon\sqrt{c_1}A$ and $w_2=\varepsilon'\sqrt{c_3}B$. The middle relation forces $\varepsilon'=\pm\varepsilon$
  wherever $AB\ne0$. At the $\le2$ remaining coordinates the sign is irrelevant. So the line is $\varepsilon\ell_0$.
- $\pi^{-1}(\Delta)$: $w^2=c(X-\beta)^2$ forces $w=\pm\sqrt c(X-\beta)$ coordinatewise.
- $\ell_0^2$: adjunction gives $-2=\ell_0^2+(D-6)$.

$\square$

So the only rational curve visible over $\mathbb Q$, the line $\ell_0$, lies over $\Delta$. Its forms $(X-\beta)^2$ are
degenerate ($r=0$) and never enter Lemma 2.

**Lemma 3.3 (sign-free or sign-stable).** Let $\Gamma\subset S_f$ be an irreducible curve defined over a field $F'$ with
$\mathrm{Gal}(NF'/F')\supseteq A_D$; for example $F'\subseteq\tilde E$ when $s\notin P$ (Lemma 2.2). Let
$H_\Gamma=\{g\in V:g\Gamma=\Gamma\}$. Then $H_\Gamma\in\{0,V\}$ for $D$ odd, and $H_\Gamma\in\{0,V',V\}$ for $D$ even, where
$V'$ is the image of the even-weight vectors.

*Proof.* As in `Wall-Loop2` Lemma O: $\sigma g\sigma^{-1}=\xi_\sigma(g)$ (coordinate permutation), so
$H_{\sigma\Gamma}=\xi_\sigma H_\Gamma\xi_\sigma^{-1}$, and $\sigma\Gamma=\Gamma$. So $H_\Gamma$ is an $A_D$-submodule of
$V=\mathbb F_2^D/\langle\mathbf1\rangle$. The $A_D$-submodules of $\mathbb F_2^D$ ($D\ge5$) are $0$, $\langle\mathbf1\rangle$,
the even-weight space $E_0$, and $\mathbb F_2^D$ (Mortimer). $\square$

**Lemma 3.4 (the two cases).**
- *(free)* If $H_\Gamma=0$, then $\pi|_\Gamma$ is birational onto $\Gamma_0=\pi(\Gamma)$, and $\deg\Gamma_0=2\deg\Gamma$.
  Every point of the normalisation of $\Gamma_0$ meets every $\ell_j$ with **even** multiplicity.
- *(stable)* If $H_\Gamma\supseteq V'$, then $H_\Gamma$ acts faithfully on $\Gamma$. Hence
  $\deg\Gamma\ge2^{D-3}\deg\Gamma_0$, and the geometric genus is $\ge2$ for $D\ge6$ (and for $D=5$, $D$ odd).

*Proof.*
- *Free case, birationality.* The $2^{D-1}$ translates $g\Gamma$ are distinct components of $\pi^{-1}(\Gamma_0)$, which has
  degree $2^{D-1}$ over $\Gamma_0$. So each maps birationally.
- *Free case, even contact.* On $\Gamma$, $(w_j/w_1)^2=\ell_j/\ell_1$. So every ratio $\ell_j/\ell_k$ is a square in
  $\bar{\mathbb Q}(\Gamma_0)$, and $\mathrm{ord}_b\ell_j\equiv\mathrm{ord}_b\ell_k\pmod2$ at every normalisation point $b$.
  Since no three lines are concurrent, some $\ell_j$ has order 0 at $b$. So all orders are even.
- *Stable case.* $V$ acts simply transitively on general fibres, so a stabiliser acts faithfully on its component. An
  elementary abelian 2-group acting faithfully on a curve of genus 0 has order $\le4$, and on genus 1 order $\le8$
  ($E[2]\times\langle-1\rangle$). But $|V'|=2^{D-2}\ge16$ for $D\ge6$. The degree bound follows from
  $\Gamma\cdot\pi^*\mathcal O(1)=2\deg\Gamma$.

$\square$

## 4. No-go theorems for curve-based certificates `[proof-review]`

**Lemma 4.1 (Plücker bound).** Let $\Gamma_0\ne\Delta$ be an irreducible plane curve of degree $e$ and geometric genus
$\gamma$. Suppose every point of its normalisation meets each of $D$ lines $\ell_j$, all tangent to the conic $\Delta$, with
even multiplicity. Then
$$\gamma\ \ge\ 1+\frac{e(D-8)}8 .$$

*Proof.* Notation:
- branches $b$, with multiplicity $m_b$;
- $n_b$ is the contact with the tangent line;
- $c_b^{(j)}$ is the contact with $\ell_j$, which is even by hypothesis;
- $e^*$ is the class.

Projecting from a general point and applying Riemann–Hurwitz gives
$e^*=2e+2\gamma-2-\mathrm{Def}$, where $\mathrm{Def}=\sum_b(m_b-1)$.

If $b$ is tangent to $\ell_j$, the dual branch passes through $\ell_j^*\in\Delta^*$ with multiplicity $n_b-m_b$. So
$T:=\sum_{\text{tangent }b}(n_b-m_b)\le\Gamma_0^*\cdot\Delta^*=2e^*$. Here $\Gamma_0^*\ne\Delta^*$ because $\Gamma_0\ne\Delta$.

Put $L_b=\sum_jc_b^{(j)}/2$. A branch lies over at most two lines. Checking the four cases (one or two lines, tangent or
not) gives $L_b\le(n_b-m_b)[\text{tangent}]+2(m_b-1)$:
- one line, not tangent: $c=m_b\ge2$, and $m_b/2\le2m_b-2$;
- one line, tangent: $c=n_b\ge2$, and $n_b/2\le n_b+m_b-2$;
- two lines, tangent to neither: $c=m_b$ for both, and $m_b\le2m_b-2$;
- two lines, tangent to one: $n_b/2+m_b/2\le n_b+m_b-2$, using $n_b,m_b\ge2$.

Summing, $De/2=\sum_bL_b\le T+2\,\mathrm{Def}\le2e^*+2(2e+2\gamma-2-e^*)=4e+4\gamma-4$. $\square$

**Theorem G0 (no rational or elliptic certificate families).** Let $f$ have group $\supseteq A_D$, and let $F'$ satisfy
Lemma 3.3. In particular $F'\subseteq\tilde E$ when $s\notin P$. Then:
- for $D\ge9$, every curve $\Gamma\subset S_f$ over $F'$ of geometric genus $\le1$ is $\ell_0$;
- for $D\ge8$, every rational curve over $F'$ is $\ell_0$.

More generally, every sign-free curve of degree $d$ other than a line has genus $\ge1+d(D-8)/4$.

*Proof.* Genus $\le1$ excludes the stable case (Lemma 3.4), so $\Gamma$ is sign-free. Then Lemma 4.1 applies with $e=2d$.
For $D\ge9$ and $e\ge2$ it gives $\gamma>1$. For $D=8$ it gives $\gamma\ge1$. In both cases this is a contradiction unless
$\Gamma_0=\Delta$, and then $\Gamma$ is a line $\varepsilon\ell_0$ (Lemma 3.2). An $F'$-rational line has $A_D$-fixed
$\varepsilon$, and $V^{A_D}=0$, so it is $\ell_0$. $\square$

*Consequence.* Certificate points of $S_f$ over $\tilde E\supseteq\mathbb Q^{\rm solv}$ never lie on an $\tilde E$-curve of
genus $\le1$. Over $\mathbb Q^{\rm solv}$, every curve of gonality $\le4$ has infinitely many points. Such curves would have
been the cheap source, and their genus-0 and genus-1 members are excluded outright.

**Theorem L (no low-degree curves).** Under the same hypotheses, with $D\ge11$, every curve on $S_f$ over $F'$ of degree $<D$
in $\mathbb P^{D-1}$ is $\ell_0$. For $D=9$ the only survivors of the numerical test are sign-free curves with
$(d,r)\in\{(7,4),(8,4),(8,5)\}$; for $D=10$, only $(8,4)$. Here $r$ is the dimension of the span.

*Proof.*
- *Stable case.* Degree $\ge2^{D-3}\ge D$.
- *Free case, setup.* Let $\Gamma\ne\ell_0$ span $\Lambda\cong\mathbb P^r$. Then $\Lambda\cap S_f$ is a proper closed subset of
  the irreducible surface $S_f$, cut out in $\Lambda$ by the restricted quadrics.
- *$r=2$.* Plane sections contain only lines and conics. A conic has $\gamma=0$, which G0 forbids.
- *$r\ge3$.* Since $\dim(\Lambda\cap S_f)\le1$, the intersection of $r-1$ general restricted quadrics is purely
  1-dimensional, so $d\le2^{r-1}$ ($d\le4$ for $r=3$). Castelnuovo gives $\gamma\le\pi(d,r)$, and G0 gives
  $\gamma\ge1+d(D-8)/4$.
- *$D\ge21$.* For $r\ge4$, $\pi(d,r)\le\pi(d,4)\le d(d-1)/6$. For $d\le D-1$ this is $<1+d(D-8)/4$, since
  $2(d-1)<3(D-8)$. For $r=3$, $d\le4<D-4$, and $\pi(d,3)\ge1+d(D-8)/4$ needs $d\ge D-4$.
- *$9\le D\le60$.* `scripts/WALL_certificate_window.py` enumerates all $(d,r)$ with $d\le D-1$. The window is empty for
  $11\le D\le60$, and the survivors at $D=9,10$ are as stated. It also checks the two inequalities used above.

$\square$

**Prop. 4.2 (covering families; Bastianelli–De Poi–Ein–Lazarsfeld–Ullery).** Over $\mathbb C$, for every separable $f$ of
degree $D\ge7$:
- every covering family of curves on $S_f$ has gonality $\ge D-4$;
- every dominant rational map $S_f\dashrightarrow\mathbb P^2$ has degree $\ge D-4$.

*Proof.* $K_{S_f}=\mathcal O_{S_f}(D-6)$ is the pullback of $\mathcal O_{\mathbb P}(D-6)$ under an embedding, so it satisfies
$(\mathrm{BVA})_{D-6}$ (BDELU, Compositio 153 (2017), Example 1.2(iv)). Theorem 1.10 there gives
$\mathrm{cov.gon}\ge p+2$. Also $\mathrm{irr}\ge\mathrm{cov.gon}$: pull back the lines through a general point. The statements
were read in arXiv:1511.01359 §1. $\square$

**Scope of §4.** The theorems are valid for every $f$ with group $\supseteq A_D$, with no genericity and no family. Prop. 4.2
covers every $f$. They exclude, as sources of $\tilde E$-points of $S_f$:
- rational and elliptic curves;
- curves of degree $<D$;
- covering families of gonality $\le D-5$.

They do **not** exclude:
- sporadic points;
- sign-free curves of genus $\ge2$ with solvable $\tilde E$-pencils, such as hyperelliptic curves;
- fields $F'\subseteq P(i)$ on which the roots of $f$ have a smaller group (then Lemma 3.3 is unavailable). This case is
  not empty in principle, because $P(i)\cap N$ is unknown.

For $C_f$ the corresponding statements are trivial ($C_f$ has genus $\ge2$ and gonality $\gg D$). The surface is where a
family could have lived.

## 5. Curve induction: an attempted proof of the wall, and where it breaks

**Prop. 5.1 (curve induction) [proof-review].** Suppose (CI$_D$) holds for every $D\ge9$:

> (CI$_D$) For every irreducible $f\in P[X]$ of degree $D$ with a real root, there are a curve $\Gamma\subset S_f$ over $P$,
> a $P$-morphism $\varphi:\Gamma\to\mathbb P^1$ of degree $\le D-1$, and an interval $I$, such that for every $t\in I$ the
> fibre $\varphi^{-1}(t)$ has a real point with positive definite form.

Then $P=\mathbb R_{\rm alg}$.

*Proof.* Induct on $D$. The base is: $P$ contains every real algebraic number of degree $\le8$ over $P$ (`[Lean]`). Assume
the same for degree $\le D-1$, and take $s$ of degree $D$ over $P$ with minimal polynomial $f$. For $t\in I\cap P$, a real
point of the fibre has a real residue field of degree $\le D-1$ over $P$, so its coordinates lie in $P$. Distinct $t$ give
infinitely many $P$-points, with infinitely many distinct forms because $\pi$ is finite. Theorem P(a) then gives
$s\in P$. $\square$

**Where it breaks.** Assume $P(i)$ is $A_D$-generic for $f$. This holds whenever the curve can be taken over $\tilde E$, and
for all $f$ if $P(i)\cap N_f\subseteq\mathbb Q(\sqrt{\operatorname{disc}})$. Then §4 forces $\Gamma$ to be sign-free, of degree
$\ge D$ (for $D\ge11$) and genus $\ge1+D(D-8)/4$. Its gonality must be $\le D-1$, strictly below its degree. If the curves
cover $S_f$, their gonality must lie in $[D-4,D-1]$. The natural families are far from this:
- hyperplane sections are complete intersections of $D-3$ quadrics in $\mathbb P^{D-2}$, with gonality $\ge2^{D-4}$
  (Lazarsfeld's bound for complete intersections);
- the pencil fibres $\pi^{-1}(\text{line})$ are $C$-type curves with exponential gonality;
- the twisted curves $C'_\beta=\pi^{-1}(\ell_\beta)$ through $\ell_0$ carry only indefinite forms.

> **Break point (CI$^\flat_D$).** Does $S_f$ carry a sign-free curve over $P$, of degree $\ge D$ and genus
> $\ge1+D(D-8)/4$, of $P$-gonality $\le D-1$ with real fibres meeting the positive definite region? For covering families
> the window is gonality $\in[D-4,D-1]$.

This is strictly smaller than the general certificate (§0.3), in three senses:
- it is a sufficient condition, so the induction would prove the wall;
- it is geometric (curves, not points) once the field condition is met;
- three classes are already removed from it by decided theorems: genus $\le1$, degree $<D$, and covering gonality
  $\le D-5$.

The expected answer is **no** for general $f$. A count of expected dimensions for curves on a surface with ample $K$
($\chi(N_\Gamma)=\gamma-1-(D-6)d<0$ in the relevant range) predicts no such curves outside special moduli. That is a
heuristic, not a proof. A proof of "no" would make the curve induction a closed method, and would locate every certificate
at sporadic points: the (B-ar) shape again, now on an explicit surface.

## 6. What this does not do

- It constructs no certificate and closes no target. No row moves.
- No conditional corollary is added. Ampleness of $\tilde E$ follows from ampleness of $\mathbb Q^{\rm solv}$ (algebraic
  extensions of ample fields are ample), so it adds nothing.
- The surface's field-of-definition condition (Lemma 3.3) is not known for $P(i)$ itself.
- Cited, not re-proved: BDELU Example 1.2(iv) and Theorem 1.10 (read); Castelnuovo's bound; refined Bézout; Mortimer's
  submodules of the permutation module; Plücker and dual-branch multiplicities; Lazarsfeld's gonality bound for complete
  intersections (used only descriptively in §5).

## 7. Next

1. **(CI$^\flat$), first half.** Prove that a very general $S_f$ ($D\ge9$) has no sign-free curve of gonality $\le D-1$
   through the positive definite region. Try Serrano/Reider extension: a $g^1_k$ on $\Gamma\subset S$ with
   $\Gamma^2>(k+1)^2$ is cut by a pencil on $S$. Then use Prop. 4.2 to bound the pencils. Here $\Gamma^2=2\gamma-2-(D-6)d$
   is computable from §4's bounds.
2. If (1) succeeds: write down the scoped negative that no curve-family certificate exists for very general $f$, and state
   what is left, namely sporadic $\tilde E$-points of $S_f$ (or $C_f$).
3. Do not search for curves on $S_f$ for specific $f$ (per-instance; drift stop).
