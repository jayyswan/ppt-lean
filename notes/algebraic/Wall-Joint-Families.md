# Wall — the open step admits no rational or elliptic family of solutions

Claude Code, 2026-12-21. Front 4 (offset line, PLAN-wall §0.3 and §4), continuing
[Joint Variety](Wall-Joint-Variety.md). Status: **[proof-review]** for §§2–6. The numerical inputs are
**[exact]** in `scripts/WALL_joint_families.py` (stdlib, under 1 s). The proofs cite standard theorems: Kollár
subadditivity, function-field Mordell–Lang and Picard–Lefschetz. One citation must be checked before
Proposition K(b) is used (§6).

## 0. Relevance gate

**Uniform statement.** [Joint Variety §6](Wall-Joint-Variety.md) left the open step of
[Elliptic Shifts](Wall-Elliptic-Shifts.md) at a geometric break point. Take $r_0=3$ honest rational columns and
$k=n-5$ projective helper columns, with the helper field varying. Is
$X_{n,3+k}/(N_h\rtimes S_k)$ of general type? Polynomial test divisors cannot decide it for any $k>(n-3)/2$. The
question here is uniform in $n$ and $k$: **which covering families of solutions exist in the window
$(n-3)/2<k\le g(D_Y)$?**

**Outcomes.**
- A covering family of rational or genus-one curves would be a concrete mechanism: a parametrised supply of
  generator–helper pairs, or rank growth along an elliptic family, as in Elliptic Shifts Theorem 1.
- Excluding both would leave only sporadic points and higher-dimensional special families. The step would then
  be purely arithmetic, a (B-ar)-type demand.

The second outcome holds (Theorems U and E). This is a decided, unconditional statement, weaker than the wall,
that covers the open step's exact parameters (§0.1).

## 1. The fibration by the helper columns

Notation is that of Joint Variety §1. Write $X^{\rm pr}_{r_0,k}=X_{n,r_0+k}/(N_h\rtimes S_k)$ (projective
witnesses, helper varying) and $X^{\rm ho}_{r_0,k}=X_{n,r_0+k}/S_k$ (honest squares). $N_h$ and $S_k$ act only on the
helper columns, so forgetting those columns is well defined:
$$
\pi:\ X^{\rm pr}_{r_0,k}\dashrightarrow B:=X_{n,r_0},\qquad \pi^{-1}(b)\cong{\rm Sym}^kD_{Y(b)};
\qquad X^{\rm ho}_{r_0,k}\dashrightarrow B,\quad \pi^{-1}(b)\cong{\rm Sym}^kC_{Y(b)} .\tag{1.1}
$$
Over a point of $B$ the scale is fixed by the honest columns. So a helper column is a point $(z,w_{\cdot j})$ of
$C_Y:\ w_i^2=Y_i+z$, taken up to sign ($D_Y=C_Y/\pm$) in the projective case, and $S_k$ makes the $k$ columns
unordered. The fibre is ${\rm Sym}^k$ of a connected curve, hence connected.

**Facts about ${\rm Sym}^kC$** for a curve $C$ of genus $g\ge1$ (standard):
- (S1) For $k\le g$ the Abel–Jacobi map ${\rm Sym}^kC\to W_k\subset{\rm Jac}\,C$ is birational, because a general
  effective divisor of degree $\le g$ moves in no pencil. An abelian variety contains no rational curves. So
  ${\rm Sym}^kC$ is **not uniruled** for $k\le g$.
- (S2) For $1\le k\le g-1$, $K_{{\rm Sym}^kC}\equiv\theta+(g-k-1)x$ with $\theta$ big and nef and $x$ ample. So
  ${\rm Sym}^kC$ is **of general type**, and $W_k$ has finite stabilizer in ${\rm Jac}\,C$ (Ueno).
- (S3) For $k\ge g+1$ the general divisor moves in a pencil, so ${\rm Sym}^kC$ is uniruled. This is the upper side of
  Joint Variety §4.

The genera: $g(D_Y)=1+2^{n-3}(n-4)$ and $g(C_Y)=1+2^{n-2}(n-3)$.

## 2. Lemma 1: the base $X_{n,3}$ has Kodaira dimension one

**Lemma 1 [proof-review; certificate exact].** For $n\ge5$, $\kappa(X_{n,3})=1$. Its Iitaka fibration is the
cross-ratio $\lambda=(z_3-z_1)/(z_2-z_1)$, with general fibre $A_\lambda=E_\lambda'^{\,n}/\pm$. Here $E'_\lambda$
is the genus-one curve $w_1^2=Y,\ w_2^2=Y+1,\ w_3^2=Y+\lambda$. For $n=4$, $\kappa\ge0$.

*Proof.* By (1.1) of Joint Variety, $K_{X_{n,3}}=\mathcal O(d)$ with $d=n-4$. Take
$D=\frac{n-4}6\sum_{j<l}(z_j-z_l)$, of degree $d$. Each $z_j-z_l=w_{ij}^2-w_{il}^2$ has order $\ge2$ along
$\widetilde E_{A,B}$ when $j,l\in B$. The only flats with $e_F=(a-2)(b-2)-1>0$ have $b=3$ and $4\le a\le n-1$, where
$e_F=a-3\le n-4={\rm ord}\,D$. So the inequality of Lemma 2.3 there holds with $t=1$. Then $K_{\widetilde X}$ is
effective, and $\kappa\ge0$ by canonical singularities [exact: `check_lemma1`].

Every monomial of degree $N=m(n-4)/2$ in $z_1-z_2$ and $z_2-z_3$ meets the same orders. These monomials span
$\lambda^*|\mathcal O(N)|$, so $|mK|\supseteq\lambda^*|\mathcal O(N)|+F_m$ with $F_m$ fixed, and $\kappa\ge1$ for
$n\ge5$. Normalise $z=(0,1,\lambda)$, which uses the shift and the projective scale. Then the fibre over $\lambda$
is $n$ points of $E'_\lambda$ modulo the global sign. These fibres are abelian varieties modulo $\pm1$, so
$\kappa\le1$ by easy addition. $\square$

$E'_\lambda\to E'_\lambda/\langle e_1{+}e_2,e_2{+}e_3\rangle$ is étale of degree 4, i.e. the quotient by
$E'_\lambda[2]$. The quotient is the Legendre curve $y^2=Y(Y+1)(Y+\lambda)$, so $E'_\lambda$ is isomorphic to the
Legendre curve and $j$ is nonconstant. The deck group of $Y:E'_\lambda\to\mathbb P^1$ consists of the translations
by $E'_\lambda[2]$ and the four involutions $Q\mapsto c-Q$ with fixed points.

## 3. Theorem U: the uniruledness threshold

**Theorem U [proof-review].** Let $n\ge4$ and $r_0\ge3$. Then:
- $X^{\rm pr}_{r_0,k}$ is uniruled **iff** $k\ge g(D_Y)+1$;
- $X^{\rm ho}_{r_0,k}$ is uniruled **iff** $k\ge g(C_Y)+1$.

In particular **the open-step variety** $X^{\rm pr}_{3,n-5}$ is not uniruled: no family of solutions is
parametrised by a rational curve.

*Proof.* If the fibres are uniruled (S3), so is the total space. For the converse, suppose
$X\dashrightarrow B$ is dominant, $B$ is not uniruled, and the general fibre is not uniruled. Take a rational curve
through a general point of $X$. Its image in $B$ is a point or a rational curve through a general point. In the
first case the general fibre is uniruled. In the second case $B$ is uniruled. Both are excluded.

Here $B=X_{n,r_0}$. For $r_0=3$, $B$ is not uniruled by Lemma 1, since $\kappa\ge0$ for $n\ge4$. For $r_0\ge4$, $B$
is of general type by Joint Variety Theorem B. The fibres are not uniruled for $k\le g$ by (S1). $\square$

The theorem fills the window $(n-3)/2<k\le g(D_Y)$ for rational curves. Joint Variety covered only $k\le(n-3)/2$.

## 4. Theorem G: four rational columns give general type in the whole window

**Theorem G [proof-review].** Let $r_0\ge4$ and $n\ge5$. Then:
- $X^{\rm pr}_{r_0,k}$ is of general type for $1\le k\le g(D_Y)-1$;
- at $k=g(D_Y)$, $\kappa=\dim-g(D_Y)$, and the variety is birationally fibred by the Jacobians ${\rm Jac}\,D_Y$;
- for $k\ge g(D_Y)+1$ it is uniruled.

The same holds for $X^{\rm ho}_{r_0,k}$ with $C_Y$ in place of $D_Y$, for $n\ge4$.

*Proof.* Use (1.1). The base $X_{n,r_0}$ is of general type (Theorem B), and the fibre ${\rm Sym}^kD_Y$ is of
general type for $k\le g-1$ (S2). Kollár's subadditivity for fibres of general type gives
$\kappa\ge\kappa(F)+\kappa(B)=\dim$.

At $k=g$, the fibre is birational to ${\rm Jac}\,D_Y$. Viehweg's $C_{n,m}$ over a base of general type gives
$\kappa\ge\dim B$. Easy addition gives $\kappa\le\kappa(F)+\dim B=\dim B$. $\square$

*Reading.* Suppose a fourth form were available as an honest rational shift, beyond the three of Elliptic Shifts
Theorem 1. Then the helper problem would be of general type for **every** helper degree below $g$, not only for
$n\ge2k+3$. Theorem G thus supersedes the $r_0\ge4$ part of the question in Joint Variety Theorem C. The one
non-uniruled abelian fibration in the range sits at $k=g(D_Y)$, helpers of degree about $2^{n-3}n$.

## 5. Theorem E: no elliptic family at the open step

**Theorem E [proof-review].** Let $n\ge5$, $r_0=3$, and
$$
1\le k\le\min\big(g(D_Y)-1,\ 2^{n-2}-n\big).
$$
Then $X^{\rm pr}_{3,k}$ admits no covering family of curves of geometric genus $\le1$. The same holds for
$X^{\rm ho}_{3,k}$ with $1\le k\le\min(g(C_Y)-1,\ 2^{n-1}-n-1)$.

At the open step $k=n-5$ the range holds for every $n\ge9$; for example $k_{\max}=119$ at $n=9$ [exact:
`check_counts`].

So, together with Theorem U: **no solution family for the open step is parametrised by a rational or an
elliptic curve.** The same holds for a family parametrised by an abelian variety that contains elliptic curves,
such as a product of elliptic curves, a lift of the $A_\lambda$, or the rank-growth mechanism of Elliptic Shifts
Theorem 1.

*Proof.* Let $\{C_s\}$ be a covering family of curves of genus $\le1$ on $X:=X^{\rm pr}_{3,k}$. Write
$\pi:X\dashrightarrow B=X_{n,3}$.

**(E1) The images lie in the abelian fibres.** The images $\pi(C_s)$ cover $B$. They are points or curves of genus
$\le1$.
- If they are points, the general fibre $W_k$ is covered by curves of genus $\le1$. Such curves in an abelian
  variety are translates of elliptic subgroups. A covering family of translates forces $W_k+E=W_k$, contrary to (S2).
- So they are curves $\Gamma_s$ through general points of $B$. On a resolution $\widetilde B$, a covering family has
  generically generated normal sheaf, so $K_{\widetilde B}\cdot\Gamma\le2g(\Gamma)-2\le0$.
- By Lemma 1, $mK_{\widetilde B}\ge\lambda^*\mathcal O(N)$ with $N>0$, modulo a fixed part that a general $\Gamma$
  avoids. Hence $\lambda(\Gamma)$ is a point, and $\Gamma\subset A_\lambda$.

**(E2) Elliptic subgroups.** For all but countably many $\lambda$, ${\rm End}\,E'_\lambda=\mathbb Z$. A genus-one
curve in $E'^{\,n}_\lambda$ is a translate $y+\{(a_1P,\dots,a_nP)\}$ with $a\in\mathbb Z^n\setminus0$. This $a$ is
constant on an irreducible family.

A $C_s$ over $\Gamma$ has genus 1 and maps étale onto $\Gamma$. Count dimensions: the family has dimension
$n+k$ and the curves $\Gamma$ form an $n$-dimensional family. So for general $\Gamma$ the curves over $\Gamma$ cover
$V_\Gamma=\pi^{-1}(\Gamma)$. Étale covers of $\Gamma$ are countable, so one cover $C_0\to\Gamma$ serves a
$k$-dimensional subfamily. Hence, over $K=\mathbb C(C_0)$, the generic fibre ${\rm Sym}^kD_{Y_\eta}$, and so
$W_k\subset J={\rm Jac}\,D_{Y_\eta}$, has **Zariski-dense $K$-points**. A $K$-point of ${\rm Sym}^k$ trivialises
${\rm Pic}^k$, so $W_k$ sits in $J$ itself.

**(E3) Collisions along $\Gamma$.** Write $Q_i=y_i+a_iP$, and recall the deck group from §2.
$Y_i=Y_j$ iff $Q_i=Q_j+\tau$ with $\tau\in E'[2]$, or $Q_i=c-Q_j$. For general $y$ these are solvable in $P$ iff
$a_i\ne a_j$, resp. $a_i+a_j\ne0$. So **every pair of rows collides somewhere on $\Gamma$, except pairs with
$a_i=a_j=0$** [exact: `check_collisions`].

At such a point exactly two branch points $b_i=-Y_i$ and $b_j=-Y_j$ of $D_Y$ meet. The local monodromy of the
family $D_{Y}$ over $\Gamma$ is then a power $\sigma^{2m}$ of the braid half-twist.

**(E4) The trace is small.** $H$ acts on the whole family, so the monodromy preserves the isotypic decomposition
$$
H^1(D_Y,\mathbb Q)=\bigoplus_{S\subseteq[n],\ |S|\ \text{even}\ \ge4}V_S,\qquad V_S\cong H^1(H_S),\quad
H_S:\ y^2=\prod_{i\in S}(x-b_i),
$$
whose genera sum to $g(D_Y)$ [exact: `check_genus_decomposition`]. Fix a moving row $i_0$ ($a_{i_0}\ne0$) and a
block $S\ni i_0$. Pick any $j\in S\setminus i_0$. By (E3) the pair collides. On $H_S$ two branch points meet, so by
Picard–Lefschetz the monodromy is $T_\delta^{2m}$, with $\delta\neq0$ non-separating, and
$\ker(T_\delta^{2m}-1)=\delta^\perp\ne V_S$.

Let ${\rm Tr}$ be the image of the $K/\mathbb C$-trace in $J$. It is a constant family, so $H_1({\rm Tr})$ has trivial
monodromy and lies in $\bigoplus_S(V_S\cap\delta_S^\perp)$. It is also an $H$-stable rational sub-Hodge structure,
so it splits by blocks. Each block $S\ni i_0$ is a proper sub-Hodge structure of weight one, hence has codimension
$\ge2$ in $V_S$. Therefore
$$
\dim J/{\rm Tr}\ \ge\ \#\{S\ni i_0:\ |S|\ \text{even}\ \ge4\}=2^{n-2}-(n-1)
$$
[exact: `check_counts`].

**(E5) Function-field Mordell–Lang.** Let $p:J\to J''=J/{\rm Tr}$. By Poincaré reducibility $J''$ has trace zero,
so $J''(K)$ is finitely generated (Lang–Néron). Let $Z=p(W_k)$, the closure of $p(W_k(K))$, with stabilizer $T$.
Then $Z/T\subset J''/T$ has finite stabilizer, and its points in the finitely generated group are dense. $J''/T$ also
has trace zero. So $Z/T$ is a point (Hrushovski 1996; Buium 1992 in characteristic 0), i.e. $Z$ is a coset of $T$.

$W_k$ generates $J$, so $Z$ generates $J''$, and $T=J''$. Hence
$k=\dim W_k\ge\dim J''\ge2^{n-2}-n+1$, a contradiction.

**Honest case.** Use $C_Y$, whose characters are all nonempty $S$, with genus $\ge1$ iff $|S|\ge3$. The count is
$\#\{S\ni i_0,\ |S|\ge3\}=2^{n-1}-n$. $\square$

## 6. Proposition K: how far from general type

**Proposition K.**
- (a) [proof-review] For $r_0=3$, $n\ge5$ and $1\le k\le g(D_Y)-1$:
  $\kappa(X^{\rm pr}_{3,k})\ge\kappa({\rm Sym}^kD_Y)+\kappa(X_{n,3})=k+1$. This is Kollár's subadditivity for
  fibres of general type, with Lemma 1.
- (b) [proof-review; **citation to check**] Assume $C^+_{n,m}$ for general-type fibres over a base with
  $\kappa\ge0$: $\kappa(X)\ge\kappa(F)+\max(\kappa(B),{\rm Var}f)$. This is attributed to Viehweg (1983); the
  statement and hypotheses have not been checked against the source. Under it,
  $\kappa(X^{\rm pr}_{3,k})\ge k+n-3=\dim-4$.
  - The variation is ${\rm Var}=n-3$. The Albanese of ${\rm Sym}^kD$ is ${\rm Jac}\,D$. Narasimhan–Nori and Torelli
    give finitely many $D$ per Albanese. $D_Y$ determines the branch set mod ${\rm PGL}_2$ up to finitely many
    choices, because ${\rm Aut}\,D_Y$ is finite.

The bound in (b) is the most the fibration (1.1) can give. The family is isotrivial along four directions of $B$:
the ${\rm PGL}_2$-orbit of $Y$ (three) and $\lambda$ (one). With a rational base the analogous argument is false:
$X_{n,1}\cong\mathbb P^{n-1}$, although its fibration over $M_{0,n}$ has fibres $(D_b\times D_b)/H$ of general type.
This is why $r_0=3$ and Lemma 1 matter.

## 7. Scope and what is left

**Decided [proof-review, unconditional modulo the cited standard theorems].** For the open step of Elliptic
Shifts (projective, $r_0=3$, $k=n-5$, helper field varying, all $n\ge9$):
- no covering family of solutions is parametrised by a rational curve (Theorem U) or a genus-one curve (Theorem E);
- the same holds for any abelian variety containing elliptic curves;
- so the abelian-fibration mechanism of Elliptic Shifts Theorem 1 has no analogue for the helper.

With a fourth rational column the variety is of general type throughout (Theorem G).

**Not decided.**
- General type at $r_0=3$ itself. Under Prop. K(b), the Iitaka fibres would have dimension $\le4$ and
  $\kappa=0$. Covering families of simple abelian varieties of dimension $\ge2$ and other $\kappa=0$ families are
  therefore not excluded.
- The variants with $r_0\le2$. These are the "independent version" of Elliptic Shifts ($r_0=1$, $k=n-4$ or $n-3$)
  and the §6 two-orbit route (row scalars). Their base $X_{n,r_0}$ is rational, so neither Theorem U nor Theorem E
  applies.
- Sporadic points. Nothing here touches them. Wall status unchanged; no root acquired.

**Assessment for the plan (drift stop, §0).** The family side of the open step is now closed except for
$\kappa=0$ families of dimension $\le4$ without elliptic curves. Each remaining Kodaira-dimension refinement only
narrows that class further. The positive content of the step is a supply of **individual** generator–helper
points on $X^{\rm pr}_{3,n-5}$ over each input field: points of degree $k$ on $D_Y$ for $Y$ in a Mordell–Weil set of
$R_{K/\mathbb Q}E_d$. This is the same kind of input as (B-ar). Recommendation: do not continue the
Kodaira-dimension line on this step. A session returning here needs an arithmetic mechanism, for example
Chabauty-type or descent control of degree-$k$ points as $Y$ moves in the Mordell–Weil group, and must name it
before computing. The $r_0\le2$ variants are the only family questions left open, and only their base changes.

## References used

- J. Kollár, *Subadditivity of the Kodaira dimension: fibres of general type*, Adv. Stud. Pure Math. 10 (1987).
- E. Viehweg, *Weak positivity and the additivity of the Kodaira dimension for certain fibre spaces*, Adv. Stud.
  Pure Math. 1 (1983). Cited for $C_{n,m}$ over a general-type base (Theorem G) and for $C^+_{n,m}$ (Prop. K(b),
  to be checked).
- E. Hrushovski, *The Mordell–Lang conjecture for function fields*, JAMS 9 (1996); A. Buium, *Intersections in
  jet spaces and a conjecture of S. Lang*, Ann. of Math. 136 (1992).
- K. Ueno, *Classification theory of algebraic varieties and compact complex spaces*, LNM 439 (subvarieties of
  abelian varieties).
- Joint Variety §§1–4 for the model, discrepancies (2.1), Theorem B and Lemma 2.3.
