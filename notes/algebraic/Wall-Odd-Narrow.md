# Odd narrow class number: square tests become valuation tests

2026-12-22 · Claude Code · Front 4 · Full $P$ route (Lemma S and Prop. R are field-agnostic)

**Summary.** Four decided statements and one reduction, all positive in direction.

* **Lemma S [proof-review, standard].** In a totally real field $F$ with odd
  narrow class number $h^+(F)$, a totally positive element whose finite
  valuations are all even is a square. No 2-adic, $S$-adic or archimedean
  square test remains.
* **Theorem G (odd towers) [proof-review; numerical check].** If $h^+(K)$ is odd
  and $J$ is a real cyclic field of degree $2^r$ ramified only at one prime
  $q$, and $q$ has a single prime of $K$ above it with odd ramification
  index, then $h^+(KJ)$ is odd. This can be iterated.
* **Proposition R (descent collapse for rational shifts) [proof-review; numerical check].**
  Take $K$ totally real with $h^+(K)$ odd, $Y\in\mathcal O_K$ generating $K$
  with characteristic polynomial $D$, and $t=a/c^2>-\min Y_i$ with
  $\gcd(a,c)=1$. If $N(c^2Y+a)$ is a perfect square coprime to
  $\operatorname{disc}D$, then $Y+t\in K^{\times2}$. The converse holds
  without the coprimality. So rational shifts are rational points of the
  hyperelliptic curve $C^+_Y:\ v^2=N(t+Y)$ of genus $\lfloor(n-1)/2\rfloor$,
  up to finitely many $p$-adic conditions.
* **Theorem C (odd-tower helpers) [proof-review].** In the Elliptic Shifts
  construction ([Wall-Elliptic-Shifts](Wall-Elliptic-Shifts.md) §§3–5) with
  $h^+(K)$ odd, suppose the helper field lies in an odd tower over $K$.
  Then the remaining class character vanishes **automatically**, the
  2-adic largeness condition can be dropped, and the helper needs **no
  drawing**, since it lies in $L\subseteq P$ [Lean]. Hence $s\in P$.
* **Break point (CYC).** Theorem C needs a rational $u$ such that the
  helper polynomial $G_{u^{2k}}$ has a root generating a cyclic
  $2$-power field ramified at one suitable prime. The degree count allows
  odd $n\ge11$ except $n=2^m+1$. Even $n$ are excluded, because Elliptic
  Shifts requires odd $k$ there. The heuristic count of such $u$ is
  finite. This is the pre-registered likely failure, and it is not settled
  here.

The scope boundary is §5. If $h^+(K)$ is even, its $2$-part survives every
base change that is linearly disjoint from the narrow Hilbert class field.
So the method cannot reach those targets.

## 0. Relevance gate

*Uniform statement.* For all totally real $S_n$ inputs $K=\mathbb Q(s)$,
the open positive step of Elliptic Shifts (PLAN-wall §4) is the vanishing
of the unramified character $\chi_d$ on $C$ (ES (9)). It also needs the
helper of degree $k=n-5$ (or $n-4$, $n-3$) drawn when $k>8$. We ask
for a mechanism that makes $\chi_d=0$ hold **for a reason**, uniformly
over a class of inputs, instead of by luck at one $u$.

*Mechanism.* Control $\mathrm{Cl}^+(KJ)[2]$ by genus theory. Choose the
helper field $J$ so that $KJ/K$ is a cyclic $2$-extension with a single
totally ramified prime. Then Chevalley's formula forces
$\mathrm{Cl}^+(KJ)[2^\infty]=0$ whenever $h^+(K)$ is odd.

*Outcomes.* (a) If odd towers can host ES helpers, then every odd-$h^+$
target of the allowed degrees is in $P$. That would be a positive
density statement under the Cohen–Lenstra–Martinet / Dummit–Voight
heuristics, though not a theorem, since odd $h^+$ is not known for a
positive proportion. (b) If not, the obstruction is pinned to the
existence of cyclic specializations (CYC). That is a statement about one
explicit one-parameter polynomial family, not a class-group statement.

*Pre-registered failure.* (CYC) has finitely many solutions
heuristically (§4.2). The decided parts (S, G, R, C) are proved
independently of that outcome.

## 1. Lemma S [proof-review]

**Lemma S.** Let $F$ be totally real with $h^+(F)$ odd. If $d\in F^\times$ is
totally positive and $v_{\mathfrak p}(d)$ is even for every prime
$\mathfrak p$, then $d\in F^{\times2}$.

*Proof.* Write $(d)=\mathfrak a^2$. Since $d\gg0$, the narrow class of
$\mathfrak a$ has order dividing 2 in $\mathrm{Cl}^+(F)$, a group of odd
order. Hence $\mathfrak a=(\alpha)$ with $\alpha\gg0$, and
$d=\varepsilon\alpha^2$ with $\varepsilon\in E^+$, a totally positive unit.
The kernel of $\mathrm{Cl}^+\to\mathrm{Cl}$ is $\{\pm1\}^n/\operatorname{sign}(E)$,
so $h^+/h=2^{n}/[E:E^+]=[E^+:E^2]$, using $[E:E^2]=2^n$ for $F$ totally
real of degree $n$. Thus $[E^+:E^2]$ divides $h^+$. It is a power of 2,
so it equals 1. Thus $\varepsilon\in E^2$ and $d$ is a square. $\square$

Total reality is needed. With a complex place, $[E^+:E^2]=2^{r_2}h^+/h>1$.

**Remark.** In ES §4 the square test at $S$ and at $2$ was obtained by
making $|u|$ large locally. That forces $t/u^2$ toward the roots of
$(-1)^kT^k+1/4$, which are ramified at 2 when $k=2^r$. Under Lemma S
only **even valuations** are needed at 2 and at $S$. This removes the
conflict with fields unramified at 2 (§3).

## 2. Theorem G: odd towers [proof-review]

**Theorem G.** Let $K$ be totally real with $h^+(K)$ odd. Let $J$ be a real
cyclic field of degree $2^r$ ramified only at the prime $q$
(so $J\subseteq\mathbb Q(\zeta_q)^+$, $q\equiv1\bmod 2^{r+1}$). Assume
$K\cap J=\mathbb Q$ and that $q$ has exactly one prime $\mathfrak q$ of
$K$ above it, with $e(\mathfrak q/q)$ odd. Then $h^+(KJ)$ is odd.

*Proof.* $F=KJ$ is cyclic over $K$ with group $G\cong\mathrm{Gal}(J/\mathbb Q)$.
Ramification is tame at $q$, so $e(F/K)$ at $\mathfrak q$ is
$\mathrm{lcm}(e(\mathfrak q),2^r)/e(\mathfrak q)=2^r$. Thus $\mathfrak q$ is
the unique ramified prime and is totally ramified. No infinite place
ramifies, since both fields are totally real. Chevalley's
ambiguous class number formula in the narrow form [Gras, *Class Field
Theory*, Springer 2003, II.6.2.3; citation to check at the printed
page] gives
$$
 |\mathrm{Cl}^+(F)^G|=\frac{h^+(K)\prod_{\mathfrak p}e_{\mathfrak p}}
       {[F:K]\,[E_K^+:E_K^+\cap N_{F/K}F^\times]}
       =\frac{h^+(K)}{[E_K^+:E_K^+\cap N F^\times]},
$$
which is odd. Let $A=\mathrm{Cl}^+(F)[2^\infty]$. The 2-group $G$ acts
on the 2-group $A$, so $|A^G|\equiv|A|\pmod 2$. But $A^G\subseteq\mathrm{Cl}^+(F)^G$
has odd order, so $A^G=1$, hence $A=1$. $\square$

**Odd towers.** Call $\mathcal T(K)$ the set of fields
$J=J_1\cdots J_m$ obtained by repeating Theorem G. Here $J_{i+1}$ is
cyclic of $2$-power degree ramified only at $q_{i+1}$, and $q_{i+1}$ has a
unique prime with odd ramification index in $KJ_1\cdots J_i$. Every $F=KJ$
with $J\in\mathcal T(K)$ has odd $h^+$, and $J\subseteq L\subseteq P$
[Lean, `Pptc/Basic.lean`, $L\subseteq P$; see `ledger/INDEX.md`]. For the first step, "$q$ inert in $K$"
suffices for any $n$. For a later step with $q_{i+1}$ unramified in
$KJ_1\cdots J_i$ and inert in $K$, uniqueness needs residue degree
$\mathrm{lcm}(n,2^{r_1+\dots+r_i})=n2^{r_1+\dots+r_i}$, which holds only for **odd $n$**.

A tower cannot be built from multiquadratic fields of rank $\ge3$ in a
single step. A pro-2 extension of $\mathbb Q$ unramified outside one odd
prime is cyclic, so each $J_i$ is cyclic and each step costs a new prime.

**Check [numerical].**
[`scripts/WALL_odd_helpers_genus.gp`](scripts/WALL_odd_helpers_genus.gp)
(PARI/GP 2.15, `bnfinit` class groups, GRH-conditional; output in
`scripts/WALL_odd_helpers_genus_out.txt`). For two totally real $S_5$
quintics with $h^+=1$:

* every inert $q$ tested ($61,137,269$ and $17,37,53$) gives $h^+(K\mathbb Q(\sqrt q))=1$;
* $J$ cyclic quartic at $q=137$, resp. $q=17$, gives $h^+(KJ)=1$;
* control: every split $q$ tested (two primes above $q$) gives $h^+=2$,
  as genus theory predicts.

## 3. Proposition R: descent collapse for rational shifts [proof-review]

**Proposition R.** Let $K$ be totally real of degree $n$ with $h^+(K)$ odd,
$Y\in\mathcal O_K$ with $\mathbb Q(Y)=K$, and $D$ its characteristic
polynomial. Let $t=a/c^2$ with $a\in\mathbb Z$, $c\ge1$, $\gcd(a,c)=1$,
and $t>-\min_iY_i$. Then
$$
 N_{K/\mathbb Q}(c^2Y+a)\in\mathbb Z^2,\quad
 \gcd\big(N(c^2Y+a),\operatorname{disc}D\big)=1
 \ \Longrightarrow\ Y+t\in K^{\times2}.
$$
Conversely $Y+t\in K^{\times2}$ implies the norm is a square.

*Proof.* Put $x=c^2Y+a$. It is totally positive. Let $p\mid N(x)$. If
$p\mid c$ then $x\equiv a\not\equiv0$ modulo every prime above $p$, a
contradiction. So $p\nmid c$, and $p\nmid\operatorname{disc}D$. Then
$\mathbb Z_p[Y]$ is maximal and $D\bmod p$ is separable. A prime
$\mathfrak p\mid p$ divides $x$ iff $Y\equiv-a/c^2\bmod\mathfrak p$. This
happens for exactly one $\mathfrak p$, the one attached to the linear
factor $X+a/c^2$ of $D\bmod p$, and it has residue degree 1. Therefore
$v_{\mathfrak p}(x)=v_p(N(x))$, which is even, and all other primes
above $p$ have valuation 0. Every finite valuation of $x$ is even, so
Lemma S applies, and $Y+t=x/c^2$ is a square. $\square$

*Meaning.* For fixed $Y$, the honest shifts
$\{t\in\mathbb Q:Y+t\in K^{\times2}\}$ are exactly the $t$-coordinates of
$C^+_Y(\mathbb Q)$ that satisfy finitely many $p$-adic open conditions at
$p\mid\operatorname{disc}D$. Without odd $h^+$ the map
$C^+_Y(\mathbb Q)\to K^\times/K^{\times2}$, $t\mapsto Y+t$, is the
2-descent map of the Jacobian of $C^+_Y$. Its image is not trivial in
general. Odd $h^+$ makes it trivial on the $S$-coprime part. For
$Y=s^2$, each such $t>0$ is a Nearby Poles form $T^2+t$, so:

**Corollary R′ [proof-review].** If $K=\mathbb Q(s)$ is totally real of
degree $n\ge5$ with $h^+(K)$ odd, and $C^+_{s^2}$ has $n-3$ rational points
with distinct $t_j>0$ and $N$ coprime to $\operatorname{disc}D$, then $s\in P$
([Nearby Poles Thm 1](Wall-Nearby-Poles.md)).

*Scope.* This does **not** produce points. Geometrically, honest and
projective rational columns already reach general type at four columns
([Joint Variety B](Wall-Joint-Variety.md) in CLAIMS). Prop. R only says
that, for odd $h^+$, the arithmetic gap between honest witnesses and
norm or projective witnesses vanishes on an $S$-adic open set. A
projective or norm-square rational column found by any method is
honest there.

**Check [numerical].**
[`scripts/WALL_odd_helpers_shifts.gp`](scripts/WALL_odd_helpers_shifts.gp)
(output `scripts/WALL_odd_helpers_shifts_out.txt`). The run takes all
$Y=\sum_{i=1}^4b_ix^i$ with $|b_i|\le3$ and $a\le400$ in four quintic
fields. It records every case where $N(Y+a)$ is a perfect square and
tests $Y+a\in K^{\times2}$ with `nfroots`.

| field | $h^+$ | disc-coprime, square | disc-coprime, **not** square |
|---|---|---|---|
| $x^5-2x^4-6x^3+11x^2-1$ | 1 | 7 | 0 |
| $x^5-2x^4-8x^3+15x^2-3x-2$ | 1 | 12 | 0 |
| $x^5-11x^3-6x^2+4x+1$ | 2 | 12 | 12 |
| $x^5-11x^3-6x^2+6x+3$ | 2 | 7 | 4 |

The even-$h^+$ failures include a totally positive non-square unit
($Y=x^3+3x^2-x$, $a=-1$, $N=1$). The prediction held in all 19 odd-$h^+$ disc-coprime cases. In the even-$h^+$
fields, 16 of 35 disc-coprime cases are not squares.

## 4. Theorem C: helpers in odd towers [proof-review]

Use the notation of ES §§3–5: $p=n\bmod2$, a helper $t$ with $-t$ a root
of $G_{u^{2k}}$, $J=\mathbb Q(t)$, $F=KJ$, $d=t^p(Y+t)$.

**Theorem C.** Let $K$ be totally real with $h^+(K)$ odd and $Y=s^2$ as in
ES. Suppose that for a rational $u$ in the ES real box:

1. some root $-t$ of $G_{u^{2k}}$ generates $J\in\mathcal T(K)$ (so $J$ is
   Galois, a $2$-group extension, and contains all the $t_i$);
2. $d$ has even valuation at every prime of $F$ above the finite set $S$
   of ES (8). By ES §4, primes outside $S$ need nothing. At odd $p\in S$
   this holds for $|u|_p$ large, since then $Q_p[T]/(4T^k\mp1)$ is
   unramified for $p\nmid k$. At $2\in S$ it must be arranged directly,
   for instance by choosing $Y$ and $u$ with $D,R_*,E$ 2-integral, the
   numbers (8) odd, and $v_2(u)\ge1$, so that $2\notin S$.

Then $d\in F^{\times2}$ and $\sigma(d)\in F^{\times2}$ for all
$\sigma\in\mathrm{Gal}(F/K)$. Consequently the forms $T^2+t_i$
($i=1,\ldots,k$) are square at $s$ over the base
$F_0=J(\sqrt{t_1},\ldots,\sqrt{t_k})\subseteq L\subseteq P$. If
$k+(\text{number of rational shifts from ES Thm 1 or its first form})\ge n-3$,
then $s\in P$.

*Proof.* $d\gg0$ (ES (7) and §3: $t_i>0$, $Y\gg0$). Its valuations are
even outside $S$ by ES §4 and over $S$ by (2). Lemma S in $F$ applies
by Theorem G, so $d$ is a square. Galois conjugates over $K$ are
$d(t_i)$, also squares. For $p=1$, $Y+t_i=d_i/t_i$ and $\sqrt{t_i}$ is real
in $L$. Since $K$ is primitive $S_n$ and $F_0$ is solvable, $s$ has degree
$n$ over $F_0$ ($A_n$ is transitive). Nearby Poles Thm 1 then applies
over $F_0\subseteq P$. $\square$

What Theorem C removes, compared with ES Theorem 2:

| ES Thm 2 needs | under Theorem C |
|---|---|
| $\chi_d=0$ on $C$ (9) | automatic (Theorem G and Lemma S) |
| local squares at $S_0$, 2, $\infty$ | only even valuations |
| drawing an $S_k$ helper of degree $k>8$ | none: $J\subseteq L$ |

### 4.1 Degrees covered

The helper degree must be $k=2^r$. Alternatively use two disjoint
helpers at the same $Y$, which ES §3 permits. Each $d_i$ lives in its
own $KJ_i$, so each $J_i$ needs only a **one-step** tower over $K$
($q_i$ inert in $K$). ES requires odd $k$ for even $n$, and needs
$k\ge\lceil n/2\rceil$ and $k+(\#\text{shifts})\ge n-3$.

* **Even $n$:** excluded.
* **Odd $n$, one helper:** $k\in\{n-5\ (\text{Thm 1},\ n\ge9),\ n-3\}$ a
  power of 2, i.e. $n\in\{11,13,19,21,35,37,\ldots\}=\{2^r+3,2^r+5\}$.
* **Odd $n$, two helpers** $k_1=k_2=2^r\in[\lceil n/2\rceil,n-3]$, with
  $2^{r+1}\ge n-5$ automatic: every odd
  $n\in[2^r+3,2^{r+1}-1]$, $r\ge3$. That is, all odd $n\ge11$ except
  $n=2^m+1$ ($17,33,65,\ldots$).

### 4.2 Break point (CYC) and why it is expected to fail

**(CYC$_k$).** There is $u\in\mathbb Q$ in the ES box such that $G_{u^{2k}}$ has a
root generating a cyclic field of degree $k=2^r$ ramified at exactly one
prime $q$, with $q$ inert in $K$.

By ES Lemma 3 the geometric group over the $u$-line is $S_k$. Values of
$u$ with cyclic specialized group form a thin set. For a fixed cyclic
field, they are rational points on twists of the quotient of the
Galois closure by $C_k$, a curve of large genus, so there are finitely
many for each twist. The one-prime ramification condition needs the
squarefree part of $\operatorname{disc}_Z G_{u^{2k}}$ to be supported on
$\{q\}$ together with fixed primes. That is an $S$-unit-type condition
on a polynomial in $u$ of degree growing with $k$ (labelled
heuristic). The expected total number of $u$ is **finite**. Taking $u$
in a field of $\mathcal T$ instead of $\mathbb Q$ does not change the
count: $t$ then has degree $k$ over that field, and the compositum must
still be a 2-group extension with one new ramified prime.

This is the pre-registered failure mode. It is **not** decided here. No
search was run, because a search over $u$ for one $K$ is per-instance
work (AGENTS §5.2) and would not change the uniform status.

### 4.3 Comparison with the existing break point

ES's open step is "$\chi_d=0$ for some $u$". Theorem C replaces it, for
odd-$h^+$ targets of the covered degrees, by (CYC). That is a
Galois-specialization question about one explicit family, independent
of class groups of $KJ$, and it also removes the recursive drawing of
the helper. It is a sufficient condition, not an equivalence. Its
heuristic is worse than that of the character test, whose density
methods were already confined by
[Governing Field](Wall-Governing-Field.md) and
[Helper Gonality](Wall-Helper-Gonality.md). Since (CYC) requires cyclic
specialization, the helper orbit has $k_t=k$ and is not rigidly split.
So Helper Gonality Thm A also constrains moving families of such $u$
whenever its weight hypothesis holds. That is a further sign that
(CYC) is rare.

## 5. Scope: even $h^+(K)$ cannot be repaired by base change [proof-review]

**Lemma B.** Let $M$ be any number field with $KM\cap H^+_K=K$, where
$H^+_K$ is the narrow Hilbert class field of $K$. Then
$\mathrm{Cl}^+(K)$ is a quotient of $\mathrm{Cl}^+(KM)$ (via the norm).
In particular $h^+(K)$ even implies $h^+(KM)$ even.

*Proof.* Class field theory: the norm map $\mathrm{Cl}^+(KM)\to\mathrm{Cl}^+(K)$
has cokernel $\mathrm{Gal}((KM\cap H^+_K)/K)$. $\square$

The condition holds whenever $KM/K$ is totally ramified at some finite
prime (for example every one-prime cyclic $J$ as in Theorem G). To make
$h^+(KM)$ odd, $KM$ must contain the 2-part of $H^+_K$, that is, square
roots of non-square elements of $K$ with even valuations. That is a
membership question of the original type. So Theorem C is confined to
odd $h^+(K)$. Heuristically this is a positive proportion of totally
real $S_n$ fields, by the Cohen–Lenstra–Martinet model for $h$ and the
Dummit–Voight model for unit signatures. This is labelled heuristic and
is not a theorem; no proportion is claimed.

## 6. Side note: free columns (lead, not a result)

The Nearby Poles placement uses rank $\le2$ because the base cubic
Bézier family gives two pole-dependent support columns $(T-z)^{-1}$,
$(T-z)^{-2}$. A family with $a$ free columns $(T-z)^{-1},\ldots,(T-z)^{-a}$
would give $A_z$ of rank $\le a$. The characteristic polynomial would be
$T^{N-a}p_a(T)$, so for odd $a$ there is always a real eigenvalue, with
no small-$h$ step. The witness count would be $n-1-a$ (for $a=3$:
$n-4$). This requires polynomial curves of degree $a+1$ with slope
Möbius in the parameter (a quartic Bézier for $a=3$). The toolkit
(`Pptc/Defs.lean`) has only cubic Béziers. Text warps trace guides by
arc length (`notes/warp/TEXT-WARP-THEORY.md` §3), so they are not
polynomial in a common parameter. Bilinear cells send straight edges to
conics. `power_law` $y=x^{3/4}$ gives the single column $(T-z)^{-3}$ as a
one-dimensional cone, but there is no operation that adds it to a
Bézier's support function. Not pursued further. Lemma 2 of Nearby Poles
would also need re-proof.

## 7. Status

* Decided, unconditional: Lemma S, Theorem G, Prop. R, Cor. R′,
  Theorem C as an implication, Lemma B. All are [proof-review].
* Open: (CYC$_k$) for any $k=2^r\ge8$. Heuristically finitely many $u$.
* Wall status unchanged. No root acquired.
