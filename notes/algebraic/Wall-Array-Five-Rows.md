# Ten slots for three moving shifts on a rational base

2026-12-31 UTC · Claude Code (Opus 5.5) · Front 4 · full $P$ offset route · [exact, proof-review]

## 0. Question, gate and test

**Missing construction.** The offset route needs infinitely many
honest offset points ([INDEX](ledger/INDEX.md), Global Factors §8.3).
A family of them is the centered case of (MOG$_3$; $F$)
([Moving Gonality §4.2](Wall-Moving-Gonality.md)): on a curve $C$
of gonality below $F(n)$, three honest forms $X^2+T_j$ at $n$ slots
must be constant up to one Möbius map. A **refutation** at
$\gamma=\operatorname{gon}C=1$, meaning unboundedly many slots for
three non-Möbius-constant forms over a rational base, would make the
family node arithmetic and is the constructive direction for the
family route. A proof that $F(n)\to\infty$ closes that route.

**Uniform statement (relevance gate).** (MOG$_3$) itself. This
session runs a counterexample search for it (AGENTS §5.2). It also
gives exploratory data on a family: arrays whose entries are Laurent
polynomials of bounded degree in $w=z^2$.

**Prior record.** [Translation Gonality §6](Wall-Translation-Gonality.md)
[exact, proof-review] gives a $4\times4$ array over
$\overline{\mathbb Q}(z)$, so $F(8)\le1$. The open lead in
[IDEAS](ledger/IDEAS.md) asked for a $4\times5$ array over
$\overline{\mathbb Q}(\mu)$.

**Test that can fail.** In the model where every entry has the form
$aw+b/w+c$, look for five rows. If none exist, record the bound for
this model as evidence for (MOG$_3$).

## 1. The square set in Laurent degree one [proof-review]

An element $aw+bw^{-1}+c$ of $\overline{\mathbb Q}(z)$ with
$(a,b,c)\ne0$ is a square iff either

* $c^2=4ab$ (the **cone** $\mathcal Q$): it is $(\sqrt a\,z+\sqrt b\,z^{-1})^2$; or
* $a=b=0$ (the **axis**): it is a nonzero constant.

Indeed a square root has even total order at $z=0,\infty$, so it is
$\alpha z+\beta z^{-1}$ or a constant. Write rows $r_i$ and columns
$s_j$ in $\mathbb C^3$, with $s_1=0$, so that every
$r_i+s_j\in\mathcal Q\cup\text{axis}$. Put $q(a,b,c)=c^2-4ab$ and
$P_{jk}=(a_k-a_j)(b_k-b_j)$.

**Lemma 1.1.** (a) Rows whose entry in column $j$ lies on the axis
have the form $r=(-a_j,-b_j,C-c_j)$, with
$(C+c_k-c_j)^2=4P_{jk}$ for every $k\ne j$. Two such rows exist iff
all $c_k$ ($k\ne j$) are equal and all $P_{jk}$ ($k\ne j$) are equal.
(b) The four translates $\mathcal Q-s_j$ differ by linear equations.
So at most two rows have all four entries on the cone, and two need
$s_2,s_3,s_4$ to span a plane, with one further linear condition.
(c) No four points of $\mathbb C^2$ have all six pairwise differences
on one hyperbola $xy=P\ne0$.

*Proof.* (a) Subtract. The three quadratics in $C$ are monic, so two
common roots force them to be equal. (b) $q(r+s_j)-q(r)$ is affine in
$r$. (c) Normalize three of the points to $0,(t,P/t),(s,P/s)$. The
condition gives $s/t=e^{\pm i\pi/3}$, and the fourth point would need
ratio $e^{\pm i\pi/3}$ to both $t$ and $s$. $\square$

By (a) and (c), at most two axis lines carry two rows each. This is
the shape of the $4\times4$ array.

## 2. A five-row array [exact]

Let $\omega=e^{2\pi i/3}$, $c=2\sqrt3-2$ and $\phi(u)=u+u^{-1}$. Put
$$
 T_1=0,\qquad T_{k}=\phi(t_kw)+c\quad(t_2,t_3,t_4)=(1,\omega^2,\omega),
$$
$$
 Z\in\Big\{\,4-2\sqrt3,\ \ -2\sqrt3,\ \ 2-\phi(t_jw)\ (j=2,3,4)\Big\}.
$$

**Theorem 2.1.** All twenty sums $Z_i+T_j$ are nonzero squares in
$\overline{\mathbb Q}(z)$. The five $Z_i$ are distinct and nonzero,
the three shifts $T_2,T_3,T_4$ are distinct and nonzero, and
$T_3/T_2$ is not constant.

*Proof.* Use $\phi(u)\pm2=(u^{1/2}\pm u^{-1/2})^2$ (cone entries) and
$$
 (t_k-t_j)(t_k^{-1}-t_j^{-1})=-\frac{(t_k-t_j)^2}{t_jt_k}=3
 \qquad(j\ne k),
$$
because $t_k/t_j$ is a primitive cube root of unity. The table below
gives each entry's type.

| row $\backslash$ column | $T_1=0$ | $T_k$, $k\ne j$ | $T_j$ |
| --- | --- | --- | --- |
| $4-2\sqrt3$ | $(\sqrt3-1)^2$ | $\phi(t_kw)+2$, cone | — |
| $-2\sqrt3$ | constant | $\phi(t_kw)-2$, cone | — |
| $2-\phi(t_jw)$ | $-(\ldots)^2$, cone | $(t_k-t_j)w+(t_k^{-1}-t_j^{-1})w^{-1}+2\sqrt3$: $q=12-4\cdot3=0$, cone | $2\sqrt3$, axis |

The script factors every entry in $\mathbb Q(i,\sqrt3)[z]$ and checks
that all multiplicities are even.

The array is the type "one doubled axis line (column 1) and one
single axis row on each other column" of Lemma 1.1. Equal products
$P_{jk}=3$ on the three columns force the cube-root configuration.
The single equation $(C-c)^2=4$, $C^2=12$ then fixes $c$.

**Corollary 2.2.** The three forms $X^2+T_2,X^2+T_3,X^2+T_4$ are
pairwise coprime, squarefree and honest at the **ten** distinct slots
$\pm\sqrt{Z_i}\in\overline{\mathbb Q}(z)$, on a base of gonality one.
They are not constant up to one Möbius map, because $T_3/T_2$ moves
(pair cross-ratio of [MOG3 Search §1](Wall-MOG3-Search.md)). Hence any
bound in (MOG$_3$; $F$) has $F(10)\le1$. This improves $F(8)\le1$.

## 3. How far this model goes [numerical, proof-review in part]

* Lemma 1.1 shows that the configuration in §2 is forced once a
  doubled axis line and three single rows are used. The cube-root
  configuration admits no row with all entries on the cone, since
  $A/t+Bt$ takes a value at most twice.
* A least-squares search over all row types with at most two cone
  rows and at most two rows per axis line, 25 random complex starts
  per type, finds exactly one five-row type, the one in §2 up to
  relabelling, and **no six-row array** [numerical,
  `scripts/WALL_array_45_search.py`]. This is evidence that five rows
  is the maximum for Laurent degree one. It is not a proof.
* Laurent degree two: a first least-squares run (`scripts/WALL_array_deg2_search.py`, random entry types) managed only 8 and 5 starts for five and six rows in its time box, with no hit. That is **not informative**. A proper search needs the structured approach of §2, with equilateral sets for the five-dimensional square cone, rather than random starts.

## 4. What this changes

* (MOG$_3$; $F$): $F(10)\le1$ [exact]. A finite example cannot refute
  $F(n)\to\infty$. The family route needs unboundedly many slots at
  bounded gonality, or a proof that they are bounded.
* The mechanism behind both arrays is the **equilateral set** of
  cube roots of unity for the form $xy$. Lemma 1.1(c) says this set
  cannot be enlarged in degree one. Any growth must come from higher
  Laurent degree, where the square set is a three-dimensional cone in
  $\mathbb C^5$ with a degree-one sub-cone. That is the next test.
* No root is acquired and no node of the wall map is settled. The
  centered (MOG$_3^s$) target is unchanged.

## 5. The four columns admit no sixth row of Laurent type [numerical, proof-review in part]

**Reduction [proof-review].** Fix the columns of §2. A row $Z=L^2$ fits
column $k$ iff $(L_k-L)(L_k+L)=T_k$. If $L$ and $L_k$ are Laurent
polynomials in $z$, then $A_k=L_k-L$ divides $T_k$ in
$\overline{\mathbb Q}[z,z^{-1}]$. So $A_k=\kappa z^m\prod_{\rho\in S}(z-\rho)$
for a subset $S$ of the four roots of $T_k$, and
$L=(T_k/A_k-A_k)/2$. Equating these expressions for two columns is a
linear system in $(\kappa_2,\kappa_2^{-1},\kappa_3,\kappa_3^{-1})$. The
third column is then a square test.

**Search.** Over every $S$ and $|m|\le7$ for all three moving columns,
the Laurent rows are **exactly the five rows of §2** [numerical,
`scripts/WALL_array_rows_exhaust.py`]. After the Kummer base change
$z=y^2$, which keeps gonality one, the Laurent rows in
$\overline{\mathbb Q}[y,y^{-1}]$ with $|m|\le5$ are again only the five
pulled-back rows (`scripts/WALL_array_rows_kummer.py`). Non-Laurent rows,
which are rational functions with other poles, are not covered. Over
$\overline{\mathbb Q}(z)$ there are finitely many of them, because the curve
of three forms is a non-isotrivial genus-five curve.

**Constant rows need degree one [proof-review].** In §2 two constant
rows come from $\phi(u)\pm2$ both being squares. Suppose the columns are
$\psi(t_kw)+c$ with $\psi(u)=u^2+\alpha u+\beta u^{-1}+\gamma u^{-2}$, $t_k\in\mu_3$.
Then $\psi(u)+d$ is the square of $u+e+fu^{-1}$ iff $\alpha=2e$,
$\beta=2ef$, $\gamma=f^2$ and $d=e^2+2f$. Two values of $d$ force
$f'=-f$ with the same $e$, hence $ef=0$. Then $\psi$ is a function of
$u^2$, the columns are those of degree one in $w^2$, and the array is
obtained by substitution. So the $C_3$-symmetric construction does not
gain rows by raising the degree in this way.

**Consequence.** Larger arrays need genuinely new column sets.
Substitution, the Kummer double cover and degree two with $C_3$
symmetry give nothing new. The open question is still (MOG$_3^s$).

## 6. Scripts

* `scripts/WALL_array_45_exact.py`: exact check of Theorem 2.1 (SymPy).
* `scripts/WALL_array_45_search.py`: least-squares search in degree one.
* `scripts/WALL_array_deg2_search.py`: exploratory search in degree two (§3).
* `scripts/WALL_array_rows_exhaust.py`, `scripts/WALL_array_rows_kummer.py` (+ `.out`): Laurent rows for the §2 columns, directly and after $z=y^2$ (§5).
