# Counterexample search for (MOG$_3$) in the Elliptic Shifts shape

Status: search done inside the time box (about 5 minutes of compute used of one hour). Nothing found. **Evidence only**: the
status of (MOG$_3$) and of the wall is unchanged. Checks [exact] where stated; the search filter is a necessary condition
followed by exact confirmation (no candidate reached confirmation). §3 is [proof-review].

**Short answer.**
1. No family has more square $Z$ than were built in. That covers 5,954 random rational families, about 209,000 distinct
   Mordell–Weil classes, and 105 third forms placed on the Theorem N2 family (§2).
2. Six honest slots ($N=3$ values of $Z$) with forms that are not Möbius-constant exist over $\mathbb P^1$ in every random
   family of a simple construction, the $4\times3$ array (§2, [exact]). So any valid $F$ has $F(6)\le1$. This is the largest
   $n$ seen. No family with $N=4$ turned up.
3. The Galois-orbit mechanism (M2) gives nothing new. It is the transposed problem in disguise (§3, Lemma G). For cyclic
   groups the polynomial ansatz gives at most three classes, i.e. at most two moving forms (§2.3).

2026-12-30 · Claude Code (Opus) · Front 4 (offset line), Arena B, [Moving Gonality](Wall-Moving-Gonality.md) §5 Next (a)

## 0. Relevance gate (written before any computation)

**Uniform statement.** (MOG$_3$; $F$) of [Moving Gonality](Wall-Moving-Gonality.md) §4.2 at gonality $\gamma=1$: over
$C=\mathbb P^1$, if three pairwise coprime forms $X^2+T_1,X^2+T_2,X^2+T_3$ ($T_j\in\overline{\mathbb Q}(\mu)$) are honest at
$n$ distinct slots $s_i\in\overline{\mathbb Q}(\mu)$ and $F(n)>1$, the forms are constant up to one Möbius map. Since
$F(n)\to\infty$ is all that §4.2 needs, refuting it at $\gamma=1$ needs rational families with unboundedly many slots.

**Shape (Moving Gonality §4.3).** Slots are points of $E':\ w_j^2=Z+T_j$ ($j\le3$) over $\overline{\mathbb Q}(\mu)$ whose
$Z$-coordinate is a square, $s=\sqrt Z$. Equivalently: a $4\times N$ array $\{0,T_1,T_2,T_3\}\times\{Z_1,\dots,Z_N\}$ of
rational functions with every sum a square, giving $n=2N$ slots $\pm s_i$.

**Mechanisms tested (named before computing).**
- **(M1) Mordell–Weil multiples** (the scheduled test). $E'$ with a point $P$ of infinite order and $Z(P)$ a square; count
  the $k$ with $Z(kP)$ a square, and in rank-two families the $aP+bQ$. This is the mechanism of Theorem N, which gives
  infinitely many slots for two forms.
- **(M2) Galois orbits.** Forms invariant under a finite group $G\subset{\rm PGL}_2$ acting on the base, and one slot with a
  free $G$-orbit, give $|G|$ slots. For $G=\mathbb Z/m$ this needs $y_1,\dots,y_4\in k(t)$ with
  $y_j^2-y_1^2\in k(t^m)$. This is the only mechanism I know that produces many sections of a fixed-genus family over
  $\mathbb P^1$ by base change, so it is the natural candidate for an unbounded family.

**Outcomes, stated first.**
- A family with unboundedly many square $Z$ (a parametric sequence in $N$, e.g. (M2) for all $m$, or (M1) with a structural
  reason) refutes (MOG$_3$) at $\gamma=1$. The family node is then arithmetic, not a gonality statement.
- Isolated families with more square $Z$ than were built in: evidence of hidden structure; record the maximum and look
  for its reason. No change of status.
- Nothing beyond what was built in: evidence only, for (MOG$_3^s$) at $\gamma=1$ in this shape. No change of status.

**Time box.** One hour of compute.


## 1. Setting and the transposition

A slot configuration for three forms in the ES shape is a $4\times N$ array of rational functions
$$\{a_0=0,a_1=T_1,a_2=T_2,a_3=T_3\}\times\{b_1=Z_1,\dots,b_N=Z_N\},\qquad a_j+b_i\in\overline{\mathbb Q}(\mu)^{\times2},$$
with slots $\pm\sqrt{Z_i}$ ($n=2N$). The condition is symmetric in the two sides and invariant under $a\mapsto a+c$,
$b\mapsto b-c$. Every $4\times N$ array can be translated so that $a_0=0$. Two readings:
- the $b$-side elements are points of the genus-one curve $E'_a:\ w_j^2=Z+T_j$ ($j\le3$) whose $Z$ is a square, i.e. points
  of the genus-5 curve of four shifts $\{0,T_1,T_2,T_3\}$;
- the $a$-side elements are points of the curve of $N$ shifts $\{Z_i\}$.

So $3\times\infty$ arrays come free from the rank of one elliptic curve, and $4\times N$ arrays are the question. A $4\times3$
array is a $3\times4$ array read the other way: four points of the elliptic curve $E_Z$ of three shifts $Z_i$. This gives
$N=3$ with no search (family F3 below).

**Forms Möbius-constant.** For forms $X^2+T_j$ the six roots $\pm\sqrt{-T_j}$ have pair cross-ratios
$\big((\sqrt{T_1}-\sqrt{T_j})/(\sqrt{T_1}+\sqrt{T_j})\big)^2$. So the forms are constant up to Möbius iff $T_2/T_1$ and $T_3/T_1$
are constant. The scripts test exactly this.

## 2. Results

### 2.1 (M1) Mordell–Weil combinations: `scripts/WALL_mog3_search.py` → `WALL_mog3_search.out`

Families over $\mathbb Q(\mu)$, built from random integer polynomials (coefficients in $[-4,4]$, seed 20261230):
- **F1** (one built-in slot $s_0$, $T_j=w_j^2-s_0^2$, $\deg\le1,2,3$): 4,206 families, $Z(kP)$ for $k\le12$.
- **F2** (two built-in slots via $w_j\mp v_j$ factorisations): 1,235 families, $Z(aP+bQ)$ for $|a|,|b|\le5$.
- **F3** (three built-in slots, the $4\times3$ array: $Z_i=s_i^2$, $T_j=h((j+1)H)$ on $E_Z$): 513 families,
  $Z(aP_1+bP_2+cP_3)$ for $|a|,|b|,|c|\le3$.

Each family has non-Möbius-constant forms (symbolic test). Its built-in slots are checked as identities in $\mathbb Q(\mu)$
[exact]. Its built-in points have infinite order at a specialisation. Filter: a class is a candidate if its $Z$-values at
five specialisations $\mu_0$ have pairwise products that are rational squares. This is necessary for $Z=c\cdot\square$ in
$\mathbb Q(\mu)$, which is what a square in $\overline{\mathbb Q}(\mu)$ means here. Controls: every built-in class passes;
a constant family passes for every class; the exact square-class test accepts $7\cdot\square$ and rejects $7(\mu+1)\cdot\square$.

**Outcome.** 209,141 distinct $Z$-classes tested. No unforced class passed the filter, so none reached exact confirmation.

### 2.2 Third form on the Theorem N2 family: `scripts/WALL_mog3_n2third.py` → `.out`

This is the most structured test. The N2 slots $s_k$ (Moving Gonality §2.1) are honest for $X^2+1$ and $X^2+\lambda$ for
every $k$. The admissible third forms $T_3$ for $s_1,s_2,s_3$ are the points $h$ of $E_B:\ h+s_i^2=\square$. Its known points
$h=0,1,\lambda$ generate a group of rank 2, by the height matrix at $\mu_0=3$. I tested $h(aH_0+bH_1+cH_\lambda)$ for
$|a|,|b|,|c|\le4$ with sign variants: 105 distinct nonconstant $T_3$. For none of them is any $s_k$, $4\le k\le12$,
honest (filter as above). So the infinite Mordell–Weil supply of the two-form case does not feed a third form here.

### 2.3 (M2) Galois orbits: `scripts/WALL_mog3_galois.py` → `.out`

With $G=\mathbb Z/m$ acting by $t\mapsto\zeta t$ on the base, four Laurent polynomials $y_j$ with $y_j^2-y_1^2\in k[t^{\pm m}]$
give $m$ slots $y_1(\zeta^it)$. I solved the fibre equations exactly (SymPy Gröbner) for random $y_1$, $m=3,\dots,6$, and
exponent windows of width $\le5$. Classes up to sign, $y_1$ included:
- $m=3$, $\deg\le2$: three classes, so two moving forms. One short of three.
- $m=4$, $\deg\le2$: two classes.
- Every other window: one class.

A dimension count [heuristic] explains this. The window has $d+1$ unknowns and about $2d(1-1/m)$ conditions per form. So for
$m\ge5$ the fibres are generically single classes, and nonconstant forms need $2d\ge m$. Special $y_1$ (non-generic fibres)
were not searched.

### 2.4 One explicit six-slot example: `scripts/WALL_mog3_example.py` → `.out` [exact]

$s_i=\mu+1,\mu+2,\mu+3$, $E_Z:\ h+s_i^2=\square$, $H=(h=0,w_i=s_i)$ of infinite order, and $T_j=h((j+1)H)$. Then all nine
$s_i^2+T_j$ are squares in $\mathbb Q(\mu)$, and $T_2/T_1$, $T_3/T_1$ are nonconstant. The numerator/denominator degrees are
$8/6$, $18/16$ and $32/30$, with
$T_1=\frac{(\mu^2+2\mu-1)(\mu^2+4\mu+5)(\mu^2+6\mu+7)(3\mu^2+12\mu+11)}{(\mu+1)^2(\mu+2)^2(\mu+3)^2}$.
So (MOG$_3$; $F$) at $\gamma=1$ needs $F(6)\le1$.

## 3. Lemma G: Galois orbits transpose the problem [proof-review]

**Lemma G.** Let $L/K$ be a Galois extension of degree $m$ of function fields with group $G$, and $y_1\in L$ with $m$ distinct
conjugates up to sign. Then the following are equivalent:
- forms $T_1,T_2,T_3\in K$ honest at the $m$ slots $\sigma(y_1)$, $\sigma\in G$;
- an $L$-point $c=y_1^2$, with residue field $L$, of the curve $D_h$ of the four shifts $h=\{0,T_1,T_2,T_3\}\subset K$ (genus 5).

Over $\overline K$ the Weil restriction of $\{y\in L:\ y^2\equiv c \bmod K\}$ is the curve of the $m$ shifts $\sigma(c)$. Its
genus is $1+2^{m-2}(m-3)$ for $m\ge3$.

*Proof.* If $T_j=y_{j+1}^2-y_1^2\in K$, apply $\sigma$: $\sigma(y_1)^2+T_j=\sigma(y_{j+1})^2$. Conversely an $L$-point $c$ of
$D_h$ gives $y_{j+1}=\sqrt{c+T_j}\in L$, and the conjugates of $c$ are the $b$-side of a $4\times m$ array. Over $\overline K$,
$L\otimes\overline K=\overline K^m$ through the embeddings, and the condition becomes $y^{(i)2}=c^{(i)}+h'$ for one
$h'\in\overline K$. That is the $(\mathbb Z/2)^m$-cover of the $h'$-line branched at the $m$ points $-c^{(i)}$ and at $\infty$,
and Riemann–Hurwitz gives the genus. $\square$

*Consequence.* Base change by a Galois cover produces many sections of a fixed family in general. Here it only moves the
difficulty: $m$ Galois slots for three forms are a degree-$m$ point of one genus-5 curve over $K$, with prescribed residue
field. So (M2) is not an independent route to an unbounded family. For $m=3$ the curve is of genus one, which is why $m=3$
admits infinitely many $y$ over $K$ and still gives only $N=3$.

## 4. What this changes

- **(MOG$_3$; $F$)** stays open, and so does (MOG$_3^s$). The search is **evidence** for it at $\gamma=1$ in the ES shape.
  The two mechanisms that give unbounded $n$ for two forms (Mordell–Weil multiples) and for a fixed family under base change
  (Galois orbits) do not produce a fourth value of $Z$ in the tested ranges.
- **Decided, small:** six honest slots with non-Möbius-constant forms exist over $\mathbb P^1$ (§2.4). So any $F$ has $F(6)\le1$.
- **Not tested:** families of higher degree with special structure (CM or isogenous $E'$, extra automorphisms), the
  non-generic fibres of (M2), dihedral and polyhedral $G$, and gonality $\gamma\ge2$.
- **Recommendation.** Do not extend this search. By rule 5 of AGENTS §5 the next step would be "a bigger search", so stop
  here. The search gives (b) of Moving Gonality §5 a target: a proof of (MOG$_3^s$) must explain why $4\times N$ arrays stop at
  $N=3$ in rational families. The $4\times4$ case over $\mathbb P^1$ is the first open instance; a decisive version would be a
  proof or a counterexample for "$4\times4$ arrays over $\overline{\mathbb Q}(\mu)$ with non-Möbius-constant forms".

## 5. Scripts and checks

| Script | Output | Tag | Time |
|---|---|---|---|
| `scripts/WALL_mog3_search.py` (PARI via cypari2 2.19, seed 20261230) | `WALL_mog3_search.out` | filter + [exact] built-ins | 104 s |
| `scripts/WALL_mog3_n2third.py` | `WALL_mog3_n2third.out` | filter | 3 s |
| `scripts/WALL_mog3_galois.py` (SymPy 1.14) | `WALL_mog3_galois.out` | [exact] fibres for the drawn $y_1$ | 1 s |
| `scripts/WALL_mog3_example.py` | `WALL_mog3_example.out` | [exact] | <1 s |
