# Choosing the shifts from the generator: quadratic completion

2026-12-31 UTC · Claude Code (Opus 5.5) · Front 4 · full $P$ ·
[exact] for §1 and the controls, [proof-review] for §§2–3,
[numerical] search data in §4

## 0. Question and tests

[Scalar Norms §3](Wall-Scalar-Norms.md) fixes the shift polynomial
$g$ first and asks for a generator $a$ of $K$ with the right
parity of $g(a)$. For fixed $g$ that is a question about rational
points on curves of genus $m/2-1$, finitely many by Faltings. The
same section names "other lists of shifts" as the remaining
freedom. This note **reverses the order**: choose $a$ first and
build $g$ from the minimal polynomial $F$ of $a$, so that the
numerator test of [Relative Offsets §2](Wall-Relative-Offsets.md)
holds identically.

**Mechanism.** Take $g=Q^2-F R^2/c$ with $Q,R\in\mathbb Q[X]$ and
$c\in\mathbb Q^\times$. Then every root $z$ of $g$ has
$F(z)=c\,(Q(z)/R(z))^2$, so parity is automatic. What is left is
the **tower condition**: the roots of $g$ must lie in a totally
real quadratic tower $J$ ramified only at primes inert in $K$,
with the test set $T$ split, as in Relative Offsets §1.

**Relevance gate (AGENTS §5.1).** Uniform statement: "for every
totally real odd $S_n$ field $K$ in an unbounded set of odd
degrees there are $n-2$ shifts passing the numerator test in such
a tower". By [Global Factors §6](Wall-Global-Factors.md) and
Relative Offsets §3 this gives the wall. Outcomes:

- If the tower condition can be met for every $K$, the wall falls.
- If it fails at a definite layer for a definite reason, that layer
  is the new break point for every route that chooses the shifts
  after the generator.

**Falsifiable tests.** (i) the identity of §1 and the numerator
valuations on a degree-3 control; (ii) whether layer 1 of the
tower is free or costs a Mordell–Weil point (§2); (iii) a
time-boxed degree-7 search (one hour, rule 2(b)/(c)) for an
irreducible octic $g$ that passes the layer-2 condition.

## 1. The identity [exact]

Let $K=\mathbb Q(a)$ with $F=N_{K/\mathbb Q}(X-a)$ of odd degree
$n$. Let $m=2^r$ with $m>n$, $\deg R=(m-n-1)/2$ (an integer since
$n$ is odd) and $Q$ monic of degree $m/2$. Put
$$
     g=Q^2-\frac{F R^2}{c}. \tag{1}
$$
$g$ is monic of degree $m$.

**Lemma 1.** (a) $g(a)=Q(a)^2$. (b) For each root $z$ of $g$ with
$R(z)\neq0$, $F(z)=c\,Q(z)^2/R(z)^2$. (c) If every prime of $c$
lies in $B=\{2\}\cup T\cup\{p\mid\operatorname{disc}F\}$, condition 2
of the square numerator test holds at every root of $g$ at once.

*Proof.* (a), (b) are the polynomial identity $cQ^2-cg=FR^2$.
For (c), outside $B$ the valuation of $F(z)$ is
$v(c)+2v(Q(z))-2v(R(z))$, even. ∎

So all $m\ge n-2$ conjugates of $z$ pass condition 2 together.
This is the same shape as the fixed polynomial of Scalar Norms
§1, where condition 2 is the parity of $C_m(a)$; in (1) that
parity is a square by (a).

**Control.** For $F=X^3-4X+1$ (discriminant 229), $c=5$, $m=4$,
$R=1$, the quartic of §2 with $(c',\delta,\mu)=(1,2,1/3)$ gives
$b=5(z-a)$ with ideal exponents $2^{+2},3^{-2},5^{\pm2},211469^{+2}$:
all even [exact, PARI `idealfactor`;
`scripts/WALL_quadratic_completion_lib.py`].

## 2. Layer 1: where the difficulty goes [proof-review]

Write the first layer of the tower as $J_1=\mathbb Q(\sqrt e)$.
Then $g$ factors over $J_1$ as
$$
    g=A^2-eB^2=(A-\sqrt eB)(A+\sqrt eB), \tag{2}
$$
with $A$ monic of degree $m/2$. (A degree-$m$ polynomial whose
roots generate a 2-tower always has this shape over its first
layer.)

**Case $R=1$, $m=n+1$ (Mumford correspondence).** Subtract (1)
from (2): $(Q-A)(Q+A)=F/c-eB^2$. Put $D=Q-A$. Comparing leading
terms, $\deg D=m/2-1=(n-1)/2$ with leading coefficient $1/(2c)$,
and $D$ divides $F-c'B^2$ where $c'=ce$. So $(D,B\bmod D)$ is a
Mumford pair: a rational effective divisor of degree $(n-1)/2$ on
the twist
$$
    C_{c'}:\ c'y^2=F(x), \tag{3}
$$
of genus $(n-1)/2$. Conversely, a Mumford pair and any
$\mu\in\mathbb Q$ give $B=B_0+\mu D$,
$A=\big((F/c-eB^2)/D-D\big)/2$ and $Q=A+D$.

**Conservation of parity.** $c$ is restricted by Lemma 1(c) and $e$
by the tower condition (ramified only at $K$-inert primes, $T$
split, $e>0$). So $c'=ce$ is confined to finitely many square
classes times the allowed $e$. The zero class only has
representatives built from pairs $(x,\pm y)$, which are not
Mumford pairs unless $y=0$, so it gives degenerate data. Layer 1
therefore asks for **non-degenerate rational divisors on twists
$C_{c'}$ of genus $(n-1)/2$**. That is the same kind of object as
the point test of [Global Factors (9)](Wall-Global-Factors.md#L852)
and Audit (∗): the parity problem was moved, not removed. This
paragraph is a proof sketch [proof-review]; the
correspondence itself is exact algebra.

**Case $m=2n+2$, $\deg R=(n+1)/2$: layer 1 is free.** Choose any
$c'$ and $B'$ with $\deg B'<n/2$, and put
$$
     D=\kappa(F-c'B'^2),\quad \kappa=\tfrac1{2c},\qquad
     B=B'R+\mu D .
$$
Then $FR^2/c-eB^2\equiv R^2(F-c'B'^2)/c\equiv0\pmod D$, so $A,Q$
are defined as above and (1)=(2) with $e=c'/c$ arbitrary. No
rational point is needed.

**The induction is compatible.** Put $G=A+\sqrt e B\in J_1[X]$.
From $D(a)(Q+A)(a)=eB(a)^2$ and $D(a)=-\kappa c'B'(a)^2$ one gets
$G(a)\equiv 2\kappa c'=e$, a square in $K J_1$. So $G$ has the
shape (1) again, now over $J_1$: $G=Q_1^2-FS$ with
$Q_1,S\in J_1[X]$. Checked on four random degree-7 instances with
$\deg g=16$: $G(a)/(2\kappa c')$ is a square in
$K(\sqrt e)$ every time [exact;
`scripts/WALL_quadratic_completion_layer1.py`].

## 3. Two structural facts [proof-review]

**No late repair.** Let $n\ge3$ be odd, $\operatorname{Gal}(\tilde K/\mathbb Q)=S_n$,
and $J\subseteq J'$ totally real 2-towers ramified only at primes
inert in $K$. Let $x\in KJ$ with $N_{KJ/J}(x)\in J^{\times2}$. If
$x$ is a square in $KJ'$, it is a square in $KJ$.

*Proof.* Primes of $\operatorname{disc}K$ ramify in $K$, so they are
not inert; hence $\sqrt{\operatorname{disc}K}\notin J'$ and
$\tilde K\cap J'=\mathbb Q$. So the Galois group of $\tilde K J'$
over $\mathbb Q$ is $S_n\times H$. A subgroup containing
$S_{n-1}\times1$ projects onto $S_{n-1}$ or $S_n$, and its
intersection with $S_n\times1$ is normal in that image and contains
$S_{n-1}$; since $S_{n-1}$ is maximal and not normal in $S_n$, the
subgroup is $S_{n-1}\times H_0$ or $S_n\times H_0$. So every field
between $KJ$ and $KJ'$ is $KJ''$ with $J\subseteq J''\subseteq J'$.
Thus $KJ(\sqrt x)=KJ(\sqrt y)$ with $y\in J$, i.e.
$x\equiv y$ mod $(KJ)^{\times2}$. Taking norms,
$y^n\equiv N(x)$ is a square in $J$, and $n$ is odd, so $y$ is a
square in $J$ and $x$ is a square in $KJ$. ∎

For $x=b(z)$ of Relative Offsets (1) the norm hypothesis holds
($N=f(z)^{1-n}$). So a failed square test can never be fixed by
enlarging the tower afterwards (for example by adjoining
$\sqrt{F(z)}$ or more cyclotomic layers). The shifts and the tower
must be chosen together, which is what (1) does.

**Numerator primes are never inert.** If $p$ is inert in $K$ and
$\mathfrak p\mid p$ is a place of $J$ where $z$ is integral, then
$v_{\mathfrak p}(F(z))=0$: the residue degree of $\mathfrak p$ is a
power of 2, while a root of $F$ mod $p$ generates
$\mathbb F_{p^n}$ with $n>1$ odd. So the odd part of the numerator
of $F(z)$ (or of any $N(D(a))$) sits at non-inert primes. This is
the "slot" reason $c'$ in §2 cannot be absorbed by the tower.

## 4. Computations [exact controls, numerical search]

Rule 2(b)/(c) runs, one hour each. Scripts in
`notes/algebraic/scripts/WALL_quadratic_completion_*.py`, outputs
alongside.

1. **Degree 3, $F=X^3-4X+1$** (`_n3.py`). 163 distinct quartics $g$
   from rational points of twists; 5 had all ramified primes inert
   in $K$; none gave a global square $b$, as expected because the
   local conditions above $B$ were not imposed. Lemma 1 confirmed on
   each [exact].
2. **Degree 3, $F=X^3-2$** (`_n3d.py`). 7909 distinct irreducible
   $g$; 62 (0.8%) had inert-only ramification, a sieve-type
   frequency with no hidden parity obstruction at $m=4$. All 62
   failed local squareness at a dyadic place; squareness above 3
   always held. Consistent with Relative Offsets: the remaining
   condition is local at $B$ [exact per instance].
3. **Degree 7, $F=X^7-8X^5+19X^3-12X+1$** (totally real $S_7$,
   squarefree field discriminant 34554953; `_n7.py`). Case $R=1$,
   $m=8$, layer 1 from the seven known rational points of twists
   (3). 905520 trials, 117398 with all 8 roots real, 2 passed the
   layer-2 resolvent test. Both are reducible: they contain the
   cyclic quartic $X^4-X^3-4X^2+4X+1$ ramified at 3 and 5, which are
   not inert in $K$ (`_hit7.py`). **No valid inert-only octic
   tower was found** [numerical search; factorizations exact].

4. **Degree 3, wider run** (`_n3e.py`, more $c,c'$ and $\mu$). 39181
   distinct $g$, 326 (0.83%) inert-only, and **none** square at all
   dyadic places (so none square). Here 2 is totally ramified in $K$;
   condition 1 of the numerator test (poles above 2) was not imposed,
   and it is not obtained for free. So the dyadic condition must be
   built into $Q$, not hoped for [exact per instance].

## 5. Break point and wall impact

Layers $\ge2$ ask for $e_1\in J_1$ with $J_1(\sqrt{e_1})$ Galois over
$\mathbb Q$, totally real and ramified only at $K$-inert primes. In
terms of (2) this is a resolvent-root condition on the coefficients
of $A\pm\sqrt eB$: a **thin** condition, not a parity condition.
The parameter count suggests that the variety of solutions of all
layers is of general type once $m\ge8$ (a rough Kodaira estimate
$-9+3.5+7>0$ for the first nontrivial case) [heuristic, untested].
Test 3 is weak evidence for this: two degenerate hits in $9\cdot10^5$
trials.

**New break point (QC-tower):** for $m=2n+2$, find $c',B',\mu$ and
$R$ such that $G=A+\sqrt e B$ splits further over a totally real
2-tower ramified only at $K$-inert primes, uniformly in $K$.
Layer 1 is free and the parity propagates (§2). **Correction
(§6.1):** this free layer is only a base change, so the parity
condition has not disappeared; it reappears one layer up. What remains is a
tower condition on polynomials built from $F$ (they still depend
on $a$ through $D$ and $A$). Whether this point is strictly smaller
in the sense of AGENTS §5.7–5.8 depends on whether the higher
layers are as thin as the heuristic says; if they are, the route
is closed for the same reason as fixed shifts (finitely many
solutions expected), and the note records that as the likely
outcome.

**Does the wall move?** No. The note settles that, if the shifts
are built from the generator, parity costs nothing and layer 1
costs nothing (for $m=2n+2$). It leaves the higher tower layers
open, and the searches found no example. General acquisition in
$P_{\rm Alg}$ stays open; nothing changes for $M$ or $M_8$; no Lean
changes.

## 6. Follow-up: what the higher layers are (same day)

### 6.1 Free layers are base changes [proof-review]

For $\deg g=2n+2$, §2 writes $g=N_{J_1/\mathbb Q}(G)$ with
$G\in J_1[X]$ of degree $n+1$ and $G(a)$ a square in $KJ_1$. So
$G=Q_1^2-FS$ over $J_1$, and every root of $G$ already passes the
parity. The open task for $G$ over $J_1$ is exactly the task for
$\deg g=n+1$ over $\mathbb Q$: split it into two halves over a quadratic
extension, i.e. a Mumford pair on a twist of $C$, now over $J_1$.
In general, layers whose remaining degree exceeds $n$ can be filled
from Riemann–Roch ($Q+wR$ on $C_c$), but they only move the base
field. The first layer of remaining degree $\le n+1$ always asks for
a non-degenerate divisor class on a twist of
$C_c:\ c\,y^2=F(x)$ over the current tower field. So §2's
"conservation of parity" holds at every depth, and the free layer of
§2 is not progress toward QC-tower.

Equivalently: shifts from quadratic completion are the points of
$C_c$ over admissible towers, with $x$ generating. Points over the
quadratic step $J_r=J_{r-1}(\sqrt e)$ are either hyperelliptic pairs
$(x,\pm y)$ with $x\in J_{r-1}$, which push the parity down one layer
(by the slot fact of §3), or non-hyperelliptic quadratic points,
which are $J_{r-1}$-points of $W_2-2\infty\subset{\rm Jac}(C_c)$. For
$g(C)=(n-1)/2\ge3$ these are finite for each fixed $J_{r-1}$
(Faltings), so infinitely many candidates need Mordell–Weil growth
along towers. This is the same kind of requirement as the
infinite-order class in Global Factors (10).

### 6.2 QC-tower is a node already on the map [proof-review]

Relative Offsets §1 turns shifts passing the numerator test into
columns that are squares **up to a scalar of $J$**: $z-a\in
F(z)\,(KJ)^{\times2}$. So any success of quadratic completion with
$n-2$ shifts gives a rational point on a twist of
$X_{n,n-2}/(N_h\rtimes G)$ of [Joint Variety](Wall-Joint-Variety.md)
§1, with $G$ a 2-group acting on the columns and **no rational
columns** ($r_0=0$). The quadratic-completion polynomials are a
parametrization of candidate points of that variety, not a new
variety. Its Kodaira dimension at $r_0=0$ is not settled in
[Canonical Forms](Wall-Canonical-Forms.md) or
[C2 Induction](Wall-C2-Induction.md), which treat $r_0\ge1$ (proved
for $r_0=3$, open for $r_0=1,2$ once $n\ge20$). So break point
QC-tower **merges** with the open quotient question at $r_0=0$; do
not treat it as a separate route.

### 6.3 The norm-level variety for a fixed helper field [numerical LP, proof-review]

Before descent the condition is only on norms:
$$
 W_{n,m}:\quad s_j^2=\prod_{i=1}^n (Y_i+z_j)\quad(1\le j\le m),
$$
a $(\mathbb Z/2)^m/\langle\mathbf 1\rangle$ Kummer cover of $\mathbb P(V)$, i.e.
$X_{n,m}/H$ with $H$ the sign changes that flip an even number of
entries in each column. $X_{n,m}\to W_{n,m}$ is étale in codimension 1,
so $K$ has the same degree $d=(n-2)(m-2)-2$. On the De Concini–Procesi
model, $E_F$ ($F=L_{A,B}$) is branched iff $a$ is odd and $B\ne[m]$.
In base units $K_{\widetilde W}=\beta^*\mathcal O(\delta)-\sum\varepsilon_FE_F$ with
$\delta=d/2$ and $\varepsilon_F=((a-2)(b-2)-[\text{branched}])/2$.
Singularities are canonical by the support argument of Joint
Variety §2.2. The test-divisor LP of Joint Variety §2.3, with
symmetric weights on $Y_i-Y_k$, $z_j-z_l$ and $Y_i+z_j$, gives $t>1$
for all $m\ge5$ at $n\in\{5,7,9,11,15,21,31,51,101\}$ (margins about
$1/n^2$), and fails at $m=3$
(`scripts/WALL_quadratic_completion_lpW.py`, float LP: **[numerical]**,
exact rational recheck pending). So for a fixed helper field the
norm-level condition is already of general type once $m\ge5$. This
extends Joint Variety Theorem B (fixed fields) from honest squares
to norms. It is a scoped no-go for fixed $J$ only and says nothing
about varying $J$.

### 6.4 Status

The wall did not move. Quadratic completion is a useful
parametrization of candidate shifts (parity is free, and layers
above degree $n+1$ are free), but every candidate still needs a
non-degenerate class on a twist of $C$ over a tower field, and
the successful outputs are points of the $r_0=0$ quotient of the
Joint Variety. Next constructive step if this line is resumed:
look for Mordell–Weil growth of ${\rm Jac}(C_c)$ along admissible
2-towers that lands on $W_2-2\infty$ (§6.1). Do not rerun bigger
searches of §4.
