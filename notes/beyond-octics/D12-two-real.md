# Degree twelve with two real roots: the line in $V(p_1,p_3,p_5)$

2026-12-30 UTC · Claude Code (Opus 5.5) · beyond octics, full $P$ (separate track; `AGENTS.md` §5 does not apply)

**Question** (open question 1 of [Level11-modular](Level11-modular.md)). Is every real root of a degree-12
polynomial over $P$ with exactly two real roots in $P$?

**Mechanism tested.** A $P$-line in $V(p_1,p_3,p_5)$, then a binary septic, then the Bézier crossing
(sextic graph $\times$ $(t^2,e_9t^3+e_{11}t)$). First test: does the Witt-index geometry give the line?

**Outcome.**
1. **The endpoint works [proof-review].** A $P$-line in $V(p_1,p_3,p_5)$ for every real field of degree 12
   and signature (2,5) would answer the question yes (§1).
2. **The real geometry does not block it [numerical].** In signature (2,5) the real lines on $V(p_1,p_3,p_5)$
   include a smooth family of the expected dimension 8 with no coordinate relations. Real lines pass through
   generic real points (§2).
3. **The Witt route does not give the line [proof-review, numerical].** The trace form's Witt index 5 plays
   no role. The relevant forms are a pencil of two quadrics on an 8-dimensional space. Successive square-root
   steps reach a doubly isotropic subspace of dimension at most 2. Four residual forms of degrees 3, 3, 4, 5
   must then vanish at once. In degree 10 one binary cubic was left (§3). The break point is a $P$-point on the
   curve $C_u$ of lines through a $P$-point $u$. $C_u$ has degree at most 720 in $\mathbb P^7$.

The question stays **open**. Its level-11 motivation is gone: [Level 11 by a sextic](Level11-sextic.md) already
gives 11-division by another route.

## 1. The endpoint [proof-review]

**Proposition 1.** Suppose every real field $K\supset P$ of degree 12 with two real embeddings has a
2-dimensional $P$-subspace $L\subset K$ with $T(v)=T(v^3)=T(v^5)=0$ for all $v\in L$
($T=\mathrm{Tr}_{K/P}$). Then every real root of every degree-12 polynomial over $P$ with exactly two
real roots lies in $P$.

*Proof.* Let $\alpha$ be such a root with minimal polynomial $m$ over $P$, so $\deg m\le12$.
- $\deg m\le10$: [AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean) [Lean].
- $\deg m=11$: $m$ has an odd number of real roots, at most 2. So it has one real root and five pairs.
  [Sextic reach](Sextic-reach.md) Theorem 1 covers this [proof-review].
- $\deg m=12$: $K=P(\alpha)$ has signature (2,5). Take $L=\langle y,z\rangle$. The binary septic
  $T((\lambda y+\mu z)^7)$ has a nontrivial zero over $P$: either $T(z^7)=0$, or set $\mu=1$ and take a real
  root of an odd-degree polynomial of degree $\le 7$ (in $P$ by D10). Put $w=\lambda y+\mu z\ne0$. Then
  $p_1=p_3=p_5=p_7=0$ at $w$. By Newton's identities $e_1=e_3=e_5=e_7=0$, so
  $$\chi_w(t)=E(t^2)-(e_9t^3+e_{11}t),\qquad E(x)=x^6+e_2x^5+e_4x^4+\dots+e_{12}.$$
  Use [poly_graph](../../Pptc/Defs.lean#L239) for $y=E(x)$: degree 6 with coefficients in $P$.
  Cross it with the cubic Bézier $(t^2,e_9t^3+e_{11}t)$ on a rational window that isolates $t_0=w$. This is
  the B5 readout of [D9–D10 §5.1](D9-D10-quintic-graphs.md) with one more even coefficient. It gives $w\in P$.
  Then $0=T(w)=12w$, a contradiction. $\square$

The endpoint itself is not restricted to signature (2,5). Only the existence of the line is in question.

## 2. Real lines exist and are generic [numerical]

Coordinates $K_{\mathbb R}=\mathbb R^2\times\mathbb C^5$. A line $\langle y,z\rangle$ lies in $V(p_1,p_3,p_5)$
iff $T(y^az^b)=0$ for $a+b\in\{1,3,5\}$. That is 12 equations on $G(2,12)$ (dimension 20), so the
expected dimension is 8.

[d12_lines_r2.py](scripts/d12_lines_r2.py) ([out](scripts/d12_lines_r2.out)) and
[d12_lines_r2_classify.py](scripts/d12_lines_r2_classify.py) ([out](scripts/d12_lines_r2_classify.out)):
least squares from random real starts. All 400 starts converge. Of 200 classified lines:

| Kind | Count | Jacobian rank |
|---|---|---|
| generic: no zero coordinate, no $\sigma_i=\pm\sigma_j$ along the line, $p_7\not\equiv0$ | 173 | 12 |
| one pair $\sigma_i=-\sigma_j$ | 2 | 12 |
| inside $V(\text{all odd } p_k)$ | 25 | 10 or 12 |

**The anti-invariant components.** Let $\tau$ be an $\mathbb R$-algebra involution of $K_{\mathbb R}$, for
example swapping the two real factors and conjugating each complex one. Its $(-1)$-eigenspace $Z_\tau$ lies
in $V(p_1,p_3,p_5,\dots)$, since $T(\tau x)=T(x)$. For this $\tau$, $\dim Z_\tau=6$. Lines in $Z_\tau$ form a
$G(2,6)$, also of dimension 8, so these are components of the real Fano scheme. They have **no** $P$-points
when $K$ is a field: a $P$-point $w$ there has an even $\chi_w$, so $P(w^2)$ is a proper subfield of degree 6
(or $w^2\in P$), and $K$ is primitive [proof-review]. More generally, for a Galois group that is
2-transitive, no $P$-line has $\sigma_i=\pm\sigma_j$ along it: Galois conjugation would spread the relation to
every pair. This is the same argument as the Σ-avoidance lemma of [D9 session 3](D9-session-3.md).

The 173 generic lines are smooth points of a component of dimension 8, with none of these relations. Unlike
$H_4$ at $r=7,9$ in degree 9, the real geometry gives no obstruction. Whether a $P$-line exists is
purely a question of $P$-rationality.

**Lines through a point.** For a real $u\in V(p_1,p_3,p_5)$ with $k\in\{0,1,2\}$ positive real coordinates,
[d12_witt_pencil.py](scripts/d12_witt_pencil.py) ([out](scripts/d12_witt_pencil.out)) finds real points on
the curve $C_u$ of lines through $u$ in 27 to 59 of 60 starts, for each of nine points $u$.
Residuals on the full 12 conditions are $\le10^{-12}$.

## 3. The Witt route and its break point

### 3.1 The trace form is not the right form

On $H=\ker T$ the trace form $p_2$ has signature (6,5), Witt index 5. A totally $p_2$-isotropic $E$
($\dim 5$) gives $p_1=p_2=0$ on $E$, but $p_2$ is not among the conditions. On $\mathbb P(E)=\mathbb P^4$ a line
on $V(p_3,p_5)$ has expected dimension $2\cdot3-4-6=-4$. So this geometry does not supply the line
[heuristic: dimension count].

### 3.2 The forms that do enter

Fix $u\in V(p_1,p_3,p_5)$. The line $\langle u,v\rangle$ lies in $V(p_1,p_3,p_5)$ iff $v$ lies in
$S=\{T(v)=T(u^2v)=T(u^4v)=0\}$ and

$$Q_1=T(uv^2),\ Q_3=T(u^3v^2),\quad C_0=T(v^3),\ C_2=T(u^2v^3),\quad D_1=T(uv^4),\quad F=T(v^5)$$

all vanish. Expanding $v+cu$ shows that each form is well defined on $S/u$ modulo the earlier ones. For
example $C_0(v+cu)=C_0(v)+3cQ_1(v)$ and $D_1(v+cu)=D_1+4cC_2+6c^2Q_3$. So $C_u\subset\mathbb P(S/u)=\mathbb P^7$
is cut out by 2 quadrics, 2 cubics, a quartic and a quintic. It is a curve of degree $\le 2\cdot2\cdot3\cdot3\cdot4\cdot5=720$.

In D10 the analogue was one quadric $Q_u$ and one cubic in $\mathbb P^{n-4}$. An isotropic plane $W$ of $Q_u$
reduces the cubic to a binary cubic, which always has a zero. That is the whole mechanism.

### 3.3 What the square-root steps reach [numerical, proof-review]

Lemma 2 of [D9–D10](D9-D10-quintic-graphs.md) gives $Q_1$ on $K_{\mathbb R}$ the signature $(k+5,7-k)$.
$Q_3$ has the same signature, since $u^3$ has the same signs as $u$. On $S/u$ ($\dim 8$) each index drops by at
most 3. The script finds:

| $k$ | sig $Q_1$ on $S/u$ | sig $Q_3$ on $S/u$ | $\dim W_1$ (max $Q_1$-isotropic) | sig $Q_3\vert_{W_1}$ | doubly isotropic dim |
|---|---|---|---|---|---|
| 0 | (2,6), (3,5) | (3,5) | 2–3 | (1,1), (1,2), (2,1) | 1 |
| 1 | (4,4), (5,3) | (4,4) | 3–4 | (2,1), (2,2) | 1–2 |
| 2 | (4,4), (5,3) | (5,3) | 3–4 | (1,2), (2,2) | 1–2 |

So two Witt steps by square roots give a $P$-subspace $W_2$ of dimension $\le2$ on which $Q_1=Q_3=0$.
On $\mathbb P(W_2)\cong\mathbb P^1$ the four binary forms $C_0,C_2,D_1,F$ (degrees 3, 3, 4, 5) would all have
to vanish at one point. Generically they have no common zero.

No linear trick fixes this. The pencil $Q_1-\lambda Q_3$ has 8 distinct roots in all 15 samples, so $Q_1=Q_3=0$
is a smooth complete intersection in $\mathbb P^7$. Its linear subspaces have dimension at most 3. On such a
$\Lambda\cong\mathbb P^{\le3}$ four further forms are overdetermined. The maximal ones are the 64 $\mathbb P^3$'s of a generic pencil. They are not $P$-rational in
general, and by the count they meet $C_u$ only for special $u$ [heuristic]. Any linear
subspace of proj. dimension $\ge4$ that meets $C_u$ in a finite set would need Bézout degree
$3\cdot3\cdot4\cdot5=180$. The rule "transverse real solutions of Bézout degree $\le10$ are in $P$"
([Sextic reach §1.1](Sextic-reach.md)) is far from that.

### 3.4 Break point

> **(B12)** Find a $P$-point $u\in V(p_1,p_3,p_5)$ and a $P$-point on the curve $C_u$, or more generally a
> $P$-point on the 8-dimensional generic component of the Fano scheme of lines on $V(p_1,p_3,p_5)$.

$P$-points $u$ are available: Steps 1–4 of D9–D10 work for $n=12$, since $(*)$ holds. The obstruction is
the curve. For a fixed $u$, a $P$-point on $C_u$ in a tower of real steps of degree $\le10$ needs a $P$-rational
map from $C_u$ to $\mathbb P^1$ of low degree. A curve of degree up to 720 in $\mathbb P^7$ is not expected to
have one [heuristic]. Varying $u$ is the same problem on the incidence variety of dimension 9.

Hamilton–Sylvester counts point the same way. Making four forms of degrees 2–4 vanish identically on a
line needs far more than 8 variables. Degree 12 is well below the range where Brauer-type descent works.

## 4. Scope and next tests

- **Settled here:** the endpoint (Proposition 1, [proof-review]); the absence of a real obstruction in
  signature (2,5) ([numerical]); the failure of the isotropic-subspace mechanism, by the explicit count
  in §3.3.
- **Not settled:** degree 12 with two real roots, and unrestricted D12. Nothing here bears on the wall.
- **Next mechanisms** (none tested):
  1. *Codimension-one endpoints.* The egg and odd-trace families of
     [Sextic interactions §2](Sextic-interactions.md) and [Odd traces](Odd-traces-11-12.md) have codimension 1
     in degree 12, against 4 for $V(p_1,p_3,p_5,p_7)$. A $P$-point on a hypersurface comes from a line and
     one auxiliary equation of its degree. The test is the degree of the egg hypersurface in Tschirnhaus
     coordinates at signature (2,5), after fixing the pole, and whether a $P$-line meets it in a factor of
     degree $\le10$ with a real root.
  2. *Planes with a factoring quintic.* A $P$-plane $\Pi\subset V(p_1,p_3)$ on which $p_5$ factors as
     linear $\times$ quartic contains the line. That is 4 conditions on a 14-dimensional family of planes. Even
     $P$-planes in $V(p_1,p_3)$ need a line on a cubic surface (27 lines, the
     [Nonic-five-cubic](../algebraic/Nonic-five-cubic.md) obstruction), so this looks no easier.

## Files

- [scripts/d12_lines_r2.py](scripts/d12_lines_r2.py) → `.out`: real lines on $V(p_1,p_3,p_5)$, signature (2,5) [numerical].
- [scripts/d12_lines_r2_classify.py](scripts/d12_lines_r2_classify.py) → `.out`: classification by coordinate relations [numerical].
- [scripts/d12_witt_pencil.py](scripts/d12_witt_pencil.py) → `.out`: signatures of the pencil, Witt steps, real points of $C_u$, genericity of the pencil [numerical].

Runtime about one minute in all (NumPy/SciPy, double precision).
