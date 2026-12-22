# D9 over $P$, session 1: case list, $r\le3$ transfer, decisive steps, one uniform target

2026-12-22, Claude Code. Track: `notes/beyond-octics/` (separate track; `AGENTS.md` §5 does not apply).
Notation: $P$ = all `PConstructible` reals, $P_{\mathrm{Alg}}=P\cap\overline{\mathbb Q}$. Scripts:
`notes/beyond-octics/scripts/d9_basics.py`, `notes/beyond-octics/scripts/d9_h4_lines.py`.

**Goal (D9).** Every real root of a degree-9 polynomial with coefficients in $P$ lies in $P$.

## 0. Outcomes

| # | Statement | Tag |
|---|---|---|
| 1 | Over $P$, D9 reduces to three cases: $A_9$ with $r=5$, $S_9$ with $r=7$, and $r=9$ for $G\in\{\mathrm{PSL}(2,8),\mathrm{P\Gamma L}(2,8),A_9,S_9\}$. Solvable and imprimitive nonics over $P$ are done for every $r$. | [exact] group table; [proof-review] solvable and imprimitive cases over $P$ |
| 2 | The $r\le3$ theorem (S48) holds over $P$ as written: no step uses that the base is algebraic. One caveat: the last step uses the engine $x^9=$ quartic, but Lean has only $x^8=$ quartic (`Pptc/Octic/Engine.lean`). The exponent-9 version is the same proof. | [proof-review] transfer; S48 chain [proof-audited][interval]; engine gap recorded |
| 3 | **Decisive-step lemma (signature form).** In any tower of $P$-operations, the step that makes $f$ reducible has degree $\ge9$. If it has degree exactly 9, it constructs a real root of $f$ outright, and its polynomial has the same number $r$ of real roots as $f$. Transcendental steps are never decisive. | [proof-review] |
| 4 | Consequences: degree-$\le8$ steps, nonic steps with $r'\ne r$, and $x^9=$ quartic (at most 5 real roots) are never decisive for $r\in\{7,9\}$. A decisive degree-9 engine is used only through a Tschirnhaus point $y\in K$, so the Tschirnhaus-variety framework is forced for degree-9 engines. | [proof-review] |
| 5 | **One uniform target for all open cases.** The D_K engine (cubic Bézier $\times\,y=x^3$) has 9 real roots on an open set (totally real points of $X_K$ are abundant). So D9 over $P$ follows from: *for every primitive nonic field $K$ over $P$ with $r\ge5$, the quartic $H_4(K)=\{p_1=0,\ 6p_4=p_2^2\}\subset\mathbb P^7$ contains a $P$-line in general position*. | [exact] normal form; [numerical] real points; reduction [proof-review] |
| 6 | Attempt on item 5 through lines through a point and the two plane rulings of the second-order quadric. It breaks at a $P$-point on a curve $\Gamma_Q$ (the Fano curve of lines on a $(2,3)$ complete intersection threefold). Its natural maps to $\mathbb P^1$ have expected degree about 189, so this is not a usable chain. | [proof-review] chain; [heuristic] degree count |
| 7 | Real-feasibility test for item 5: real lines on $H_4$ exist off the diagonals in **every** signature $r\in\{1,3,5,7,9\}$ (§4.4). The only obstruction left is $P$-rationality. | [numerical] |
| 8 | Cone test (§5): $\mathbb P^3$-sections of $H_4$ that are cones over plane quartics would give $P$-lines by quartic steps. Expected dimension $-1$; 30 numerical starts at $r=9$ found only degenerate solutions. Route closed, up to search size. | [numerical] |

---

## 1. Case list over $P$

Complex conjugation acts on the roots as an involution (or trivially). So $r$ is its number of fixed
points. Script (A) of `d9_basics.py` enumerates the involutions [exact]:

| $G$ (primitive, degree 9) | possible $r$ | status over $P$ |
|---|---|---|
| affine (solvable, $\le\mathrm{A\Gamma L}(1,9)$, $\le\mathrm{AGL}(2,3)$) | 1, 3, 9 | **done** (solvable, below) |
| $\mathrm{PSL}(2,8)$ (order 504) | 1, 9 | $r=1$ done (S48); **$r=9$ open** |
| $\mathrm{P\Gamma L}(2,8)$ (order 1512) | 1, 9 | $r=1$ done; **$r=9$ open** |
| $A_9$ | 1, 5, 9 | $r=1$ done; **$r=5$, $r=9$ open** |
| $S_9$ | 1, 3, 5, 7, 9 | $r\le3$ done; $r=5$ reduces to $A_9$ over $F(\sqrt{\operatorname{disc}})$ (disc $>0$ when $s$ is even); **$r=7$, $r=9$ open** |

**Solvable nonics over $P$** [proof-review]. Let $g$ have solvable Galois group over a subfield
$F\subseteq P$. The splitting field lies in a radical tower over $F(i)$. Each element of $P(i)$ has
all its complex $p$-th roots in $P(i)$:
$(\rho e^{i\varphi})^{1/p}=\rho^{1/p}(\cos\tfrac{\varphi}{p}+i\sin\tfrac{\varphi}{p})$, where
$\rho=|a|$ uses a square root, $\varphi=\operatorname{atan2}$, and $P$ is closed under power curves,
$\arctan$, $\cos$ and $\sin$ (`engines-and-ppt-primitives.md` §1.2 rules 5, 6). By induction the
splitting field lies in $P(i)$, and its real elements lie in $P(i)\cap\mathbb R=P$. This uses the
transcendental closure of $P$. For $P_{\mathrm{Alg}}$ the analogue is only Lean-proved over $\mathbb Q$
($L\subseteq P$).

**Imprimitive nonics.** Let $\alpha$ be a real root with block field $E=F(h(\alpha))$ of degree 3.
Then $h(\alpha)$ is a real root of a cubic over $F$, and $\alpha$ is a real root of a cubic over the
real field $F(h(\alpha))\subseteq P$. Reducible nonics split into degree $\le8$.

## 2. The $r\le3$ case holds over $P$

S48.1 (`notes/imports/RealAlgebraicsProject/claude/Sessions 47-48 results (frozen).md`) is stated for
the old $P$, i.e. $P_{\mathrm{Alg}}$. I went through it line by line to see what it uses about the base
field $F$:

| step of S48.1 | what it uses about $F$ | holds for $F=P$? |
|---|---|---|
| uniformity: $K\otimes_F\mathbb R\cong A$, $K$ dense in $A$ | $\mathbb Q\subseteq F\subseteq\mathbb R$ | yes |
| (a) $P$-points of $V_3$ accumulate at $Q^\*$: an indefinite ternary form over $F$ is isotropic; real root of a binary sextic | $F$ Euclidean; closed under real roots of degree $\le6$ | yes (square roots; `root_Pconstructible_deg8_coeffs`) |
| (b) simple real root of a quintic; a quaternary form of inertia $(2,2)$ is hyperbolic over $F$ | degree $\le5$; Euclidean | yes |
| (c) a conic with a real point is $F$-rational; real root of a binary sextic | Euclidean; degree $\le6$ | yes |
| (d) real root of a quartic | degree $\le4$ | yes |
| (e) $\operatorname{charpoly}(y)=x^9+c_4x^4+\dots+c_0$ has its real roots in $F$-closure | engine $x^9=$ quartic over $F$ | see below |
| primitive $\Rightarrow$ $K=F(y)$ | $y\ne0$, $p_1(y)=0$, so $y\notin F$ | yes |

Nothing uses algebraicity of $F$, so S48 holds over $P$ [proof-review for the transfer; the chain itself
is proof-audited (S112.4) with the interval certificate `cert48.py`].

**Engine gap.** `FRONTS/engines-and-ppt-primitives.md` row T1 says "`power_law 9` × $P$-quartic `[Lean]`".
In Lean the engine is `powerLaw_quartic_root_PConstructible` (`Pptc/Octic/Engine.lean:140`), and it
has the exponent **8** hard-coded. The exponent-9 version is the same proof: `power_law 1 9` in place of
`power_law 1 8`. For a negative root $\beta$, $\gamma=-\beta>0$ satisfies $\gamma^9=-Q(-\gamma)$, which is
again a quartic. The $c_4=0$ case uses `powerLaw_cubic_root_Pconstructible`, which is already
$n$-general. So T1 at exponent 9 is [proof-review, routine], not [Lean]. Formalizing it is a small
change, but formalization is parked (`FRONTS/lean-queue.md`).

## 3. Decisive-step lemma (signature form) [proof-review]

**Setting.** $E\subset\mathbb R$ is a field, and $f\in E[x]$ is irreducible of degree $n$, with
splitting field $N_f\subset\mathbb C$, group $G$, and $r$ real roots. Assume:

> (★) every subgroup of $G$ of index $<n$ is transitive, and every subgroup of index $n$ is a point stabiliser.

(★) holds for $A_n,S_n$ ($n\ge5$, $n\ne6$), for $\mathrm{PSL}(2,8)$ (minimal index 9; its index-9
subgroups are the Borels), and for $\mathrm{P\Gamma L}(2,8)$. For $\mathrm{P\Gamma L}(2,8)$: a subgroup
$H$ of index $<9$ meets $\mathrm{PSL}(2,8)$ in index $<9$, hence contains it, hence is transitive.
Index-9 subgroups have order 168. $\mathrm{PSL}(2,8)$ has no subgroup of order 168, since its maximal
subgroups are $2^3{:}7$, $D_{18}$ and $D_{14}$. So an order-168 subgroup is the maximal
$2^3{:}7{:}3$, the point stabiliser.

**Lemma.** Let $\beta\in\mathbb R$, and suppose $f$ is irreducible over $E$ but reducible over $E(\beta)$.
1. $\beta$ is algebraic over $E$, and $E':=E(\beta)\cap N_f$ satisfies $[E':E]\ge n$.
2. If $[E(\beta):E]\le n$, then $E(\beta)=E(\alpha_j)$ for a **real** root $\alpha_j$ of $f$. So the step
   constructs a real root of $f$ outright ($\alpha_j\in E(\beta)$), and the minimal polynomial of $\beta$
   has exactly $r$ real roots.

*Proof.* If $\beta$ is transcendental over $E$, then $E$ is algebraically closed in $E(\beta)$ and $f$ stays
irreducible (Gauss). So $\beta$ is algebraic. By natural irrationalities,
$\operatorname{Gal}(N_fE(\beta)/E(\beta))\cong\operatorname{Gal}(N_f/E')=:H$. Then $f$ is reducible over $E(\beta)$
iff $H$ is intransitive, so by (★) $[G:H]\ge n$, which is (1). If moreover $[E(\beta):E]\le n$, then
$E(\beta)=E'$ and $[G:H]=n$, so $H=G_{\alpha_j}$ by (★) and $E(\beta)=E'=E(\alpha_j)$. Since
$E(\beta)\subset\mathbb R$, $\alpha_j$ is real. The minimal polynomial $g$ of $\beta$ has roots indexed by
$G/H\cong G/G_{\alpha_j}$, compatibly with complex conjugation, so $g$ and $f$ have the same number of real
roots. $\square$

**Scope.** Any tower in which each step adjoins one real number, algebraic or not, over the field built so
far. Every operation of $P$ (curve crossings, $\exp$, $\log$, trig, arc length) is such a step. The
lemma is about the step that splits $f$; earlier steps are arbitrary.

**Relation to the ledger.** `Wall-Loop3.md` "First-$A_D$-step lemma" gives the degree bound $\ge D$ for the
first $A_D$-step. New here: the equality case (degree $n$ $\Rightarrow$ same stem field, same signature);
transcendental steps; and $\mathrm{PSL}(2,8)$ and $\mathrm{P\Gamma L}(2,8)$.

**Consequences for D9** (with $n=9$):
- Steps of degree $\le8$ are never decisive. Neither are transcendental steps, nor nonic steps with
  $r'\ne r$. In particular the enlarged step set of S48.3 (nonics with $\le3$ real roots) can serve the
  open cases only as auxiliaries.
- $x^9=$ quartic (at most 5 real roots, by Rolle) can be decisive only for $r\le5$. The odd engine $tQ(t^2)=c$
  (T2), D_K, Row G, the PH offset and Engine S can reach $r=9$.
- A decisive engine of degree exactly 9 is applied to a polynomial with the stem field $K$ of $f$, i.e. to
  $\operatorname{charpoly}(y)$ for some $y\in K\setminus P$. So for degree-9 engines a construction is
  **exactly** a $P$-point $y$ on the engine's Tschirnhaus variety $X_K$. This is forced, not a choice of
  method. Only engines of degree $>9$ (Engine S at $2p\ge10$, Row EQ, offsets of higher degree) can escape,
  and then only through a degree-$\ge9$ subfield $E'\subseteq E(\beta)$ inside $N_f$.

## 4. One uniform target: lines on $H_4(K)$

### 4.1 The D_K normal form [exact]

A cubic Bézier $(x(t),R(t))$ with $P$-control points crosses the power curve $y=x^3$ where
$x(t)^3=R(t)$, a degree-9 equation in $t$. Translate $t$ so that $x(t)=t^3+bt+c$. A monic nonic $\chi$ has
the form $x(t)^3-R(t)$ with $\deg R\le3$ iff $e_1=0$ and

$$Q_4:=e_4-\tfrac13e_2^2=0,\qquad Q_5:=e_5-\tfrac23e_2e_3=0,$$

with $b=e_2/3$ and $c=-e_3/3$. In power sums (with $p_1=0$): $Q_4=\tfrac{1}{24}p_2^2-\tfrac14p_4$ and
$Q_5=\tfrac15p_5-\tfrac1{18}p_2p_3$ (`d9_basics.py` (B)). So
$X_K=\{p_1=0,\ 6p_4=p_2^2,\ 18p_5=5p_2p_3\}\subset\mathbb P(K)$, a $(4,5)$ complete intersection 5-fold
in $\mathbb P^7$ of degree 20. This agrees with the ledger row $D_K$.

A $P$-point $y\in X_K$, $y\ne0$, gives $\chi_y=x(t)^3-R(t)$ over $P$. Each real root $t^\*$ is the parameter of
an isolated crossing of a $P$-Bézier with $y=x^3$. So $x(t^\*)\in P$, then $t^\*\in P$ by a cubic, and the
real roots of $f$ follow as polynomials in $t^\*$ over $P$ ($K=P(y)$, primitive).

### 4.2 Real reach [numerical]

`d9_basics.py` (C): least squares from 2000 random starts finds 1251 totally real points of $X_K$ with
pairwise distinct coordinates (minimum gap up to 0.08 at $p_2=1$). Consistency check: on $\{p_1=0\}\subset\mathbb R^9$,
$\min p_4/p_2^2\approx0.1167<1/6$, so $6p_4=p_2^2$ meets the totally real locus. So D_K is decisive-capable
for $r=9$. The ledger already records "closes every $r$" for this row.

### 4.3 The target, and the real-feasibility test

$Q_5$ has odd degree. On any $P$-line $\ell\subset H_4:=\{p_1=0,\ 6p_4=p_2^2\}$, $Q_5|_\ell$ is a binary
quintic over $P$, which has a real root, simple for $\ell$ in general position. That root is a $P$-point
of $X_K$. Hence:

> **(T-D_K)** For every primitive degree-9 field $K$ over $P$ with $r\ge5$ real places, $H_4(K)$ contains a
> $P$-line $\ell$ on which $Q_5|_\ell$ has a simple real root at a point $y$ with $\operatorname{charpoly}(y)$ separable.

**(T-D_K) ⇒ D9 over $P$** (with §1 and §2) [proof-review]. A $P$-line automatically avoids the diagonals
$\{y_i=y_j\}$: a $P$-line inside one would consist of elements of $K$ fixed by an embedding-swap, hence
of elements of $P$ with trace 0, i.e. 0.

$H_4$ is a quartic 6-fold, Fano of index 4. $P$-points on it are easy: a $P$-line meets it in 4 points.
$P$-*lines* on it are the issue. Its Fano variety of lines $F(H_4)$ has dimension 7 and, for a smooth
quartic in $\mathbb P^7$, $K_F=\mathcal O_F(10-8)=\mathcal O_F(2)$: general type. ($H_4$ is singular
exactly where $y$ takes $\le3$ values; that does not change the expectation.)

**Necessary condition, tested.** Real lines on $H_4\otimes\mathbb R$ must exist off the diagonals, for each
signature $r$. For $r=5$ this is the analogue of S45.1, which killed lines in $V_3$. Script:
`d9_h4_lines.py` (least squares on pairs $(u,v)$, five coefficient conditions plus a gauge; relative
root gap on seven sample points of the line). Result: *see §4.4*.

### 4.4 Result of the real-lines test

`d9_h4_lines.py` (output `d9_h4_lines.out`), 120 random starts per signature [numerical]:

| $r$ | real lines on $H_4$ off the diagonals | best minimum relative root gap on the line |
|---|---|---|
| 9 | 109 / 120 | 0.054 |
| 7 | 111 / 120 | 0.055 |
| 5 | 119 / 120 | 0.098 |
| 3 | 120 / 120 | 0.12 |
| 1 | 120 / 120 | 0.16 |

So real lines on $H_4$ exist in every signature, including $r=7$ and $r=9$, with the 9 roots separated
along the line. There is **no real (S45.1-type) obstruction** to (T-D_K). The quintic $Q_5|_\ell$ then gives a
real point of $X_K$ of the right signature. So (T-D_K) is purely a question of $P$-rationality: a $P$-point
on the 7-dimensional variety $F(H_4)$ of lines.

The contrast with the other degree-9 engines is in their real geometry:
- T1 needs $V_4\ni y$, which has no real points for $r\ge7$ (Rolle).
- The odd engine needs lines in $L_{135}$: a surface of lines.
- D_K needs lines in a quartic 6-fold: a 7-dimensional family, real in every signature.

### 4.5 Attempt: lines through a point, plane rulings, break point

Write $Q_4(Q+\kappa w)=\kappa D_1(w)+\kappa^2D_2(w)+\kappa^3D_3(w)+\kappa^4D_4(w)$ for $Q\in H_4(P)$.
The lines through $Q$ in $H_4$ are $S_Q=\{D_1=D_2=D_3=D_4=0\}\subset\mathbb P^6$, i.e. a $(2,3,4)$ surface in
$\mathbb P^5$, $K_{S_Q}=\mathcal O(3)$. This agrees with ledger S77.1. Chain:

1. $Q\in H_4(P)$, dense near any smooth real point (quartic step on $P$-lines). Open condition: $D_2$ on
   $\{D_1=0\}\cong\mathbb R^6$ has signature $(3,3)$.
2. Then $\{D_2=0\}\subset\mathbb P^5$ is a split Klein quadric over $P$ ($P$ Euclidean). Each of its two
   rulings of planes is a $P$-rational $\mathbb P^3$ (Klein: $\alpha$-planes ↔ points of $\mathbb P^3$,
   $\beta$-planes ↔ planes of $\mathbb P^3$).
3. A plane $\Pi$ of a ruling meets $S_Q$ in $\{D_3=D_4=0\}\cap\Pi$, 12 points: too many. But if the plane
   cubic $D_3|_\Pi$ contains a line $m$, then $m\subset\{D_2=D_3=0\}$, and $m\cap\{D_4=0\}$ is a **quartic**
   step. A real root gives a $P$-point of $S_Q$, hence a $P$-line in $H_4$, hence (quintic) a $P$-point of
   $X_K$.
4. The planes $\Pi$ of a ruling whose cubic contains a line form a curve $\Gamma_Q\subset\mathbb P^3$
   (codimension 2: cubics containing a line form a 7-fold in $\mathbb P^9$). $\Gamma_Q$ is the Fano curve of lines
   of the $(2,3)$ complete intersection threefold $V_{2,3}(Q)=\{D_1=D_2=D_3=0\}$. Each line of the Klein
   quadric lies in exactly one plane of each ruling.

**Break point:** a $P$-point on $\Gamma_Q$ for some $Q\in H_4(P)$ (with the real conditions open). This is
the exact analogue of S48, where the lines through $Q\in V_3$ formed a genus-13 curve $C_Q$. There a
rank-4 member of a pencil of quadrics gave a degree-6 map $C_Q\to\mathbb P^1$ over $P$. Here there is one
quadric and no pencil.

**Why this is not a usable chain** [heuristic]. $\Gamma_Q$ is cut out in the $\alpha$-$\mathbb P^3$ by
"$C_p:=D_3|_{\alpha(p)}$ contains a line". $C_p$ is cubic in the point $p$, and the locus of cubics
containing a line is a 7-fold of degree 21 in $\mathbb P^9$. So $\deg\Gamma_Q\approx21\cdot3^2=189$ before
excess, and projections give maps to $\mathbb P^1$ of degree about 189. This is in line with the ledger's
other D_K slices (conics through $Q$: $N=198$, S77.2). Two variants were counted and are worse or
borderline:
- $\Lambda\cong\mathbb P^3$ with $H_4\cap\Lambda$ a cone over a plane quartic: 19 conditions, 18
  parameters (expected dimension $-1$).
- $\Lambda\cong\mathbb P^3$ with $H_4\cap\Lambda$ a rational quartic scroll: expected dimension $\approx0$.

The cone variant would give $P$-lines by quartic steps if it existed. Its expected dimension is $-1$, so
it would need the symmetric structure of $H_4$ to beat the count. The test (§5, item 1) found no nondegenerate cones.

## 5. Next steps

1. **Cone test: done, negative** [numerical] (`scripts/d9_h4_cone.py`, output `d9_h4_cone.out`). The test asks for
   $Q\in H_4$ and a 3-space $W$ with $D_1|_W=D_2|_W=D_3|_W\equiv0$, equivalently $Q_4(sQ+w)=Q_4(w)$ on
   $\langle Q\rangle\oplus W$ (a cone). From 30 least-squares starts at $r=9$, every exact solution is
   degenerate: either $Q$ has two equal coordinates, or two coordinate functions are proportional on $W$
   (in 6 cases the 9 coordinate functions fall into 3 proportional groups). A degenerate $W$ is not
   $P$-rational for a primitive $K$. In the examples checked, $Q_4|_W\ge0$, so those cones hold no real
   lines either. All remaining starts end at a positive residual. Verdict: consistent with expected
   dimension $-1$ for nondegenerate cones. The cone route is closed, up to the size of the search
   (heuristic, not a proof).

   *Algebraic form, for the record:* with $p_1(Q)=0$, $p_2(Q)=1$, $W\perp Q$, the cone condition is:
   $\sum Q_i^3w_i=0$ on $W$; $\sum(18Q_i^2-1)w_i^2\equiv0$ on $W$; $\sum Q_iw_i^3\equiv0$ on $W$. The last
   condition says that the 9 coordinate functionals $a_i\in W^\*$ satisfy $\sum Q_ia_i^{\otimes3}=0$. For
   pairwise non-proportional $a_i$ this forces the 9 points $[a_i]\in\mathbb P^2$ to be the base locus of a
   pencil of cubics, with $Q_i$ the Cayley–Bacharach weights (codimension 2). That gives a way to search
   the nondegenerate locus directly, if anyone wants to push this further.
2. Other decisive engines through the same lens. The odd engine needs a $P$-line in
   $L_{135}=\{p_1=p_3=p_5=0\}$ (Fano surface of lines, general type, Engine O). Bézier × Bézier (Fact 5) is a
   hypersurface of degree 108. D_K is the best by codimension among degree-9 engines, which is why it is
   the target here.
3. Formalize T1 at exponent 9 once formalization is reopened (one-line change in `Pptc/Octic/Engine.lean`).
