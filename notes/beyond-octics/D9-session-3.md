# D9 over $P$, session 3: real lines on $H_4$ at $r=9$ and $r=7$; audit against the archive

2026-12-22, Claude Code. Track: `notes/beyond-octics/` (separate track; `AGENTS.md` §5 does not apply).
Notation: $P$ = all `PConstructible` reals, $P_{\mathrm{Alg}}=P\cap\overline{\mathbb Q}$. Scripts in
`notes/beyond-octics/scripts/`: `d9_h4_r9_rigidity.py`, `d9_h4_line_dims.py`, `d9_h4_real_dims.py`,
`d9_h4_r7_singular.py` (outputs `*.out`).

**Goal (D9).** Every real root of a degree-9 polynomial with coefficients in $P$ lies in $P$.

## 0. Mechanism, test, outcomes

**Mechanism (`AGENTS.md` §2.2).** Session 1 reduced D9 to one target, (T-D_K): a $P$-line on the quartic
6-fold $H_4(K)=\{p_1=0,\ 6p_4=p_2^2\}\subset\mathbb P^7$, for each primitive nonic field $K$ over $P$ with
$r\ge5$ real places. A quintic step on the line then gives a point of the D_K variety. Session 1 found
real lines on $H_4$ in every signature and concluded that "the obstruction is only $P$-rationality"
(`D9-session-1.md` §4.4).

**Test that could fail.** Existence of real lines is not enough. A $P$-line is a real line, so it lies in
the Zariski closure of the *real* lines. If that closure is a proper subvariety of $F(H_4)$, a structural
obstruction may apply. Test: the real local dimension of the family of real lines, per signature,
against the complex dimension 7.

| # | Statement | Tag |
|---|---|---|
| 1 | **Audit.** Sessions 1–2 missed archive result **S122.3** (Q₄-line lemma, `CLAIMS.md`): at $r=9$ every real line on $H_4$ is imprimitive, so there is no $P$-line on $H_4(K)$ for primitive totally real $K$. So (T-D_K) was already dead at $r=9$. They also missed S122.4 (lines on $Q_5$) and S123 (no closing row of cubic type) | archive: S122.3 `[proof-review]`; S122.4, S123 see §1 |
| 2 | S122.3 holds over the new $P$: its proof uses only the real structure and primitivity over $P(i)$ | `[proof-review]` |
| 3 | The key identity of S122.3, $\operatorname{mean}_\theta(6p_4-p_2^2)=\tfrac14\sum_{i<j}(N_i-N_j)^2-\tfrac18\lvert Z_2\rvert^2$, re-derived and checked | `[exact]` `d9_h4_r9_rigidity.py` (A) |
| 4 | At $r=9$, 56 real lines from 60 starts all have equal moduli, $\sigma_{1,2,4,5,7,8}(w)=0$ and three equilateral triangles of angles, to $2\cdot10^{-4}$ | `[numerical]` (B) |
| 5 | **Real local dimension of the family of real lines: 2 at $r=9$, 4 at $r=7$, 7 at $r=5$** (complex: 7). The Jacobian of the line equations has rank 6 on every real line at $r=9$ and $r=7$, and rank 7 at $r=5$ | `[numerical]` `d9_h4_real_dims.py`, `d9_h4_line_dims.py` |
| 6 | **New: at $r=7$ every real line found passes through a singular point of $H_4$.** At that point the 9 coordinates take 3 values, each 3 times (30 of 30 lines). The left null vector of the Jacobian is evaluation at that point (28 of 30). Lines through $\operatorname{Sing}H_4$ form a 4-dimensional family ($1+3$), which matches the real dimension 4 | `[numerical]` `d9_h4_r7_singular.py` |
| 7 | **Σ-avoidance lemma.** Let the Galois group $G$ of $K/F$ be 2-transitive with every subgroup of index $\le4$ primitive ($A_9,S_9,\mathrm{PSL}(2,8),\mathrm{P\Gamma L}(2,8)$). Then no $F$-line in $\mathbb P(K_0)$ contains a point whose 9 conjugate coordinates take at most 3 values. In particular no $F$-line on $H_4(K)$ meets $\operatorname{Sing}H_4$, in any signature | `[proof-review]` §4 |
| 8 | **Conditional: (C7) ⇒ (T-D_K) fails at $r=7$.** (C7): every real line on $H_4$ at signature $7$ meets $\operatorname{Sing}H_4$. Evidence: item 6 | `[proof-review]` given (C7); (C7) `[numerical]` |
| 9 | At $r=5$ the real lines are a smooth 7-dimensional family (Jacobian rank 7), so no structural obstruction of this kind exists. (T-D_K) stays open only at $r=5$ (the $A_9$ case) | `[numerical]` |
| 10 | Correction of session 1 §4.4 and of the README: "real lines exist in every signature, so the obstruction is only $P$-rationality" is wrong for $r=9$ (S122.3) and, given (C7), for $r=7$ | — |

---

## 1. Audit of sessions 1–2 against the archive

Sessions 1–2 of this track built on the ledger fronts but did not search the digests for results on lines
on $H_4$. These archive results bear directly on (T-D_K):

- **S122.3** (Q₄-line lemma; `CLAIMS.md` line "S122.3", `[proof-review]`, independent proof in
  `Collab-nonic-rowE.md` §4; digest `02_claude_core_status.md`). A real 2-plane in trace zero on which
  $6p_4-p_2^2\equiv0$ has, in a $p_2$-orthonormal frame, $z=u+iv$ with $|z_j|$ constant and
  $\chi_z=g(x^3)$. Hence no $P$-line lies on $Q_4=0$ for totally real $K$ with primitive group over $P(i)$.
  This is (T-D_K) at $r=9$, answered negatively, before session 1 proposed it.
- **S122.4** (`[numerical]` + short proof, unaudited). Real lines on $Q_5=0$ form a primitive 6-dimensional
  family, with $Q_4$ real-rooted on most of them. A $P$-line on $Q_5(K)$ on which $Q_4$ has a real root, or a
  4-secant $P$-line of D_K, gives $K\subset P$. This is the D_K line route that survives at $r=9$: lines on the
  quintic, then a quartic step.
- **S123.1–S123.3** (`[exact mod p]`). The S122.4 linear-space mechanism needs a row whose ideal contains
  $a_3$ with codimension 2 and residual weight $\le8$, or a hypersurface row of degree $\le8$. No closing row
  qualifies (D_K has weights 4, 5).
- **Signature transfer S81.3/S82.3.** Plane sections of D_K give degree-20 étale algebras with all 20 points
  real, for $r=9,7$. The archive uses this to make "totally real" the core of the wall. For D9 itself the
  transfer changes the degree (to $\le20$), so it does not reduce the three D9 cases to one another.

**S122.3 over the new $P$.** Its proof uses: (a) the real structure, i.e. all 9 embeddings real; (b) the
mean identity of §2, a polynomial identity; (c) that a $P$-line gives $w=u+iv\in K(i)=K\otimes_PP(i)$, and
$\chi_w\in P(i)[X]$; (d) if $\chi_w=H(X^3)$ then the values $w_j$ fall into three classes $\{w,\zeta w,\zeta^2w\}$,
and the points of the line have decomposable characteristic polynomial $H(T^3-\tfrac34\rho^2T)$, contradicting
primitivity. Step (d) needs the group of $f$ over $P(i)$ to be primitive. It is: if $i\in N_f$ then $P(i)$ is a
quadratic subfield of $N_f$, i.e. $G$ has a subgroup of index 2. $A_9$, $\mathrm{PSL}(2,8)$ and $\mathrm{P\Gamma L}(2,8)$ (where
$\mathrm{PSL}(2,8)$ has index 3) have none, so their group over $P(i)$ is $G$. For $S_9$ the group over $P(i)$ is
$S_9$ or $A_9$, which is still primitive. Nothing uses
that $P$ is algebraic or arithmetic. `[proof-review]`

## 2. $r=9$: the mean identity and the rigidity [exact] + [numerical]

Parametrise a real line by $y(\theta)=u\cos\theta+v\sin\theta$ and write $z_j=u_j+iv_j$, $N_j=|z_j|^2$,
$Z_2=\sum_jz_j^2$. Normalise the frame so that $p_2(y(\theta))$ is constant (possible when $p_2|_\ell$ is
definite, which is automatic at $r=9$). Then
$$\operatorname{mean}_\theta\big(6p_4-p_2^2\big)=\tfrac14\sum_{i<j}(N_i-N_j)^2-\tfrac18|Z_2|^2,$$
and in the orthonormal frame $Z_2=0$. So $6p_4\equiv p_2^2$ forces all $N_j$ equal. With $|w_j|=\rho$, the
remaining Fourier modes give $\sigma_1=\sigma_2=\sigma_4=0$ for $w/\rho$, and self-inversiveness gives
$\sigma_5=\sigma_7=\sigma_8=0$: $\chi_w=H(X^3)$. This is S122.3.

- (A) Sympy, 18 symbolic coordinates: difference of the two sides $=0$. `[exact]`
- (B) 56 lines from 60 least-squares starts (seed 11). Max relative spread of $N_j$: $2.5\cdot10^{-4}$. Max
  $|\sigma_k(w/|w|)|$, $k\in\{1,2,4,5,7,8\}$: $2.0\cdot10^{-4}$. Max spread of $U(y_j)=y_j^3-\tfrac34\rho^2y_j$ inside
  each triangle: $3.3\cdot10^{-4}$. These are at the $\sqrt{\text{residual}}$ level, as expected for an exactly
  rigid family. `[numerical]`
- (C) Control at $r=7$: 26 lines; relative spread of $N$ over the 7 real coordinates is $0.71$–$2.8$. The
  $r=9$ mechanism does not apply at $r=7$. `[numerical]`

## 3. Dimension of the real family, by signature [numerical]

Over $\mathbb C$, lines on a quartic in $\mathbb P^7$ form a family of dimension $2\cdot6-5=7$. In the frame
space $\mathbb R^{18}\ni(u,v)$ the line equations are $p_1(u)=p_1(v)=0$ and the 5 coefficients of the binary
quartic $Q(su+tv)$, $Q=6p_4-p_2^2$: 7 equations, so rank 7 at a smooth point.

| $r$ | lines | Jacobian rank | smallest relative singular value | real local dimension |
|---|---|---|---|---|
| 9 | 21 | 6 | $9\cdot10^{-9}$–$9\cdot10^{-8}$ | 2 |
| 7 | 20 | 6 | $4\cdot10^{-9}$–$3\cdot10^{-7}$ | 4 |
| 5 | 25 | 7 | $9\cdot10^{-4}$–$0.11$ | 7 |

Rank: `d9_h4_line_dims.py`. Real local dimension (`d9_h4_real_dims.py`): add $m$ random affine conditions near a
known line and count how many of 6 trials still solve exactly. The dimension is the largest $m$ that keeps the
family solvable (output in `d9_h4_real_dims.out`).

So at $r=9$ and at $r=7$ every real line is a point where the line equations are degenerate, and the real
lines fill a proper subvariety. At $r=9$ that subvariety is S122.3's family (dimension 2). At $r=7$ it was
unexplained at this point.

## 4. $r=7$: real lines pass through $\operatorname{Sing}H_4$

### 4.1 The singular locus [proof]

View $H_4$ as the hypersurface $Q=0$ in $\mathbb P^7=\mathbb P\{p_1=0\}$. It is singular at $y$ iff
$\nabla Q(y)\in\mathbb C\cdot\nabla p_1=\mathbb C(1,\dots,1)$. Since $\partial Q/\partial y_i=24y_i^3-4p_2(y)y_i$,
this says $24y_i^3-4p_2y_i=c$ for all $i$: every $y_i$ is a root of one cubic. So
$$\operatorname{Sing}H_4\subset\Sigma:=\{y\ne0:\ p_1(y)=0,\ y\text{ takes at most 3 values}\}.$$
Conversely, if $y$ takes the values $a,b,c$ ($a+b+c=0$) three times each, then $p_2=-6e_2$, $p_4=6e_2^2$, so
$6p_4=p_2^2$, and $24y^3-4p_2y=24(y^3+e_2y)=24e_3$ is constant. So these points are singular points of
$H_4$. For each of the 280 partitions of the 9 coordinates into three triples they form a line in
$\mathbb P^7$.

Lines through a fixed singular point $s$: $Q(s+td)=t^2Q_2(d)+t^3Q_3(d)+t^4Q(d)$, because the linear term is
$\nabla Q(s)\cdot d=c\,p_1(d)=0$. That is 3 conditions on $d\in\mathbb P^6$, so a 3-dimensional family. With $s$
moving on a 1-dimensional component of the singular locus, the lines through $\operatorname{Sing}H_4$ form a
family $F_\Sigma$ of dimension $4$.

**Why the Jacobian drops on $F_\Sigma$.** Let $u+mv=s$ be singular. The derivative of
$(u,v)\mapsto Q(u+tv)$, evaluated at $t=m$, is $\nabla Q(s)\cdot(\delta u+m\,\delta v)=c\,(p_1(\delta u)+m\,p_1(\delta v))$,
a combination of the two $p_1$ rows. So every line through a singular point has Jacobian rank $\le6$, and
the left null vector is (multiple of $p_1$ rows, evaluation at $t=m$).

### 4.2 The numerical finding [numerical]

`d9_h4_r7_singular.py`, seed 2026, 30 real lines per signature. Test 1 needs no Jacobian: each pair $i<j$ of
coordinates gives the unique point of the line with $y_i=y_j$. Count the distinct values of that point
(tolerance $10^{-3}$ after normalising), and take the minimum over the 36 pairs.

| $r$ | minimal value pattern on the line | spread inside clusters / gap between clusters |
|---|---|---|
| 7 | $3\,|\,3\,|\,3$ on **30 of 30** lines | $8\cdot10^{-5}$ / $\ge0.08$ |
| 9 | $2\,|\,2\,|\,2\,|\,1\,|\,1\,|\,1$ on 30 of 30 (the S122.3 symmetry; not singular) | $1\cdot10^{-5}$ / $\ge0.01$ |
| 5 | $2\,|\,1^7$ on 27, $3\,|\,1^6$ on 3 (near-coincidences at the tolerance) | $9\cdot10^{-4}$ / $\ge0.01$ |

Test 2: at $r=7$ the left null vector of the Jacobian has the form ($p_1$ part, $(1,m,m^2,m^3,m^4)$), i.e.
evaluation of $dQ$ at $u+mv$, and $u+mv$ is the $3|3|3$ point of Test 1, on 28 of 30 lines. (The other two
fail the $10^{-4}$ agreement tolerance, as expected near a singular point, where positions are accurate only
to $\sqrt{\text{residual}}$.)

So, numerically, at $r=7$:
$$F(H_4)(\mathbb R)\subset F_\Sigma,\qquad \dim_{\mathbb R}=4=\dim_{\mathbb C}F_\Sigma<7=\dim_{\mathbb C}F(H_4).$$
The real points of the Fano variety lie in the locus where its defining equations degenerate. Compare
$x^2+y^2=0$, whose only real point is the singular one. The complex pair of coordinates always lies in one
triple, since its common value at $s$ must be real.

**(C7) Conjecture.** For the real structure with 7 real coordinates and one conjugate pair, every real line on
$H_4$ meets $\operatorname{Sing}H_4$.

### 4.3 Σ-avoidance lemma [proof-review]

**Setting.** $F\subset\mathbb C$ a field, $f\in F[x]$ irreducible of degree 9 with roots $\alpha_1,\dots,\alpha_9$, Galois group
$G\le S_9$, $K=F(\alpha_1)$, and $\iota:K\to\mathbb C^9$, $g(\alpha)\mapsto(g(\alpha_i))_i$. An *$F$-line* is
$\ell_V=\mathbb P(\iota(V)\otimes\mathbb C)$ for a 2-dimensional $F$-subspace $V\subset K_0=\ker\operatorname{Tr}$.

**Hypothesis (H).** $G$ is 2-transitive and every subgroup of $G$ of index $\le4$ is primitive.

(H) holds for $A_9,S_9,\mathrm{PSL}(2,8),\mathrm{P\Gamma L}(2,8)$. For a subgroup $H$ of index $\le4$, its normal core has
index dividing $24$, so it is a nontrivial normal subgroup. In these four groups every nontrivial normal
subgroup contains the socle ($A_9$, resp. $\mathrm{PSL}(2,8)$), which is 2-transitive. So $H$ contains a primitive
subgroup and is primitive.

**Lemma.** Under (H), no $F$-line contains a point $s\ne0$ whose coordinates take at most 3 distinct values.

*Proof.* Let $V=\langle g,h\rangle$ and $P_i=(g(\alpha_i),h(\alpha_i))\in\mathbb C^2$. A point of $\ell_V$ is
$\lambda\iota(g)+\mu\iota(h)$. It is the vector of values of the functional $\phi=(\lambda,\mu)$ on
$P_1,\dots,P_9$.

1. *The $P_i$ are distinct.* If $P_i=P_j$ for some $i\ne j$, applying $\sigma\in G$ gives $P_{\sigma i}=P_{\sigma j}$. By
   2-transitivity all $P_i$ are equal. Since $\sum_iP_i=0$ (trace zero), all are $0$, so $g=h=0$.
2. *At most 4 such points.* Let $s$ be at most 3-valued with value classes $C_1,\dots,C_k$, $k\le3$. Not all
   values are equal: otherwise they are $0$ by trace zero, and $\phi$ vanishes on all $P_i$. Those span
   $\mathbb C^2$, since $\iota$ is injective on $V$. For $i\ne j$ in one class, $\phi(P_i-P_j)=0$ with
   $P_i-P_j\ne0$, so the pair $\{i,j\}$ determines $[\lambda:\mu]$. Hence distinct such points use disjoint sets
   of pairs. Each uses $\sum_m\binom{|C_m|}2\ge3\binom32=9$ pairs (convexity, $\sum|C_m|=9$, $k\le3$). There are
   36 pairs, so there are at most 4 such points on $\ell_V$.
3. *Galois orbit.* We may take $\lambda,\mu$ in the splitting field (they solve a linear equation over it). For
   $\sigma\in\operatorname{Gal}$, $s'=\sigma(\lambda)\iota(g)+\sigma(\mu)\iota(h)$ satisfies $s'_{\sigma(i)}=\sigma(s_i)$. So $s'\in\ell_V$ is again at
   most 3-valued, with value partition $\sigma(\pi)$, where $\pi$ is the value partition of $s$. A point
   determines its value partition, so the $G$-orbit of $\pi$ has size $\le4$. Then $\operatorname{Stab}_G(\pi)$ has
   index $\le4$ and is primitive by (H). But it preserves a partition of $\{1,\dots,9\}$ into 2 or 3 parts. If it
   permutes the parts transitively they are blocks, so it is imprimitive; otherwise it is intransitive.
   Contradiction. $\square$

**Corollary.** Under (H), no $F$-line on $H_4(K)$ meets $\operatorname{Sing}H_4$, whatever the signature
(§4.1: $\operatorname{Sing}H_4\subset\Sigma$).

**Theorem (conditional on (C7)).** Let $K$ be a nonic field over $P$ with $r=7$ and group satisfying (H). Over
$P$ the case $r=7$ is $S_9$ (session 1 §1). If (C7) holds, $H_4(K)$ contains no $P$-line. So (T-D_K) fails at
$r=7$, and the D_K route by lines on $H_4$ is dead at $r=7$ and $r=9$.

*Proof.* A $P$-line is real for the $r=7$ real structure, so by (C7) it meets $\operatorname{Sing}H_4$. This
contradicts the Corollary with $F=P$. $\square$

### 4.4 Attempt at (C7), and the break point

At $r=9$ the obstruction is *linear*: one fixed combination of the line equations (the $\theta$-mean, null
vector $(0,0,1,0,\tfrac13,0,1)$ in the orthonormal frame) equals a sum of squares minus $\tfrac18|Z_2|^2$. At
$r=7$ the same mean gives, with the conjugate pair $(a,b)\in\mathbb C^2$, $s=a^2+b^2$ and the 7 real points
$z_j$, in the normalised definite frame:
$$\textstyle\sum_j|z_j|^4+2\operatorname{Re}(s^2)=\tfrac49,\qquad \tfrac12\sum_j|z_j|^2+\operatorname{Re}s=1 .$$
Since $\operatorname{Re}(s^2)=(\operatorname{Re}s)^2-(\operatorname{Im}s)^2$, the free term $\operatorname{Im}s$ lets both hold, so the mean alone is not an
obstruction. More decisively, the left null vector at a real line is evaluation at its singular point
(§4.2), which moves with the line. So no fixed linear combination of the equations can serve as a
certificate at $r=7$. **Break point:** (C7) needs a nonlinear real certificate: a semialgebraic inequality
on frames, with equality exactly on $F_\Sigma$. One route is the local real structure of $F(H_4)$ along
$F_\Sigma$. In the 3 normal directions, show that the lowest-order terms of the line equations, restricted
to the real slice, have only the zero solution, as for a definite form.

## 5. What this changes

- **(T-D_K) is no longer the uniform target.** At $r=9$ it is false (S122.3). At $r=7$ it is false if (C7)
  holds. It remains open only at $r=5$, where the real lines are smooth and Zariski dense (§3).
- **Uniform statement proved here:** the Σ-avoidance lemma. It holds for every field and every signature, and
  it excludes $F$-lines through any point with at most 3 conjugate values. That makes "the real locus lies
  in $F_\Sigma$" a complete obstruction to rational lines.
- **What survives for $r=9$ and $r=7$ in the D_K family:** S122.4's route (lines on $Q_5$, then a quartic
  step), with S123's limits. Other engines: T2 (lines in $L_{135}$), Bézier × Bézier (session 2).

## 6. Next steps

1. Prove (C7), via the local real structure of $F(H_4)$ along $F_\Sigma$ (§4.4). A proof would make
   §4.3's theorem unconditional.
2. Apply the same real-dimension test to the other line targets: lines on $Q_5$ (S122.4 says 6-dimensional
   and primitive at $r=9$; check $r=7$), and lines in $L_{135}$ for T2. A real locus that is a proper
   subvariety, as here, is the thing to look for first.
3. $r=5$: (T-D_K) is open with no real obstruction. Combine it with the $\mathrm{PSp}_4(3)$ cubic-surface reduction
   (`notes/algebraic/Nonic-five-cubic.md`).
