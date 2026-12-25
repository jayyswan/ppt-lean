# (D9) and (D10) from $P$-coefficient quintic graphs (row B5)

2026-12-24 · Claude Code, at the user's request · separate track (`README.md`; `AGENTS.md` §5 does not apply).

**Credit.** The route is the user's friend's (six images sent 2026-12-24): row B5 with an arbitrary $P$-coefficient
quintic graph. This note writes it out as a proof, fixes three gaps in it (§6), adds the decic case, and gives
checks and a Lean plan.

## 0. Statement and status

**(R5), toolkit extension.** For every polynomial $E\in P[x]$ of degree $\le 5$, the graph $y=E(x)$ is a drawable curve.
By `translate_x`, `translate_y`, `scale_x`, `scale_y` and shears, (R5) is equivalent to drawing the one-dial family
$y=x^5\pm x^3+bx^2$, $b\in P$ (§5.3). That one dial is what `poly_graph` (rational coefficients) lacks.

> **Theorem.** Assume (R5). Every real root of every nonzero polynomial of degree $\le 10$ with coefficients in $P$ lies
> in $P$. That is, (R5) implies (D9) and (D10).

Tags: proof `[proof-review]` (this note, unaudited). Signature table and explicit starting points `[exact]`
(`scripts/d10_b5_sign_points.py`). End-to-end run of Steps 1–6 `[numerical]`, 60 digits, 17 runs covering all 10
signatures with a real root (`scripts/d10_b5_quintic_check.py`, `.out`).

**Lean status (2026-12-24, Claude Code).** The theorem is **proved unconditionally** in Lean `[Lean]`:
`Pconstructible.root_Pconstructible_deg10_coeffs` (`Pptc/Algebraic/Decic/AllDecics.lean`): every real root of a
nonzero polynomial of degree $\le10$ with P-constructible coefficients is P-constructible. Axioms: `propext`,
`Classical.choice`, `Quot.sound`. The toolkit rule is already in `Defs.lean`: `poly_graph` takes P-constructible
coefficients (commit `0c0cf1d`; the old rational form is `poly_graph_rat`), so (R5) is a theorem, not a hypothesis.
The "Scope" and "Toolkit status" statements below describe the situation when the note was written and are stale.

**Scope (as written, now superseded).**
- The theorem is conditional on a **toolkit rule**, not on a conjecture. Under `Pptc/Defs.lean` as it stood
  (`poly_graph` had ℚ coefficients) it proved nothing new. Jason disallowed $P$-coefficient graphs of degree $\ge5$ on
  Nov 19 (`FRONTS/engines-and-ppt-primitives.md` §2).
- **Toolkit status (2026-12-22/23, on `main`).** The UI side is realized: probe F5
  (`../ppt-curves/PROBE-RESULTS-batch2.md`) builds $P$-coefficient **sextic** graphs in PowerPoint 365 by Microsoft
  Graph data-point drags, by mouse with no typed values, under Jason's idealization rulings (`IDEAS.md` §3 Q7). Quintic
  graphs are a special case. `Defs.lean` now has the rule (see the Lean status above).
- Only **quintic** graphs are needed, not sextics, so (R5) is weaker than what F5 provides.
- It **supersedes** the README line "toolkit-conditional route for $r\le7$". It also corrects
  `../ppt-curves/PLAN-probes-screenlock.md` §4 ("only totally real nonics would remain"): with (R5) every signature
  closes, $r=9$ included, and so do decics.
- **Not wall progress.** This is one degree pair on a separate track, and it moves no node of
  `PLAN-wall.md` §3. Degree $\ge 11$ is not examined (§7).

**Lean route actually taken** (differs from §8 in the middle step). The point $u$ of Steps 1–2 is built from a value
pattern at the complex roots rather than a table of signatures: with $s$ the number of upper-half-plane roots and
$m=4-s$, take $x_0$ with values $+1$ on $m$ real roots, $-1$ on $m$ others, $0$ on the remaining $n-8\ge1$ real
roots and $\pm i$ on the conjugate pairs. Then $T(x_0)=T(x_0^3)=0$ and the direction $e=x_0^2-T(x_0^2)/n$ gives
$T(x_0^2e)=8-(8-4s)^2/n>0$ since $n\ge9$, so $T(\cdot^3)$ changes sign. Rational points corrected back to
$T=0$ are $P$-points, and the cubic along their segment has a root in $P$. The definite 4-dimensional subspaces
$D_\pm$ are explicit kernels of linear conditions on the root values, so no case split by signature is needed
(`ConePoint`, `ConeSets`, `RootClasses`). The plane is `IsotropicPlane` (with the Witt count `WittCount`), and the
binary quintic is `BinaryQuintic`.

**What is old and what is new.**
- *Old.*
  - Row B5: a quintic graph crossed with the cubic Bézier $(t^2,at^3+bt)$ closes a field $K$ from a point of
    $\{p_1=p_3=p_5=0\}$ (`FRONTS/totally-real-nonics.md` §3.1, `S63.3`).
  - $L_{135}(\mathbb R)$ has dense $P$-points for totally real nonics, via the T3 chain (`S25.1`, audit `S116.5`).
  - With $P$-dials, the only obstruction left in B5 was the rationality of the shape invariant $I=B_2^2/B_3^3$ of the
    quintic (`S62`; W2 in digest 03 §3.3). $I$ is exactly the dial $b^2/a^3$ of §5.3.
- *New.*
  - (a) The friend's observation: a $P$-coefficient quintic graph removes the rationality condition.
  - (b) A short, signature-uniform construction of the $P$-point for $n=9,10$ (Lemmas 3–5). It replaces T3's conic and
    sextic steps by an isotropic plane and a binary cubic, and covers every signature with a Witt-index count.
  - (c) The decic case.
  - (d) The proof closes by contradiction, so no recovery step is needed.

## 1. Setup

$P\subset\mathbb R$ is a field. It is Euclidean (`sqrt_Pconstructible`), and every real root of a nonzero polynomial of
degree $\le 8$ over $P$ lies in $P$ `[Lean]` (`root_Pconstructible_deg8_coeffs`; degree $\le5$:
`root_Pconstructible_le_five_coeffs`).

**Reduction.** The theorem follows from:

> **Proposition.** Assume (R5). No real number has a minimal polynomial over $P$ of degree 9 or 10.

Indeed, let $g\ne0$ have degree $\le10$ over $P$ and a real root $\alpha$. The minimal polynomial $m$ of $\alpha$ over $P$
divides $g$, so $\deg m\le10$. By the Proposition $\deg m\le 8$, and (D8) puts $\alpha$ in $P$.

**Notation for the Proposition.**
- Suppose $\alpha$ is real with minimal polynomial $f$ of degree $n\in\{9,10\}$. Set $K=P[x]/(f)\cong P(\alpha)\subset\mathbb R$,
  with trace $T=\mathrm{Tr}_{K/P}$ and power sums $p_k(v)=T(v^k)$.
- $f$ is separable, with $r\ge1$ real roots and $s$ conjugate pairs ($n=r+2s$). The embeddings $\sigma_j$ (one per root
  $\alpha_j$) identify $K_{\mathbb R}=K\otimes_P\mathbb R\cong\mathbb R^r\times\mathbb C^s$.
- The *coordinates* of $v$ are the $\sigma_j(v)$. Then $T(v)=\sum_{\text{real}}v_j+\sum_{\text{pairs}}2\,\mathrm{Re}\,v_j$.
- $H=\ker T$ is the trace-zero hyperplane. Subscripts $K$, $\mathbb R$ mean $P$-points and real points.

## 2. The construction

Fix $k$ (the number of positive real coordinates of $u$) with

$$k+s\ge 4\quad\text{and}\quad r-k+s\ge4. \tag{$*$}$$

Such $k$ exists for every signature with $n\ge 8$ and $r\ge1$ (table in §3.2).

1. **Point** (Lemma 3). There is $u\in K$ with $T(u)=T(u^3)=0$, all coordinates nonzero, and exactly $k$ positive real
   coordinates.
2. **Plane** (Lemma 4). Let $S=\{v\in K: T(v)=0,\ T(u^2v)=0\}$. There are $w_1,w_2\in S$, linearly independent modulo $u$,
   with $T(u\,w_iw_j)=0$ for all $i,j$. That is, $W=\langle w_1,w_2\rangle$ is totally isotropic for
   $Q_u(v)=T(uv^2)$, and $W\cap Pu=0$.
3. **Line** (Lemma 5). The binary cubic $c(a,b)=T((aw_1+bw_2)^3)$ has a nontrivial zero in $P^2$ (`binary_cubic_zero`).
   Put $v=aw_1+bw_2$. Then for all $\lambda,\mu$,
   $$T(\lambda u+\mu v)=0,\qquad T((\lambda u+\mu v)^3)=\lambda^3T(u^3)+3\lambda^2\mu\,T(u^2v)+3\lambda\mu^2\,T(uv^2)+\mu^3T(v^3)=0.$$
   Each term vanishes: $u\in V(p_1,p_3)$; $v\in S$; $v\in W$ is isotropic; and $c(a,b)=0$. So the $P$-line
   $\langle u,v\rangle$ lies in $V(p_1,p_3)$. It is a genuine line because $v\notin Pu$.
4. **Quintic.** The binary quintic $T((\lambda u+\mu v)^5)$ has a nontrivial zero in $P^2$:
   - if $T(v^5)=0$, take $(0,1)$;
   - otherwise put $\lambda=1$; a real polynomial of odd degree 5 has a real root, and that root lies in $P$.

   Put $w=\lambda u+\mu v\ne0$. Then $p_1(w)=p_3(w)=p_5(w)=0$.
5. **Shape.** $\chi_w(t)=\prod_j(t-\sigma_j(w))\in P[t]$. By Newton's identities $e_1=e_3=e_5=0$, so
   - $n=10$: $\chi_w(t)=E(t^2)-(e_7t^3+e_9t)$ with $E(x)=x^5+e_2x^4+e_4x^3+e_6x^2+e_8x+e_{10}$;
   - $n=9$: $t\,\chi_w(t)=E(t^2)-(e_7t^3+e_9t)$ with $E(x)=x^5+e_2x^4+e_4x^3+e_6x^2+e_8x$.

   (The coefficient of $t^{n-k}$ in $\chi$ is $(-1)^ke_k$.) In both cases $t_0:=w$ (the identity embedding) is a nonzero
   real root of $F(t)=E(t^2)-e_7t^3-e_9t$, a monic polynomial of degree 10.
6. **Drawing** (§5). Under (R5), $t_0\in P$.
7. **Contradiction.** If $w\in P$, then $T(w)=n\,w$. Since $T(w)=0$, this gives $w=0$, contradicting $w\ne0$. $\square$

Steps 1–5 never use that $f$ is irreducible; they work in the étale algebra $P[x]/(f)$ of any separable $f$.
Irreducibility enters only in Step 7.

## 3. The point (Steps 1 and 2)

### 3.1 Lemmas

**Lemma 1 (density).** $K$ is dense in $K_{\mathbb R}$, and $H_K$ is dense in $H_{\mathbb R}$. Indeed ℚ-combinations of
a $P$-basis are dense, since $\mathbb Q\subset P$.

**Lemma 2 (signature).** Let $u\in K_{\mathbb R}$ have all coordinates nonzero and exactly $k$ positive real coordinates.
Then $Q_u(v)=T(uv^2)$ is nondegenerate on $K_{\mathbb R}$ of signature $(k+s,\ r-k+s)$.

*Proof.* In coordinates, $Q_u=\sum_{\text{real}}u_jv_j^2+\sum_{\text{pairs}}2\,\mathrm{Re}(u_jv_j^2)$. A real coordinate
contributes the sign of $u_j$. A complex coordinate gives $v\mapsto2\mathrm{Re}(u_jv^2)$ on $\mathbb C\cong\mathbb R^2$,
which has signature $(1,1)$ when $u_j\ne0$. $\square$

The signature over $P$ of a form defined over $P$ equals the real one: diagonalise over $P$, then the diagonal entries are
reals.

**Lemma 3 (Step 1).** Let $C=\{x\in H_{\mathbb R}:T(x^3)=0\}$ and let $\Omega_k\subset K_{\mathbb R}$ be the open set of
points with all coordinates nonzero and exactly $k$ positive real coordinates. Suppose $C$ has a point $s_0\in\Omega_k$
with $s_0^2\notin\mathbb R\cdot1$. Then $C\cap\Omega_k$ contains a point $u\in K$.

*Proof.*
- **Smoothness.** The differential of $x\mapsto T(x^3)$ on $H_{\mathbb R}$ at $s_0$ is $d\mapsto3T(s_0^2d)$. It vanishes on
  $H_{\mathbb R}$ iff $s_0^2\in H_{\mathbb R}^{\perp}=\mathbb R\cdot1$, because the trace form is nondegenerate ($f$ is
  separable). So $s_0$ is a smooth point.
- **Direction.** By Lemma 1 pick $d\in H_K$ with $T(s_0^2d)\ne0$.
- **Sign change.** Put $g_h(\lambda)=T((h+\lambda d)^3)$, a cubic in $\lambda$ with coefficients continuous in $h$. Then
  $g_{s_0}(0)=0$ and $g_{s_0}'(0)\ne0$, so $g_{s_0}(\pm\varepsilon)$ have opposite signs for small $\varepsilon>0$. For $h$
  close enough to $s_0$, $g_h(\pm\varepsilon)$ keep those signs.
- **Root.** Pick such an $h\in H_K$ (Lemma 1). The intermediate value theorem gives a root
  $\lambda_h\in(-\varepsilon,\varepsilon)$. $\lambda_h$ is a real root of a nonzero polynomial of degree $\le3$ over $P$,
  so $\lambda_h\in P$.
- **Conclusion.** $u=h+\lambda_hd\in H_K$ satisfies $T(u^3)=0$, and it lies in $\Omega_k$ once $h$ and $\varepsilon$ are
  small enough. $\square$

The Lean library already has this pattern: `TotallyReal/SignChange.lean` (`signChange_of_simpleRoot`),
`TotallyReal/OpenTube.lean`, and `exists_PC_inputs_s1` in `TotallyReal/Certificate.lean`.

**Lemma 4 (Step 2).** Let $u$ be as in Lemma 3 with $k$ satisfying $(*)$. Then the plane $W$ of Step 2 exists.

*Proof.*
- **Indices on $S$.** $S$ has codimension $\le2$ in $K$, and $u\in S$ because $T(u)=T(u^3)=0$. By Lemma 2, $Q_u$ has a
  positive definite subspace of dimension $k+s$ and a negative definite one of dimension $r-k+s$. Each meets $S_{\mathbb R}$
  in dimension $\ge(\cdot)-2$, so $Q_u|_S$ has $i_+\ge k+s-2\ge2$ and $i_-\ge r-k+s-2\ge2$.
- **$u$ is in the radical.** For $v\in S$, $B_u(u,v)=T(u^2v)=0$, and $Q_u(u)=T(u^3)=0$.
- **Complement.** Pick a $P$-rational complement $S'$ of $Pu$ in $S$, for example $S'=S\cap\{v_m=0\}$ for a coefficient
  index $m$ with $u_m\ne0$. The map $v\mapsto v-(v_m/u_m)u$ preserves $Q_u$ on $S$, so $Q_u|_{S'}$ has the same $i_\pm$.
- **Orthogonal basis.** Take an orthogonal basis $e_1,\dots$ of $S'$ for $B_u$ over $P$ (characteristic 0). By Sylvester
  it has $d_1,d_2>0$ and $d_3,d_4<0$, where $d_i=Q_u(e_i)$.
- **The plane.** Set $w_1=e_1/\sqrt{d_1}+e_3/\sqrt{-d_3}$ and $w_2=e_2/\sqrt{d_2}+e_4/\sqrt{-d_4}$. The square roots lie
  in $P$ because $P$ is Euclidean. Then $Q_u(w_i)=1-1=0$ and $B_u(w_1,w_2)=0$. Finally $W\subset S'$, so $W\cap Pu=0$. $\square$

**Lemma 5 (Step 3)** is the displayed identity in Step 3 together with `binary_cubic_zero`, which exists in Lean
(`DegreeSeven.lean`).

### 3.2 Smooth real starting points with the right sign pattern

We need $s_0\in C\cap\Omega_k$ with $s_0^2\notin\mathbb R\cdot 1$ for some $k$ allowed by $(*)$.

- **Imaginary coordinates are free.** A purely imaginary complex coordinate $iy$ contributes 0 to both $T$ and $T(\cdot^3)$.
  So set every complex coordinate to $i$ (any $y\ne0$ works). Then $s_0^2$ has entries $-1$ next to positive real squares,
  so it is not scalar.
- **Real block.** We need $a\in\mathbb R_{>0}^k$ and $b\in\mathbb R_{>0}^{r-k}$ with $\sum a=\sum b$ and
  $\sum a^3=\sum b^3$.
  - $(k,r-k)=(1,1)$: take $a=b$.
  - $k,r-k\ge2$: normalise both sums to 1. On the open simplex, $\sum a^3$ takes exactly the values in $[1/k^2,1)$ (minimum at the centre), and
    $\sum b^3$ those in $[1/(r-k)^2,1)$. Pick a common value strictly above both lower ends; then the entries of $a$ are
    not all equal, so $s_0^2$ is not scalar even when $s=0$.
  - $k=1$ with $r-k\ge2$ is impossible: $(\sum b)^3>\sum b^3$.
- **The two exceptional signatures**, which need non-imaginary complex coordinates:
  - $(r,s)=(3,3)$, $k=1$: reals $(3/2,-1,-1)$, complex $(1/4+i\sqrt{15}/4,\ i,\ i)$;
  - $(r,s)=(1,4)$, $k=1$: real $(1)$, complex $(-1+i\sqrt{10}/4,\ 1/2+i,\ i,\ i)$.

  Negating a point gives the mirror pattern ($k\mapsto r-k$).

**Allowed $k$ and the point used** `[exact]` (`scripts/d10_b5_sign_points.out`):

| $n$ | $(r,s)$ | allowed $k$ by $(*)$ | point used |
|---|---|---|---|
| 9 | (9,0) | 4, 5 | real block $k=4$ |
| 9 | (7,1) | 3, 4 | real block $k=3$ |
| 9 | (5,2) | 2, 3 | real block $k=2$ |
| 9 | (3,3) | 1, 2 | exceptional point above |
| 9 | (1,4) | 0, 1 | exceptional point above |
| 10 | (10,0) | 4, 5, 6 | real block $k=4$ |
| 10 | (8,1) | 3, 4, 5 | real block $k=3$ |
| 10 | (6,2) | 2, 3, 4 | real block $k=2$ |
| 10 | (4,3) | 1, 2, 3 | real block $k=2$ |
| 10 | (2,4) | 0, 1, 2 | $(k,r-k)=(1,1)$ |

The script verifies $T=0$, $T(\cdot^3)=0$, all coordinates nonzero, $s_0^2$ not scalar, and the sign count, exactly in
SymPy. Condition $(*)$ is solvable iff $r+2s\ge8$ and $r+s\ge4$, so for every $n\ge8$.

## 4. Numerical end-to-end check

`[numerical]`: `scripts/d10_b5_quintic_check.py` (mpmath 60 digits, SymPy 1.14, about 3 s) → `.out`.
- **Part A.** 7 random irreducible integer polynomials: nonic signatures $(9,0)$ twice, $(7,1)$, $(5,2)$; decic
  signatures $(10,0)$, $(8,1)$, $(2,4)$.
- **Part B.** One polynomial for each of the 10 signatures of §3.2, started from the exact points.

Every run passes every step:
- $T(u),T(u^3)\approx0$, with the intended sign pattern.
- $Q_u|_S$ has radical $\langle u\rangle$ and Witt index $\ge2$ on $S/\langle u\rangle$ (2 or 3, as $(*)$ predicts).
- The line lies in $V(p_1,p_3)$, and $w$ lies in $V(p_1,p_3,p_5)$ (residuals $10^{-39}$–$10^{-62}$).
- $e_1=e_3=e_5\approx0$.
- The crossing residual $|E(t^2)-e_7t^3-e_9t|$ at the real conjugates is $10^{-20}$–$10^{-62}$. The worst case,
  $(4,3)$, has $p_2(w)\approx-4\cdot10^6$, so the residual is small relative to the size of the terms.
- The conjugates of $w$ are distinct, so $w$ is primitive, and $\alpha=\Psi(w)$ is recovered to $10^{-56}$ (not needed
  by the proof).

What this checks: the algebra and the signature claims, end to end. It does not check membership in $P$; that is
the proof's job.

## 5. Drawing (Step 6)

### 5.1 The crossing
- $\Gamma_1$: the graph $y=E(x)$. Its coefficients lie in $P$; this is (R5).
- $\Gamma_2=\{(t^2,\ e_7t^3+e_9t):t\in[a,b]\}$, with $a<b$ rational, $0\notin[a,b]$, and $t_0$ the only root of $tF(t)$ in
  $[a,b]$ (`exists_rat_isolating`). $tF(t)$ is nonzero with finitely many roots, and $0$ is one of them, so the window
  automatically avoids 0.
- $\Gamma_2$ is a cubic Bézier arc with $P$ control points: `cubicPairArc_PConstructibleCurve` (`Basic.lean`) with
  coordinate cubics $(0,0,1,0)$ and $(0,e_9,0,e_7)$.

A point of $\Gamma_2$ lies on $\Gamma_1$ iff $F(t)=0$ iff $t=t_0$. So
$\Gamma_1\cap\Gamma_2=\{(t_0^2,\ e_7t_0^3+e_9t_0)\}$, and `inter_x` gives $t_0^2\in P$. Then
$t_0=\operatorname{sign}(a)\sqrt{t_0^2}\in P$.

### 5.2 The trivial case

If one prefers not to use $t_0\ne0$: $t_0=0$ lies in $P$ anyway, and Step 7 runs the same.

### 5.3 What (R5) really adds: one dial

The affine maps of the plane that send graphs of polynomials to graphs are
$(x,y)\mapsto(\alpha x+\beta,\ \gamma y+\delta x+\varepsilon)$, all available with $P$ parameters.

A monic quintic is first depressed by $x\mapsto x+\beta$, giving $x^5+ax^3+bx^2+cx+d$. The shear removes $cx$ and the
translation removes $d$.
- If $a\ne0$: $x\mapsto\lambda x$ and $y\mapsto\lambda^{-5}y$ with $\lambda=\sqrt{|a|}$ give $x^5\pm x^3+b'x^2$, with
  $b'=b/\lambda^3=b/|a|^{3/2}$.
- If $a=0$: a real cube root normalises $b$ to $1$ or $0$.

So (R5) is equivalent to drawing $y=x^5\pm x^3+b'x^2$ for $b'\in P$. The invariant $b'^2=b^2/|a|^3$ is, up to a constant,
the archive's $I=B_2^2/B_3^3$. With ℚ-graphs it must be rational, and that is the W2 obstruction for B5 (`S62`).
This is the quintic analogue of Lemma Q (`quarticGraph_PConstructibleCurve`), where the affine dials absorb all four
coefficients of a monic quartic. For quintics one dial is left over, so Lemma Q does not extend.

## 6. Corrections to the friend's write-up

1. **The plane must lie in $S$ and avoid $u$, and the sign pattern of $u$ must be balanced.** The write-up uses the
   signature of $Q_u$ on all of $K$, e.g. $(5,5)$ for a totally real decic. The line argument needs $T(u^2v)=0$, i.e.
   $v\in S$. On $S$ the indices drop by up to 2, and $u$ lies in the radical. Witt index $\ge2$ on $S/\langle u\rangle$
   needs $(*)$, so $u$ must be chosen with an allowed number of positive coordinates (Lemma 3).
2. **The conic + binary sextic route for nonreal decics can fail.** A real binary sextic need not have a real zero; for
   $s=1$ the relevant real locus can have two nappes. It is not needed, since B5 covers every signature.
3. **Recovery.** The write-up recovers $\alpha$ by a further degree-$\le8$ step. When $w$ is primitive, $\alpha=\Psi(w)$
   directly by linear algebra; in the minimal-polynomial formulation (§1) no recovery is needed at all (Step 7).
4. **Quintics suffice.** If the rule granted were $P$-sextic graphs, quintic graphs come with it (leading coefficient 0).

The fallback in the write-up (a row-E tangent residual with exact sextics) is not needed and was not checked.

## 7. Scope beyond degree 10, and what this does not do

- **$n\ge11$, not examined.** Steps 1–4 still give $P$-points on $V(p_1,p_3,p_5)$: $(*)$ only gets easier. But the endpoint
  changes.
  - For $n=11,12$, $\chi_w$ has odd part $e_7t^5+e_9t^3+e_{11}t$, which is no longer a cubic Bézier.
  - Also killing $p_7$ would give an odd part $e_9t^3+e_{11}t$ and an even part $E$ of degree 6, so it needs $P$-sextic
    graphs. It also needs a $P$-point of $V(p_1,p_3,p_5,p_7)$, i.e. a $P$-line in $V(p_1,p_3,p_5)$ followed by a septic
    step. The isotropic-plane argument does not give such a line.
- **No effect on the wall.** $M$, $M_8$ and $P_{\mathrm{Alg}}$ are untouched, and W1–W3 keep their scopes. (R5) is a
  toolkit change on a separate track.
- **Formalization is parked** (`FRONTS/lean-queue.md`; Jason, 2026-12-14). §8 is a plan, not code. Lean is not installed
  in this container, so nothing below was compiled.

## 8. Lean plan (sketch, not compiled)

### 8.1 How to state the toolkit hypothesis

A hypothesis like "every $P$-quintic graph is a `PConstructibleCurve`" is a statement about the *existing* inductive
`PConstructibleCurve`. It may be false, and then a theorem assuming it is vacuous. So split the result in two.

**(A) The reduction, about the existing $P$, with no toolkit assumption.** The hypothesis is the engine itself, an open
statement about the current $P$:

```lean
/-- Row B5 engine: a nonzero real root of `E(t²) = a t³ + b t`, with `E` the monic quintic
`x⁵ + c₄x⁴ + c₃x³ + c₂x² + c₁x + c₀` and all data P-constructible, is P-constructible.
(In §2, `a = e₇`, `b = e₉` and the `cᵢ` are the even `e`'s.) -/
def B5Engine : Prop :=
  ∀ c₀ c₁ c₂ c₃ c₄ a b t : ℝ,
    PConstructible c₀ → PConstructible c₁ → PConstructible c₂ → PConstructible c₃ →
    PConstructible c₄ → PConstructible a → PConstructible b → t ≠ 0 →
    (t ^ 2) ^ 5 + c₄ * (t ^ 2) ^ 4 + c₃ * (t ^ 2) ^ 3 + c₂ * (t ^ 2) ^ 2 + c₁ * t ^ 2 + c₀
      = a * t ^ 3 + b * t →
    PConstructible t

theorem root_Pconstructible_deg10_coeffs_of_B5 (hB5 : B5Engine) {q : ℝ[X]} (hq : q ≠ 0)
    (h10 : q.natDegree ≤ 10) (hcoef : ∀ k, PConstructible (q.coeff k)) {α : ℝ}
    (hα : q.eval α = 0) : PConstructible α
```

**(B) The drawing.**

```lean
def QuinticGraphRule : Prop :=
  ∀ p : ℝ[X], p.natDegree ≤ 5 → (∀ i, PConstructible (p.coeff i)) →
    PConstructibleCurve {pt : ℝ × ℝ | pt.2 = p.eval pt.1}

theorem B5Engine_of_quinticGraph (h : QuinticGraphRule) : B5Engine
```

**(C) Once Jason adds the rule to `Defs.lean`** (the UI side is realized by F5, §0). The faithful model is one new constructor in `Defs.lean`, either `poly_graph` with
`PConstructible` coefficients for degree $\le5$, or the one-dial family of §5.3. Then `QuinticGraphRule` becomes a
theorem and (A)+(B) give D10 outright. A grep finds no proof by recursion on `PConstructible`/`PConstructibleCurve` outside
`Scratch/`, so adding a constructor should not break existing proofs; a build would confirm. Until then, (A) is the
honest content.

### 8.2 File layout (proposed `Pptc/Decic/`), with reuse

1. **`Subfield.lean`.**
   - `PSubfield : Subfield ℝ` (carrier `{x | PConstructible x}`), from `PConstructible.add/.mul`, `neg_Pconstructible`,
     `inv_Pconstructible`, `zero_Pconstructible`, `PConstructible.base_one`.
   - Lifting: a real polynomial with `PConstructible` coefficients is `q'.map (algebraMap PSubfield ℝ)`.
   - Reduction: a real root of such a `q ≠ 0` is integral over `PSubfield`, and `minpoly PSubfield α ∣ q'`.
   - About 150 lines.
2. **`TraceForm.lean`.** Port of `Octic/TraceForm.lean` from 8 to generic `n`, on `companionN`:
   - `companionN_trace_pow_aeval` (the proof of `companionN_trace_pow_aeval8` already calls the generic
     `companionN'_trace_pow`);
   - `polyOfVecN`, `HmatN`, and `pkvecN q k v = trace ((aeval (companionN q) (polyOfVecN v)) ^ k)`;
   - P-constructibility from `trace_pow_companionN_Pconstructible` (already generic in `YSpace.lean`);
   - for commuting `A B` (polynomials in the companion matrix), `trace ((s•A + t•B)^k)` for `k = 3, 5` by
     `Commute.add_pow`.
   - About 500 lines.
3. **`Roots.lean`.** Port of `Octic/Roots.lean` (`exists_poly_value_at_root8`, `exists_value_pair8`, …) to generic `n`:
   real polynomials of degree `< n` with prescribed values at the roots (conjugation-compatible). These give the
   elements $s_0$ (§3.2) and the definite directions of Lemma 2. About 500 lines.
4. **`Point.lean`.** Lemma 3:
   - $s_0$ from `Roots.lean` and the §3.2 table (two exceptional signatures; a real-block lemma by the interval argument);
   - the rational direction $d$ by density;
   - the sign change and IVT via `signChange_of_simpleRoot` / `OpenTube.lean`;
   - $\lambda_h$ from `root_Pconstructible_le_five_coeffs`;
   - the sign pattern of $u$ by continuity of the linear maps $v\mapsto\sigma_j(v)$.
   - About 600 lines; the case split by signature is the bulk.
5. **`Plane.lean`.** Lemmas 2 and 4, in the matrix style of `Octic/Cone.lean` and `Octic/TwoPairs.lean`:
   - Gram matrix of $Q_u$ on coordinates of $S'$ (a P-constructible parametrisation, as `Lcomb8` parametrises
     `{p1vec8 = 0}`);
   - positive and negative definite 2-planes in $S'$ from Lemma 2 by a dimension count, projected along $u$;
   - $x_1$ isotropic from `exists_orth_neg_PconstructibleN` (with `P₀ = 0`) and `exists_pos_quadratic_root`;
   - $x_2\perp x_1$ isotropic and not parallel, by generic versions of `exists_isotropic_orth_Pconstructible8` /
     `exists_pos_isotropic_param8` (stated now for `Gram8 q`; they need only a symmetric P-matrix).
   - About 600 lines.
6. **`Tschirnhaus.lean`.** Steps 3–4: `binary_cubic_zero` (exists), a new `binary_quintic_zero` (odd-degree root plus
   `root_Pconstructible_le_five_coeffs`), and the line identity. Output:

   ```lean
   theorem exists_tschirnhaus_odd (q : ℝ[X]) (hmon : q.Monic) (hnat : q.natDegree = n) (hn : n = 9 ∨ n = 10)
       (hsep : q.Separable) (hq : ∀ k, PConstructible (q.coeff k)) {α : ℝ} (hα : q.eval α = 0) :
       ∃ φ : ℝ[X], (∀ k, PConstructible (φ.coeff k)) ∧ φ.natDegree < n ∧ φ ≠ 0 ∧
         ∀ k ∈ ({1, 3, 5} : Finset ℕ), Matrix.trace ((aeval (companionN (n := n) q) φ) ^ k) = 0
   ```

   The real root $\alpha$ is only used to know $r\ge1$. About 300 lines.
7. **`Resolvent.lean`.** Port of `Octic/Resolvent.lean`:
   - `charpoly_aeval_coeff_odd_eq_zero` (coefficients `n-1, n-3, n-5` vanish) from the generic Newton lemma
     `esymm_odd_eq_zero_of_psum_odd_zero'` (`TotallyReal/Newton.lean`; any `CommRing`, `CharZero`, `IsDomain`, so it
     applies over ℂ);
   - the shape of §2 Step 5 from `companionN_charpoly_aeval_isRoot` and
     `charpoly_aeval_companionN_coeff_Pconstructible` (both generic).
   - About 250 lines.
8. **`Engine.lean`.** (B) `B5Engine_of_quinticGraph`: `exists_rat_isolating` applied to the roots of $tF(t)$,
   `cubicPairArc_PConstructibleCurve` for $\Gamma_2$, `PConstructible.inter_x`, then `sqrt_Pconstructible` and the sign.
   Optionally `quinticGraphRule_of_oneDial` (§5.3, the analogue of Lemma Q). About 200 lines.
9. **`Main.lean`.** (A), by contradiction:

   ```lean
   theorem not_minpoly_deg_9_10 (hB5 : B5Engine) {α : ℝ} (hint : IsIntegral PSubfield α)
       (hdeg : (minpoly PSubfield α).natDegree = 9 ∨ (minpoly PSubfield α).natDegree = 10) : False
   ```

   - $q$ is the minimal polynomial mapped to ℝ: monic, separable (irreducible in characteristic 0), with
     P-constructible coefficients. Get φ from `exists_tschirnhaus_odd`, and set $y=\varphi(\alpha)$.
   - $y\in P$: if $y=0$ trivially, otherwise by the resolvent shape and `hB5`.
   - $\varphi-C\,y$ has coefficients in `PSubfield`, degree $<n$, and vanishes at $\alpha$, so it is $0$
     (`minpoly.natDegree_le` / `minpoly.min`).
   - Hence $\varphi=C\,y$, and its trace is $n\,y=0$ (as in `natDegree_ne_zero_of_trace_zero8`). So $y=0$ and
     $\varphi=0$, a contradiction.

   Then `root_Pconstructible_deg10_coeffs_of_B5`: lift $q$; `minpoly ∣ q'`; degree $\le8$ goes to
   `root_Pconstructible_deg8_coeffs`, and 9 or 10 goes to `not_minpoly_deg_9_10`. About 150 lines.

**Size.** About 3,000–3,500 lines in all, comparable to `Pptc/Octic/` (about 3,700). Most of it ports degree-8 files to
generic `n`. The genuinely new parts are the signature/sign-pattern argument (files 3–5), `binary_quintic_zero`, and the
Bézier crossing.

**Simplifications compared with the octic proof.**
- No separability or nonreal case split: the minimal polynomial is irreducible, hence separable.
- No `s = 1` versus `s ≥ 2` split: the Witt-index count is uniform.
- No recovery through a lower-degree theorem: Step 7 replaces it.

## 9. Files

- `scripts/d10_b5_sign_points.py` → `.out`: §3.2 table and exact starting points `[exact]`.
- `scripts/d10_b5_quintic_check.py` → `.out`: end-to-end check, 17 runs `[numerical]`.
