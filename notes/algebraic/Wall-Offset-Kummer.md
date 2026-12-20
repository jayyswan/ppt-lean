# The form surface is a generalised Kummer surface: lines span NS, and a weight relation forces exponential degree

2026-12-19 · Claude Code (Opus 5.5) · Front 4, offset line, `PLAN-wall.md` §0.3 (general certificate). Full $P$ only.
Continues [`Wall-Offset-Certificate.md`](Wall-Offset-Certificate.md) (notation $S_f$, $\pi$, $\ell_j$, $\Delta$, $V$,
$\ell_0$, sign-free, $A_D$-generic as there). New proofs are **[proof-review]**. Script:
`scripts/WALL_form_surface_kummer.py` (output `_out.txt`) **[exact]**. No Lean. No per-family work.

## 0. Gate, summary, and what is new

**Relevance gate (AGENTS §5, PLAN-wall §0.3).**
- (i) *Uniform statement.* For every $f$ of degree $D$ with group $\supseteq A_D$: which curves on $S_f$, over the fields
  where certificates live, can carry certificate points? That is the break point (CI$^\flat$) of Certificate §5.
- (ii) *Outcomes.* §1 corrects the scope of the planned next step (Serrano/Reider for very general $f$). §§2–4 are decided
  statements for **every** such $f$, with no genericity: a structure theorem, a linear relation on line intersections, and a
  degree bound. §5 restates the break point; it is now strictly smaller. The computations check identities and one
  finite optimisation per $D$.

**Results.**
1. **Scope correction** (§1). The planned Reider argument cannot cover the curves in question, and a "very general $f$"
   statement would exclude nothing for targets over $\mathbb Q$.
2. **Theorem K (Kummer structure)** (§2). $S_f\cong\mathrm{Sym}^2(C_f)/V$, where $C_f=\{u^2\in\langle1,X\rangle\}$ is the
   curve of `Wall-Offset-Ampleness.md` Theorem A. For $D=6$ this is the classical model of the Kummer surface of
   $y^2=f(x)$ as three diagonal quadrics in $\mathbb P^5$. So the two certificate objects of the offset line (the curve for
   Theorem A, the surface for Theorem P) are one object.
3. **Cohomology** (§3). $H^2(S_f,\mathbb Q)=\mathbb Q\oplus\bigoplus_{|I|\ge4\text{ even}}\Lambda^2H^1(H_I)$, with $V$ acting
   on the $I$-summand by the character $\chi_I$. Here $H_I:y^2=\prod_{j\in I}(x-\alpha_j)$.
   - For every $f$: the $\chi_I$-part vanishes when $|I|=2$. This gives one linear relation among the lines for each pair
     $\{i,j\}$ (Cor. 3.2).
   - For every $f$ with group $\supseteq A_D$ (via Zarhin): the $2^{D-1}$ lines span $\mathrm{NS}(S_f)_\mathbb Q$, and
     $\rho(S_f)=2^{D-1}-\binom D2$. Every curve's self-intersection is an explicit quadratic form in its intersection
     numbers with the lines (Prop. 3.4).
4. **Theorem W (weight bound)** (§4). Let $f$ have group $\supseteq A_D$. Then every effective divisor on $S_f$ without line
   components that is stable under a group acting on the roots through $\supseteq A_D$ has degree
   $$d\ \ge\ \tfrac14\min\{N_w:\ |D-2w|\le\sqrt D\},$$
   where $N_w$ is the number of sign vectors of weight $w$. Examples: $d\ge21$ for $D=9$, $d\ge84$ for $D=11$,
   $d\ge1287$ for $D=15$; asymptotically $\gg2^D/\sqrt D$. Theorem L had $d\ge D$. With the remaining numerical constraints,
   a **sign-free** such curve has $d\ge63$ for $D=9,10$ and $d>160$ for $D=11$.
5. **Break point** (§5). (CI$^\flat$) shrinks to (CI$^{\flat\flat}$): sign-free curves of exponential degree, meeting lines
   of weight near $D/2$, with gonality $\le D-1$.

**Not done.** No certificate is constructed and no target closes. The gonality half of the break point is untouched. No
conditional corollary is added.

---

## 1. Scope correction for the planned next step

Certificate §7 proposed: show that a very general $S_f$ has no sign-free curve of gonality $\le D-1$, by Serrano/Reider
extension plus BDELU. That argument has three gaps.
- **Reider needs $\Gamma^2>4k$.** Here $k\le D-1$ is the gonality. The genus bound from G0 gives only
  $2p_a-2\ge2\gamma-2\ge d(D-8)/2$, hence $\Gamma^2=2p_a-2-(D-6)d\ge-d(D-4)/2$, which is negative. Curves with
  $\Gamma^2\le4k$, that is $p_a\le1+(D-6)d/2+2k$, are outside Reider's range. The line $\ell_0$ ($\Gamma^2=4-D$) shows the
  range is not empty in general.
- **"Very general" covers no target.** Curves of bounded gonality on $S_f$ exist exactly for $f$ in a countable union of
  closed subsets of moduli. Every $f$ over $\mathbb Q$ could lie in that union. A statement for very general $f$ is a
  method exclusion for no actual target.
- **BDELU and Cayley–Bacharach bound covering families only.** For one curve with a $g^1_k$ the trace argument is empty:
  2-forms pulled back to a one-parameter family of 0-cycles vanish trivially. The curve induction needs one curve per $f$.

So the useful statements are for **every** $f$, and they must control single curves. §§2–4 give such statements for
degree and numerical class. Gonality remains open.

## 2. Theorem K: $S_f$ is $\mathrm{Sym}^2(C_f)/V$

Work over $\bar{\mathbb Q}$ in split coordinates. Then $C_f=\{[u]:u_j^2=a+b\alpha_j\}\subset\mathbb P^{D-1}$ is a smooth
complete intersection of $D-2$ quadrics. It is a $V$-cover of $\mathbb P^1$ branched at the $D$ roots, of genus
$1+2^{D-3}(D-4)$ (Ampleness §3). Let $V$ act on $C_f$ by signs.

**Theorem K.** The coordinatewise product
$$\mu:\ C_f\times C_f\to S_f,\qquad (u,u')\mapsto(u_ju'_j)_j$$
is a finite surjective morphism. It is the quotient by $G=\Delta V\rtimes\langle\tau\rangle$, of order $2^D$, where $\Delta V$ is
the diagonal sign action and $\tau$ is the swap. Hence $S_f\cong(C_f\times C_f)/G=\mathrm{Sym}^2(C_f)/V$. Under $\mu$:
- the residual sign action $(\varepsilon,1)$ becomes the sign action of $V$ on $S_f$;
- the diagonal maps onto $\ell_0$; more generally the graph of $\varepsilon$ maps onto $\varepsilon\ell_0$;
- a point $(u,u')$ over $(t_1,t_2)$ maps to a point with form $(X-t_1)(X-t_2)$.

*Proof.*
- *Image.* If $u_j^2=\lambda(\alpha_j-t_1)$ and $u_j'^2=\lambda'(\alpha_j-t_2)$, then
  $(u_ju_j')^2=\lambda\lambda'Q(\alpha_j)$ with $Q=(X-t_1)(X-t_2)\in\Pi_2$.
- *Morphism.* A point of $C_f$ has at most one zero coordinate, so the product has at least $D-2\ge3$ nonzero
  coordinates.
- *Fibres.* $\mu$ is invariant under $G$. By degrees over $\mathbb P^2=\mathrm{Sym}^2\mathbb P^1$:
  - $C_f\times C_f\to\mathrm{Sym}^2\mathbb P^1$ has degree $2^{2(D-1)}\cdot2=2^{2D-1}$;
  - $\pi:S_f\to\mathbb P^2$ has degree $2^{D-1}$;
  - so $\mu$ has degree $2^D=|G|$, and a general fibre is one $G$-orbit.
- *Finiteness.* $\mu$ is quasi-finite, since a fibre of $C_f\times C_f\to\mathrm{Sym}^2\mathbb P^1$ is finite. A proper,
  quasi-finite morphism is finite.
- *Quotient.* A finite surjective morphism onto a normal variety, whose general fibre is a single orbit of a finite group
  acting over the target, is the quotient map. $S_f$ is smooth (Certificate Prop. 3.1).
- *Diagonal.* $\mu(u,\varepsilon u)=\varepsilon u^2$ with $u^2\in\langle1,X\rangle$.

$\square$

**Arithmetic reading.** Over a field $K$ the fibre of $\mathrm{Sym}^2C_f\to S_f$ over a $K$-point is a $V_f$-torsor, where
$V_f=R_{A/K}\mu_2/\mu_2$. So a $K$-point of $S_f$ is a $K$-point of $\mathrm{Sym}^2$ of a **twist** $C_f^\tau$,
$\tau\in A_K^\times/A_K^{\times2}$. Here $C_f^\tau$ is the set of parameters $z$ with $\tau(X-z)$ a square class. For $D$ odd these
twists are the 2-coverings of $y^2=f(x)$ (compare Certificate Remark 2.4).

A positive definite point is therefore a pair $\{z,\bar z\}$ of non-real parameters on one twist. Theorem A's
certificates are the **untwisted** case $\tau=1$. Theorem P allows any twist, which is the real content of
"larger field" there.

Over $P$ with $K=P(s)$ this reads as follows. A $P$-point with form $Q_z=|X-z|^2$ exists iff $|s-z|\in P(s)$. Then
Theorem P(a) becomes:

> **(Distance form.)** If $n=[P(s):P]\ge9$ and there are $n-2$ pairwise non-conjugate $z\in P(i)\setminus P$ with
> $|s-z|\in P(s)$, then $s\in P$.

This is only a restatement, but it makes the open step concrete: $P$-points of the plane at $P(s)$-rational distance from
$(s,0)$. Lemma 2 of Ampleness says that if $s\notin P$, at most $n-3$ such points exist.

## 3. Cohomology and the Néron–Severi group

Since $\mu$ is a finite quotient, $H^*(S_f,\mathbb Q)=H^*(C_f\times C_f,\mathbb Q)^G$. Decompose
$H^1(C_f)=\bigoplus_\chi H^1_\chi$ by characters of $V$. Characters are the even subsets $I\subseteq[D]$, with
$\chi_I(\varepsilon)=(-1)^{|\varepsilon\cap I|}$. The quotient $C_f/\ker\chi_I$ is the double cover of $\mathbb P^1$ branched
at $\{\alpha_j:j\in I\}$, namely $H_I$. So $H^1_{\chi_I}\cong H^1(H_I)$, of genus $g_I=|I|/2-1$. This is zero for $|I|\le2$.

**Prop. 3.1.** $b_1(S_f)=0$, and
$$H^2(S_f,\mathbb Q)=\mathbb Q\,h\ \oplus\bigoplus_{|I|\ge4\ \text{even}}\Lambda^2H^1(H_I),$$
as Hodge structures, orthogonally for the intersection form. The sign action of $V$ is trivial on $h$ and acts on the
$I$-summand by $\chi_I$. In particular $p_g=\sum_I\binom{g_I}2$ and $b_2=1+\sum_I\binom{2g_I}2$.

*Proof.*
- $H^1(C_f\times C_f)^{\Delta V}=0$, because $H^1(C_f)^V=H^1(\mathbb P^1)=0$.
- In $H^2(C_f\times C_f)$:
  - the part $H^2\otimes H^0\oplus H^0\otimes H^2$ contributes one swap-invariant class $h$;
  - in $H^1\otimes H^1=\bigoplus_{I,J}H^1_I\otimes H^1_J$, the diagonal $\Delta V$ acts by $\chi_I\chi_J$, so only $I=J$
    survives;
  - the swap acts on $H^1_I\otimes H^1_I$ by $a\otimes b\mapsto-b\otimes a$, whose invariants are $\Lambda^2H^1_I$.
- The residual $(\varepsilon,1)$ acts on $H^1_I\otimes H^1_I$ by $\chi_I(\varepsilon)$.

$\square$

**Checks `[exact]`** (script §§1–2, for $D=5,\dots,20$):
- $2+b_2$ equals the Chern number $c_2(S_f)=\tfrac12(D^2-9D+24)\,2^{D-3}$;
- $p_g$ equals $h^0(\mathcal O_{S_f}(D-6))$, computed from the Koszul complex.

Known cases: $D=5$ gives $b_2=6$ (a quartic del Pezzo); $D=6$ gives $b_2=22$, $p_g=1$, and generic $\rho=17$ (the Kummer surface).

**Cor. 3.2 (line relation, every $f$).** For every pair $i\ne j$ the divisor
$$R_{ij}=\sum_{\varepsilon\in V}\chi_{\{i,j\}}(\varepsilon)\,\varepsilon\ell_0$$
is zero in $H^2(S_f,\mathbb Q)$. Hence, for every curve $\Gamma\subset S_f$,
$$\sum_{\varepsilon\in V}\chi_{\{i,j\}}(\varepsilon)\,(\Gamma\cdot\varepsilon\ell_0)=0 .\tag{R}$$

*Proof.* $R_{ij}$ lies in the $\chi_{\{i,j\}}$-isotypic part of $H^2$, which is zero by Prop. 3.1 because $g_{\{i,j\}}=0$.
$\square$

*Independent check.* The script (§4) checks the case $D=5$ directly in Pic of the quartic del Pezzo
$\mathrm{Bl}_5\mathbb P^2$:
- identify $\ell_0=2h-\sum e_i$, $e_j\ell_0=e_j$ and $e_ie_j\ell_0=h-e_i-e_j$;
- the intersection graph of the 16 lines is then the Cayley graph of $V$ with generators $e_j$ (the Clebsch graph);
- all ten relations $R_{ij}=0$ hold in $\mathbb Z^6$.

**Lemma 3.3 (line Gram matrix).** $\ell_0\cdot\varepsilon\ell_0$ equals $4-D$ if $\varepsilon=0$, equals $1$ if
$|\varepsilon|=1$, and is $0$ otherwise. Each $\chi_I$ is an eigenvector of the Gram matrix with eigenvalue $4-2|I|$. Its rank
is therefore $2^{D-1}-\binom D2$, and its kernel is spanned by the characters with $|I|=2$.

*Proof.*
- $\ell_0\cap\varepsilon\ell_0\ne\varnothing$ needs $w\in\langle1,X\rangle$ with $\varepsilon w\propto w$. Since $w$ has at most
  one zero coordinate, this forces $|\varepsilon|=1$ and $w\propto X-\alpha_j$. Two distinct lines through a point of a
  smooth surface meet transversally.
- $\ell_0^2=4-D$ by adjunction.
- Eigenvalue: $(4-D)+\sum_j\chi_I(e_j)=(4-D)+(D-2|I|)$.

The script checks the eigenvectors exactly for $D\le11$, and the rank with numpy for $D\le10$. $\square$

**Prop. 3.4 (NS for groups $\supseteq A_D$; exact $\Gamma^2$).** Let $f$ be defined over a field of characteristic 0
with group $S_D$ or $A_D$, $D\ge5$. Then:
- $\mathrm{NS}(S_f)_\mathbb Q$ is spanned by the $2^{D-1}$ lines, and $\rho(S_f)=2^{D-1}-\binom D2$.
- For every curve $\Gamma$ that is not a line, put $m_\varepsilon=\Gamma\cdot\varepsilon\ell_0\ge0$ and
  $\hat m(I)=\sum_\varepsilon\chi_I(\varepsilon)m_\varepsilon$. Then $\hat m(\varnothing)=4d$, where $d=\Gamma\cdot H$, and
  $$\Gamma^2=\frac{d^2}{2^{D-3}}-\frac1{2^D}\sum_{|I|\ge4}\frac{\hat m(I)^2}{|I|-2},\qquad
  \Gamma\cdot\varepsilon\Gamma=\sum_I\chi_I(\varepsilon)\,\frac{\hat m(I)^2}{2^{D-1}(4-2|I|)}\ \ (|I|\ne2).$$
- For an arbitrary $f$ the right-hand side is an upper bound for $\Gamma^2$ (Hodge index on the orthogonal complement).

*Proof.*
- **Rank.** Hodge classes in $\Lambda^2H^1(H_I)$ are $\mathrm{NS}(J(H_I))_\mathbb Q$, the Rosati-symmetric part of
  $\mathrm{End}^0$.
  - For $|I|=4$ this summand is one-dimensional anyway.
  - For $|I|\ge6$, the factor $\prod_{j\in I}(x-\alpha_j)$ lives over the fixed field of the stabiliser of $I$. Its group
    there is $S_{|I|}$, or contains $A_{|I|}$: the projection of $(S_I\times S_{I^c})\cap A_D$ to $S_I$ is onto when
    $|I^c|\ge2$, and contains $A_{|I|}$ when $|I^c|\le1$. Zarhin's theorem (char 0, degree $\ge5$, group $S_n$ or $A_n$
    gives $\mathrm{End}=\mathbb Z$) then gives rank 1.
  - So $\rho=1+\#\{I:|I|\ge4\ \text{even}\}=2^{D-1}-\binom D2$, which equals the line rank of Lemma 3.3.
- **Self-intersection.** Write $\Gamma_I$ for the $\chi_I$-component of $\Gamma$. By Lemma 3.3 its square, for
  $\ell_0$, is $(4-2|I|)/2^{D-1}$. When $\mathrm{NS}^{\chi_I}$ is spanned by $(\ell_0)_I$, comparing
  $\Gamma_I\cdot\ell_0=\hat m(I)/2^{D-1}$ gives $\Gamma_I^2=\hat m(I)^2/(2^{D-1}(4-2|I|))$. The isotypic parts are
  orthogonal. The same computation with $\chi_I(\varepsilon)$ inserted gives $\Gamma\cdot\varepsilon\Gamma$.

$\square$

*Sanity checks `[exact]`* (script §7, for $D=7,9,10,11$):
- the hyperplane profile $m\equiv1$ gives $\Gamma^2=2^{D-3}=H^2$;
- the line's own profile ($m_0=4-D$, $m_1=1$) gives $\Gamma^2=4-D$.

*Citation.* Yu. G. Zarhin, *Hyperelliptic Jacobians without complex multiplication*, Math. Res. Lett. 7 (2000); see also
arXiv math/0311137 (introduction). This is cited from the abstracts and introductions, not re-read in full. Cor. 3.2 and
Theorem W below do **not** use it.

## 4. Theorem W: a weight relation forces exponential degree

Let $\Gamma$ be an effective divisor on $S_f$ without line components, stable under a group that acts on the roots
through a subgroup containing $A_D$. Example: a curve defined over an $A_D$-generic field $F'$, such as
$F'\subseteq\tilde E$ when $s\notin P$ (Certificate Lemma 2.2), together with its conjugates. Galois conjugation sends
$\varepsilon\ell_0$ to $\xi_\sigma(\varepsilon)\ell_0$, a coordinate permutation. $A_D$ is transitive on $w$-subsets, so
$m_\varepsilon=\Gamma\cdot\varepsilon\ell_0$ depends only on the weight $w=\min(|\varepsilon|,D-|\varepsilon|)$. Write $m_w$ for
this value. Let $N_w$ be the orbit size: $\binom Dw$, or $\tfrac12\binom D{D/2}$ when $w=D/2$.

**Theorem W.** With $c_w=N_w\big((D-2w)^2-D\big)$:
$$\sum_wc_w\,m_w=0,\qquad\sum_wN_w\,m_w=4d,\qquad m_w\in\mathbb Z_{\ge0}.$$
Hence $\Gamma$ meets some line of weight $w$ with $|D-2w|\le\sqrt D$, and
$$d\ \ge\ \tfrac14\min\{N_w:\ |D-2w|\le\sqrt D\}\ \sim\ c\,2^D/\sqrt D .$$
No genericity of $f$ is needed beyond the group; in particular this does not use Zarhin.

*Proof.* Average (R) over the $\binom D2$ pairs. For one weight-$w$ orbit,
$\sum_{\{i,j\}}\sum_{\varepsilon\in O_w}\chi_{ij}(\varepsilon)=N_wK_2(w)$, where
$K_2(w)=\binom w2+\binom{D-w}2-w(D-w)=\tfrac12\big((D-2w)^2-D\big)$. Pair-independence of the orbit sum is checked by
brute force in script §5 (Krawtchouk symmetry). So (R) becomes $\sum_wc_wm_w=0$. The vector $m$ is nonzero and
nonnegative, so it must have support where $c_w\le0$, that is $|D-2w|\le\sqrt D$. Then $4d\ge N_w$ for such $w$.
$\square$

**Exact minima** (script §6, a shortest-path search over the relation, with $4\mid\sum N_wm_w$). The bound is
nearly attained by the numerical constraints alone:

| $D$ | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| min $d$ (Thm W numerics) | 21 | 35 | 84 | 126 | 330 | 462 | 1287 |
| Theorem L (Certificate) | 7 | 8 | 11 | 12 | 13 | 14 | 15 |
| hyperplane $2^{D-3}$ | 64 | 128 | 256 | 512 | 1024 | 2048 | 4096 |

For $D=16,\dots,40$ the closed-form bound is listed in the output. For example, $D=20$ gives $d\ge23095$.

**Sign-free refinement** (script §7, uses Prop. 3.4). Add the conditions:
- $\Gamma^2\in\mathbb Z$ and $\Gamma^2\equiv(D-6)d\pmod2$;
- $\Gamma\cdot\varepsilon\Gamma\in\mathbb Z_{\ge0}$ for $\varepsilon\ne0$;
- the G0 genus bound $p_a\ge1+d(D-8)/4$.

Up to the stated caps, the admissible profiles are:
- $D=9$: $d=63$ ($m=(6,0,1,1,1)$, $\Gamma^2=57$) and the hyperplane profile, $d=64$. Nothing smaller.
- $D=10$: smallest $d=63$; 24 profiles up to $d=128$.
- $D=11$: none with $d\le160$.

These are necessary conditions on numerical classes, not existence statements.

**Consequences.**
- Theorem L's survivors at $D=9,10$ ($(d,r)\in\{(7,4),(8,4),(8,5)\}$ and $(8,4)$) are excluded. Theorem L now holds for all
  $D\ge9$, with the much larger bound above.
- Lines of weight $\approx D/2$ are forced. They are the translates $\varepsilon\ell_0$ farthest from $\ell_0$ in the Clebsch-type
  graph. A curve built near $\ell_0$ cannot satisfy (R).
- The bound concerns $A_D$-stable divisors. Over $P(i)$, where the group of $f$ is unknown (Certificate §6), the orbits can
  be smaller and the bound weaker. The scope is the same as G0 and L.

## 5. The break point, restated

Curve induction (Certificate Prop. 5.1) needs, for each $f$, a curve over $P$ of $P$-gonality $\le D-1$ through the positive
definite region. Over $A_D$-generic fields, §4 and Certificate §4 now force:

> **(CI$^{\flat\flat}$).** A sign-free curve of degree $d\ge\tfrac14\min_{|D-2w|\le\sqrt D}N_w$ (e.g. $\ge63$ at
> $D=9,10$, $>160$ at $D=11$), genus $\ge1+d(D-8)/4$, line profile satisfying (R) with support at weights near $D/2$,
> $\Gamma^2$ given by Prop. 3.4, and gonality $\le D-1$.

This is strictly smaller than (CI$^\flat$): it removes all sign-free classes of degree below an exponential bound. The
gonality condition is untouched. For gonality, the analysis splits by $\Gamma^2$, which Prop. 3.4 now computes from $m$:
- $\Gamma^2>4(D-1)$: a Reider decomposition $\Gamma\equiv M+N$ inside the explicit lattice of Prop. 3.4;
- $\Gamma^2\le4(D-1)$: an argument specific to small self-intersection is needed. None is known.

## 6. What this does not do

- No certificate, no target, no row moves.
- No gonality statement.
- (R) and Theorem W hold over $\mathbb C$ for curves; they say nothing about isolated points. The arithmetic question
  (Distance form, §2) is untouched.
- Cited, not re-proved: Zarhin's theorem (Prop. 3.4 only); the standard facts on quotients by finite groups and on
  Hodge classes of abelian varieties.

## 7. Next

1. **Low-$\Gamma^2$ regime of (CI$^{\flat\flat}$).** Prop. 3.4 gives $p_a$ exactly from $m$. Test whether
   $\Gamma^2\le4(D-1)$ is compatible with (R), G0, and gonality $\le D-1$, using the plane model (degree $2d$, even
   contacts) and the map to $\mathrm{Sym}^2C_f$. A curve of gonality $k$ on $S_f$ lifts to a correspondence on $C_f$.
2. **High-$\Gamma^2$ regime.** Reider decompositions in the lattice $\mathbb Qh\oplus\bigoplus\mathbb Q\theta_I$, with $N$
   moving and $M\cdot N\le k$. The $V$-characters make this a finite check per $D$.
3. **Arithmetic side.** The twist reading of §2 identifies Theorem P points with quadratic points on 2-coverings of
   $y^2=cf(x)$. Ask whether 2-descent tools bound the number of twists that can carry non-real quadratic points, uniformly
   in $f$. Do not compute examples for specific $f$ (drift stop).
