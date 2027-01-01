# Review of “Rational Kernels” and an attempt at its §3

2027-01-01 UTC · Claude (Opus 5.5) · Front 4 · Full $P$ · review of
[Wall-Rational-Kernels.md](Wall-Rational-Kernels.md) (Codex, same date)

**Verdict in one paragraph.** The formulas of §1 are correct [exact],
with a harmless over-restriction ($b_j>1$ can be relaxed to
$b_j>0,\ b_j\ne1$). The circle argument of §2 is correct but proves
only that $\|Z-p\|^2-R^2$ is not the target *as a function*; it says
nothing about a zero on one real sheet, and it is already contained in
the conic kernel of [Square Sections §2](Wall-Square-Sections.md).
Reading (2) at an unknown slope is **equivalent** to
$P_{\rm Alg}=\mathbb R_{\rm alg}$, not easier: after clearing
denominators it is $F(t^2)=0$. For the §3 experiment we show that
any construction of the kind asked for (settings chosen from the
coefficients, a crossing identity “difference = target × unit”)
forces the partner curve through the whole conjugate orbit of the
crossing point. This makes the **partial-fraction structure drop out**,
and §3 becomes the plane-partner problem of
[Double Offsets §5](Wall-Double-Offsets.md) with $F(t^2)$ in place of
the trace norm. Conics and single-chain line readouts are excluded
on that orbit. The note's own two-term partners do pass through it
over $\mathbb R$ for $n=2$ [numerical], so the break point is
arithmetic: choosing the partner's settings in $P$. **The wall does not move.**

Script and output: [WALL_rational_kernels_check.py](scripts/WALL_rational_kernels_check.py),
[.out](scripts/WALL_rational_kernels_check.out).

## 0. Relevance gate

Uniform statement: *for every $f$, a drawing with an isolated crossing
reads a root from (2)* (wall node: real closedness of $P_{\rm Alg}$,
[PLAN-wall §3](PLAN-wall.md)). Mechanism tested in §3: two offset
chains at independent slopes $t,s$, crossing $Z(t)=W(s)$, with the
identity requested in the note. Falsifiable test: (i) does the
identity force an orbit condition that a fixed class of partners
cannot meet? (ii) for $n=2$, does a real partner of the note's form
through that orbit exist? Either a negative (i) or a negative (ii)
would be a scoped no-go for the note's partner class. A positive (ii)
would locate the break point in the choice of settings. Time box: one hour. Actual
compute: about five minutes.

## 1. Check of §1 (formulas (1)–(2)) [exact]

All identities are checked symbolically in Part A of the script:
$V_b'=b(1,t)/(t^2+b)^{3/2}$; $\|V_b\|^2=1+b(b-1)/(t^2+b)$;
partial fractions (1) with $c=\operatorname{lc}F$ (because
$\deg D=\deg F=n$) and $a_j=F(-b_j)/D'(-b_j)$; and (2) equals
$F(t^2)/D(t^2)$ identically.

Remarks:

* **$b_j>1$ is stronger than needed.** Any distinct $b_j>0$ with
  $b_j\ne1$ work. For $b\in(0,1)$ the factor $b(b-1)$ is negative and
  is absorbed into $d_j$ (checked with $b_1=1/2$). Only $b=1$ fails,
  because $V_1$ is the unit normal and $\|V_1\|\equiv1$.
* If $F(-b_j)=0$ then $a_j=0$ and that term is simply absent.
* $t_*=\sqrt{\alpha-r}$ is real because $r<\alpha$. It is an isolated
  zero of (2) because (2) is $F(t^2)/D(t^2)\not\equiv0$, which has no
  poles on $\mathbb R$.
* $V_b$ is the displacement $H_q$ of
  [Reciprocal Sections §1](Wall-Reciprocal-Sections.md) with $b=q^2$.
  A single $V_b$ traces the ellipse $x^2+y^2/b=1$.

**Status of (2) as a target.** Because (2) is $F(t^2)/D(t^2)$, the
statement “every isolated real zero of
$c'+\sum_j d_j\|V_{b_j}(t)\|^2$ with data in $P$ is in $P$” is
equivalent to $P_{\rm Alg}=\mathbb R_{\rm alg}$. One direction is §1.
The converse is trivial because $t_*^2$ is a root of a polynomial over $P$. So (2) is a
restatement of the wall (AGENTS §5 rule 7), and its only new content
is the geometric remark that the partial-fraction terms are squared
offset lengths. Compare [Reciprocal Sections Thm 1](Wall-Reciprocal-Sections.md):
every isolated zero of an element of $P+\sum_jP\rho_j$, with
$\rho_j=(t^2+b_j)^{-1/2}$, is already drawable [proof-review]. The
note needs $P+\sum_jP\rho_j^2$. The whole gap is the squares.

## 2. Check of §2 (circle) [exact] expansion, [proof-review] argument

Expansion (3) is correct (Part A). More generally, for an arbitrary
conic $G=g_{20}x^2+g_{11}xy+g_{02}y^2+g_{10}x+g_{01}y+g_{00}$ and
$Z=h_1V_{b_1}+h_2V_{b_2}$,
$$
G(Z(t))=A(t)+B_1\rho_1+B_2\rho_2+C\rho_1\rho_2,\quad
C=h_1h_2\bigl(2g_{20}t^2-g_{11}(b_1+b_2)t+2g_{02}b_1b_2\bigr),
\quad B_i=h_i(g_{10}t-g_{01}b_i).                              \tag{R1}
$$
The sign-flip argument of §2 is right: the $\rho_i$ have independent
square classes over $\mathbb C(t)$, so averaging over flips extracts
$C$, and a rational left side forces $h_1h_2=0$.

**Scope.** This excludes only the *functional identity*
$\|Z-p\|^2-R^2\equiv(\text{rational})$. A crossing needs one zero on
one real sheet. That is one scalar condition, and the flip argument does not touch it.
The same mixed coefficients, $2l_il_j(\beta,\delta/(b_ib_j))$, are
already written and used in [Square Sections §2](Wall-Square-Sections.md),
where an ellipse crossing of this same $Z$ is drawn. §2 adds no new
restriction beyond that. The note itself concedes the scope (“a
particular zero can still occur”).

## 3. Attempt at §3: two slopes

### 3.1 What the requested identity forces [proof-review]

Let all settings of $Z$ (shifts $b_i$, weights $h_i$) and of $W$
lie in a field $K\subset\mathbb R$ that is computed from the
coefficients without the root. Suppose, as §3 asks, that near
$t_*$ one coordinate gives a real branch $s=\sigma(t)$ and the
other coordinate difference is $\Delta=T\cdot u$ with $u$ finite and
nonzero. Then the crossing point $p_*=Z(t_*)$ lies on the algebraic
curve $W$ defined over $K$. Hence **every $K$-conjugate of $p_*$
lies on $W$.**

*Orbit size.* For general data the conjugates are all points of $Z$
over the $n$ roots $X_j$ of $F$, with both signs of $t$ and all $2^n$
signs of the $\rho_i$: $n\,2^{n+1}$ points. This is exactly
$\operatorname{div}_0(T)$ on the curve $B:\ \{t,\rho_i^2(t^2+b_i)=1\}$,
which maps birationally onto $Z$
([Double Offsets §1](Wall-Double-Offsets.md)). Exact check for $n=2$
(Part B): $F=X^2-6X+7$, $b=(2,3)$, $h=(1,2)$. The primitive
coordinate $x+3y$ of $p_*$ has minimal polynomial of degree $16=2\cdot2^3$
over $\mathbb Q$ [exact]. In the wall case ($\alpha\notin P$, so $\deg_P\alpha\ge9$
by the octic theorems [Lean]) the same holds as soon as the square classes of
$X_*$ and $X_*+b_i$ are independent over $P(X_*)$. Call this
hypothesis (H). It is generic but not proved for every choice of $b$.

**Consequence 1 (the partial fractions drop out).** The orbit depends
only on $F$ and on the curve $Z$, not on how $T$ is written. The
construction requires a **drawable** plane curve $W$ over $K$ through
$\operatorname{div}_0 F(t^2)$ on $Z$, equivalently a crossing whose
eliminant in $t$ is divisible by $F(t^2)$. Plane curves over $K$
through the orbit exist without any root: a linear count gives them
once $(\delta+1)(\delta+2)/2>n2^{n+1}$, and the numerator of $T$
written as a rational function of $(x,y)$ on $Z$ is an explicit one. What is open is **drawability**. This is
precisely the situation of [Double Offsets §5](Wall-Double-Offsets.md)
(“a plane partner exists for every input, but no arc is offset-drawable”),
with the target $F(t^2)$ in place of the trace norm (8). Adding a
fraction $a/(X+b)$ replaces $\operatorname{div}_0T$ by the zero
divisor of a *different* polynomial, so nothing of the old partner
survives. The additivity of (2) does not pass to zero sets, and
“repeat one fraction at a time” has no content at the crossing step.

**Consequence 2 (conics) [proof-review].** Under (H) with at least
three distinct values of $t^2$ in the orbit ($n\ge2$ already gives
four values of $t$), no conic $G$ over $K$ in any placement passes
through the orbit when two weights $h_1h_2\ne0$. Indeed the flip
components of (R1) must each vanish at all $\pm\sqrt{X_j}$. $C$ has
degree $\le2$ in $t$, so $C\equiv0$, which gives $g_{20}=g_{11}=g_{02}=0$. Then
$B_i\equiv0$ gives $g_{10}=g_{01}=0$. This covers circles of any centre,
ellipses ($=$ one-term partners $W=p+AkV_\beta$) and hyperbolas. It is
a labelled repair of the scope of note §2, not a new node (rule 8).

**Consequence 3 (one chain, one line) [proof-review].** By
[Double Offsets Thm 5, (10)](Wall-Double-Offsets.md) a single offset
chain has coordinates $R(t)+\sum_j\lambda_jM_jl/\sqrt{q_j(t)}$ over a
drawable rational base $R$. A line readout on it has radical components
that are linear in $t$. Under (H) they vanish identically, so
$F(t^2)$ must divide the numerator of $c+aR_x+bR_y$. The base
alone must then cut the $2n$ points $\pm\sqrt{X_j}$ out on a line.
That needs plane degree $\ge2n$ by Bézout, and it is the original
problem for that base. So the squared terms
cannot come from one chain. They must come from the nonlinear
step, that is, from a genuine second curve.

### 3.2 Does a partner of the note's form exist at all? [numerical]

Heuristic tested (rule 2(a)): “the note's two-term partners are too
rigid to meet the orbit”. Take $n=2$ and the symmetric partner
$W(s)=\operatorname{diag}(a,e)\bigl(V_{\beta_1}(s)+k_2V_{\beta_2}(s)\bigr)$.
Both $Z$ and $W$ are invariant under the two axis reflections, so the 16
orbit points reduce to 4 conditions. The unknowns are
$h_2,a,e,k_2,\beta_1,\beta_2$ and four slopes $s$: 8 equations in 10 unknowns.
Newton from random starts, with $\beta_1,\beta_2$ frozen, gives
**10 nondegenerate real solutions** ($h_2,a,e,k_2\ne0$, residual
$<10^{-15}$). The full $8\times10$ Jacobian has rank 8 there (smallest
singular value $0.079$), so the real solution set is a smooth surface
(Part C). Outcome: the heuristic is **false**. Real two-term partners
through the whole orbit exist, and the obstruction is not in the
real or complex geometry. Isolation and transversality of the crossing on
the drawn arc were not checked.

### 3.3 Exact break point

The identity that the note asks for holds iff the settings of $W$ give
a **$P$-point of the partner variety** $\mathcal V_f=\{W\supseteq
\operatorname{div}_0F(t^2)\text{ on }Z\}$. This variety is defined
over the coefficient field. For $n=2$ it has a smooth real surface of
points. For general $n$ the count is $n2^{n-1}$ conditions against about
$2m+n$ parameters for an $m$-term symmetric partner. Finding a $P$-point
on such a variety with real points is an instance of the PRC form of the wall
([INDEX §1](ledger/INDEX/20-where-things-stand.md)). It is easier only if
$\mathcal V_f$ has special structure (rational, or fibred in curves
that are already accessible). Nothing in the note or here supplies that
structure. This is the same break point as the partner problem of
Double Offsets §5 and the auxiliary-setting problem of
[Local Sections §10](Wall-Local-Sections.md). It is **not strictly smaller**.

**Arc-length variant.** The guarded chain has parallel tangents, so
its signed arc length is **additive**:
$Z'=(1,t)\sum_ih_ib_i(t^2+b_i)^{-3/2}$ (Part A). Hence the length is
$\sum_ih_i\ell_{b_i}(t)$, where $\ell_b$ is the arc length of the ellipse
$x^2+y^2/b=1$ in the slope parameter. Arc-length inversion therefore
solves $\sum_ih_i\ell_{b_i}(t)=L$. These are sums of elliptic arc lengths, not of the
squared lengths in (2). No route to the rational target is visible.
That these sums are never algebraic for distinct $b_i\ne1$ is *not*
proved here.

## 4. What this changes

* Note §1: correct, a restatement of the wall (rule 7). Note §2: correct,
  with functional scope only. It is subsumed by Square Sections §2.
* Note §3: reduced to the known plane-partner / settings problem.
  The partial-fraction shape plays no role after the orbit step.
  The conic and single-chain partners are excluded on the orbit under
  (H). The note's two-term partners are *not* excluded over $\mathbb R$.
* No node of the wall map changes. ~~The direction is paused.~~
  *Reopened the same day at the user's direction.* The development is in
  [Rational Kernels Partners](Wall-Rational-Kernels-Partners.md). It gives
  the Partner Lemma (linear weights, sibling conditions over $P$) and
  locates the break point at $P$-points on conjugate-branched square curves.
