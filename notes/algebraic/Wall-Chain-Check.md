# Chain check: Elliptic Shifts → Nearby Poles → drawing, end to end

Claude Code, 2026-12-22. Front 4 (offset line), PLAN-wall §0 rule (b) (end-to-end validation of a chain of
[proof-review] steps). Script: `scripts/WALL_chain_e2e.py`, output `scripts/WALL_chain_e2e_out.txt`
(Python 3.11, SymPy 1.14, mpmath 1.3, about 3 minutes).

**What is checked.** The value here is the check of the chain, not the instance. Degree five is already in $P$ by the
octic rule.

## 0. Gate

- *Chain.* [Elliptic Shifts](Wall-Elliptic-Shifts.md) §2, formula (4): one elliptic point gives $Y=s^2$, $Y+A$ and
  $Y+B$ as squares. Then [Nearby Poles](Wall-Nearby-Poles.md) Thm 1: the placement (§§1–2), the drawing (§3: cubic
  Bézier base, ellipse terms as offsets, circle guard, isolated crossing, guard readout), and recovery of the input root.
  The steps were checked one at a time before: ES §7 controls, NP §5 placements. Before this note the chain had never
  been run on one input with the curves actually drawn. PLAN-wall §0 names this gap as one reason for rule (b).
- *Why degree five.* Nearby Poles needs $n-3$ forms. Elliptic Shifts gives exactly two. So $n=5$ is the one degree in
  which the chain is complete with no open step.
- *Outcomes stated in advance.* (a) A failure in any step is an error in a [proof-review] note, to be recorded and
  fixed. (b) If every step passes, the chain is validated at the level of formulas and drawing semantics. Neither
  outcome says anything about the open step ($n-5$ further forms).
- *Time box:* one hour of compute; used about 3 minutes.

## 1. Inputs

The elliptic point is **planted**. Take $f=XR_1(X)^2-(X+A)(X+B)$. Then $(X,XR_1)$ is a $K$-point of
$y^2=X(X+A)(X+B)$ over $K=\mathbb Q[X]/f$. The existence half of ES (§1: rank parity on twists, with the Sha input)
is **not** tested, and one example cannot test it.

| input | $f$ | $(A,B)$ | group, real roots |
|---|---|---|---|
| 1 | $X^5-2X^4-5X^3+5X^2+5X-3$ | $(1,3)$ | $S_5$, 5 |
| 2 | $X^5-12X^3-X^2+27X-14$ | $(2,7)$ | $S_5$, 5 |
| 3 | $16X^5-8X^4-47X^3+11X^2+27X-8$ | $(1,8)$ | $S_5$, 5 |

In each case $s=w_0(U)$ is primitive and totally real, so all 5 embeddings are tested: 15 drawings in all.

## 2. Steps and results

1. **ES formula (4)** [exact]. $s^2+A=r_A^2$ and $s^2+B=r_B^2$ hold in $K$. The minimal polynomial of $s$ has
   degree 5. The forms $T^2+A$ and $T^2+B$ are re-expressed in the $s$ power basis, with the input $x$ as a
   polynomial in $s$.
2. **NP placement** [exact], from `WALL_nearby_poles.placement` (unchanged). Rank 2. $(w,z,c)=(0,1,0)$ in all
   three cases. $\lambda$ is a real quadratic irrational. All quotient-algebra identities of NP (3) pass.
3. **Drawing** [numerical, 60 digits], at each real embedding $s_0$:
   - *Signs.* The branch of $\sqrt{Q_j(T)}$ is fixed by the sign of $r_j(s_0)$. All four sign patterns occur.
   - *Base.* The pole part $Ag_z+Bk_z$ equals the cubic Bézier of NP §3,
     $X=-Ar^2-2Br^3$, $Y=zX-2Ar-3Br^2$, $r=1/(T-z)$ (discrepancy $<10^{-56}$).
   - *Offsets.* Each term $a\,\sigma\sqrt{(T-p)^2+q^2}$ equals the operation "apply $M^{-1}$, offset by
     distance $a\sigma$ along $N(\tau)=(\tau,-1)/\sqrt{1+\tau^2}$, apply $M$", where $M=\begin{pmatrix}1&0\\ p&q\end{pmatrix}$
     and $\tau=(T-p)/q$. Checked on every partial arc at three slopes (discrepancy $<10^{-56}$).
   - *Guard.* Guard radius $R_0=1$ already makes every guarded partial arc regular ($h''\ne0$) on the window.
   - *Crossing.* The algebraic prediction (both curves pass through one point at slope $s_0$) holds to $10^{-56}$.
     An independent 2-D Newton search from a $7\times7$ grid of starts on the slope window finds exactly one crossing,
     at parameters $(s_0,s_0)$ to $10^{-59}$. The crossing is transversal: the slopes are $s_0$ and
     $s_0+\lambda(s_0-c)$.
   - *Readout.* The guard readout returns $s_0$ to $10^{-55}$.
   - *Recovery.* $x(s_0)$ is a root of $f$ to $10^{-52}$.

**Result.** Every step passes on all 15 embeddings. No error was found in ES §2 or NP §§1–3. Outcome (b) holds.

## 3. Two findings about the drawing step

**F1. The guard readout is a tangency** [proof-review, short; numerically confirmed]. Let $G$ be the guarded arc,
$D=Z(h)(s_0)$ the crossing, and $\varphi(T)=|G(T)-D|^2-R_0^2$. Then $\varphi(s_0)=\varphi'(s_0)=0$ always, because the
offset curve is the envelope of the circles of radius $R_0$ centred on the base. Expanding,
$$
\varphi(s_0+\varepsilon)=C\varepsilon^2+O(\varepsilon^3),\qquad
C=h''(s_0)\Big(h''(s_0)(1+s_0^2)+\frac{R_0}{\sqrt{1+s_0^2}}\Big).
$$
The script checks this against $\varphi''(s_0)/2$ to $10^{-20}$ relative. The bracket equals $(1+s_0^2)$ times the
guarded $h''$, so it is nonzero by the guard. So when $h''(s_0)\ne0$ the circle touches the arc from one side only.
- The intersection is an **isolated point of multiplicity two**, not a transversal crossing.
- It is still legal: `inter_x` and `inter_y` in `Pptc/Defs.lean` require only $S\cap T=\{(x,y)\}$ after `restrict`.
  NP §3 claims isolation, not transversality, so this is consistent with the note. It should be stated there.
- If $h''(s_0)=0$, the order of contact is higher. NP's "first nonzero Taylor term" argument then still gives
  isolation.

**F2. The readout is optional** [proof-review]. The crossing abscissa $D_x=h'(s_0)$ has $s$-power-basis coordinates
$B_w^{-1}y\ne0$ (NP §2). So $D_x\notin F'=F(\lambda)$, and $D_x$ generates $F'(s)$ over $F'$, since $K$ is primitive and
$[F':F]\le2<n$. As $P$ is a field, $s$ and $x$ are rational functions of $D_x$ over $F'$, given by the same linear
algebra. The tangential guard step can therefore be dropped. It is kept in NP only as an explicit drawing of $s$.

## 4. Scope

- Checked: ES §2 formulas; the NP placement; NP §3 drawing semantics, namely the Bézier identity, the offset identity,
  guard regularity, crossing isolation and transversality, the readout, and recovery. Degree 5, totally real inputs,
  planted elliptic points.
- Not checked: ES §1 (existence on a given field); ES §§3–7 (helpers); NP §4; inputs with nonreal embeddings (the NP
  §5 controls already cover them for the placement); that the restriction windows can be chosen with rational
  endpoints (only real windows are used here; NP §3 gives the rational choice).
- Wall status unchanged. No new number is placed in $P$.
