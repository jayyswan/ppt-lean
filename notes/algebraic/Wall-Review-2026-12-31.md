# Direction review, 31 December 2026: the shift routes need a sporadic point

Claude Code (Opus 5.5) · Front 4 · full $P$ · AGENTS §3.1 periodic review, after
[Quadratic Completion](Wall-Quadratic-Completion.md) and
[No Rational Columns](Wall-Joint-No-Rational-Columns.md). Tags as marked.

## 1. Four routes, one variety

The current assignment and its relatives all look for numbers that make a list of
shifted norms squares. Each lands on rational points of a twist of the
[Joint Variety](Wall-Joint-Variety.md) quotient with **no rational columns**:

| Route | What it fixes | Where its solutions live |
| --- | --- | --- |
| [Relative Offsets](Wall-Relative-Offsets.md) §§1–3, shifts in one helper field | the tower, not the shifts | $X_{n,n-2}/(N_h\rtimes G)$, $G$ = the helper's Galois action, via descent §1 |
| [Scalar Norms](Wall-Scalar-Norms.md) / [Common Shifts](Wall-Common-Shifts.md) | $g=C_m$ in advance | the same, $G\subseteq$ Gal of $C_m$; also §2 below |
| [Quadratic Completion](Wall-Quadratic-Completion.md) | shifts from the generator | the same (its §6.2) |
| [Global Factors (9)](Wall-Global-Factors.md#L852), cyclic helper $u$ | $q\ge n+1$ conjugates of $u$ | $X_{n,q}/(N_h\rtimes C_q)$ with $Y_i=t_i^{-2}$, $z_j=u_j$ |

[No Rational Columns §2](Wall-Joint-No-Rational-Columns.md) [exact mod p]: for $m=n-2$ and
$6\le n\le20$ this quotient is of general type for every helper group. So in that
range no family of solutions covers it, and solutions must be sporadic. For the last
row ($q\ge n+1$ columns) this applies only if general type persists when columns are
added. That is plausible but not proved here [heuristic].

## 2. The assignment's target is one variety per field [proof-review; consequence conditional]

INDEX asks for $a\in K\setminus\mathbb Q$ with $C_m(a)\in\delta K^{\times2}$ for some rational $\delta$
(Common Shifts lets $\delta$ vary, which escapes the finite-twist argument of Scalar Norms §3).
Let $H_m:\ y^2=C_m(x)$, of genus $m/2-1$. Then
$$
\{a\in K:\ C_m(a)\in\mathbb Q^\times K^{\times2}\}=\bigcup_\delta x\big(H_\delta(K)\big)
=x\Big(\big(R_{K/\mathbb Q}H_m/\iota_{\rm diag}\big)(\mathbb Q)\Big),
$$
because the twists by $\delta\in\mathbb Q^\times/\mathbb Q^{\times2}$ are exactly the forms of
$R_{K/\mathbb Q}H_m$ trivialised by the diagonal hyperelliptic involution. For $m\ge6$, $H_m^n$
is of general type and $\iota_{\rm diag}$ fixes only the isolated points $({\rm Weierstrass})^n$,
with age $n/2\ge1$ for $n\ge2$. So the quotient has canonical singularities and is **of general
type** (Reid–Tai). The rational arguments $a\in\mathbb Q$ form the rational curve
${\rm diag}(H_m)/\iota$.

So under Bombieri–Lang only finitely many nonrational $a$ per field lie off the special
subvarieties [conditional]. Varying $\delta$ does not escape this; it only removes the
*unconditional* Faltings bound. The case $m=4$ (genus one, $n=5$) is a Kummer variety and
behaves differently, but degree five is already in $P$ [Lean].

## 3. Decision

- **What was decided.** Every construction of the offset shifts that varies in a family is
  excluded for $6\le n\le20$ [exact mod p], and conjecturally for all $n$. What remains is
  **one sporadic point per input field**. This is consistent with Review 2026-12-30 §4, whose
  own test ("enforce $w^2-1=ut^2$ by an identity") is a family construction and falls under §1.
- **What became easier.** Nothing about the point itself. The map is simpler: the four routes
  are one node, so they should not be pursued separately.
- **What still blocks the wall.** An arithmetic source of points on these twisted varieties for
  infinitely many degrees. No mechanism in the repo supplies one. Mordell–Weil classes on
  $c\,y^2=F_a(x)$ (Quadratic Completion §6.1) need a splitting field with a cyclic or 2-group
  Galois group. That is a thin condition, and no structure forces it: for $S_n$ inputs no
  rational automorphism can permute the branch points cyclically.

**Recommendation for INDEX.**
1. Pause family constructions of shifts (Scalar Norms, Common Shifts, Quadratic Completion,
   identity versions of (9)) as wall routes. Their outputs are one node.
2. The uniform family statement left on this node is (R0-C2), general type at $r_0=0$ for
   all $n$. A proof would also settle (RU-C2). It is a no-go for families only.
3. Constructive work on this line needs a sporadic-point mechanism that uses the arithmetic
   of $K$ (Mordell–Weil growth, CM or Heegner-type points). Treat a proposal as on-topic only
   if it names such a source.
4. For near-term constructive progress, Review 2026-12-30 §4's separate track (degree eleven
   and twelve) remains the best-defined target.
