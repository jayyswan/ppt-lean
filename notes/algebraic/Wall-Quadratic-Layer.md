# The quadratic layer: shifts from $\mathbb Q(\sqrt q)$, $q$ varying, at one generator (R-c)

2026-12-22 · Claude Code · Arena B of [Wall-Review-2026-12-22](Wall-Review-2026-12-22.md) §6, item R-c (one session, then
decide). Full $P$. New statements are **[proof-review]**. Check script: `scripts/WALL_quadratic_layer.py` **[exact]**
(SymPy, under 10 s). No missing root is acquired; the wall status is unchanged.

**Summary.**
- **Lemma Q1 (one model for both two-form constructions).** A rational quadratic $\rho=x^2+px+r$ with $\Delta=p^2-4r\ne0$ has both
  root shifts honest at $s$ (over $K(\sqrt\Delta)$) iff $s=\sigma/(2w)$ for a $K$-point $(w,\sigma)$ of the genus-one quartic
  $$E_{p,\Delta}:\quad \sigma^2=\Delta w^4+2pw^2+1 .$$
  For square $\Delta$ this is the curve of Elliptic Shifts Thm 1 (two rational shifts). For non-square $\Delta$ it is Odd Towers
  Prop. E (a conjugate pair). So the quadratic layer is the same mechanism as ES Thm 1, with the splitting of $\rho$ relaxed.
- **Overlap check (the review asked for it first).** At a fixed generator the layer is finite: these are quadratic points on
  $C_{D(y)}$, covered by Audit-Reciprocal-Lift-4 Prop. B. Rational and genus-$\le1$ families of generators carrying $m$ pairs are
  excluded at ES generators by Joint Families Thms U and E, transported along a finite map (§2). At plain generators
  ($r_0\le2$) families stay open, as IDEAS lead (RU) already records.
- **Decision (pre-registered outcomes).**
  - (i) A uniform bound on the number of quadratic pairs per generator is not obtainable with known tools. Uniform Mordell–Lang
    bounds depend on the Mordell–Weil rank of $J(C_{D(y)})(\mathbb Q)$, which is not known to be bounded as $y$ moves.
  - (ii) No mechanism gives many pairs at one generator. Mordell–Weil on $E_{p,\Delta}$ gives one pair per curve, and $m$ pairs
    at one $s$ need a $K$-point of a curve of genus $1+2^{2m-1}(2m-2)$ for each fixed choice of pairs (Lemma F).
  - Per the review's rule, R-c **stops**. The quadratic layer is recorded as finite at each generator, family-free where
    certified, and otherwise a sporadic-point (B-ar)-type demand. Arena E is next.

## 0. Relevance gate

- *Uniform statement.* For every totally real $K$ of degree $n\ge9$ with group $\supseteq A_n$: can shifts chosen after the
  generator, from quadratic fields $\mathbb Q(\sqrt q)$ with $q$ free, make $\ge n-3$ forms honest at one generator? A yes for
  all $K$ would put every $K$ in $P$ (Nearby Poles Thm 1, [proof-audited]) and settle the wall through `(MS-Sym/Q)`.
- *Outcomes, pre-registered in Wall-Review-2026-12-22 R-c.* (i) A bounded number of forms per generator, proved: stop and record
  the scope. (ii) A mechanism with an unbounded number: continue with rank growth for $E_t$ over $K$.
- *Computation.* Symbolic checks of Lemma Q1 and a planted example. No search, no field census.

## 1. Lemma Q1 [proof-review; identity exact]

**Setting.** $K=\mathbb Q(s)$ has degree $n\ge5$ and no quadratic subfield (for example, group $\supseteq A_n$), and $Y=s^2$
generates $K$. Let $\rho=x^2+px+r\in\mathbb Q[x]$ with $\Delta=p^2-4r\ne0$. Let $t,\bar t$ be its roots.

**Lemma Q1.** The following are equivalent.
1. $Y+t\in K(t)^{\times2}$.
2. $Y+x\equiv(w_0+w_1x)^2\pmod{\rho}$ for some $w_0,w_1\in K$.
3. There is $w\in K^\times$ with $(2ws)^2=\Delta w^4+2pw^2+1$, i.e. a $K$-point $(w,\sigma)=(w,2ws)$ of $E_{p,\Delta}$.

In that case $Y+\bar t$ is a square too: in $K(\bar t)$, or in $K$ when $\Delta$ is a square. The witness is $w_0+w_1x$
with $w_1=w$ and $w_0=(1+pw^2)/(2w)$.

*Proof.*
- (1)⇔(2), $\Delta$ non-square. $K[x]/\rho\cong K(\sqrt\Delta)$ is a field, because $K$ has no quadratic subfield, and $1,t$ is
  a $K$-basis. Write the square root of $Y+t$ as $w_0+w_1t$. Then $Y+x-(w_0+w_1x)^2\in K[x]$ vanishes at $t$, hence at
  $\bar t$, so it is divisible by $\rho$. The converse is evaluation at $t$.
- (1)⇔(2), $\Delta=\delta^2$. $K[x]/\rho\cong K\times K$. Statement (2) is then "$Y+t$ and $Y+\bar t$ are both squares in $K$",
  by interpolation of the two square roots (with signs chosen; $\delta\ne0$).
- (2)⇔(3). Reduce modulo $\rho$: the $x$-coefficient gives $2w_0w_1=1+pw_1^2$, so $w_1\ne0$. The constant term gives
  $Y=w_0^2-rw_1^2$. Eliminate $w_0$ to get $4w_1^2Y=1+2pw_1^2+\Delta w_1^4$.
- [Script](scripts/WALL_quadratic_layer.py) [1] checks the identity. [2] checks a planted non-split example
  ($\rho=x^2-7x+5$, $w=1+\sqrt2$). [3] checks a split example ($\Delta=1$, shifts $2,3$). $\square$

**Remarks.**
- *Positivity.* Both shifts are positive iff $p<0$, $r>0$ and $\Delta>0$. Then both forms $T^2+t,T^2+\bar t$ are positive
  definite, and $\mathbb Q(\sqrt\Delta)\subseteq L\subseteq P$.
- *Projective witnesses add nothing new.* By Entry-Steps Thm A and Cor. A2 [proof-audited], with shift field $B=\mathbb Q(\sqrt\Delta)$,
  every honest witness over a non-entangled auxiliary field is projective over $B(s)$. Projective quadratic witnesses are exactly the
  degree-2 points of $C_{D(y)}$ (Audit-RL-4 Prop. A with $k=2$), and with positive scalars they become honest over a
  multiquadratic extension inside $L$.
- *Distinct pairs at one $s$ use distinct $w$.* Equal $w$ would force $w^2\in\mathbb Q$, hence $w\in\mathbb Q$ and
  $Y\in\mathbb Q$ ([4] in the script).
- *Unification.* ES Thm 1's two rational shifts are the split fibre of the same family, and Odd Towers Prop. E is the non-split
  fibre. So the parity argument of ES §1 (four twists) is the natural tool for rank growth of $E_{p,\Delta}(K)$ in the non-split
  case. That would only reproduce two forms (see §3), so it is not pursued.

## 2. Overlap with existing results

**Fixed generator (covered).** For a fixed $y=s^2$, the pairs $\rho$ satisfying Lemma Q1 inject into the quadratic points of
the projective-witness curve $C_{D(y)}$ (genus $1+(n-4)2^{n-3}$). Audit-Reciprocal-Lift-4 Prop. B (Frey + Lazarsfeld,
$n\ge7$) makes these finite. Harris–Silverman gives the same, since $C_{D(y)}$ has gonality $\ge2^{n-3}>4$ and is neither
hyperelliptic nor bielliptic. Note the order of quantifiers: this is finite for each $y$, and nothing says the number is bounded
as $y$ varies.

**Families (covered at ES generators, open otherwise).** A family of generators carrying $m$ pairs is a family of points on
the twisted form of $X_{n,r_0+2m}/(N_h\rtimes S_2^m)$, where each $S_2$ swaps the two columns of a pair. Forgetting the
pairing gives a finite surjective map to $X_{n,r_0+2m}/(N_h\rtimes S_{2m})$, between varieties of the same dimension. A
covering family of curves of geometric genus $\le1$ maps to such a family downstairs (the images of the curves are not
points, and have genus no larger). So:
- at an ES generator ($r_0=3$: columns $0,A,B$), Joint Families Thm U (no rational family for $2m\le g$) and Thm E (no
  genus-$\le1$ family for $2m\le\min(g-1,2^{n-2}-n)$) transfer to the quadratic layer;
- at plain or Moving-Line generators ($r_0\le2$) the family question is the open IDEAS lead (RU). This note does not
  re-attack it; the review bars further method no-gos at (HJ).

## 3. The decision

**(i) Bounded?** Not provable with known tools. The relevant counts are rational points of the surface $W_2(C_{D(y)})$ in the
Jacobian.
- The uniform Mordell–Lang theorems give bounds of the shape $c(g)^{1+\rho}$, with $\rho=\mathrm{rk}\,J(C_{D(y)})(\mathbb Q)$
  (Dimitrov–Gao–Habegger and Kühne for curves; Gao–Ge–Kühne for subvarieties of abelian varieties; cited, not re-checked).
- No bound on $\rho$ as $y$ ranges over $K$ is known. So a proof of (i) would need a new idea, and the outcome "bounded number
  proved" is not available.
- (Nor is unboundedness known.)

**(ii) A mechanism for many pairs?** None.
- The only known source of points is Mordell–Weil on $E_{p,\Delta}(K)$ for **fixed** $(p,\Delta)$. It supplies many generators for
  one pair.
- $m$ pairs at one generator need a $K$-point on the fibre product of $E_{p_1,\Delta_1},\dots,E_{p_m,\Delta_m}$ over the
  $s$-line. That is $\Gamma_T$ with $|T|=2m$, a smooth curve of genus $1+2^{2m-1}(2m-2)$ (Lemma F [proof-audited]). It is
  finite for each fixed choice once $m\ge2$.
- Moving the pairs with $s$ is the joint-variation demand already recorded (Audit-RL-4 §4, Joint Witness). The quadratic layer
  adds no new freedom to it.

**Outcome.** Neither pre-registered outcome occurs. With no mechanism for (ii), the review's instruction ("one session, then
decide"; no further method no-gos at (HJ)) means the line **stops here**. Recorded scope: the quadratic layer is finite at
each generator; family-free at ES generators within Joint Families' ranges; open as sporadic points, a (B-ar)-type demand.
It is not declared dead: a construction of many pairs at one generator would reopen it, and Lemma Q1 is the equation to hit.

**What this does not cover.** Multiquadratic shift fields with one orbit of size $2^r\ge n-3$. Theorem P(b) would accept that
orbit, but it is a point of degree $2^r\ge n-3$ on $C_{D(y)}$. Prop. B is stated for degree $\le n-3$, but the same Frey
argument (gonality $\ge2^{n-3}$) gives finiteness at a fixed generator for every degree $<2^{n-4}$, which includes the needed
$2^r$ for $n\ge9$. So the multiquadratic case has the same shape: finite at each generator, open as joint variation. It is the
multiquadratic case of (A4)/Arena B. Helper fields of other
types (Elliptic Shifts §§3–5, Odd Towers C′) are treated in their own notes.
