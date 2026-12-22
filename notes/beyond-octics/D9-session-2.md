# D9 over $P$, session 2: the Bézier × Bézier engine in node form

2026-12-22, Claude Code. Track: `notes/beyond-octics/` (separate track; `AGENTS.md` §5 does not apply).
Notation: $P$ = all `PConstructible` reals, $P_{\mathrm{Alg}}=P\cap\overline{\mathbb Q}$. Script:
`notes/beyond-octics/scripts/d9_zk_node.py` (output `d9_zk_node.out`).

**Goal (D9).** Every real root of a degree-9 polynomial with coefficients in $P$ lies in $P$.

## 0. Mechanism, test, outcomes

**Mechanism (`AGENTS.md` §2.2).** Session 1 chose D_K (cubic Bézier × $y=x^3$) as the single decisive
engine, with target a $P$-line on the quartic 6-fold $H_4(K)$. There is one degree-9 engine over $P$ of
smaller codimension: two cubic Béziers crossing (ledger "Fact 5", locus $Z_K$, a hypersurface of degree
108 in $\mathbb P^7$). Its real reach was recorded as "$r\le7$?". The mechanism tested here: use
Bézier × Bézier as the decisive engine. By the decisive-step lemma (session 1 §3), it acts through a
Tschirnhaus point $W\in K$.

**Tests that could fail.**
1. Does Bézier × Bézier reach $r=9$? If not, it is useless for the totally real case.
2. Is $Z_K$ cut out by Tschirnhaus conditions of low degree in $W$? If so, it would be a better line
   target than D_K, whose conditions have degrees 1, 4, 5.

| # | Statement | Tag |
|---|---|---|
| 1 | **Node form.** Put one Bézier in the normal form $N:(x,y)=(W^2,W^3-W)$. A monic nonic $g$ is its parameter polynomial against a second cubic Bézier iff (1) $g(1)=g(-1)$, (2) $g_7=g_8^2/3-3$, and (3) the residual cubic of the pencil is singular at some point $q$. For fixed $q$, (1)–(3) are affine-linear in $g_0,\dots,g_7$ given $g_8$. So the engine family is the image of an explicit polynomial map $\mathbb A^6\to\mathbb A^9$, $(g_8,g_6,g_5,g_4,q_x,q_y)\mapsto g$ | [exact] map; [numerical] check that both curves are honest Béziers through the 9 points |
| 2 | Meaning of the conditions: (1) the 9 points sum to zero in the group $\mathbb G_m$ of the nodal cubic $N$; (2) the pencil through them contains a second member with the line at infinity as inflectional tangent, i.e. a Weierstrass cubic; (3) that Weierstrass cubic is singular | [proof] |
| 3 | **Real reach: every $r\in\{1,3,5,7,9\}$**, including $r=9$ (209 of 200 000 random Bézier pairs give 9 separated real crossings). This answers the "?" in the engines front | [numerical] |
| 4 | In Tschirnhaus coordinates: (2) is the Lorentzian quadric $3p_2(W)-p_1(W)^2=18$; (1) is $1+e_2+e_4+e_6+e_8=0$ (degree 8, equivalently $N(W-1)=N(W+1)$); (3) involves $e_3,\dots,e_7$ and $e_9=N(W)$, the last with coefficient 1. So test 2 fails: $Z_K$ has lower codimension than D_K's locus $X_K$, but its equations reach degree 9 in $W$ | [exact] |
| 5 | Over $P$, condition (1) costs nothing: $W=(\nu+\beta)/(\nu-\beta)$ with $\beta\in K$ arbitrary and $\nu=N(\beta)^{1/9}$, a real 9th root | [proof] |
| 6 | **Relaxation.** Without (3) the route would close: take a $P$-line in the quadric (2), then solve the octic (1) on it. (3) is exactly the requirement that the Weierstrass partner be singular, i.e. drawable. This recovers the reduction "Bézier × smooth cubic" of `nonic-levels.md` §5 and Lead C (`notes/algebraic/LeadC-smooth-cubic.md`). The relaxed route is real-feasible in every signature: the octic has a real root at a separable point on 74–100% of random lines in the quadric | [proof-review]; feasibility [numerical] |
| 7 | Break point for $Z_K$: a common root of the octic (1) and the node condition on a $P$-line of the quadric. That is again a $P$-point on a hypersurface of large degree. $Z_K$ is not a better target than (T-D_K). Correction to session 1 §5 item 2: D_K is the best degree-9 engine by the *degrees* of its equations, not by codimension | [proof-review] |

---

## 1. The node form [exact]

**Setup.** Every cubic Bézier is an affine image of the nodal cubic $y^2=x(x\mp1)^2$ or of the cusp
(`FRONTS/engines-and-ppt-primitives.md` §1.2 rule 4). Arbitrary $P$-affine maps are allowed (rule 1), so
put the first curve in the form
$$N:\ (x,y)=(W^2,\ W^3-W),\qquad F_1:=y^2-x(x-1)^2=0,$$
with node at $W=\pm1$. Here $W$ is the parameter of a crossing on $N$. The other crossings are its
$K$-conjugates, so $W\in K$ is a Tschirnhaus element.

A cubic $F(x,y)$ meets $N$ where $g(W):=F(W^2,W^3-W)=0$, a nonic in $W$. The map $F\mapsto g$ is linear
from cubics (10-dimensional) to nonics (10-dimensional) with kernel $F_1$. Its image is
$\{g:g(1)=g(-1)\}$: the node gives $F(N(1))=F(N(-1))$, so every image has $g(1)=g(-1)$, and the
dimensions match. (Proof of the image in the script, part (A): the linear system for $F$ is solvable
after eliminating $g_1$ by (1).)

So for a monic $g$ with (1), the cubics through the 9 crossing points form the pencil $F+\lambda F_1$.
The second curve must be a member that is again a cubic Bézier: a rational cubic with a polynomial
parametrisation. Its cubic part is then a perfect cube (the line at infinity is an inflectional tangent),
and it is singular. Writing $g=s^9+g_8s^8+\dots+g_0$:

- **(2)** The cubic part of $F+\lambda F_1$ is $c_0x^3+(g_7+3)x^2y+g_8xy^2+y^3-\lambda x^3$. It is a cube
  for some $\lambda$ iff $g_7+3=g_8^2/3$, and then it equals $(y+\tfrac{g_8}{3}x)^3$.
- **(3)** In coordinates $u=y+\tfrac{g_8}3x$ the member is $u^3+(\text{quadratic in }x,u)$. Completing the
  square in $x$ gives a Weierstrass cubic $A X^2+\varphi(u)=0$. It is singular iff $\varphi$ has a double
  root, iff there is a point $q=(q_x,q_y)$ with $C_2(q)=\partial_xC_2(q)=\partial_yC_2(q)=0$.

For fixed $q$ and $g_8$, the three equations of (3) are affine-linear in $g_0,\dots,g_7$. The coefficient
$\lambda$ enters only through $\lambda=c_0-g_8^3/27$, and $c_0$ is linear in the $g$'s. Each equation has
one of $g_0,g_2,g_3$ with coefficient 1. Solving:

> **Theorem 1 (node form).** The parameter polynomials of cubic-Bézier pairs, in the normalisation above,
> are exactly the nonics
> $$g=s^9+g_8s^8+\big(\tfrac{g_8^2}3-3\big)s^7+g_6s^6+g_5s^5+g_4s^4+g_3s^3+g_2s^2+g_1s+g_0,$$
> where $g_3,g_2,g_0$ are the polynomials in $(g_8,g_6,g_5,g_4,q_x,q_y)$ printed by `d9_zk_node.py` (A),
> and $g_1=-1-g_3-g_5-g_7$. Here $q$ is the node of the second Bézier.

Part (B) of the script checks this in the other direction, for random exact parameters. The 9 roots
$s_i$ give points $(s_i^2,s_i^3-s_i)$ on $C_2$ (residual $\le10^{-11}$), and $C_2$ is singular at $q$. Lines
through $q$ parametrise $C_2$ by polynomials of degree $\le3$, so it is an honest Bézier, and it passes
through all 9 points (residual $\le3\cdot10^{-13}$).

Equivalently: $g=s^4T(s)+L_q(T)(s)$, with $T$ a monic quintic whose $s^3$-coefficient is $g_8^2/3-3$ and
$L_q$ affine-linear from quintics to cubics. **The engine fixes the bottom of the nonic in terms of its
top.**

**Consistency.** Dimensions: 6 parameters inside the 9-dimensional space of monic nonics, so codimension
3 in $W$-space. Mod affine changes of $W$, which move the node, it is codimension 1. This matches $Z_K$,
a hypersurface in $\mathbb P^7$. Over $\mathbb C$ it agrees with the count of 6 effective parameters for
two Béziers (16 coordinates, minus plane-affine 6, minus two parameter-affine 2+2).

## 2. Meaning of the three conditions [proof]

- **(1) is the group law.** The smooth locus of $N$ is a group $\cong\mathbb G_m$, with multiplicative
  parameter $\tau=(W-1)/(W+1)$ and the flex at infinity ($W=\infty$, $\tau=1$) as identity. Nine points lie
  on a second cubic iff the product of their $\tau$'s is 1. For $g=\operatorname{charpoly}(W)$,
  $g(1)=N(1-W)$ and $g(-1)=-N(1+W)$. So (1) says $N_{K/F}\big((W-1)/(W+1)\big)=1$. In elementary
  symmetric functions of $W$ it reads $1+e_2+e_4+e_6+e_8=0$.
- **(2)** says the pencil contains a Weierstrass cubic in the same affine chart.
- **(3)** says that Weierstrass cubic is singular. Smooth Weierstrass cubics are not drawable
  (`engines-and-ppt-primitives.md` §2, last row). All drawable cubics are rational: Béziers, and affine
  images of $y=x^3$, $y^2=x^3$, $x^2y=1$, $xy^2=1$. Each of the last types costs more conditions on the
  pencil than (2)+(3). For example, $y=x^3$ needs a cusp on the line at infinity with that line as cuspidal
  tangent. So Bézier partners are the cheapest drawable partners.

## 3. Real reach [numerical]

`d9_zk_node.py` (D): 200 000 random pairs $(U(t),V(t))$ of real cubics, crossing $N$, give parameter
polynomials $V^2-U(U-1)^2$ with

| real crossings | 1 | 3 | 5 | 7 | 9 |
|---|---|---|---|---|---|
| count | 106 376 | 74 207 | 15 691 | 3 517 | 209 |

Root separation is at least $0.029$ in the three printed $r=9$ examples. In each, the node-form parameter
$W=y/(x-1)$ of the 9 crossings is real and satisfies (1) and (2) to $10^{-11}$. Part (C) samples the
node-form map directly and finds $r\le7$ in 60 000 draws. So $r=9$ is rare in that chart but present.

**So Bézier × Bézier reaches every signature, including totally real.** It joins D_K, Row G, the PH
offset and Engine S as an engine that can be decisive for $r=9$.

## 4. Tschirnhaus degrees: why $Z_K$ is not an easier target [exact]

With $g=\operatorname{charpoly}(W)$, $g_k=(-1)^{9-k}e_{9-k}(W)$:

| condition | in $W$ | degree in $W$ |
|---|---|---|
| (2) | $3p_2(W)-p_1(W)^2=18$, a Lorentzian quadric (signature $(r+s-1,s+1)$ on $K\otimes\mathbb R$) | 2 |
| (1) | $1+e_2+e_4+e_6+e_8=0$, i.e. $N(W-1)=N(W+1)$ | 8 |
| (3), $C_2(q)=0$ | $e_9=$ (affine in $e_3,e_4,e_5$; polynomial in $e_1$, $q$) | 9 |
| (3), $\partial_xC_2(q)=0$ | $e_7=$ (same shape) | 7 |
| (3), $\partial_yC_2(q)=0$ | $e_6=$ (same shape) | 6 |

$e_9=N(W)$ enters $C_2(q)=0$ with coefficient 1 for every $q$: $F$'s constant term is $g_0$, and nothing
else in that equation involves $g_0$. The node $q$ is not on $N$: if it were, $C_2\cdot N$ would contain
$2q$, and $q$ would be a crossing point, contradicting that $K$ is a field. So this cannot be avoided by
choosing $q$.

Compare D_K: $X_K=\{e_1=0,\ Q_4=0,\ Q_5=0\}$ (session 1 §4.1), with conditions of degree 1, 4, 5. It
fixes the *top* coefficients and leaves the bottom cubic $R$ free. Bézier × Bézier ties the *bottom*
coefficients $e_6,\dots,e_9$ to the top ones. The Tschirnhaus map sends $e_k$ to a form of degree $k$, so
the bottom is where degrees are high. The extra dimension of $Z_K$ (codimension 1 instead of 2) sits in
the expensive coordinates.

**Correction to session 1** (`D9-session-1.md` §5 item 2, "D_K is the best by codimension among degree-9
engines"): $Z_K$ has smaller codimension. D_K is the best by the degrees of its defining equations, and
that is the measure that matters for line and chain methods.

## 5. The norm condition is free over $P$ [proof]

Let $\beta\in K$ with $N(\beta)\ne0$, and let $\nu=N(\beta)^{1/9}\in P$, the real 9th root (`power_law`
with exponent $1/9$, reflected for a negative norm). If $\nu-\beta$ is invertible in $K\otimes\mathbb R$
(an open condition), then
$$W=\frac{\nu+\beta}{\nu-\beta}\quad\text{gives}\quad\frac{W-1}{W+1}=\frac{\beta}{\nu},\qquad N\Big(\frac{W-1}{W+1}\Big)=\frac{N(\beta)}{\nu^9}=1.$$
So the 8-fold $\{(1)\}\subset K$ has a dense set of $P$-points, parametrised by $\beta$ through one real
9th root. The same works for any condition $N(W-a)=c\,N(W-b)$ with $a,b,c\in P$. This does not help with
(2) and (3): the parametrisation is not linear, and (2) pulls back to an equation of degree $\approx18$ in
$\nu$. Condition (1) was already solvable on lines (degree 8), so this is a remark, not a step.

## 6. Attempt and break point [proof-review]

**Relaxed problem (drop (3)).** Take $W_0\in K$ with $3p_2-p_1^2=18$ (a quadratic step on any $P$-line),
and a null direction $v$ of the form $3p_2-p_1^2$ with $B(W_0,v)=0$. The form has a negative direction
in every signature, so null vectors exist, and $W_0^\perp$ is again indefinite. The line $W_0+\kappa v$ then
lies in the quadric (2). On it, (1) is a polynomial of degree $\le8$ in $\kappa$. A simple real root
$\kappa^*$ is in $P$ by the degree-8 theorem. The pencil through the 9 points of $W^*=W_0+\kappa^*v$ on
$N$ contains a Weierstrass cubic $C_2$ over $P$. So **if smooth Weierstrass cubics $X^2=\varphi(u)$ in
arbitrary $P$-affine position were drawable, D9 would follow**, given a sign change of the octic on some
such line. That sign change is there in every signature (`d9_zk_node.py` (E), 400 random lines in the
quadric per signature; lines with a real root at a point with 9 distinct coordinates, away from the node:
$r=1$: 295, $r=3$: 366, $r=5$: 390, $r=7$: 396, $r=9$: 399) [numerical]. This is the Bézier × smooth-cubic reduction of
`nonic-levels.md` §5. Lead C showed that a drawable genus-1 curve (an ellipse offset) does not substitute
as an *embedded* curve.

**With (3).** On a line in the quadric, (3) reads as follows:

- $\partial_yC_2(q)=0$ and $\partial_xC_2(q)=0$ are two conics in $q$, so a quartic step gives $q$.
- $C_2(q)=0$ then gives a function $R(\kappa)$ on a 4-sheeted cover of the $\kappa$-line, of degree
  $\ge9$.

We need a common root of the octic (1) and $R$. That is a resultant hypersurface in the 13-dimensional
family of lines in the quadric. Its $P$-points correspond to $P$-points of $Z_K$, since the lines through a
point of $Z_K$ in the quadric form a $P$-rational quadric cone. So this is a restatement, not a reduction.

**Break point.** A $P$-point on the node-condition hypersurface inside the $P$-dense 7-fold
$\{(1),(2)\}$. It has the same shape as session 1's break point for D_K, a $P$-point on $Q_5=0$ inside the
$P$-dense $H_4$, and it is worse in degree. **$Z_K$ does not replace (T-D_K) as the target.**

## 7. What this adds to the picture

- All the degree-9 engines that reach $r=9$ fall into two kinds, and neither has an easy target:
  - Top-fixing families: D_K, and T1, which only reaches $r\le5$. Their conditions have low degree,
    but the codimension is $\ge2$, and one needs a $P$-line on a variety of general type.
  - Codimension-1 families: $Z_K$, Row G, Row EQ. These tie the bottom coefficients, so their
    equations have degree up to 9.
- The one place where the two kinds would meet is a drawable genus-1 partner. That gives "codimension 2
  with a quadric and an octic", the relaxed problem of §6. The toolkit has no drawable smooth cubic in
  arbitrary affine position. This is now located precisely: it is condition (3).

## 8. Next steps

1. *Done this session:* the relaxed route is real-feasible in every signature (§6). So the missing
   smooth partner is the only obstruction on this route.
2. Search the drawable curves with $\ge1$ free $P$-parameter beyond affine position (offsets of
   Béziers; text-warp quartics; Bézier × egg residuals) for a family whose intersections with $N$ reproduce
   the 9 points of a *smooth* Weierstrass member, together with known $P$-points. This is the partner
   problem of `notes/algebraic/D3.md` §5 seen from the node form.
3. Formalize T1 at exponent 9 once formalization is reopened (unchanged from session 1).
