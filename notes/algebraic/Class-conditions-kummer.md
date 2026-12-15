# Square- and cube-class conditions: Kummer–Veronese varieties and 2-descent

2026-12-15. Front `FRONTS/trinomial-and-PRC.md` (all-degree ideation session planned at the end of
`Nonic-five-eckardt.md`). Research, not an audit. Backend: hand computation for the [proof]
items; numpy double precision for the real counts (`scripts/HU_osculating.py`,
output `scripts/HU_osculating_out.txt`); PARI for the Galois groups.

**Question.** Two open conditions have the same shape, "a prescribed element is trivial in
$K^\times/F^\times K^{\times k}$":

- the genus-5 Humbert exception over $M$ (Lead F, `LeadDF-triage.md` §1): find $s\in M$ with
  $u(s-\theta)\in M^\times K^{\times2}$, $K=M(\theta)$ a totally real quintic;
- the cube class of $A_9$, $r=5$ (`Nonic-five-twisted-cubic.md` §3.3): find a generator $g\in K$ with
  $g f_g'(g)\in F^\times K^{\times3}$ (plus two traces), $K$ a nonic over $F=P$.

Can $M$ or $P$ satisfy these through some structure of their own?

**Verdict.** No new route. Both conditions ask for an $F$-point on a Kummer cover of a
projective space branched along hyperplanes that osculate a rational normal curve (§1). For the
square class this sharpens Lead F in three ways:

1. The condition is exactly two-cover descent on the genus-2 curve $w^2=\pm f(x)$ (§2).
2. Every admissible class is already hit by a degree-2 divisor, because the ambient degree-4 del Pezzo
   surface has dense $L$-points. So the obstruction is precisely "the coset $c+2J(M)$ misses the theta
   divisor".
3. Over $M$, one point on the curve gives many [numerical + proof-review] (§3).

The cube class is strictly worse: its ambient surface is already of general type (§4). Both are the
`(MS-C)` wall. I recommend closing this ideation item.

## 1. Kummer–Veronese varieties [proof]

Let $K=F(\theta)$ with $[K:F]=n$, $v\in K^\times$ and $0\le m\le n-1$. Put

$$X_{k,m}(K,v)=\{x\in\mathbb P(K):\ x^k\in v\cdot F[\theta]_{\le m}\}\subset\mathbb P^{n-1}.$$

Over $\bar F$, with coordinates $x_i$ given by the embeddings, this is
$x_i^k=v_i\,(a_0+a_1\theta_i+\dots+a_m\theta_i^m)$ for $(a_0:\dots:a_m)\in\mathbb P^m$. So $X_{k,m}$ is
the $(\mu_k)^{n}/\mu_k$ Kummer cover of $\mathbb P^m$ branched along the $n$ hyperplanes
$\sum a_j\theta_i^j=0$, which osculate the dual rational normal curve. It is a complete
intersection of $n-1-m$ forms of degree $k$, the forms dual to $F[\theta]_{\le m}$ under
$(x,y)\mapsto T(xy/f'(\theta))$ by Euler's identity. Riemann–Hurwitz gives

$$K_X=\pi^*\Big(\big(n\tfrac{k-1}{k}-m-1\big)H\Big).$$

| $(k,m,n)$ | what it is | $K_X$ | $F$-points over $L$ or $M$ |
|---|---|---|---|
| $(2,1,5)$ | Humbert curve $C_{K,u}$ (Lead F) | $\tfrac12 H$, genus 5 | **open** (exception of Theorem A) |
| $(2,2,5)$ | $x^2\in u\langle1,\theta,\theta^2\rangle$: a degree-4 del Pezzo surface | $-\tfrac12H$ | dense over $L$ (§2.2) |
| $(2,6,9)$ | $t^2\in F[g]_{\le6}$, the two quadrics of (★) | $-\tfrac52H$ | dense over $L$ (same argument) |
| $(3,2,9)$ | $t^3\in f'(g)\langle1,g,g^2\rangle$, the six cubics of (★) | $+3H$, general type | open, and not even the ambient is easy |
| $(3,1,9)$ | the linear cube analogue | genus $13\,123$ | open |

Point-finding for intersections of two quadrics over any Euclidean field closed under real cubic
roots (so over $L$, $M$ and $P$): take an $F$-plane $\Pi$ through a transverse real point. Then
$\Pi\cap X$ is four points cut out by two conics, so a quartic over $F$, and its real points are in
$F$. $F$-planes are dense in the Grassmannian, so $X(F)$ is dense in $X(\mathbb R)$.

## 2. The square class is two-cover descent on a genus-2 curve [proof]

### 2.1 The identification

Let $f$ be the monic quintic of $\theta$ and $H_d: dw^2=f(x)$.

- Over $\bar F$, the curve $D_u: z_i^2=u_i(x-\theta_i)$ ($i=1..5$) is a $(\mathbb Z/2)^5$-cover of
  $\mathbb P^1$ branched at the $\theta_i$ and at $\infty$. Its genus is 17.
- $D_u\to H_{N(u)}$, $w=\prod z_i$, is the two-covering attached to the class
  $[u]\in H^1(F,J[2])=\ker(N:K^\times/K^{\times2}\to F^\times/F^{\times2})$. It is étale of degree 16.
- The Humbert curve is $C_{K,u}=D_u/\langle-1\rangle$, where $-1$ is the diagonal element, the lift of
  the hyperelliptic involution. This is the genus-5 quotient of Hast, *Explicit two-cover descent for
  genus 2 curves* (arXiv:2009.10313, Prop. 2.3 and Thm 3.1), there for sextic models.
- An $F$-point of $C_{K,u}$ lifts to $D_u$ or to $D_{-u}$ over $F(\sqrt{\lambda})$, $\lambda\in F$.
  $F$ is Euclidean, so it lifts over $F$ to one of the two. Hence

$$C_{K,u}(F)\neq\varnothing\iff \exists P\in H_\pm(F):\ x(P)-\theta\equiv u^{\pm1}\ \text{in }K^\times/F^\times K^{\times2}.$$

The Kummer map $J(F)/2J(F)\to H^1(F,J[2])$ is injective. So with $c\in J(F)$ any divisor of
class $[u]$, this says $\Theta\cap(c+2J(F))\neq\varnothing$, where $\Theta=H\subset J$.

### 2.2 Every admissible class is hit by a degree-2 divisor

The Humbert curve is the quadric section $\{\theta^2\text{-coefficient of }x^2/u=0\}$ of the dP4
$X_u=X_{2,2}(K,u)$. Whenever $C_{K,u}(\mathbb R)\ne\varnothing$, $X_u(F)$ is dense by §1. A point of
$X_u$ is $x^2=u\,q(\theta)$ with $q$ quadratic, which is the class of the degree-2 divisor on $H$
over the roots of $q$. If those roots are complex, they lie in $F(i)$, which is quadratically closed,
so the $w$-coordinates exist. So over $L$, $M$ or $P$ the 2-descent map is onto the sign-admissible
classes. The only obstruction is that the divisor must be a single point $P-\infty$, i.e. that the
coset $c+2J(F)$ meets $\Theta$. That is the curve $D_u$ again: an $F$-point on a curve lying on a
surface with dense points, which is `(MS-C)`.

## 3. One point gives many: the osculating projection [proof + numerical]

Let $P_0\in C_{K,u}(F)$, with $C$ canonical of degree 8 in $\mathbb P^4$. The hyperplanes through
the osculating plane at $P_0$ form an $F$-pencil, and the residual map $\varphi_{P_0}:C\to\mathbb P^1$
has degree $8-3=5$. Over $M$, a fibre over $\tau\in M$ with 1 or 3 real points has all its real points
in $M$. Either the quintic is reducible (degrees $\le4$), or the quintic theorem applies
(`real-points.md` §2, `[proof-review]`). Real fibres move continuously. So $C(M)$ is dense in
$\varphi^{-1}(U)$, where $U$ is the open set of $\tau$ whose fibres have 1 or 3 real points.

For $u=1$, $P_0=[1]$ ($s=\infty$) is an $F$-point. Its osculating plane is $\langle1,\theta,\theta^2\rangle$,
the pencil is $T\big(x(\lambda+\mu\theta)/f'(\theta)\big)=0$, and $\varphi(P_0)=0$ (contact 4 for
$\mu=0$). Real fibre counts are in `scripts/HU_osculating_out.txt`. The degree-≤3 Taylor part
is removed exactly by Euler's identity, which avoids cancellation near $P_0$.

| $f$ | group | real-fibre count over $\tau\in\mathbb P^1(\mathbb R)$ |
|---|---|---|
| $x^5-5x^3+x^2+3x-1$ (disc $24217$) | $S_5$, totally real | **1 or 3 for every $\tau\neq0$** |
| $x^5-5x^3+x^2+5x-1$ (disc $24217$) | $S_5$, totally real | 1 or 3, except 5 on $\tau\in(0.21,0.32)\cup(1.12,1.41)$ |

(The isolated even counts at a few grid values are zeros landing at sheet endpoints, the
ramification points of the 16-sheet parametrisation.)

So in the first example $C_{K,1}(M)$ is dense in $C(\mathbb R)$, conditional on the quintic theorem
and with the real counts numerical. In the second, density holds off two small windows, and
projecting from a second $M$-point should cover them. In general:

> **Over $M$, the Humbert exception is an existence problem.** Once $C_{K,u}$ has one $M$-point
> (with a nondegenerate osculating plane and some fibre with fewer than 5 real points), it has many.
> The trivial class $u\in M^\times K^{\times2}$ always has $P_0=[1]$, so a negative instance needs a
> non-trivial class.

This does not move Q1. All the new points have the same class $[u]$, so they never reach a
class that has no point yet.

## 4. The cube class is strictly harder

(★) of `Nonic-five-twisted-cubic.md` is $X_{2,6}(K,1)\cap X_{3,2}(K,f'(g))$ in $\mathbb P^8$. The
quadric part has dense $L$-points (§1). The cubic part is a $(\mathbb Z/3)^8$-cover of $\mathbb P^2$
branched along nine lines tangent to a conic, with $K=\pi^*(3H)$, so it is of general type. Unlike the
Humbert case, it has no Fano ambient whose dense points could be steered onto the remaining
conditions. Every real number is a cube, so the class has no archimedean component and real
counting gives no handle on it. Over $P$ the 2916-sheeted fibre of
`Nonic-five-twisted-cubic.md` stands.

## 5. What this changes

- **Lead F** (demoted): restated as two-cover descent on $w^2=\pm f$. Over $L$, $M$ or $P$, every
  admissible class comes from a degree-2 divisor, and over $M$ one point gives density (§3). The open
  content is the single statement $\Theta\cap(c+2J(M))\neq\varnothing$ for non-trivial $[u]$. Over $P$
  the exception does not arise (octics, `S85.2`).
- **Filter for future reductions** (worth a line in `PLAYBOOK.md`): if a construction ends in
  $x^k\in v\,F[\theta]_{\le m}$, compute $K_X$ from §1. Intersections of two quadrics are free over
  $L$. Genus-5 Humbert curves are free once one point exists. Anything with $K_X\ge0$ and an
  irreducible $(\mathbb Z/k)^{n-1}$ deck module (`LeadDF-triage.md` Obs. 3) is the wall.
- No route to a new number of $M$ or $P$. The ideation item is closed.

## Artifacts

- `scripts/HU_osculating.py`: real-fibre counts of the osculating projection from $P_0=[1]$ on
  $C_{K,1}$; argument $c$ selects $f=x^5-5x^3+x^2+cx-1$.
- `scripts/HU_osculating_out.txt`: output for $c=3,5$.
