# Offset Gonality for moving configurations: false for two forms, and the three-form statement that remains

2026-12-23 · Claude Code · Front 4 (offset line), Arena B, PLAN-wall "NEXT SESSION (set 2026-12-23)" · [proof-review]

Status:
- Theorem N, Proposition D, Lemma C and the repair of Helper Gonality Theorem A (§3) are [proof-review].
- The examples behind Theorem N and the repair are checked [exact] (`scripts/WALL_moving_gonality.py` → `.out`, SymPy 1.14,
  about 65 s). Infinite order of the two generating points is certified by specialisation (`scripts/WALL_moving_gonality.gp`
  → `WALL_moving_gonality_gp.out`, PARI/GP).
- §4 is an attempt. Its break point is stated in §4.3.

No missing root is acquired. The real closedness of $P_{\rm Alg}$, $M_8$ and $M$ stays open.

**Short answer.**
1. The statement scheduled for this session, "Offset Gonality Theorem 1 holds for curves in the relative form variety
   $\mathcal X_b$ over a moving configuration", is **false** for $b\le4$ (Theorem N). Over the projective line there are, for
   every $n$, $n$ distinct moving slots, a non-isotrivial configuration, and two positive definite forms honest at every slot,
   one of them moving. The same holds over a base $\mathbb Q(\lambda)$ with a helper of degree two in the Elliptic Shifts
   shape $Y=s^2$, $Y+t$ a square. So the uniform bound asked for in Helper Gonality §6 fails at helper degree two for every
   $n$.
2. The pre-registered failure occurred, but **not at collisions**. The low-gonality curves are global: Mordell–Weil
   sections of an elliptic fibration (§2.3).
3. Labelled repair: Helper Gonality Theorem A has a gap in Step 3 when $A+tB$ is a constant times a square. It is false as
   stated for $k_t=2$ (explicit counterexample with $b=4$, any $n\ge24$). It holds for $k_t\ge4$, and for $k_t\in\{2,3\}$
   off the gap case. Every use of it in the ledger has $k_t\ge4$ or $a$ odd, so nothing downstream changes (§3).
4. The dividing line is the genus of the curve of forms (Proposition D). With $J\le2$ forms this curve has genus $\le1$, and
   its sections can be infinite in number. With $J\ge3$ it has genus $\ge5$, and Manin–Grauert gives finiteness for each family
   of forms. The statement that would settle the family node is **(MOG$_3$; $F$)** (§4.2): three honest forms on a curve of
   gonality $<F(n)$ are constant up to Möbius. Theorem N shows the threshold three is sharp. The attempt (§4.2)
   reduces (MOG$_3$) to a count of sections that is uniform in the number of degenerate fibres. That uniformity is the break
   point.

---

## 0. Relevance gate and pre-registered failure

**Uniform statement $U$** (PLAN-wall, NEXT SESSION 2026-12-23; [Helper Gonality](Wall-Helper-Gonality.md) §6;
[Rank Growth](Wall-Rank-Growth.md) BP1; [Solvable Points](Wall-Solvable-Points.md) (GC$^{\rm hw}$)): extend
[Offset Gonality](Wall-Offset-Gonality.md) (OG) Theorem 1 from fixed slots to a moving configuration, i.e. to curves in the
relative variety $\mathcal X_b\to M_{0,n}$. In the helper form: (T2) forces $\operatorname{gon}\Gamma_t\ge F(n)$ for **every**
moving generator $Y$, with $F(n)>(n-2)\gamma$. The three notes above say that a proof would decide every family over a base
of bounded gonality, and with it the family node of Arena B.

**Outcomes.**
- A proof settles the family node for curve families of bounded gonality: high-weight helpers, coupled slots (BP1) and
  genus-$\le4$ curves (GC$^{\rm hw}$) all at once.
- A counterexample shows the lemma cannot be the tool. Its scope then says what statement could still settle the node.

**Pre-registered failure** (PLAN-wall): low-gonality curves created at collisions, which Lemma Col forces.

**Computation.** Only to verify the counterexamples to a stated uniform claim (AGENTS §5.2, first bullet). Time box one hour;
about fifteen minutes used.

## 1. Setting

Work over an algebraically closed field $k$ of characteristic $0$ unless a base field is named.

**Moving configuration.** Let $\Gamma$ be a smooth projective curve and $\alpha=(\alpha_1,\dots,\alpha_n)$ distinct points of
$\mathbb P^1(k(\Gamma))$. For $1\le b<n$ the variety $X_b(\alpha)\subset\mathbb P^{n-1}$ of OG §1 is defined over $k(\Gamma)$.
Its total space over (an open set of) $\Gamma$ is $\mathcal X_b(\alpha)\to\Gamma$. The configuration is *Möbius-constant* if
$\alpha=\mu(\alpha^0)$ with $\alpha^0$ constant and $\mu\in{\rm PGL}_2$ over a finite extension of $k(\Gamma)$; otherwise it is
*non-isotrivial* (its image in $M_{0,n}$ is a curve).

**Horizontal datum.** A curve $C\to\Gamma$ of degree $e$ and a point $[w]\in X_b(\alpha)(k(C))$ whose form $R$ is squarefree,
i.e. a curve in $\mathcal X_b(\alpha)$ meeting $U_b$ and dominating $\Gamma$. For $e=1$ it is a section. With $J$ forms
$Q_1,\dots,Q_J$ (binary quadratics over $k(C)$, pairwise coprime, squarefree) **projectively honest** at the slots, meaning
$c_jQ_j(\alpha_i)\in k(C)^{\times2}$ with $c_j$ independent of $i$, one gets the curve of forms
$$\Gamma_Q:\ c_jw_j^2=Q_j(X)\quad(j\le J),$$
a $(\mathbb Z/2)^J$-cover of $\mathbb P^1_X$ branched at the $2J$ roots, of genus $1+2^{J-1}(J-2)$. Each slot is the
$X$-coordinate of a $k(C)$-point of $\Gamma_Q$, i.e. a section of the family $\Gamma_Q\to C$.

**Three readings.** All three break points of §0 are horizontal data:
- (R1) Helper Gonality: base $\Gamma$, slots $Y_i\in k(\Gamma)$, $C=\Gamma_t$ the helper curve ($e=k_t$), form $X+t$ in the slots $Y_i$
  ($b=1$). In the Elliptic Shifts shape $Y=s^2$ the forms in the slots $s_i$ are $X^2+t_j$, $j\le k_t$.
- (R2) Rank Growth BP1, by Lemma C below.
- (R3) Solvable Points (GC$^{\rm hw}$): $C=\Gamma=Z$ of genus $\le4$, $e=1$, slots and forms over $k(Z)$.

**Lemma C (freezing coupled slots) [proof-review].** In shape (S1) of Rank Growth §1, let the slots be
$s_i=\Phi_i(P_i,\tau(P))$ with $\tau:W\dashrightarrow T$ a map to a curve. Fix $\kappa$, let $\mathbb K$ be an algebraic closure
of $k(\prod_{i\ne\kappa}A_i)$ and $\Phi=A_{\kappa,\mathbb K}$. If $\tau|_\Phi$ is constant, the slots $s_i$, $i\ne\kappa$, are constant
on $\Phi$ and Rank Growth Step 1 applies. Otherwise the $n-1$ slots $s_i$, $i\ne\kappa$, lie in $\mathbb K(T)$ pulled back along
$\tau|_\Phi:\Phi\to T_{\mathbb K}$, and the forms and witnesses of the family give a horizontal datum on $\Phi$ over $T$.

*Proof.* For $i\ne\kappa$, $P_i$ is a constant point of $A_{i,\mathbb K}$, so $s_i|_\Phi=\Phi_i(P_i,\cdot)\circ\tau|_\Phi$. $\square$

So BP1 is (R1) with base $T$ (rational when $\tau$ is a scalar function) and $C=\Phi$ (of gonality $\le2$ when $A_\kappa$ is a
curve of genus $\le1$).

## 2. Theorem N: the extension is false for at most two forms [proof-review, exact]

**Theorem N.** For every $n\ge4$:
- **(N1) one constant form.** For any curve $C$ and any $u_1,\dots,u_n\in k(C)^\times$ with distinct
  $s_i=(u_i-u_i^{-1})/2$, the form $X^2+1$ is honest at every $s_i$: $s_i^2+1=\big((u_i+u_i^{-1})/2\big)^2$. For general $u_i$ the
  configuration is non-isotrivial. So for $C=\mathbb P^1$ the relative $\mathcal X_2$ has horizontal rational curves meeting
  $U_2$ over non-isotrivial configurations.
- **(N2) two forms, one moving, rational base.** Over $\mathbb Q(\mu)$ put
  $$\lambda(\mu)=\frac{(\mu^2+4\mu+1)(3\mu^2+4\mu-1)}{4\mu^2}.$$
  There are infinitely many $s\in\mathbb Q(\mu)$ with $s^2+1$ and $s^2+\lambda$ both squares in $\mathbb Q(\mu)$. Any $n$ of them
  that include the first four form a non-isotrivial configuration (their cross-ratio is nonconstant), and $X^2+1$, $X^2+\lambda$ are pairwise coprime, positive
  definite for real $\mu>0.22$, and the pair is not projectively constant (the cross-ratio of $\pm i,\pm i\sqrt\lambda$ is a
  nonconstant function of $\lambda$). The product $(X^2+1)(X^2+\lambda)$ gives a horizontal rational curve in $\mathcal X_4$ meeting
  $U_4$.
- **(N3) helper of degree two, Elliptic Shifts shape.** Over the base $\mathbb Q(\lambda)$ put $\mu=\sqrt\lambda$ and
  $$a=-\frac{4\lambda^2-\lambda-4}{4},\qquad t=a+\mu .$$
  There are infinitely many $s\in\mathbb Q(\lambda)$ with $s^2+t\in\mathbb Q(\mu)^{\times2}$ (hence also $s^2+\bar t$, by
  $\mu\mapsto-\mu$). The slots $Y_i=s_i^2$ are distinct squares; any $n$ of them that include the first four form a non-isotrivial
  configuration,
  $t$ has degree $k_t=2$ over $\mathbb Q(\lambda)$, and (T1) holds honestly. The helper curve is $\mathbb P^1_\mu$, so
  $\operatorname{gon}\Gamma_t=1$.

Consequences.
- OG Theorem 1 has no relative version for $b=2$ (N1) or $b=4$ (N2), not even for configurations that move in $M_{0,n}$ and
  forms that move with them.
- The uniform bound of Helper Gonality §6 ((T2) forces $\operatorname{gon}\Gamma_t\ge F(n)$ for every $Y$, $F(n)>(n-2)\gamma$) is false at
  $k_t=2$ for every $n$ (N3).
- Rank Growth Theorem RS(a) ("every form of the family is constant") does not extend from row-separated to coupled
  families as a geometric statement: in (N2) one honest form moves along a rational base.
- No conflict with the ledger. Joint Families Lemma 1 has $\kappa(X_{n,3})=1$ with Iitaka fibration the cross-ratio; (N2), read as
  $Y=s^2$ with shifts $0,1,\lambda$, is an individual rational curve horizontal to that fibration, not a covering family, so
  Theorems U and E are untouched. Rank Growth Cor. MW bounds coset families by two forms, and (N2) has two.

### 2.1 Proof of (N2)

Write $s=(u-u^{-1})/2$, so $s^2+1=((u+u^{-1})/2)^2$. Then $s^2+\lambda$ is a square iff
$$y^2=u^4+a_2u^2+1,\qquad a_2=4\lambda-2,\qquad y=2u\,w_2 ,$$
has a point. This quartic has the rational points at infinity, so it is an elliptic curve over $\mathbb Q(\mu)$. Put
$T=y-u^2$, $x=-2T$, $Y=2u(2T-a_2)$. Then
$$Y^2=(x+a_2)(x-2)(x+2)=:E_{a_2},$$
with inverse $u=-Y/(2(x+a_2))$, $y=-x/2+u^2$. The choice of $\lambda$ makes $u_1=\mu$, $w_2=\mu+2$ a point, which is
$$P=\Big(-2\mu(\mu+4),\ -\frac{2(\mu^2+4\mu-1)(\mu^2+4\mu+1)}{\mu}\Big)\in E_{a_2}(\mathbb Q(\mu)).$$
The script computes $kP$ for $k\le5$ by the chord-tangent law, maps back, and checks $s^2+1=w_1^2$ and $s^2+\lambda=w_2^2$
identically. With $\pm s$ this gives ten distinct slots; the numerator degrees are $2k^2$.

*Infinite order.* If $P$ were torsion of order $N$, then at every $\mu_0$ with smooth fibre where $P$ is defined, $P(\mu_0)$
would have order dividing $N$. At $\mu_0=2,3,4$ PARI gives order $0$ (infinite) and positive canonical height. So $P$ has
infinite order, $\{kP\}$ is infinite, and the map $(x,Y)\mapsto s$ is finite-to-one, so there are infinitely many slots.
$\square$

### 2.2 Proof of (N3)

For $e,o\in\mathbb Q(\lambda)$, $(e+o\mu)^2=e^2+\lambda o^2+2eo\,\mu$. So $s^2+a+\mu=(e+o\mu)^2$ iff $o=1/(2e)$ and
$$s^2=e^2+\frac{\lambda}{4e^2}-a,\qquad\text{i.e.}\qquad (se)^2=e^4-ae^2+c,\quad c=\lambda/4 .$$
This quartic again has rational points at infinity. With $y=se$, $x=-2(y-e^2)$, $Y=2e(a-x)$ it becomes
$$Y^2=(x-a)(x^2-4c),$$
with inverse $e=Y/(2(a-x))$, $y=-x/2+e^2$, $s=y/e$. The value of $a$ is chosen so that $(e,s)=(1,\lambda)$ is a point:
$$P=\Big(-2(\lambda-1),\ -\tfrac12(4\lambda^2-9\lambda+4)\Big).$$
The script computes $kP$, $k\le5$, and checks $s^2+a+\mu=(e+\mu/(2e))^2$ in $\mathbb Q(\mu)$. PARI gives infinite order at
$\lambda_0=2,3$ (order $4$ at $\lambda_0=4$, which a specialisation may do), so $P$ has infinite order as in §2.1. $\square$

### 2.3 Where the low-gonality curves come from

In both examples the slots are sections of a **non-isotrivial elliptic fibration**: the curve of forms $\Gamma_Q$ for two
forms has genus one. Over a rational base such a fibration can have a section of infinite order, and then it has infinitely
many. Collisions of slots do occur along these families (at the places where two of the $s$-coordinates of $kP$ agree), but they
play no role: the curves are not localised at any degeneration. The pre-registered failure therefore occurred in a stronger
form than predicted. (N1) is the degenerate case $J=1$, where $\Gamma_Q$ is a conic and every slot motion is allowed; this is
the Moving Line first square.

The examples are **geometric**. In (N2) the slots $kP$ are not Galois conjugate, so (N2) is not a family of generators of a
fixed field $K$; whether such families descend to a prescribed $K$ is the arithmetic (B-ar) question and is not touched here.
Elliptic Shifts already supplies two forms for every $K$.

## 3. Labelled repair: Helper Gonality Theorem A at helper degree two and three [proof-review, exact]

**The gap.** Step 3 of [Helper Gonality](Wall-Helper-Gonality.md) §2 writes the zero set $S$ of the squarefree part $R_1$ of
$R=(A+tB)B_1$ as $Z(A+tB)\sqcup Z(B_1)$. The correct statement is
$$S=Z_{\rm odd}(A+tB)\ \sqcup\ Z(B_1),$$
the roots of odd multiplicity of $A+tB$ together with the roots of $B_1$ (these are disjoint because $A,B$ are coprime and
$B_1\mid B$ is squarefree). If $A+tB$ is a constant times a square, $Z_{\rm odd}(A+tB)=\varnothing$, $R_1$ is a constant multiple of
$B_1$, the map $\Gamma_t\to X_{b_1}$ is constant, and Step 3 gives no contradiction.

**Counterexample** (check [1]). Take $\psi=(X^2+\tfrac{\lambda}{4}Z^2)/(XZ)$, so $a=2$, $B=B_1=XZ$, weight $b=4$. Take slots
$\alpha_i=e_i^2$ with distinct $e_i\in\mathbb Q^\times$, so $Y_i=e_i^2+\lambda/(4e_i^2)$, and $t=\mu=\sqrt\lambda$. Then
$$Y_i+t=\Big(e_i+\frac{\mu}{2e_i}\Big)^2,\qquad A+tB=\Big(X+\frac{\mu}{2}Z\Big)^2 ,$$
so (T1) holds honestly, $k_t=2$, $\Gamma=\Gamma_t=\mathbb P^1$, and the configuration is non-isotrivial. For $n\ge24$,
$m=\lfloor n/8\rfloor-2\ge1$ and Theorem A would require $4=B(1)\le k_t\gamma=2$. So Theorem A is false as stated. Here $t$ is a
critical value of $-\psi$ (at $X=-\mu/2$), the case Remark 3.2 mentions but Step 3 does not exclude.

**Repaired Theorem A.** The conclusion of Theorem A holds for every helper orbit of degree $k_t\ge4$, and for $k_t\in\{2,3\}$
whenever $A+tB$ is not a constant multiple of a square in $\overline{\mathbb Q}(\Gamma_t)[X,Z]$. In particular it holds for all
$k_t\ge2$ when $a$ is odd.

*Proof.* Step 3 with $S$ corrected: if $[R_1]$ is constant and $\sigma t=t'\ne t$, then
$Z_{\rm odd}(A+tB)=S\setminus Z(B_1)=Z_{\rm odd}(A+t'B)$. If this set is nonempty, a common root $x$ gives $(t-t')B(x)=0$, hence
$A(x)=B(x)=0$, contradicting coprimality. So the gap case is exactly $Z_{\rm odd}(A+tB)=\varnothing$, i.e. $A+tB=\kappa L^2$. Then $a$
is even and every point of the fibre $\psi^{-1}(-t)$ has even ramification index, which uses at least $a/2$ of the total
ramification $2a-2$ of $\psi$. So at most $\lfloor(2a-2)/(a/2)\rfloor\le3$ values of $t$ are in the gap case. They form a
Galois-stable set over $\overline{\mathbb Q}(\Gamma)$, so $k_t\le3$. $\square$

**Downstream.**
- The Elliptic Shifts application has $k_t=k=n-5\ge4$ for $n\ge9$: unaffected.
- Corollary A3 (fixed generators) and the Möbius case have $a=1$: unaffected.
- The weight-$\le2$ entries of Corollary A1 have $a=1$, or $a=2$ with $B_1=1$. In the second case $\psi$ has a critical point at
  the double pole, so at most one finite critical value, which lies in $\overline{\mathbb Q}(\Gamma)$; no orbit with $k_t\ge2$ is in
  the gap case. Unaffected.
- The entries of Corollary A1 with weight $b\ge4$ (e.g. $b\le4$ at $n=100$) and Corollary A2 hold for $k_t\ge4$, and for
  $k_t\in\{2,3\}$ off the gap case. This is the only change.

Rank Growth and Solvable Points cite OG, not Theorem A. CLAIMS row "Helper Gonality A" gets the scope note.

## 4. What remains: the three-form statement

### 4.1 Proposition D (the dividing line is the genus of the curve of forms) [proof-review]

Let $C$ be a smooth projective curve, $s_1,\dots,s_n\in k(C)$ distinct, and $Q_1,\dots,Q_J$ pairwise coprime squarefree binary
quadratics over $k(C)$, honest at every $s_i$.
- **(D1) $J\le2$.** No bound on $n$ in terms of $\operatorname{gon}C$: Theorem N gives every $n$ over $C=\mathbb P^1$, with one constant
  form ($J=1$) or with one form moving ($J=2$).
- **(D2) $J\ge3$, forms not constant up to Möbius.** For the given forms only finitely many $s\in k(C)$ are honest for all of
  them.
- **(D3) $J\ge1$, forms constant up to one Möbius $\mu$, configuration not Möbius-constant.** Then
  $\operatorname{gon}C\ge2^{J-1}/[k(C,\mu):k(C)]$, and $[k(C,\mu):k(C)]\le4$ when $J\ge2$.

*Proof.* (D2) The forms are constant up to Möbius iff the $2J$ roots are, iff the family $\Gamma_Q\to C$ is isotrivial: an
isotrivial family has a constant fibre $\Gamma_0$ with finite automorphism group, so its subgroup $(\mathbb Z/2)^J$ and its
quotient map to $\mathbb P^1$ are constant up to ${\rm PGL}_2$. For $J\ge3$ the genus is $1+2^{J-1}(J-2)\ge5$. By the function-field
Mordell conjecture (Manin 1963, Grauert 1965) a non-isotrivial curve of genus $\ge2$ over $k(C)$ has finitely many rational
points. Each honest slot is the $X$-coordinate of one.

(D3) Over $C'$ with $k(C')=k(C,\mu)$ the slots $\mu^{-1}(s_i)$ are honest for the constant forms $Q_j^0=(cX+d)^2Q_j\circ\mu$, so each
gives a morphism $C'\to\Gamma_0:=\Gamma_{Q^0}$, nonconstant for some $i$. Gonality does not rise along nonconstant maps (OG §4),
so it suffices that $\operatorname{gon}\Gamma_0\ge2^{J-1}$. The sign flip $\sigma_j$ fixes the $2^J$ points over the two roots of $Q^0_j$.
For a map $p:\Gamma_0\to\mathbb P^1$ of degree $l$ with $p\circ\sigma_j\ne p$, the coincidence divisor of $(p,p\circ\sigma_j)$ has degree $2l$
and contains these fixed points, so $l\ge2^{J-1}$. If $p\circ\sigma_j=p$ for all $j$, then $p$ factors through
$\Gamma_0/(\mathbb Z/2)^J=\mathbb P^1$ and $l\ge2^J$. (This is the argument of OG §6.2.) For the degree: when $J\ge2$, $\mu$ is
determined up to the finite stabiliser of the roots by sending three roots of $Q_1Q_2$ to constants; those roots lie in an
extension of degree $\le4$. $\square$

For projective witnesses (D2) holds after the base change $\sqrt{c_j}$ (degree $\le2^J$). (D3) does not transfer directly,
because one projectively honest slot imposes nothing; this is the honest/projective caveat already recorded for Lemma F in
Infinite Bases.

### 4.2 The statement that would settle the family node

**(MOG$_3$; $F$).** For every smooth projective curve $C$, every $n$ distinct $s_i\in k(C)$ and every three pairwise coprime
squarefree quadratics honest at all $s_i$: if $\operatorname{gon}C<F(n)$, the three forms are constant up to one Möbius map.

*Why it suffices.* Two uses, with different demands on $F$.
- *Families with many forms* ((R2), (R3), and any curve family of bounded gonality $\gamma$). Suppose $C$ carries $J\ge3$ honest
  forms at a generator that is not Möbius-constant, and $\gamma<F(n)$. Apply (MOG$_3$) to $\{1,2,3\}$ and to $\{1,2,j\}$. The two
  Möbius maps both send the four roots of $Q_1Q_2$ to constant sets, so they differ by a constant map. Hence all $J$ forms are
  constant up to one $\mu$, and (D3) gives $\gamma\ge2^{J-3}$. At the demand of Nearby Poles, $J=n-3$, this is $\gamma\ge2^{n-6}$.
  Here any $F$ with $F(n)\to\infty$ suffices: coupled slots through a scalar $\tau$ (Lemma C, $\gamma\le2$) and (GC$^{\rm hw}$)
  ($\gamma\le3$) are then excluded for $n$ large.
- *Helper orbits* ((R1), Elliptic Shifts shape). On $C=\Gamma_t$ the forms $X^2+A$, $X^2+B$ (the two Elliptic Shifts forms, $A,B$
  constant) and $X^2+t$ are honest at the slots $s_i$. If they are constant up to $\mu$, then $\mu$ sends the four constant points
  $\pm i\sqrt A,\pm i\sqrt B$ to constant points, so $\mu$ is constant, so $t$ is constant, against $k_t\ge2$. Hence (MOG$_3$; $F$)
  with $F(n)>k_t\operatorname{gon}\Gamma$ excludes (T2) for **every** moving generator, whatever its interpolation weight. At the open
  step $k_t=n-5$ this needs $F(n)>(n-5)\operatorname{gon}\Gamma$, the quantitative form of the Helper Gonality §6 hope.
  This uses the version with both constant forms ($r_0=3$). With one constant form $X^2+1$, use the forms $X^2+1$, $X^2+t$,
  $X^2+t'$ for a conjugate $t'\ne t$ on the curve of $k(\Gamma)(t,t')$, of degree $\le k_t(k_t-1)$ over $\Gamma$. Constancy up to
  Möbius makes the cross-ratio of $\pm i,\pm i\sqrt t$, which is $\big((1-\sqrt t)/(1+\sqrt t)\big)^2$, constant, so $t$ is constant.
  This needs $F(n)>k_t(k_t-1)\operatorname{gon}\Gamma$. With no constant form the argument only gives that $t/t'$ is constant for all
  conjugates, which Kummer helpers ($t^{k_t}\in\overline{\mathbb Q}(\Gamma)$) satisfy; that case is not covered.

Theorem N shows that the statement with two forms in place of three is false for every $F\ge2$ ((N2): $\operatorname{gon}C=1$; (N3):
$\operatorname{gon}\Gamma_t=1$ with $k_t=2$). So three is the threshold.

### 4.3 Attempt and break point

1. *Reduction to sections.* After the base change $\sqrt{c_j}$ the forms are honest. If they are not constant up to Möbius,
   $\Gamma_Q\to C'$ is a non-isotrivial family of genus-5 curves, and each slot is a section with its own $X$-coordinate.
2. *Finiteness per family.* (D2).
3. *A count.* Pass to a semistable model over a further base change $C''$ (of degree bounded in terms of $g=5$ only, e.g. by a
   level-3 structure). Let $s$ be the number of singular fibres and $q''=g(C'')$. Every section satisfies the height inequality
   $\omega_{X/C''}\cdot\sigma\le(2g-2)(2q''-2+s)$ (Szpiro; Esnault–Viehweg), and the number of sections is at most a function
   $N(g,q'',s)$ (Caporaso, Compositio 2002, through a gap principle). Citations to be checked against the sources before use.
   So $n\le N(5,q'',s)$.
4. *Break.* Nothing bounds $s$ in terms of $\operatorname{gon}C$. The singular fibres sit over the places where roots of
   $Q_1Q_2Q_3$ collide. The forms may move arbitrarily, and their collisions are not tied to the gonality of the base. Here is
   where collisions re-enter: collisions of the **roots of the forms**, not of the slots.

**Break point (MOG$_3^{s}$).** Is the number of distinct $X$-coordinates of sections of a non-isotrivial family of genus-5
curves $c_jw_j^2=Q_j(X)$ ($j\le3$) over a base of gonality $\le\gamma$ bounded independently of the number of singular fibres?

This is (MOG$_3$) restated in the language of sections, so it is recorded as the **target**, not as a result (§0.1 of
PLAN-wall). What the session decides is Theorem N, the repair, and Proposition D. The mechanism of Theorem N, Mordell–Weil
sections of a genus-one fibration, is not available for (MOG$_3^{s}$), because the curve of three forms has genus five.

*Where a counterexample would come from.* In the Elliptic Shifts shape (forms $X^2+t_j$) the curve of three forms has the
involution $X\mapsto-X$. Its quotient is the genus-one curve $E':\ w_j^2=Z+t_j$ ($Z=X^2$), and $\Gamma_Q\to E'$ is the double cover
$\sqrt Z$. So the slots are the points of $E'(k(C))$ whose $Z$-coordinate is a square. Over a rational base $E'$ can have
infinitely many points, as in (N2). A family in which infinitely many of them, or unboundedly many as the family varies,
have square $Z$-coordinate would refute (MOG$_3$) for $\gamma=1$ and show that the family node depends on the arithmetic of $K$.
A family in which this count is bounded uniformly would be evidence for (MOG$_3^{s}$).

## 5. What this changes on the wall map

- **Retired in its scheduled form:** "Offset Gonality for moving configurations" as a gonality bound for curves in the relative
  $\mathcal X_b$ (false for $b\le4$, Theorem N), and the helper bound of Helper Gonality §6 at $k_t=2$ (false, (N3)).
- **Family node of Arena B:** now reads (MOG$_3$; $F$) (§4.2), for honest forms, with threshold three proved sharp. With
  $F\to\infty$ it settles every curve family of bounded gonality ((R2), (R3)); with $F(n)>(n-5)\operatorname{gon}\Gamma$ also every
  helper family of the open Elliptic Shifts step, whatever its weight ((R1)). A geometric counterexample would show that no gonality statement
  settles the node and that it is arithmetic, i.e. (B-ar) for the fixed field $K$.
- **Repair:** Helper Gonality Theorem A holds for $k_t\ge4$ and off the gap case; no downstream change.
- **Unchanged:** no missing root acquired; Rank Growth RS and Cor. MW, Solvable Points 3.7, Joint Families U and E stand.

**Next (not done here).**
- (a) A time-boxed counterexample search for (MOG$_3$) in the Elliptic Shifts shape of §4.3 (AGENTS §5.2, counterexample search for a
  stated uniform claim): rational $E'$ with a point of infinite order, and the condition that $Z(kP)$ is a square. State outcomes
  first: a family with many square $Z(kP)$ refutes (MOG$_3$) at $\gamma=1$; none is evidence only.
- (b) A proof attempt of (MOG$_3^{s}$) that uses the special shape of the family (Jacobian isogenous to a product of elliptic
  curves and the Jacobian of $y^2=Q_1Q_2Q_3$) rather than general uniformity.
- Alternative target, as in PLAN-wall: (BP) of RU Families.

## 6. Checks

`scripts/WALL_moving_gonality.py` → `scripts/WALL_moving_gonality.out` [exact], all PASS:
- [1] the Theorem A counterexample: $n=30$, the identities $Y_i+\mu=(e_i+\mu/2e_i)^2$ and $A+\mu B=(X+\mu/2)^2$, non-isotrivial
  configuration, the threshold $B(1)=4>2$;
- [2] (N2): ten distinct slots $\pm s(kP)$, $k\le5$, both squares as identities in $\mathbb Q(\mu)$, nonconstant $\lambda$ and
  cross-ratio, numerator degrees $2k^2$;
- [3] (N3): five distinct square slots, $s^2+a\pm\mu$ squares in $\mathbb Q(\mu)$, non-isotrivial configuration.

`scripts/WALL_moving_gonality.gp` → `scripts/WALL_moving_gonality_gp.out`: the generating points have infinite order at
$\mu_0=2,3,4$ (N2) and $\lambda_0=2,3$ (N3), positive canonical height, smooth fibres.

Not checked by computation: Lemma C, Proposition D, the repaired Step 3, and the cited theorems in §4.3. These are
[proof-review].

## References

- Repo: [Offset Gonality](Wall-Offset-Gonality.md) Thm 1, §4, §6.2; [Helper Gonality](Wall-Helper-Gonality.md) Thm A, Remark 3.2,
  §6; [Rank Growth](Wall-Rank-Growth.md) Thm RS, Cor. MW, §6 (BP1); [Solvable Points](Wall-Solvable-Points.md) Thm 3.7, §4;
  [Governing Field](Wall-Governing-Field.md) Lemma Col; [Joint Families](Wall-Joint-Families.md) Lemma 1, Thms U, E;
  [Infinite Bases](Wall-Infinite-Bases.md) (Lemma F caveat); [Nearby Poles](Wall-Nearby-Poles.md) Thm 1;
  [Moving Line](Wall-Offset-Moving-Line.md) §3.
- Yu. I. Manin, *Rational points of algebraic curves over function fields*, Izv. Akad. Nauk SSSR 27 (1963); H. Grauert,
  *Mordells Vermutung über rationale Punkte auf algebraischen Kurven und Funktionenkörper*, Publ. Math. IHÉS 25 (1965).
- L. Caporaso, *On certain uniformity properties of curves over function fields*, Compositio Math. 130 (2002) (to check).
- L. Szpiro, *Propriétés numériques du faisceau dualisant relatif*, Astérisque 86 (1981); H. Esnault, E. Viehweg, *Effective bounds
  for semipositive sheaves and for the height of points on curves over complex function fields*, Compositio Math. 76 (1990)
  (to check).
