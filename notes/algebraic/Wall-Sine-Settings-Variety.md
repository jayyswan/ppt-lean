# The settings variety of one sine crossing

2027-01-01 UTC · Claude (Opus 5.5) · Front 5 · Full $P$ ·
[proof-review] except where a check is named

**Outcome.** Reading a prescribed root with one final Engine S
crossing is the same as finding a point on a twist of one fixed
4-dimensional variety $W_N(p,q)$, whatever the degree $N$ is. Its
canonical class, computed exactly below, is **big** for every
frequency $p\ge4$ and $N\ge5$. So $W_N$ is of general type **provided**
the normalized $W_5$ has canonical singularities (hypothesis (Can5),
§5). The hypothesis holds along the binomial-square curve, the
singular stratum that carries Codex's radical construction. One
excess stratum at small $p$ is still open. Under (Can5) no covering
rational or elliptic family of settings exists. The single-crossing
sine route therefore lands on the same node as the main assignment:
sporadic points and special subvarieties ((SC) in
[Count Before Searching §8](Wall-Count-Before-Searching.md)).
The wall is unchanged.

## 1. Question and relevance gate

[Sine review](ledger/IDEAS/2027-01-01-sine-settings-variety.md):
the sine obstructions of commit d0ff38f are local. They are void over
$L$ (S98.1) and their inputs lie outside the squarefree-discriminant
target. The open question is global.

*Uniform statement.* For all $N\ge5$ and $p\ge4$, the variety of
five-term equations with $N$ marked roots is of general type.
*Outcomes.* If it is not, then a 4-dimensional non-general-type family
would carry every $S_N$ twist, and we would look for rational or
elliptic families of settings: a constructive lead. If it is, the
route has no covering family and work must go to special
subvarieties (Step 2). *Test that can fail.* The canonical class
could fail to be big because of the conductor at $z=0,\infty$ (§3);
a Riemann–Hurwitz mismatch would refute the formula.

## 2. Setup

Write the Engine S equation ([Front 5](ledger/FRONTS/engines-and-ppt-primitives.md)
item 7, [Defs](../../Pptc/Defs.lean#L270)) in $z=e^{i\theta}$ and
multiply by $z^p$:
$$
F_S(z)=a z^{2p}+c z^{p+q}+e z^{p}+d z^{p-q}+b,\qquad
S=[a:b:c:d:e]\in\mathbb P^4,\quad p>q>0,\ \gcd(p,q)=1 .
$$
(If $\gcd(p,q)=g>1$ then $F_S$ is a polynomial in $z^g$: a radical
followed by smaller frequencies.) Engine S uses the real form
$b=\bar a$, $d=\bar c$, $e\in\mathbb R$. That does not change the
complex geometry below. Put $k=p-q$.

**Definition.** $W_N=W_N(p,q)\subset\mathbb P^4\times(\mathbb P^1)^N$
is the iterated divisor $W_0=\mathbb P^4$,
$W_k=\{G_k=0\}\subset W_{k-1}\times\mathbb P^1$, where
$G_k=F_S/\prod_{j<k}\ell_{z_j}$ is the divided difference
$F_S[z_1,\dots,z_k]$ and $\ell_{z_j}$ is the linear form vanishing at
$z_j$. The quotient exists on $W_{k-1}$ by induction. A point is $S$
with $N$ ordered roots counted with multiplicity. $W_N\to\mathbb P^4$
is finite of degree $(2p)_N=2p(2p-1)\cdots(2p-N+1)$. Each step is a
Cartier divisor, so $W_N$ is a local complete intersection.

**Lemma 2.1 (what a point gives).** Let $K\subset P$ be a real field
and $f$ an irreducible degree-$N$ input with roots forming the
Galois set $X_f$. Let $Y^f$ be the twist of $W_N^\circ$ (distinct
roots) by the $S_N$-torsor of $f$. Then $Y^f(K)\ne\emptyset$ iff some
five-term $S$ over $K$ has $N$ roots forming a Galois set isomorphic
to $X_f$ over $K$. Then $K(\alpha)=K(z)$ for the matching root $z$, so
$\alpha$ is a rational function over $K$ of the Engine S readout
$t=\tan(\theta/2)$, provided $z$ lies on the unit circle.
*Proof.* This is the definition of a twist by a torsor.

Lemma 2.1 covers a **primitive readout**, where the crossing root
generates $K(\alpha)$. A readout through a larger field
$K(z)\supsetneq K(\alpha)$ is treated in §4.2. Over $\mathbb C$,
$Y^f\cong W_N^\circ$, so Kodaira dimension is computed on $W_N$.

## 3. The canonical class

**Proposition 3.1 (dualizing sheaf).** With $H$ the hyperplane class
of $\mathbb P^4$ and $E_i$ the point class of the $i$th factor,
$$
\omega_{W_N}=(N-5)H+(2p-N-1)\textstyle\sum_{i=1}^N E_i .
$$
*Proof.* $G_k$ is a section of $H-\sum_{j<k}E_j+(2p-k+1)E_k$: $F_S$ has
class $H$ and degree $2p$ in the root variable, and each $\ell_{z_j}$
has class $E_j$ and degree 1. By adjunction
$\omega_{W_k}=\omega_{W_{k-1}}-2E_k+[W_k]$. Sum from $\omega_{W_0}=-5H$.
$\square$

*Two independent models agree.* (i) $W_{2p}$ is the complete
intersection in $(\mathbb P^1)^{2p}$ of the $2p-4$ multilinear
equations $e_j(z)=0$, $j\notin\{0,p-q,p,p+q,2p\}$. It has
$\omega=(2p-6)\sum E$, and $W_N=W_{2p}/S_{2p-N}$ with ramification
along the diagonals. This gives the same class. (ii) $W_5$ is
birational to the hypersurface $s_\lambda(z_1,\dots,z_5)=0$,
$\lambda=(2p-4,p+q-3,p-2,p-q-1,0)$, of multidegree $(2p-4)^5$ in
$(\mathbb P^1)^5$. Adjunction gives $(2p-6)\sum E$ again.

**Non-normality at $0$ and $\infty$.** On $b=0$ the root $0$ has
multiplicity $k$. Nearby roots are $\zeta^j t$ with $t^k=-b/d$, so
the listed roots in a cluster $I$ at $0$, $|I|=c\ge2$, lie on
$(k-1)_{c-1}$ smooth sheets through $\{z_i=0,\ i\in I\}$. These meet
in codimension one when $k\ge3$. The local scheme is the cone over a
complete intersection of degrees $k-1,\dots,k-c+1$, which is
reduced. Let $\nu:\tilde W_N\to W_N$ be the normalization and
$D^0_I,D^\infty_I$ the reduced divisors $\{t=0\}$. Elsewhere in
codimension one $W_N$ is smooth: over the reduced discriminant
$\Delta^*$, a double root in $\mathbb C^*$ listed once or twice is
smooth by the transversality criterion of §5.

**Theorem 3.2.**
$$
K_{\tilde W_N}=(N-5)H+(2p-N-1)\sum_iE_i
-\sum_{|I|=c\ge2}\tfrac{(c-1)(2k-c-2)}2\,(D^0_I+D^\infty_I).
$$
*Proof.* This is $\nu^*\omega_{W_N}$ minus the conductor. For a
homogeneous complete-intersection curve cone of degrees $d_2,\dots,d_c$
in $\mathbb C^c$, the residue generator of $\omega$ pulled back to a
branch $r=tu$ is $t^{\,c-\sum d_j-1}dt$. So the conductor has order
$\sum(d_j-1)-c+1$ on each branch, which is $(c-1)(2k-c-2)/2$ for
$d_j=k-j+1$. Check: a node has $c=2,k=3$ and order 1. $\square$

**Check [exact]** ([WALL_sine_settings_rh.py](scripts/WALL_sine_settings_rh.py)).
On the preimage of a general line, Riemann–Hurwitz uses the branching
along $\Delta^*$ (simple), $b=0$ and $a=0$ (a $k$-cycle):
$$
2g-2=-2(2p)_N+(p+q)\big[(2p)_N-(2p-2)_N\big]
+\tfrac{2(k-1)}k\big[(2p)_N-(2p-k)_N\big].
$$
It equals $(K_{\tilde W_N}+3H)\cdot H^3$ from Theorem 3.2, with
$H^4=(2p)_N$, $E_i H^3=(2p-1)_{N-1}$ and
$D^0_I H^3=(k-1)_{c-1}(2p-k)_{N-c}$. This holds for every coprime
$p\le12$ and every $N\le2p$, with 0 mismatches. The discriminant
restricted to random lines has squarefree part of degree
$\deg\Delta^*=4p-2-2(k-1)=2p+2q$ for six $(p,q)$. This tests the
conductor coefficient. It does not test classes orthogonal to $H^3$.

## 4. Bigness

**Theorem 4.1.** For $p\ge4$, $K_{\tilde W_5}$ is big.
*Proof.* The coordinate $z_i$ vanishes to order one on each sheet
through a cluster at $0$. Hence
$\sum_iE_i\equiv\sum_{I\ne\emptyset}|I|D^0_I\equiv\sum_I|I|D^\infty_I$.
For small $\epsilon>0$,
$$
K-\epsilon\textstyle\sum E\equiv\sum_I\Big[\tfrac{2p-6-\epsilon}2\,c-\tfrac{(c-1)(2k-c-2)}2\Big](D^0_I+D^\infty_I).
$$
With $k\le p-1$, the bracket at $\epsilon=0$ is at least
$\frac{(c-1)(c-2)+2p-6}2>0$. So $K=\epsilon\sum E+{}$effective. $\sum E$
is big because five general roots determine $S$: the rows
$(z^{2p},z^{p+q},z^p,z^{p-q},1)$ have rank 4. $\square$

**Corollary 4.2.** For $N\le4$, $W_N$ is rational, since it is a
$\mathbb P^{4-N}$-bundle over an open set of $(\mathbb P^1)^N$. For
$N\ge5$ and $p\ge4$, $\kappa(W_N)\ge\kappa(W_5)$, because forgetting
all but five roots is finite and dominant. So **if (Can5) holds,
every $W_N$ with $N\ge5$, $p\ge4$ is of general type**, for every
$q$ and on each component.

### 4.2. Readouts through a larger field

If $\alpha\in K(z)$ with $[K(z):K(\alpha)]=b>1$, the $M=Nb$
conjugates of $z$ form $N$ blocks of size $b$ over the roots of $f$.
The relevant variety is $V_{N,b}=\tilde W_M/(S_b)^N$. Here $H-\sum E$
is nef (evaluate the cofactor at a moving point). The transposition
divisors are $\Delta_{ij}\equiv E_i+E_j-\sum_{I\supseteq\{i,j\}}(D^0_I+D^\infty_I)$.
So the pullback of $K_{V_{N,b}}$ is
$(2p-5-b)\sum E+(M-5)(H-\sum E)$ minus the conductor and plus the
within-block corrections. The argument of Theorem 4.1 shows it is
big for every $N\ge8$ blocks, $b\le2p/N$, $p\le100$
([exact], `--blocks`). It fails for some large $b$ when $N\le5$. The
wall needs $N\ge11$. General type of $V_{N,b}$ would also need
control of its quotient singularities. **Not claimed.**

## 5. Singularities and hypothesis (Can5)

**Transversality criterion.** At $(S,z)$ group the listed roots by
location $x\in\mathbb C^*$: $c_x$ copies, root multiplicity $m_x$, and
$c'_x=\min(c_x,m_x-1)$. $W_N$ is smooth there if
$S\mapsto\bigoplus_xJ^{c'_x-1}_x(F_S)$ is onto. This follows from the
local model {monic cluster polynomial, $c$ ordered roots} $\cong$
{roots} × {cofactor}, whose image of the differential is spanned by
the jets of order at least $c'_x$. Consequences: simple roots impose
nothing. A double root listed once or twice, and a root of
multiplicity at most $5$ with all copies listed at one point, are
smooth, since the Wronskian of distinct monomials is nonzero on
$\mathbb C^*$. So singular points lie over $S$ with at least four
extra multiplicities at listed points and dependent jets, or at
clusters at $0,\infty$ with $d=0$ or $c=0$.

**Binomial-square curve (canonical).** $S_r=(z^p-r)^2$ has $p$ double
roots $x_i$. With five distinct listed $x_i$ the rows $v(x_i)$ span
only $3$ dimensions, so $W_5$ is singular along the curve of such
points. Eliminate three coordinates and write
$u_i=px_i^{p-1}\delta r_i$, $w_i=u_i-\ell/4$, where $\ell$ is the
curve direction. The two residual equations become
$\sum_i\lambda_{ji}w_i^2=0$, $j=1,2$. Here $(\lambda_{ji})$ spans the
relations among the points $(1,y_i,y_i^{-1})$, $y_i=x_i^q$, on a
conic. These $y_i$ are distinct because $\gcd(p,q)=1$. By Gale
duality the five points $[\lambda_{1i}:\lambda_{2i}]\in\mathbb P^1$
are distinct and nonzero, because no three points of a smooth conic
are collinear. So the transversal type is the cone over a **smooth
del Pezzo quartic**. Blowing up the curve gives discrepancy
$4-2\cdot2=0$: canonical. With four distinct listed double roots
(one index repeated) it is a transversal ordinary double point:
canonical. [numerical] check:
[WALL_sine_settings_binomial.py](scripts/WALL_sine_settings_binomial.py)
finds Jacobian rank 3, one common kernel line, and five distinct
pencil roots for $(p,q)=(6,1),(7,2),(9,4),(11,3)$.

The same computation on $W_N$ with $N\ge6$ distinct listed double
roots gives discrepancy $5-N<0$. This is why Corollary 4.2 goes
through $W_5$.

For $p,q$ odd the conic family $z^{p-q}(c'z^q+d')^2$ has the same
structure at its $q$ double roots. Mixed with the clusters at
$0,\infty$ it is a quasi-homogeneous complete intersection with
weights $1$ on $(w,\ell)$ and $2/k$ on the cluster parameters. The
sum of the weights, $4+4/k$, exceeds the sum of the degrees, $4$.
So it is rational, hence canonical, **if** the singularity is isolated
(not checked).

**Open excess strata.** A Singular computation for $(p,q)=(3,2)$
(`WALL_sine_settings_gen.py 3 2 5`, chart $a=1$) gives a
1-dimensional singular locus with 16 components. Besides clusters at
$0$, it includes the scaling orbit of $S=(z-A)^2(z-B)^4$ with
$(A/B)^2+3(A/B)+1=0$, listed $2+3$ times. Such excess strata of
sparse polynomials with few distinct roots are not classified.

**(Can5).** *The normalization $\tilde W_5(p,q)$ has canonical
singularities for $p\ge4$.* Proven along the binomial-square curve.
Open at the excess strata and at the $d=0$ or $c=0$ clusters.
[Can5] is the one hypothesis between Theorem 4.1 and general type.
The natural tool is the weights-versus-degrees criterion for
quasi-homogeneous complete intersections.

## 6. What this changes

- **Under (Can5):** $W_N$ is not uniruled and not covered by elliptic
  curves for $N\ge5$, $p\ge4$. So no rational or elliptic family of
  settings feeds one final primitive sine crossing for every input of
  a given degree, for any fixed $(p,q)$. This matches the offset route
  ([Sign Rank](Wall-Sign-Rank.md): no covering rational or elliptic
  families).
- The **special subvarieties** of $W_N$ are where constructions can
  live. The binomial-square curve is one: its roots are $p$th roots of
  $r$, the radical inputs of [Radical Sine](Wall-Radical-Sine.md).
  Step 2 is to classify the special subvarieties, starting with the
  excess strata of §5, and test whether any carries a primitive
  $S_N$ twist with squarefree discriminant.
- **Not covered.** Multi-round chains. Transcendental settings, which
  need the specialization of Toolkit Escape first. Readouts through a
  larger field beyond the bigness statement of §4.2. $p\le3$, which
  only allows $N\le6$. Points over $L$ (Bombieri–Lang is a conjecture,
  and it concerns number fields).
- **Wall status: unchanged.**

## 7. Scripts

- [WALL_sine_settings_rh.py](scripts/WALL_sine_settings_rh.py):
  Riemann–Hurwitz against Theorem 3.2, discriminant degree,
  `--blocks` for §4.2 [exact].
- [WALL_sine_settings_binomial.py](scripts/WALL_sine_settings_binomial.py):
  tangent cone on the binomial-square curve [numerical].
- [WALL_sine_settings_gen.py](scripts/WALL_sine_settings_gen.py):
  Singular input for the singular locus of $W_N(p,q)$. $(3,2)$ finished
  in about 5 minutes. $(4,1)$ and $(4,3)$ were stopped unfinished after
  15 and about 20 minutes.
