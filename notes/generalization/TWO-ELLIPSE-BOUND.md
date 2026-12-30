# What the length correction costs for two ellipse directions

2026-12-28 UTC · Codex · full $P$ · [proof-review]

## 0. Mechanism and falsifiable tests

Try the $1:3$ mark left open in [Ellipse roundtrip §2](ELLIPSE-ROUNDTRIP.md).
The possible gain was a fibre of degree twenty for the elliptic
sum. The actual mark must also get the second-kind error exactly
right. Fix the elliptic sum and parametrize its fibre by a single
elliptic point. On the curve with coordinates $\sin^2 u$ and
$\sin u\cos u\sqrt{1-m\sin^2u}$ the differential for length has
only one double pole. If the fixed-sum error descends to this
curve it should have degree at most $a^2+b^2$ for primitive
weights $a,b$. Test descent, the pole at infinity, nonconstancy
and the division field needed for the level. A failure would
leave $1:3$ live. Success would exclude arbitrary towers of
such steps from introducing a new $A_n$ section for $n\ge11$.

For the totally real case try a stronger statement for **all**
weights. The real conjugates should have the same normalized
second-kind error. The full Jacobi curve remembers which
signs of the two square roots can occur together. If counting
critical points of the two shifted normalized lengths bounds
the number of conjugates by ten, exclude the entire two-term
mark as a direct way to get a totally real alternating target.
Otherwise locate the sign patterns and degree range that survive.
Test the derivative and sign-count arguments symbolically and
check the exact degree on a $1:3$ fibre. A counterexample to a
proposed real bound would rule it out. One hour of computation
for these checks, no survey of input fields.

## 1. Results [proof-review]

Use (1) of [Orientation search](ORIENTATION-SEARCH.md) with
two distinct moving directions after combining terms modulo
$\pi$. Thus the ellipse has one common axis ratio $0<r<1$,
$m=1-r^2$, and
\[
 B(u)=\int_0^u\frac{r^2\,dv}{(1-m\sin^2v)^{3/2}},\qquad
 F(u)=\int_0^u\frac{dv}{\sqrt{1-m\sin^2v}} .
\]
Write $E=B(\pi/2)$, $K=F(\pi/2)$. All data are algebraic over
an available number field $F_0$, in its solvable closure $S$,
including weights, $r$, trigonometric coordinates of rotations
and reference angles, and the coefficients of the reference
arcs, complete period and additive constant. Use the real
embedding for the drawing. The sought slope $t$ is algebraic.
The two arguments $u,v$ are $\arctan t$ plus known rotations.
Any invertible real projective preprocessing over $S$ is allowed.

* **Degree of the correction.** For primitive integer weights
  $a,b$ up to common scaling, $|a|\ne|b|$, the slope costs
  at most one extension of degree $a^2+b^2$ and one square
  root after elliptic division and the available solvable
  data. In particular **$1:3$ costs at most ten followed by
  a quadratic**. The twenty in [Ellipse roundtrip §2](ELLIPSE-ROUNDTRIP.md)
  is the correct degree of the earlier map. Here we impose
  the second condition too.
* **Tower consequence.** Even arbitrary finite towers of these
  $1:3$ steps, including reverse order, either sign, varying
  settings between steps, the smaller two-direction steps of
  Ellipse roundtrip §2, solvable steps and degree-at-most-ten
  steps, introduce no $A_n$ section for $n\ge11$. At each mark
  use only the specified algebraic data over the current field.
  The normal closure argument is in §3.
* **Real conjugate bound.** For **any** weights, if the
  minimal polynomial over $F_0$ has degree $n\ge11$ and
  group containing $A_n$, a successful mark implies that
  polynomial has **at most ten real roots**. In particular
  this rules out direct acquisition of either [Legendre
  critical square at 23 or 24](LEGENDRE-TREES.md) over
  $F_0=\mathbb Q$ by this class, with no height, rotation,
  projectivity or weight cutoff. It also holds after enlarging
  the starting data by fields whose normal closures have no
  $A_n$ section, provided the original polynomial still has
  the stated alternating action. See §§4–6.
* **Changing generators and taking towers.** For a totally real
  $A_n,S_n$ target field, the direct exclusion covers every
  new generator inside its splitting field after the allowed
  auxiliary extensions. Also, towers with $a^2+b^2<2n$ at
  every two-direction mark preserve the alternating action on
  that splitting field even when their intermediate fields
  need not be totally real. For $n=11$ this includes $1:4$.
  See §7 for the precise field statement.

The last result concerns a prescribed slope up to projective
change. It does not exclude a totally real subfield of a larger
field supplied by an unrestricted algebraic-phase tower. None
of the results covers three moving directions, transcendental
phases, or arbitrary measured lengths on the reference side.
There is no reliance here on Vojta or the height enumeration.

## 2. Keeping the exact second coordinate [proof-review]

Write $d(u)=\sqrt{1-m\sin^2u}$, $U=E/K$ and
\[
 H(u)=U F(u)-B(u).
\]
It is odd and $\pi$-periodic. Its values need not be algebraic.
The important algebraic quantity is its **addition error**.
Use the elliptic curve
\[
 \mathcal E:\ Y^2=f(X)=X(1-X)(1-mX),\qquad
 P(u)=(\sin^2u,\sin u\cos u\,d(u)).
\]
Take $(0,0)$ as identity and $\omega=dX/(2Y)$.
The pullback of $\omega$ is $du/d(u)$, so $F$ is the real
group logarithm with period $2K$. This map from Jacobi
triples $(s,c,d)$ to $(s^2,scd)$ preserves the group law.
It is important here to distinguish this quotient from the
full Jacobi curve. On the full curve the sign of $d$ on real
points is a group character. This follows from Jacobi
addition since $d_1^2d_2^2-m^2s_1^2s_2^2c_1^2c_2^2>0$:
indeed $d_i^2=1-m s_i^2>m c_i^2$. On the quotient flipping
$d$ flips $Y$, and simultaneously flipping $s,c$ does nothing.

Regard $H$ as a function on the identity circle of $\mathcal E$.
For real points $P,Q$ there,
\[
 H(P+Q)-H(P)-H(Q)=
 m\frac{X_PY_Q+X_QY_P}{1-mX_P X_Q}
 +J(P+Q)-J(P)-J(Q),\qquad J(P)=\frac{mY_P}{1-mX_P}.             \tag{1}
\]
To check this put $\mathcal B(u)=\int_0^u d(v)\,dv$. Then
$B=\mathcal B-J$ by differentiation. With logarithmic
coordinate $z=F(u)$, $\mathcal B'=1-mX$.
Differentiating the fraction in (1) in the second logarithm
gives $X_{P+Q}-X_Q$ by the Jacobi formula and $Y'=f'(X)$.
Both sides agree at $Q=0$. This proves (1) without evaluating
any periods. No denominators vanish on the identity circle.
Iteration and oddness give rational addition errors for all
signed integer combinations.

### 2.1. Why the level is fixed under conjugation

Suppose the moving weights have rational ratio. After scaling,
write the proposed mark as
\[
 aB(u)+bB(v)=A+\sum_j e_j B(\beta_j)+4e_0 E                     \tag{2}
\]
with coprime nonzero signed integers $a,b$. The argument of
[Paired lengths §10 Step 2](PAIRED-LENGTHS.md) uses the
[analytic subgroup theorem, Theorem 6.2](https://home.mathematik.uni-freiburg.de/arithgeom/preprints/huber-einsmotive.pdf#page=59)
to give a rational first-kind relation for
**each** rational coordinate of the weights. Take the first
basis element to be $1$ and write $q_j$ for that coordinate
of $e_j$, including $j=0$. Then
\[
 aF(u)+bF(v)=\sum_j q_j F(\beta_j)+4q_0 K .                     \tag{3}
\]
All the other coordinates give relations using only known
arguments. For each, the corresponding combination of $B$
and $4E$ lies in $S$. Indeed subtract $U$ times its zero
first-kind relation and apply (1) after clearing denominators.
Thus (2) holds with the $q_j$ in place of $e_j$ after changing
$A$ within $S$. In particular
\[
             aH(u)+bH(v)-\sum_j q_j H(\beta_j)\in S.           \tag{4}
\]

Let $T=[a]T(u)+[b]T(v)$ on the **full** Jacobi curve and $V$
its image on $\mathcal E$, with $T(u)=(\sin u,\cos u,d(u))$.
By (3), for a common denominator $N$, $[N]T$ is the known
sum of the $[Nq_j]T(\beta_j)$. Let $L/S$ be a normal field of
definition of the corresponding division points and torsion.
Then $T,V$ are defined over $L$. Applying (1) to $[N]V$ and
to the same sum on the reference side gives
$H(V)-\sum_j q_j H(\beta_j)\in L$. It follows from (4) that
\[
                  H(V)-aH(P)-bH(Q)=e\in L                     \tag{5}
\]
where $P=P(u),Q=P(v)$. The left hand side at the actual point
is a rational function of $P,Q$ by (1). Its algebraic value
is therefore fixed at every conjugate over $L$. We never
apply Galois automorphisms to individual transcendental values.

If the two moving weights are independent over $\mathbb Q$,
use both in the rational basis instead. The same first-kind
argument puts each individual moving triple in an elliptic
division field. This already excludes the requested alternating
action. A single moving direction works the same way.

## 3. The degree calculation [proof-review]

Choose integers $j,k$ with $aj+bk=1$. The fibre
$[a]P+[b]Q=V$ is a single elliptic curve, parametrized by
\[
       P=[j]V+[b]W,\qquad Q=[k]V-[a]W,\qquad
       W=[k]P-[j]Q.
\]
All points in the real calculation lie in the identity circle.
On it the error $R(W)=H(V)-aH(P)-bH(Q)$ is rational over $L$
by (1), and as a meromorphic differential on the complete curve
\[
 dR=ab r^2 \left(\frac{1}{1-mX_P}-\frac{1}{1-mX_Q}\right)\omega_W. \tag{6}
\]
Indeed the constant $U$ cancels. Equality on the circle suffices
for this identity of rational differentials. The function
$1/(1-mX)$ has exactly one double pole, at $(1/m,0)$,
and a zero at infinity. Its pullbacks by the two translated
multiplication maps have $b^2$ and $a^2$ double poles
respectively, since multiplication is étale. Therefore $R$ has
only simple poles among their union. Unequal magnitudes force
at least one unshared pole, so $R$ is nonconstant and has degree
at most $a^2+b^2$. In fact a shared pole cannot cancel if
$a^2\ne b^2$, by the unequal leading coefficients in a local
logarithm parameter.

Equation (5) bounds the degree of $W$ over $L$. From $P$ we
obtain $\tan^2 u=X_P/(1-X_P)$, hence the original slope by
at most a square root and a projectivity. An infinite tangent
of a moving argument would already make the slope available.
For $|a|,|b|=1,3$ this proves the assertion.

By [Paired lengths §2](PAIRED-LENGTHS.md) elliptic torsion
introduces no $A_n$ section for $n\ge11$ and division after
torsion is by translations. The normal closure of a step of
degree at most ten has group in $S_{10}$, too small to have
such a section. Take all conjugates at each successive step.
The property of having no such section survives subgroups,
products and extensions. This proves the tower assertion
including use of the earlier smaller weights. For equal
magnitudes (6) could vanish identically. Use the degree-four
bound of Ellipse roundtrip §2 in that case.

## 4. Conjugates on a real circle [proof-review]

Let the target have group containing $A_n$, $n\ge11$. Its
normal closure still contains the alternating action over $L$.
Indeed a normal intersection removing that action would give
an $A_n$ section of the auxiliary fields. In particular every
real conjugate is attained by an embedding fixing $L$. For
each such conjugate the angle $u$ modulo $\pi$ is determined
by the transformed slope, and $v=u+\alpha$ modulo $\pi$.
These $u$ are distinct. The triples above a real conjugate
remain real, since the radicals are square roots of positive
numbers. Write $\epsilon,\delta$ for the signs of their
third coordinates. On $\mathcal E$ the conjugate points are
$\epsilon P(u),\delta P(v)$ by §2.

There are two simultaneous tests. First, on the full curve
\[
           \epsilon^a\delta^b=\operatorname{sign}(d_T).
\]
Second, on the quotient the rational identity (5) fixes
\[
           a\epsilon H(u)+b\delta H(u+\alpha)=H(V)-e.           \tag{7}
\]
On the right $H(V)$ is the single real function value at
the fixed point $V$. If one integer is even, the sign of
the other is fixed. For two odd integers the simultaneous
flip is the only ambiguity.

Write $D(u)=1-m\sin^2u$ and $c=r^2/U$. Then
\[
           H'(u)=U\,\frac{D(u)-c}{D(u)^{3/2}}.
\]
If just one sign is free, the derivatives for the two
possible functions in (7) have their combined zeros among
the zeros of
\[
    a^2(D(u)-c)^2D(v)^3-b^2(D(v)-c)^2D(u)^3 .                  \tag{8}
\]
This is a nonzero Laurent polynomial of exponents $-5$ to
$5$ in $e^{2iu}$, by the private complex zeros of $D(u)$
and $D(v)$. Multiplicities add since (8) is the product of
the two derivatives times a nowhere vanishing factor.
On a circle a nonconstant function takes any one value at
most as many times as its derivative vanishes, by Rolle's
theorem including the wraparound interval. Thus there are
at most ten real slopes.

For two odd integers, normalize, exchange shifts, reflect
and translate the argument if necessary. The functions are
opposites of each other. It suffices to prove the following.

**Real level lemma.** For $0<\tau<1$, $0<\alpha\le\pi/2$,
put
\[
         G_\pm(u)=H(u)\pm\tau H(u+\alpha)
\]
on the circle modulo $\pi$. For either choice the two
levels $z,-z$ together have at most ten distinct preimages.
Equal weights are already covered by §3.

We prove this in §§5–6. The constants in $H$ matter.
Set $\ell=(2-m)/m$, $\kappa=(2-m-2c)/m$. We have
\[
 r < U < 1-m/2,\qquad 0<\kappa<1/\ell<1.                       \tag{9}
\]
Indeed $U$ is the average of $D$ with weight $1/\sqrt D$.
This is strictly smaller than the unweighted average by
opposite monotonicity. The quarter-turn complement
$\tan u' =1/(r\tan u)$ preserves the positive measure
$du/\sqrt D$ on the quadrant up to reversal and sends $D$
to $r^2/D$. Averaging the pair gives the strict lower bound.
Substitution gives the bounds on $\kappa$. In particular
$H'$ is a positive multiple of
\[
             g(u)=\frac{\kappa+\cos 2u}{(\ell+\cos 2u)^{3/2}}.
\]
Put $w=\tfrac12\arccos\kappa$, $u_*=\pi/2-w$. On $(0,\pi/2)$,
$H$ is positive, increases up to $u_*$, then decreases to
zero. On the decreasing part it is strictly concave since
the numerator of $g$ is decreasing and negative and the
denominator decreases.

## 5. Counting critical points [proof-review]

First suppose $0<\alpha<\pi/2$ and $C=\cos\alpha\ne\kappa$.
Write $S_\alpha=\sin\alpha$, $t=2u+\alpha$, $T=\cos t$,
$X=\cos(t-\alpha)$, $Y=\cos(t+\alpha)$. On $0<t<\pi$
we have $X>Y$. Consider
\[
       R(t)=g(u)/g(u+\alpha),\qquad R(-t)=1/R(t).
\]
There are no common zeros in this case. The critical points
of $G_-$ require $R=\tau$, and those of $G_+$ require
$R=-\tau$. Reflection lets us count the levels $\tau,1/\tau$
or $-\tau,-1/\tau$ on the first half only. The endpoints
give $R=1$.

Write $B_j=(j+X)(j+Y)=T^2+2jCT+j^2-S_\alpha^2$.
The sign of $R'$ away from zeros and poles is the sign of
the cubic
\[
       N(T)=2(\kappa T+C)B_\ell-3(\ell T+C)B_\kappa .          \tag{10}
\]
Indeed the logarithmic derivative of $|R|$ is
$S_\alpha N/(B_\kappa B_\ell)$ and $R$ has the sign of
$B_\kappa$. Put $\Delta=1-\kappa^2$,
$A=S_\alpha\sqrt{\Delta}$ and $T_\pm=-\kappa C\pm A$.
These are the two roots of $B_\kappa$. The negative-ratio
interval is $T_-<T<T_+$. At $T_+$ the cubic is positive.
At $T_-$ its sign is that of $C-\kappa$, since the
relevant factor is $C\Delta-\kappa A$. Its leading
coefficient is $2\kappa-3\ell<0$.

**Right interval.** There is exactly one real zero of $N$
in $T>T_+$, including the portion beyond the physical range.
Here are coefficient details to rule out three. Put
$d=\ell-\kappa>0$, $p=\kappa T_++C=C\Delta+\kappa A$.
In the variable $s=T-T_+$ the leading coefficient is negative,
the constant positive, and the quadratic and linear coefficients
are
\[
 \begin{split}
 B&=C(7\kappa d-\Delta)-3(\kappa+3d)A,\\
 L/2&=-A(p+3dT_+)+d\kappa(2\kappa S_\alpha^2+2CA+d)+2dCp .
 \end{split}                                                    \tag{11}
\]
If $B>0$, then $T_+<0$ since
$B=-3(\kappa+3d)T_+-C(1+2\kappa\ell)$, and $A<7Cd/3$.
For $A\le2Cd$ this gives $L>0$ immediately. For $A>2Cd$,
$B>0$ implies $\Delta<\kappa d-18d^2$, so $p<3\kappa A/2$.
Then $(A-2Cd)p<2d\kappa CA$, again giving $L>0$. Hence
the coefficients have just one sign change. Descartes'
rule proves the assertion.

**Counting the levels.**

* If $C<\kappa$, the signs at the two endpoints and at
  infinity force one cubic zero in each of the three
  intervals. On the middle interval $R$ goes to $-\infty$
  at both ends ($X+\kappa>0$ there and $Y+\kappa$ vanishes
  at both ends). Each negative level has at most two
  preimages on the half. On each positive interval $R$
  goes between $1$ and $+\infty$ with at most one turn.
  Thus the two positive levels straddling $1$ have at most
  three preimages per interval.
* If $C>\kappa$, the middle interval has at most two
  cubic zeros, so each negative level has at most three
  preimages there. On the right the same bound of three
  for the two positive levels holds as before. On the left
  both $X+\kappa,Y+\kappa$ are negative and $0<R<1$,
  since $(\kappa+x)/(\ell+x)^{3/2}$ is strictly increasing
  when $x<-\kappa$. This leaves only one possible level,
  with at most three preimages by (10).

Consequently each $G_\pm$ has at most six critical points.
For $G_+$ with $C<\kappa$ the bound is four already.

## 6. Why both opposite levels cannot have six points [proof-review]

For regular levels the count on a circle is even. If two
opposite nonzero regular levels each have six preimages and
there are at most six critical points, all six intervening
monotone pieces must cross **zero** too. It is enough to
exclude six zero crossings.

**Difference.** Zeros require both arguments to have the
same sign of $H$. On $0<u<\pi/2-\alpha$ we need
$H(u)=\tau H(u+\alpha)<H(u+\alpha)$, so $u<u_*$. In
that truncated interval any zero of the derivative requires
both $g$ values positive. This lies in the right interval
of §5 with $0<t<\pi$, and the level $R=\tau$ has at most
two preimages there. Thus there are at most three zeros.
On the other same-sign interval reflect the angles to write
$H(x+\alpha)=\tau H(x)$, $0<x<x+\alpha<\pi/2$. Necessarily
$x+\alpha>u_*$. There the ratio $H(x+\alpha)/H(x)$ decreases
strictly. This follows from opposite monotonicity until
$x=u_*$, then from strict log concavity on the decreasing
part. Thus there is at most one more zero.

**Sum.** Only $C>\kappa$ remains, or $\alpha<2w$. We first
show that
\[
 J_0(w-h)<J_0(w+h)\quad(0<h\le w),\qquad
 J_0(x)=H(\pi/2-x).                                             \tag{12}
\]
Indeed $D(\pi/2-x)=r^2+m\sin^2 x$ equals $c$ at $x=w$.
At $x=w\pm h$ it equals $c(1+M\pm B)$ with
\[
 M=(1-U)\kappa\frac{\sin^2h}{\sin^2w},\qquad
 B=(1-U)\cot w\sin 2h .
\]
Here $B>M>0$ and $B^2>M(1+M)$. For the last inequality,
$B^2/M=4(1-U)\cos^2 w\cos^2 h/\kappa$ decreases while $M$
increases. At $h=w$ the required inequality is
$(1-U)(1+2\kappa)>\kappa$, which holds by (9) since
$\kappa/(1+2\kappa)<m/(2+m)<m/2$. This gives
\[
 \frac{B-M}{B+M}>\frac{1+M-B}{1+M+B}
                  >\left(\frac{1+M-B}{1+M+B}\right)^{3/2}.
\]
By the formula for $H'$ this means
$J_0'(w-h)>-J_0'(w+h)$. Integrate to get (12).

Now look at $0<t<\pi$, i.e. $-\alpha/2<u<(\pi-\alpha)/2$.
Whenever $u>0$ and $u+\alpha\le\pi/2$, $G_+>0$. If
$u+\alpha>\pi/2$, put $x=u+\alpha-\pi/2$ and
$y=\pi/2-u$. Then $0<x<y$, $x+y=\alpha<2w$.
We have $J_0(x)<J_0(y)$ by increase up to $w$ and (12)
if $y>w$. Thus $G_+=J_0(y)-\tau J_0(x)>0$ here as well.

It remains to count zeros on $-\alpha/2<u<0$. Set $x=-u$,
$y=u+\alpha$ so $0<x<y$, $x+y=\alpha$. The derivative of
$G_+$ is proportional to $g(x)+\tau g(y)$ with $g(x)>0$.
While $y\le u_*$ it is positive. Afterwards $-g(y)/g(x)$
increases strictly as $u$ increases. To see this, the factor
$((\ell+\cos 2x)/(\ell+\cos 2y))^{3/2}$ increases and the
derivative of $(-\kappa-\cos 2y)/(\kappa+\cos 2x)$ has the
sign of
\[
          \kappa(\sin 2x+\sin 2y)+\sin(2\alpha)>0.
\]
Hence the derivative can only turn from positive to negative.
The value at $u=0$ is positive, so the interval has at most
one zero. On the other half of the circle $G_+$ has at most
three critical points, since each negative level of $R$ on
the first half has at most three preimages by §5. This gives
at most four zeros on that half. Neither dividing endpoint
is zero since $\tau<1$. Six zero crossings are impossible.

**Boundary cases.** This proves the claimed bound for opposite
regular levels when $C\ne\kappa$ and $\alpha<\pi/2$. For a
fixed function, perturb a nonzero level by $\pm\varepsilon$
and its opposite correspondingly. Across the two perturbations
each isolated preimage contributes at least two nearby simple
preimages in total, by the first nonzero Taylor term. Thus the
same bound holds at exceptional levels. For level zero the
same argument uses the two levels $\pm\varepsilon$. To include
$C=\kappa$ and $\alpha=\pi/2$, first retain regular levels,
whose simple preimages persist under small perturbations of
$\alpha$. Then use the preceding level argument. The functions
remain analytic and nonconstant since the derivatives have
distinct complex branch points. This proves the real level
lemma and the real conjugate bound of §1.

## 7. A tower bound relative to a totally real target [proof-review]

Let $\Omega/F_0$ be the splitting field of a totally real
input as in §1, so $\Omega\subset\mathbb R$. Start by adjoining
the discriminant square root so the residual action is $A_n$.
Keep an auxiliary field $B$ stable under complex conjugation,
with $\operatorname{Gal}(\Omega B/B)=A_n$. This field may
contain the actual data, their solvable closure and the
division fields needed for a step. Passing to those auxiliary
fields preserves the action by §3. At any step only finitely
many algebraic inputs need be used.

**Arbitrary generators inside the compositum.** Every element
of $\Omega B$ that is real has only real conjugates over $B$.
Indeed the $A_n$ action commutes with complex conjugation on
the compositum, as can be seen on the two generating fields.
Each nontrivial orbit has size at least $n$: by simplicity it
gives an embedding into the symmetric group on the orbit,
and $(n-1)!<n!/2$. Consequently **no new real element of
$\Omega B$** can be the slope supplied by a two-direction mark
over these data, for any weights. To apply the argument take
$B$ to include $L$ of §2.1. An element previously new could
not have become available just through that enlargement since
the action was preserved. Each orbit member extends to an
embedding of the moving coordinates, so §§4–6 apply to the
whole orbit. This handles in particular arbitrary algebraic
changes of generator *inside* the totally real splitting field.

**Allowing other intermediate fields.** For unequal primitive
weights, use the point $W$ of §3. The field $B(W)$ has at most
ten embeddings over $B$ for which both coordinates of $W$ are
real. To see why the same count applies, note that real $W$
gives real $P,Q$. Their $X$ coordinates must be in $[0,1]$ or
$[1/m,\infty)$ by the real cubic. The point at infinity and
the special values $0,1,1/m$ cannot occur in a new nontrivial
orbit by conjugating back to the original argument (angles
on the axes already give available slopes). If $X_P>1$,
$\tan u$ is purely imaginary, say $iy$ with $y^2\ne1$.
For finite $h=\tan\alpha\ne0$, $(iy+h)/(1-ihy)$ has nonzero
real and imaginary parts. Its square cannot be real. For a
right angle $X_Q=1-X_P$ would be negative. Both contradict
reality of $Q$. Thus the two arguments are real modulo $\pi$
and lie on the identity circle.

Extend each such embedding to the full moving triples over $B$.
They are real and give a slope and a pair of signs as in (7).
These data determine $W$ via §3. In §§4–6 the count of ten
also holds **with the allowed sign pairs counted separately**.
For opposite parity the two level counts were added. For
odd weights the levels may coincide at zero. In that case
the last perturbation argument counts twice the number of
distinct zero preimages against the total for the two nearby
levels. Thus the bound holds for real images of $W$.

Consider the orbit of $W$ over $B$ of size $d\le a^2+b^2$.
Partition it into orbits over $\Omega B$. These blocks have
equal size $s$ and $A_n$ acts transitively on the $d/s$ blocks.
If there is more than one block then $d/s\ge n$. Moreover
complex conjugation preserves **every** block. It fixes the
block of the original real $W$ and its permutation of the
blocks commutes with the $A_n$ action: on $\Omega B$ the
restriction of conjugation centralizes $A_n$, and the kernel
of restriction acts inside blocks. If $s$ is odd each block
has a real point. That would give at least $n$ real images,
impossible. Thus a drop in the action requires
\[
                  s\ \text{even},\qquad d\ge 2n .
\]
When $a^2+b^2<2n$, there is only one block. Equivalently
the degree of $W$ is unchanged after adjoining $\Omega$,
so $\operatorname{Gal}(\Omega B(W)/B(W))=A_n$. The final
quadratic, and any additional algebraic data from the moving
triples, preserve this action as well. The point $W$ is real,
so the new base can again be kept stable under conjugation.
Induct over the actual fields of the steps. This argument
requires no disjointness of the normal closures of the
intermediate steps from each other.

For $n=11$ the earliest coprime magnitudes above the tower
threshold by sum of squares are $3,4$ (sum 25) and $1,5$
(sum 26). This is **not** a proposal to scan those weights.
Any step reducing the alternating action would have to pass
through a genuinely non-totally-real orbit with even block
size, or leave the stated class of marks.

## 8. Exact checks

The [SymPy replay](scripts/two_ellipse_bound.py) [exact] checks
the differentiated formula (1) in the elliptic coordinate ring,
the quarter-turn transformation, the logarithmic derivative in
(10), the cubic coefficients and sign comparisons in (11),
and the factors in (12). It also checks an exact fibre of (6).
For $m=3/4$, $a=3,b=1$, $V=(1,0)$, set $P=W$ and
$Q=V-[3]W$. In the notation $W=(X,Y)$, $[2]W=(X_2,Y_2)$,
complementation gives $H(Z)+H(V-Z)=J(Z)$ by (1), hence
\[
 R=m\left(\frac{2XY}{1-mX^2}
       +\frac{X_2Y+XY_2}{1-mXX_2}\right)-3J(W).
\]
The reduced $R^2$ in $X$ has numerator and denominator of
degrees ten and nine. Therefore $R$ really has degree ten
since $X$ and squaring each have degree two. The auxiliary
equation $R^2=1$ is squarefree with all powers $10,9,\dots,0$
present, and $Y$ is then selected by $R=1$. This is a check
on the correction map alone. No success at a prescribed
rotation or at a missing root is claimed. The real inequalities
and field arguments above are paper proofs awaiting audit.
