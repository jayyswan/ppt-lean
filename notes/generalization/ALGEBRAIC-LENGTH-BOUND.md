# How many conjugates can one length mark have?

2026-12-28 UTC · Codex (GPT-6) · full $P$ · [proof-review]

## 0. Test and scope

Start from a given $f$ and try the [third rotation](PLAN-algebraic-acquisition.md)
by elliptic subtraction. If the rotation and correction are both
available, every conjugate of the algebraic endpoint must pass
the **same** length test after removal of the periods. Can the
correction put a bound on the *whole* orbit, including nonreal
points, independent of all the weights? This would address the
even blocks left by [Two ellipses §7](TWO-ELLIPSE-BOUND.md).
Test three things. Does the common level survive Galois conjugation
over the actual data field? Can it contain an arc? Can its size
grow at singular values? Failure at any of these would leave the
large-weight tower argument open. Success would exclude towers
with any bounded number of moving directions as an all-degree
solution, even if both settings could be recovered for small inputs.

Also try to separate out the need for a common eccentricity.
If the higher poles alone give the bound, it should apply to
arbitrary algebraic length differentials with those poles, even
in the presence of residues. Test the pole and normalization
formulas, the third rotation and the critical correspondence
symbolically. Allow one hour of computation for proof checks.
No weight or target search.

## 1. Bound for a general curve [proof-review]

Let $F\subset\overline{\mathbb Q}\subset\mathbb C$ be a number
field. Let $C/F$ be a smooth projective geometrically connected
curve of genus $g$, $\eta$ a meromorphic differential over $F$,
$O\in C(F)$ a regular point of the differential and $P_*\in
C(\overline{\mathbb Q})$ another regular point. Suppose
\[
                 \int_O^{P_*}\eta=\ell(v),                         \tag{1}
\]
along a path avoiding poles. Here $v$ is any complex logarithm
on a connected commutative algebraic group $G_0/F$ with
$\exp(v)\in G_0(F)$, and $\ell$ is an invariant differential
over $F$. This allows finite linear combinations over $F$ of
known algebraic numbers, logarithms, periods and integrals of
algebraic differentials between known endpoints. Use products,
additive groups and generalized Jacobians. Include all algebraic
data in $F$. No bound on the dimension of $G_0$ is needed.

**Theorem.** Suppose at least one pole of $\eta$ has order
$\ge2$. For the orders $m_j\ge2$ of just those poles over
$\mathbb C$, put
\[
 M=\sum_j m_j,\qquad p=\sum_j(m_j-1),\qquad D=2g-2+M.
\]
Then
\[
       [F(P_*):F]\ \le\ p+3D+4D^2.                              \tag{2}
\]
If the data of the curve, origin and differential are real,
and the higher poles are all nonreal, at most $D$ of the
distinct images of $P_*$ over $F$ are real. For a genus-zero
curve the stronger complex bound $p$ holds.

One can translate algebraic endpoint terms to the left by
subtracting exact differentials before using the theorem. Count
the poles **after** this operation. For instance, subtracting
the whole exact part in [Sextic Abel §1](SEXTIC-ABEL.md)
leaves a holomorphic differential to which (2) does not apply.
The theorem requires an algebraic endpoint on the indicated
curve. It imposes no bound on transcendental endpoints.

## 2. A common level without conjugating periods [proof-review]

Use the generalized Jacobian $G=J_{\mathfrak m}$ for the full
polar divisor of $\eta$, Abel map $j$ based at $O$, and invariant
form $\xi$ pulling back to $\eta$. Recall the two facts needed
here (Serre, *Algebraic Groups and Class Fields*, Ch. V,
especially §2 Prop. 5, also [these notes §§5.4–5.5](https://static1.squarespace.com/static/5aff705c5ffd207cc87a512d/t/5b037363aa4a99b7ce1ae0a3/1526952805840/Generalized%2BJacobians.pdf#page=63)).
Invariant forms correspond exactly to differentials with poles
bounded by the modulus. Over $\mathbb C$ the kernel over the
ordinary Jacobian $J$ is a torus times a vector group $U$.
Indeed the local units in the truncated rings split into the
constant units and principal units, with the diagonal constants
removed. Truncated logarithm identifies the latter with vector
groups. Reducing the modulus to its support kills precisely $U$.
In particular forms killing $U$ pull back with at most simple
poles, and forms killing the whole affine kernel pull back
holomorphically. The unique $\xi$ is over $F$ by descent.

**Normalization.** Divide $G$ by its torus to obtain an extension
$E$ of $J$ by $U$. There is a unique continuous additive
homomorphism $h:E(\mathbb C)\to\mathbb C$ whose differential on
$U$ is $\xi|_U$. Indeed on the underlying real Lie algebra the
period lattice projects isomorphically onto the lattice of $J$
since $U(\mathbb C)$ is contractible. Its real span complements
$\operatorname{Lie} U$. Use zero on that span and $\xi$ on
the vector part. Write $h$ also for its pullback to $G$.

For any algebraic subgroup $L\subset G$ with $\xi|_{\operatorname{Lie}L}=0$,
we have $h(L)=0$. For the identity component, its image in $E$
intersects $U$ in a vector subgroup on which $h$ vanishes.
To see the last point, the affine part upstairs is a subgroup of
the torus times $U$. Its identity component is a product of a
subtorus and a vector subgroup, since neither has a nonzero
algebraic homomorphism to a quotient of the other. Thus its
projection to $U$ is already in $L$. The remaining image modulo
that vector subgroup is an abelian subvariety of $J$, compact,
so has zero continuous additive image. Finite components do
not change the conclusion.

Take a logarithm of $j(P_*)$ by following the path in (1).
Together with $v$ it is killed by $(\xi,-\ell)$. By the
[analytic subgroup theorem, Huber–Wüstholz Thm 6.2](https://home.mathematik.uni-freiburg.de/arithgeom/preprints/huber-einsmotive.pdf#page=59)
there is a connected algebraic subgroup $H$ over
$\overline{\mathbb Q}$ containing the exponential pair and
with Lie algebra killed by this form. For any $\sigma$ fixing
$F$, the **same algebraic form** kills the Lie algebra of
$H+\sigma H$. The subgroup
\[
          L=(H+\sigma H)\cap(G\times0)
\]
contains $(j(\sigma P_*)-j(P_*),0)$ because the reference
exponential is fixed. Apply the previous paragraph to get
\[
                    h(j(\sigma P_*))=h(j(P_*)).                 \tag{3}
\]
No field of definition for $H$, division points or reference
logarithms is added. Only algebraic points, subgroups and forms
were conjugated.

Write $W=h\circ j$. Splitting its real-linear differential into
complex-linear and antilinear parts gives
\[
                  dW=\alpha+\overline{\beta}.
\]
Here $\alpha-\eta$ has at most simple poles and $\beta$ is
holomorphic, by restriction to the affine kernel as above.
The periods of $dW$ vanish, so every residue of $\alpha$ is
zero. Thus $W$ extends through all simple poles of $\eta$ and
is harmonic off the higher poles. There it has a meromorphic
principal part of order $m_j-1$ plus a regular harmonic term.
In particular it is nonconstant. If $\beta=0$, $W$ is meromorphic
of degree $p$, giving the genus-zero assertion as well.

For real data the normalization commutes with complex conjugation
by uniqueness. On every real circle without higher poles the
function is real and its derivative is the restriction of
$A=\alpha+\beta$. This form has exactly $D$ zeros counted with
multiplicity by the canonical divisor degree. Rolle's theorem on
the circles proves the real bound, including at critical levels.

## 3. Counting a complex fibre, including singular levels [proof-review]

Assume $\beta\ne0$. Put $X=\Re W$, $Y=\Im W$,
$A=\alpha+\beta$, $B=\alpha-\beta$. Thus
$dX=\Re A,\ dY=\Im B$. Both meromorphic forms have the same
higher poles as $\eta$. The function
\[
                     f=B/A
\]
is nonconstant since $\beta$ is nonzero and holomorphic while
$\alpha$ has poles. Its degree $d$ is at most $D$, by the
zeros of $A$. At every higher pole $f=1$. Away from zeros of
$A$, the real Jacobian of $(X,Y)$ vanishes exactly on
\[
              \Gamma=f^{-1}(i\mathbb R\cup\{\infty\}).
\]
Indeed in the local coordinate with differential $A$ it is
$\Re f$. We first prove that each finite level of $X$ meets
$\Gamma$ in at most $2d(D+d)$ points.

**The critical correspondence.** Use the conjugate curve
$\bar C$ and conjugate forms (denoted by a superscript $c$).
Normalize the reduced curve
\[
              f(z)=-f^c(w)\quad\text{in } C\times\bar C.
\]
Call the result $Z$, with projections $u,v$. It can be
disconnected. Neither projection contracts any component and
each has total degree $d$. The involution swapping the conjugate
factors lifts to $Z$. Its real circles project onto $\Gamma$.
Indeed at regular values this is the pair $(z,\bar z)$.
At a ramification point over the target circle take a local
coordinate on the target straightening the circle to the real
axis. Locally the inverse image is given by a power lying on
the real axis. All its lines are reached by closure from
unramified real pairs, including at infinity.

On every component with real points, the meromorphic form
\[
                  \Psi=u^*A+v^*A^c
\]
is nonzero as a differential. Otherwise $u^*B=v^*B^c$ by
the equation of $Z$. Adding the two identities gives
$u^*\alpha=-v^*\beta^c$, impossible since the left side has
a pole on every component and the right side is holomorphic.
On the real circles $\Psi$ is twice the differential of
$X\circ u$. These circles avoid higher poles. Consequently
Rolle bounds all their preimages of a fixed level by the
number of zeros of $\Psi$ there. In particular no critical
arc is collapsed. This argument uses the higher pole essentially.

To count zeros, the total ramification of $f$ is
$R=2g-2+2d$. The ramification of $u$ is at most $dR$.
Indeed at a pair of local indices $a,b$ of $f,f^c$ the
equation is locally $s^a=t^b$, with $\gcd(a,b)$ branches
contributing $b-\gcd(a,b)\le b-1$ in total to ramification
over the first factor. Sum over pairs. On each relevant
component the degree of the zero divisor of $\Psi$ is at
most the canonical degree plus $(\deg u+\deg v)M$ there.
Here the degrees of the two projections agree on *each*
component by composition with the two maps of degree $d$.
Riemann–Hurwitz therefore bounds the sum on the relevant
components by
\[
         d(2g-2+2M)+dR=2d(D+d)\le4D^2 .
\]
The coefficient $2g-2+2M$ is positive even in genus zero.
There is no smoothness or irreducibility assumption on the
original fibre product.

**The second use of Rolle.** On $X=x$ remove the zeros of
$A$ and the higher poles. What remains consists of smooth
circles and open edges. A zero of order $b$ of $A$ on this
level has $2(b+1)$ incident ends, by the real part of a
local holomorphic primitive. A pole of principal order
$m_j-1$ of $W$ has $2(m_j-1)$ ends, by the same local
description with a meromorphic primitive of $A$. Compactness
away from these charts gives a finite graph, with at most
$2D+p$ open edges. Along each smooth piece every stationary
point of $Y$ is on $\Gamma$. A circle costs no extra point
in Rolle's bound and each open edge costs at most one.
Adding back at most $D$ removed finite vertices gives (2).
This counts the actual fibre, with no perturbation of its value.

## 4. Ellipse marks of arbitrary eccentricities [proof-review]

Combine equal normal metrics up to scale, and drop zero net
weights. Take $k\ge1$ distinct noncircular metrics
$0<r_i<1$ with rotations $\delta_i$ modulo $\pi$. In the slope
$t=\tan\theta$ put
\[
 Q_i=(\cos\delta_i-t\sin\delta_i)^2+
             r_i^2(\sin\delta_i+t\cos\delta_i)^2,\qquad
 y_i^2=Q_i/(1+t^2).
\]
The signed length on the joint cover is
\[
          \eta=\left(c_0+\sum_i c_i r_i^2/y_i^3\right)
                             \frac{dt}{1+t^2}.                 \tag{4}
\]
The optional circle term contributes only simple poles. Use
arbitrary nonzero algebraic $c_i$ for the moving ellipses,
with no restriction on their ratios or heights. The real
construction is [Paired lengths §9.2](PAIRED-LENGTHS.md), using
the corresponding metric separately in each affine frame.
Take the guard larger than $|c_0|+\sum |c_i|/r_i$. Each
velocity is parallel to the same tangent and the short initial
window and box readout are unchanged. Equation (1) includes the
known lengths subtracted at its start. The starting radicals
can be included in the data by quadratic steps. Only the
whole-arc operations and boxes of [Defs](../../Pptc/Defs.lean)
are needed for this interpretation.

Distinct metrics have disjoint pairs of complex zeros of $Q_i$,
by real conjugation and the normalization of the larger eigenvalue
to one. None is $\pm i$. Their private zeros prove independence
of the $k$ square classes over $\mathbb C(t)$. The compact
smooth model has degree $2^k$ over the line, with $2k+2$
branch values, all of index two. At the two common poles all
radicals share a local square root of a uniformizer. The real
vertical direction is unramified. At a private branch point
$y_i$ is a parameter and $dt$ vanishes simply, giving a double
pole of (4). The other terms are regular there. At $\pm i$
the noncircular terms are regular. Thus
\[
 2g-2=(k-1)2^k,\qquad p=k2^k,\qquad M=2p,\qquad D=(3k-1)2^k.
\]
All lifts over a real slope are real. For two and three metrics
the resulting bounds are

| $k$ | $g$ | $p$ | real images | all images |
|---:|---:|---:|---:|---:|
| 2 | 3 | 8 | 20 | 1,668 |
| 3 | 9 | 24 | 64 | 16,600 |

The real bound of ten in [Two ellipses](TWO-ELLIPSE-BOUND.md)
is sharper in its scope. The gain here is control of nonreal
images and arbitrary reference integrals. The bounds need no
assumption on the Galois group. They do not assert attainability.

**Towers.** Allow at each step the prior field, finite solvable
extensions, equations of degree at most ten and marks (1) with
$p+3D+4D^2\le b$, adjoining the algebraic endpoint and rational
functions thereof. The algebraic parameters, start and reference
exponential must already be available. The normal closure over
the initial field has no section $A_n$ for $n>\max(10,b)$.
Indeed each mark costs an extension of degree at most $b$,
so its normal closure has group of order at most $\lfloor b\rfloor!$
when such a step occurs. Take conjugates at each step. The
exclusion survives subgroups, products and extensions by
intersecting with the normal kernel and using simplicity.
This also permits elliptic torsion and division auxiliary fields
by [Paired lengths §2](PAIRED-LENGTHS.md). In particular no
fixed cap on the number of metrics in (4) suffices to acquire
roots of every totally real symmetric input, even with unbounded
tower depth. This conclusion allows changes of generator and
intermediate fields of arbitrary signature. A field containing
a root would have normal closure containing its splitting field.

For another application take an ordinary nonlinear polynomial
graph of degree $d\le6$. On the speed cover $w^2=1+q(x)^2$
with $q$ its derivative, $\eta=w\,dx$ has two poles of order
$d+1$ at infinity, and $g\le d-2$ even with repeated roots
after normalization. Thus $p\le12$, $D\le20$ and (2) gives
at most **1,672** over the data for every such mark. The
cover is connected since a polynomial square differing from
$q^2$ by 1 would make both factors constant. This includes
the genus-two example in §1 when using its actual length.

### 4.1. Polynomial parametrizations followed by affine offsets

This bound persists with an explicit loss through arbitrary
affine offsets allowing at most $k$ distinct surviving
noncircular metrics in the final frame. Take a regular piece
as in [Cancellation §1](OFFSET-LENGTH-CANCELLATION.md), with
one signed expression for its length. The base in the final
frame has polynomial coordinates of maximum degree $h\ge2$.
This includes polynomial graphs and cubic Béziers. Write
$v$ for the velocity, $a=\det(v,v')$ and
$w_j^2=v^tB_jv$ with real positive definite constant matrices,
$B_0=I$. The analogue of (4), with constant factors absorbed
into the weights, is
\[
      \eta=\left(w_0+c_0\,a/w_0^2+
                   \sum_{j=1}^k c_j w_0 a/w_j^3\right)dt .
\]
Indeed in the frame $L$ with $L^tL=B_j$, the signed turning
rate is $\det(L)a/w_j^2$. The derivative of a normal
displacement is this rate times the unit tangent up to sign.
Returning to the final frame contributes the additional
factor $w_0/w_j$. This also proves the formula at vertical
tangents. Work on the component of the real branch, adding
the starting radicals first. A regular initial parameter
with the chosen nonzero square roots distinguishes a unique
geometric component over those data.

Let $e\le 2^{k+1}$ be its degree over the parameter line.
Every $w_j^2$ has degree $2(h-1)$ since the leading velocity
is real and nonzero. Infinity is unramified. At most
$2(k+1)(h-1)$ finite branch values have index two, hence
$2g-2\le e((k+1)(h-1)-2)$. At infinity $\deg a\le2h-4$ by
leading cancellation. Each offset differential is regular
there, while $w_0\,dt$ has a pole of order $h+1$ at every
lift. No choice of weights can remove these poles.
The circle term has at most simple poles since
$a\,dt/w_0^2$ is a difference of logarithmic differentials
of $v_x\pm i v_y$ divided by $2i$. Each other term contributes
at most $3e(h-1)$ to the finite higher pole degree, since
the zero divisor of $w_j$ has degree $e(h-1)$. Thus one can
use in (2)
\[
                  p\le e(h+3k(h-1)),\qquad
                  D\le e(4k+2)(h-1).
\]
Any bounded $h,k$ give a tower obstruction as above. On such
a piece either nonconstant algebraic coordinate evaluated at
an algebraic value already forces the lifted endpoint to
be algebraic, by finiteness of a nonconstant map of curves.
For a constant coordinate no information about the endpoint
follows. Piece changes at unknown stops require accounting
for their individual lengths in (1).

## 5. The proposed third rotation [proof-review]

Work in the presented field of the input $x$. Suppose it
supplies $s,s_A,s_B$ with $s_A^2=s^2+A,\ s_B^2=s^2+B$,
$0<A<B$, and $s^2$ primitive as in
[Elliptic Shifts §1–2](../algebraic/Wall-Elliptic-Shifts.md).
No existence theorem for the witnesses is needed for this test.
Set $w=(AB)^{1/4},\ t=s/w,\ r=(A/B)^{1/4}$ and $z^2=1+t^2$.
Then $Q_1=(s^2+B)/B,\ Q_2=r^2(s^2+A)/A$ at rotations $0,\pi/2$.
Write $q_i$ for the known *representatives in the algebra*
of their square roots, with signs chosen at the isolated input.
They need not be available as drawn numbers. Over the data
field $F$ containing the normalization radicals, the actual
Jacobi triples are
\[
 T_1=(t,1,q_1)/z,\qquad T_2=(1,-t,q_2)/z,\quad z>0.
\]

Try $T_3=-[a]T_1-[b]T_2$ on the full curve, starting with
reference zero. For $T_3=(S,C,d_3)$ the required relative cosine
and sine are
\[
                 (C+tS,\ S-tC)/z.                               \tag{5}
\]
Thus the third direction is a quotient-algebra computation.
Its becoming a setting is the first unproved step. Here is a
direct obstruction. Suppose $t\notin F$ and $z\notin F(t)$,
with $q_i\in F(t)$. Write $R=(0,-1,-1)$, of order two.
The involution $z\mapsto-z$ sends $T_i$ to $R-T_i$ for
$i=1,2$, by Jacobi addition. Thus it sends $T_3$ to
$[a+b]R-T_3$.

* If $a+b$ is even then $C$ is fixed. A relative rotation
  over $F$ would give $C=(\cos\delta-t\sin\delta)/z$, negated
  and nonzero. This rules out even the orientation, including
  the unit sum. If only a doubled rotation was supplied, include
  its half-angle radicals in $F$ before testing the hypotheses.
* If $a+b$ is odd all three triples change overall sign. On
  the quotient $(S^2,SCd_3)$ this is negation, also for the
  first two triples. The exact correction
  $e=-aH(T_1)-bH(T_2)-H(T_3)$ in the notation of
  [Two ellipses §2](TWO-ELLIPSE-BOUND.md) is rational in these
  quotient points by iterating its (1). The cocycle changes
  sign under simultaneous negation. Consequently an available
  algebraic correction $e\in F$ must be **zero**.

This does not dispose of square $1+t^2$, odd sums with zero
correction, or other references. But whenever both settings
work, the length relation has form (1) and (4), including
any full turns in the reference. For instance with the zero
reference and sum of first-kind arguments $4jK$, the length
sum is $4jE+e$ by the definition of $H$. The full positive
real sheet is closed under addition, and $j$ is fixed by
lifting the three real arguments. One still needs distinct
metrics, the correct signs and an available level. The orbit
bound applies even if all of these tests pass. In the nonsquare
case each real slope in the orbit has at least two real lifts
in that orbit, since $q_1/y_1=z$. This halves the direct
three-metric real bound to 32 in this case.

The test therefore cannot furnish an all-degree construction
in bounded-metric towers. Neither degree-eleven Legendre input
is decided by the three-metric bound. Allowing arbitrarily
many metrics in a step, using nonlinear expressions in prior
periods, or passing through transcendental phases can leave
the theorem's scope. No conclusion for unrestricted $P$,
$P_{\rm Alg}$, $M_8$ or $M$ follows.

## 6. Unboundedly many metrics and a construction from ratios [proof-review]

There is a stronger restriction than the total count $k$.
For a mark (4) at a real algebraic $t$ of degree $n>1$ over
the real data field $F$, group the active terms by the
square classes
\[
             [Q_i(t)/(1+t^2)]\quad\text{in } F(t)^\times/
                                                    F(t)^{\times2}.
\]
Include in $F$ all rotations, weights and known reference data
as in (1), including the known starting values. A class is
called trivial if the displayed element is square. Let $l$
be the size of **any one** nonempty class and put
\[
           D_l=(3l-1)2^l,\qquad b_l=l2^l+3D_l+4D_l^2.
\]

**Separation theorem.** Every such class satisfies
$n\le b_l$, even with no bound on the size or number of
the other classes. For a nontrivial class one has the stronger
$2n\le b_l$. Replace $n$ on the left by the number of real
conjugates and $b_l$ by $D_l$ for a second bound.
Consequently even towers with unboundedly many metrics per
mark but *some* active class of size at most $l$ at each
step have the exclusion of §4 with $b=b_l$ for adjoining
the slope. All the remaining radicals cost only quadratic
steps over it.

**Why a class gives an actual length relation.** For the
individual term use its own coordinate $x=\tan(\theta+\delta_i)$
and curve
\[
       y^2=(1+r_i^2 x^2)/(1+x^2),\qquad
       \eta_i=r_i^2\,dx/((1+x^2)y^3).
\]
The positive real branch has integral $B_i$ from $x=0$ to
the moving argument with the prescribed lift. Denote its
quarter period by $E_i$. This is a genus-one double cover
with two double poles of $\eta_i$, both residue-free by
oddness under $\iota:y\mapsto-y$. The real circle on the
positive sheet has period $2E_i$. Real parts of **all**
periods lie in $\mathbb Q E_i$: conjugation on the first
homology of this compact torus is an orientation-reversing
involution, so its fixed rational space is one-dimensional,
and the real circle gives a nonzero class. Small loops at
the poles have zero integral.

Use a separate generalized Jacobian for each term with origin
$(0,1)$, putting fixed lower limits on the known side. A
circle term can be included as a separate logarithm with
algebraic exponential determined by $t$. Let $\sigma$ fix
$F(t)$. Repeat the $H+\sigma H$ argument of §2 on this product.
The difference of the two algebraic endpoint tuples lies in
a subgroup killed on Lie algebras by the length form, with
zero coordinates for the known terms and the circle. Intersect
with the factors whose signs flip, setting all other coordinates
to zero. Some positive multiple of this difference belongs to
the identity component of that intersection. A logarithm inside
it has weighted integral zero. Any other choice of logarithms
changes the result only by periods, so
\[
             \sum_{i:\,\sigma y_i=-y_i} c_i B_i
                     \ \in\ \sum_{i:\,\sigma y_i=-y_i}
                                      \mathbb Q c_i E_i .       \tag{6}
\]
Indeed a path from the actual point to its flip goes back
to $(0,1)$, crosses to $(0,-1)$, then takes the flipped
original path. For the crossing go along the imaginary axis
to $x=i$ and return on the other sheet. The integral there
is purely imaginary, since $y$ is real on the segment and
$\eta_i$ is regular at its branch end. The real part of
the whole integral is therefore $-2B_i$. Invariant-form
periods in the generalized Jacobian give the same real-part
bound: the Abel map gives all compact homology periods, and
the affine kernel contributes zero (the torus periods are
generated by the small loops around the punctures, with their
one sum relation). This also follows by reducing the modulus
to quotient out the torus for residue-free forms.

The signs are the characters of a finite multiquadratic
group, with identical characters exactly for identical square
classes. On that group the indicator of a flip is
$(1-\chi)/2$. Multiply (6) by a chosen nontrivial character
and average. Orthogonality isolates its sum on the left.
On the right one may keep **all** the known periods with
rational multiples of the algebraic weights. This proves a
mark of type (1) on the selected class alone. Subtracting
all such marks from the original leaves the trivial class
and the optional circle. The periods used here have fixed
algebraic exponential, and no new algebraic field is needed.
If starting the submark at the original normal, its removed
initial lengths are known over the same data. This is an
existence statement about levels, with no proposed efficient
method for finding the rational period coefficients.

Apply §4 on that subcover. In a nontrivial class the joint
endpoint has degree exactly $2n$ over $F$, since all these
radicals generate one quadratic extension of $F(t)$. Each real
embedding of $F(t)$ has two real lifts by positivity. In the
trivial class the degree is $n$. This proves both bounds.

**Where the known positive construction applies.** Use
[Offset Ampleness Lemmas 1–2](../algebraic/Wall-Offset-Ampleness.md)
in the following form over the presented data field.
Given an input of degree $n$ and **$n+1$** distinct positive
quadratic forms in one square class at its slope, one can
draw the slope without finding a length relation. The class
itself can be nonsquare. For this assertion assume real
available coefficients in $F\subset P_{\rm Alg}$, normalize
$Q_i=(1,t)B_i(1,t)^t$ with positive definite $B_i$, and
require distinct forms up to scale. Use the given presentation
of $F(t)$ and isolator. Take positive representatives
$\rho_i^2=Q_i(t)/Q_1(t)$ in $F(t)$, by factoring quadratics
in the algebra and testing signs. Compute a nonzero vector
$(a_i)$ over $F$ annihilating the $n+1$ columns
\[
                 \frac{(B_i)_{21}+(B_i)_{22}t}{\rho_i}
                        \quad\text{in } F(t).
\]
The kernel exists by dimension. No evaluation at the
unknown real point is needed for the settings.

With $N(x)=(1,x)^t/\sqrt{1+x^2}$ draw
\[
 C(x)=\sum_i a_i\frac{B_i(1,x)^t}{\sqrt{Q_i(x)}}
\]
by §4's guarded offsets. Eigenvalue normalizations and a
large guard use at most elementary radicals and rational
choices. The second coordinate vanishes at $t$. Its derivative
is $\sum_i a_i\det(B_i)/Q_i(x)^{3/2}$, nonzero as a function
by private branch points. Thus a short rational window makes
the horizontal axis meet the last curve in the single point
$D=C(t)$, even if the velocity there is zero. Read it by
the intersection rules. On the guarded predecessor
$C+RN$ intersect the circle of radius $R$ centred at $D$.
If the distance were constant on a subarc its radius would
be normal to the regular predecessor, hence equal to
$\pm RN$. Near the target it must be $+RN$ by continuity,
forcing $C$ locally constant. Analyticity therefore isolates
the desired crossing. Subtract $D$ and take the coordinate
ratio to obtain $t$. One may shrink the original rational
window in advance by algebraic isolation. See also
[Nearby Poles §3](../algebraic/Wall-Nearby-Poles.md) and the
[intersection and offset constructors](../../Pptc/Defs.lean).
The endpoint is an isolated crossing. No characteristic
polynomial engine occurs here.

This older construction uses **ratios**. [Nearby Poles Theorem 1](../algebraic/Wall-Nearby-Poles.md)
has the better threshold $n-3$ for actual square values.
The difficulty left here is producing a sufficiently large
class from the given coefficients. The separation theorem
forces growth, roughly logarithmic for a single direct mark,
which falls short of the linear threshold.

## 7. Replay

[Exact checks](scripts/algebraic_length_bound.py) [exact],
Python standard library. The two Jacobi words are checked in
$\mathbb Q(\sqrt2,\sqrt5,\sqrt{17})$ with positive initial
radicals, $t=1/2$, $r=1/2$, before and after the sign flip
on $\sqrt5$. The even sum changes the relative rotation,
the odd sum preserves it, and both have nonzero error changing
sign. This tests the formulas only, since the control slope
is rational. The local pole orders for a noncircular summand
at a private zero, a common pole and infinity are $-2,2,0$.
The script checks simultaneous ramification and the differential
identity on a reducible correspondence on $y^2=x^3-x$.
The latter checks local algebra without requiring period
normalization. A separate check projects the flip indicators
for two independent signs, their product and a repeated class.
The real Lie group, global count and tower
arguments are paper proofs awaiting independent review.
