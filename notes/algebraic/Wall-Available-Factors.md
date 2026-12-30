# Forcing an available factor in the preliminary equation

2026-12-29 UTC · Codex · Fronts 4–5 · full $P$

## 0. Uniform questions and tests

The target of [Iterated preliminary §7](Wall-Iterated-Preliminary.md)
is a factor carrying an actual recoverable match. Can rational
preparation followed by a degree-at-most-ten scalar force
such a factor for **every** prescribed separable input with
a real root? Include arbitrary towers of these small steps
and a finite menu of fixed general weight lines or planes.
Test whether ramification of the input splitting field can
survive every allowed preparation and exceed every inertia
orbit on the normalized offset section. If so, the fixed
menu strategy fails uniformly, even though simple real
crossings exist. This test says nothing about all of $P$.

**Positive alternative.** Use the square root of $Q_1/Q_2$
already in the slope algebra of a homogeneous section.
Conceal it by a rational multiplier and translation. A
quadratic change of this generator cancels the square root.
To be an arithmetic success it must give a genuine isolated
root of the valid presentation equations, with available
settings recoverable from the prescribed coefficients.
Test for transverse recovery by varying the multiplier.
Give the weights freedom to impose high ramification at
chosen primes, so the examples can escape the fixed menu.
Also test whether the hidden square survives actual rational
duplication before the final quadratic change.

**Failure tests before computation.** Within one hour of
compute, test the full rank and the cancellation in the
quotient algebra of a certified rational totally real section.
If the square leaves a lower-degree map or a projective
tangency, the rank argument must be changed. Check the
endpoint support, separability and the inverse, and a
deliberately tangent control. Test the proposed local
contact order by exact jets, since many coincident roots
of a cleared product alone need not ramify. All checks
are for the uniform arguments, with no field census.

## 1. Results [proof-review]

Use the full product of [Projective offsets §§1–2](Wall-Projective-Offsets.md).
Take $k$ rational metrics $Q_i=(Y-p_i)^2+b_i$ with $b_i>0$
and $k$ weights $a_i$, up to common scale. A signed section
is given by
\[
           H=\sum_i a_i (Y-p_i)/w_i=0,\qquad w_i^2=Q_i.
\]
The cleared product $G$ over sign choices modulo simultaneous
reversal has degree $N=k2^{k-1}$ on the good open. Use simple
products, nonzero weights, full degree and roots avoiding
the centres and branches.

**Negative answer for fixed families.** For each $n\ge11$
fix any finite list of general rational weight lines or
planes on general fixed rational metrics, $k\ge5$. There
exist infinitely many monic totally real rational $S_n$
inputs for which **no** preparation over a tower from
$\mathbb Q$ of degree
at most ten per step can give a recoverable match on any
of these families. This includes factors through degree
ten at the end of (2) or (3) of
[Iterated preliminary](Wall-Iterated-Preliminary.md), for
every depth and every rational preparation. In fact one
may also use arbitrarily many earlier sections from the
list, even adjoining all their roots. The proof in §2 is
local, with the exceptional primes fixed before the input.
It does not allow arbitrary radicals or other unrestricted
$P$ steps.

**Positive construction outside any fixed list.** Fix a
duplication depth $j\ge0$. For all sufficiently large $k$
there is an explicit family of degree $n=N$ rational inputs
with an **available linear factor** of the scalar equation
for valid presentations. It has totally real examples with
full group $S_n$ and successively disjoint splitting fields.
The parameters can be chosen so that **the same inputs**
are excluded by the preceding negative answer for any
preassigned finite list of the indicated general families.
In fact the new rational plane
and the metrics can be fixed **before seeing the list**.
The plane passes through a weight point with order-eleven
contact at infinity. The numerical bounds for the proof
are in §5, with $k\ge11$ for this escape.

* At depth zero the target is exactly the equal-degree
  inverse presentation of [Inverse hypersurface](Wall-Offset-Inverse-Hypersurface.md),
  now on a specially chosen plane.
  A rational quadratic change suffices.
* With positive depth the preliminary is the same rational
  duplication as before. We move two coefficients from
  denominator to numerator in the target map, keeping
  the count of one missing condition. This compensates
  for the degree divisibility of the squared iterate.
* The scalar equation is obtained by eliminating the
  regular isolated presentations. We prove a transverse
  match with rational settings. We do not assume the
  unsaturated implicit equation is smooth there, or count
  roots arising only from the boundary.

The new families have special arithmetic structure. The
test for an input uses its coefficients and the specified
metric and plane data. It does not require prior access
to a root of the input or to the weight point. We have
no construction putting **every** prescribed input into
these families. The obstruction explains why unrestricted
rational changes alone on the original fixed pencil cannot
always produce a small factor.

## 2. Why the fixed list can miss every small factor [proof-review]

On the smooth projective curve $D$ of
[Projective offsets §5](Wall-Projective-Offsets.md), quotient
of the simultaneous square-root cover by common reversal,
consider the base-point-free projective row
$[(Y-p_i)/w_i]_i$. A weight hyperplane cuts a divisor of
degree $N$. We count contact on **this curve**, since the
cleared polynomial can have coincidences of ordinates that
say nothing about inertia.

**Contact bound.** All sections of a general projective
weight line have multiplicities at most two. For a general
projective weight plane the bound is three. Here is a jet
check, including the exceptional points of the row map.

1. At finite nonbranch points, the value and first two
   derivatives have rank three everywhere for general
   metrics. Given a putative relation $[A:B:C]$ at $Y$,
   each coordinate would satisfy, with $r=Y-p$,
   \[
        A r(r^2+b)^2+B b(r^2+b)-3Cbr=0.
   \]
   This is a nonzero polynomial in its own metric parameters.
   There are only three moving parameters, fewer than $k$.
   The first four jets have rank four away from finitely
   many points, by the characteristic-zero Wronskian
   criterion on four independent coordinates. Independence
   follows by flipping individual square roots upstairs.
2. At infinity the rows in coordinate $u=1/Y$ have entries
   $\epsilon_i(1-b_i u^2/2-p_i b_i u^3+O(u^4))$.
   Thus the first three and first four jets have ranks
   two and three for general metrics. At a branch of $Q_i$
   take $u=w_i$ and divide the row by its $i$th entry.
   The other entries are $u$ times units analytic in $u^2$.
   The leading and cubic coefficient vectors are independent
   generically. Indeed for two other indices the difference
   of the ratios of cubic to leading coefficient is a nonzero
   common factor times the difference of
   $b_l/((Y-p_l)Q_l)$ at the branch. These values can
   be varied independently. There are finitely many branches.
3. Vanishing to order at least three therefore costs at
   least two conditions on weights after allowing the point
   to move. Order at least four costs at least three.
   These are closed incidences by properness. A general
   line or plane avoids the corresponding locus.

**Uniformity over local extensions.** Outside finitely many
rational primes the smooth projective curve, the linear
system and the fixed line or plane have good models with
the same multiplicity bound over the algebraic residue
field. Indeed spread out the smooth curve and the
base-point-free sections over a localization of the
integers. The locus where a section vanishes to excessive
order is closed by the relative jet equations and proper
over the base. Its generic fibre is empty, so its image
is finite. This includes the possibility of a section
vanishing identically after reduction.

Fix such a good prime $p$ and **any** finite extension
$E/\mathbb Q_p$. Normalize projective parameters integrally
with at least one unit. Inertia over $E$ preserves the
reduction of every marked point. At a residue point of
multiplicity $e$ at most $e$ generic zeros can reduce
there. After an unramified extension defining the residue
point, a local parameter on the smooth model gives a
power series integral on the open disk whose first unit
coefficient is in degree $e$. Weierstrass preparation
gives the assertion. Thus every inertia orbit has size
at most two or three. Its faithful action on all the
points of the splitting field embeds in a product of
groups of degree at most three. Only 2 and 3 can divide
the ramification index. The same bound on prime divisors
holds on passing to abscissae. For a related one-parameter
specialization theorem see [Legrand §2](https://arxiv.org/abs/1310.2189).
The disk argument handles planes and changing local bases.

**Exclusion.** Choose $p>n$ outside the finite union of
exceptional sets. Require a local degree-eleven Eisenstein
block and $n-11$ other distinct unramified linear factors.
For example take a sufficiently small coefficient neighborhood
of $(X^{11}-p)\prod_{i=1}^{n-11}(X-i)$ over $\mathbb Q_p$.
The blocks persist by coprime Hensel lifting. The splitting
field has ramification index divisible by 11. This condition
is compatible with a real open of totally real polynomials
and full group $S_n$ by
[Hilbert irreducibility and weak approximation](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=43)
for the generic monic polynomial.

In any tower in §1, every local ramification index still
has prime divisors at most seven, by multiplicativity.
A final recoverable match gives all the original roots
in the compositum with the section splitting field, by
the inverse change. That last extension introduces only
2 and 3 in the local index, a contradiction. This also
works if all preliminary functions and weights depend
on the input. The **families** must have been fixed.
For the exclusion it is essential that the claimed small
root actually carries the settings and inverse. A small
factor with a hidden further extension is no such match.

## 3. Preparing a rational factor by cancelling one square [proof-review]

Now take the complete offset section $n=N$ with rational
data. Use $y=Y\bmod G$ in the étale algebra. Write
$S=w_1/w_2$ at the sign row vanishing at each slope. This
is unambiguous and **rational in the algebra**, since
\[
     S=\frac{(y-p_1)G_{a_2}(y)}{(y-p_2)G_{a_1}(y)},\qquad
                        S^2=Q_1(y)/Q_2(y).
\]
Differentiate the product at its single vanishing factor,
as in [Projective offsets §2](Wall-Projective-Offsets.md).
The denominators are units on the good open. No individual
square root needs to belong to the algebra.

Let $j$ be the depth and $m=4^j$. Use
\[
 \begin{array}{c|c|c|c|c}
 &\deg U&\deg V& d_A&d_B\\ \hline
 j=0&n/4-2&n/4-2&n/2-2&n/2-2\\
 j\ge1&n/(4m)-1&n/(4m)-3&n/2&n/2-4 .
 \end{array}                                                       \tag{1}
\]
Take $k$ large enough for the second row to be integral
when used. Choose general rational $U,V$ of these degrees.
Form the **input** as the characteristic polynomial of
\[
                  x=S\, U(y)/V(y) .
\]
An arbitrary rational affine disguise of $x$ is allowed
by undoing it in the preliminary. Put
\[
      D(u)=\frac{(u^2-1)^2}{4u(u^2+1)},\quad
      w=D^{\circ j}(x),\quad t=c+w,\quad c\in\mathbb Q^\times.
\]
For the squared value start with $A_0=Q_1U^2,\ B_0=Q_2V^2$.
Iterate the polynomial pair $j$ times by
\[
           (A,B)\longmapsto ((A-B)^4,16AB(A+B)^2).                \tag{2}
\]
The resulting $A_j/B_j$ is exactly $w^2$ at the slopes.
The two homogeneous polynomials in (2) have no common
projective zero. In positive depth the initial numerator
degree exceeds the denominator degree by four. This
difference persists while the larger degree quadruples,
giving exactly (1). In either row the resulting pair is
coprime for general $U,V$.

The coefficient to be found is
\[
     \lambda_*=-1/(2c),\qquad
     z=t+\lambda_*t^2=\frac{c^2-w^2}{2c}
      =\frac{c^2B_j(y)-A_j(y)}{2cB_j(y)} .                         \tag{3}
\]
Thus $z=R(y)$ with numerator and denominator of the stated
degrees, excluding an accidental leading cancellation.
For general choices $x,w,t,z$ are defined and separate
all slots. Indeed $U$ can take arbitrary values on any
two distinct slots and all the relevant maps are
nonconstant. These are finitely many open requirements.

The identity (3) alone is insufficient. If $t$ already
varied in a low-degree space of rational functions of $y$,
the entire quadratic path might stay in the family. We
show that even with the weight point unknown in a rational
projective plane, the full system has an isolated simple
solution. There are $d_A+d_B+1=n-3$ parameters of $R$
modulo scale, two weights and the one quadratic coefficient.
This also proves that the target has dimension $n-1$
in monic coefficient space.

## 4. A test for independence after taking powers [proof-review]

We give the linear algebra needed for the restricted
family (2). Write $E_h$ for binary forms of degree $h$
over $\mathbb C$, or polynomials through degree $h$ after
dehomogenizing. Let $\mathcal L:E_{Lh}\to\mathbb C^9$ be
linear, $L\ge2$, and put $B_*=4L(L-1)$. Suppose
$h\ge B_*+8$.

**Lemma.** If $r\mapsto\mathcal L(r^L)$ is not dominant,
there exist a nonzero functional $\eta$ on $\mathbb C^9$
and a nonzero binary form $B$ of degree $b\le B_*$ with
\[
                      \eta\mathcal L(B E_{Lh-b})=0.                \tag{4}
\]

*Proof.* Write $F=\eta\mathcal L$. Non-dominance gives a
projective $\eta$ annihilating the differential at every
general $r$. The incidence $F(r^{L-1}E_h)=0$ therefore
has a component dominating $E_h$. Since $\eta$ has at most
eight parameters, for some fixed $\eta$ there is an
irreducible subvariety of codimension at most eight on
which these identities hold. Take a smooth general point
$r$ of that subvariety, with tangent subspace $T\subset E_h$.
Write $T=C T_0$ with $C$ a greatest common factor of degree
$e\le8$ and $T_0$ without base points.

We use $T_0 E_s=E_{h-e+s}$ for $s\ge8$, with products
denoting linear spans. To see this, a subspace $U$ of
binary forms of dimension $b'$ has
$\dim(E_1 U)\ge b'+1$ by leading monomials. Equality forces
$U$ to be a multiple of $E_{b'-1}$. In fact the space of
forms whose products by both variables belong to $U$ then
has dimension $b'-1$, by the kernel of the two-variable
multiplication map. Multiply that space by $E_1$ to get
all of $U$ and induct from $b'=1$. A proper base-point-free
subspace thus loses at least one unit of codimension at
each multiplication until full. The initial codimension
of $T_0$ is at most eight.

Put $c_s=s(s+1)/2$. We claim, for $0\le s\le L-1$,
\[
             F(r^{L-1-s} C^{c_s} E_{(s+1)h-e c_s})=0 .
\]
The initial case is the defining identity. Differentiate
that identity $s$ times in smooth local coordinates in
arbitrary tangent directions, choosing its last test
argument in $C^{c_{s-1}}E_{h-e c_{s-1}}$ and **holding
it fixed**. A term differentiating only $i<s$ of the
$L-1$ factors vanishes by the earlier identity at $i$,
since its other factors have the right total degree and
contain $C^{c_i}$. The remaining term has nonzero coefficient
and uses $s$ first derivatives. Its span contains
\[
       r^{L-1-s} T^s C^{c_{s-1}} E_{h-e c_{s-1}}
          =r^{L-1-s} C^{c_s}E_{(s+1)h-e c_s}
\]
by successive multiplications with $T_0$. The starting
degree is at least eight by the bound on $h$. Taking
$s=L-1$ proves (4) with $B=C^{c_{L-1}}$. $\square$

## 5. Why the scalar really is isolated [proof-review]

In (1) put
\[
    h=\deg V,\qquad L=4m,\qquad K_0=n-Lh
       =\begin{cases}8&j=0,\\12m&j\ge1.\end{cases}
\]
Sufficient bounds, in addition to integrality, are
\[
     k\ge10,\quad h\ge B_*+8,\quad
         (k-4)2^{k-5}>K_0-2+B_* .                              \tag{5}
\]
They hold for all sufficiently large $k$ at any fixed
depth. These bounds are used only to prove generic rank.

**The three remaining columns.** Let $A,B$ be the final
numerator and denominator in (3), $W=A'B-AB'$, and let
$g_1,g_2$ be the slope velocities for two weight directions.
Multiplying the output differential by $B(y)^2$, the
ordinary rational map columns span $E_{n-4}(y)$. Indeed
$\delta A B-A\delta B$ has this degree bound and its
only kernel is common scaling by coprimality and exact
degrees, also when the degree bounds differ. The other
columns up to sign and nonzero scale are
\[
                    W g_1,\quad W g_2,\quad B^2 w .                \tag{6}
\]
For the last, expand $t^2=c^2+2cw+w^2$. The first and
last terms multiplied by $B^2$ are in the rational-map
span since $w^2=c^2-2cR$. Here $\deg B\le\deg A$.

Normalize $G$ to be monic. Three independent tests killing
$E_{n-4}(y)$ are
\[
             \mu_l(v)=\sum_i y_i^l v_i/G'(y_i),
                                \qquad l=0,1,2 .
\]
This follows from polynomial interpolation. It suffices
to show the resulting three-by-three determinant on (6)
is nonzero generically.

**Common multiplier test.** To prove this polynomial
nonvanishing, specialize $U=V=r$ through degree $h$.
This is only a test of the determinant of moments, with
the rational-map span already represented by its monomial
basis. The specialized pair need not be coprime. At this
test point $w=w_0=D^{\circ j}(S)$ and both final forms
are multiplied by $r^{2m}$ relative to $U=V=1$. Thus
each column in (6) is multiplied by $r^L$, since the
derivatives of the common factor cancel. Write
\[
           v_1=W_0 g_1,\quad v_2=W_0 g_2,\quad v_3=B_0^{*2} w_0
\]
for the baseline columns, with $B_0^*$ the **final**
denominator at $U=V=1$. Apply §4 to the nine linear
entries $\mu_l(v_i\,\cdot)$ on $E_{Lh}$.

Failure of dominance would give a nonzero polynomial $C$
of degree at most $b\le B_*$ and polynomials $P_i$ of
degree at most two, not all zero, for which
\[
           C(y)\sum_{i=1}^3 P_i(y)v_i=J(y),\qquad
                           \deg J\le K_0-2+b .                     \tag{7}
\]
Indeed the annihilator of powers through $Lh-b$ under
the pairing with weights $1/G'$ is precisely the evaluation
space through $n-2-Lh+b$. This uses the degree bound and
dimension, with no assumption about which slots might be
zeros of $C$.

**Independence by leaving four weights small.** We exclude
even a linear relation in (7) with three arbitrary
multipliers of degree through $B_*+2$ and a free polynomial
through $K_0-2+B_*$. Choose the weight directions $e_3,e_4$.
Let weights 1 through 4 tend to zero with the others
general and nonzero. The remaining $k-4$ active terms
have $(k-4)2^{k-5}$ distinct finite simple slopes, by
[Projective offsets §5](Wall-Projective-Offsets.md). Take
general inactive metrics. Each active slope avoids their
centres and branches, the poles and zeros of $w_0,B_0^*$,
and the zeros of $W_0$. The last condition is possible
since the baseline squared rational map is nonconstant
and one may translate the active slopes away from any
fixed finite set.

Fix one signed lift of each active slope. For each of the
16 choices of the four other signs there is a nearby
analytic solution, since the active derivative $H'$ is
nonzero. They are distinct after a general perturbation
by the nonzero linear responses to the four weights.
At the limit, on this set of 16 labels the constant
column and $v_1,v_2,v_3$ are nonzero multiples respectively
of the four characters
\[
                      1,\quad\epsilon_3,\quad\epsilon_4,\quad
                                    \epsilon_1\epsilon_2 .
\]
Indeed $g_1,g_2$ are the negatives of the corresponding
signed summands without weights divided by $H'$, and $D$
is odd. The baseline $W_0,B_0^*$ depend only on the
squared ratio. Thus each of the four polynomial multipliers
would vanish at every active slope. There are more active
slopes than the degree bounds by (5), so they are all
zero. Equivalently a full column minor at the limit stays
nonzero nearby. This argument takes the limit of the
**evaluation columns in (7)**, avoiding division by the
derivative of a colliding full product.

The absence of (7) proves dominance onto the nine entries
by §4. In particular the three-by-three determinant is
nonzero for some $r$, hence for general $U,V$ of the
required degrees. Returning to the coprime open proves full
rank $n$ with the quadratic column, and rank $n-1$ without
it. This is open in the metrics, weights and plane directions.
The passage to monic outputs preserves rank on distinct
slots. The argument proves isolation even at special
outputs where the earlier generic uniqueness theorem alone
would not justify recovery.

## 6. Recovering a factor from the supplied coefficients [proof-review]

Given the prepared monic polynomial $f_t$ of $t$ and the
specified family, write $K_t=\mathbb Q[T]/f_t$. It may
be obtained from the original input by the indicated
rational preparation and a characteristic polynomial.
One may also start with $f_t$ directly, with **no value
of $c$ supplied**. In $K_t$ impose
\[
            G_a(h)=0,\qquad
            A(h)=(T+\lambda T^2)B(h).                            \tag{8}
\]
Here $h$ has $n$ coefficients, $a$ is a point of the
specified plane, and $(A,B)$ have the bounds (1) up
to one common scale. Use affine charts. There are $2n$
equations in $2n$ unknowns, including $\lambda$. Require
the good product, coprime maps of the indicated degrees,
invertible $B(h)$ and distinct slots for $h$ and
$T+\lambda T^2$. Invert also the Jacobian determinant.
Over the split algebra the first $n$ equations eliminate
the marked slopes locally by simplicity, and the rest
have exactly the rank tested in §5.

The resulting systems are zero-dimensional and reduced,
since every surviving point is isolated and nonsingular.
Their combined squarefree eliminant in $\lambda$ has
the linear factor $2c\lambda+1$ up to scalars, by §3.
In fact the **whole tuple** giving (3) is rational.
The weight point and the rational map were rational
already. The matching $h$ is rational by inversion of
the power basis of $t$ in $\mathbb Q[Y]/G$. Thus one
can factor the finite systems and retain rational tuples,
testing (8) by arithmetic in $K_t$. This does not rely
on generic uniqueness at the special square-ratio images.
It is a finite coefficient procedure, with no efficiency
claim for unrestricted elimination. If only the original
input is given, one may also enumerate rational preparation
settings and rational metric and plane data. Termination
is guaranteed here only on the stated family.

**Smaller calculation given a trial section.** At a
specified weight point and candidate embedding write
$t$ in the slope algebra. Let $M,L$ be the matrices
taking $B$ through degree $d_B$ to coefficients above
$d_A$ of $tB,t^2B\bmod G$. Then
\[
                           (M+\lambda L)B=0 .                     \tag{9}
\]
The two extra rows beyond a square matrix provide a
consistency check. If $M$ has full column rank, invert
any full square minor to get a left inverse $M^-$.
Each nonzero candidate has $1/\lambda$ an eigenvalue
of $-M^-L$. Test the full rectangular kernel and all
open conditions. Without the rank assumption one can
use maximal minors and (8).

**Reading the roots.** For a rational tuple $\chi_h=G$
after monic normalization. Express $T$ in $h$ by linear
algebra. If the preliminary was applied to the supplied
input, also express the original generator in $t$.
For each real matched slope the relevant signs kill
the first coordinate of the offset sum. Use a cropped
lower guard circle, the affine pullbacks, signed offsets,
vertical cut and second circle from
[Projective offsets §2](Wall-Projective-Offsets.md)
under [the actual rules](../../Pptc/Defs.lean).
Evaluate the two inverses by field operations on the
slope reading. This gives every real input root in
$P_{\rm Alg}$. It uses no unrestricted graph or
polynomial-root operation and gives no claim for $M,M_8$.

## 7. Forcing the new family to escape the fixed list [proof-review]

Take $k\ge11$ satisfying (5) and integrality. At the
all-positive point over infinity put $u=1/Y$ and use
the rational series
\[
               v_i(u)=\frac{1-p_i u}
                     {\sqrt{(1-p_i u)^2+b_i u^2}} .
\]
The coefficient of $u$ is zero. The eleven rows in orders
$0,2,3,\ldots,11$ have full rank for general metrics,
already on the first eleven columns. Take $p_i=i,b_i=i^2$.
The [jet replay](scripts/WALL_available_factors.py) proves
the square minor is nonzero and the weights producing jet
$u^{11}$ are all nonzero. Thus for general rational metrics
we can solve those eleven rational equations for a weight
point $a^*$ with all coordinates nonzero. For $k>11$
choose the other weights generally, using the solution
with extra weights zero to guarantee the first eleven
are still nonzero.

**Keeping the determinant.** We restrict to planes through
$a^*$. At a general point $a$ of the prospective plane,
take directions $e_3,a^*$ in the proof of §5. In the
four-inactive-weight limit, the second velocity now has
a nonzero $\epsilon_4$ component since $a^*_4\ne0$,
as well as possibly a constant term and the other
single-sign components. The first velocity still has
just $\epsilon_3$. The fourth column still has just
$\epsilon_1\epsilon_2$. Extracting first the $\epsilon_4$
coefficient and then the others proves the same independence.
The rank proof therefore holds on a general plane through
$a^*$ at its general weight point. More explicitly the
nonvanishing is open on the incidence of planes and
their marked points, so its image contains a dense open
of the plane parameter space.

**Keeping the group.** The ordering cover of the good
weight open is geometrically irreducible by
[Projective offsets §5](Wall-Projective-Offsets.md).
Project the open from $a^*$, which is outside it by the
vanishing leading coefficient. On composing the ordering
cover with this projection, every nonempty fibre has
dimension one. It is finite étale over an open of a
line through $a^*$. Apply
[Poonen–Slavov, Theorem 1.5](https://arxiv.org/pdf/2001.08672#page=2)
to cut by general hyperplanes of the projected space,
equivalently hyperplanes containing $a^*$ in weight
space. Repeat down to a plane. Even at the last cut,
the projected space is a projective plane and the bad
hyperplane locus has dimension at most one. Thus the
whole ordering cover stays geometrically irreducible
and the geometric group remains $S_n$.

Choose the rational metrics generally in the totally
real region of [Projective offsets §5](Wall-Projective-Offsets.md).
Planes through $a^*$ meeting its real open of good weight
points form a nonempty Euclidean open, so impose this
along with both generic conclusions. Fix one rational
such plane. All these choices can be made before the
old list is specified.

**A fresh prime.** On the new plane pick a rational
direction $d$ with $\sum d_i\ne0$. Given the finite old
list in degree $n$, choose a sufficiently large prime $p$
outside the exceptional sets of §2 for that list. Exclude
bad denominators, 2 and primes dividing the sum.
At $a^*+p d$, and throughout a sufficiently small
$p$-adic neighborhood in the plane, the constant term
of $\sum a_i v_i(u)$ has valuation one, coefficients
through degree ten reduce to zero and degree eleven
is a unit. All series are integral. Weierstrass
preparation on the residue disk gives an Eisenstein
factor of degree eleven. Its roots are nonzero, and
their reciprocals are genuine slopes on the chosen
branches. The splitting field has ramification index
divisible by eleven.

Now specialize the weight point in both neighborhoods
using [Hilbert irreducibility with approximation](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=43).
Preserve the degree of the splitting field, also over
any previously obtained finite Galois compositum. The
generic splitting field is regular since the geometric
group is already $S_n$. This gives successive disjointness.
Choose rational $U,V,c$ on the remaining good open.
Because all transformations separate the slots, the
input is totally real with the same $S_n$ splitting
field and the same local obstruction to the old list.
The plane deliberately violates the contact bound of
§2 in characteristic zero. The weight point used for
each actual reading has a simple section. The exceptional
contact is used only to choose the plane and to guide
the arithmetic specialization near it.

## 8. Verification and scope

[Replay](scripts/WALL_available_factors.py) with python-flint
and SymPy from the repository root

~~~text
python notes/algebraic/scripts/WALL_available_factors.py
~~~

**[Exact]** The eleven-by-eleven minor and the rational
weights giving order exactly eleven are checked using the
coefficients of $(1-z)/\sqrt{1-2z+2z^2}$ in §7.
Separately the small section from the
[degree-192 certificate](scripts/WALL_projective_real.json)
has six metrics. The analogous rank test uses a plane
through an order-six point at infinity with the other
direction $e_3$. This small plane checks the factor
construction only. It cannot certify the order-eleven
separation.

**[Exact mod p]** Work at 3643, where the degree-192
product is irreducible. Use the full weight derivatives
to compute $S$ and the two slope velocities. Test (1)
through (3) with $c=3$. The prepared polynomial, degree
bounds, and a nine-point grid in the plane go to the
decoder. It receives neither $c$ nor a choice of matching.
It filters the grid for irreducible sections, computes
one embedding by a finite-field trace and then tests
all powers of Frobenius using (9). A full-degree
irreducible input cannot match a reducible section of
the same degree. A loss of column rank of $M$ would
fail this implementation of the test.

| Depth | Map degrees | Rank before / after quadratic | Recovered $1/\lambda$ |
| ---: | --- | --- | ---: |
| 0 | 94, 94 | 191 / 192 | $-6$ |
| 1 | 96, 92 | 191 / 192 | $-6$ |
| 2 | 96, 92 | 191 / 192 | $-6$ |

At each depth one grid entry survives the first filter
and exactly one of the 192 embeddings yields a linear
factor over the residue field. The affine direction leaves
rank 191. All four characteristic polynomials for $x,t,z,y$
have support $0,\ldots,192$. Both inverses $x\mapsto y$
and $z\mapsto y$ have degree 191. The nonvanishings lift
to characteristic zero for the rational data defined by
the formulas in the script. The rational factor itself
comes from identity (3). Uniqueness in the finite test
does not imply global uniqueness. The small examples
are below (5) and use their own rank certificate.

## 9. A solvable preparation for arbitrary inputs [proof-review]

The fixed-list obstruction has a concrete workaround
if one only asks to remove the local obstacle. In fact
one can obtain compatible simple **local** factors for
a common preparation at a prescribed finite set of large
primes, as well as at the real place. Here we allow a
general polynomial change inside the given input algebra.

Let $f$ be any monic rational separable polynomial of
degree $n$ and put $m=\operatorname{lcm}(1,\ldots,n)$.
Clear denominators by rescaling the generator to give
a monic integral polynomial. Let $s$ be the product of
the distinct primes $p>n$ dividing its discriminant,
with empty product one. Adjoin the single real number
\[
                              \alpha=s^{1/m}.
\]
Over $\mathbb Q(\alpha)$ the splitting field of $f$
is unramified at **every** place above a prime $p>n$.
Indeed its inertia over $\mathbb Q_p$ is tame since
$p\nmid n!$, hence cyclic of order dividing $m$. At
$p\mid s$ the radical is Eisenstein of degree $m$.
[Abhyankar's lemma](https://stacks.math.columbia.edu/tag/0BRM)
removes all of this ramification. At the other primes
in the range unramifiedness persists under base change.
The number $\alpha$ is in $L$ and hence available in
$P$ by [RealRoots](../../Pptc/Algebraic/Solvable/RealRoots.lean)
[Lean]. This does not require computing the inertia groups.

**Simultaneous local factors.** Fix a good smooth algebraic
target of the original [fixed pencil](Wall-Iterated-Preliminary.md)
with the signature of $f$, and a transverse quadratic
preimage $t^*$ with rational $\lambda_0$ as in its §4.
Such a template depends on $n$ and the signature only.
The opens and the regularity tests are algebraic over
the rationals, so the real choices there may be taken
real algebraic, with complex algebraic conjugate pairs.
Let $E$ be a finite Galois field containing all template
coordinates. Here $E$ is used for a degree bound and for
the existence proof. We never assume it available in $P$.

Take any finite set $\Sigma$ of primes $p>n$ unramified
in $E$. In particular one can include all the large
discriminant primes except those in the fixed exceptional
set of the template. Set $M_0=m[E:\mathbb Q]$ and adjoin
also the real cyclotomic number
\[
        2\cos(2\pi/B),\qquad
        B=\operatorname{lcm}_{p\in\Sigma}(p^{2M_0}-1)
\]
when $\Sigma$ is nonempty. Write $F$ for the resulting
real solvable number field with $\alpha$. At every place
over each $p\in\Sigma$ the completion contains the
unramified extension of $\mathbb Q_p$ of degree $2M_0$.
Indeed on roots of unity of order $p^{2M_0}-1$ the
[Frobenius action](https://math.berkeley.edu/~apaulin/NumberTheoryNotes.pdf#page=37)
is raising to $p$. On the cosine subfield the residue
degree is the order of $p$ modulo that integer up to
sign, since only inversion fixes the sum of a primitive
root and its inverse besides the identity. This is $2M_0$ because even
$p^{2M_0-1}+1<p^{2M_0}-1$. The template splits there.
So does $f$, since after adjoining $\alpha$ its local
splitting group is cyclic of order dividing $m$ and
the initial radical extension at a prime of $s$ is
totally ramified. At the other primes the original local
splitting field was already unramified of degree dividing
$m$.

Consequently in each of these completions the template
$t^*$ can be placed in the split input algebra in any
ordering. At the chosen real place use the compatible
ordering of real slots and conjugate pairs. The local
implicit function theorem preserves a simple root near
$\lambda_0$ and the valid recovery open when the input
element is perturbed. By weak approximation on its $n$
coefficients, there is **one** $t=h(X)\bmod f$ over $F$,
$\deg h<n$, giving such a factor at every listed place.
The distinct-slot tests give the inverse power basis.
This statement concerns the one scalar polynomial
$\Phi(\chi_{t+\lambda t^2})$ over $F$, with the different
local roots allowed to differ. It neither gives a global
linear factor nor restricts $h$ to a duplication orbit.

The unresolved step is to force a global available match
for arbitrary inputs after a permitted preparation. Local
splitting, even with this common choice of $h$, gives no
such implication. The paper proofs await independent review.
