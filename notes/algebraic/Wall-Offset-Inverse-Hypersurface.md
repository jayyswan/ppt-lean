# Recovering an unknown rational function of offset slopes

2026-12-29 UTC · Codex · full $P$ · Fronts 4–5

## 0. Uniform mechanism and tests

The direct hypersurface in [Offset hypersurface §§2–3](Wall-Offset-Hypersurface.md)
uses $y_i=h(x_i)$ to land in an offset family. It has no
density assertion for rational inputs. Try going in the other
direction with **both** the rational map and the weights unknown.
Start with a monic degree-$n$ polynomial with roots $x_i$.
Recover $x_i=A(y_i)/B(y_i)$, where the $y_i$ are a selection of
offset slopes, and $(A,B)$ have degree at most $d$. For a
$q$-parameter projective family of weights test the last
dimension before dominance,
\[
                         n=2d+q+2 .
\]
The target is one equation on the input and a rational inverse
from coefficients. Require a Zariski-dense supply of rational
totally real full-symmetric inputs in unbounded degrees.

**Failure tests.** A loss of rank modulo the rational-map
motions would prevent a hypersurface. A second presentation
would force two spaces of polynomial evaluations divided by
the respective denominators to have high intersection. Vary
the numerator with the denominator fixed, and try to bound
the variation of the second denominator using the common
normal. If that fails the second map may have too many choices.
If the intersection is large, test whether it forces a
fractional linear match on enough slots to fix the parameters.
A residual ambiguity permuting a few slots would also invalidate
coefficient recovery.

**Exact check within one hour.** Use the previously certified
192-root example and a two-parameter weight family. Test the
rank modulo the input polynomial, the common normal formula,
the intersection test with deliberately changed slots, and
the two-way change with a dense unknown rational function of
degree 94. Verify the endpoint and the degree of the original
input. These checks are for the proof, not a search over fields.
Do not assume that the implicit hypersurface equation of this
size has been computed.

## 1. Result [proof-review]

For odd $n\ge37$ put $q=1$ and for even $n\ge72$ put $q=2$,
and write $d=(n-q-2)/2$. Take the least $k\ge6$ with
$N=k2^{k-1}\ge n$. Fix general rational centres, squared heights
and a general rational projective $q$-plane of weights for the
homogeneous product of [Projective offsets §1](Wall-Projective-Offsets.md).
The choices can be made with positive heights and a real open
set of totally real simple sections. Only the point on the
weight plane is left variable.

**Theorem.** The monic degree-$n$ polynomials with roots
\[
             x_i=R(y_i),\qquad R=A/B,\quad \deg R=d,             \tag{1}
\]
where $y_i$ are distinct slopes from one such section, fill
a dense open of a hypersurface in the $n$ coefficients.
The weight point, the rational function $R$ and the matching
between the input and the selected slopes are unique at a
general point. They descend to the input field, with the
matching understood as a map of finite algebras. A real input
therefore gives available real weights and a real rational
function if its coefficients are in $P$. Every real root
can then be acquired by the offsets of
[Projective offsets §2](Wall-Projective-Offsets.md) followed
by field operations. For algebraic inputs this gives membership
in $P_{\mathrm{Alg}}$. The statement uses the full toolkit.

When $n=N$ the hypersurface contains a Zariski-dense set of
rational totally real $S_N$ inputs. The ordinary splitting
fields can be made successively linearly disjoint. This is
where using the rational function in direction (1) matters.
For the other degrees the geometric statement concerns the
locus over an algebraic closure and its real open parts. It
does not predict rational factors of a prescribed size.

The count at $n=N=192$ is illustrative. The rational function
has 189 parameters after removing common scale. Two more
choose the weights. The resulting 191-dimensional family
has rational inputs supplied directly by varying the parameters.
The inverse is generic on the hypersurface, not on all
192-dimensional input space.

## 2. A criterion for a moving configuration [proof-review]

Work over algebraically closed constants of characteristic zero.
Let $y$ range in an irreducible ordered family of dimension $q$
of distinct finite slots. The argument allows a finite list of
such families, including reordered ones. Write
$E_j(y)=\langle {\bf1},y,\ldots,y^j\rangle$ coordinatewise.
Assume
\[
       q\ge1,\qquad n=2d+q+2,\qquad d\ge17q .
\]
Use two hypotheses at general configurations.

* The tangent space of the family modulo $E_2(y)$ has rank $q$.
* For fixed general $y$, there are only finitely many general
  configurations $z$ agreeing with $y$ up to a fractional
  linear map on any specified $n-6q$ slots. On **all** slots
  the only such agreement is $z=y$ with the same parameters.

The second hypothesis compares the ordered lists, so an unknown
reordering is included. Under these assumptions (1) has a
generically unique presentation and image dimension $n-1$.

### 2.1 Tangent rank

Varying $A,B$ of degree at most $d$, coprime and of maximum
degree $d$, moves the $x_i$ by $E_{2d}(y)/B(y)^2$. Indeed
$\dot A B-A\dot B$ ranges over all polynomials through degree
$2d$ since the only kernel is simultaneous scaling.
Set $W=A'B-AB'$. The extra tangent columns, after multiplying
all rows by $B(y)^2$, are $W(y)\dot y$.

The polynomials $W$ are dense in the space through degree
$2d-2$. At $A=Y^d,B=1$, varying $A$ gives the monomials
through $d-1$ and varying $B$ by $Y^j$ adds
$(d-j)Y^{d-1+j}$ for $0\le j<d$. Choose $q+4$ slots where
the first rank hypothesis holds, including a full minor on
$q+3$ slots. Let $W$ vanish precisely on the remaining
$2d-2$ slots. A polynomial of degree at most $2d$ matching
$W(y)\dot y$ must be a multiple of $W$ by a quadratic.
The choice of slots forces $\dot y=0$. The same rank holds
for general $A,B$. This gives dimension $2d+1+q=n-1$,
so after removing scale the presentation map is generically
finite. Lower-degree maps and exceptional proper subfamilies
can be discarded by dimension. A competing presentation at
a general input thus gives the same tangent hyperplane.

### 2.2 How the normal restricts the other denominator

Use ordinary dot products on the ordered slots. Put
$G_y(Y)=\prod_i(Y-y_i)$ and similarly $G_z$. If
$x_i=A(y_i)/B(y_i)=C(z_i)/D(z_i)$ in two presentations,
their shared normal annihilates both rational-function tangent
spaces. By interpolation its entries have the form
\[
            \lambda_i=
            \frac{B(y_i)^2 L(y_i)}{G_y'(y_i)}
            =\frac{D(z_i)^2 M(z_i)}{G_z'(z_i)},
                        \qquad \deg L,\deg M\le q .               \tag{2}
\]
Here $q=n-(2d+1)-1$ and the two multipliers are nonzero.
They may vanish on individual slots.

Keep $y,B$ fixed and vary the numerator $A$ freely. Work on
a component carrying the two presentations over the generic
first one. The pair $(z,[D])$ can move in dimension at most
$3q$. Indeed $z,[L],[M]$ cost at most this much. On the at
least $n-q$ coordinates where $M(z_i)\ne0$, (2) then gives
the squares of the values of $D$ up to common scale. The
finitely many relative signs and interpolation at $d+1$
points leave only finitely many projective $D$.

Consequently the spaces
\[
        U=E_d(y)/B(y),\qquad V=E_d(z)/D(z),\qquad H=U\cap V
\]
obey
\[
                       h=\dim H\ge d+1-3q .                       \tag{3}
\]
In detail, over the generic fixed $y,B$ the numerator variables
have dimension $d+1$, with injective linear map to $x$. Fibres
after fixing $z,[D]$ have dimension at least $d+1-3q$ and
lie in $H$. This argument does not assume that the alternatives
stay fixed as the numerator varies.

### 2.3 Recovering a fractional linear map on most slots

Translate $z$ by a constant if necessary so no entry vanishes.
Since $H+zH$ is contained in $E_{d+1}(z)/D(z)$ (with an
equivalent translated denominator), the space
$\{v\in H:zv\in H\}$ has dimension at least
$2h-d-2\ge d-6q$. In $U$ this supplies that many independent
polynomials $P$ through degree $d$ satisfying
\[
                   z_i P(y_i)=Q(y_i),\qquad \deg Q\le d.
\]
Cross multiplying two pairs gives an identity on $n>2d$
points, hence a polynomial identity. All pairs are multiples
of the same reduced fraction $F_1/F_0$ of degree $a$.
At each slot where $z_i F_0(y_i)\ne F_1(y_i)$ the common
multiplier of the pair must vanish. If there are $s$ such
slots, this leaves at most $d-a+1-s$ dimensions. Therefore
\[
                         a+s\le 6q+1 .
\]
The fraction is nonconstant because the entries are distinct.

**Use powers of the same multiplier.** Suppose $a\ge2$. Take
\[
                 j=\left\lfloor\frac{6q}{a-1}\right\rfloor+1
                  \le 6q+1 .
\]
Since $H+z^jH$ is contained in $E_{d+j}(z)/D(z)$, at least
$d+1-6q-j>0$ independent $P$ through degree $d$ have
$z^j P(y)=Q(y)$ with $\deg Q\le d$. On the $n-s$
good slots, $F_1^j P-F_0^j Q$ vanishes, and
\[
      ja+s\le 6q\,a/(a-1)+a+s\le18q+1< n-d .
\]
The degree is at most $ja+d<n-s$, so the equality holds
as polynomials. Each such $P$ is divisible by $F_0^j$,
and the larger degree of $F_0^j,F_1^j$ bounds the common
multiplier by $d-ja$. Comparison of dimensions forces
$j(a-1)\le6q$, contrary to the choice of $j$. Therefore
$a=1$ and $s\le6q$. The finite-partner hypothesis applies.

### 2.4 Recovering the remaining slots

The second list now takes only finitely many values for fixed
generic $y$. Over this fixed list let the **whole** rational
function $A/B$ be general, allowing its denominator to move
again. The image variety of evaluations of degree-$d$ rational
functions on $y$ must equal the corresponding variety on $z$.
Indeed over the generic $y$, after algebraic closure of its
field of definition, the alternatives for $z$ are a finite
set independent of $A,B$. On a component dominating the first
presentation, the generic evaluation lies in one of these
images. Their irreducible closures all have dimension $2d+1$
by the tangent calculation. Equating their tangent spaces gives
\[
           E_{2d}(y)/B(y)^2=E_{2d}(z)/D(z)^2 .
\]
Take four distinct indices $i,j,l,m$ and a disjoint fixed list
$J$ of $2d-1$ indices. Such a list exists since $q\ge1$.
Write $[Jij]$ for the maximal minor of an evaluation matrix
on those rows in that order. The quotient
\[
                   \frac{[Jij][Jlm]}{[Jil][Jjm]}
\]
is independent of the basis and the nonzero row scalings.
By Vandermonde it is the same cross ratio of the four slots
on both lists. This works for every quadruple, forcing one
fractional linear map on the **entire** configuration. The
last hypothesis gives the same parameters and the same
ordered slots. Finally $n>2d$ determines $R$ by cross
multiplication. This proves the criterion.

## 3. Checking the criterion on offset slopes [proof-review]

Fix general rational metrics as in §1. Take first all weights
in $\mathbb P^m$, $m=k-1$. Use [Offset hypersurface §4.2](Wall-Offset-Hypersurface.md)
and [Projective offsets §5](Wall-Projective-Offsets.md) for
the symmetric action on the $N$ slopes. The full ordering
cover of the simple open is geometrically irreducible by that
action. The same holds above a general projective plane or
line by successive applications of
[Poonen–Slavov, Theorem 1.5](https://arxiv.org/pdf/2001.08672#page=2)
to the finite étale cover of an open in the current linear
space. In particular the generic group over the chosen weights
is still $S_N$.

The tangent calculation of [Offset hypersurface (6)](Wall-Offset-Hypersurface.md)
allows a **quadratic** in place of its affine polynomial.
Indeed put $r_j=Y-p_j$, $Q_j=r_j^2+b_j$, choose the killing
signs in $w_j^2=Q_j$, and set $H=\sum a_j r_j/w_j$.
A weight motion producing the values of $P(Y)$ of degree
at most two would give
\[
             \sum_j(c_j r_j Q_j+P a_j b_j)w_j^{-3}=0 .
\]
The cubic relation lemma there makes the multipliers constant
times $(a_j r_j Q_j)_j$. The cubic terms first force
$(c_j)$ proportional to $(a_j)$, and then $P=0$.
The rank including the three fractional linear directions
is therefore $m+3=k+2$. Full symmetry transports a nonzero
minor to every subset of that size. Thus on any list of at
least $k+2$ slots the map from the ordered weight cover to
configurations modulo fractional linear changes is generically
finite. One can use cross ratios with the first three slots
to coordinatize this quotient.

All the sublists required in §2 have length at least $k+2$.
Indeed $n-6q\ge k+2$ in §1, directly for $k=6$ and by
$n>(k-1)2^{k-2}$ for $k>6$. Shrink the weight open so that
the finitely many sublist projections are quasi-finite at
all marked points retained. This proves the first rank
hypothesis after restriction to the weight $q$-plane, and
the finite-partner part of the second.

For all slots, two different weight points giving equivalent
lists vary in dimension at most $m$ on this open by the same
finiteness. Containing both points costs $2(m-q)$ conditions
on a projective $q$-plane. Since $m\ge5>2q$, a general
$q$-plane contains no such pair. This includes the possibility
of independent sign changes of the weights at different
points. The discarded locus cannot dominate the restricted
family, as the original ordering cover is finite over the
weight open.

At a common weight point, suppose two ordered selections
were fractionally linearly equivalent generically. The
cross ratios of any four matched slots agree. By $S_N$ this
holds under all replacements of the at most eight distinct
indices that respect equality of indices. After clearing
denominators each variable has degree at most two. Varying
one slot at a time as in [Offset hypersurface §4.2](Wall-Offset-Hypersurface.md)
gives an identity in independent variables. Each cross ratio
depends on all four variables, so the two four-element sets
must be equal. Intersecting these sets over the quadruples
containing a given position shows equality at that position
since $n\ge5$. This proves the last hypothesis.

## 4. From the prescribed coefficients to the drawing [proof-review]

Let $F\subseteq P$ contain the input coefficients. Use the
fixed rational weight plane, with homogeneous coordinates
chosen once. Write $G_t$ for the cleared offset product at
the variable projective point $t$. In the algebra
$K=F[X]/f$ the unknown matched generator is represented
by a polynomial $h$ of degree $<n$. Work with the coefficient equations
\[
            G_t(h)=0,\qquad A(h)=X B(h)\quad\bmod f.             \tag{3a}
\]
Require $B(h)$ invertible, $A,B$ coprime of maximum degree
$d$, the good open on $t$, and $h$ generating the algebra.
The latter condition is a nonzero determinant on
$1,h,\ldots,h^{n-1}$. Work in affine charts normalizing
the two projective scales. Conditions excluding zeros can
be imposed with inverse variables. These tests involve no
evaluation at a root of $f$.

The criterion proves one geometric answer at a general
input in the image. Permuting the roots of $f$ preserves the
equations, so all normalized coefficients descend to $F$.
For computation in effective fields one may eliminate and
take squarefree parts to obtain the individual linear
polynomials. This is an existence algorithm. It may be
impractically expensive. The full implicit elimination is
not part of the modular replay. In particular the dimension
$n-1$ is a statement about the locus, not the degree of its
defining equation or the complexity of the inverse.

Finally check the characteristic polynomial of $h$ divides
$G_t$. For each real matched slope use the guard circle,
affine pullbacks, signed offsets, vertical cut and second
circle of [Projective offsets §2](Wall-Projective-Offsets.md)
under [the actual rules](../../Pptc/Defs.lean). Evaluate $A/B$
by field operations on that reading. A real input root has
a real matched slope because $h$ has real coefficients.
Only numerical field operations use $A,B,h$. Their graphs
are never requested. At any exceptional input a directly
verified solution of (3a) with available settings is still
sufficient even if uniqueness fails.

**Rational inputs when the section is complete.** For $n=N$,
the coefficient vector of $f$ is rational in all parameters
by the resultant of $G_t$ and $X B-A$, normalized to be
monic. This gives a birational parametrization on the open
where the inverse just proved holds. The real open of
[Projective offsets §5](Wall-Projective-Offsets.md) can be
met by the fixed rational metrics and a general rational
weight plane. Choose $A,B$ without poles or coincidences
on these finitely many slopes. The splitting fields of the
input and the slope polynomial coincide over the parameter
field by (1) and (3a). Geometric and arithmetic groups are
therefore both $S_N$. Apply
[Hilbert irreducibility with real approximation](https://www.math.mcgill.ca/~darmon/pub/Articles/Serre/c.pdf#page=42)
on this rational parameter space in the given open, retaining
the degree of the compositum with any previous finite Galois
extension. The generic splitting field is regular. This gives
the asserted density and successive disjointness. The
transformation preserves the field of the slopes. Its benefit
is recovering a presentation at a supplied polynomial, not
producing a new field by evaluating $A/B$.

## 5. Exact tests [exact mod p]

[Replay](scripts/WALL_offset_inverse_hypersurface.py) with
python-flint and SymPy from the repository root

~~~text
python notes/algebraic/scripts/WALL_offset_inverse_hypersurface.py
~~~

The test starts from the [degree-192 certificate](scripts/WALL_projective_real.json)
and chooses a good prime 3643 with the slope polynomial irreducible.
It forms the input using dense polynomials $A,B$ of degree 94,
then passes only the monic transformed polynomial to the decoder.
The decoder knows the metrics, an affine chart of the plane of
weights, and a **nine-point grid** of possible settings in that
chart. It does not know the map, a pairing of slots, or a tangent
space.

Only one grid point has the required irreducible section.
The decoder embeds the input in the corresponding slope algebra
by a trace computation, then cycles through **all 192** Frobenius
choices. Rational reconstruction on each uses the Euclidean
algorithm, stopping when the numerator remainder reaches degree
at most 94. To see why this works, at that first step the Bézout
coefficient multiplying the input has degree $n$ minus the
preceding remainder degree, hence $<n-d$. Cross multiplication
with any valid fraction of degrees at most $d$ then has degree
less than $n$ and must vanish identically. Consecutive Euclidean
rows have unit determinant in the polynomial module of
coefficients, so a common factor of the remainder and the Bézout
coefficient must divide the irreducible modulus. No cancellation
is lost.

The unique match returns weights $(1,6,36,216,1296,7776)$
and degrees $94,94$. The inverse generator has degree 191.
Compositions verify (3a). The input and endpoint both have
every degree $0,\ldots,192$. Differentiation along the weight
plane uses interpolation through degree 32 before monic
normalization. The tangent has rank 191, and the normal
multiplier of (2) has degree two. The script checks annihilation
of every tangent column in the quotient by the slope polynomial.

Two controls test §2.3. After changing four entries of an
ordered list, the intersection dimension is 91, and the
linear multiplier space has dimension 90. For the different
test $z=y^2$, one multiplication leaves dimension 93
against a required minimum of 82. The thirteenth
power gives only 69 against a required 70. This is why testing
one rational correspondence in isolation can miss the constraint.

The grid and prime are computational choices. These checks
do not certify an unrestricted inverse over $\mathbb Q$ on
the test input, or verify generic statements by enumeration.
The earlier rational certificate verifies its own real slopes.

## 6. Can known intersections reduce the scalar problem? [proof-review]

Test the [proposed residual construction](../generalization/PLAN-algebraic-acquisition.md)
on the fixed line of [Offset hypersurface §§4–5](Wall-Offset-Hypersurface.md).
Take a general line with $k=1+\lceil\log_2 n\rceil$, $n\ge11$,
so $N\ge5n$. Here the field of the input may already be fixed.
Allow the denominator row to vary in a pencil after removing
**any** common divisor on the matched curve. A small moving
degree with a unique matching would give a smaller auxiliary
equation. The following test excludes that strategy on this line.
It does not apply to a specially chosen isolated member.

Let $C$ be the smooth projective completion of the ordered
injection cover of the weight line over algebraically closed
constants. For the input twist this is the same geometric
curve. Every nonconstant rational function on $C$ has degree
at least
\[
                 \min\left(n!,\frac{(N-2)_{n-2}}{2}\right)=n!.
                                                                    \tag{4}
\]
It suffices to find one inertia transposition of the $N$ slots.
Indeed, $S_n$ acts faithfully on $C$ by permuting the **selected
positions**. For any transposition of positions and a fixed
branch value of the indicated type, at least $(N-2)_{n-2}$
points of $C$ are fixed by that transposition. Assign the
two coalescing sheets to the two positions in either order
and the other positions injectively to the remaining sheets.
The two orders form one inertia orbit, hence a single point
on the normalization. If a function of degree $e$ is changed
by this transposition, the two functions agree at all those
points, but the pullback of the diagonal in
$\mathbb P^1\times\mathbb P^1$ has degree $2e$. If unchanged
by every transposition it factors through the quotient by
$S_n$ and has degree at least $n!$. The inequality in (4)
uses $N\ge5n$, since $(N-2)_{n-2}/n!\ge4^{n-2}/(n(n-1))$.

**The transposition.** On the projective radical curve used
in [Projective offsets §5](Wall-Projective-Offsets.md) the
infinite sheets have distinct projective sign vectors
$[\epsilon_j]$. At one such point use $z=1/Y$. The local
equation is
\[
            \sum_j a_j\epsilon_j
                 (1-b_j z^2/2+O(z^3))=0 .
\]
A general weight line crosses $\sum a_j\epsilon_j=0$
transversely with the quadratic coefficient nonzero. There
is a single ramification of index two at that infinite point.
To check there is no other ramification above the same line
parameter, view the weights there as a general hyperplane
through the chosen sign vector. No finite point of the curve
maps to this vector for general metrics. At ordinary finite
points this would require all $(Y-p_j)^2/Q_j$ equal, which
is avoided already for three general metrics (the first
two give finitely many candidates and varying the third
excludes them). At poles the images are coordinate points.
Off the chosen point the resulting linear system on the
smooth curve is base point free and nonconstant. In characteristic
zero its general divisor there is reduced. This follows also
by excluding the finitely many critical images and the tangent
hyperplanes to the projected curve. Thus only that pair is
interchanged. This concerns the normalized cover, so a
coincidence of abscissae without ramification causes no problem.

**Scope.** Two row sections after fixed components are removed
give a rational function on $C$ unless their ratio is constant.
Its moving degree is therefore at least $n!$. With a unique
matching on a general fibre this is also the degree in the
weight coordinate of the moving eliminant. More generally
the argument works for any pencil on this geometric curve.
It does not bound the degree of an individual special factor.
For a fixed number field and input, the
[Frey–Faltings consequence](https://math.mit.edu/~poonen/papers/dyn_gonality.pdf#page=9)
also gives finiteness of matched points of degree $<n!/2$
over that field. The bound concerns the field of a matched
point. A simple uniquely matched weight as in (7) of the
previous note carries the match over its own field. Finiteness
gives no effective list, and says nothing about the union
over unrestricted towers.

The positive inverse of §§1–4 moves both the rational function
and the section. It requires a special input, and does not
draw an arbitrary auxiliary root of the earlier scalar equation.
Real closedness and the unrestricted degree bound are unchanged.
