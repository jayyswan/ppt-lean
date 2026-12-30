# A quadratic gonality bound for elliptic translations

2026-12-30 UTC · Codex (GPT-6) · Front 4 · [proof-review]

## 0. Question and tests

Can a moving generator in the two **fixed** shifts construction of
[Elliptic Shifts](Wall-Elliptic-Shifts.md) supply its missing helper
by a genus-one family? A projective square at a common helper of degree
$n-5$ is the proposed mechanism for adding the remaining forms. See
[Governing Field §1](Wall-Governing-Field.md) (T2) and
[Helper E0 §4](Wall-Helper-E0.md) (T-E$_0$).

Test the following uniform claim. For a common translation, the
gonality needed by the helper grows at least quadratically in the
number of distinct slots. If true, it excludes helpers of linear
degree in this family for all sufficiently large inputs. If the
common equations have unbounded degree, or the contact count fails
at a pole or a constant component, this obstruction fails and the
family stays a candidate. Check the addition identity and constants
exactly within one hour. No field search.

Independently test the proposed $N\le3$ cutoff of
[MOG3 Search §4](Wall-MOG3-Search.md) for three **moving** shifts
on a rational base. Try a symmetric array from three phases.
Four distinct square columns with nonconstant cross-ratio data
refute that cutoff and constrain $F$ in [Moving Gonality §4.2](Wall-Moving-Gonality.md).
A collision, a zero entry or constant ratios defeat the example.
A finite example cannot refute $F(n)\to\infty$.

## 1. Translation theorem [proof-review]

Work over an algebraically closed field of characteristic zero.
Write $E:y^2=x^3+px+q$ for a smooth elliptic curve, with origin $O$.
An affine change in the $x$ coordinate can be absorbed into $t$
and a constant square. Fix **distinct** $b_1,\ldots,b_n\in E$.
On a smooth projective integral curve $C$ let $v:C\to E$ and
$t:C\to\mathbb P^1$ be maps, at least one nonconstant. Assume
$t$ generically finite-valued with $-t$ avoiding the branch values
of $x$, and all the functions
$$
                   f_i=t+x(v+b_i)
$$
defined and nonzero in the function field. For $n\ge16$ put
$m=\lfloor n/16\rfloor$ and $B=m(m+1)+2$.

**Theorem.** If all $f_i$ are squares, then $\operatorname{gon} C\ge B$.
If they are squares up to a common function, then
$2\operatorname{gon} C\ge B$. If they become squares on a cover
of degree $e$, then $e\operatorname{gon} C\ge B$.

The last statements follow from the first by pulling a pencil to
the cover, adjoining the square root of the common function in the
projective case. Gonality means the minimum degree of a nonconstant
map to the line, over the algebraically closed field.

The point is to put the **translation itself** in the projective
coordinates. The moving divisor class in [Helper E0 §3.3](Wall-Helper-E0.md)
need never be trivialized on the slot curve.

## 2. A single intersection of quadrics

Assume first that we have actual squares. We can translate $v$ by
a constant, adjusting the $b_i$ oppositely, so that the generic $v$
is finite, each $b_i=(a_i,d_i)$ is finite and $x(v)\ne a_i$.
For constant $v$ the forbidden equality $v=-b_i$ is already excluded
and $v=b_i$ after adjustment excludes only finitely many translations.

Use affine coordinates $X=x(v),Y=y(v),U=X^2,T=t$ and
$W_i=(X-a_i)\sqrt{f_i}$. The equations are
$$
\begin{aligned}
 U&=X^2,\qquad Y^2=XU+pX+q,\\
 W_i^2&=T(U-2a_i X+a_i^2)+a_i U+(a_i^2+p)X+
             (p a_i+2q)-2d_iY .                         \tag{1}
\end{aligned}
$$
Indeed $(X-a_i)^2x(v+b_i)=(Y-d_i)^2-(X+a_i)(X-a_i)^2$.
All equations homogenize to quadrics. Let $V$ be their projective
zero set and $V^\circ$ the affine open with $X\ne a_i$, $W_i\ne0$
for all $i$ and $-T$ off the branch locus. The image meets this open.
There is no need to identify the components at infinity.

Take **any** integral curve in $V$ meeting $V^\circ$ and use its
normalization $D$. It has the same square identities. The maps
$v,t$ cannot both be constant, by (1). Write $a=\deg v$ and
$\delta=\deg t$, using zero for constant maps. The hyperplane
degree $d$ satisfies
$$
                          d\le4a+\delta.                 \tag{2}
$$
In fact the coordinates $1,X,Y,U,T$ have poles bounded by
$4v^*O+t^*\infty$. Each right side for $W_i^2$ has that same
bound, so the square roots fit as well. There is no sum over $i$
in this divisor.

## 3. Counting even contacts, including poles

Put $g=g(D)$. On $D\times E$ consider the divisor
$$
                Z=\{(c,z): x(z+v(c))=-t(c)\}
$$
as equality of maps to the projective line. It is reduced and finite
flat of degree two over $D$, by the branch assumption. Under the
automorphism translating $z$ by $v(c)$ this is the ordinary fibre
product of $x$ and $-t$. Thus
$$
                  2p_a(Z)-2=4\delta+4(g-1).               \tag{3}
$$
For example, in the translated coordinates $Z$ has line bundle
$t^*\mathcal O(1)\boxtimes x^*\mathcal O(1)$. Subtract the Euler
characteristic of its inverse from that of the structure sheaf on
the product, using Riemann–Roch on both factors. This works for
reducible $Z$ as well.

Each $D\times\{b_i\}$ meets $Z$ properly in degree $\delta+2a$.
The local multiplicity is
$$
 \operatorname{ord}_c(f_i)+\operatorname{pole}_c(t)
                 +2\operatorname{mult}_c((v+b_i)^*O),
$$
by clearing both denominators of the diagonal equation in local
frames. All poles of $t$ have even order. At each such pole at
most one of the distinct $b_i$ gives $v(c)+b_i=O$, and another
slot detects the full pole order in its square. Thus every positive
local multiplicity is even, including at simultaneous poles.

Normalize $Z$ componentwise. A component constant over $E$ is a
copy of $D$ disjoint from the tested slots, and then $v$ must be
nonconstant, so $g\ge1$. At an intersection of multiplicity $l$
with $r$ branches the sum of ramification contributions towards
$E$ is $l-r$. The normalization defect at this point is at least
$r-1$ (already the branch residues must agree). Hence $l/2\le l-1$
is covered by ramification plus twice the defect. The slots are
disjoint. By Riemann–Hurwitz on the nonconstant components over
the elliptic curve, the total budget, including twice all defects,
is at most (3). Constant components only add $2g-2\ge0$ to (3).
This gives
$$
 \frac n2(\delta+2a)\le4\delta+4(g-1),\qquad
 g-1\ge\frac{n-8}{8}\delta+\frac n4 a\ge m d.             \tag{4}
$$
This proof uses the contact argument of
[Helper E0 Audit §2.2](Wall-Helper-E0-Audit.md) in a degree-two
model. It does not assume the moving class is fixed.

## 4. Interpolation

Here is the precise use of [Offset Gonality §§2–4](Wall-Offset-Gonality.md).
For a projective zero set of quadrics with an open subset, the hypothesis
needed is $g-1\ge md$ for **every** integral curve meeting that open,
also over algebraically closed extensions. Equations (1)–(4) give this.
For clarity the steps are as follows.

1. A degree-$l$ pencil on a normalization on whose generic fibre
   degree-$j$ forms interpolate gives $g-1\le jd-l$ by taking the
   determinant of the direct image of $\mathcal O(j)$ (OG Lemma 2).
   On isolated points cut by quadrics in $\mathbb P^r$, degree $r$
   interpolates, even with other components (OG Lemma 3).
2. A linear space of dimension $r$ containing a positive-dimensional
   component of its intersection with $V$ meeting $V^\circ$ has
   $r\ge m+2$. Cut the component by general hyperplanes to a curve
   and project by a general hyperplane pencil. On a general fibre the
   points are isolated in a section of dimension at most $r-1$ in the
   ambient linear space. Avoid intersections with the other components
   at these points. Step 1 gives $g-1\le(r-2)d$, as in OG Lemma 4.
3. For the original pencil on $D$ put $F=k(\mathbb P^1)$,
   $K=k(D)$ and let $A$ be the $F$-span of coordinate ratios with
   one common denominator, including 1. By step 1, $A^m\ne K$.
   Let $H$ be the stabilizer field of $A^m$ and $W=HA$.
   Then $W^m=A^m$ and $W^j$ has stabilizer $H$ for $1\le j\le m$.
   The [linear Kneser inequality, Theorem 2](https://arxiv.org/pdf/1510.01354#page=2)
   gives $[K:H]\ge m r+2$ for $r=\dim_H W-1$, by iterating over $H$.
4. The $[K:H]$ conjugates span $\mathbb P^r$ and are distinct
   because the coordinates generate $K$. All lie in **the same**
   $V^\circ$, even when their $v$ coordinates differ. If $r\le m$,
   step 2 makes them isolated in this span and step 1 contradicts
   $W^m\ne K$ after extending scalars to an algebraic closure of $H$.
   Thus $l\ge[K:H]\ge B$.

The input curve $C$ maps nonconstantly to the normalization of its
image. Gonality cannot increase on passing to the image, by pushing
forward the divisors of a pencil (OG §4). This proves the theorem.

## 5. Consequences for the helper route [proof-review]

**(T-E$_0$).** In the notation of [Helper E0 §§3–4](Wall-Helper-E0.md),
$g=s^2$ factors through the morphism
$$
  \pi:E_0\longrightarrow E':\quad (s,r_A,r_B)\longmapsto
       (s^2,sr_A r_B),\qquad y^2=x(x+A)(x+B).
$$
The origin at infinity maps to infinity, so $\pi$ is a homomorphism.
Use $v=\pi(u)$ and $b_i=\pi(y_i)$. Distinct functions $Y_i$
force distinct $b_i$. Passing to short Weierstrass form changes
the constant term of $t$ only. For a curve $C''$ in that question
with $t$ nonconstant and the $n$ values nonzero, §1 gives
$e\operatorname{gon} C''\ge B$. If zero values are allowed,
drop at most one slot and apply the bound with $n-1$ slots when $n\ge17$.
This is quadratic in $n$, regardless of the degree of the
translation map. The comparison is with helpers of linear
degree. No claim is made that it beats twice an arbitrary,
unrestricted $k''$.

**Family consequence.** Let the translated slots be defined on a
base curve $\Gamma$ of gonality $\gamma$. On a helper curve of degree
$k$ over $\Gamma$, the projective test $Y_i+t=c f_i^2$ with $f_i$
nonzero implies
$$
                         B\le 2k\gamma .                   \tag{5}
$$
Here $t$ can be any nonconstant helper. Constant helpers away from
the three finite exceptional values satisfy the same bound if the
generator moves. For $\gamma\le2$, $k\le n-5$, $n\ge1024$ this is
impossible. Indeed $n\le16m+15$ gives
$B-4(n-5)\ge m^2-63m-38>0$ for $m\ge64$.
This includes **all interpolation weights**. It applies to (T1)
by its implication to (T2). In the original $x$ coordinate the
exceptional finite constants are $t=0,A,B$, exactly the three
squares already present. The exceptional constants cannot be
removed from the statement. With $v=\pi(u)$ they really do give
squares on the elliptic base for arbitrarily many slots.

**Arithmetic scope, including complex multiplication.** Let the
input be a degree-$n$ field with full symmetric action on its
embeddings, $n\ge6$. Take a geometrically integral family over
$\mathbb Q$ with smooth genus-one model $\Gamma$ and rational
origin, as in [Helper E0 Audit §3](Wall-Helper-E0-Audit.md).
Require the maps into $E_0$ to be Galois conjugate, or use the
conjugate maps into $E'$ directly as in [Governing Field §1](Wall-Governing-Field.md).
In the former case compose with $\pi$ before taking differences.

Subtract each map's value at the rational origin. The resulting
homomorphisms $\alpha_i$ are permuted like the embeddings. The
space $\operatorname{Hom}(\Gamma,E')\otimes\mathbb Q$ has dimension
at most four. Indeed after embedding in $\mathbb C$, a homomorphism
acts on the two rank-two period lattices, and the action is faithful
since a complex linear lift vanishing on a lattice is zero. For the
homomorphism property one can also lift a holomorphic map fixing zero
to the universal covers. Its derivative is periodic, hence constant.
See also [Snowden, Lecture 2](https://public.websites.umich.edu/asnowden/teaching/2013/679/L02.html).

The map $\mathbb Q^n\to\operatorname{Hom}(\Gamma,E')\otimes\mathbb Q$
sending $e_i$ to $\alpha_i$ has permutation-stable kernel. Its kernel
contains a nonzero vector in the sum-zero space of dimension $n-1$.
Subtracting a transposed vector with two unequal coordinates gives a
multiple of $e_i-e_j$, and conjugating yields every difference. Thus
all homomorphisms agree, since the Hom group is torsion free. This
gives exactly the common translation in §1 without an endomorphism
ring assumption. Rational bases have only constant maps to $E'$.

**Limits.** This rules out a uniform construction by the indicated
one-helper families for large $n$. It says nothing against isolated
arithmetic preparations, varying $A,B$, arbitrary geometric mixtures
of slopes, the comparison (T3), or higher dimensional parameter
spaces in general. It does not prove the general moving-bundle
assertion (OG-τ), the general three-form assertion, or a negative
answer for any of the three fields. No new root is claimed.

## 6. Four columns with three moving shifts [exact, proof-review]

The suggestion that the arrays in [MOG3 Search §4](Wall-MOG3-Search.md)
stop at three columns fails over $\overline{\mathbb Q}(z)$. Take
$\omega$ a primitive cube root of unity and put
$$
 S_j=(\omega^jz)^2+(\omega^jz)^{-2},\quad
 (0,T_1,T_2,T_3)=(0,-S_0,S_1,S_2),\quad
 (Z_i)=(2,2+S_0,-2,-2+S_0).
$$
Since $S_0+S_1+S_2=0$, all sixteen row-plus-column sums are
$\pm 2$ or $\pm 2\pm S_j$. They are nonzero squares by
$(w\pm w^{-1})^2=w^2+w^{-2}\pm2$ and the availability of
$i,\sqrt2$ in the constants. The columns are distinct, so they
give eight distinct slots $\pm\sqrt{Z_i}$. The shifts are distinct
and nonzero. The ratio $T_2/T_1$ is nonconstant by comparing
the $z^2$ and $z^{-2}$ coefficients. Thus no Möbius transformation
makes the six roots constant, by the pair cross-ratio in MOG3
Search §1. The slot configuration also moves, as the cross-ratio
of the two opposite pairs above $2$ and $2+S_0$ varies.

Consequently any proposed bound in (MOG$_3$) has $F(8)\le1$.
The search report remains valid in its tested range. This example
is geometric, uses nonreal constants and has no two fixed shifts
as in §5. It gives no unbounded sequence of slot counts.

## 7. Verification and audit target

[Standard-library Python replay](scripts/WALL_translation_gonality.py)
[exact] checks the chord identity by polynomial interpolation, two
local pole models, the constant-component budget, the threshold
polynomial, all sixteen entries and the coefficient determinant.
The general argument is [proof-review]. An independent audit should
check (3)–(4) on reducible divisors, the use of the open set under
field extension in §4, and the conjugacy hypothesis in §5. The proof
inherits OG Lemmas 2–3 and the small-span argument. The script
does not establish those lemmas.
