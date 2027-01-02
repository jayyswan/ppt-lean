# Review of PR 43 and a test at infinity for the second crossing

2027-01-02 UTC · Codex (GPT-6) · Front 5 · Full $P$

## 1. Scope and decisions

[Golden Slice Global](Wall-Golden-Slice-Global.md) asks for a
degree-$n$ algebraic input to be read from a second crossing
after adjoining all branches of a first, varying one.
The first branches are simultaneously available on a real
interval. To give a construction, the second equation has to
be drawable there, with the designated input recoverable by
arithmetic. Test whether moving on that particular cover can
supply the required field even when a constant equation cannot.

* First check the trace equations and the hypotheses behind the
  curve argument. A nontrivial twist after base change is essential.
* Look at a place of the first cover with small residue **extension
  of constants**, even if no real crossing can be drawn there.
  If the marked roots all merge, this test fails. If they stay
  distinct, deduce what constant equation is necessary. Separate
  the circle coordinate, direct real half-angle and quadratic pair.
* Finish the polynomial-conic test of §8.4 uniformly. A surviving
  family would give explicit coefficient identities for the slice,
  though its field of definition would still matter. A negative
  answer would remove this class of parametrizations. Check the
  coefficient identities at infinity and exceptional low-degree
  minors by exact arithmetic within an hour. These checks are
  independent of a search over fields.

## 2. What survives the review

**Trace form [proof-audited].** Put $C_0=2,C_1=X$ and
$C_{k+1}=XC_k-C_{k-1}$. For a monic polynomial with ordered
roots $x_i$, even with repetitions, write $T=\sum_i x_i$.
For $n\ge 3$ the equations of Proposition 1 give exactly
$$
            \prod_i(X-x_i)=C_n(X)-T C_{n-1}(X)+b.          \tag{1}
$$
Indeed multiplying the substitution $X=Z+1/Z$ by $Z^n$
gives a reciprocal monic polynomial. The first $n-1$
power sums of its roots are $\sum_i C_j(x_i)$. Newton's
identities show that their being $T^j$ is equivalent to
leading coefficients $1,-T,0,\ldots,0$ through index
$n-1$. Reciprocity determines everything except the middle
coefficient $b=(T^n-\sum_i C_n(x_i))/n$. Generation of
the étale algebra requires distinct coordinates. This is
an ordered-root test, not an algorithm for choosing the
generator.

**Curve correction [proof-review].** In Proposition 2 require
that the action on the input over $B$ still contains $A_n$,
and that $D$ is geometrically integral. Without the first
hypothesis $B\subset P$ alone is insufficient. For example,
take a totally real $S_5$ field and its splitting field for
$B$ (all roots are available by the decic theorem). Over
$B(t)$ put $a=0$, $b=-C_5(t)$ and $x=t$. Then
$B(t)(x)=KB(t)$ as written in the proposition. The image is
the $b$-line with geometric group dihedral of order ten.
Indeed $t=z+1/z$, $C_5(t)=z^5+z^{-5}$ gives the ten deck
transformations $z\mapsto\zeta_5^j z^{\pm1}$ over geometric
constants acting faithfully on the five roots. This also
gives an ordered tuple after passing to the dihedral cover
if one uses generators of the split tensor algebra.

With the added hypothesis, $B(D)$ preserves the action.
Thus all conjugates of the chosen generator occur, the
arithmetic group on the image contains $A_n$, and the
normal-subgroup argument is valid. In the nontrivial case
it is the **geometric** source that dominates the geometric
splitting cover. An action on the latter need not lift to
the source. In the trivial case constant field identification
specializes on the good open, with the point's residue field
as base. Exclude poles, collisions and the loss of generation
when working with a particular rational formula. One cannot
use a gonality bound by itself to exclude all solvable covers.

The numerical costs in §3 of the PR require the specific
dyadic hypotheses in [Paired Auxiliaries §6.1](Wall-Paired-Auxiliaries.md).
They do not apply to all isotrivial curves. The bound 63
in §4 is for the rational Dickson conclusion of [Paired
Readouts §5](Wall-Paired-Readouts.md), not arbitrary small
settings fields. Also, the inverse-pair slice has two
circle arguments for each cosine. Its moving-pair bound
is [Paired Readouts, Theorem C](Wall-Paired-Readouts.md)
with a factor 32, under its coprimality and nondegeneracy
hypotheses. In the adjacent case take $p=n$ and $q=n-1$.
For a **fixed** gonality bound $e$ the stated sufficient
cutoff is $32\cdot224672\,e$ there. The direct ratio
theorem used in §8.2 of the PR applies to individually
defined circle arguments. A constant cutoff independent
of the chosen $e$ does not follow. The example in §5 with
a generic Morse polynomial has the right genus 49. Total
reality on an interval alone does not imply the Morse or
symmetric-group assumption, as $a=0$ illustrates.

**Reading the norm condition.** A nonconstant $g$ as in
§8.3 can already come from multiplying a constant separated
tuple by a common rational function, scaling the polynomial
variable as well. To require movement in a homogeneous
sparse test, ask for a nonconstant ratio. In the real
engine also check conjugation symmetry, the circle slot
and isolation. The norm factor in a variable $X=2\cos\theta$
is different from one in $Z=\exp(i\theta)$ or in the real
half-angle. Only the last two are related by a fractional
linear change. The cosine substitution has degree two.

## 3. Specialize the whole first crossing at infinity [proof-review]

Let $G$ be **any** monic polynomial of degree $l$ over a
characteristic-zero field $B$. The first cover $Y$ is the
normalization with function field the splitting field of
$G(X)-t$ over $B(t)$. Write $E=B(\mu_l)$. With $t=u^{-l}$
put $X=W/u$. The equation at $u=0$ for $W$ is $W^l=1$.
Its roots lift uniquely into $E[[u]]$, one for each root
of unity. Thus we can embed the entire first splitting
field in $E((u))$. No choice of a real point at infinity
is needed. The same works simultaneously for finitely
many monic first equations in the same $t$, using their
least common multiple for $l$ and the corresponding powers
of $u$. A rational function in all the first branches
can have a pole here.

Keep $n\ge5$ marked labels from the prescribed input $K$.
Assume their action over $E$ still contains $A_n$, as
it does for a rational $S_n$ input and solvable settings.
Work over a common algebraic closure of the constants.
Extending the action on the constants coefficientwise
fixes the entire first field in this embedding. In
particular the conjugates of an element $g\in K B(Y)$
have equal $u$-order.

### 3.1. The five-term question in §8.3

Suppose the $n$ conjugates $g_i$ are distinct, nonzero
and solve a common nonzero Laurent equation with at most
five terms over $B(Y)$. Write
$$
               g_i=u^h(c_i+O(u)),\qquad c_i\in E K_i,
$$
where $K_i$ denotes the corresponding input embedding.
Scale the argument by $u^h$ and divide the equation by
the least coefficient power of $u$. Its reduction is a
nonzero Laurent polynomial over $E$ of at most the same
support. Every $c_i$ is a root, **with the full count of
labels reducing there**. Indeed clear the negative powers
and divide by the monic product of the $n$ marked linear
factors. Division preserves integrality. The quotient
cannot reduce to zero since the scaled equation does not.

A nonzero root of a characteristic-zero $s$-term Laurent
polynomial has multiplicity at most $s-1$, by the
Vandermonde on the exponents using the Euler derivative.
Equality among the $c_i$ is an invariant partition.
Since $A_n$ is doubly transitive, either they are all
different or all the same. The latter would give
multiplicity at least five. Thus **the leading coefficient
already generates the prescribed field over $E$** and
satisfies one constant equation with at most the same
support. This is independent of gonality, frequency growth,
and the degree of the recovered generator.

If constants are allowed to include $\mu_l$, this gives
an equivalence for the purely algebraic, at-most-five-term
question that only asks for nonconstant $g$. In the other
direction scale a constant solution by $t$ and change
the variable in its equation. Neither implication gives
moving ratios in the reverse direction, nor does it
preserve a real drawing condition at a nonreal place.

### 3.2. An obstruction for direct half-angles at arbitrary second frequencies

Suppose $B$ is a number field unramified at 2, $l$ odd,
and $K$ split completely at 2. Take a direct half-angle
$w\in K B(Y)$ separating the $n$ labels. Suppose the
$z_i=(1+iw_i)/(1-iw_i)$ solve any one nonzero five-term
equation over $B(Y)(i)$. Then
$$
                              n\le34 .                       \tag{2}
$$
Indeed $E$ and every $EK_i$ are unramified at 2 since
$l$ is odd. In particular their elements cannot equal
$\pm i$. At $u=0$ each $w_i$ either specializes to an
element of $EK_i$ or has a pole. Hence every $z_i$ has
order zero and a nonzero finite specialization, equal
to $-1$ in the pole case. The multiplicity argument of
§3.1 over $E(i)$ forces them all distinct, excluding
poles. At any fixed dyadic embedding, write $v(2)=1$.
For a finite specialization $w_0$ the corresponding
$z_0$ satisfies
$$
                v(z_0-1)=v(2iw_0)-v(1-iw_0)\ge1/2 .
$$
For a unit reducing to 1 use $v(w_0-1)\ge1$ and
$v(1-i)=1/2$. For all other units the denominator is a
unit. For negative valuation the denominator has the
same valuation as $w_0$, and positive valuation is immediate.
Apply the [sparse disk bound](Audit-Sine-Settings.md)
§4.1 [proof-review] to the constant reduced equation.
The coefficient field here can include $i$.

This excludes the direct half-angle version of the
proposed second crossing for odd first degrees and these
settings, even using the entire first Galois closure.
It does not apply to a norm factor in $Z$ with no
half-angle over $K B(Y)$ or to a pair requiring a
quadratic extension. That distinction is necessary.

### 3.3. The actual paired cosine slice

Suppose the ordered $x_i\in K_i B(Y)$ fulfill (1).
If they are integral at $u=0$, so are $T,b$ by (1).
The specialized coordinates must be distinct. Otherwise
by primitivity they all equal $c$, and a polynomial
$(X-c)^n$ would have the form (1). Comparing the first
three lower coefficients gives
$$
     T=nc,\quad \binom n2 c^2=-n,\quad
     -\binom n3 c^3=(n-1)T ,
$$
which are inconsistent. Thus this case gives a constant
generator over $E$ on the same slice.

If they have a common pole of order $h>0$, put $X=u^{-h}W$
and multiply by $u^{hn}$. The polynomial at zero is
$$
                      W^n-T_0 W^{n-1}+b_0 .                \tag{3}
$$
Its roots are the nonzero leading coefficients and again
they must be distinct by the multiplicity argument. Thus
the reciprocal generator already satisfies an ordinary
trinomial over $E$. In both cases the prescribed degree
survives. At a real place with all labels real the pole
case is impossible since (3) has at most three distinct
real nonzero roots by its derivative.

For the PR's proposed first crossing of degree $l=n$,
a useful real specialization is available when $a_0=\pm1$.
At $t=0$ the identity
$$
 Z^n(C_n(Z+1/Z)+a_0 C_{n-1}(Z+1/Z))
                    =(Z+a_0)(Z^{2n-1}+a_0)
$$
gives $n$ distinct real cosine values in real cyclotomic
constants, including the fixed endpoint. The double
lift at the endpoint is simple downstairs. Expand there
by simple-root lifting in $t$ over those real constants.
For a totally real input the preceding argument therefore
forces a **constant real** slice generator over that
extension. It gives an actual single crossing for some
label. Indeed at most three simple real roots of (1) can
lie outside $(-2,2)$, including endpoints. On $X=2\cosh s$,
$s>0$, the derivative ratio
$C'_n(X)/C'_{n-1}(X)=n\sinh(ns)/((n-1)\sinh((n-1)s))$
is positive and strictly increasing since $x\coth x$
is strictly increasing for $x>0$. On the negative ray
the ratio has opposite sign. Thus at most one critical
point lies in the two open exterior rays combined.
Rolle's theorem gives the claim. Isolate a simple interior
root and use the two scaled sines as in [Paired Auxiliaries
§8](Wall-Paired-Auxiliaries.md). If $T=0$ one may simply
cross with a horizontal line. The inverse change of
generator is field arithmetic over the real constants.

For general $a_0$, the place at infinity can have nonreal
residue. A complex equation over $B(\mu_n)$, even a
trinomial, has not been shown drawable. The outcome is a
necessary constant-field test, not a general real descent.

## 4. No polynomial lines or polynomial conics in any degree $n\ge5$

**Theorem [proof-review, exact minors below].** Over an
algebraically closed field of characteristic zero, if
(1) holds with every $x_i$ a polynomial in $s$ of degree
at most two, then every $x_i$ is constant. Thus the
unfinished test in [Golden Slice Global §8.4](Wall-Golden-Slice-Global.md)
has negative answer. The statement includes repeated
coordinates and every twist. It does not exclude general
rational parametrizations with several poles.

Take $d=1$ or 2 the maximum degree and put $y=1/s$.
Let $U_i=y^d x_i$, $u_i=U_i(0)$, $A=\sum U_i(0)$.
The normalized equation at zero is
$$
                    P(X)=X^n-A X^{n-1}+D .
$$
The normalized trace is $A(y)=\sum_i U_i$. Through
order $2d-1$ the equation is precisely
$X^n-A(y)X^{n-1}+D(y)$ with $D(y)=y^{nd} b(1/y)$,
since $C_j(X)=X^j-j X^{j-2}+\cdots$ for $j\ge2$.
The independent term $D(y)$ is regular by (1).
At least one $u_i$ is nonzero.

### 4.1. One large coordinate, $D=0$

Exactly one coordinate has degree $d$ and its leading
coefficient is $A\ne0$. For $d=1$ comparison in
$\sum x_i^2=T^2+2n$ gives $x_1=T$ after relabeling.
For $d=2$ the coefficients of $s^5$ and then $s^4$
in $\sum x_i^3=T^3+3T$ give the same conclusion since
all other coordinates have degree at most one. Thus
$b=C_{n-2}(T)$ by the recurrence. Evaluating (1) at
any smaller coordinate gives a contradiction by degree
for $d=1$, and for $d=2$ whenever $2n-4>n+1$.

It remains to consider $n=5,d=2$. Translate and scale
$s$ to put $T=s^2+c$. Dividing by $X-T$ leaves
$$
                   X^4-5X^2-TX+5-T^2 .
$$
The four slopes $v$ of its linear roots $vs+w$ have
$v^4=1$, each once. The cubic and quadratic coefficients
in $s$ give $w=1/(4v^2)$ and $2c=-39v^2/8$.
This is impossible for both signs of $v^2$.

### 4.2. Zero leading trace, $D\ne0$ and $A=0$

The $u_i$ are distinct nonzero roots of $X^n+D$.
For $d=2$ consider the equation modulo $y^4$.
Write $\rho=(D(y)/D)^{1/n}$ with constant term one.
The simple-root expansions through order three are
$$
 U_i=\rho u_i + A(y)/n
 +\frac{n-1}{2n^2}\frac{A(y)^2}{\rho u_i}
 +\frac{(n-1)(n-2)}{3n^3}\frac{A(y)^3}{\rho^2 u_i^2}
                 \pmod {y^4}.
$$
This follows by substituting into $U_i^n-A(y)U_i^{n-1}=
(\rho u_i)^n$. The coefficient of $y^3$ must vanish
for every $i$. Independence of $u_i,1,1/u_i,1/u_i^2$
forces the linear term of $A(y)$ to vanish. The remaining
formula has $x_i=u_i R(s)+T/n$ exactly with $R$ a common
quadratic and $T$ constant. For $d=1$ the same conclusion
with linear $R$ follows from just the first two terms
modulo $y^2$, since $A(0)=0$.

Consequently all nonconstant coefficients in $X$ of
the root polynomial are those of $(X-T/n)^n$. The
incompatibility in §3.3 applies again.

### 4.3. Nonzero leading trace, $D\ne0$, distinct slopes

Rescale $s$ so the leading coefficient of $T$ is 1.
For $d=2$ translate so $T=s^2+c$ and
$A(y)=1+cy^2$. Near the simple roots of
$P(X)=X^n-X^{n-1}+D$, let $U_i^*(D')$ denote the
formal branches through $u_i$ with parameter $D'$.
Then
$$
 U_i(y)=A(y) U_i^*(D(y)/A(y)^n)\pmod {y^4}.
$$
We claim the four vectors of values of
$(D\partial_D)^j U_i^*$ for $j=0,1,2,3$ are independent.
Put $h_i=1/(nu_i-(n-1))$. Dividing the vectors for
$(nD\partial_D)^j$ by $u_i$ gives polynomials $R_j(h_i)$
by implicit differentiation, with
$$
 R_0=1,\quad
 R_{j+1}=(1-h)\{R_j-h(1+(n-1)h)R'_j\}.
$$
Their degrees are $0,1,3,5$, with nonzero leading
coefficients. This suffices for $n\ge6$. When $n=5$,
$\sum h_i=0$ by $P'((n-1)/n)=0$ and the logarithmic
derivative of $P$. The monic quintic on the $h_i$ thus
has no fourth-degree coefficient. But $R_3$ has
fourth-degree coefficient $5(n-1)^2-2(n-1)\ne0$,
which the lower three cannot cancel. This proves the claim.

The coefficient of $y^3$ in the branch expansion is zero
for all $i$. Its component on the third derivative forces
the linear coefficient of $D(y)/A(y)^n$ to vanish. Thus
each $U_i$ also has zero linear term. The $x_i$ are affine
in $s^2$, reducing the case to lines.

### 4.4. A double leading root and the common line test

For $D\ne0$, $A=1$, the only possible multiple root is
a double root at $(n-1)/n$. For a quadratic tuple centered
as above, the coefficient of $y$ in the normalized
equation at this double root forces $D'(0)=0$.
Consequently each **simple** leading root gives a
coordinate affine in $s^2$, hence in $T$. There are
$n-2$ of these. For any line with nonzero leading trace,
the coordinates are already affine in $T$.

Now take all the simple slopes $u$ and write their
coordinates as $uT+e_u$. Normalize by $T$ and put $w=1/T$.
Up to order two the equation for $X=x/T$ is
$$
 P(X)+D_1w+D_2w^2-w^2 X^{n-3}(nX-(n-1))=0\pmod {w^3},
$$
where $D_j$ are coefficients of $b/T^n$ in $w$. For
the quadratic case this is justified even if a priori
$b$ depends on $s$, since any simple coordinate affine
in $T$ expresses $b$ as a polynomial in $T$ by (1).
At each simple slope this requires
$$
 e_u=-D_1/P'(u),\qquad
 u^{n-3}(nu-(n-1))=D_2+\tfrac12 D_1^2 P''(u)/P'(u)^2.
$$
Write $v=nu-(n-1)$. Since $u^{n-1}(1-u)=D$,
$P''(u)/P'(u)^2=(n-1)(v^{-2}-1)/(nD)$.
There must be constants $a,b'$ such that
$$
                  u^{n-3}v^3=a+b'v^2                       \tag{4}
$$
at all simple slopes.

If all $n$ slopes are simple, the degree-$n$ polynomial
on subtracting the right side must be $n^3 P(X)$.
Comparison at degree $n-1$ would give $3(n-1)=n$.
If there is a double slope, multiply (4) by
$u^2(1-u)$ to get $Dv^3=(a+b'v^2)u^2(1-u)$.
This is a nonidentity of degree at most five, as seen
at $u=0$. Thus $n-2\le5$.

Finally $D=((n-1)/n)^{n-1}/n$ in this case. Reduce the
three columns $1,v^2,u^{n-3}v^3$ modulo
$P(u)/(u-(n-1)/n)^2$. The determinant on rows $1,u,u^2$
is $10800$, $16575$, $210384/7$ respectively for $n=5,6,7$
[exact, [script](scripts/WALL_golden_review.py)].
This excludes (4) in every remaining case and proves the
theorem.

## 5. Replaying the published checks

The [exact identity and jet script](scripts/WALL_golden_review.py)
checks the trace identities via ordinary Newton sums,
the lifted polynomial, the branch expansions used in §4,
and the exceptional minors. The trace result itself has
a proof in §2.

The group certificate in [the original checker](scripts/SEARCH_sine_slice_roots.gp)
is valid on a squarefree good reduction. The prime length
$p>n/2$ isolates a single $p$-cycle on taking a suitable
power. An imprimitive block system would have both fewer
than $p$ blocks and block sizes less than $p$. Thus the
transitive group is primitive and Jordan applies since
$p\le n-3$. However selecting numerical roots by imaginary
part and rounding two angles does not certify isolation.
The GP CSV writer also passes its filename to a shell
deletion command. The independent replay uses no shell
or file deletion.

The height count depends on the convention. In the box
of §7, each rational parameter independently has numerator
and positive denominator bounded by $H$. Each contributes
order $H^2$ possibilities by coprime lattice point counting,
so the number of settings tried grows as $H^4$. Counting
distinct output fields requires a separate argument.

[Independent replay](scripts/CHECK_golden_certificates.py)
with python-flint [exact for group and polynomial,
interval for roots and crops]. Reconstructing precisely
the published box, 345 of 2,530 primitive polynomials
are reducible. Every other polynomial has the required
prime certificate. Of these, 160 have no interior real
root. All **2,025** retained polynomials have nonsquare
discriminant and group $S_n$. For each, isolated complex
balls separate the real roots from the others, and a
fresh rational angle interval is checked against the
ordered enclosures. This confirms the count and supplies
reproducible crops. The original output CSV was not in
the checkout, so this does not check the exact endpoints
chosen by the original numerical run. Nor was the GP
field-isomorphism self-test rerun. The count is a check
on published data, not evidence for a prescribed field.

**Decision.** Drop the polynomial-conic search. The
bounded-gonality argument is retained with the corrections
in §2. For the first ordered cover the new constraint is
on the actual constant generator in §3.3. A complex
constant at infinity need not give a real crossing. In
particular the general moving inverse-pair problem and
$P_{\rm Alg}=\mathbb R_{\rm alg}$ remain open.
