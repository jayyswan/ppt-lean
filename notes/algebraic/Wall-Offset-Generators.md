# Drawing one generator of the offset witness field

2026-12-19 · Codex · Front 4, full $P$. New arguments [proof-review].
The starting point is [Wall-Offset-Pairs](Wall-Offset-Pairs.md) §§1.3–1.5, 2–3.

**Result.** The real target roots of both previous Chebyshev families are
drawable for every $n$ (§1). For the auxiliary field of one quadratic
a signed sum, squared in even degree, is primitive. Its polynomial
and the complete projective witness can be computed by base arithmetic
given the one scalar (§2). Drawing all its real conjugates is precisely
as strong as splitting the target in $P(i)$ (§3). This gives the actual
generators when at most six nonreal roots remain, including $5\le n\le8$
in these families. No general drawing of a single generator has been
found. For infinitely many examples in every $n\ge9$, even an
arbitrary-frequency Engine S step cannot give that scalar via any of
the low-degree substitutions of §4. Section 5 treats fixed pencils,
including arbitrarily long offset sums.

## 0. Relevance gate and construction attempt

Use one of the actual positive quadratics $q(X)=X^2+\lambda$,
$\lambda=-z^2>0$. Try to draw one real projective interpolation vector
without first splitting $f$. A separate construction is allowed to
acquire the real target roots along the way. Keep the two costs separate.

* **Real target test.** For the two families in §2.1 of the preceding
  paper, substitute $X=(t-t^{-1})/2$, $t>0$. The test is whether the four
  terms remaining after clearing powers have exponents $0,n-b,n+b,2n$
  and a nondegenerate bilinear equation in $t^{n-b},t^{n+b}$. Success
  gives all real roots by a power curve and a hyperbola, for every degree.
  Failure would leave an unavailable hyperbolic graph. This test alone
  does not supply the values at the nonreal roots.
* **Generator test.** Write $r_i^2=q(\alpha_i)$ with real-compatible
  choices. Try $S=\sum_i r_i$ for odd $n$ and $S^2$ for even $n$. The
  sign orbit must separate all projective choices in one Galois orbit,
  with a recovery of the normalized coefficients using base arithmetic.
  A collision would invalidate this choice. If it works, try realizing
  the generator by a single intersection for which every real embedding
  of the step can also be drawn. Test whether the other embeddings
  separate the conjugate pairs of $f$. Success would give a simultaneous
  splitting theorem and a smaller construction problem after the real
  roots have been obtained. Failure would allow such a step to supply
  just a partial factorization.
* **Moving construction test.** Can a fixed pencil of arbitrary degree
  supply the generator for infinitely many rational values of the
  quadratic parameter, even from exceptional factors? Compare the genus
  of the incidence curve tracking one chosen sheet and its lift with
  the genus required by the projective sign cover. A strict inequality
  excludes a whole class of drawings, including nongeneric pencils.
  Otherwise identify where this method stops. This tests a uniform
  construction and cannot exclude an isolated arithmetic success.

The exact checks below are for steps in these arguments only. No
degree-specific front is reopened.

## 1. The real roots are available in both families [proof-review]

Use $b=1$ for $n$ even and $b=2$ for $n$ odd. Write
$A=(-1)^{\lfloor n/2\rfloor}a$. The formulas for $f$ are
$$
 T_n(iX)-aX \quad(n\text{ even}),\qquad
 T_n(iX)/i-a(1+2X^2)\quad(n\text{ odd}).
$$
For $X=(t-t^{-1})/2$ we have
$2T_n(iX)=(it)^n+(it)^{-n}$. Consequently, with $x=t^{n-b}$,
$y=t^{n+b}$,
$$
 2(-1)^{\lfloor n/2\rfloor}t^n f(X)=
 \begin{cases}
 xy+1-A(y-x)& n\text{ even},\\
 xy-1-A(y+x)& n\text{ odd}.
 \end{cases}                                                     \tag{1}
$$
The two crossings are respectively
$$
 (x-A)(y+A)=-1-A^2,\qquad (x-A)(y-A)=1+A^2,
 \qquad y=x^{(n+b)/(n-b)},\quad x>0.                              \tag{2}
$$
Both hyperbolas are nondegenerate for every real $a$. Draw the
positive-input reciprocal graph, scale and translate, and use the
reflected branch as necessary. The other graph is a single power law.
There are finitely many crossings by (1), so rational rectangles isolate
each. Recover $t=x^{1/(n-b)}$ by another positive power and take
$(t-t^{-1})/2$. Every real $X$ has exactly one such $t$, namely
$X+\sqrt{1+X^2}$. The endpoint in $t$ has support
$\{0,n-b,n+b,2n\}$ for $a\ne0$, and $\{0,2n\}$ for $a=0$.
The drawing uses `power_law`, `scale_x`, `scale_y`, `translate_x`, `translate_y`, `restrict` and the intersection and field rules in
[Pptc/Defs.lean](../../Pptc/Defs.lean). The hyperbola uses only a
degree-one numerator and denominator. No catenary or general rational
graph is needed.

Thus in every instance of the previous Theorem 3 the intended real
target is already in $P$. Its square-class statements over $B$ still
apply. The construction (2) leaves the unchanged-$A_n$ regime as soon
as it acquires a target root. A square root of $q(s)$ at that one real
root is now immediate but is insufficient for a projective interpolant.

## 2. A single scalar and an inverse formula [proof-review]

Suppose $B=B^{\rm solv}\subset P(i)$ is stable under conjugation,
$B^+=B\cap\mathbb R$, $f,q\in B^+[X]$, and the target has group
$A_n$ over $B$, $n\ge5$, with a real root $s$. Here we can use any
$q$ positive at the real roots with $q(s)$ nonsquare in $B(s)$.
Let $N$ be the target splitting field over $B$. Choose $r_i^2=q(\alpha_i)$
real on real roots and compatibly on conjugate pairs, and put
$$
 S=\sum_i r_i,\qquad \rho=\prod_i r_i,\qquad
 \beta=S^\nu,\qquad \nu=\begin{cases}1&n\text{ odd},\\2&n\text{ even}.\end{cases}
$$
The product $\rho\in B^+$ is a signed square root of the determinant
of multiplication by $q$ in $B[X]/f$. Either sign can be chosen by
changing one real row. Write $d=n-1$ in odd degree and $n-2$ in even.

**Proposition 1.** The field $B^+(\beta)$ is exactly the real projective
coefficient field of the chosen interpolant. Its degree is $2^d$.
In particular one scalar suffices for each of the successive steps
of [Wall-Offset-Pairs](Wall-Offset-Pairs.md) §1.3.

*Proof.* By Lemma 2 there, the sign group over $N$ is the full even
sign group. Its characters on the $r_i$ are distinct. These elements
are linearly independent over $N$ by character projection (average a
putative relation against each character). Thus no signed sum vanishes,
and two such sums can agree up to sign only by that same common sign
on all rows. The orbit of $\beta$ over $B$ consists of
$$
          \left(\sum_i\epsilon_i r_i\right)^\nu,\quad
          \prod_i\epsilon_i=1,                                   \tag{3}
$$
identifying opposite vectors in even degree. This gives precisely
the same stabilizer as the projective vector. To see directly that
$\beta$ is in its field, normalize the interpolant $v$ by
$\sum v(\alpha_i)=1$. If $v^2=bq\bmod f$, then $S^2=1/b$. In odd
degree $S^n=\rho/\operatorname{Norm}(v)$ gives $S$ too. The real
degree is the same since $B=B^+(i)$ and the generators are real.
This proves the claim. In several columns use the independent even
sign groups of the same lemma. $\square$

**Computing the generator polynomial and the inverse without the roots.**
For $0\le j<n$ let $D_j(T,u)$ be the monic product over (3) with
$r_i$ replaced by $(1+u\alpha_i^j)r_i$. Use one representative per
opposite pair when $\nu=2$. In forming this expression formally,
even sign invariance leaves only terms whose exponents on the $r_i$
are all even or all odd. Replace squares by $q(\alpha_i)$ and the
remaining product by $\rho$. The coefficients are symmetric in the
$\alpha_i$, so the elementary symmetric functions from monic $f$
give them by base arithmetic alone. Write $D(T)=D_j(T,0)$.
This is the minimal polynomial, in particular $D'(\beta)\ne0$.
Implicit differentiation gives
$$
 m_j=\sum_i\alpha_i^j r_i/S
    =-\frac{(\partial_uD_j)(\beta,0)}{\nu\beta D'(\beta)}.          \tag{4}
$$
Now solve
$$
      \sum_{\ell=0}^{n-1}\operatorname{Tr}(X^{j+\ell})v_\ell=m_j
       \quad(0\le j<n)
$$
in the root algebra. The matrix is a Vandermonde transpose times
the Vandermonde and is invertible. This gives precisely
$v(\alpha_i)=r_i/S$, so $v^2=q/S^2\bmod f$. Formulas (3)–(4)
specify a finite arithmetic reduction. They do **not** posit that
a root of $D$ can be drawn.

**A computation entirely in the base.** The script
[WALL_offset_resolvent.py](scripts/WALL_offset_resolvent.py) implements
the following formula for $D$ and the numerator $H(X,T)$ of the decoder
$v(X)=H(X,\beta)/(\nu\beta D'(\beta))$. For the $l$th power sum of
the roots of $D_j$ write $b_i=(1+u\alpha_i^j)r_i$ and $m=\nu l$.
The even sign projector gives
$$
  2^d m!\,[z^m]\left(\prod_i\cosh(z b_i)+\prod_i\sinh(z b_i)\right).
$$
Indeed the even sign average of the exponential is the sum of these
two products. In even degree both opposite signs have the same
$m$th power. These are **formal series**, truncated to finite degree.
Factor $z^n\rho\prod_i(1+u\alpha_i^j)$ out of the second product.
The two remaining products have constant term one. Their formal
logarithms use the coefficients of
$\log(\sum_{a\ge0}x^a/(2a+\delta)!)$, $\delta=0,1$, times the traces
$$
 \sum_i b_i^{2a}=\operatorname{Tr}(q^a)+
            2a u\operatorname{Tr}(X^j q^a)\pmod{u^2}.
$$
Exponentiate and apply Newton's identities modulo $u^2$.
Multiplying the column of $-\partial_u D_j(T,0)$ by the inverse
trace matrix gives the coefficient column of $H$. Thus the entire
calculation only needs $f,q$ and one signed scalar norm root, even
if none of the $\alpha_i$ has been obtained. Its output is still
exponential in $n$. Formal verification can check all branches at
once by
$$
 \operatorname{Tr}H=\nu(TD'-2^d D),\qquad
 H^2\equiv \nu^2 T^{2-2/\nu}D'^2 q\pmod{f(X),D(T)} .
$$
The first identity follows by scaling every row together. At a
simple nonzero root of $D$ it gives exactly the desired denominator.

## 3. What the other real embeddings would give [proof-review]

In the preceding Chebyshev examples let $m$ be the number of nonreal
pairs. Thus $m=d/2$. There are one or two real roots according to
parity. The real members of (3) are exactly the $2^m$ choices obtained
by flipping any selection of entire nonreal pairs, fixing the real
rows. Indeed conjugation must preserve the signs up to a common sign,
which must be positive because of a real row. In even degree simultaneous
negation allows both real signs to be fixed, by the even parity rule.

**Proposition 2.** For a single such $q$, availability in $P$ of all
real conjugates in (3) is equivalent to splitting $f$ in $P(i)$.
In the forward direction it suffices to have a collection of real
conjugates whose sign patterns distinguish the pairs from each other
and from the real rows, relative to one reference pattern.

*Proof.* Apply (4) to the available conjugates. Divide each normalized
interpolant by the reference interpolant in the root algebra. Its square
is a positive scalar, so after scaling by its positive square root we
have values $\pm1$. For either sign take the gcd with $f$ of this
polynomial minus that sign. This splits the rows by their relative
signs, irrespective of any common reversal. Repeated gcds give the
common refinement of all these partitions. Each resulting factor
has degree at most two under the separation hypothesis. The quadratic
formula in $P(i)$ finishes. Conversely from a splitting one can take
complex square roots by real arithmetic and positive square roots,
pair the conjugate values and sum. This draws every real $\beta$ and
every normalized interpolant, also for all the other offset forms.
$\square$

One can choose $\lceil\log_2(m+1)\rceil$ further patterns in addition
to the reference by giving the pairs distinct nonzero binary labels.
There is no assertion that from a drawing of **one** pattern one may
freely change signs. But if a single primitive intersection supplies
the witness at unchanged $A_n$ and permits drawing every real embedding
of its root field, it necessarily supplies the whole splitting by
repeating the drawing. Indeed by §1.5 of the preceding paper, over the
real base in §2 that root field contains a projective field, so by
primitivity they agree. The same argument applies when the relative
degree above the projective field is odd, because every real embedding
then extends to a real embedding. This includes a primitive root read
in the real half-angle coordinate of Engine S. All its finite real
roots correspond to real angles, and distinct isolated zeros can be
selected separately. It does not assume that every real embedding of
an arbitrary crossing is drawable.

**Application to signed offsets.** Suppose the adjoined scalar is a
real slope $t$ from the line test in [Wall-Offset-Ampleness](Wall-Offset-Ampleness.md)
§1, with coefficients over $B^+$ and positive definite forms. Every
real embedding of its slope field extends to the field with all the
radicals, and the images of those radicals are real because the forms
are positive at *every* real slope. The transported relation is again
a legal signed relation. The signs can be changed individually in the
drawing, and the isolation and slope recovery lemma applies again.
Thus the simultaneous splitting conclusion holds for such a primitive
slope step or one of odd relative degree above the witness field.
In particular a primitive construction of this sort for **one**
form would give a method of drawing witnesses for **all** forms,
with no further affine-extension problem. The enlarged construction
repeating these crossings need not preserve $A_n$.

**A completed construction in a uniform subcase.** Once the real roots
are drawn, whenever the remaining polynomial factors over $P$ into
pieces of degree at most seven, all generators follow. A real odd-degree
factor has a real root available by the degree-eight theorem
[Lean] in [Pptc/Octic/Main.lean](../../Pptc/Octic/Main.lean). After
removing real roots we need only degrees two, four and six. Here is
an elementary version of the real sextic argument (compare
[ledger digest 07](ledger/digests/07_codex_can_trinomial_and_traces.md),
“Real sextic fact”). On six labelled roots consider partitions of
the fifteen edges of the complete graph into five perfect matchings.
There are six such partitions. Each matching lies in two, and two
different partitions share just one matching. A permutation acts
faithfully on the six partitions, since fixing them fixes all matchings
and then each edge as an intersection of matchings. A product of three
disjoint transpositions fixes four partitions. These finite assertions
are enumerated independently of the input polynomial in the script.
Thus for a sextic without real roots, conjugation fixes four partition
labels. To draw these labels, encode a matching by the product over
its edges $\{i,j\}$ of $U+V(\alpha_i+\alpha_j)+W\alpha_i\alpha_j$,
and a partition by the product of $Z$ minus its matching codes.
Unique factorization separates the codes. Specialize the formal
variables at integers avoiding the finitely many coincidences. The
monic polynomial on the six codes has coefficients computable by
symmetry. Its four real roots are drawable, and the remaining quadratic
splits over $P(i)$. Faithfulness now gives all roots over $P(i)$.
Equivalently, for explicit reconstruction interpolate each labelled root
on the distinct ordered code tuples from the $6!$ labellings, using an
integer linear combination separating the tuples. The interpolation
coefficients are symmetric in the original roots. A quartic splits by
radicals or by appending a known nonreal pair to make a separable
sextic. Repeated factors can be removed first.

In particular this draws the requested fields for the examples with
$n=5,6,7,8$, for every allowed choice of parameters, using (2), the
sextic construction and (3). The only polynomial root readout besides
(2) in the sextic argument is of degree **six**, with no coefficient
restriction. This route deliberately obtains target roots first.
For general $n$ the remaining polynomial has degree $2m$ and no real
root. Equations (2) and (4) alone do not split it.


## 4. Trying to draw the scalar by Engine S [proof-review]

The natural test is to use $\beta$ as a half-angle coordinate, or to
make a low-degree rational change of variable to such a coordinate.
One must allow an engine polynomial of **larger** degree than (3).
In a multiplicative variable $Y=e^{i\theta}$, the endpoint of
Engine S has exponents
$$
             0,\quad p-q,\quad p,\quad p+q,\quad 2p
                      \qquad (p>q>0),                            \tag{5}
$$
with zero coefficients omitted. The half-angle coordinate is a
fractional linear function of $Y$. For a real Chebyshev readout use
$(Y+Y^{-1})/2$. A different family is the power crossing (2), with
four terms. In particular one should test *all* five-term equations
before drawing conclusions about any of these substitutions.

**Theorem 3.** For each $n\ge9$ there are infinitely many rational
parameter pairs of [Wall-Offset-Pairs](Wall-Offset-Pairs.md) Theorem 3
with the following additional property, simultaneously for every
one of the $2n$ quadratics, either product sign, and every choice (3).
Set $k=\lfloor n/2\rfloor$ and
$$
                 E=2^{\max(0,\lfloor (k-6)/4\rfloor)}.
$$
Over $B$, or over any extension of the coefficients preserving the
degree $2^d$ of $\beta$, the following construction is impossible.

1. Obtain $y\ne0$ satisfying a nonzero Laurent polynomial with at
   most five terms over the coefficient field, with **arbitrary**
   integer exponents.
2. Relate $y$ and $\beta$ by a polynomial $F(y,\beta)=0$ over that
   field of degree at most $E$ in each variable, with no nonconstant
   common factor of its coefficients as a polynomial in the second
   variable over the first.

The last condition merely prevents using an equation of $y$ alone
times an unrelated polynomial. In particular the obstruction applies
to rational functions of degree at most $E$ in **either** direction
(take a reduced fraction). It excludes a direct Engine S half-angle
construction even up to fractional linear changes and with arbitrary
extra factors. Below we also give the sharper asymmetric bounds. This
is a theorem about the specific generators (3). An arbitrary element
of the same field can require much higher degree to express in $\beta$.

### 4.1 A local bound independent of the exponents

Write $v(\ell)=1$ for the valuation at a rational prime $\ell$.
In a characteristic-zero algebraically closed valued extension of
$\mathbb Q_\ell$, suppose $b_1,\ldots,b_r$ are distinct nonzero
elements with $v(b_i/b_1-1)\ge\eta>0$. If
$$
            (\ell-1)\eta>1+\tbinom r2,                           \tag{6}
$$
then for **any** distinct integers $a_1,\ldots,a_r$ the matrix
$(b_i^{a_j})$ is invertible. Thus an $r$-term nonzero polynomial
cannot vanish on all of them. This applies also if the exponents
coincide modulo large powers of $\ell$.

*Proof.* Pass to the completion and remove the column factors
$b_1^{a_j}$. Write $b_i/b_1=\exp(\pi u_i)$ with $v(\pi)=\eta$
(for our use $\eta=1/e$) and $u_i$ integral and distinct. Indeed the
logarithm and exponential series are inverse on this disc, by the
formal identities and $v(j!)\le j/(\ell-1)$. In the determinant
of the exponentials, expand by multilinearity and group distinct
powers $0\le l_1<\cdots<l_r$. The terms are
$$
  \frac{\pi^{\sum l_j}}{\prod l_j!}
       \det(u_i^{l_j})\det(a_i^{l_j}).
$$
Both alternants are divisible by their Vandermondes over the integers,
by the factor theorem. After dividing out those two nonzero factors
the term $l_j=j-1$ has valuation exactly $\eta L$, $L=\binom r2$,
since $\ell>r$ in the applications. Every later term has valuation
at least $(\eta-1/(\ell-1))(L+1)>\eta L$ by (6), and the valuations
tend to infinity. This proves nonvanishing. For the stated generality
if $\ell\le r$ the leading factorials only lower the first valuation.
One may also take a slightly smaller rational $\eta$ still satisfying
(6) if needed. $\square$

### 4.2 Transfer through an algebraic relation

Suppose the conjugates of $\beta$ include $C$ groups of at least
$M$ distinct integral numbers each. Within each group the differences
have valuation at least one, and different groups have different
residues. Let $e,h'\ge1$. For the construction in Theorem 3 with
$\deg_Y F\le e$ and $\deg_Z F\le h'$ (variables $Y,Z$ for $y,\beta$),
a contradiction follows if
$$
       C>(e+1)h',\qquad M>4eh',\qquad \ell-1>11e.                 \tag{7}
$$

*Proof.* Embed the finite data and conjugates in the valued field.
Each conjugate $z$ of $\beta$ extends to a conjugate $t$ of $y$, so
$F(t,z)=0$ and the same sparse polynomial vanishes at $t$. Write
$F(Y,Z)=\sum_j A_j(Z)Y^j$. Each nonzero $A_j$ has at most $h'$
roots. Discard groups meeting the residues of any integral such
roots. In one remaining group choose $z_0$ from that group. For every
$z$ there and each nonzero $A_j$,
$$
               v(A_j(z)/A_j(z_0)-1)\ge1,
$$
by factoring $A_j$ and using $v(z_0-\gamma)\le0$ for each root
$\gamma$. At a corresponding $t$ we therefore have
$$
   |F(t,z_0)|\le |\ell|\max_j |A_j(z_0)t^j|.
$$
The maximum equals $|a|\prod_\xi\max(|t|,|\xi|)$ for
$F(Y,z_0)=a\prod_\xi(Y-\xi)$. This follows by scaling $Y$ by $t$
and using multiplicativity of the maximum coefficient norm, proved
by reducing unit-normalized polynomials modulo the maximal ideal.
Consequently for some root $\xi\ne0$,
$v(t/\xi-1)\ge1/e$. A constant polynomial would already contradict
the inequality. There are at most $e$ such discs, each containing at
most four distinct $t$ by (6). For any $t$, the polynomial $F(t,Z)$
is nonzero by the common-factor hypothesis (Bézout in one variable),
so accounts for at most $h'$ distinct $z$. This contradicts (7).
$\square$

It suffices to embed the finitely generated field of all the data
used in this argument. Even transcendental coefficients pose no
issue if the indicated conjugates persist. Embed their finite
transcendence basis over the algebraic data into $\mathbb Q_\ell$
by uncountability and then extend algebraically. For a rational
substitution $y=R(\beta)$ of degree $h'<2^d$ **over $B$** one can
instead use $C>2h'$, $M>4$ and $\ell-1>11$. Avoid the residues of
zeros and poles. All the images in the remaining group are close
in the relative metric and distinct, since $R(\beta)\notin B$ and
the field is primitive.

### 4.3 Forcing the groups of close conjugates

First specialize **only for purposes of reduction** at $a=0$. The
roots of $f$ are $k$ opposite pairs with distinct nonzero squares
$u_j$, and an additional zero when $n$ is odd. This follows from the
simple roots of $T_n$ and its parity. For an indeterminate $\lambda$
choose the same radical $w_j=\sqrt{\lambda+u_j}$ on each pair,
and $w_0=\sqrt\lambda$ on the singleton if present. Over algebraically
closed constants these radicals are linearly independent over the
rational function field of $\lambda$, by the distinct simple zeros and
independent sign changes. In particular, distinct vectors of coefficients
in $\{0,2,-2\}$ on the pairs and $\{\pm1\}$ on the singleton give
distinct sums. For the squared sums only simultaneous negation also
gives equality.

At $a=0$ the shift polynomial is $T_{4n}(iX)+8c^2-1$.
Take a rational $c_0$ avoiding the finitely many exceptions so that
the shifts are distinct and nonzero and **every** $\lambda=-z^2$
avoids all radical zeros and unintended collisions above. This is
possible since each forbidden $\lambda$ gives only finitely many
$c_0$. All these good properties persist modulo every sufficiently
large prime $\ell$, by avoiding denominators, differences of distinct
values and nonzero values in one finite number field. Choose such an
odd prime also satisfying (7) for the desired $e$. Impose
$$
                  a\equiv0,\quad c\equiv c_0\pmod\ell .
$$
Use the same group-preserving Hilbert specialization as in
[Wall-Offset-Pairs](Wall-Offset-Pairs.md) §2.4 with these extra open
conditions. [Serre, Topics in Galois Theory, Theorem 3.5.3](https://indico.math.cnrs.fr/event/11410/attachments/4760/7351/SerreTopicsGaloisTheory.pdf#page=45)
allows the places used to avoid the thin set to exclude both $\ell$
and infinity. Weak approximation gives infinitely many choices meeting
the original real conditions too. We never require the actual
characteristic-zero target to have $a=0$.

The simple roots of the reduced polynomials lift uniquely in an
unramified local extension by Hensel's lemma, as do the nonzero
square roots. Thus equal reductions of the sums or squares give
differences of valuation **at least one**, even after the coefficient
field is enlarged. For a chosen product sign, let $j$ pairs have
opposite signs within the pair. For $1\le j<k$ the following counts
of groups of equal reduction and their sizes hold:
$$
\begin{array}{c|c|c|c}
 &\text{allowed }j & C & M\\ \hline
 n=2k+1 & \text{any} & \binom{k}{j}2^{k-j} & 2^j\\
 n=2k & \text{one specified parity} & \binom{k}{j}2^{k-j-1} & 2^j .
\end{array}                                                       \tag{8}
$$
Indeed the $j$ pairs contribute zero, in two ways each. On all other
pairs the sign is visible. For odd degree the product sign fixes the
singleton's sign, while in even degree it prescribes the parity of $j$
relative to the reference roots. In even degree simultaneous negation
identifies two distinct visible patterns since $j<k$. The $M$ entries
are distinct in characteristic zero by Proposition 1.

For $k\ge6$ use $j=\lfloor k/2\rfloor$ or its successor to meet
the parity. Then $2^j>4E^2$ and
$\binom{k}{j}2^{k-j-1}>(E+1)E$, using
$\binom{k}{j}\ge k$ and $2\log_2 E\le(k-6)/2$.
For $k=5$ use $j=3,4$ as needed, and for $k=4$ in odd degree use
$j=3$. These meet (7) for $e=h'=1$. This proves Theorem 3.
**Chebyshev readout including the small endpoints.** For a
Chebyshev trinomial in $L(\beta)=(Y+Y^{-1})/2$ with $L$ fractional
linear, the cleared relation has two identical outer coefficients,
so only two residues need be discarded. Both inverse values of $Y$
solve the same sparse equation by reciprocal symmetry. They are
distinct since $L(\beta)\ne\pm1$ by degree. Thus the two discs in
§4.2 must accommodate $2M$ distinct roots. The conditions become
$C>2$, $M>4$, $\ell-1>22$ in every degree above, including $n=9$.
Choose the prime large enough for this as well. This argument uses
both inverses, so it does not apply to an arbitrary nonsymmetric
quadratic substitution in a five-term equation.


## 5. Trying a fixed offset drawing instead [proof-review]

Keep $f$ fixed over a number field $K$, now assuming only that its $n$
roots have distinct squares. The previous alternating targets satisfy
this since equality on a pair would hold on every pair by transitivity
on pairs. Let $\lambda$ vary in $K$, using $q=X^2+\lambda$.
The projective interpolants form a curve $C$ over the $\lambda$-line.
Geometrically it is the projective sign cover with branch values
$-\alpha_i^2$, as in [Wall-Offset-Ampleness](Wall-Offset-Ampleness.md)
§3. Its geometric degree is $2^{n-1}$ in **both** parities. Over a
single algebraic parameter the product sign may already be fixed.
The normalized total ramification of the moving cover is $n/2$,
since over each branch value all indices are two and there is no
ramification elsewhere.

**Theorem 4.** Take any finite list of fixed nonconstant maps of smooth
projective geometrically integral curves over $K$,
$R_i:X_i\to\mathbb P^1_\lambda$, with degrees $D_i$ and genera $g_i$.
If
$$
                 \frac n2>2+\sum_i\left(2+\frac{2g_i-2}{D_i}\right), \tag{9}
$$
then at only finitely many $\lambda\in K$ can one choose points
$P_i$ over $\lambda$ such that a projective interpolant exists over
$K(P_1,\ldots,P_l)$. They need not have full degree or be chosen by
any fixed formula. If the target stays irreducible over the solvable
closure of the point field, one may allow that closure for the
interpolant too. Indeed projective uniqueness in the field algebra
over that quadratically closed field and normality give descent by
[Wall-Offset-Pairs](Wall-Offset-Pairs.md) §1.5.

*Proof.* Work off the finitely many branch values. Construct finite
covers $U$ whose sheets are any nonempty subset of the tuples of
sheets of the $X_i$, each selected tuple labelled by one sheet of $C$.
For instance form ordered lists without repeated tuples and quotient
by permutations of the list. A successful choice gives a $K$-point
on one such cover by taking its whole Galois orbit of tuples with the
transported labels. They are well defined since the label is over
the point field. If infinitely many inputs work, some smooth completed
geometric component $U_0$ has genus at most one by
[Faltings's theorem](https://web.math.princeton.edu/~kascher/Montreal_notes.pdf#page=4)
after a finite extension of constants.

Mark one selected tuple on $U_0$ and take any connected geometric
component $Z$ of this incidence cover, again completing and normalizing.
It maps to $C$ by the marked label. It is also a component of the
fibre product of $U_0$ and all $X_i$ over the parameter line. Indeed
on the open set marking is a union of sheets of this product preserved
by continuation, with no extra choice once the tuple is marked.

For a connected cover $Y$ set
$r(Y)=2+(2g(Y)-2)/\deg(Y)$ with degree over the common line. At
each branch value its contribution to $r(Y)$ is the mean of
$1-1/a$ on the sheets, where $a$ is the local cycle length.
This is Riemann–Hurwitz. Domination implies $r(Z)\ge r(C)$
since the projected cycle length divides the original one.
In a fibre product the cycle length is the least common multiple,
so $1-1/\operatorname{lcm}(a_i)\le\sum(1-1/a_i)$.
Each projection from a transitive component to a transitive factor
has constant fibre size, so taking means is valid even for this
one component. Thus
$$
        n/2=r(C)\le r(Z)\le r(U_0)+\sum_i r(X_i)\le 2+\sum_i r(X_i).
$$
This contradicts (9). $\square$

**Applications to actual pencils.**

* Every fixed rational function of one rational parameter, of
  **any degree**, satisfies (9) for $n\ge8$. This includes any fixed
  half-angle rational function giving $\lambda$ in Engine S. No
  distinctness or regularity of critical values is needed.
* Use the slope curve from [Wall-Offset-Sweeps](Wall-Offset-Sweeps.md)
  §3 with $r\ge1$ distinct positive monic quadratics $Q_j$,
  $w_j^2=Q_j(u)$, and cut a fixed
  $G(u)+\sum_j d_j B_j(u,-1)^t/w_j$ by **any** nonzero real
  linear projection equal to $\lambda$, omitting terms with
  $d_j=0$. Here $G$ is the cubic base of the offset construction
  or zero and $B_j$ the positive matrices there. A fixed affine
  change of the cut level is harmless. The cover of the slope line
  has degree $2^r$, with $2r$ simple branch values of inertia two.
  Hence $2g-2=(r-2)2^r$. Over a zero of $Q_j$ the $j$th term
  contributes a simple pole at each of the $2^{r-1}$ points.
  Indeed the projected numerator is a nonzero real linear polynomial
  or constant since $B_j$ is invertible, so cannot vanish at a nonreal
  root. No other term has a pole there. Thus $D\ge r2^r$ and
  $2+(2g-2)/D<3$, including $r=1,2$. This proves finiteness for
  **every $n\ge10$**, at arbitrary offset depth and in every direction.
  Using the whole point field even allows arbitrary rational readout
  of all radicals. The permitted geometry is exactly the signed-offset
  and slope recovery construction there.

These are tests for the quadratic parameter itself as level, with
fixed pencils over a fixed number field. In particular the argument
does **not** put all the $\lambda=-z^2$ from varying rational pairs
$(a,c)$ in one number field. It also does not apply to a second
drawing with freely varying coefficients from the first. Theorem 3
addresses the actual moving Chebyshev examples directly but only for
the indicated scalar substitutions.


## 6. Returning to the construction after (2) [proof-review]

We can actually reduce the one-quadratic problem by a factor of four
in degree. This also gives a test of the smaller scalar. Assume the
hypotheses of [Wall-Offset-Pairs](Wall-Offset-Pairs.md) Theorem 3,
$n\ge9$. Use (2) for all real roots and let $B_1$ be the solvable
closure of $B$ with those roots adjoined. Its real part is available
in $P$. Indeed the intermediate $t$ and the power coordinates in (2)
are already in this field by the inverse formula, and the complex
radicals for solvable closures are available by polar coordinates as
in [Wall-Offset-Sweeps](Wall-Offset-Sweeps.md) §1. Put
$$
 I=\{i:\alpha_i\notin\mathbb R\},\quad |I|=d=2m,\qquad
 f_0=\prod_{i\in I}(X-\alpha_i),\qquad
 U=\sum_{i\in I}r_i,\quad \tau=U^2,\quad R=\sum_{i\notin I}r_i .
$$
Here $r_i$ are real-compatible as in §2. The real number $R$ is
already drawable. Fix the product sign on the residual rows by taking
the **positive** square root of $\operatorname{Norm}_{f_0}(q)$.
This sign is necessary for conjugate choices because each pair
contributes $|r_i|^2$.

**Proposition 5.** The scalar $\tau$ generates a primitive projective
field of degree $2^{d-2}$ over $B_1^+=B_1\cap\mathbb R$. The original
$\beta$ has degree $2^{d-1}$ over this same base. Drawing **one positive**
real root of the residual polynomial from §2 with input $(f_0,q)$
and positive product sign suffices. Use
$$
                    \beta=(R\pm\sqrt{\tau})^\nu .                \tag{10}
$$
Both signs produce valid generators. The real target signs can be set
to give either specified original product sign. For a preassigned
choice of residual signs one needs the corresponding $\tau$ and
choice of square root in (10).

*Proof.* In the signed splitting field over $B$, fixing the real
rows of the target gives $V_n\rtimes A_d$ where $V_j$ denotes the
even signs on $j$ letters. Its derived subgroup is $V_d\rtimes A_d$,
with signs supported on $I$. In fact $A_d$ is perfect and the
commutators between even signs and $A_d$ generate all pairs of
residual signs. To obtain a pair subtract from a sign on one real
and one residual row its translate moving the latter. The derived
subgroup is itself perfect since differences of overlapping pairs
of residual signs again give all pairs. Thus passage to $B_1$
leaves precisely this subgroup, by the maximal solvable quotient.
For independent columns the same argument works in each column.

The stabilizer calculation now gives the full residual orbit of
the squared sum modulo simultaneous negation. Section 2 applies
with no real row needed for its sign and trace argument. There are
$2^{d-2}$ values and the quotient of $V_d$ by constants is irreducible
under $A_d$ by [Wall-Offset-Pairs](Wall-Offset-Pairs.md) §1.1.
On the original $\beta$, no nonidentity residual sign acts trivially,
since real rows are fixed and at least one is present. Hence its orbit
has $2^{d-1}$ values. All these degrees agree with the real degrees
as before. Also $\tau$ belongs to the field of $\beta$ by stabilizers
or by using (4) on the known real rows. To see the latter explicitly,
recover $S=r_i/v(\alpha_i)$ at a real row with known $r_i$, then
$\tau=(S-R)^2$.

For real $\tau$, conjugation preserves the residual sign vector up to a
common sign. A positive square means that the sum is real and the sign
vector is fixed, by independence over $N$. A negative square means
that the sum is purely imaginary and the sign vector is negated.
In the first case there are $2^{m-1}$ projective choices. In the
second each pair has opposite signs, allowed only for $m$ even, in
which case there are again $2^{m-1}$. No sum vanishes. This proves
(10) and explains why a negative root is insufficient for this
particular prescription. $\square$

**Can Engine S now give this smaller scalar?** Theorem 3 holds also
for $\tau$ over $B_1$ with $k$ replaced by $m=d/2$, simultaneously
with its assertions about $\beta$, on a suitable infinite subfamily
in each degree $n\ge9$. For $m\ge5$, use the same place as in §4.3.
Position the real rows in its reduction at the singleton for odd $n$
or at one opposite pair for even $n$. This is a choice of embedding
for the calculation. The $A_n$ action over $B$ is transitive on
ordered pairs and fixes the shift, so this is permissible. Extend
the embedding to $B_1$ and all finite data. There remain $m$ opposite
pairs in reduction, independently of how conjugation pairs them
over the reals. Apply the even row of (8) to $f_0$. Both possible
local product parities were covered.

For $m=4$ one needs an extra argument since a group of four close
values does not exclude five terms. At a second sufficiently large
odd prime $p>23$ impose $a,c\equiv0\bmod p^4$, again allowed by
the specialization argument. Now $g$ reduces to $T_{4n}(iX)-1$,
with a double zero at each zero of $T_n(iX)$ by
$T_4(Y)-1=8Y^2(Y^2-1)$. All distinct roots of these fixed
polynomials stay separated modulo $p$ after excluding finitely many
primes. Embed the selected shift so it reduces to one of the nonzero
target roots, possible by transitivity on the shifts and reduction
of the whole factorization with unit leading coefficient.
Put the real rows away from this pair as above. The actual shift
is at distance of valuation at least two from that fixed root,
by evaluating the unperturbed polynomial at the shift and factoring
at the double zero. The actual target roots are at distance of
valuation at least four from their corresponding unperturbed roots.
Thus on one residual pair the two radicals have valuation at least
one. On each other pair they can be matched to the same nonzero
reference radical up to sign to precision at least one.

On the three other pairs take exactly two cancelling pairs and one
visible pair. The two signs on the vanishing pair are subject only
to product parity. For each visible pair this gives $2^2\cdot2=8$
distinct values after fixing its visible sign to remove simultaneous
negation. There are three distinct residues of the squared sum,
$4(\lambda+u_j)$ in the residue field, one for each visible pair.
Thus $C=3$, $M=8$ work in (7) for $e=h'=1$. This completes the
smaller-scalar test, including the reciprocal Chebyshev case by the
same two-disc argument. In particular adjoining the real roots and
taking all solvable steps has not made a direct fractional linear
half-angle readout of $\tau$ possible in these examples.

**Break point.** One positive residual root permits (10), followed by
(4) and interpolation for the original form. The unresolved input now
has a target algebra of even degree $d$ with **no real rows**, a
specified positive product, and an affine step of degree $2^{d-2}$.
This replaces the original $2^d$ step only after legally acquiring
the real target roots. A primitive signed-offset slope construction
giving it would expose all positive sign patterns by §3 and hence
the full splitting. The local obstruction leaves general changes of
generator and other intersections open. No result here rules out
unrestricted $P$ towers or changes the real-closedness status for
$P,M_8,M$.


## 7. Verification and scope

[Exact checks](scripts/WALL_offset_generators.py) [exact] with Python
3.12.2 and SymPy 1.12 passed in ten groups. They cover the crossings
and supports, the derivative and trace identities, the six partition
labels, the local determinant including exponents congruent modulo
prime powers, the collision counts, the Gauss norm, the incidence
estimate and the residual signs. In the finite reduction test
$a=0,c=1/4$ at the prime $1099511629921$ all $18$ and $20$ values
of $\lambda$ in degrees nine and ten respectively give distinct
visible patterns before squaring. The separate $c=0$ test checks
the double zeros and the three groups of eight values. These are
checks of the local inputs and do not assert the global Galois group
at a degenerate specialization.

[The decoder](scripts/WALL_offset_resolvent.py) [exact] passed both
trace and square identities on the full quotient for the two parity
tests $(n,a)=(5,1/2),(6,-19)$, $q=X^2+1$, both product signs.
For the odd test the nonzero exponents of $D$ are
$\{16,14,12,11,10,\ldots,0\}$ and for the even test all $0,\ldots,16$.
These test quadratics check identities only. No root step for a
general degree-sixteen polynomial is used. The three preceding
scripts [ampleness](scripts/WALL_offset_ampleness.py),
[sweeps](scripts/WALL_offset_sweeps.py) and
[pairs](scripts/WALL_offset_pairs.py) passed their nineteen checks.

All general arguments are [proof-review] pending independent audit.
In particular the local-to-global specialization and the incidence
argument are paper proofs. No new Lean work was undertaken.

