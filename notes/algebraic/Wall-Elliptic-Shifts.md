# Two rational shifts in the given field and unramified square tests

2026-12-21 · Codex (GPT-6) · Front 4 · Full $P$ route

**Theorem 1 [proof-review, external theorem in §1].** Let $K=\mathbb Q[x]$
be the presented field of a totally real irreducible polynomial with group
$S_n$, $n\ge9$. There are distinct **fixed positive rational** $A,B$ such that
$$
 Y=s^2,\qquad Y+A=r_A^2,\qquad Y+B=r_B^2,\qquad
 \mathbb Q[Y]=K,\qquad s,r_A,r_B\in K                         \tag{1}
$$
can be constructed with the $n$ conjugates of $Y$ in **any prescribed
positive open box**. One can prescribe $B/A$ in any open subinterval of
$(1,\infty)$ before choosing the pair. All witnesses are polynomials in
the original class $x$ with rational coefficients. One can even require
the $s$ coordinates in arbitrary open real intervals.

This supplies a second simultaneous form for the absolute symmetric
target in [Wall-Sym, Theorem S′](Wall-Sym.md) in **all degrees**.
It lowers the number still needed in
[Nearby Poles §4](Wall-Nearby-Poles.md) from $n-4$ to $n-5$. It uses
unbounded arithmetic search, the option left by
[Joint Witness §4](Wall-Joint-Witness.md). The
[earlier two-square construction](../imports/codex-2026-12/workspaces/2026-12-12_can/outputs/two-squares.md)
used a special quartic in degree nine and allowed a base extension.
Here a twist of a split cubic works over the rationals.

**Theorem 2 [proof-review].** For a finite list $S_0$ of rational primes
chosen in advance, we can simultaneously arrange (1) and the following.
Take $k=n-5$ for $n\ge10$, $k=5$ for $n=9$. There is a totally real
auxiliary field $J=\mathbb Q(t)$ of degree $k$ with $t$ totally positive,
with splitting group $S_k$ independent of the target. For $p=n\bmod 2$
put $F=KJ$ and
$$
                   d=t^p(Y+t)\in F.                           \tag{2}
$$
Both norms to $K,J$ are squares. **Every finite valuation of $d$ is even.**
It is a square in all completions over $S_0$, over 2 and at infinity.
Thus the remaining quadratic extension is everywhere unramified
and corresponds to an **ordinary ideal class character**, trivial
also on the extended classes of both subfields. If this character
vanishes, all real roots are acquired after the degree-$k$ equation.
For example, it suffices that the classes from the two subfields
and the primes over the prescribed places generate $\mathrm{Cl}(F)/2$.
For even $n$ there is a weaker test in §5.

**An independent version [proof-review].** The entire unramified
construction works without the new finiteness theorem, for **any**
totally real input field. Use just the first square and
$k=n-4$ for odd $n$, $k=n-3$ for even $n$. Alternatively §6 gives two
smaller equations of degree at most $\lceil n/2\rceil+1$ and one
comparison of characters. This also needs no rank theorem.

None of these results proves that the character vanishes or that
the comparison succeeds for any given input. The preparation uses
only number-field arithmetic. Drawing a general helper of degree
above eight is a separate prerequisite or a recursive task.

## 0. Mechanism and relevance gate

The uniform question is whether two positive definite forms can
be made actual squares at a common primitive slope for **each**
totally real symmetric input, while retaining the whole-product
and norm construction of [Reciprocal Lift §4](Wall-Reciprocal-Lift.md).
One elliptic point outside the rational subgroup modulo torsion
should supply the independent motion of the conjugates. Another
rational point should supply the diagonal motion. If varying twists
cannot separate the two rank parities or the real motion has a
missing direction, the proposed proof fails. Even density by itself
does not justify Hilbert specialization on this sequence of points.
We therefore require a full symmetric group along a **different**
one-variable family after fixing the point.

For the remaining square test, try a power substitution in the
leading coefficient. The possible failures are a loss of the group,
an odd valuation at a denominator or at a collision of two roots,
or ramification at 2. Success moves all remaining arithmetic in
this test to the unramified part, with a specified quotient of the
ordinary class group sufficient for acquisition. The exact controls
in §7 test these proof steps. The test for the full wall is still
whether one can force enough individual witnesses for the given field.

## 1. Two independent changes of rank parity [proof-review]

**Arithmetic input.** I use the statement for abelian varieties over
number fields of the December 19, 2026 OpenAI preprint
[Finiteness of Tate–Shafarevich groups](https://github.com/openai/math/tree/main/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026).
Its [formalization guide](https://github.com/openai/math/blob/main/lean/docs/386.md)
reports the number-field finiteness result. This use is by citation.
I have not audited that manuscript or replayed its external formalization.
The [comparator challenge](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ShaAV.lean)
is a statement file. No result here is tagged as a Lean proof in this repository.
Exactly the part needed is finiteness of the 2- and 3-primary parts
for our elliptic curves over $\mathbb Q$ and $K$. All their 2-torsion
is rational. Thus [Dokchitser–Dokchitser, Theorem 1.2](https://arxiv.org/pdf/0906.1815#page=2)
gives $(-1)^{\mathrm{rk}\, E(L)}=w(E/L)$ for $L=\mathbb Q,K$.
One can use just 2-primary finiteness via the 2-isogeny parity theorem.
Only §§1–2 use this recent input.

Choose distinct primes $\ell_0,\ell_1>3$ away from the discriminant
of an integral presentation, with Frobenius types identity and
transposition in the natural action. Chebotarev gives both, and
factorization modulo primes finds them. Their numbers of primes
in $K$ are $n,n-1$. In practice take **any** even and odd
Frobenius permutations. Their cycle counts have these same
parities, and one only needs the quadratic residue symbol of the
discriminant since Frobenius acts on the Vandermonde by its sign.
Avoid primes dividing the leading coefficient as well.
Take rational $b>1$ in the required interval
with positive valuations at both primes, by weak approximation.
Use
$$
 E:\quad y^2=X(X+1)(X+b),\qquad
 E_d:\quad y^2=X(X+d)(X+bd).
$$
Here $d$ is temporarily the positive rational twist parameter.
At both primes $E$ has split multiplicative reduction. Indeed the
reduction has node with tangents $y=\pm X$, and $c_4=16(1-b+b^2)$
is a unit. This persists over all the completions above them.

For each subset of these primes let $m$ be its product. Choose a
new prime $q$ away from $6$, the bad primes of $E$, the selected
pair and the discriminant of $K$, such that $d=mq$ is $1$ modulo
8 and $1$ modulo every odd bad prime outside the subset. Dirichlet's
theorem applies to the inverse of $m$ modulo this product of coprime
moduli. We can include 3 if it is good. The twist is locally trivial
at all unselected bad primes and at infinity.

At each selected prime the twist now has additive potentially
multiplicative reduction, with local sign $(-1/\mathbb F_{\ell^f})$
at residue degree $f$, where this denotes the quadratic character
of $-1$. Indeed $j$ still has negative valuation and the integral
twist has $v(c_4)=2$ and cuspidal reduction. At $q$ the twist of
good reduction has minimal discriminant valuation 6 and the same
sign formula. The base changes are unramified at these primes.
See [Cowland Kellock–Dokchitser, Theorem 2.3(ii)–(v),(vii)](https://arxiv.org/pdf/2303.07883#page=5).
The product of these new signs over $\mathbb Q$ is $+1$ because
$mq\equiv1\bmod4$. Over $K$ it is the $n$th power of the same
product since the residue degrees sum to $n$ at each prime.
Other good primes stay good. Removing the **old** split multiplicative
signs therefore changes the two global signs by the following vectors
in $\mathbb F_2^2$, using 1 for a sign change,
$$
                    (1,n),\qquad (1,n-1).                    \tag{3}
$$
They are independent for both parities. Thus one of the four
curves has odd rank over $\mathbb Q$ and even rank over $K$.
Its rational rank is positive and the rank over $K$ is strictly
greater. This argument works for any doubly transitive action
containing an odd permutation by replacing $n-1$ by the number
of its cycles. The symmetric case is enough here.

## 2. Turning the rank gain into the two squares [proof-review]

Set $A=d,\ B=bd$ for a successful twist. Let $N$ be the normal
closure of $K$. Take $P_0\in E_d(K)$ outside the rational span of
$E_d(\mathbb Q)$ modulo torsion, and $Q\in E_d(\mathbb Q)$ of infinite
order. For some integer $j$, the point $P_1=P_0+jQ$ has nontorsion
trace because the traces change by $nQ$. In $E_d(N)\otimes\mathbb Q$
send the basis of the permutation module to the conjugates of $P_1$.
The constant line has nonzero image by the trace. The sum-zero
module is irreducible and has nonzero image. Indeed if the image
were zero then all conjugates would agree modulo torsion, and
averaging would put $P_1$ in the rational span. For $S_n$,
subtracting a transposition from a vector with unequal entries
generates a difference of basis vectors and hence the whole
sum-zero module. The two nonisomorphic summands therefore inject.
For the doubly transitive variant use the two orbits on ordered
pairs, giving endomorphism algebra of dimension two.

The tuples of conjugates of $[2j]P_1$ are dense in the product of
$n$ copies of the real identity circle. A proper closed subgroup
of a torus is killed by a nonzero integral character, which would
give a relation among the doubled conjugates on this same real
elliptic curve, contrary to the injection. This is the character
form of Kronecker's theorem. All embeddings here are real.

For a finite point $U=(X,y)$ with $y\ne0$, use $e=0,-A,-B$
and let $e',e''$ be the other two roots. Put
$$
 w_e(U)=\frac{(X-e)^2-(e-e')(e-e'')}{2y},\qquad
                       w_e(U)^2=x([2]U)-e.                  \tag{4}
$$
The tangent formula after translating $e$ to zero gives the
identity. In particular use $U=[2j]P_1$ and set
$s=w_0(U)$, $r_A=w_{-A}(U)$ and $r_B=w_{-B}(U)$.
As $U$ traverses the positive branch $X>0,\ y>0$ of the identity
component, $w_0$ goes continuously from $-\infty$ to $+\infty$.
This proves the real assertion. Take the squared coordinates
distinct to ensure primitivity of $Y$.

**Implementation without a rank oracle.** Search the four curves in
parallel by enumerating rational power-basis vectors for $X,y$,
checking the curve equation and (4) in the quotient. One may
instead enumerate rational $b,d$ and triples satisfying (1)
directly. Test the basis determinant and the requested strict
inequalities by isolation. For a fixed pair usable in every box,
one can certify the trace and a difference of conjugates are
nontorsion by reductions at two good residue characteristics
and multiplication by a resulting torsion bound in the number
field. No bound on the height of this search is asserted.
Store $x$ as a polynomial in $Y$ by inversion of the basis matrix.

**Independent starting point.** All of §§3–6 work with just
$Y=s^2$ primitive and dense positive slots. If one extra form is
needed, take $u\in K^\times$, $s=(u-u^{-1})/2$ and
$r=(u+u^{-1})/2$. Then $Y+1=r^2$, and the positive real $u_i$
range independently by density of the rational coefficient
vectors in the real power basis. These variants require no external
rank input.


## 3. Specialize along a line after fixing the generator [proof-review]

The following range covers all applications below,
$$
\lceil n/2\rceil\le k\le n-3,\qquad
 k\ \text{odd if }n\ \text{is even}.                         \tag{5}
$$
In particular $k\ge5$. Write $p=n\bmod2$, $r=k-\lceil n/2\rceil$,
$h(Z)=\prod_{j=1}^r(Z-j)$, $H=Z^p h^2$ and
$D(Z)=\mathrm{Norm}_{K/\mathbb Q}(Z-Y)$. Let $R_*$ be the monic
polynomial part of $\sqrt{DH}$ at infinity, found by matching down
through degree $k$ in the square. For a variable $a$ set
$$
 E=R_*^2-DH,\quad R=R_*+a/2,\quad
 G_a=R^2-DH=E+aR_*+a^2/4,\qquad a=u^{2k}.                    \tag{6}
$$
Thus $\deg E\le k-1$ and the leading coefficient of $G_a$ is $a$.
We will have $\deg E=k-1$ and all the roots of $G_a$ distinct
negative reals $-t_i$ with $t_i\notin\{A,B\}$, or avoiding any
fixed finite list.

**Real box.** Here is the argument of
[Reciprocal Lift §4](Wall-Reciprocal-Lift.md) with the endpoints
of (5) included. Use a monic $g$ of degree $k$ with distinct
negative roots avoiding the forbidden values, and a monic $L$
of degree $n-k$ with simple positive roots away from $H=0$.
Interpolate $V^2\equiv g\bmod H$ with $\deg V<\deg H$, taking
$V$ opposite in sign to $L$ at the roots of $H$ and matching the
first derivative at double roots. Use $V=0$ if $H=1$. Set
$$
 R=HL+\epsilon V,\qquad
 D=(R^2-\epsilon^2g)/H
   =HL^2+2\epsilon LV+\epsilon^2(V^2-g)/H .
$$
For small positive $\epsilon$ the signs at the roots of $H$
are negative, with nearby fixed positive test points of positive
sign on both sides, only on the right for zero. Each simple
zero of $L$ has a nearby zero of $R$ where $D$ is negative and
positive signs at fixed endpoints. These $2r+p+2(n-k)=n$
changes account for all roots. Recover (6) with $a=\epsilon^2$.
There is consequently an open box for the positive slots of
$Y$ and for $u>0$. No rationality of this particular real
interpolation is needed.

**Lemma 3.** For $D$ in a nonempty Zariski open set of monic
degree-$n$ polynomials, $G_{u^{2k}}$ has geometric group $S_k$
over the $u$-line.

*Proof.* First take the $a$-line. On the smooth completion of
$v^2=Z^p D(Z)$ consider $a=2(hv-R_*)$. Take $D$ separable and
coprime to $ZH$. The function has a pole of order $k$ on the
negative sheet at infinity. On the other sheet
$hv-R_*=-E/(hv+R_*)$. Generically the coefficient of $Z^{k-1}$
in $E$ is nonzero since it varies with the coefficient of
$Z^{n-k-1}$ in $D$ with slope $-1$. Thus the function has a
simple zero there. Its degree is $k$, and $Z$ generates the
cover since $v=(R_*+a/2)/h$.

Every finite branch value is generically simple, and none is zero.
At $v=0$ the local parameter is $v$ and $h\ne0$. At a zero of
$h$, the two derivatives $2(h'v-R_*')$ are nonzero for general
$D$, since its constant coefficient varies $v^2$ there while
fixing $R_*$. These two points can have equal $a$ without
ramification. Elsewhere at finite $Z$ with $v h\ne0$,
$\partial_aG=R_*+a/2=hv\ne0$ on the curve, so multiplicity
as a root in $Z$ detects ramification. Vary the coefficients
of $D$ of degrees $0,\ldots,n-k-1$ without changing $R_*$.
Multiplication by $-H$ preserves jet interpolation there.
A triple root gives three independent conditions with two free
values $Z,a$. A double root at $a=0$ gives two with only $Z$ free.
If $n-k\ge4$, two different double roots give four independent
conditions with three free values $Z_1,Z_2,a$.

For $n-k=3$ write $D=D_{\rm hi}+D_{\rm lo}$ with the latter
of degree at most two. The two first jets of
$(R_*+a/2)^2/H-D_{\rm hi}$ must interpolate to a quadratic
$D_{\rm lo}$. This determines it uniquely and requires the
cubic coefficient of the Hermite interpolant to vanish. This is
a genuine equation in $Z_1,Z_2,a$. Its $a^2$ coefficient is
one quarter of the cubic coefficient for $1/H$, nonzero
generically since as $Z_2\to Z_1$ the latter tends to
$(1/H)'''(Z_1)/6$. Here $H$ has degree $n-6>0$.
The allowed triples thus have dimension at most two, too small
to fill the three low coefficients.

Each projection therefore misses a nonempty open. These counts concern the smooth
cover, so the extraneous collisions over $h=0$ do not enter.

Over $\mathbb C$ the loops around the finite branch values
generate the monodromy, since the loop at infinity is the inverse
of their product in suitable order. They are transpositions and
act transitively by connectedness. Their graph is connected,
giving $S_k$. The splitting cover is unramified at zero whereas
the cyclic base change $a=u^{2k}$ is totally ramified there,
as is every nontrivial intermediate cover. The intersection is
trivial, giving the assertion. $\square$

Choose $Y$ from §2 in the real box **off** the exceptional closed
set. This is possible since the distinct positive roots are local
coordinates for the coefficients of $D$. All the open conditions
in the proof are testable by polynomial arithmetic, or dovetail
the searches below. The free variable $u$ is now independent of
how the generator was obtained. By
[Hilbert irreducibility with weak approximation, Serre §§3.3–3.5](https://indico.math.cnrs.fr/event/11410/attachments/4760/7351/SerreTopicsGaloisTheory.pdf#page=45)
one can choose rational $u$ in the interval satisfying any finite
list of nonempty local open conditions and retaining group $S_k$
over any fixed finite normal extension of $\mathbb Q$. Include $N$
and any earlier helper splitting fields. Indeed over those
constants the geometric group is still full, so one specializes
the compositum over $\mathbb Q$. This avoids using Hilbert
irreducibility on an elliptic sequence. In particular one can
repeat the construction at this same $Y$ with disjoint helper
orbits. Avoid repetitions of shifts by deleting finitely many
values, since (6) is quadratic in $a$ at each fixed $Z$.

## 4. Making the entire remaining square test unramified [proof-review]

Write $t=t_1$, $J=\mathbb Q(t)$, $F=KJ$ and $d=t^p(Y+t)$
as in (2). Disjointness gives $[F:\mathbb Q]=nk$. First,
$$
 \begin{aligned}
 N_{F/J}d&=t^{pn}(-1)^n D(-t)
          = t^{p(n-1)}(R(-t)/h(-t))^2,\\
 N_{F/K}d&=\left(\prod_i t_i\right)^p R(Y)^2/a .
 \end{aligned}                                                \tag{7}
$$
For $p=1$ the product is $G_a(0)/a=R(0)^2/a$. Both norms are
squares since $a=u^{2k}$. All factors are positive at every
real embedding when required for the square test.

Choose a finite $S$ containing $S_0$, 2, all denominators in
$D,R_*,E$, and all primes where any of the following nonzero
numbers fails to be a unit,
$$
     D(0),\quad \operatorname{disc}(D),\quad
                      [Z^{k-1}]E.                             \tag{8}
$$
Add any desired primes before applying Hilbert specialization.

**Places over $S$.** At each rational prime in $S$ take $|u|$
sufficiently large locally. In $G_{u^{2k}}(-u^2 T)/u^{4k}$ the
coefficientwise limit is $(-1)^k T^k+1/4$. All its roots are
nonzero. In every extension the roots $T=t/u^2$ and their
inverses are uniformly bounded by the leading and constant
coefficients. Consequently $Y/t$ tends uniformly to zero in
every compositum with a target slot, and
$$
                (-1)^{k+1}4T^k\longrightarrow1.
$$
Here and below proximity is measured with the absolute value
extended from the rational prime. A unit $1+\eta$ with
$|\eta|<|2|^2$ is a square in the field containing it by Hensel's
lemma. For $p=1$ use $d=t^2(1+Y/t)$. For $p=0$, $k$ is odd,
so $4T^k$ is a square and $T$ is a square in its own local
field. Thus $t(1+Y/t)$ is a square too. This covers 2 even
when the limiting roots coalesce modulo the prime. The finitely
many large-size conditions are compatible with the real interval
in §3.

**All other finite places.** Use integral additive valuations,
first on $J$. At a prime outside $S$, $D$ has integral
coefficients, unit discriminant and unit constant. Every $Y_i$
is a unit and different slots remain distinct in residue fields
after passage to a common splitting field.

* If $v(u)<0$, the same rescaling as above has integral
  coefficients and unit leading and constant terms. Therefore
  $v(t)=2v(u)$ is even.
* If $v(u)=0$, $G_a$ has unit leading coefficient and integral
  coefficients, so $v(t)\ge0$.
* If $v(u)>0$ and $v(t)<0$, the coefficient in degree $k-1$
  is a unit by (8), and all lower coefficients are integral.
  In the root equation the two leading terms must tie.
  Thus $v(t)=-2k v(u)$, again even.

For $v(t)<0$ this proves even valuation of $d$ in $F$. For
$v(t)>0$ only $p=1$ needs attention. Then $(-t)h(-t)^2D(-t)$
is a nonzero square by (6) and $D(-t)$ is a unit, so $v(t)$
is even. For $v(t)=0$ use the first norm in (7). Of all the
factors $Y_i+t$, at most one can have positive valuation since
$D$ has unit discriminant. More precisely the algebra defined
by $D$ over the local integer ring of $J$ is finite étale.
A residue root $-t$ gives a single degree-one factor by simple
lifting. Only that factor can contribute to the valuation of
the norm. Its valuation is even. This proves the claim in every
completion of $F$. At odd residue characteristic an element of
even valuation defines a split or unramified quadratic algebra
by removing the square of a uniformizer power.

Thus **no prime outside the chosen list can introduce ramification**.
This statement does not assert the square test passes at every
prime. Unramified nonsplit quadratic algebras are still possible.


## 5. What is enough for a drawing [proof-review]

Use ordinary ideal class groups, written additively. Denote extension
of ideals by $i_L$ for $L=K,J$. Form
$$
 C=\mathrm{Cl}(F)/
 \big(2\mathrm{Cl}(F)+i_K\mathrm{Cl}(K)+i_J\mathrm{Cl}(J)+
                   \langle[\mathfrak P]:\mathfrak P\mid S\rangle\big).
                                                               \tag{9}
$$
Here $\mathfrak P\mid S$ means above any prime of $S$.
The Artin character $\chi_d$ of $F(\sqrt d)/F$, taken as zero
in the split case, belongs to $C^\vee=\mathrm{Hom}(C,\mathbb F_2)$.
Indeed §4 gives the ordinary class character and the splitting
over $S$, by the
[Hilbert class field theorem](https://www.math.mcgill.ca/darmon/courses/18-19/cft/refs/kedlaya.pdf#page=23).
For an ideal class of $L$ take a representative prime to 2, the
relative discriminant and the numerator and denominator of $d$.
At each prime of this representative, the product of the
quadratic residue symbols on factors above it equals the
quadratic symbol of $N_{F/L}d$. This follows from the finite
field norm formula and unramified factorization of the prime.
It is 1 by (7). Hence both extended subgroups are killed.

In particular **$C=0$ suffices**. More generally test just this
character on generators of (9), or factor $V^2-d$ directly over
$F$. Vanishing is exactly $d\in F^{\times2}$, by class field
theory. A square root gives $Y+t$ square up to the positive
scalar $t^p$ in $J$. A weaker sufficient condition is that
$\chi_d$ be pulled back from an ordinary quadratic class character
of $J$ by ideal norm. The corresponding totally real unramified
extension is $J(\sqrt b)$ for a totally positive $b$ (allow $b=1$).
Its base change has the same character by the residue degree
formula on primes outside a finite set, so $d/b$ is square in $F$.
For even $n$ one may use any projective witness
$Y+t\in J^\times F^{\times2}$, whether or not obtained this way.
For odd $n$ the norm fixes the scalar class and a projective
witness already makes $d$ square.

**Acquisition.** With the $t_i$ drawn, transport a witness to all
$t_i$ while fixing $K$. All scalar square roots needed are real.
Over the compositum of the helper splitting field and those scalar
roots, the two forms (1) and the $k$ forms $T^2+t_i$ give
at least $n-3$ distinct forms square at $s$. With just the
independent first form choose $k=n-4$ in odd and $n-3$ in even
degree as stated above. If the degree over the available constants
falls, retain the actual factor and enough of the forms.
[Nearby Poles, Theorem 1](Wall-Nearby-Poles.md) gives the isolated
crossing and circle readout. The placement characteristic
polynomial in actual degree $n'$ is
$T^{n'-3}(T^2-a'T+b')$, with possible nonzero degrees
$n'-1,n'-2,n'-3$ only, or there is a direct line kernel.
For $n'\le8$ one can use the real degree-eight rule.
Recover $x$ in the stored $Y$ basis. All input real embeddings
are covered. See [the inventory](ledger/FRONTS/engines-and-ppt-primitives.md)
and [Defs](../../Pptc/Defs.lean). The helper polynomial is a
general polynomial of degree $k$ and may have all degrees
$0,\ldots,k$ present. Through eight the toolkit supplies it.
Otherwise the stated readout requires solving that smaller
totally real equation. No trinomial conclusion follows.

## 6. Two equations of about half the degree [proof-review]

Here one need not force a character to vanish. Use (5) with
$k=\lceil n/2\rceil$ increased by one only if $n$ is even and
that integer is even. This still satisfies (5) for $n\ge9$.
Construct two disjoint orbits of this size at the same primitive
positive $Y$, with splitting fields jointly independent over
$N$. No prior forms are needed, so one can just choose $Y$ in
$K$ with slots in the real box. Use (6) twice after fixing $D$.
Write $t_i$ for one orbit, $v_j$ for the other, and $B_0$ for
the compositum of their splitting fields.

**One sufficient test** is equality of the two unramified
characters of §5 after pullback to $K B_0$. It also suffices to
have
$$
       (Y+t_1)(Y+v_1)\in B_0^\times (K B_0)^{\times2}.       \tag{10}
$$
Equality implies (10) by removing $(t_1 v_1)^p$. One can test
equality already over $K(t_1,v_1)$ as a sufficient condition.
In this variant both characters can be nonzero before comparison.
An equality test is not a claim that nonzero matches exist.

In fact (10) transports to **every** pair by independent
permutations fixing $K$. Hence all $2k$ linear factors have
the same square class up to scalars. This conclusion suffices
even if that class is nontrivial. Order the shifts, let $l,h_0$
be the smallest and largest, and set
$$
             r^2=(Y+l)/(Y+h_0).
$$
This is a square in the presented algebra after absorbing a
positive scalar root in the constants. For each intermediate
shift $b$ we have
$$
          r^2+\frac{b-l}{h_0-b}
        =\frac{h_0-l}{h_0-b}\,\frac{Y+b}{Y+h_0}.
$$
Thus $2k-2\ge n-2$ distinct positive definite forms are
square at $r$ after the same kind of scalar preparation.
The inverse is $Y=(h_0 r^2-l)/(1-r^2)$. The degree of $r$
over the enlarged constants is at most $n$, since we have
its representative in the algebra. Now use §5. This gives
a construction with **two** strictly smaller equations, both
within the octic rule for $9\le n\le15$, provided the comparison
succeeds. No claim of a degree closure is made.

## 7. Constructing a specialization by congruences [proof-review]

There is a finite certificate for the Hilbert step in §3.
Start from a rational centre $u_0$ in the real interval and the
chosen $D$ in the open of Lemma 3. Let $M$ be a positive multiple
of 2, the prescribed primes, the denominators of $D,R_*,E$ and
the absolute numerators and denominators of (8). We do not have
to factor $M$.

Outside $M$, find three different primes at which the target and
any previous helper polynomials split simply, each with a residue
for $u$ giving simple factor degrees for the new helper of one
of the following three types, using each type once,
$$
                   (k),\quad (1,k-1),\quad (2,1^{k-2}).
$$
These exist by applying Chebotarev to one specialization supplied
by §3. A search over primes and residues suffices without knowing
that specialization. Every simultaneous lift has the three cycle
types in its group **over** the previous splitting fields, since
the three Frobenius elements fix them. The first implies
transitivity, the second makes the point stabilizer transitive
on the other letters, and conjugating the last gives every
transposition.

**Faster independence certificate.** If $N$ has group $S_n$ and
the earlier helpers are jointly independent of $N$, require
only the earlier helpers to split at all three primes. Require
$D$ to have good reduction and even Frobenius at the prime
giving the transposition. Indeed, over the earlier splitting
fields the group of the new polynomial is already $S_k$ by
the three cycles. Its intersection field with the compositum
of those fields and $N$ has group a quotient of $S_n$ of order
at most $k!$. Thus $A_n$ acts trivially there. The chosen
transposition is consequently trivial there too. Its normal
closure is all of $S_k$, proving independence.

Take $u=c/M^j$ for $j\ge3$, $c\equiv1\bmod M$, and impose the
three residues on $c$ by the Chinese remainder theorem.
The mesh for $u$ tends to zero, so we can approach $u_0$ and
retain the real signs. At a prime dividing $M$ write $m=v(M)$
with $v$ normalized over $\mathbb Q$. In the normalized polynomial
$4G_a(-u^2T)/u^{4k}$ each coefficient error from
$1+4(-T)^k$ has valuation at least $v(4)+(2j-1)m$ by (6).
This gives $-v(4)/k\le v(T)\le0$ by the unique lowest term
test. The evaluated error has valuation at least $(2j-1)m$,
and $v(Y/t)\ge (2j-1)m$ since $v(Y)\ge-m$. Both exceed
$v(4)$ even above 2. Thus this concrete denominator works at
every prime of $M$ simultaneously. The real test needs just
alternating signs at rational cuts separating the centre roots.

### Exact checks and use

[WALL_elliptic_shifts.py](scripts/WALL_elliptic_shifts.py)
uses Python 3.12, SymPy 1.12 and the square-root recovery routine
from [Orbit Test](scripts/WALL_orbit_test.py). Run it with
assertions enabled. For a presented input polynomial in the
script's variable $X$, use the following routines.

* `search(f)` enumerates the four twists with $b=\ell_0\ell_1$
  and power-basis abscissae. It factors the equation for the
  ordinate using the cubic value as a primitive element. Requiring
  that value primitive costs no real box by the density in §2,
  since equality on two independent positive coordinates is a
  proper closed condition. It yields both witnesses, the slope,
  $D$ and the inverse change of generator. The first output need
  not be in the real box of §3. Dovetail this search with rational
  centres, excluding bad centres and presentations. Neither this
  search nor the split-prime search has a practical runtime bound.
* `certified_helper(D,k,center,extra=...,avoid=...)` carries out
  the congruences just proved. The extra primes are $S_0$ and
  the values to avoid are the existing shifts. By default it
  requires $D$ to split simply at the three primes. Supply $D$
  and all prior helpers as `split_over` for repeated use.
  For known symmetric target group set `symmetric_target=True`
  and give only the prior helpers in that list.
  Use (2) over $KJ$ or the projective test of
  [Reciprocal Lift §6](Wall-Reciprocal-Lift.md) after preparation.

**Controls [exact].** A planted point on a dense irreducible
degree-ten presentation checks the three squares, the inverse
and both norms in the quotient, with a rejected nearby trial.
Separate real controls exercise top matching in both parities,
including $H=1$, double sites, the extra cubic interpolation
coefficient when $n-k=3$, large local parameters at $2,3,5,17$,
the two denominator cases, a residue collision and the final
fractional linear change. The centre control at $(n,k)=(10,5)$
uses $u_0=1/1000$. For $D$, the cycle types at $23,107,43$
are $(10),(1,9),(1,2,7)$. Raising the last to the seventh
power gives a transposition, so the group is $S_{10}$.
For the helper, at $13,19,79$ the residues $3,2,35$ give
respectively $(5),(1,4),(1,1,1,2)$. The target at $79$ has
type $(4,6)$, an even permutation. Hence the helper has group
$S_5$ over the target splitting field. The real signs and
the large local conditions are checked on the same specialization.
This interpolation control and the planted elliptic point are
separate proof-step checks. There is no test for the external
finiteness theorem or a global character hit in this script.

## 8. Remaining arithmetic

The open issue for (9) is **generation in a varying field**.
We can include any finite set of primes in $S$ before choosing $u$.
Choosing generators of $\mathrm{Cl}(KJ)/2$ afterwards and rerunning
§4 with their primes included changes $J$. That would not force
the new character to vanish. Neither the two norm identities
nor even valuations imply a global square. A positive next step
would be to control the image of the extended ideals and the split
primes in (9) while choosing the field, or construct a projective
witness without passing through that sufficient generation criterion.
The finiteness per fixed generator in
[the second audit §4](Audit-Reciprocal-Lift-Second.md) is a reason
to move the elliptic point as well. No general missing root has
been acquired, and the real closedness of $P,M_8,M$ stays open.
