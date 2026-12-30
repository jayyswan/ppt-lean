# Constructing values and derivatives of congruence modular forms

2026-12-29 UTC · Codex · full $P$ · [proof-review]

## 1. Result and test

Write $F=P(i)$. Given **any** $\tau$ in the upper half-plane with
$j(\tau)\in P$ (real), let $f$ be a holomorphic modular form of
nonnegative integral weight for $\Gamma(N)$. Suppose the Fourier
coefficients of its weight-slashes by $\mathrm{SL}_2(\mathbb Z)$ at
infinity lie in $F$. Cyclotomic coefficients suffice. If the prime
divisors of $N$ are among $2,3,5,7,11$, then
\[
                      f^{(r)}(\tau)\in F\qquad(r\ge0).
\]
This includes real and imaginary parts separately in $P$. Quotients of
such forms work wherever regular, including removable singularities.
At **imaginary quadratic** $\tau$ the same result holds for **all**
levels, including nonreal singular moduli. Only the first case needs
[Level 11 §5](../beyond-octics/Level11-sextic.md) [proof-review] for
general levels involving 11.

The starting point in [constantterm/gln, Fricke.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Modular/Functions/Fricke.lean#L12-L109)
is the separation lemma for **weight-two** torsion coordinates. Multiplying
them by $E_4 E_6/\Delta$ would erase their information at the elliptic
points. Keep the weight and interpolate with traces of varying weights.
This argument uses classical identities and the repo's division result.
It needs none of the new conjecture claims in that release.

**Failure tests.** A collision beyond overall sign, nonconstructible
coefficients in the traces, or a singular recovery at $j=1728$ would
break this mechanism. Check separation including even composite levels,
whether the third coordinate is needed, and a trace recovery at the
square lattice. Check the Lambert series normalization against the
elliptic group law. The [replay](scripts/modular_values.mjs) checks
steps of the proof only. Compute budget one hour.

## 2. The rectangular lattice

Use the repo's parameter $c=k^2\in P$, $0<c<1$. Write
$K=K(c)$, $E=E(c)$ for the complete Legendre integrals in parameter
notation, $\tau_0=iK(1-c)/K(c)$, $h=(K/\pi)^2$. These constants belong
to $F$ by [FirstKind](../../Pptc/Elliptic/FirstKind.lean#L610) and
[SecondKind](../../Pptc/Elliptic/SecondKind.lean#L234) [Lean].
For $\Lambda=\mathbb Z+\mathbb Z\tau_0$ the three half-period values
of $\wp_\Lambda/(2\pi)^2$ are
\[
       h(2-c)/3,\quad h(2c-1)/3,\quad -h(1+c)/3.
\]
See [DLMF 23.6.16–20](https://dlmf.nist.gov/23.6#E16), with
$\omega_1=1/2$. Thus the normalized cubic has coefficients in $P$.
In particular, with normalized level-one forms,
\[
 E_4=16h^2(1-c+c^2),\qquad
 E_6=32h^3(1+c)(2-c)(1-2c),\qquad
 \Delta=(E_4^3-E_6^2)/1728=16h^6c^2(1-c)^2.
\]
These identities also follow by expanding the cubic through the three
half-periods. The abscissas of its nonzero $N$-torsion points are
\[
 X_v(\tau_0)=\wp_\Lambda((a\tau_0+b)/N)/(2\pi)^2,\qquad
                 0\ne v=(a,b)\in(\mathbb Z/N)^2 .
\]
Indeed one can take the ordinate $\wp'_\Lambda/(2(2\pi)^3)$.
All $X_v(\tau_0)$ lie in $F$ by Level 11 §5. This only requires
membership of each coordinate. No evaluation of a general $\wp$ series
is assumed.

## 3. Traces and separation

For variable $\tau$, the $X_v$ are holomorphic weight-two forms of
level $N$. The weight-two slash permutes their labels. All their
expansions at all cusps have cyclotomic coefficients. For example, write
$q=e^{2\pi i\tau}$, $w=\zeta_N^b q^{a/N}$ with $0\le a<N$.
The [Fourier formula](https://dlmf.nist.gov/23.8#E1) gives
\[
 X_v=-\frac1{12}-\frac{w}{(1-w)^2}
       -\sum_{m\ge1}\frac{m q^m}{1-q^m}(w^m+w^{-m}-2).
 \tag{1}
\]
The constant is fixed by the Laurent expansion at the origin. There
are no negative powers, also when $a=0$ since then $w\ne1$.
Compare [the expansion and coefficient lemmas](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Modular/Functions/Fricke.lean#L244-L272).

For $N>1$ take the pair $X=(X_{(1,0)},X_{(0,1)})$.
At **every** lattice the tuples $X_\gamma=(X|_2\gamma)(\tau_0)$
are distinct for $\gamma$ modulo $\pm\Gamma(N)$. Indeed equality of
abscissas identifies points up to sign. Equality for the two labels
determines signs on a basis. Both label transformations have determinant
one, so opposite signs would imply $1=-1$ modulo $N$. For $N=2$
the signs already coincide. Thus the third label $(1,1)$ suggested by
the general matrix separation argument can be dropped. This is
why extra automorphisms at the square and hexagonal lattices cause no
division by zero here.

First take even weight $k$. For every monomial $X^\alpha$ form
\[
 T_\alpha=\sum_{\gamma\in\pm\Gamma(N)\backslash\mathrm{SL}_2(\mathbb Z)}
                  (f|_k\gamma)(X|_2\gamma)^\alpha .
\]
It has level one, weight $k+2|\alpha|$, and Fourier coefficients in
$F$. It is a polynomial over $F$ in $E_4,E_6$. Indeed the
[level-one ring theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ModularForms/LevelOne/GradedRing.html)
gives a basis of monomials in the given weight over $\mathbb C$.
A nonsingular finite minor of their rational Fourier coefficient
matrix recovers the coefficients over $F$. Thus $T_\alpha(\tau_0)\in F$.

To isolate the identity, for every other coset choose one coordinate
$j$ distinguishing $X_\gamma$ from $X_1$ and multiply the corresponding
factors $(Z_j-X_{\gamma,j})/(X_{1,j}-X_{\gamma,j})$. The coefficients
of this polynomial are in $F$. Apply them to the respective trace
**values** to get $f(\tau_0)$. The polynomial need not be homogeneous
because the combination takes place after evaluation. For $N=1$ use
the level-one theorem directly. For odd weight use $f^2$ and
[complex radical closure](../../Pptc/Algebraic/Solvable/Roots.lean#L156)
[Lean].

## 4. Derivatives and changes of lattice

Set $D=(2\pi i)^{-1}d/d\tau$. The logarithmic derivative
$E_2=D\log\Delta$ at $\tau_0$ is
\[
      \frac{4K}{\pi^2}\big(3E-(2-c)K\big).
\]
Indeed $d\tau_0/dc=-i\pi/(4c(1-c)K^2)$ by
[Legendre's relation](https://dlmf.nist.gov/19.7#E1) and the
[derivatives of the integrals](https://dlmf.nist.gov/19.4#E1).
Differentiate the formula for $\Delta$ in §2. For a weight-$k$ form,
$Df-kE_2 f/12$ is modular of weight $k+2$ and retains the coefficient
hypothesis, by differentiating the slash formula and using the
transformation of $\Delta$. Also $DE_2=(E_2^2-E_4)/12$ by the
[Ramanujan identities](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ModularForms/RamanujanFormula.html).
Iteration proves the claim for all derivatives. At removable zeros use
Taylor division starting at the first nonzero denominator coefficient.

For a general real $j\in P$ take a model over $P$ as in Level 11 §5.
A split cubic reduces by ordering and affine scaling of its roots to
the rectangular case. Otherwise move the unique real root to zero,
giving $y^2=x(x^2+a x+b)$ with $a^2<4b$. The
[2-isogenous curve](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Husemoller.pdf#page=122)
has cubic $x(x^2-2a x+a^2-4b)$ with three distinct real roots, all
in $P$. The isogeny is given off the kernel by
$(y^2/x^2,y(b-x^2)/x^2)$. Consequently $\tau=A\tau_0$ for an integral
matrix $A$ of determinant $d=1$ or $2$, by the index of the period
sublattice, using the dual isogeny if needed.

The function $(A_{21}z+A_{22})^{-k} f(Az)$ has level dividing $dN$ in
the sense of being invariant under $\Gamma(dN)$ in weight $k$.
Conjugating by $A$ proves this directly. At any cusp factor $A\gamma$
as a unimodular matrix times an integral upper triangular matrix with
positive diagonal. This substitutes a rational affine argument, adding
only rational powers of $q$, roots of unity and a rational weight
factor. Thus holomorphy and the coefficient condition persist. Apply
§§2–3 and the derivative argument to this pullback. Since $A$ has
nonzero derivative, the chain rule recovers the desired derivatives.

For imaginary quadratic $\tau$, use a rational affine change from
$\tau_0=i\sqrt{r}$, $r\in\mathbb Q_{>0}$. Here $j(\tau_0)$ is solvable
by [complex multiplication](https://www.math.iitb.ac.in/~dprasad/mri-cm.pdf#page=9),
so it lies in $P$ by [RealRoots](../../Pptc/Algebraic/Solvable/RealRoots.lean)
[Lean]. The corresponding $c$ is also solvable. Indeed the degree-six
$j$-relation in Level 11 §5 is cubic in $u=c(1-c)$,
$j u^2=256(1-u)^3$, followed by a quadratic. Use the algebraic model
$y^2=x(x-1)(x-c)$ over this solvable field. Its abscissas become
the normalized ones of §2 by $x\mapsto h(x-(1+c)/3)$.
For this curve all levels work in §2.
Over the field of definition of its CM endomorphisms, of relative
degree at most two since the automorphism group of the order has size
two, the Galois action on torsion commutes with that order. On each
rational Tate module its centralizer is commutative, as the quadratic
algebra acts faithfully in dimension two. The integral image and all
its finite reductions are therefore abelian. This gives solvable
torsion fields over the solvable coefficient field. The same pullback
argument now allows arbitrary positive determinant.

## 5. Concrete values and the boundary at 13

* All derivatives of $\Delta(N\tau)$ and of the level-11 form
  $\eta(\tau)^2\eta(11\tau)^2$ are included at the indicated levels.
  For the latter take the twelfth root of $\Delta(\tau)\Delta(11\tau)$,
  which never vanishes in the upper half-plane.
* At $\tau_0$, for $0<a<N$, (1) gives the real Lambert series
  \[
  \sum_{m\ge1}\frac{m q^m\cos(2\pi m a/N)}{1-q^m}
     =\frac18\csc^2(\pi a/N)-\frac{E_2}{24}-\frac12 X_{(0,a)} .
  \tag{2}
  \]
  Thus all its $D$-derivatives are available too. The input $q$ here
  is $e^{-2\pi K(1-c)/K(c)}$, the **square** of the elliptic nome.
* For $N=13$, obtaining just (2) with $a=1$ for every such $c$ would
  give one nonzero 13-torsion abscissa, then the ordinate by a square
  root. The stabilizer of the resulting point is triangular, so the
  remaining extension is solvable over the radical-closed $F$. Every
  nonsplit real model transfers by the 2-isogeny above, which is an
  isomorphism on 13-torsion. Conversely full 13-division supplies (2).
  This explains exactly which evaluation is still missing. The series
  itself is no drawing operation.

## 6. Jacobi theta at rational characteristics

**Corollary [proof-review].** Under §1, with $D$ an even multiple of
the characteristic denominators supported on the allowed primes
(arbitrary at CM), take $\alpha,\beta\in D^{-1}\mathbb Z$. In the
period-one convention put
\[
 \Theta_{\alpha,\beta}(z,\tau)=
 \sum_{n\in\mathbb Z}e^{\pi i(n+\alpha)^2\tau+
                         2\pi i(n+\alpha)(z+\beta)}.
\]
All mixed derivatives at $(0,\tau)$ belong to $F$. Equivalently
this supplies ordinary Jacobi theta and all its derivatives at the
torsion arguments $z=\alpha\tau+\beta$. This extends the
[theta-constant target](../theta/PLAN-agm-gauss.md#afterwards-separate-plans-not-this-one)
to a family of arguments.

Take $A=\Theta_{\alpha,\beta}(0,\tau)$ and
$B=(2\pi i)^{-1}\partial_z\Theta_{\alpha,\beta}(0,\tau)$. For both,
translation of $\tau$ by one changes the label to
$(\alpha,\beta+\alpha+1/2)$ with phase $e^{-\pi i\alpha(\alpha+1)}$.
Inversion changes it to $(\beta,-\alpha)$ with phase
$e^{2\pi i\alpha\beta}$ and weight factor $(-i\tau)^{1/2}$ for $A$,
with an extra $\tau$ for $B$. These follow by substitution and Poisson
summation, respectively. The quadratic exponential in the
[theta transformation](https://dlmf.nist.gov/21.5#E9) has zero first
derivative at zero. Label changes by integers contribute roots of
unity of order dividing $D$.

Raising to $8D^2$ kills all these phases. The characteristic action
in the cited formula is trivial modulo integral translations on
$\Gamma(D)$ since $D$ is even. Hence both powers are integral-weight
forms there, with holomorphic cyclotomic expansions at every cusp by
the displayed series. Section 1 applies. Taking the root also recovers
all Taylor coefficients, even at a zero. Remove the leading power,
take an available root of the leading coefficient and solve for
each successive coefficient linearly. An identically zero germ needs
no division.

Termwise differentiation gives $\partial_z^2=4\pi i\,\partial_\tau$
on the theta series. Thus $A,B$ and their $\tau$ derivatives give
all mixed derivatives. Finally
\[
 \Theta_{\alpha,\beta}(z,\tau)=e^{\pi i\alpha^2\tau+2\pi i\alpha(z+\beta)}
                 \Theta_{0,0}(z+\alpha\tau+\beta,\tau).
\]
Here $\tau\in F$ by §4 and the exponential at zero is available by
real exponentiation and trigonometry. The linear change of variables
is invertible. This says nothing about arbitrary nontorsion $z$ or
general higher-genus period matrices.

## 7. Controls

For $\Delta(2\tau)$ take the three slash values
$\Delta(2\tau),2^{-12}\Delta(\tau/2),2^{-12}\Delta((\tau+1)/2)$
and match them with the abscissas at $1/2,\tau/2,(\tau+1)/2$.
The sums weighted by powers $0,1,2$ of the abscissas are respectively
$-3\Delta/256,0,\Delta E_4/12288$. These follow from weights
$12,14,16$ and the first cusp coefficient using (1). In particular
interpolation returns $\Delta(2\tau_0)=\Delta(\tau_0)c^2/(256(1-c))$,
even at $c=1/2$ where $E_6=0$.

The [script](scripts/modular_values.mjs) checks the sign argument on
finite level structures [exact] and the trace, Lambert series and
theta transformation normalizations [numerical]. This is a result
about **values** in $P(i)$. It neither
constructs an arbitrary period from its nome nor adds a primitive to
[Pptc/Defs.lean](../../Pptc/Defs.lean). No conclusion for $M$ or $M_8$.
