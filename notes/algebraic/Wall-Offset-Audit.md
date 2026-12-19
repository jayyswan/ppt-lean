# Audit of the offset proof

2026-12-19 · Codex, second pass by the author · `[proof-review]` throughout for
the paper arguments. No independent sign-off or new Lean formalization.

**Uniform test.** Can the recipe in `notes/algebraic/Wall-Offset-Ampleness.md`
obtain every specified slope from (1), and does every claimed square certificate
provide the needed data? A failed construction rule, lost Galois orbit, sign
ambiguity, or missing inequality invalidates the affected implication. Passing
retains Theorems A–C with the explicit conventions below. The checks of the
existing Lean modules and symbolic identities test inputs to these implications.

## 1. Literal construction under the current rules

Use the Euclidean speed in `Pptc/Curves.lean`, the left unit normal, whole-arc
offset, singleton intersection and rectangular restriction in `Pptc/Defs.lean`.
The coefficient, interval and linear-map inputs are justified by
`Pptc/Basic.lean` (`sqrt_Pconstructible`, `cubicPairArc_PConstructibleCurve`,
`linearMap_PConstructibleCurve`). I checked the following independently of the
support-function derivation.

* Write the velocity in the drawing as $\lambda(t)(1,t)$. After applying
  $A^{-1}$ with rows of $A$ equal to $(1,0),(p,q)$, $q>0$, it is
  $\lambda(1,(t-p)/q)$. Thus the literal Lean unit normal is
  $\operatorname{sgn}(\lambda)(p-t,q)/\sqrt{(t-p)^2+q^2}$. Offset by
  $-d\operatorname{sgn}(\lambda)$ and apply $A$. The result adds exactly
  $d(t-p,p(t-p)-q^2)/\sqrt{(t-p)^2+q^2}$. Differentiation adds
  $dq^2/Q^{3/2}$ to $\lambda$. The sign is fixed on the entire input arc.
* The initial polynomial has $\lambda=2a+3bt$. Its only possible isolated
  stationary parameter is in $F$, so if $s\notin F$ we may start there on
  a sufficiently small rational interval about $s$. For $a=b=0$ use the
  lower arc of the circle of **diameter** $2R$ cropped as in the paper.
  Choose $R$ so that all partial velocities after adding the circle have
  positive first component at $s$. A single interval works for all partial
  velocities by strict inequalities and finiteness. The arcs extend
  analytically across both endpoints, are injective even on the closed
  interval and have distinct endpoints. Invertible linear maps preserve these
  properties. Each input is precisely the image of this interval. There is
  no free selection of an arbitrary subarc at an intermediate step. The last
  offset has positive signed distance $R$ in the left-normal convention.
* To test isolation without invoking the multiquadratic Galois group, continue a
  putative identity for the ordinate about one simple complex zero of $Q_j$
  along a loop avoiding all other zeros. Only term $j$ changes sign, and its
  numerator is not identically zero. All these terms must therefore have
  zero coefficient. The remaining polynomial vanishes identically only for the
  zero relation. Thus the horizontal cut is isolated. For the radius-$R$ cut,
  the derivative of the squared distance to $D$ is
  $2\lambda_W(t)(W(t)-D)\cdot(1,t)$, with $\lambda_W>0$. Constancy would give
  $W-D=RN$ near $s$ by continuity and its sign there, contradicting the first
  isolation. Both cuts can be isolated on the same rational interval from
  the start. Alternatively crop $W$ by a rational rectangle using strict
  monotonicity of $W_x$. The displacement is $R(s,-1)/\sqrt{1+s^2}$, with
  nonzero ordinate. None of these deductions divides by the final speed.
* This is a construction with algebraic certificates. One can decide the
  auxiliary sign and isolation inequalities by exact real algebraic arithmetic
  on a defining polynomial and isolating interval. The construction uses
  the resulting choices of integers, rational endpoints and signs. It never
  supplies the unknown slope or a conjugate of it as a drawing parameter.

## 2. Arithmetic, including split algebras

* In §2 take $s$ **real algebraic**, as in §1, and $n=[F(s):F]$. This is a
  standing assumption worth repeating since $s\notin P$ by itself also
  allows transcendental numbers. The $n-2$ monic positive definite forms
  give $n+1$ vectors including $1,s^2,s^3$. The monic form recovers
  $p,q$ since $F$ contains its positive square roots. In the nontrivial
  class take $h$ to be one of the values. Each $\sqrt h/\sqrt{Q_j(s)}$
  is in $F(s)$ up to sign, hence also with the required sign. Only the
  coefficients of the dependence are needed.
* Let $K=F(s)$ and $k=F(i)$. The degree over $k$ stays $n$ since $K$ is
  real. A positive element of $K$ square in $K(i)$ is already square in $K$
  by comparing imaginary parts. For $k$, the square root of $a+ib$ uses
  $r=\sqrt{a^2+b^2}$ and signed roots of $(r\pm a)/2$. Thus $k$ is
  quadratically closed. Norm classes are well defined. Real parameters,
  including infinity, have trivial norm class. Two conjugate finite
  parameters in one class have product of the linear factors square in
  $K(i)$, hence positive square in $K$. In a nontrivial norm class each
  parameter therefore uses a different positive form.
* For real parameters choose the two endpoints of the complementary interval
  containing $s$ in $\mathbb P^1(\mathbb R)$. A signed ratio of their
  linear forms $m$ takes that interval to $(0,\infty)$. For a third point
  $z$, the form for $m-m(z)$ has numerator proportional to the form for
  $z$, including $z=\infty$. Evaluations at $s$ are nonzero. Multiplication
  by a scalar of $F^\times$ is harmless over $k$ and positivity descends
  both needed square roots to $K$. Also $F(\sqrt{m(s)})=K$ by inversion.
  Thus the two endpoints cost exactly two forms. This verifies both counts
  without assuming all parameters are real, or that a square has one sign
  at every embedding.
* For separable $f$ the algebra splits over algebraically closed constants
  and is reduced. Hence $v^2\ne0$ for $[v]$ projective. The map to
  $[a:b]$ has no base point. On any chart with $v_i=1$, the other
  squares are ratios of linear forms with distinct simple zeros.
  The coordinate ring over that base chart is free of rank $2^{D-1}$ by
  monic division, so no vertical components occur. The orders at the zeros
  give full generic degree. At most one square vanishes anywhere, with a
  simple zero of its radicand. This proves smoothness and geometric
  integrality. At infinity all roots are units. The branch count gives
  $2g-2=-2^D+D2^{D-2}$, also the adjunction value.
* Set $E=\mathbb Q^{\rm solv}=L(i)$. Conjugation here is ordinary complex
  conjugation. At a chosen real root $s\notin P$, $b(s-z)\ne0$ for every
  finite parameter, even if the algebra over $E$ has several factors.
  Only projection to this one factor is needed. Take the norm **in this
  factor**, keeping $s$ fixed. The positive root is $v(s)\overline{v(s)}
  /\sqrt{b\bar b}$. A representative of $[1]$ handles infinity. One
  finite parameter of degree $d$ gives $d+1$ distinct parameters with
  infinity because the entire curve and parameter map descend to $\mathbb Q$.
  The inequality $d+1>3D-7$ is $d\ge3D-7$. For finite implementation
  one should include all finitely many scalar square roots in the solvable
  normal field **before** passing to its real part. The real dimension is at
  most $D$ even if the factorization changes. The solvable input is
  `Pptc/Solvable/Main.lean`, `root_Pconstructible_of_solvable_gal`.
* For $h=\min_E(s)$, $E[X]/h$ is a field. If two projective points have
  the same parameter then the square of their quotient is scalar, hence
  the quotient itself is scalar. This argument would fail for the split
  algebra and is used only in the field case. In §4 the finite differences
  exclude at most one positive integer per unordered pair. The two translated
  covers with disjoint branch sets have jointly independent square classes
  by the simple-zero test on their respective charts. The fibre product is
  smooth by étale base change at each point and has precisely one $E$-point
  above infinity. The conclusion for ample fields uses only the definition
  applied to the original smooth curve containing $[1]$.

## 3. Galois and local tests

**Normalization.** In Theorem C retain the monic convention from §0. If
the input has leading coefficient $c\ne1$, replace $f(z)$ by $f(z)/c$
in both norm tests. This qualification matters, since rescaling a polynomial
by a nonsquare changes the unnormalized test and preserves its splitting field.

* The intersection of the original splitting field with $E$ is Galois
  and solvable over $\mathbb Q$ (it is a finite subextension of $E$).
  The perfect subgroup $A_n$ survives and the sign quotient does not.
  Thus the group over $E$ is $A_n$ and over $J$ it contains $A_n$.
* The kernel over $N_0$ acts by independent sign coordinates subject to
  possible linear relations. Every nonconstant vector gives a pair by
  taking a difference with a 3-cycle. Pair differences span the even
  subspace $V$. The restriction of the group over $E$ to $N_1$ equals
  the subgroup fixing $N_1\cap E$, normal since $E/J$ is Galois. It
  projects onto $A_n$. Thus if $U$ contains $V$, commuting one pair
  with a lift of a mixed 3-cycle gives another pair in the normal subgroup.
  All of $V$ survives, and the product of all square roots is scalar over
  $E$. This proves the large-kernel direction including even $n$.
* Here is a check of descent in the small-kernel direction. All
  $\sqrt{a_i a_j}$ are in $N_0$. The pointwise stabilizer of a pair
  in $A_n$ is generated by 3-cycles, even at $n=5$. Its action on the
  two roots is trivial. Transport one choice to equivariant $c_{ij}$.
  Reversal has a common sign $\epsilon$. The product around any oriented
  triangle divided by $a_i a_j a_k$ is a constant sign by 3-transitivity.
  Reversal multiplies it by $\epsilon^3$, hence $\epsilon=1$. Negate all
  edges if needed. The symmetric matrix with diagonal $a_i$ and these
  off-diagonals then has entries $c_{i1}c_{1j}/a_1$ (set $c_{11}=a_1$).
  It has rank one. Its unique square-root vector up to common sign is
  projectively equivariant. Interpolate at the $\alpha_i$ to obtain an
  invariant projective coefficient vector. Normalize a nonzero coordinate
  to one. This gives a point over $E$ without choosing an invariant sign.
  The point is unique over its parameter, so it descends to $J$. Normalizing
  the scalar in the square equation over $E$ also works since every scalar
  has a square root there. Conversely such a point gives every square root
  in $N$, so $V$ cannot survive.
* For odd $n$, if $s-z=bw^2$, then $N(s-z)(s-z)$ is a square, and
  conversely a square of this form gives $b=N(s-z)^{-1}$. For even $n$,
  the square norm is necessary only. The unordered-pair test holds since
  the product of the two interpolants is symmetric and a pair is a
  nonempty proper subset. A proper subset character pairs to one with the
  even vector supported on one index inside it and one outside.
* In the local countertest, take $p$ outside the denominator, discriminant
  and constant-term primes, and $p\nmid m$. The integral primitive-element
  polynomial has a simple root mod such a $p$ for some $p$ by the
  translated-polynomial argument. Its Hensel lift embeds the splitting
  field in $\mathbb Q_p$. In the selected embedding,
  $z^m-\alpha_1^m$ has valuation one and its quotient by $z-\alpha_1$
  reduces to the unit $m\alpha_1^{m-1}$. This proves the claimed parity
  vector already over $N_0$, whose value group here is $\mathbb Z$.
  Transitivity supplies all coordinate tests. It is important to do this
  **before** extending to $E$, which contains $\sqrt p$.

**Verdict.** The proof passes this author recheck under its standing
hypotheses. No unconditional availability of the required parameter follows.
In particular uniqueness over a parameter is used for a field algebra,
and propagation to all conjugate parameters uses a normal coefficient
field. These two steps cannot simply be assumed for arbitrary toolkit data.

**Run record.** `lake build Pptc.Basic Pptc.Solvable.Main` succeeded (2931 jobs,
existing linter warnings). This verifies the cited Lean inputs, not the paper.
All six checks in `notes/algebraic/scripts/WALL_offset_ampleness.py` ran successfully
`[exact]`. They include the order-three and order-four contacts. These identities
do not supply an independent audit.


