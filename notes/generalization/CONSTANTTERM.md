# What constantterm/gln offers pptc

2026-12-29 UTC · Codex · source review [proof-review]

**For the special-functions programme**, the strongest constructive
lead is in the supporting library.
[Modular values](MODULAR-VALUES.md) uses two labelled torsion abscissas
to recover values and derivatives of whole spaces of modular forms.
[For the wall](#4-the-wall-by-route), the section statements led to
a test of Taylor's solvable tower on arbitrary curves. [Taylor
sections](../algebraic/Wall-Taylor-Sections.md) proves that bounded
descent is automatic there with a growing field and explains why even
a compatible birational section may never descend to a number field.
[Section descent](../algebraic/Wall-Section-Descent.md) explains why the
section claim does not automatically produce the affine points needed
for the algebraic wall. Section 2 below gives an independent test for
cancellation in algebraic lengths. None requires trusting a new
headline conjecture.

## 1. What transfers

| Project question | Source inspected | Payoff and limit |
| --- | --- | --- |
| [Beyond octics](../beyond-octics/Level11-sextic.md) and [theta](../theta/PLAN-agm-gauss.md) | [Fricke](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Modular/Functions/Fricke.lean#L88-L109), [Fourier expansion](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Modular/Functions/Fricke.lean#L244-L272), [level one](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Modular/Expansions/LevelOne.lean#L31-L107) | [proof-review] At any real $j(\tau)\in P$, holomorphic forms for $\Gamma(N)$ with constructible Fourier data at all cusps, and all their derivatives, take values in $P(i)$ for levels supported on $2,3,5,7,11$. At imaginary quadratic arguments all levels work. Includes Jacobi theta at torsion arguments with the indicated denominators. The proof avoids division by $E_4 E_6$. |
| [Level 13](../beyond-octics/Level13-landing.md) | [Torsion representations](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Modular/Galois/TorsionRepresentation.lean#L65-L83) and [uniformization](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Elliptic/Uniformisation.lean#L102-L120) | [proof-review] A torsion basis in an algebraic closure leaves its field of definition to be constructed. [Modular values §5](MODULAR-VALUES.md) identifies one cosine-weighted Lambert series that would give all 13-division. The formal uniformization alone does not evaluate it. |
| [Power curves](POWER-INVERSION.md), [length cancellation](OFFSET-LENGTH-CANCELLATION.md), [hypergeometric transformations](../../Pptc/Hypergeometric/SubstODE.lean) | [Abelian integrals](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PCurvature/AbelianIntegrals/Main.lean#L52), [denominators](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PCurvature/Basic/ZeroCurvature.lean#L13-L17), [scalar equations](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PCurvature/EquivalentForms/Variants.lean#L28-L36) | [proof-review] The coefficient test in §2 detects algebraic primitives. For higher-order linear equations the general external claim requires a full independent set of solutions modulo every sufficiently large prime. It gives algebraicity of germs, with no bound putting a chosen root into a drawable family. |
| [All real algebraics](../algebraic/ledger/FRONTS/trinomial-and-PRC.md), (MS-C), Taylor | [Proper sections](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L29493-L29501), [open sections](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L35066-L35083), [proof entry](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/SectionConjecture/Statement/Main.lean#L10) | [conditional on the classical section conjecture] Over a fixed number field it can turn surviving **all** finite descents with fixed compact local constraints into a point. [proof-review] Without those constraints every finite list passes near a rational puncture. No supply of sections over allowed fields, PRC theorem or solution for $M,M_8,P_{\rm Alg}$ found. |
| [Global factors §§6–8](../algebraic/Wall-Global-Factors.md), prime tests, specialization | [Chebotarev](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/NumberTheory/ClassFieldTheory/Chebotarev.lean#L23-L41), [Hilbert irreducibility](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/ProPReciprocityLaw/PrimeTwo/TranscendenceDegreeCount/HilbertIrreducibility/DenseSpecialisations.lean#L8-L13), [Grunwald–Wang](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/ClassFieldTheory/GrunwaldWang/Main.lean#L8-L14) | Strong Lean references for Frobenius outside a finite list, irreducible specialization and prime-degree character extension. The first two already suffice on paper for these tasks. Better prime bounds from analytic results would help search cost. Choosing a prime or cyclic field leaves the global point to find. |
| [Height bounds](ORIENTATION-SEARCH.md) and [varying helpers](../algebraic/Wall-Helper-Comparison.md) | [All-degree Vojta statements](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/AllDegrees/Vojta/Statement.lean#L6-L11), [effective sharp form](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/EffectiveSharp/Statement.lean#L25-L33), [explicit bounds](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/AllDegrees/Vojta/ExplicitBounds/Statement.lean#L42-L50) | The first keeps a field-dependent error, the second bounds the field degree, and the third allows an exceptional set. These are definitions of propositions. They are not separate comparator targets. An application needs the assembled theorem, its hypotheses and control of exceptional loci. The fixed-field argument in Orientation Search already cites a different source. |
| [Elliptic shifts](../algebraic/Wall-Elliptic-Shifts.md) and genus one | [Abelian variety clauses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L33866-L33885), [Selmer cochains](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/SolubleLayers/SelmerGroups/PoitouTate/GreenbergWiles/TateShafarevich.lean#L89-L96) | An automorphic description of a Tate module does not select a division point. The Tate–Shafarevich file checked concerns killing a multiple of a cohomology class under hypotheses. It supplies neither general rank growth nor a solvable point on every torsor. |
| [Transcendental escape](../algebraic/Wall-Toolkit-Escape.md), [spirals](../spiral/F4.md) | [Six exponentials](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/NumberTheory/SixExponentials/Theorems.lean#L160-L164), [modular Ax–Schanuel](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ZilberPink/Modular/AxSchanuel/Statement.lean#L256), [Schanuel file](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/FiniteFreeResolutions/Schanuel.lean#L104) | Six exponentials yields at least one transcendental entry under linear independence hypotheses. The modular statement concerns functions. The last file is about free resolutions. None provides numerical Schanuel or the general period conjecture for 1-motives used in the proposed tower argument. |
| [Higher theta and modular inversion](../algebraic/Z9.md) | [Theta coordinates](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/ClassicalResults/AbelianVarieties/PeriodTheorem/GaloisActionThetaValues.lean#L77), [theta ring](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/ThetaHeights/ThetaConstantRing/Main.lean#L78), [modular curves](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ZilberPink/ModularCurves/Statement.lean#L33-L47), [elliptic powers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ZilberPink/EllipticPowers/Statement.lean#L59-L70) | Galois action and algebraic relations among coordinates can help test a proposed construction. They do not evaluate general Siegel theta from a period matrix. The modular-curve finiteness statement inspected explicitly takes an abc-type hypothesis. It concerns two simultaneous special relations on a nonspecial curve. |
| [Trinomials](../../Pptc/Algebraic/Trinomial/TaylorHypothesis.lean), [resolvent degree](../algebraic/Wall-RD.md) | [TrinomialRoots](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PotentialDiagonalizability/AuxiliaryFieldConstruction/TrinomialRoots.lean#L9-L22), [ResolventDegreeBound](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Valuations/TameDetection/ResolventDegreeStatement.lean#L6-L10) | The first controls $p$-adic roots of $w^{p^N}=pw+\alpha$ and their images in a period ring. The second bounds minimal polynomial degrees of eigenvalue resolvents for fixed integral data. Neither addresses real trinomial towers or Hilbert's resolvent degree. |
| [Gamma](../../Pptc/Gamma/AllRationals.lean), [Euler's constant](../exponential-motives/HANDOFF-EG-I1.md), other special values | [Euler and gamma products](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/LFunctions/KatzMeasure/EulerGammaProducts.lean#L28-L35), [points and zeros](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19018-L19029), [analytic targets](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37621-L37670) | Product identities, continuation and zero locations do not give an allowed operation for coefficients at a pole, Euler's constant or individual odd zeta values. The points in the Gaussian-model statement are defined using its flow and cover data. They are not rational points on arbitrary input curves. |

The direct inputs for the analytic gains are existing [Lean] integrals
and radicals plus [proof-review] elliptic division, with the new paper
argument in [Modular values §§2–6](MODULAR-VALUES.md). The GL(n)
claims do not add primitives to [Defs](../../Pptc/Defs.lean). In
particular a convergent series with constructible terms need not be
an allowed evaluation. The review found no new justification for
an empirical PowerPoint shape or a UI operation.

## 2. A second use, deciding what a length identity would require

**Coefficient criterion [proof-review].** For a polynomial speed
squared $R\in K[x]$ of degree $d$ over a number field with
$R(0)\ne0$, enlarge $K$ to contain $\sqrt{R(0)}$. Let
$A=\int_0^x\sqrt{R(t)}\,dt$ as a power series. Then $A$ is algebraic
over $K(x)$ if and only if for every sufficiently large rational prime
$p$ the following $\lfloor d/2\rfloor$ coefficients vanish modulo
$p$ at all places over $p$,
\[
           [x^{jp-1}]\, R(x)^{(p+1)/2},\qquad
           1\le j\le\lfloor d/2\rfloor .
\]
This allows repeated factors. For the speed of a degree-six polynomial
graph it needs at most five coefficients per prime.

Write $a=\sqrt R$. Away from finitely many primes its series is
integral by the square-root recurrence. In characteristic $p$,
$R^{(p+1)/2}=a^p a$, with $a^p$ a unit in the series ring in $x^p$.
So the displayed condition is equivalent to vanishing of **every**
coefficient of $a$ at indices $jp-1$, $j\ge1$. The degree on the left
is $d(p+1)/2$, giving exactly the stated cutoff for $p>d+2$.
Necessity follows from Eisenstein's denominator theorem applied to
$A$ and differentiation.

For sufficiency, on $R\ne0$ use the rank-two triangular system
$u'=v,\ v'=R'v/(2R)$. The two local columns $(1,0)$ and $(A,a)$
give a fundamental matrix in characteristic zero. At every sufficiently
large prime the missing coefficients allow formal termwise integration
of the reduced $a$, yielding an invertible formal fundamental matrix
also in characteristic $p$. The $p$-curvature is zero there, hence
zero rationally since the rational function field injects into the
Laurent series field. The differential Galois group is triangular, so
the classical [solvable case of the Grothendieck–Katz theorem](https://web.math.princeton.edu/~yunqingt/p-curv.pdf#page=1)
suffices.

**How the release encodes this.** Its
[AlmostIntegral](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PCurvature/Basic/ZeroCurvature.lean#L13-L61) allows the coefficient of degree
$n$ a denominator dividing
$B^{n+1}\prod_{p\le n}p^{\lfloor n/(p(p-1))\rfloor}$.
For $p\mid n$ outside the bad set, the vanishing above cancels at
least one factor of $p$ in $[x^n]A=a_{n-1}/n$. For $s=v_p(n)\ge2$,
$\lfloor n/(p(p-1))\rfloor\ge s-1$ by $n\ge p^s$. A fixed $B$
handles the other primes by Eisenstein on $a$ and the factor $1/n$.
That meets exactly the hypothesis of
[AlmostIntegral.isAlgebraic](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PCurvature/AbelianIntegrals/Main.lean#L52). The classical
proof above avoids relying on an external kernel check.

**Opposite controls [proof-review].** For the parabola with
$R=1+x^2$ the first coefficient is $(p+1)/2\ne0\bmod p$ for every
odd prime. For the [quartic cancellation](OFFSET-LENGTH-CANCELLATION.md),
$R=1+(4x^3+3x)^2=(4x^2+1)^2(1+x^2)$, the primitive is
$x(1+x^2)^{3/2}$. Differentiation proves all required vanishings.
A finite sample of primes cannot establish the quantifier. This tests
a function identity, not algebraicity of a particular endpoint.

## 3. Reuse and coverage

**Most relevant source files** for later Lean work, besides the links
above, include the [division-polynomial torsion criterion](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/EllipticCurves/DivisionPolynomials/WeierstrassTorsionCriterion.lean#L38-L41),
[uniformizing addition](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Elliptic/Uniformisation.lean#L200),
[Jacobi transformations and expansions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbelianVarieties/MumfordTate/TateForms/AutomorphicForms/ModularLambda/ThetaExpansion.lean#L12-L72),
[theta heat equation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbelianVarieties/MumfordTate/TateForms/Analysis/JacobiTheta/HeatEquation.lean#L114), and
[majorant series](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/PowerSeries/Majorant.lean#L67). The release uses
[Lean 4.34.1](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/lean-toolchain) versus [4.33.0](../../lean-toolchain)
here. Some files use compatibility modules or custom tactics. No
dependency was installed and no Lean source was changed.

**Scope [exact metadata, proof-review on implications].** At
[revision 9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451)
the [index script](../algebraic/scripts/WALL_gln_index.ps1)
enumerated 129,496 Lean paths across all 15 directories plus the
separate challenge. It splits truncated Git trees and prints a
shortlist, including the full names in ForMathlib, PCurvature, Results
and ZilberPink. I checked the 29 named Results targets in the
[comparator list](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/comparator.json#L4-L32), searched the challenge
definitions, and inspected selected source files. This is a
filename and statement review with targeted proof reading. A name
filter can miss useful lemmas inside other files.

[Andrew Sutherland's verification report](https://math.mit.edu/~drew/gln/)
at 15:31 UTC reported five checks passed, one running and two without
verdict due to export size. The [difference from its revision](https://github.com/constantterm/gln/compare/2e2c0bfdd88e...9924a353b78b2920c20fdf585ae0e302d6206451)
is the README. The challenge declares targets, while
[Results.All](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/All.lean) imports the solution. Neither
a theorem name nor a successful kernel check establishes that the
definitions capture the intended informal claim. No external result
has been tagged as a local Lean theorem.

## 4. The wall by route

These are different ways a result could help. The assessments below
are [proof-review] and refer to the inspected statements in §1.
The failure of a transfer in one row gives no exclusion in another.

| Route | Test of the release and consequence |
| --- | --- |
| [Taylor's totally real solvable field](../../Pptc/Algebraic/Trinomial/TaylorHypothesis.lean) and [points on real curves](../algebraic/ledger/FRONTS/trinomial-and-PRC.md) | [Taylor sections §§2–4](../algebraic/Wall-Taylor-Sections.md) gives full birational sections over the infinite field, including ones with no point interpretation. For each bound on torsor order all finite descent tests up to that order can be passed simultaneously over a finite stage. The field can have to grow even for a fixed local tuple. This refines what one would need to use the number-field section claim. |
| [Sparse auxiliary fields](../imports/codex-2026-12/workspaces/2026-12-12_can/outputs/sparse-degrees.md) and [totally real symmetric fields](../algebraic/Wall-Sym.md) | Hilbert irreducibility helps arrange independence and group. Even perfect control of the finitely prescribed splitting lists in [Global factors §6](../algebraic/Wall-Global-Factors.md) leaves a class equivalent to the full $P$ wall. Exploiting the freedom to select a *particular* auxiliary with a constructible generator remains a different possibility. |
| [Complex trinomials and descent to real steps](../algebraic/Wall-Complex.md) | A theorem producing complex solvable points would address the order-free side. The corresponding real closure under complex trinomial roots is a separate problem. Automorphic induction of a Galois representation carries complex conjugation data but gives no procedure expressing its fixed elements by allowed real steps. |
| [One-variable towers](../algebraic/Wall-L1.md) and [decisive twists](../algebraic/Wall-Twist.md) | The $p$-curvature route can detect algebraicity of solutions. The inputs in the germ problem are already algebraic. A tower argument needs a factorization into permitted maps and control of its real interval. The decisive curves are twists of fixed covers, so one can separately seek equivariant maps from tower curves. The inspected cover statements do not provide those maps. |
| [Full-toolkit offsets](../algebraic/Wall-Global-Factors.md) | Chebotarev can find tests in §7.2 once the support of odd valuations is controlled. An improved least-prime estimate would affect cost. The §8 construction instead chooses primes before the field and asks for a point over it. [Offset descent](../algebraic/Wall-Section-Descent.md) identifies a distinct failure due to the two punctures even with the field fixed. |
| [Disproof via non-density](../algebraic/PLAN-wall.md) and [moving helpers](../algebraic/Wall-Helper-Comparison.md) | Finiteness on one curve over one field leaves a union over fields. An effective bound would have to interact with how fields or generators grow. For this use one must check degree dependence, discriminant terms and exceptional loci of the height estimate. A fixed-field finiteness result alone cannot control that union. |
| [Transcendental constructions](../algebraic/Wall-Toolkit-Escape.md) | Section 2 tests whether a length function is algebraic. That does not classify algebraic endpoints of transcendental lengths or their iterated inverses. [Modular values](MODULAR-VALUES.md) converts existing division into evaluations. Reversing those same identities does not give independent division. These analyses concern full $P$. |

In particular, no implication from general elliptic division or higher
theta evaluation is required to pursue the first four routes.
