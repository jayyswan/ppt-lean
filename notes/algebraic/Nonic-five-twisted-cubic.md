# Nonics with five real roots: the line-first form, and where its 12-point fibre splits

2026-12-15. Front `FRONTS/nonics-over-P.md` (open case A, A₉ with r = 5). Follows
`Nonic-five-cubic.md` (Codex, 11 Dec). Research, not an audit.
Backend: numpy double precision for every number below, scripts `scripts/N5TC_*.py`. The
statements tagged [proof] are short hand computations given in full here.

**Verdict.** §1 recasts the 27-line construction of `Nonic-five-cubic.md` around a line M of the
cubic {T(v) = T(v³) = 0} ⊂ ℙ(K). Over each such line there are 12 candidate planes N. I looked
for where those 12 split into pieces of degree ≤ 8:

- A rank-two member of the pencil, the analogue of the §5 trick in the source note, **never
  occurs** [proof].
- A line in the base curve splits off three of the 12 by a cubic. This is a new sufficient
  mechanism. The locus is exactly the "geometric progression" family V₄ = h·F[g]_{≤3}. On it
  the cubic form has Waring rank two by the residue theorem [proof-review].
- It has **no real obstruction**: for signature (5, 2) there are real solutions and good real
  conics on which p₄ changes sign [numerical].
- But its fibre over the rational g-space has exactly **2916 = 2²·3⁶** points, and the
  monodromy orbits exceed 8 [numerical].

So it is another F-point problem on a large cover, the (MS-C) wall. Its arithmetic content is
a cube-class condition: find g ∈ K with g·f_g′(g) ∈ F^×K^{×3} (§3.3). That is a Kummer analogue
of the Humbert square-class question of Lead F.

Throughout, F is P or P_all, K = F[α] is the field of a real root of an irreducible nonic over F
with five real roots, T = Tr_{K/F}, p_j(v) = T(v^j), K₀ = {T = 0}. The two closure properties
used by `Nonic-five-cubic.md` (real roots of degree ≤ 8; real roots of T⁹ = quartic) are
assumed, and so is its conclusion: a nonzero w ∈ K with p₁ = … = p₄ = 0 is impossible.

## 1. Line-first form of the construction [proof]

**Proposition 1.** Let M ⊂ K₀ be two-dimensional with T(m m′ m″) = 0 on M, so that ℙ(M) is a
line on the cubic X = {T(v) = T(v³) = 0} ⊂ ℙ⁷. Let u ∈ K satisfy

    (a) T(u m m′) = 0,   (b) T(u² m) = 0   for all m, m′ ∈ M,   (c) 81 T(u³) = T(u)³,

and put τ = T(u)/9, u₀ = u − τ. Then every w = s u₀ + m (m ∈ M) satisfies

    p₃(w) = −3τ s · p₂(w).

*Proof.* T(m) = 0 and T(M³) = 0 give T(u₀m²) = −τT(m²), T(u₀²m) = −2τT(u₀m) by (a), (b), and
T(u₀³) + 3τT(u₀²) = T(u³) − 9τ³, which is zero by (c). Compare coefficients of s³, s², s. ∎

So on the plane N = ⟨u₀, M⟩ ⊂ K₀ the conic {p₂ = 0} lies in V₃ = {p₁ = p₂ = p₃ = 0}. If N is over F,
the conic has an F-point and p₄ on it has a transverse real zero, then a binary octic gives
the forbidden w ∈ V₄, as in `Nonic-five-cubic.md` §1. This is that note's construction: put
x = 9u/T(u). Then (a) is B_x(M, M) = 0, (b) is M ⊂ W_x and (c) is T(x³) = 9. The extra
normalisations T(x²) = T(1/x) = 9 there only pick the representative of u modulo M. Checked
numerically: `N5TC_formulas.py` (2), relative error 3·10⁻¹⁵.

**The 12-point fibre.** Fix M. Then (a) cuts W′ = {u : T(uMM) = 0}, which is 6-dimensional and
contains M. Modulo M, write V_M = W′/M ≅ F⁴. On ℙ(V_M) = ℙ³, (b) is a pencil of quadrics
Q_v(u) = T(v u²), v ∈ M, and (c) is a cubic. That gives 2·2·3 = 12 points, the count in the
source note's §5. The quadrics are well defined modulo M because T(M³) = 0.

## 2. The pencil never has a rank-two member [proof]

**Proposition 2.** For every line M as above and every nonzero v ∈ M, Q_v on V_M has rank ≥ 3.
The rank is exactly 3 iff T(w⁴/v) = 0, where w ∈ M is independent of v.

*Proof.* v is invertible in the field K, so β_v(a, b) = T(v a b) is nondegenerate on K. M is
β_v-isotropic, so W″ = M^{⊥β_v} has dimension 7 and W″/M is a nondegenerate 5-dimensional space.
Now W′ = W″ ∩ {T(u w²) = 0} = W″ ∩ η^{⊥β_v} with η = w²/v, and η ∈ W″ because
β_v(η, m) = T(w² m) = 0 for m ∈ M. So Q_v on W′/M is a nondegenerate 5-dimensional form restricted to
a hyperplane: its rank is ≥ 3, and 3 exactly when β_v(η, η) = T(w⁴/v) = 0. Replacing w by w + cv
does not change T(w⁴/v), since the extra terms are T(M³) = 0. ∎

Consequences. The base locus E_M of the pencil is never two conics, because that needs a
rank-two member. The singular members are the four points v ∈ ℙ(M), with multiplicity, where
T(w⁴/v) = 0. In the source note's §5 a rank-two quadric split the 12 into 6 + 6. That device has
**no analogue in the line-first pencil**.

## 3. Line plus twisted cubic: the locus Z′

### 3.1 The mechanism [proof; the Segre-symbol aside is proof-review]

Suppose E_M contains a line ℓ = ℙ(R). It is then the unique line component, so it is
Galois-stable and defined over F when M is. The three points ℓ ∩ {81T(u³) = T(u)³} solve a real
binary cubic. A real binary cubic has a real root, so one point is over F, and Proposition 1
applies. (Aside, from Segre's classification as I recall it: once rank ≤ 2 is excluded, a line
occurs exactly for the symbols [22] and [4], i.e. when the discriminant quartic is a square or
a fourth power.) Equivalently, put V₄ = M ⊕ R. Then

    T(m a b) = 0  for all m ∈ M, a, b ∈ V₄,   M ⊂ K₀,                                 (Z′)

so T(a³) on V₄ depends only on a mod M. Its zero set in ℙ(V₄) is three planes through the line
ℙ(M). Count: Gr(4, 9) × Gr(2, 4) has dimension 24, and (Z′) imposes 16 + 2 conditions, so Z′ is
6-dimensional. That is codimension 2 among the lines M, against 8 for the full family.

### 3.2 Parametrisation: geometric progressions and Waring rank two [proof-review]

**Theorem 3.** (i) Let g generate K, with minimal polynomial f of degree 9. Let q ∈ F[X] have
degree ≤ 2 and h ∈ K^× satisfy

    h³ f′(g) q(g) = c ∈ F^×,   T(h q(g)) = T(h q(g) g) = 0.                         (1)

Then V₄ = h·F[g]_{≤3} and M = h q(g)·F[g]_{≤1} satisfy (Z′).

(ii) On V₄ the cubic is a binary cubic of Waring rank two: for deg p ≤ 3,

    T((h p(g))³) = −c · Σ_{q(ρ)=0} p(ρ)³ / (q′(ρ) f(ρ)),

and M = {p : p(ρ₁) = p(ρ₂) = 0}.

(iii) Conversely, (Z′) gives dim V₄·V₄ ≤ 7 = 2·4 − 1. K/F has no intermediate field, so by the
extension-field Vosper theorem of Bachoc–Serra–Zémor (2017, its dim V₄·V₄ ≤ [K:F] − 2
hypothesis holds with equality), V₄ is a geometric progression h·F[g]_{≤3}. Then M is as in (i).
*This converse is cited, not re-proved; its hypotheses should be checked before relying on it.
Only (i) is needed for the mechanism.*

*Proof of (i), (ii).* Euler's formula: T(P(g)/f′(g)) is the X⁸-coefficient of P for deg P ≤ 8.
For m = h q ℓ, a = h a₁, b = h b₁ we get T(mab) = c T(ℓ a₁ b₁(g)/f′(g)) = 0, since deg ≤ 7. For
(ii), write T(h³p³) = c Σ_i p(g_i)³/(f′(g_i) q(g_i)). These are the residues of p³/(fq) at the
roots of f. The total residue vanishes (degree 9 over 11), which leaves minus the residues at
the roots of q. ∎ Checked numerically: `N5TC_check.py` gives T(M) and T(M V₄ V₄) ~ 10⁻¹⁰
relative, and `N5TC_formulas.py` (1) gives 5·10⁻¹⁵.

### 3.3 Normal forms: the condition is a cube class

Put t = 1/h. Then (1) is equivalent to

    t² ∈ F[g]_{≤6}  and  t³ ∈ f′(g)·F[g]_{≤2},  i.e.  P(X)³ ≡ (f′(X) q(X))²  (mod f)    (★)

with deg P ≤ 6. In the trace form this is two quadrics T(t² gᵏ/f′(g)) = 0 (k = 0, 1) and six
cubics T(t³ gᵏ/f′(g)²) = 0 (k = 0..5) on ℙ(K) = ℙ⁸.

PGL₂(F) acts by g ↦ (ag + b)/(cg + d), h ↦ h·(cg + d)³ (numerically checked, `N5TC_formulas.py`
(3′)). If q has real roots, move them to 0 and ∞:

    h³ · g · f_g′(g) ∈ F^×,   T(h g) = T(h g²) = 0.                                  (2)

So **Z′ has an F-point iff some generator g ∈ K has g f_g′(g) ∈ F^× K^{×3}**, with two linear
conditions on the cube root (or the analogue with q = X² + 1). The obstruction is a cube class
in K^×/F^×K^{×3}, which is PGL₂-invariant. It parallels the square-class condition u(s − θ) ∈
M^× K^{×2} of the genus-5 Humbert exception (`LeadDF-triage.md` §1).

## 4. Falsifiable tests [numerical]

| test | script | result |
|---|---|---|
| Fibre of (★) over a generic complex g | `N5TC_count.py` (total-degree homotopy, γ-trick) | **2916** paths; 0 failures; all 2916 endpoints distinct, nonsingular, all coordinates nonzero. So Z′ → {g} is generically 2916-to-1, the full Bézout number. |
| Random-start Newton, a second g | `N5TC_check.py` | 2130 distinct nondegenerate solutions from 4000 starts (a lower bound, consistent) |
| Monodromy | `N5TC_monodromy2.py` | six circular loops each move 20 of 20 sampled solutions; the orbit of one solution under them reaches **≥ 200** (the search limit, after processing 34 elements; `N5TC_monodromy_out.txt`). Transitivity on all 2916 was not tested |
| Real type, signature (5, 2) | `N5TC_real.py` | two random real-type g: **16 and 8** real-type solutions (random-start lower bounds), giving 24 and 10 real planes N. Of these, **8 and 4 are good**: signature (2, 1), real conic, p₄/‖w‖⁴ changes sign on it (e.g. range [−0.47, 0.995]). |

The real test is the one that could have killed the route outright, as `S45.1` kills lines in
V₃. It did not, so Z′ is a genuine real-feasible mechanism for r = 5. The count and monodromy
tests show what remains. A single F-point of the 2916-sheeted cover, over some F-point g of a
rational base, closes A₉ with r = 5. No uniform step of degree ≤ 8 supplies it.

## 5. Where this leaves case A

- Compared with `Nonic-five-cubic.md` §5: there an F-point is needed on a (2, 2, 3, 4) surface
  in ℙ⁶ (K = O(4), general type) for each x. Here an F-point is needed in a 2916-point fibre
  over a rational 9-dimensional g-space, or equivalently on the 6-dimensional Z′. In D3P
  (`D3.md` §5a) the fibre was ≥ 714. All three are the same wall.
- The cube-class form (2) is new and clean. It is the first formulation of case A as a Kummer
  condition: g f_g′(g) must be a cube up to F^×, plus two traces. Nothing known makes it
  automatic. The obvious shapes (pure or trinomial f_g) are not available for an element of an
  A₉ field.

**Untested leads (codimension one, cheaper than Z′).**
1. *Coplanar four.* The 12 points lie on the elliptic quartic E_M, and their divisor is in
   |O_{E_M}(3)|. Divisors of the form (plane section) + (quadric section) form a codimension-1
   locus Z₄ (dimension 3 + 7 = 10 in ℙ¹¹). On Z₄ the 12 split as 4 + 8, via a quartic and an
   octic, both ≤ 8, provided the coplanar four is unique and hence Galois-stable. The question
   is an F-point on a divisor of the 8-dimensional family of lines. Next test: the degree of
   Z₄ along an F-rational curve of lines.
2. *Eckardt points.* An F-surface S_{x,L} of `Nonic-five-cubic.md` with even one Eckardt point
   has line group ≠ PSp₄(3): PSp₄(3) is transitive on the 45 tritangent planes and at most 18
   are Eckardt. By that note's §3 the group is then 1, so the line is over F. Eckardt surfaces
   form a divisor in the (x, L)-family. Along a line of the spinor ℙ³ of L's (fixed x), the
   cubic's coefficients have degree ≤ 3 in the pencil parameter. Against the degree-100
   Eckardt divisor in ℙ¹⁹ (degree quoted from memory, unchecked) that bounds the count by 300
   less excess, so this needs excess or special structure to be cheap. Not computed.

## Artifacts

- `scripts/N5TC_check.py`: construction check on one g (Proposition 1, Theorem 3(i)).
- `scripts/N5TC_formulas.py`: residue form, multiplier −3τ, Möbius normal form.
- `scripts/N5TC_count.py`: total-degree homotopy; writes `N5TC_sols_seed.npy` and `N5TC_g_seed.npy` (the 2916-point fibre).
- `scripts/N5TC_monodromy.py`: first loop attempt, small triangles, which fixed everything.
- `scripts/N5TC_monodromy2.py`: circular loops and orbit search. Output in `scripts/N5TC_monodromy_out.txt`.
- `scripts/N5TC_real.py`: real-type solutions and goodness for signature (5, 2).
