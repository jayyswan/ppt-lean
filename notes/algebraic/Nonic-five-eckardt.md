# Nonics with five real roots: the Eckardt divisor (Lead H, test 2)

2026-12-15. Front `FRONTS/nonics-over-P.md` (open case A, A₉ with r = 5). Follows
`Nonic-five-cubic.md` and `Nonic-five-twisted-cubic.md` §5, item 2. Research, not an audit.
Backend: numpy double precision for every number below, scripts `scripts/N5E_*.py`. Tags as in
the ledger: [proof] means the short argument is given in full here.

Notation as in `Nonic-five-cubic.md`. F is P or P_all, K = F[α] is the field of a real root
of an irreducible nonic over F with five real roots, T = Tr_{K/F}. For x as in (1) there,
W_x = {T(v) = T(x²v) = 0}, B_x(v, v′) = T(xvv′), r = 1/x − x, and S_{x,L} = {T(v³) = 0} ⊂ ℙ(L) for
a maximal B_x-isotropic L ⊂ W_x.

## Verdict

Negative as a cheap route, for the same reason as Z′. Details:

1. **The mechanism is sound, and it needs less than Lead H assumed** [proof, §1]. Take an F-surface
   S_{x,L} with a unique Eckardt point. One of the three lines through that point is an F-line,
   by a cubic step. This does not need 27 real lines or the PSp₄(3) argument.
2. **Degree** [proof given deg 100; numerical]. The Eckardt divisor in ℙ¹⁹ has degree **100**.
   This is checked here: a generic pencil gives exactly 100. At fixed x, the Eckardt locus in the
   spinor ℙ³ of L's is a surface D_x of degree **150 = 2·75**, not the "≤ 300" quoted last
   session. Along an F-line of the ℙ³ the Eckardt parameters are the roots of a degree-150
   polynomial over F. On a line through the certificate's L_* there are exactly 150 distinct,
   nonsingular points, so D_x is reduced there.
3. **No real obstruction** [numerical]. 20 of the 150 are real. All 20 have a real Eckardt point,
   and 15 of them carry a *good* real line through it: the conic p₂ = 0 is real and smooth, and p₄
   changes sign on it.
4. **Full symmetric monodromy** [numerical permutations, exact group theory, §4]. As the spinor
   line moves, the monodromy on the 150 points is **S₁₅₀**. So D_x is irreducible, and the
   degree-150 polynomial is irreducible over the function field of the family of lines. A factor
   for one particular F-line would be a failure of Hilbert irreducibility over F. F is not
   Hilbertian, so that is possible, but nothing here produces one. That is exactly the (MS-C) wall.
5. **Same mechanism as Z′** [proof]. In the v-first form, an Eckardt point v means this: on a
   4-space U_v, the pencil ⟨B_x, T(v·w²)⟩ has a line in its base quartic. The same condition,
   "a pencil of quadrics in ℙ³ whose base curve contains a line", defines Z′.

So the Eckardt route turns case A into an F-point on D_x. D_x is an irreducible surface of degree
150 in ℙ³ whose line sections have monodromy S₁₅₀, or equivalently a codimension-2 locus in a
4-fold of v's. No step of degree ≤ 8 reaches it.
Lead H item 2 is closed. Item 1 (coplanar four) is untested but has the same shape: a divisor in
the 8-dimensional family of lines M.

## 1. An Eckardt point gives an F-line directly [proof]

Let S = S_{x,L} be smooth and defined over F, with exactly one Eckardt point P. Then P is
Galois-stable, so it is an F-point, and so is its tangent plane Π. The section S ∩ Π is three
concurrent lines through P. In coordinates on Π/P they are the roots of a binary cubic over F.
A real binary cubic has a real root, and that root lies in F by degree-≤ 3 closure. So at least
one line through P is over F. If that line is good in the sense of `Nonic-five-cubic.md` §1,
then the octic step finishes.

The note's §3 route needs all 27 lines real, so that the line field lies in ℝ and the index
argument puts the group in PSp₄(3). That is not needed here. One caveat: "exactly one Eckardt
point" is needed. That holds at a general point of each component of the Eckardt locus. On
a surface with several Eckardt points, a real F-orbit of them of size ≤ 8 still works.

## 2. The degree along a line of the spinor ℙ³ [proof, given the degree 100]

The Eckardt surfaces form a hypersurface in ℙ¹⁹ = ℙ(Sym³(C⁴)^∨). Its equation I is a relative
SL₄-invariant of degree 100, so I(f∘g) = det(g)^w I(f). Scaling g = t·Id gives 300 = 4w, so
**w = 75**.

Fix x. The maximal isotropic L of one family form a spinor ℙ³. A line in it is a pencil

    L(s) = ⟨r, n, a₁ − s b₂, a₂ + s b₁⟩,      s ∈ ℙ¹,

with n ∈ L(0) isotropic, a_i, b_j isotropic in n^⊥/⟨r, n⟩ and B_x(a_i, b_j) = δ_ij
(`N5E_target.py` builds it and checks isotropy to 10⁻¹⁴). Write f_s for T(v³) in this basis.
Put σ = 1/s and rebase as ⟨r, n, −b₂ + σa₁, b₁ + σa₂⟩, with cubic f̃_σ. Then
f_s = f̃_σ ∘ diag(1, 1, s, s), so

    I(f_s) = s^{150} · I(f̃_{1/s}).

Hence I(f_s) is a polynomial of degree ≤ 150 in s. Its degree is exactly 150 when L(∞) is not
Eckardt. If x, L(0), n, a_i, b_j are over F, so are its coefficients. Equivalently, the tautological
bundle on the line is O² ⊕ O(−1)², with det L^∨ = O(2), and 75·2 = 150. The "3·100 = 300" of
`Nonic-five-twisted-cubic.md` §5 counts the degree-3 curve s ↦ f_s in a fixed ℙ¹⁹. The excess
of 150 sits at s = ∞, where that fixed-basis curve hits a triple plane.

## 3. Numerical tests

**Formulation** (`N5E_core.py`). The surface is f(c) = Σ_e w_e ℓ_e(c)³, with ℓ = (B₀ + sB₁)c. P is
an Eckardt point with tangent plane Π iff the Hessian of f|_Π vanishes at P. By Euler, f(P) = 0
and ∇(f|_Π)(P) = 0 then follow. The unknowns are a plane chart λ ∈ C³, a point chart (p₂, p₃) and
s. The six equations T(P B_j B_k) = 0 (0 ≤ j ≤ k ≤ 2) make a square system. Nodes give no
spurious solutions, since a smooth conic contains no line. Solutions are found by monodromy;
start pairs come from fitting the weights, which enter linearly.

| test | script | result |
|---|---|---|
| Analytic Jacobians vs finite differences | `N5E_pencil.py` | rel. err 2·10⁻¹⁰ (z), 4·10⁻¹¹ (parameters) |
| Calibration: generic pencil f₀ + s f₁ in ℙ¹⁹ | `N5E_pencil.py` | **100** solutions, 100 distinct s; stable for 5 loops |
| Generic member of the shape (9 cubes, basis 2 constant + 2 linear in s) | `N5E_count.py` | **150**; stable for 5 loops |
| Parameter homotopy to the actual family: x = x_*, line through L_* with n = y | `N5E_count.py`, `N5E_finish.py`, `N5E_chart.py` | **150** finite, nonsingular, distinct s (max condition number 4·10⁸ after rechart) |
| Real points | `N5E_real.py` | 20 real s ∈ [−3.84, 15.08]; Eckardt point real for all 20 (Im ≤ 3·10⁻¹⁴); cone residual ≤ 5·10⁻¹⁴ |
| Good real line through the Eckardt point | `N5E_real.py` | **15 of 20** surfaces have one (p₄/‖w‖⁴ ranges such as [−0.031, 0.137]); sanity: the certificate line ⟨y, z⟩ at s = 0 tests good, [−0.055, 0.163] |
| 27 real lines (not needed, §1) | first revision of `N5E_real.py` (criterion of `Nonic-five-cubic.md` §4; replaced by the goodness test) | none of the 20. The certificate surface passes the same test (5 real tritangent planes, all pairs real), so along this line its 27-real-line chamber lies inside (−0.0016, 0.0034) |
| v-first form: det(B_x + tQ_v) on U_v | `N5E_pencilform.py` | two double roots at each of 4 real Eckardt points tested; 4 simple roots for a control |

A note on robustness: 2 of the 150 endpoints were ill-conditioned in the first plane chart
(condition number 10¹⁰ to 10¹²). They and the 2 missing paths came out clean in a second random
chart with column-normalised coordinates. The count 150 = generic count = degree bound leaves
no room for missed solutions.

## 4. Monodromy: S₁₅₀

Loops vary the line inside the spinor ℙ³. Most go through lines through L_*, with n = y + a z + b d
and triangles in (a, b) ∈ C² of radius R ∈ {0.4, 1.2, 2.0} (`N5E_monodromy2.py`). Six go through
lines through a second point L′ = L(1.0) of the same line (`N5E_rebase.py`). All loops start and
end on the base line, so together they generate one group G acting on the same 150 labelled
points. Paths that fail in the first chart are re-tracked in a second random chart. 0 to 9 of 150
still fail in a loop, and those loops count only as partial maps (`N5E_orbits.py`).

- **Transitive.** The 23 partial maps link all 150 points into one orbit.
- **Primitive, with a prime cycle** (`N5E_group.py`, exact on the computed permutations). Four
  loops give complete permutations, of cycle types [15, 13, 11, 8, 5², 3, 2⁴], [41, 15, 2³],
  [21, 12, 7, 4², 3², 2⁷] and [7, 6, 3, 2]. They generate a subgroup H with an orbit Δ of size
  107, and Atkinson's minimal-block test shows H is primitive on Δ. Now take a block B of G. Then
  B ∩ Δ is a block of H, so it has at most one point or contains Δ. Since 107 > 150/2, that forces
  G to be primitive. The 30th power of the second permutation is a single 41-cycle, and 41 ≤ 147,
  so Jordan's theorem gives G ⊇ A₁₅₀. That permutation is odd, so **G = S₁₅₀**.
- **A near-base-point effect, resolved.** Loops through L_* alone moved every point except three:
  s = −0.00226, −0.00153 and +0.00337. Those are the intersections closest to L_*. All three are
  real and carry good lines, so a Galois-stable piece there would have closed case A, and it had
  to be ruled out. D_x passes within about 0.002 of L_* in several sheets (20 of the 150 points
  have |s| < 0.32, against a median of 1.7 for the rest). So for lines through L_* those sheets
  behave like base points. Loops through L′, where the three sit at s′ ≈ −1.15, move all of them.
  As a side check, no Eckardt point lies on the line ℙ⟨r, n⟩ common to all surfaces of the
  pencil (distance ≥ 0.034).

## 5. The v-first form [proof]

Let v ∈ L be an Eckardt point of S_{x,L}, with tangent plane Π = {w ∈ L : T(v²w) = 0}. The cone
condition is T(v w w′) = 0 for w, w′ ∈ Π. So Π is a 3-space in W_x containing v, isotropic for
B_x, inside (v²)^⊥_T, and isotropic for Q_v(w) = T(v w²). Conversely, any such Π with r ∉ Π
gives the maximal isotropic L = Π ⊕ ⟨r⟩, on which v is an Eckardt point. (r ∉ Π means
T(v²r) ≠ 0, which says v is a smooth point.) Put

    U_v = {w ∈ W_x : B_x(v, w) = T(v²w) = 0} / ⟨v⟩,   dim 4 for v ∈ Y_x,
    Y_x = {v ∈ ℙ(W_x) : B_x(v, v) = T(v³) = 0},       dim 4.

Both B_x and Q_v descend to U_v. The Eckardt planes through v are exactly the lines of ℙ(U_v)
lying in the base quartic of the pencil ⟨B_x, Q_v⟩. A base quartic containing a line is a
codimension-2 condition, so the locus is a surface in Y_x, matching dim D_x = 2. When the line is
unique it is F-rational for v over F. This is the Z′ mechanism of `Nonic-five-twisted-cubic.md`
§3 again, now on the pencil ⟨B_x, Q_v⟩ instead of {T(vu²)}_{v∈M}. In the same way as there, a line
in the base locus shows up as a discriminant det(B_x + tQ_v) with two double roots, and
`N5E_pencilform.py` confirms that at the computed Eckardt points.

## 6. Where this leaves case A

Three routes now reduce to an F-point on a large cover with no low-degree structure:

| route | object needing an F-point | size |
|---|---|---|
| `Nonic-five-cubic.md` §5 | (2,2,3,4) surface in ℙ⁶, K = O(4) | general type |
| Z′ (`Nonic-five-twisted-cubic.md`) | fibre over the rational g-space | 2916 sheets |
| Eckardt (this note) | D_x ⊂ ℙ³ (spinor), irreducible | degree 150, line monodromy S₁₅₀ |

All three are real-feasible, so the obstruction, if there is one, is arithmetic and not about
signs. This is the (MS-C) wall in the five-real-root case. Coplanar four (Lead H item 1) is the
only codimension-1 lead left. It is a divisor in the 8-dimensional family of lines M, and there
is no reason to expect a degree ≤ 8 restriction to a rational curve. I would not spend a session
on it unless a structural reason turns up.

## Artifacts

- `scripts/N5E_core.py`: Eckardt system, Jacobians, batch path tracker, monodromy solver.
- `scripts/N5E_pencil.py`: Jacobian checks; calibration on a generic pencil (100).
- `scripts/N5E_target.py`: x_*, L_* from the certificate; spinor-line family L(s).
- `scripts/N5E_count.py`, `N5E_finish.py`, `N5E_chart.py`: generic count (150) and homotopy to
  the actual family (150). Solutions in `N5E_sols2.npy` (chart `N5E_G2.npy`).
- `scripts/N5E_real.py`: real Eckardt points, lines through them, goodness.
- `scripts/N5E_pencilform.py`: v-first discriminant check.
- `scripts/N5E_monodromy2.py`: loops over lines through L_*, with re-charting of failed paths.
- `scripts/N5E_rebase.py`: loops over lines through L′ = L(1.0), after a geometric transfer of the
  solutions.
- `scripts/N5E_orbits.py`, `N5E_group.py`: orbits, complete permutations (`N5E_perms.txt`),
  primitivity, Jordan cycle, parity. Maps in `N5E_maps_*.npy`, log in `N5E_monodromy_out.txt`.

Run every script from `notes/algebraic/scripts/`. They read and write the `.npy` files there.
