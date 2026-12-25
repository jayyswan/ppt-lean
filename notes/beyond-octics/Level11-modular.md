# Level-11 modular equations against the sextic families

2026-12-25 UTC · Claude Code (Opus 5.5) · beyond octics, full $P$

**Outcome [exact mod p].** The level-11 modular equation does **not**
lie identically on the egg hypersurface of
[Sextic interactions §2](Sextic-interactions.md) (with any pole), nor on
the odd-trace hypersurface of [Odd traces §1](Odd-traces-11-12.md). This
holds for $j$, for nineteen smaller modular invariants and for Legendre's
$\lambda$. So neither family solves level 11 uniformly in the modulus. Two
side facts point to the next question. Over real data the equation has
exactly **two** real roots. Its degree-11 resolvent is not defined over
$\mathbb R$.

## Question and test

Solving the level-11 modular equation in $P$ is the first open level of
the elliptic route ([H4 §2.3](../algebraic/H4.md): "division of $K$ by 11").
Levels 3, 5 and 7 have degrees 4, 6 and 8 and are covered. Level 11 has
degree **12**. That is just past the [Lean] bound of ten
([AllDecics](../../Pptc/Algebraic/Decic/AllDecics.lean)), and exactly the
degree of the two codimension-one families.

The equations form a one-parameter family in the modulus. A one-parameter
family meets a hypersurface only at isolated parameters unless it lies
inside it. Isolated values are per-instance and say nothing uniform.

- *If yes:* every level-11 equation over $P$ would be solved by one sextic
  crossing, so 11-division would hold for every modulus in $P$.
- *If no:* these two routes are closed for these presentations.

## Data

[level11_export.gp](scripts/level11_export.gp) (PARI 2.17.3 `polmodular`)
writes [the inputs](scripts/level11_inputs.txt):

- the level-11 polynomial of each PARI invariant 0–6, 8–10, 14, 15, 21, 23,
  24, 26–28, 35, 39 ($j$, Weber functions and their powers,
  $\gamma_2,\gamma_3$, double eta quotients), specialized at three integer
  values of the base invariant;
- one degree-12 factor of $\Phi_{11}(j(\lambda_0),j(\mu))$, of degree 72 in
  $\mu$, at $\lambda_0=1/3,\,2/7,\,5/11$. All six factors have degree 12.
  They differ by the anharmonic Möbius maps of $\mu$, which leave the
  egg test unchanged.

That makes 63 squarefree integer polynomials of degree 12.

## Result

[level11_egg.py](scripts/level11_egg.py) reuses `pole_gcd` from
[sextic_interactions.py](scripts/sextic_interactions.py) and the
Macaulay rank from [odd_traces.py](scripts/odd_traces.py).

| Check | Outcome |
|---|---|
| Egg pole gcd: given chart and the chart $Y=1/(X-5)$, at $p=10007,10009,20011$ | trivial for all 63 inputs, every prime, both charts |
| Odd-trace rank modulo 1000003 | 105 for all 63 (a presentation needs 104) |
| Control: hidden-pole egg input of Sextic interactions §2.3 | pole gcd of degree 1 in both charts |
| Control: input with $p_1=p_3=p_5=p_7=0$ already | rank 104 |

**Why a trivial gcd modulo $p$ is a proof.** `pole_gcd` asserts that
$C_7$ keeps degree 70 modulo $p$. A common factor over $\mathbb Q$ can be
taken primitive. It divides $C_7$, so its leading coefficient is a unit
modulo $p$. Its reduction would then divide both reductions with the same
degree. Hence no pole in $\overline{\mathbb Q}$ gives $h_7=0$ and a
vanishing quartic discriminant. The second chart sends the original point
at infinity to the finite pole $Y=0$, so a pole at infinity is covered
too.

**Why rank 105 is a proof.** Rank 105 modulo a prime gives rank at least
105 over $\mathbb Q$. The rank test of Odd traces §1 is valid at
nongeneric inputs, so no centered cubic change exists.

Each tested specialization is therefore off both hypersurfaces, and so no
family lies inside either one.

## Scope

- The egg test covers the egg row of Sextic interactions §2.1 and the
  rows it degenerates to (conic; Bézier $L^2(ax+b)$), since all of them
  have $h_7=0$ and a vanishing $\Delta_4$. It does **not** cover the
  power-$5/2$ row, a fifth-power remainder. That row has codimension three.
- The egg test is invariant under Möbius changes of the root. The
  odd-trace test is not: it tests cubic changes in the coordinate of each
  invariant. Each invariant gives one natural generator. Whether *some
  other* generator of these fields lies on either hypersurface (field-level
  landing) is not tested.
- Nothing here bears on special moduli, on other endpoints, or on the wall.

## Side facts

**The degree-11 resolvent is not real [exact].** The discriminant of
$\Phi_{11}(x,j_0)$ has square class $-11$ at $j_0=5,13,1000$. So the group
over $\mathbb Q(j_0)$ is not inside $\mathrm{PSL}(2,11)$. Galois's
degree-11 resolvent needs the index-11 subgroup of $\mathrm{PSL}(2,11)$,
so it is defined only over $\mathbb Q(\sqrt{-11})(j)$. That field is not
real, so the resolvent plays no role over $P$. Only the degree-12 equation
matters.

**Two real roots [exact; proof sketch].** 61 of the 63 inputs have exactly
two real roots. The other two have none (invariants 35 and 39 at value 3,
presumably outside the image of real moduli). For $\tau=it$ the roots
are $j(11\tau)$ and $j((\tau+k)/11)$ for $0\le k\le10$. Complex conjugation
sends $k$ to $11-k$, by periodicity. So only $k=0$ and $j(11\tau)$ are
real when the roots are distinct. The same argument works on the unit
circle arc.

## Lead: degree twelve with two real roots

Level 11 is therefore a degree-12 problem in signature **(2 real, 5
pairs)**, uniformly in the modulus. No degree-12 signature is covered yet.
[Sextic reach](Sextic-reach.md) handles degree eleven with at least two
nonreal pairs. In degree twelve its four traces leave a septic tail.

The two available endpoints:
- $X^{12}=$ sextic needs $p_1=\dots=p_5=0$;
- the Bézier crossing needs $p_1=p_3=p_5=p_7=0$.

For the second, a $P$-line in $V(p_1,p_3,p_5)$ would be enough: $p_7$
restricted to it is a binary septic, so it has a real root in $P$. With five
complex pairs the trace form on the trace-zero hyperplane has signature
$(6,5)$. Its isotropic subspaces have dimension up to 5, so they are
plentiful.

A construction for degree-12 fields with two real roots would put both
real roots of every level-11 equation over $P$ into $P$. That is
11-division for every modulus in $P$, and in particular real
fields of degree 12 with group $\mathrm{PGL}(2,11)$ inside $P$. Untested [lead].

## Open (left for later, 2026-12-25)

1. **Degree twelve, two real roots.** Is every real root of a degree-12
   polynomial over $P$ with exactly two real roots in $P$? A positive answer
   solves every level-11 modular equation over $P$. The candidate mechanism
   is a $P$-line in $V(p_1,p_3,p_5)$, followed by a binary septic and the
   Bézier crossing. The first test: does the Witt-index-5 isotropic geometry
   give such a line?
2. **Field-level landing.** Does *some* generator of the level-11 field
   (a Tschirnhaus change, not just the modular invariants tested here) lie
   on the egg or the odd-trace hypersurface, at a point in $P$?
3. **The power-$5/2$ row** of Sextic interactions §2.1 was not tested.
   It has codimension three, so a whole family inside it is unlikely.
